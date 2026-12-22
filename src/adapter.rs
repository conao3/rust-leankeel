use std::ffi::OsString;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use serde_json::{Map, Value, json};

use crate::Failure;

pub struct Adapter {
    program: OsString,
    project: Option<PathBuf>,
    env: Option<Vec<(OsString, OsString)>>,
    options: Map<String, Value>,
    setup: Value,
}

fn die_with_parent(command: &mut Command) {
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::process::CommandExt;
        let parent = std::process::id() as libc::pid_t;
        unsafe {
            command.pre_exec(move || {
                if libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL) != 0 {
                    return Err(std::io::Error::last_os_error());
                }
                if libc::getppid() != parent {
                    libc::raise(libc::SIGKILL);
                }
                Ok(())
            });
        }
    }
    #[cfg(not(target_os = "linux"))]
    let _ = command;
}

fn module_setup(file: &Path, project: &Path) -> Result<Value, Failure> {
    let file = std::fs::canonicalize(file)
        .map_err(|e| Failure::Input(format!("{}: {e}", file.display())))?;
    let mut command = Command::new("lake");
    command.arg("setup-file").arg(&file).current_dir(project);
    die_with_parent(&mut command);
    let output = command
        .stdin(Stdio::null())
        .output()
        .map_err(|e| Failure::Internal(format!("cannot start lake: {e}")))?;
    if !output.status.success() {
        return Err(Failure::Input(format!(
            "lake setup-file {} failed in {} ({}):\n{}{}",
            file.display(),
            project.display(),
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )));
    }
    serde_json::from_slice(&output.stdout).map_err(|e| {
        Failure::Internal(format!(
            "invalid lake setup-file output for {} in {}: {e}",
            file.display(),
            project.display()
        ))
    })
}

fn os_string_from_bytes(bytes: &[u8]) -> OsString {
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        std::ffi::OsStr::from_bytes(bytes).to_owned()
    }
    #[cfg(not(unix))]
    {
        String::from_utf8_lossy(bytes).into_owned().into()
    }
}

fn lake_env(project: &Path) -> Result<Vec<(OsString, OsString)>, Failure> {
    const MARKER: &[u8] = b"\0__LEANKEEL_ENV__\0";
    let mut command = Command::new("lake");
    command
        .args(["env", "sh", "-c", "printf '\\0__LEANKEEL_ENV__\\0'; env -0"])
        .current_dir(project);
    die_with_parent(&mut command);
    let output = command
        .stdin(Stdio::null())
        .output()
        .map_err(|e| Failure::Internal(format!("cannot start lake: {e}")))?;
    if !output.status.success() {
        return Err(Failure::Input(format!(
            "lake env failed in {} ({}):\n{}{}",
            project.display(),
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )));
    }
    let start = output
        .stdout
        .windows(MARKER.len())
        .position(|window| window == MARKER)
        .map(|index| index + MARKER.len())
        .ok_or_else(|| {
            Failure::Internal(format!("invalid lake env output in {}", project.display()))
        })?;
    let mut vars = Vec::new();
    for entry in output.stdout[start..].split(|&byte| byte == 0) {
        if entry.is_empty() {
            continue;
        }
        let Some(eq) = entry.iter().position(|&byte| byte == b'=') else {
            continue;
        };
        vars.push((
            os_string_from_bytes(&entry[..eq]),
            os_string_from_bytes(&entry[eq + 1..]),
        ));
    }
    Ok(vars)
}

pub fn validate_project_dir(project: &Path) -> Result<(), Failure> {
    let metadata = std::fs::metadata(project)
        .map_err(|e| Failure::Input(format!("{}: {e}", project.display())))?;
    if !metadata.is_dir() {
        return Err(Failure::Input(format!(
            "{}: not a directory",
            project.display()
        )));
    }
    Ok(())
}

impl Adapter {
    pub fn new(
        file: Option<&Path>,
        project: Option<PathBuf>,
        options: Map<String, Value>,
    ) -> Result<Adapter, Failure> {
        if let Some(project) = &project {
            validate_project_dir(project)?;
        }
        let mut program = std::env::var_os("LEANKEEL_ADAPTER").ok_or_else(|| {
            Failure::Internal(
                "LEANKEEL_ADAPTER is not set; build the adapter with `make -C native build` and set LEANKEEL_ADAPTER to `native/.lake/build/bin/leankeel-adapter`, or run leankeel via the Nix package".into(),
            )
        })?;
        let program_path = Path::new(&program);
        if !program_path.is_absolute()
            && program_path
                .parent()
                .is_some_and(|parent| !parent.as_os_str().is_empty())
            && let Ok(cwd) = std::env::current_dir()
        {
            program = cwd.join(program_path).into_os_string();
        }
        let env = project.as_deref().map(lake_env).transpose()?;
        let setup = match (file, &project) {
            (Some(file), Some(project)) => module_setup(file, project)?,
            _ => Value::Null,
        };
        Ok(Adapter {
            program,
            project,
            env,
            options,
            setup,
        })
    }

    pub fn run(&self, file_name: &str, source: &str) -> Result<String, Failure> {
        self.run_with_hygiene(file_name, source, &[])
    }

    pub(crate) fn run_with_hygiene(
        &self,
        file_name: &str,
        source: &str,
        hygiene_rules: &[&str],
    ) -> Result<String, Failure> {
        let mut command = Command::new(&self.program);
        if let Some(project) = &self.project {
            command.current_dir(project);
        }
        if let Some(env) = &self.env {
            command.env_clear().envs(env.iter().map(|(k, v)| (k, v)));
        }
        die_with_parent(&mut command);
        let mut child = command
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| Failure::Internal(format!("cannot start the Lean adapter: {e}")))?;
        let request = json!({
            "ProtocolVersion": crate::PROTOCOL_VERSION,
            "FileName": file_name,
            "Source": source,
            "Options": self.options,
            "Setup": self.setup,
            "HygieneRules": hygiene_rules,
        });
        let mut stdin = child.stdin.take().expect("stdin is piped");
        // Drain output while writing, since Lake or a plugin can print before reading.
        let (output, written) = std::thread::scope(|scope| {
            let writer = scope.spawn(move || writeln!(stdin, "{request}"));
            (
                child.wait_with_output(),
                writer.join().expect("adapter writer panicked"),
            )
        });
        let output =
            output.map_err(|e| Failure::Internal(format!("the Lean adapter failed: {e}")))?;
        if !output.status.success() {
            return Err(Failure::Internal(format!(
                "the Lean adapter failed ({}): {}",
                output.status,
                String::from_utf8_lossy(&output.stderr).trim()
            )));
        }
        written.map_err(|e| Failure::Internal(format!("cannot write to the Lean adapter: {e}")))?;
        String::from_utf8(output.stdout)
            .map_err(|e| Failure::Internal(format!("invalid adapter output: {e}")))
    }
}
