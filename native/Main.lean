import Lean

open Lean Elab

namespace Leankeel

def protocolVersion : Nat := 1

def nullStream : IO.FS.Stream := {
  flush := pure ()
  read := fun _ => pure ByteArray.empty
  write := fun _ => pure ()
  getLine := pure ""
  putStr := fun _ => pure ()
  isTty := pure false
}

structure Request where
  fileName : String
  source : String
  options : Json := Json.mkObj []
  setup : Option ModuleSetup := none
  hygieneRules : Array String := #[]

def Request.ofJson (json : Json) : Except String Request := do
  let version ← json.getObjValAs? Nat "ProtocolVersion"
  if version != protocolVersion then
    throw s!"unsupported protocol version {version} (expected {protocolVersion})"
  let fileName ← json.getObjValAs? String "FileName"
  let source ← json.getObjValAs? String "Source"
  let options := (json.getObjVal? "Options").toOption.getD (Json.mkObj [])
  let setup ← match json.getObjVal? "Setup" with
    | .ok .null | .error _ => pure none
    | .ok value => some <$> fromJson? value
  let hygieneRules ← match json.getObjVal? "HygieneRules" with
    | .error _ => pure #[]
    | .ok value => fromJson? value
  return { fileName, source, options, setup, hygieneRules }

def optionsOfJson (json : Json) : Except String Options := do
  let .obj entries := json | throw "Options must be an object"
  entries.foldlM (init := {}) fun (options : Options) name value => do
    let value : DataValue ← match value with
      | .bool b => pure (.ofBool b)
      | .str s => pure (.ofString s)
      | .num n =>
        if n.exponent == 0 && n.mantissa ≥ 0 then pure (.ofNat n.mantissa.toNat)
        else throw s!"option {name}: expected a natural number"
      | _ => throw s!"option {name}: expected a boolean, a string or a natural number"
    return options.set name.toName value

def position (map : FileMap) (pos : String.Pos.Raw) : Json :=
  let p := map.toPosition pos
  Json.mkObj [("Line", p.line), ("Column", p.column), ("Offset", pos.byteIdx)]

partial def withoutHints : MessageData → MessageData
  | .tagged `hint _ => .nil
  | .tagged tag message => .tagged tag (withoutHints message)
  | .compose first second => .compose (withoutHints first) (withoutHints second)
  | .nest indent message => .nest indent (withoutHints message)
  | .group message => .group (withoutHints message)
  | .withContext context message => .withContext context (withoutHints message)
  | .withNamingContext context message => .withNamingContext context (withoutHints message)
  | .ofOriginatingSyntax origin message => .ofOriginatingSyntax origin (withoutHints message)
  | .ofWidget widget message => .ofWidget widget (withoutHints message)
  | .trace data header children => .trace data (withoutHints header) (children.map withoutHints)
  | message => message

def severity : MessageSeverity → String
  | .information => "information"
  | .warning => "warning"
  | .error => "error"

structure Suggestion where
  start : String.Pos.Raw
  stop : String.Pos.Raw
  newText : String
  title : String

partial def titles (map : FileMap) (tree : InfoTree) (found : Array Suggestion) :
    Array Suggestion :=
  match tree with
  | .context _ tree => titles map tree found
  | .hole _ => found
  | .node info children =>
    let found := match info with
      | .ofCustomInfo custom =>
        match custom.value.get? Lean.Meta.Tactic.TryThis.TryThisInfo with
        | some suggestion =>
          found.push {
            start := map.lspPosToUtf8Pos suggestion.edit.range.start
            stop := map.lspPosToUtf8Pos suggestion.edit.range.end
            newText := suggestion.edit.newText
            title := suggestion.codeActionTitle }
        | none => found
      | _ => found
    children.foldl (fun found child => titles map child found) found

partial def widgets (data : MessageData) (found : Array Widget.WidgetInstance) :
    Array Widget.WidgetInstance :=
  match data with
  | .ofWidget widget message => widgets message (found.push widget)
  | .tagged _ message => widgets message found
  | .compose first second => widgets second (widgets first found)
  | .nest _ message => widgets message found
  | .group message => widgets message found
  | .withContext _ message => widgets message found
  | .withNamingContext _ message => widgets message found
  | .ofOriginatingSyntax _ message => widgets message found
  | .trace _ message children =>
    children.foldl (fun found child => widgets child found) (widgets message found)
  | _ => found

def fixes (map : FileMap) (known : Array Suggestion) (data : MessageData) : Array Json :=
  (widgets data #[]).filterMap fun widget =>
    let props := widget.props.run' {}
    match props.getObjValAs? Lsp.Range "range", props.getObjValAs? String "suggestion" with
    | .ok range, .ok newText =>
      let start := map.lspPosToUtf8Pos range.start
      let stop := map.lspPosToUtf8Pos range.end
      let title := known.find? fun suggestion =>
        suggestion.start == start && suggestion.stop == stop && suggestion.newText == newText
      some <| Json.mkObj [
        ("Title", (title.map (·.title)).getD s!"Try this: {newText}"),
        ("NewText", newText),
        ("Start", position map start),
        ("End", position map stop)]
    | _, _ => none

def message (map : FileMap) (known : Array Suggestion) (m : Message) : IO Json := do
  let stop := m.endPos.getD m.pos
  return Json.mkObj [
    ("Kind", if m.data.kind.isAnonymous then Json.null else toString m.data.kind),
    ("Severity", severity m.severity),
    ("Start", position map (map.ofPosition m.pos)),
    ("End", position map (map.ofPosition stop)),
    ("Message", ← m.data.toString),
    ("Text", ← (withoutHints m.data).toString),
    ("Fixes", Json.arr (fixes map known m.data))]

def hygieneMessage (kind text : String) (start stop : Json) : Json :=
  Json.mkObj [
    ("Kind", kind), ("Severity", "warning"), ("Start", start), ("End", stop),
    ("Message", text), ("Text", text), ("Fixes", Json.arr #[])]

partial def collectAxiomsMemo (env : Environment) (cache : IO.Ref (NameMap (Array Name)))
    (c : Name) : CoreM (Array Name) := do
  if let some axs := (← cache.get).find? c then
    return axs
  if (env.getModuleIdxFor? c).isSome then
    let axs ← collectAxioms c
    cache.modify (fun m => m.insert c axs)
    return axs
  cache.modify (fun m => m.insert c #[])
  let collectExpr (e : Expr) : CoreM NameSet := do
    let mut acc : NameSet := {}
    for u in e.getUsedConstants do
      for ax in (← collectAxiomsMemo env cache u) do
        acc := acc.insert ax
    return acc
  let merge (a b : NameSet) : NameSet := Id.run do
    let mut acc := a
    for x in b do
      acc := acc.insert x
    return acc
  let collected : NameSet ← match env.checked.get.find? c with
    | some (.axiomInfo v) => pure ((← collectExpr v.type).insert c)
    | some (.defnInfo v) => pure (merge (← collectExpr v.type) (← collectExpr v.value))
    | some (.thmInfo v) => pure (merge (← collectExpr v.type) (← collectExpr v.value))
    | some (.opaqueInfo v) => pure (merge (← collectExpr v.type) (← collectExpr v.value))
    | some (.quotInfo _) => pure {}
    | some (.ctorInfo v) => collectExpr v.type
    | some (.recInfo v) => collectExpr v.type
    | some (.inductInfo v) => do
      let mut acc ← collectExpr v.type
      for ctor in v.ctors do
        for ax in (← collectAxiomsMemo env cache ctor) do
          acc := acc.insert ax
      pure acc
    | none => pure {}
  let mut arr := #[]
  for ax in collected do
    arr := arr.push ax
  let result := arr.qsort Name.lt
  cache.modify (fun m => m.insert c result)
  return result

def hygiene (map : FileMap) (rules : Array String) : CoreM (Array Json × Array Json) := do
  let env ← getEnv
  let mut decls : Array (String × Name × Name × ConstantInfo) := #[]
  for (name, info) in env.constants.map₂ do
    let userName := privateToUserName name
    if userName.isInternalDetail || name.hasMacroScopes || isReservedName env name ||
        isAuxRecursor env name || isNoConfusion env name then
      continue
    if let .recInfo _ := info then
      continue
    decls := decls.push (toString userName, name, userName, info)
  decls := decls.qsort fun a b =>
    if a.1 != b.1 then a.1 < b.1 else Name.lt a.2.1 b.2.1
  let axiomCache ← IO.mkRef ({} : NameMap (Array Name))
  let mut messages := #[]
  let mut dependencies := #[]
  for (_, name, userName, info) in decls do
    let isAxiom := match info with
      | .axiomInfo _ => true
      | _ => false
    let customAxiom := isAxiom && rules.contains "leankeel.customAxiom"
    let unsafeDecl := info.isUnsafe && rules.contains "leankeel.unsafeDecl"
    let externDecl := isExtern env name && rules.contains "leankeel.externDecl"
    let implementedBy := if rules.contains "leankeel.implementedBy" then
      Lean.Compiler.getImplementedBy? env name else none
    let axioms ← if !isAxiom && rules.contains "leankeel.nonStandardAxiom" then
      let saved ← axiomCache.get
      tryCatchRuntimeEx (collectAxiomsMemo env axiomCache name) fun _ => do
        axiomCache.set saved
        pure #[]
    else pure #[]
    unless customAxiom || unsafeDecl || externDecl || implementedBy.isSome || !axioms.isEmpty do
      continue
    let (start, stop) ← match ← findDeclarationRanges? name with
      | some ranges => pure (map.ofPosition ranges.selectionRange.pos,
          map.ofPosition ranges.selectionRange.endPos)
      | none => pure (⟨0⟩, ⟨0⟩)
    let start := position map start
    let stop := position map stop
    if customAxiom then
      messages := messages.push (hygieneMessage "leankeel.customAxiom"
        s!"Declaration '{userName}' introduces a custom axiom." start stop)
    if unsafeDecl then
      messages := messages.push (hygieneMessage "leankeel.unsafeDecl"
        s!"Declaration '{userName}' is unsafe." start stop)
    if externDecl then
      messages := messages.push (hygieneMessage "leankeel.externDecl"
        s!"Declaration '{userName}' has an extern implementation." start stop)
    if let some impl := implementedBy then
      messages := messages.push (hygieneMessage "leankeel.implementedBy"
        s!"Declaration '{userName}' is implemented by '{privateToUserName impl}'." start stop)
    unless axioms.isEmpty do
      dependencies := dependencies.push (Json.mkObj [
        ("Name", toString userName), ("Start", start), ("End", stop),
        ("Axioms", toJson (axioms.map toString))])
  return (messages, dependencies)

def analyze (request : Request) : IO Json := do
  let requested ← IO.ofExcept (optionsOfJson request.options)
  let package := match request.setup with
    | some setup => setup.options.toOptions
    | none => {}
  let initial := package.mergeBy (fun _ _ value => value) requested
  let initial := Elab.async.setIfNotSet initial true
  let inputCtx := Parser.mkInputContext request.source request.fileName
  let map := inputCtx.fileMap
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← match request.setup with
    | some setup => do
      setup.dynlibs.forM Lean.loadDynlib
      processHeaderCore (HeaderSyntax.startPos header)
        (setup.imports?.getD (HeaderSyntax.imports header))
        (strictOr setup.isModule (HeaderSyntax.isModule header)) initial messages inputCtx
        (plugins := setup.plugins) (mainModule := setup.name) (package? := setup.package?)
        (arts := setup.importArts) (headerStx? := header)
    | none => processHeader header initial messages inputCtx
  if messages.hasErrors then
    let messages ← messages.toList.mapM (message map #[])
    return Json.mkObj [
      ("ProtocolVersion", protocolVersion),
      ("Messages", Json.arr messages.toArray),
      ("HygieneRules", toJson request.hygieneRules)]
  let package ← Lean.Language.Lean.reparseOptions package
  let requested ← Lean.Language.Lean.reparseOptions requested
  let options := package.mergeBy (fun _ _ value => value) requested
  let options := Elab.async.setIfNotSet options true
  let commandState := Command.mkState env messages options
  let commandState := { commandState with infoState.enabled := true }
  let state ← IO.processCommands inputCtx parserState commandState
  let known := state.commandState.infoState.trees.foldl
    (fun found tree => titles map tree found) #[]
  let messages ← state.commandState.messages.toList.mapM (message map known)
  let (hygieneMessages, dependencies) ← if request.hygieneRules.isEmpty then pure (#[], #[]) else
    (hygiene map request.hygieneRules).toIO' { fileName := request.fileName, fileMap := map }
      { env := state.commandState.env.setExporting false }
  return Json.mkObj [
    ("ProtocolVersion", protocolVersion),
    ("Messages", Json.arr (messages.toArray ++ hygieneMessages)),
    ("AxiomDependencies", Json.arr dependencies),
    ("HygieneRules", toJson request.hygieneRules)]

end Leankeel

unsafe def main : IO UInt32 := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let stdin ← IO.getStdin
  let line ← stdin.getLine
  match Json.parse line >>= Leankeel.Request.ofJson with
  | .error error =>
    IO.eprintln s!"invalid request: {error}"
    return 1
  | .ok request =>
    let result ← IO.withStdin Leankeel.nullStream <| IO.withStdout Leankeel.nullStream <|
      (Leankeel.analyze request).toBaseIO
    match result with
    | .ok result => IO.println result.compress
    | .error error =>
      IO.println (Json.mkObj [
        ("ProtocolVersion", Leankeel.protocolVersion),
        ("Error", toString error)]).compress
    return 0
