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
  /-- The setup as received, which identifies the environment that the header produces. -/
  setupJson : Json := .null
  hygieneRules : Array String := #[]
  collectAxioms : Bool := false

def Request.ofJson (json : Json) : Except String Request := do
  let version ← json.getObjValAs? Nat "ProtocolVersion"
  if version != protocolVersion then
    throw s!"unsupported protocol version {version} (expected {protocolVersion})"
  let fileName ← json.getObjValAs? String "FileName"
  let source ← json.getObjValAs? String "Source"
  let options := (json.getObjVal? "Options").toOption.getD (Json.mkObj [])
  let setupJson := (json.getObjVal? "Setup").toOption.getD .null
  let setup ← match setupJson with
    | .null => pure none
    | value => some <$> fromJson? value
  let hygieneRules ← match json.getObjVal? "HygieneRules" with
    | .error _ => pure #[]
    | .ok value => fromJson? value
  let collectAxioms ← match json.getObjVal? "CollectAxioms" with
    | .error _ => pure false
    | .ok value => fromJson? value
  return { fileName, source, options, setup, setupJson, hygieneRules, collectAxioms }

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

private structure AxiomTarjanState where
  nextIdx : Nat := 0
  indices : NameMap Nat := {}
  onStack : NameSet := {}
  stack : Array Name := #[]

partial def collectAxiomsMemo (env : Environment) (cache : IO.Ref (NameMap (Array Name)))
    (root : Name) : CoreM (Array Name) := do
  if let some axs := (← cache.get).find? root then
    return axs
  if (env.getModuleIdxFor? root).isSome then
    let axs ← collectAxioms root
    cache.modify (fun m => m.insert root axs)
    return axs
  let mergeArray (s : NameSet) (axs : Array Name) : NameSet :=
    axs.foldl (init := s) fun acc ax => acc.insert ax
  let mergeSet (a b : NameSet) : NameSet :=
    b.foldl (init := a) fun acc ax => acc.insert ax
  let rec visit (c : Name) : StateT AxiomTarjanState CoreM (Nat × NameSet) := do
    let st ← get
    let idx := st.nextIdx
    set { st with
      nextIdx := idx + 1
      indices := st.indices.insert c idx
      onStack := st.onStack.insert c
      stack := st.stack.push c }
    let mut lowlink := idx
    let mut acc : NameSet := {}
    let stepEdge (u : Name) (low : Nat) (cur : NameSet) :
        StateT AxiomTarjanState CoreM (Nat × NameSet) := do
      if let some axs := (← cache.get).find? u then
        return (low, mergeArray cur axs)
      if (env.getModuleIdxFor? u).isSome then
        let axs ← collectAxioms u
        cache.modify (fun m => m.insert u axs)
        return (low, mergeArray cur axs)
      let st ← get
      match st.indices.find? u with
      | none =>
        let (uLow, uAxs) ← visit u
        return (Nat.min low uLow, mergeSet cur uAxs)
      | some uIdx =>
        if st.onStack.contains u then
          return (Nat.min low uIdx, cur)
        else
          return (low, cur)
    let stepExpr (e : Expr) (low : Nat) (cur : NameSet) :
        StateT AxiomTarjanState CoreM (Nat × NameSet) := do
      let mut low := low
      let mut cur := cur
      for u in e.getUsedConstants do
        (low, cur) ← stepEdge u low cur
      return (low, cur)
    match env.checked.get.find? c with
    | some (.axiomInfo v) =>
      acc := acc.insert c
      (lowlink, acc) ← stepExpr v.type lowlink acc
    | some (.defnInfo v) =>
      (lowlink, acc) ← stepExpr v.type lowlink acc
      (lowlink, acc) ← stepExpr v.value lowlink acc
    | some (.thmInfo v) =>
      (lowlink, acc) ← stepExpr v.type lowlink acc
      (lowlink, acc) ← stepExpr v.value lowlink acc
    | some (.opaqueInfo v) =>
      (lowlink, acc) ← stepExpr v.type lowlink acc
      (lowlink, acc) ← stepExpr v.value lowlink acc
    | some (.quotInfo _) => pure ()
    | some (.ctorInfo v) =>
      (lowlink, acc) ← stepExpr v.type lowlink acc
    | some (.recInfo v) =>
      (lowlink, acc) ← stepExpr v.type lowlink acc
    | some (.inductInfo v) =>
      (lowlink, acc) ← stepExpr v.type lowlink acc
      for ctor in v.ctors do
        (lowlink, acc) ← stepEdge ctor lowlink acc
    | none => throwError "unknown constant '{privateToUserName c}'"
    if lowlink == idx then
      let result := acc.toArray.qsort Name.lt
      let mut st ← get
      let mut done := false
      while !done do
        match st.stack.back? with
        | some top =>
          st := { st with
            stack := st.stack.pop
            onStack := st.onStack.erase top }
          cache.modify (fun m => m.insert top result)
          if top == c then
            done := true
        | none =>
          done := true
      set st
    return (lowlink, acc)
  let _ ← (visit root).run' {}
  return ((← cache.get).find? root).getD #[]

/-- Whether `impl` is the implementation that Lean generates for the `ctorIdx` of an inductive type.
A declaration in the source has a range, and a generated one has none. -/
def isGeneratedCtorIdxImpl (env : Environment) (name impl : Name) : CoreM Bool := do
  let .str parent "ctorIdx" := name | return false
  let some (.inductInfo _) := env.find? parent | return false
  return impl == .str name "_impl" && (← findDeclarationRanges? name).isNone &&
    (← findDeclarationRanges? impl).isNone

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
    let mut implementedBy := if rules.contains "leankeel.implementedBy" then
      Lean.Compiler.getImplementedBy? env name else none
    if let some impl := implementedBy then
      if ← isGeneratedCtorIdxImpl env name impl then
        implementedBy := none
    let (axioms, failure) ← if !isAxiom && rules.contains "leankeel.nonStandardAxiom" then
      let saved ← axiomCache.get
      tryCatchRuntimeEx (return (← collectAxiomsMemo env axiomCache name, none)) fun error => do
        axiomCache.set saved
        return (#[], some (← error.toMessageData.toString))
    else pure (#[], none)
    unless customAxiom || unsafeDecl || externDecl || implementedBy.isSome || !axioms.isEmpty ||
        failure.isSome do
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
    if let some reason := failure then
      messages := messages.push (hygieneMessage "leankeel.nonStandardAxiom"
        s!"The axiom dependencies of declaration '{userName}' could not be determined: {reason}."
        start stop)
    unless axioms.isEmpty do
      dependencies := dependencies.push (Json.mkObj [
        ("Name", toString userName), ("Start", start), ("End", stop),
        ("Axioms", toJson (axioms.map toString))])
  return (messages, dependencies)

/-- The axioms used or declared by any declaration that the file adds, or why they are unknown. -/
def fileAxioms : CoreM (String × Json) := do
  let env ← getEnv
  let cache ← IO.mkRef ({} : NameMap (Array Name))
  tryCatchRuntimeEx (do
    let mut found : NameSet := {}
    for (name, _) in env.constants.map₂ do
      for used in ← collectAxiomsMemo env cache name do
        found := found.insert used
    return ("Axioms", toJson ((found.toArray.qsort Name.lt).map toString)))
    fun error => return ("AxiomsError", toJson (← error.toMessageData.toString))

/-- The environment imported for a header, reused by later requests with the same header. -/
structure Imported where
  key : String
  env : Environment
  messages : MessageLog

def restart : Json :=
  Json.mkObj [("ProtocolVersion", protocolVersion), ("Restart", true)]

def analyze (imported : IO.Ref (Option Imported)) (request : Request) : IO Json := do
  let requested ← IO.ofExcept (optionsOfJson request.options)
  let package := match request.setup with
    | some setup => setup.options.toOptions
    | none => {}
  let initial := package.mergeBy (fun _ _ value => value) requested
  let initial := Elab.async.setIfNotSet initial true
  let inputCtx := Parser.mkInputContext request.source request.fileName
  let map := inputCtx.fileMap
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let key := (Json.arr #[request.fileName, request.options, request.setupJson,
    String.Pos.Raw.extract request.source 0 parserState.pos]).compress
  if let some previous ← imported.get then
    -- Module initializers run once per process, so another header needs a fresh process.
    if previous.key != key then return restart
  let (env, messages) ← match ← imported.get, request.setup with
    | some previous, _ => pure (previous.env, previous.messages)
    | none, some setup => do
      setup.dynlibs.forM Lean.loadDynlib
      processHeaderCore (HeaderSyntax.startPos header)
        (setup.imports?.getD (HeaderSyntax.imports header))
        (strictOr setup.isModule (HeaderSyntax.isModule header)) initial messages inputCtx
        (plugins := setup.plugins) (mainModule := setup.name) (package? := setup.package?)
        (arts := setup.importArts) (headerStx? := header)
    | none, none => processHeader header initial messages inputCtx
  imported.set (some { key, env, messages })
  let noAxioms := if request.collectAxioms then [("Axioms", Json.arr #[])] else []
  if messages.hasErrors then
    let messages ← messages.toList.mapM (message map #[])
    return Json.mkObj <| [
      ("ProtocolVersion", toJson protocolVersion),
      ("Messages", Json.arr messages.toArray),
      ("HygieneRules", toJson request.hygieneRules)] ++ noAxioms
  let package ← Lean.Language.Lean.reparseOptions package
  let requested ← Lean.Language.Lean.reparseOptions requested
  let options := package.mergeBy (fun _ _ value => value) requested
  let options := Elab.async.setIfNotSet options true
  let commandState := Command.mkState env messages options
  let commandState := { commandState with infoState.enabled := true }
  -- IO.processCommands joins registered Elab.async snapshot tasks before returning state.
  let state ← IO.processCommands inputCtx parserState commandState
  let known := state.commandState.infoState.trees.foldl
    (fun found tree => titles map tree found) #[]
  let messages ← state.commandState.messages.toList.mapM (message map known)
  let context : Core.Context := { fileName := request.fileName, fileMap := map }
  let coreState : Core.State := { env := state.commandState.env.setExporting false }
  let (hygieneMessages, dependencies) ← if request.hygieneRules.isEmpty then pure (#[], #[]) else
    (hygiene map request.hygieneRules).toIO' context coreState
  let axioms ← if request.collectAxioms then
    pure [← fileAxioms.toIO' context coreState] else pure []
  return Json.mkObj <| [
    ("ProtocolVersion", toJson protocolVersion),
    ("Messages", Json.arr (messages.toArray ++ hygieneMessages)),
    ("AxiomDependencies", Json.arr dependencies),
    ("HygieneRules", toJson request.hygieneRules)] ++ axioms

/-- Prints a reply on a line of its own, even after unterminated output of an initializer. -/
def reply (json : Json) : IO Unit := do
  let stdout ← IO.getStdout
  stdout.putStr s!"\n{json.compress}\n"
  stdout.flush

/-- Answers one JSON request per line until standard input ends or a request fails. -/
partial def serve (stdin : IO.FS.Stream) (imported : IO.Ref (Option Imported)) : IO UInt32 := do
  let line ← stdin.getLine
  if line.isEmpty then return 0
  match Json.parse line >>= Request.ofJson with
  | .error error =>
    IO.eprintln s!"invalid request: {error}"
    return 1
  | .ok request =>
    let result ← IO.withStdin nullStream <| IO.withStdout nullStream <|
      (analyze imported request).toBaseIO
    match result with
    | .ok result =>
      reply result
      serve stdin imported
    | .error error =>
      reply (Json.mkObj [("ProtocolVersion", protocolVersion), ("Error", toString error)])
      return 0

end Leankeel

unsafe def main (args : List String) : IO UInt32 := do
  if args == ["--lean-version"] then
    IO.println Lean.versionString
    return 0
  enableInitializersExecution
  initSearchPath (← findSysroot)
  Leankeel.serve (← IO.getStdin) (← IO.mkRef none)
