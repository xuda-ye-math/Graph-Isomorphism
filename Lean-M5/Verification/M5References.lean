import Lean.Environment
import Lean.PrivateName

/-!
# Validate declaration links in the outline and proof map

Read only the modules named by the two indexes. A successful lookup proves
that a declaration is defined in the specified module. This is a navigation
check. The statement, its relevance to the outline and the build evidence
remain separate questions. Keep historical alternatives outside the count
for the joint theorem.
-/

open Lean

namespace M5References

structure Link where
  key : String
  source : Name
  decl : Name

private def links (file : System.FilePath) (cards : Bool) : IO (Array Link) := do
  let lines ← IO.FS.lines file
  let mut result := #[]
  for line in lines[1:] do
    let fields := line.splitOn "\t"
    let (key, src, decl) ← if cards then do
        let [k, _, _, _, _, n, d, _, _] := fields |
          throw (IO.userError s!"Malformed proof card {line}")
        pure (k, n, d)
      else do
        let [_, k, f, d, _, _, _, _, _, _] := fields |
          throw (IO.userError s!"Malformed outline entry {line}")
        if !f.isEmpty && !f.endsWith ".lean" then
          throw (IO.userError s!"Expected a Lean source at {k}")
        pure (k, ((f.dropEnd 5).toString.replace "/" "."), d)
    if src.isEmpty && decl.isEmpty && !cards then continue
    if src.isEmpty || decl.isEmpty then throw (IO.userError s!"Missing link at {key}")
    result := result.push ⟨key,src.toName,decl.toName⟩
  if result.isEmpty then throw (IO.userError s!"Empty index {file}")
  return result

private def declarations (file : System.FilePath) : IO NameSet := do
  let privateFile := OLeanLevel.private.adjustFileName file
  let parts ← if ← privateFile.pathExists then
      readModuleDataParts #[file,OLeanLevel.server.adjustFileName file,privateFile]
    else readModuleDataParts #[file]
  let some (data, _) := parts.back? | throw (IO.userError s!"Missing module data in {file}")
  return data.constNames.foldl (fun names n => names.insert (privateToUserName n)) {}

def check (lib : System.FilePath) (manifest pp cards : System.FilePath) : IO Unit := do
  let mut closure : NameSet := {}
  for line in ← IO.FS.lines manifest do
    closure := closure.insert line.toName
  let mut names : Std.HashMap Name NameSet := {}
  let mut errors := 0
  for (table, isMap) in [(pp,false),(cards,true)] do
    let items ← links table isMap
    let mut count := 0
    for ref in items do
      let inside := closure.contains ref.source
      if inside then count := count + 1
      if isMap && !inside then throw (IO.userError s!"Proof card outside closure: {ref.key}")
      if !names.contains ref.source then
        let dir := if inside then lib else ".lake/build/lib/lean"
        let path := modToFilePath dir ref.source "olean"
        names := names.insert ref.source (← declarations path)
      unless (names[ref.source]?).any (·.contains ref.decl) do
        IO.eprintln s!"Unresolved: {ref.key} {ref.source} {ref.decl}"
        errors := errors + 1
    IO.println s!"{table} has {items.size} links, {count} inside the audit and {items.size-count} supplementary."
  unless errors == 0 do throw (IO.userError s!"{errors} unresolved declaration references")
  IO.println "All indexed names occur in the specified modules."
end M5References

def main (args : List String) : IO Unit := do
  let [lib, manifest, pp, cards] := args |
    throw (IO.userError "Expected library directory, module list, outline TSV and card TSV")
  M5References.check lib manifest pp cards
