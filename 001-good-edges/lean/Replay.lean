import Lean.Replay
import Lean.Util.Path
open Lean

-- Read the project's proof terms, then re-check them in an environment that
-- initially imports only the Mathlib modules listed by Core.lean.
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := #[`Core, `Graph, `Cyclic, `Energy, `Rectangle, `Levels, `Exact,
                   `Potential, `Cover, `Estimates, `Aggregate, `GoodEdges]
  let src ← importModules #[{module := `GoodEdges}] {} 0
  let mut extras : Std.HashMap Name ConstantInfo := {}
  let mut direct : Array Import := #[]
  let mut count := 0
  let mut skipped := 0
  for name in src.header.moduleNames, data in src.header.moduleData do
    if modules.contains name then
      if name == `Core then direct := data.imports
      count := count + 1
      for c in data.constants do
        -- Compiler-only specializations have no logical role. The fresh
        -- kernel environment receives none of these declarations.
        if c.isUnsafe || c.isPartial then
          skipped := skipped + 1
          continue
        if let .axiomInfo _ := c then
          throw (IO.userError s!"Unexpected project axiom {c.name}")
        if c.getUsedConstantsAsSet.contains `sorryAx then
          throw (IO.userError s!"Proof hole in {c.name}")
        extras := extras.insert c.name c
  unless count == modules.size && !direct.isEmpty do
    throw (IO.userError "Missing project modules")
  let base ← importModules direct {} 0
  for name in modules do
    if base.header.moduleNames.contains name then
      throw (IO.userError s!"Project module already present: {name}")
  IO.println s!"Project modules: {count}. Logical declarations: {extras.size}. Excluded compiler-only declarations: {skipped}."
  IO.println s!"Kernel replay from {direct.size} direct external imports."
  let result ← Environment.replay extras base
  for name in #[`GoodEdges.theorem_one, `GoodEdges.theorem_two,
                `GoodEdges.exact_range, `GoodEdges.eighteen, `GoodEdges.thirtyFour,
                `GoodEdges.sixtySix, `GoodEdges.example8196] do
    unless result.contains name && !base.contains name do
      throw (IO.userError s!"Missing theorem {name}")
    IO.println s!"Replayed {name}"
  IO.println "Kernel replay passed."
