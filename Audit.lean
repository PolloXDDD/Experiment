import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Generality
import FiniteEvidence
import Semantics
import Checks

/- Check the transitive dependencies of the project's theorems.
   The only permitted axioms are the three standard Lean foundations below. -/
open Lean

set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Quot.sound, ``Classical.choice]
  let mut modules := 0
  let mut count := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    unless [`Lean, `Std, `Init].contains name.getRoot do
      modules := modules + 1
      for decl in data.constants do
        -- Compiler-only specializations are marked unsafe and cannot
        -- participate in kernel proofs. Audit every logical declaration.
        unless decl.isUnsafe do
          if decl.isTheorem then
            count := count + 1
          for ax in ← collectAxioms decl.name do
            unless allowed.contains ax do
              throwError "{decl.name} depends on the unexpected axiom {ax}"
  logInfo m!"Audited {count} theorem declarations in {modules} project modules."
