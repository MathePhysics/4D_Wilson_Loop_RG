/-
`#assert_standard_axioms n₁ n₂ …`: fails unless every listed declaration depends, transitively, only on the three
standard axioms `propext`, `Classical.choice`, and `Quot.sound` (`Lean.collectAxioms`), so that a `sorryAx` or a new
axiom anywhere below a registered result breaks the audit instead of being printed.
-/
import Lean

open Lean Elab Command

namespace CoreLean
namespace Audit

/-- The axioms a proved result may use. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `#assert_standard_axioms n₁ n₂ …` fails unless every `nᵢ` depends only on the standard axioms. -/
elab "#assert_standard_axioms" ids:(ppSpace ident)+ : command => do
  let mut bad : Array MessageData := #[]
  for id in ids do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let axs ← collectAxioms n
    let extra := axs.filter (· ∉ standardAxioms)
    unless extra.isEmpty do
      bad := bad.push m!"{n} depends on {extra.toList}"
  unless bad.isEmpty do
    throwError m!"non-standard axioms:{indentD (MessageData.joinSep bad.toList Format.line)}"

end Audit
end CoreLean
