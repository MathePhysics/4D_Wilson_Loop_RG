module

public import CoreLean.RetainedMinimalOrbitUniform
public import CoreLean.RetainedCriticalRegularUniform

@[expose] public section

/-! The minimal orbit on the common grid. -/

namespace CoreLean.RetainedVariational

open Lattices
open scoped Matrix.Norms.L2Operator

/-- The uniform minimal-orbit theorem with the physical regularity
improvement applied on its chosen common grid. -/
theorem retained_minimal_orbit {N : ℕ} [NeZero N] {G : GaugeGroup N}
    (T : SeqDom) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) :
    ∃ (m₁ R₁ : ℕ) (ρs c₄ cBox Cpf c₅ a₅ cb CJ B₅ C₃ : ℝ),
      RetainedMinimalOrbitTheorem hG T.L m₁ R₁ ρs c₄ cBox Cpf c₅ a₅ cb CJ B₅ C₃
        InteriorSchauder.CI :=
  retained_minimal_orbit_of_critical_regular_family T hG hGc hconn
    (retained_critical_regular_at_least T hG hGc hconn)

end CoreLean.RetainedVariational
