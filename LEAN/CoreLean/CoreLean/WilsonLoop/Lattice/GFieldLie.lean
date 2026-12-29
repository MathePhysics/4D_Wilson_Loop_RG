module

public import CoreLean.Differences
public import CoreLean.LatticeKappa

/-!
# Gauge fields with values in `G` and the Lie algebra `𝔤`

At a real lattice spacing `a`, the covariant differences `D_U ψ` of a function `ψ` with values in
`𝔤` by a gauge field `U` with values in `G` have their values in `𝔤` (Core
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:differences`: they are formed with `Ad` of the
values of the field and the real number `a⁻¹`), and the moved field `e^{iaA} U` by a field `A`
with values in `𝔤` has its values in `G` (`eq:moved-pair`).

## Main statements

* `CoreLean.LatticeKappa.IsGField.D0_mem_lie`: the covariant differences of a function with values
  in `𝔤`, at a real spacing, have their values in `𝔤`.
* `CoreLean.LatticeKappa.IsGField.expMul`: the moved field `e^{iaA} U`, at a real spacing, has its
  values in `G`.

TODO(move): these belong next to `CoreLean.WilsonLoop.current_mem_lie_of_isGField` in
`WilsonLoop/Lattice/CurrentLie.lean`, which is imported by upstream's library, so that an edit of it
rebuilds the whole closure; move them there when it is next edited.
-/

@[expose] public section

open Complex

namespace CoreLean

namespace LatticeKappa

variable {N n : ℕ} {G : GaugeGroup N} {U : Config N n}

namespace IsGField

/-- **At a real spacing the covariant differences of a function with values in `𝔤` by a gauge
field with values in `G` have their values in `𝔤`** (Core `def:differences`). -/
theorem D0_mem_lie (hU : IsGField G U) (hG : G.LieInput) (a : ℝ) {ψ : Form0 N n}
    (hψ : ∀ x, ψ x ∈ G.lie) (μ : Fin 4) (x : Site n) : D0 (a : ℂ) U ψ μ x ∈ G.lie := by
  rw [D0, Dfw, ← Complex.ofReal_inv]
  exact G.smul_mem_lie (hG.sub_mem (GaugeGroup.Ad_mem_lie (hU μ x) (hψ _)) (hψ x)) _

/-- **At a real spacing the moved field `e^{iaA} U` of a gauge field with values in `G` by a field
with values in `𝔤` has its values in `G`** (Core `eq:moved-pair`). -/
theorem expMul (hU : IsGField G U) (a : ℝ) {A : Form1 N n}
    (hA : ∀ μ x, A μ x ∈ G.lie) : IsGField G (CoreLean.expMul (a : ℂ) A U) := fun μ x ↦
  G.carrier.mul_mem ((hA μ x).2 a) (hU μ x)

end IsGField

end LatticeKappa

end CoreLean
