module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Unitary.ArgSelfAdjoint
public import CoreLean.WilsonLoop.GaugeGroup.LieSpace

@[expose] public section

/-!
# The logarithm `(1/i) log` of the gauge group is covariant

The chart `logChart : G → 𝔤` of `GaugeGroup.LieSpace`, the projection onto `𝔤` of the argument
`arg W` of the unitary `W` (`(1/i) log W` near `1`), is covariant under the adjoint action:
`(1/i) log (w W w⁻¹) = Ad_w (1/i) log W` for `w ∈ G`, at every `W ∈ G`.  The argument is natural
under the conjugation by the unitary `w` (`Unitary.argSelfAdjoint_conj`), and the projection onto
`𝔤` commutes with `Ad_w` (`LieSpace.proj_Ad`).  This is the covariance of the logarithm which
Core `lem:logarithm` and the remark after `def:polarisation` use with the constant gauge
transformations.

## Main statements

* `CoreLean.GaugeGroup.LieSpace.logChart_conj`: `(1/i) log (w W w⁻¹) = Ad_w (1/i) log W`.

## References

* Core `lem:logarithm`, `lem:norms`(iii), the remark after `def:polarisation`.
-/

noncomputable section

namespace CoreLean.GaugeGroup.LieSpace

open Matrix

open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- **The logarithm is covariant**: `(1/i) log (w W w⁻¹) = Ad_w (1/i) log W` for `w, W ∈ G`
(Core `lem:logarithm`(i), `log(u W u⁻¹) = Ad_u log W`, there for `‖u W u⁻¹ - 1‖ < 1`; here at every
`W ∈ G`, `logChart` being defined on all of `G`; `Unitary.argSelfAdjoint_conj`, `proj_Ad`). -/
theorem logChart_conj (w W : G.carrier) :
    logChart hG (w * W * w⁻¹) = adHom hG w (logChart hG W) := by
  have hw : ((((w : (Matrix (Fin N) (Fin N) ℂ)ˣ))⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ) =
      star ((w : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) :=
    Units.inv_eq_of_mul_eq_one_right (mem_unitaryGroup_iff.1 (G.unitary _ w.2))
  rw [logChart_eq_proj, logChart_eq_proj, adHom_apply, ← proj_Ad w.2]
  congr 1
  have hu : (⟨((w * W * w⁻¹ : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ),
        G.unitary _ (w * W * w⁻¹).2⟩ : _root_.unitary (Matrix (Fin N) (Fin N) ℂ)) =
      ⟨_, G.unitary _ w.2⟩ * ⟨_, G.unitary _ W.2⟩ * star ⟨_, G.unitary _ w.2⟩ :=
    Subtype.ext (by simp [hw])
  rw [hu, Unitary.argSelfAdjoint_conj, Ad, hw]

end CoreLean.GaugeGroup.LieSpace
