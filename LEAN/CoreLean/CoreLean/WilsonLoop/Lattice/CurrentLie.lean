module

public import CoreLean.Hessian
public import CoreLean.LatticeKappa

@[expose] public section

/-!
# The curvature and the current of a gauge field lie in `𝔤`

At a real lattice spacing `a`, the curvature `F(U)` and the current `J(U)` of a configuration `U`
with values in a gauge group `G` take values in the Lie algebra `𝔤` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, the remark after `def:current`, with `lem:norms`(iv)).
The file imports upstream's library only.

## Main statements

* `CoreLean.WilsonLoop.curv_mem_lie_of_isGField`: the curvature of a gauge field lies in `𝔤`.
* `CoreLean.WilsonLoop.current_mem_lie_of_isGField`: the current of a gauge field lies in `𝔤`.

## References

* Core, `def:current` and the remark after it, `lem:norms`(iv).
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N}

/-- **At a real spacing the curvature of a gauge field with values in `G` lies in `𝔤`** (Core,
the remark after `def:current`: "its values lie in `𝔤^c`, and in `𝔤` if `𝐔` is a gauge field, by
Lemma `lem:norms`(iv)"). -/
theorem curv_mem_lie_of_isGField (hG : G.LieInput) {a : ℂ} (ha : a.im = 0) {U : Config N n}
    (hU : LatticeKappa.IsGField G U) (μ ν : Fin 4) (x : Site n) :
    curv a hG U μ ν x ∈ G.lie := by
  have hreal : (a ^ 2)⁻¹ = (((a.re ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [show a = (a.re : ℂ) from Complex.ext rfl (by simp [ha])]
    push_cast
    simp
  rw [curv, hreal]
  exact G.smul_mem_lie (proj_mem_lie hG (imW_herm (plaq_mem_unitary hU.gauge μ ν x))) _

/-- **At a real spacing the current of a gauge field with values in `G` lies in `𝔤`** (Core,
the remark after `def:current`; `lem:norms`(iv)): the backward differences of the curvature are
formed with `Ad` of the values of the field and with the real number `a⁻¹`. -/
theorem current_mem_lie_of_isGField (hG : G.LieInput) {a : ℂ} (ha : a.im = 0) {U : Config N n}
    (hU : LatticeKappa.IsGField G U) (μ : Fin 4) (x : Site n) :
    current a hG U μ x ∈ G.lie := by
  have hreal : a⁻¹ = ((a.re⁻¹ : ℝ) : ℂ) := by
    rw [show a = (a.re : ℂ) from Complex.ext rfl (by simp [ha])]
    simp
  refine hG.sum_mem _ fun ν _ ↦ ?_
  split_ifs
  · rw [Dbw, hreal]
    exact G.smul_mem_lie (hG.sub_mem (GaugeGroup.Ad_mem_lie (hU.val_mem _)
      (curv_mem_lie_of_isGField hG ha hU _ _ _)) (curv_mem_lie_of_isGField hG ha hU _ _ _)) _
  · exact G.zero_mem_lie

end WilsonLoop

end CoreLean
