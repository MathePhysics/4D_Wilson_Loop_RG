module

public import CoreLean.WilsonLoop.Core.BlochPairTrace

/-!
# The trace on a block, from a family regular on the whole space

The operator of a step is regular in the background and the current only on the blocks `𝒪 ≠ ℤψ` of
the cosets (Supplement `S-sec:symbols`, "Cosets").  If on the block of the character `χ` it agrees
near `0` with a family `R` which is of class `C²` on the whole space, the trace of `χ` in the second
derivative of the log determinant is that of `R`, without a restriction to the block.

## Main statements

* `blochPairTrace_eq_fibreOneLoopForm`.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-prop:current-terms`(b)–(d), `S-eq:theta-trace`.
-/

@[expose] public section

open Filter Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {H V W X Y : Type*} [AddCommGroup H] [Fintype H] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {ρ : Representation ℝ (Multiplicative H) V}
  {σ : Representation ℂ (Multiplicative H) W} {e : RealForm V W} {ψ : AddChar H ℂ}

/-- **The trace of a character from a regular family** (Supplement `S-eq:theta-trace`): along the
directions `ι`, where on the block of `χ` the family `A` agrees near `0` with the family `R` of
class `C²`, which with `b` commutes with the kernel of `ψ`. -/
theorem blochPairTrace_eq_fibreOneLoopForm (hρσ : e.IsComplexification ρ σ)
    {A : X → Module.End ℝ V} {χ : AddChar H ℂ} {b : V →L[ℝ] V} (ι : Y →L[ℝ] X) {R : Y → V →L[ℝ] V}
    (hb : ρ.IsKerIntertwining ρ ψ (b : V →ₗ[ℝ] V))
    (hA : ∀ v ∈ ρ.blochBlock ψ (ψ.blochPair χ), AnalyticAt ℝ (fun x ↦ A x v) 0)
    (hR : ContDiffAt ℝ 2 R 0)
    (hk : ∀ᶠ y in 𝓝 0, ρ.IsKerIntertwining ρ ψ (R y : V →ₗ[ℝ] V))
    (he : ∀ᶠ y in 𝓝 0, ∀ v ∈ ρ.blochBlock ψ (ψ.blochPair χ), A (ι y) v = R y v) (u v : Y) :
    blochPairTrace ρ σ e ψ A b χ (ι u) (ι v) =
      fibreOneLoopForm σ e χ b (fderiv ℝ R 0) (fderiv ℝ (fderiv ℝ R) 0) u v := by
  set F := blochPairFamily ρ ψ A (ψ.blochPair χ)
  set Q := LinearMap.toContinuousLinearMap (ρ.realBlochProj ψ (ψ.blochPair χ))
  set T := (ContinuousLinearMap.compL ℝ V V V).flip Q
  have hF : ContDiffAt ℝ 2 F (ι 0) := by
    rw [map_zero]
    exact (analyticAt_blochPairFamily hA).contDiffAt
  have hFR : (fun y ↦ F (ι y)) =ᶠ[𝓝 0] fun y ↦ T (R y) := by
    filter_upwards [he] with y hy
    exact ContinuousLinearMap.ext fun z ↦ hy _ ⟨z, rfl⟩
  have h₁ (w) : fderiv ℝ F 0 (ι w) = T (fderiv ℝ R 0 w) := by
    have h := ((hF.differentiableAt two_ne_zero).hasFDerivAt.comp 0 ι.hasFDerivAt).fderiv
    rw [map_zero] at h
    refine (congr($h w)).symm.trans ((congr($(hFR.fderiv_eq) w)).trans ?_)
    exact T.fderiv_comp_left_apply (hR.differentiableAt two_ne_zero) w
  have h₂ : fderiv ℝ (fderiv ℝ F) 0 (ι u) (ι v) = T (fderiv ℝ (fderiv ℝ R) 0 u v) := by
    have h := ι.fderiv_fderiv_comp_right_apply hF u v
    rw [map_zero] at h
    refine h.symm.trans ((congr($(hFR.fderiv.fderiv_eq) u v)).trans ?_)
    exact T.fderiv_fderiv_comp_left_apply hR u v
  have h := blochPairTrace_eq_sub hρσ (A := A) (b := b) (M₂ := fderiv ℝ (fderiv ℝ R) 0 u v) hb
    (isKerIntertwining_fderiv hR hk v) (h₁ u) (h₁ v) h₂
  rw [h, fibreOneLoopForm_apply]
  rfl

end CoreLean.WilsonLoop
