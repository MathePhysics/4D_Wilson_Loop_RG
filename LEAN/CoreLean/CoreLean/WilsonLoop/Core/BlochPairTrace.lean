module

public import CoreLean.WilsonLoop.Core.BlochFibreIntegrandFibres
public import CoreLean.WilsonLoop.Core.PolarisationSum
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.LinearMap
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.InnerApply
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.WeakSecond
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochPairOperators
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.RealBlochProjKer

/-!
# Fibre traces of a family analytic only on the nonzero Bloch blocks

## Main definitions

* `blochPairFamily` restricts the input of the family of operators to one real Bloch
  block before taking derivatives.
* `blochPairTrace` is the one-loop form of this family at an internal character.

## Main statements

* `contDiffAt_log_det_blochBlockMap`: the log determinant of a block is of class `C²`.
* `polarisation_log_det_blochBlockMap_eq_sum_blochPairTrace` evaluates the second
  derivative on a block by summing the traces of its characters.
* `polarisation_log_det_sub_eq_sum_blochPairTrace` subtracts the determinant at zero
  current. It suffices that the first vector is in the current direction.
* `contDiffAt_sum_log_det_blochBlockMap_of_analyticAt`,
  `polarisation_sum_log_det_blochBlockMap_eq_sum_blochPairTrace`,
  `sum_polarisation_log_det_sub_eq_sum_blochPairTrace`: the same for a set of pairs of cosets, with
  one sum over the characters of the pairs.
* `blochPairTrace_eq_sub`: the trace of a character, where the derivatives of the family on the
  block are restrictions of operators commuting with the kernel of `ψ`.
* `fderiv_blochPairFamily_eq`, `fderiv_fderiv_blochPairFamily_eq`: these derivatives are read off
  from the matrix elements on the block, along a line of directions.

## Implementation notes

The step operator of the current is analytic on the blocks of the pairs `{𝒪, -𝒪}` with `𝒪 ≠ ℤψ`
only.  The projection onto the block acts before the family, so the derivatives of the restricted
family exist, while the compression of the family to the block is unchanged.

## References

Supplement `S-sec:symbols` (cosets), `S-prop:current-terms` (b)–(d), `S-eq:theta-trace`.
-/

@[expose] public section

open Filter Finset Representation Module
open scoped Topology InnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

variable {H V W X : Type*} [AddCommGroup H] [Fintype H] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] [NormedAddCommGroup X] [NormedSpace ℝ X]
  (ρ : Representation ℝ (Multiplicative H) V) (σ : Representation ℂ (Multiplicative H) W)
  (e : RealForm V W) (ψ : AddChar H ℂ)

/-- Restriction on the right to the block of a pair of cosets (`S-sec:symbols`).
On this block the values are unchanged, even if the family is singular elsewhere. -/
def blochPairFamily (A : X → Module.End ℝ V)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ)) (x : X) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap (A x ∘ₗ ρ.realBlochProj ψ O)

/-- The second derivative of the log determinant at a character (`S-eq:theta-trace`),
with `b` in the place of the inverse at zero. The two terms of `fibreOneLoopForm`
are `tr_χ(b A'')` and `-tr_χ(b A' b A')`. -/
def blochPairTrace (A : X → Module.End ℝ V) (b : V →L[ℝ] V) (χ : AddChar H ℂ) :
    X →L[ℝ] X →L[ℝ] ℂ :=
  fibreOneLoopForm σ e χ b (fderiv ℝ (blochPairFamily ρ ψ A (ψ.blochPair χ)) 0)
    (fderiv ℝ (fderiv ℝ (blochPairFamily ρ ψ A (ψ.blochPair χ))) 0)

variable {ρ σ e ψ} {A : X → Module.End ℝ V}
  {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ)}

/-- Analyticity on the block suffices for differentiating the restricted family. -/
theorem analyticAt_blochPairFamily
    (h : ∀ v ∈ ρ.blochBlock ψ O, AnalyticAt ℝ (fun x ↦ A x v) 0) :
    AnalyticAt ℝ (blochPairFamily ρ ψ A O) 0 :=
  analyticAt_toContinuousLinearMap_iff.2 fun v ↦ h _ ⟨v, rfl⟩

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- Compression to the same block forgets the projection on the right. -/
theorem blochBlockMap_blochPairFamily (x : X) :
    blochBlockMap ρ ρ ψ (blochPairFamily ρ ψ A O x : V →ₗ[ℝ] V) O =
      blochBlockMap ρ ρ ψ (A x) O := by
  ext1 v
  change (ρ.blochBlock ψ O).subtype.adjoint (A x (ρ.realBlochProj ψ O v)) = _
  rw [mem_blochBlock_iff.1 v.property]
  rfl

omit [NormedSpace ℝ X] in
/-- On the block, the inverse of `A 0` inverts the restricted family at the origin. -/
theorem blochBlockMapL_ringInverse_mul_blochPairFamily_zero
    (hk : ρ.IsKerIntertwining ρ ψ (A 0)) (hu : IsUnit (A 0)) :
    ρ.blochBlockMapL ψ O (Ring.inverse (LinearMap.toContinuousLinearMap (A 0)) *
      blochPairFamily ρ ψ A O 0) = 1 := by
  have hF : ρ.IsKerIntertwining ρ ψ (blochPairFamily ρ ψ A O 0 : V →ₗ[ℝ] V) :=
    hk.comp (isKerIntertwining_realBlochProj ρ ψ O)
  have hkB : ρ.IsKerIntertwining ρ ψ (LinearMap.toContinuousLinearMap (A 0) : V →ₗ[ℝ] V) := hk
  have hB : IsUnit (LinearMap.toContinuousLinearMap (A 0)) :=
    hu.map (Module.End.toContinuousLinearMap _)
  have he : ρ.blochBlockMapL ψ O (blochPairFamily ρ ψ A O 0) =
      ρ.blochBlockMapL ψ O (LinearMap.toContinuousLinearMap (A 0)) :=
    ContinuousLinearMap.coe_injective (blochBlockMap_blochPairFamily 0)
  rw [← hF.blochBlockMapL_mul, he, hkB.blochBlockMapL_mul,
    Ring.inverse_mul_cancel _ hB, blochBlockMapL_one]

/-- **The log determinant of one block is of class `C²`** (`S-prop:current-terms` (b)), for a
family analytic on this block alone and invertible at the origin. -/
theorem contDiffAt_log_det_blochBlockMap
    (hA : ∀ v ∈ ρ.blochBlock ψ O, AnalyticAt ℝ (fun x ↦ A x v) 0)
    (hk : ∀ᶠ x in 𝓝 0, ρ.IsKerIntertwining ρ ψ (A x)) (hu : IsUnit (A 0)) :
    ContDiffAt ℝ 2 (fun x ↦ Real.log (LinearMap.det (blochBlockMap ρ ρ ψ (A x) O))) 0 := by
  have h := contDiffAt_sum_log_det_blochBlockMap (s := {O}) (ψ₀ := ψ) (ρ := ρ)
    (analyticAt_blochPairFamily hA).contDiffAt fun j hj ↦ by
      obtain rfl := mem_singleton.1 hj
      exact (IsKerIntertwining.ringInverse_blochBlockMapL
        (hk.self_of_nhds.comp (isKerIntertwining_realBlochProj ρ ψ _))
        (blochBlockMapL_ringInverse_mul_blochPairFamily_zero hk.self_of_nhds hu)).1
  simpa only [sum_singleton, blochBlockMap_blochPairFamily] using h

/-- **The sum of the log determinants of a set of blocks is of class `C²`** (`S-prop:current-terms`
(b)), for a family analytic on these blocks and invertible at the origin. -/
theorem contDiffAt_sum_log_det_blochBlockMap_of_analyticAt
    {s : Finset (Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ))}
    (hA : ∀ O ∈ s, ∀ v ∈ ρ.blochBlock ψ O, AnalyticAt ℝ (fun x ↦ A x v) 0)
    (hk : ∀ᶠ x in 𝓝 0, ρ.IsKerIntertwining ρ ψ (A x)) (hu : IsUnit (A 0)) :
    ContDiffAt ℝ 2 (fun x ↦ ∑ O ∈ s, Real.log (LinearMap.det (blochBlockMap ρ ρ ψ (A x) O))) 0 :=
  ContDiffAt.sum fun O hO ↦ contDiffAt_log_det_blochBlockMap (hA O hO) hk hu

/-- **The Hessian of one block as a sum over its characters** (`S-sec:symbols`,
`S-eq:theta-trace`).  Analyticity of `A` is required only on this block. -/
theorem polarisation_log_det_blochBlockMap_eq_sum_blochPairTrace
    (hρσ : e.IsComplexification ρ σ)
    (hA : ∀ v ∈ ρ.blochBlock ψ O, AnalyticAt ℝ (fun x ↦ A x v) 0)
    (hk : ∀ᶠ x in 𝓝 0, ρ.IsKerIntertwining ρ ψ (A x)) (hu : IsUnit (A 0)) (x y : X) :
    (polarisation (fun x ↦ Real.log (LinearMap.det (blochBlockMap ρ ρ ψ (A x) O))) x y : ℂ) =
      ∑ χ with ψ.blochPair χ = O,
        blochPairTrace ρ σ e ψ A (Ring.inverse (LinearMap.toContinuousLinearMap (A 0))) χ x y := by
  have hkB : ρ.IsKerIntertwining ρ ψ (LinearMap.toContinuousLinearMap (A 0) : V →ₗ[ℝ] V) :=
    hk.self_of_nhds
  have h := ofReal_polarisation_sum_log_det_blochBlockMap (s := {O}) hρσ
    (analyticAt_blochPairFamily hA).contDiffAt
    (hk.mono fun _ hx ↦
      (hx.comp (isKerIntertwining_realBlochProj ρ ψ O) : ρ.IsKerIntertwining ρ ψ _))
    hkB.ringInverse_continuousLinearMap (fun j hj ↦ by
      obtain rfl := mem_singleton.1 hj
      exact blochBlockMapL_ringInverse_mul_blochPairFamily_zero hk.self_of_nhds hu) x y
  simp only [sum_singleton, blochBlockMap_blochPairFamily, mem_singleton] at h
  refine h.trans (sum_congr rfl fun χ hχ ↦ ?_)
  simp only [blochPairTrace, (mem_filter.1 hχ).2]

/-- **The Hessian of a set of blocks as a sum over their characters** (`S-sec:symbols`,
`S-eq:theta-trace`), for a family analytic on these blocks; for the pairs `𝒪 ≠ ℤψ` the characters
are those off `ℤψ` (`AddChar.filter_blochPair_mem_nonzeroBlochPairs`). -/
theorem polarisation_sum_log_det_blochBlockMap_eq_sum_blochPairTrace
    (hρσ : e.IsComplexification ρ σ)
    {s : Finset (Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ))}
    (hA : ∀ O ∈ s, ∀ v ∈ ρ.blochBlock ψ O, AnalyticAt ℝ (fun x ↦ A x v) 0)
    (hk : ∀ᶠ x in 𝓝 0, ρ.IsKerIntertwining ρ ψ (A x)) (hu : IsUnit (A 0)) (x y : X) :
    (polarisation (fun x ↦ ∑ O ∈ s, Real.log (LinearMap.det (blochBlockMap ρ ρ ψ (A x) O)))
        x y : ℂ) =
      ∑ χ with ψ.blochPair χ ∈ s,
        blochPairTrace ρ σ e ψ A (Ring.inverse (LinearMap.toContinuousLinearMap (A 0))) χ x y := by
  rw [polarisation_sum s fun O hO ↦ contDiffAt_log_det_blochBlockMap (hA O hO) hk hu,
    _root_.sum_apply, _root_.sum_apply, Complex.ofReal_sum, ← AddChar.sum_sum_blochPair]
  exact sum_congr rfl fun O hO ↦
    polarisation_log_det_blochBlockMap_eq_sum_blochPairTrace hρσ (hA O hO) hk hu x y

/-- **The current slot in the difference of two log determinants**
(`S-eq:current-term-determinant`, `S-eq:theta-trace`). If `P` sets the current to zero,
the reference determinant at `P z` drops out whenever the first slot is a current. -/
theorem polarisation_log_det_sub_eq_sum_blochPairTrace
    (hρσ : e.IsComplexification ρ σ)
    (hA : ∀ v ∈ ρ.blochBlock ψ O, AnalyticAt ℝ (fun x ↦ A x v) 0)
    (hk : ∀ᶠ x in 𝓝 0, ρ.IsKerIntertwining ρ ψ (A x))
    (hu : IsUnit (A 0)) (P : X →L[ℝ] X) (r : ℝ) {x : X} (hx : P x = 0) (y : X) :
    (polarisation (fun z ↦ r * (Real.log (LinearMap.det (blochBlockMap ρ ρ ψ (A z) O)) -
        Real.log (LinearMap.det (blochBlockMap ρ ρ ψ (A (P z)) O)))) x y : ℂ) =
      ∑ χ with ψ.blochPair χ = O, r •
        blochPairTrace ρ σ e ψ A (Ring.inverse (LinearMap.toContinuousLinearMap (A 0))) χ x y := by
  let G := fun z ↦ Real.log (LinearMap.det (blochBlockMap ρ ρ ψ (A z) O))
  have hc : ContDiffAt ℝ 2 G 0 := contDiffAt_log_det_blochBlockMap hA hk hu
  have hc' : ContDiffAt ℝ 2 (G ∘ P) 0 :=
    ContDiffAt.comp (g := G) 0 (by rw [map_zero]; exact hc) P.contDiff.contDiffAt
  have hs : ContDiffAt ℝ 2 (G - G ∘ P) 0 := hc.sub hc'
  change (polarisation ((ContinuousLinearMap.mul ℝ ℝ r) ∘ (G - G ∘ P)) x y : ℂ) = _
  rw [polarisation_continuousLinearMap_comp hs, ContinuousLinearMap.mul_apply']
  have hsub : polarisation (G - G ∘ P) = polarisation G - polarisation (G ∘ P) :=
    fderiv_fderiv_sub hc hc'
  rw [hsub, sub_apply, sub_apply, polarisation_comp_continuousLinearMap hc, hx, map_zero,
    zero_apply, sub_zero, Complex.ofReal_mul,
    polarisation_log_det_blochBlockMap_eq_sum_blochPairTrace hρσ hA hk hu x y, Finset.mul_sum]
  simp only [Complex.real_smul]

/-- **The current slot in the differences of the log determinants of a set of blocks**
(`S-eq:current-term-determinant`, `S-eq:theta-trace`): the sum over the pairs of
`polarisation_log_det_sub_eq_sum_blochPairTrace` is one sum over the characters of the pairs. -/
theorem sum_polarisation_log_det_sub_eq_sum_blochPairTrace
    (hρσ : e.IsComplexification ρ σ)
    {s : Finset (Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ))}
    (hA : ∀ O ∈ s, ∀ v ∈ ρ.blochBlock ψ O, AnalyticAt ℝ (fun x ↦ A x v) 0)
    (hk : ∀ᶠ x in 𝓝 0, ρ.IsKerIntertwining ρ ψ (A x))
    (hu : IsUnit (A 0)) (P : X →L[ℝ] X) (r : ℝ) {x : X} (hx : P x = 0) (y : X) :
    ∑ O ∈ s, (polarisation (fun z ↦ r * (Real.log (LinearMap.det (blochBlockMap ρ ρ ψ (A z) O)) -
        Real.log (LinearMap.det (blochBlockMap ρ ρ ψ (A (P z)) O)))) x y : ℂ) =
      ∑ χ with ψ.blochPair χ ∈ s, r •
        blochPairTrace ρ σ e ψ A (Ring.inverse (LinearMap.toContinuousLinearMap (A 0))) χ x y := by
  rw [← AddChar.sum_sum_blochPair]
  exact sum_congr rfl fun O hO ↦
    polarisation_log_det_sub_eq_sum_blochPairTrace hρσ (hA O hO) hk hu P r hx y

/-! ### The trace from the derivatives of the family -/

/-- **The trace of a character from the two derivatives of the family** (`S-eq:theta-trace`): where
the derivatives of the family restricted to the block of `χ` are operators `M₁`, `M₁'`, `M₂`
restricted to it, which with `b` commute with the kernel of `ψ`, the restriction drops out. -/
theorem blochPairTrace_eq_sub (hρσ : e.IsComplexification ρ σ) {χ : AddChar H ℂ} {x y : X}
    {b : V →L[ℝ] V} {M₁ M₁' M₂ : Module.End ℝ V}
    (hb : ρ.IsKerIntertwining ρ ψ (b : V →ₗ[ℝ] V)) (hM₁' : ρ.IsKerIntertwining ρ ψ M₁')
    (h₁ : fderiv ℝ (blochPairFamily ρ ψ A (ψ.blochPair χ)) 0 x =
      LinearMap.toContinuousLinearMap (M₁ ∘ₗ ρ.realBlochProj ψ (ψ.blochPair χ)))
    (h₁' : fderiv ℝ (blochPairFamily ρ ψ A (ψ.blochPair χ)) 0 y =
      LinearMap.toContinuousLinearMap (M₁' ∘ₗ ρ.realBlochProj ψ (ψ.blochPair χ)))
    (h₂ : fderiv ℝ (fderiv ℝ (blochPairFamily ρ ψ A (ψ.blochPair χ))) 0 x y =
      LinearMap.toContinuousLinearMap (M₂ ∘ₗ ρ.realBlochProj ψ (ψ.blochPair χ))) :
    blochPairTrace ρ σ e ψ A b χ x y =
      σ.fibreTrace e χ (b ∘ₗ M₂) - σ.fibreTrace e χ (b ∘ₗ M₁ ∘ₗ b ∘ₗ M₁') := by
  have hc := realBlochProj_intertwining ψ (hb.comp hM₁') (ψ.blochPair χ)
  have hi := (ρ.completeOrthogonalIdempotents_realBlochProj ψ).idem (ψ.blochPair χ)
  refine fibreOneLoopForm_apply_of_comp (fibreTrace_comp_realBlochProj hρσ χ) ?_ h₁ h₁' h₂
  refine LinearMap.ext fun v ↦ (LinearMap.congr_fun hc (ρ.realBlochProj ψ _ v)).symm.trans ?_
  exact congrArg (fun z ↦ b (M₁' z)) (LinearMap.congr_fun hi v)

/-! ### The derivatives of the family from its matrix elements on the block -/

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The matrix elements of the restricted family are those of `A` on the block. -/
private theorem eventually_inner_blochPairFamily_apply (hρ : ρ.IsUnitary)
    (hk : ∀ᶠ x in 𝓝 0, ρ.IsKerIntertwining ρ ψ (A x)) (ι : Y →L[ℝ] X) (z w : V) :
    ∀ᶠ y in 𝓝 0, ⟪blochPairFamily ρ ψ A O (ι y) z, w⟫_ℝ =
      ⟪A (ι y) (ρ.realBlochProj ψ O z), ρ.realBlochProj ψ O w⟫_ℝ := by
  have hι : Tendsto ι (𝓝 0) (𝓝 0) := by simpa using ι.continuous.tendsto 0
  filter_upwards [hι.eventually hk] with y hy
  have h : ρ.realBlochProj ψ O (A (ι y) (ρ.realBlochProj ψ O z)) =
      A (ι y) (ρ.realBlochProj ψ O z) := mem_blochBlock_iff.1 (hy.mem_blochBlock ⟨z, rfl⟩)
  rw [← hρ.isSymmetric_realBlochProj ψ O, h]
  rfl

omit [FiniteDimensional ℝ V] in
/-- The matrix elements of an operator preserving the block, on the block. -/
private theorem inner_realBlochProj_right (hρ : ρ.IsUnitary) {M : Module.End ℝ V}
    (hM : ρ.IsKerIntertwining ρ ψ M) (z w : V) :
    ⟪M (ρ.realBlochProj ψ O z), ρ.realBlochProj ψ O w⟫_ℝ = ⟪M (ρ.realBlochProj ψ O z), w⟫_ℝ := by
  have h : ρ.realBlochProj ψ O (M (ρ.realBlochProj ψ O z)) = M (ρ.realBlochProj ψ O z) :=
    mem_blochBlock_iff.1 (hM.mem_blochBlock ⟨z, rfl⟩)
  rw [← hρ.isSymmetric_realBlochProj ψ O, h]

/-- **The first derivative of the restricted family from the matrix elements on the block**
(`S-sec:symbols`), along a line of directions `ι`. -/
theorem fderiv_blochPairFamily_eq (hρ : ρ.IsUnitary)
    (hA : ∀ v ∈ ρ.blochBlock ψ O, AnalyticAt ℝ (fun x ↦ A x v) 0)
    (hk : ∀ᶠ x in 𝓝 0, ρ.IsKerIntertwining ρ ψ (A x)) (ι : Y →L[ℝ] X) {M : Module.End ℝ V}
    (hM : ρ.IsKerIntertwining ρ ψ M) {y : Y}
    (hd : ∀ v ∈ ρ.blochBlock ψ O, ∀ w ∈ ρ.blochBlock ψ O,
      fderiv ℝ (fun y ↦ ⟪A (ι y) v, w⟫_ℝ) 0 y = ⟪M v, w⟫_ℝ) :
    fderiv ℝ (blochPairFamily ρ ψ A O) 0 (ι y) =
      LinearMap.toContinuousLinearMap (M ∘ₗ ρ.realBlochProj ψ O) := by
  have hF : DifferentiableAt ℝ (blochPairFamily ρ ψ A O) (ι 0) := by
    rw [map_zero]
    exact (analyticAt_blochPairFamily hA).differentiableAt
  have h₁ := congr($((hF.hasFDerivAt.comp 0 ι.hasFDerivAt).fderiv) y)
  rw [map_zero] at h₁
  refine Eq.trans h₁.symm (fderiv_eq_of_inner (hF.comp 0 ι.differentiableAt) fun z w ↦ ?_)
  refine (congr($(EventuallyEq.fderiv_eq
    (eventually_inner_blochPairFamily_apply hρ hk ι z w)) y)).trans ?_
  rw [hd _ ⟨z, rfl⟩ _ ⟨w, rfl⟩, inner_realBlochProj_right hρ hM]
  rfl

/-- **The second derivative of the restricted family from the matrix elements on the block**
(`S-sec:symbols`), along a line of directions `ι`. -/
theorem fderiv_fderiv_blochPairFamily_eq (hρ : ρ.IsUnitary)
    (hA : ∀ v ∈ ρ.blochBlock ψ O, AnalyticAt ℝ (fun x ↦ A x v) 0)
    (hk : ∀ᶠ x in 𝓝 0, ρ.IsKerIntertwining ρ ψ (A x)) (ι : Y →L[ℝ] X) {M : Module.End ℝ V}
    (hM : ρ.IsKerIntertwining ρ ψ M) {y y' : Y}
    (hd : ∀ v ∈ ρ.blochBlock ψ O, ∀ w ∈ ρ.blochBlock ψ O,
      fderiv ℝ (fderiv ℝ fun y ↦ ⟪A (ι y) v, w⟫_ℝ) 0 y y' = ⟪M v, w⟫_ℝ) :
    fderiv ℝ (fderiv ℝ (blochPairFamily ρ ψ A O)) 0 (ι y) (ι y') =
      LinearMap.toContinuousLinearMap (M ∘ₗ ρ.realBlochProj ψ O) := by
  have hF : ContDiffAt ℝ 2 (blochPairFamily ρ ψ A O) (ι 0) := by
    rw [map_zero]
    exact (analyticAt_blochPairFamily hA).contDiffAt
  have h₁ := ι.fderiv_fderiv_comp_right_apply hF y y'
  rw [map_zero] at h₁
  refine Eq.trans h₁.symm (fderiv_fderiv_eq_of_inner (hF.comp 0 ι.contDiff.contDiffAt) fun z w ↦ ?_)
  refine (congr($((EventuallyEq.fderiv
    (eventually_inner_blochPairFamily_apply hρ hk ι z w)).fderiv_eq) y y')).trans ?_
  rw [hd _ ⟨z, rfl⟩ _ ⟨w, rfl⟩, inner_realBlochProj_right hρ hM]
  rfl

end CoreLean.WilsonLoop
