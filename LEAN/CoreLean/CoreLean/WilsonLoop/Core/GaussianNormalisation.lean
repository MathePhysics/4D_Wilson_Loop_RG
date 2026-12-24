module

public import CoreLean.WilsonLoop.Core.LieForm
public import CoreLean.WilsonLoop.Core.RealUnitAverage
public import CoreLean.WilsonLoop.Core.StepCoordinateSetting
public import CoreLean.WilsonLoop.Core.UnitLattice
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.Constrained
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.ProductPi

@[expose] public section

/-!
# The Gaussian normalisation `Z^{(k)}(U)` of a step

The step from the scale `k` to the scale `k + 1` (the step `k + 1` of [WL]) of the construction
integrates the fluctuation field `B` of the unit lattice `T^{(k)}` against a Gaussian measure
whose normalisation is the δ-constrained Gaussian integral (`eq:gaussian-normalisation`)

`Z^{(k)}(U) = ∫ δ(L Q̃ B) exp[-½ ⟨B, Δ^{(k)}(U) B⟩] dB`,

over the functions `B` on the bonds `𝖻(𝕋)` of `T^{(k)}` with values in `𝔤`, with the map `Q̃` of
Core `def:unit-average` and the form `Δ^{(k)}(U)` of Core `eq:unit-form`, in the torus setting of
Core `thm:small-field-step` (all domains equal to the torus).  The proof of [WL]
`lem:zero-coupling-family` computes it in the chart `B = C B̃ + h μ` of Core `def:unit-average`:

`Z^{(k)}(U) = ∏_c |det(L q_c)|⁻¹ ∫ exp[-½ ⟨A, Γ A⟩] dA`, `Γ = C^* Δ^{(k)} C`.

This file defines `Z` for any data of the form of the unit lattice (`UnitFormData`) and proves
this identity, then specialises to the torus.

## Main definitions

* `CoreLean.WilsonLoop.unitConstraint hG d`: the constraint `B ↦ L Q̃ B` from the functions on `𝖻'`
  to those on `𝖼'`, with values in `𝔤`.
* `CoreLean.WilsonLoop.unitFineForm hG d`: the form `B ↦ ⟨B, Δ B⟩` on the functions on `𝖻'`.
* `CoreLean.WilsonLoop.unitGaussianNormalisation hG d`: `∫ δ(L Q̃ B) e^{-⟨B, Δ B⟩/2} dB`
  (`LinearMap.constrainedGaussianIntegral`).
* `CoreLean.WilsonLoop.torusUnitData hG S e he R r n hn U`: the data of the form of the unit
  lattice of the step `n` on the torus at the pair `(U, J(U))`, for the torus sequence
  `𝕋 = Ω_1 = ⋯ = Ω_{n+1}` (`DomainSeq.torus`).
* `CoreLean.WilsonLoop.gaussianNormalisation hG S e he R r n hn U`: `Z^{(n)}(U)` of [WL]
  `eq:gaussian-normalisation`.

## Main statements

* `CoreLean.WilsonLoop.unitGaussianNormalisation_eq`: **the change of variables of [WL]
  `lem:zero-coupling-family`**,
  `Z = ∏_{c ∈ 𝖼'} |det(L q_c)|⁻¹ ∫ e^{-⟨C B̃, Δ C B̃⟩/2} dB̃` (`centralFactor`, `unitRealForm`).
* `CoreLean.WilsonLoop.unitGaussianNormalisation_pos`,
  `CoreLean.WilsonLoop.unitGaussianNormalisation_pos_of_posDef`: `Z > 0`.
* `CoreLean.WilsonLoop.gaussianNormalisation_eq`, `gaussianNormalisation_pos_of_posDef`: the same
  on the torus.
* `CoreLean.WilsonLoop.StepPoint.exists_isRealUnitAverage_posDef_background`: at the background
  of a step the average is real and `Γ` is positive definite, with numbers uniform in the
  construction: the hypotheses of the closed form.
* `CoreLean.WilsonLoop.exists_pos_gaussianNormalisation_stepBackground`,
  `CoreLean.WilsonLoop.gaussianNormalisation_stepBackground_pos`: `Z^{(n)} > 0` at the background
  of the torus setting: the background is a real setting (Core `prop:unit-linearising`(iv),
  `StepPoint.exists_isRealUnitAverage_background`) and `Γ = C^* Δ^{(n)} C` is positive definite
  there (Core `thm:unit-lattice`(i), `DomainSeq.exists_unitLattice_posDef`); the block size `M_c`
  depends on `L` and `G` only.

## Implementation notes

* **Measures.**  The functions on a finite set of bonds with values in `𝔤` carry the product
  `Measure.pi` of the Lebesgue measures of `𝔤` of the scalar product `Re tr X^* Y`
  (`GaugeGroup.LieSpace`), that is the Lebesgue measure of the scalar product
  `Σ_b tr B(b) B'(b)` of the Core; the δ-function on the functions on `𝖼'` is normalised by the
  same measure there (`LinearMap.fiberIntegral`).
* **Values in `𝔤`.**  `Q̃ B` lies in `𝔤` for `B` with values in `𝔤` only in a real setting
  (`lem:unit-average-bond`(iv)).  The constraint projects its values onto `𝔤`
  (`compressForms`), which changes nothing there; the closed form assumes the real setting
  (`IsRealUnitAverage`, `Core/RealUnitAverage.lean`).
* **Junk values.**  `Z = 0` when the constraint is not surjective (for instance when some `L q_c`
  is not invertible) and when `e^{-⟨B, Δ B⟩/2}` is not integrable on its kernel (for instance when
  the form is not positive definite there).  `Δ` itself is total (`unitForm`).
* **The torus.**  [WL] takes `Z^{(k)}` on the tori of the chain `𝔗_∞`; here it is defined on the
  torus of any `Scales` with `n + 1 ≤ k` steps.  The block size `M = L^e` and the separation `R`
  of the sequence are parameters of the Core's torus setting and are kept as parameters.  That
  `Z^{(n)}` does not depend on them is not proved: the data of the step reads the old sequence of
  upstream (`RetainedUnit.oldSeq D.toSeqDom n`), which records them.
* **Not here.**  The identification of `log Z^{(k)}(U)` with the sum of the family of order zero
  (the rest of `lem:zero-coupling-family`) needs `lem:jacobian-factor`(iv) and
  `lem:determinant-polymers`(iii).

## References

* [WL] `eq:gaussian-normalisation`, `lem:zero-coupling-family` and its proof.
* Core, `def:unit-average`, `def:coordinate-setting`, `lem:unit-average-bond`(i), (iv),
  `prop:unit-linearising`(iv), `def:unit-form`, `thm:unit-lattice`(i),
  `thm:small-field-step`(iii).
-/

open MeasureTheory Function

open scoped NNReal

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WilsonLoop

open _root_.CoreLean.GaugeGroup

/-! ### The splitting `𝖻' = 𝖻'^* ⊔ b_0(𝖼')` preserves the measures -/

/-- **The splitting of the functions on `𝖻'` into their values on `𝖻'^*` and at the central bonds
preserves the product of the Lebesgue measures** (`CoordinateSets.bondSplit`). -/
theorem CoordinateSets.measurePreserving_bondSplit {L m : ℕ} [NeZero m] (S : CoordinateSets L m)
    (hL : Odd L) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    [BorelSpace E] [SigmaFinite (volume : Measure E)] :
    MeasurePreserving (S.bondSplit hL ℝ E) volume volume :=
  volume_measurePreserving_piSumSplit _

/-! ### The Gaussian normalisation of the data of the form of the unit lattice -/

section Normalisation

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} [NeZero (L * m)]
  (d : UnitFormData N L m)

/-- **The constraint `B ↦ L Q̃ B`** ([WL] `eq:gaussian-normalisation`; Core, `def:unit-average`(i))
from the functions on `𝖻'` with values in `𝔤` to those on `𝖼'`, at the average `V^{(n)}` of the
data: `L Q̃` applied to `B` extended by zero, with its values projected onto `𝔤`
(`compressForms`), where they lie in a real setting (`IsRealUnitAverage`). -/
def unitConstraint : (d.sets.fine → LieSpace hG) →ₗ[ℝ] (d.sets.coarse → LieSpace hG) :=
  compressForms hG d.sets.fine d.sets.coarse
    (((L : ℂ) • unitQ d.r L d.config).toLinearMap.restrictScalars ℝ)

/-- **The form `B ↦ ⟨B, Δ B⟩`** of the unit lattice (Core, `eq:unit-form`) on the functions on `𝖻'`
with values in `𝔤`, extended by zero: the real part of `unitForm`, which is the Core's real form
at the real pairs (`lieQuadForm`). -/
def unitFineForm : QuadraticForm ℝ (d.sets.fine → LieSpace hG) :=
  lieQuadForm hG (unitForm hG d) LinearMap.id d.sets.fine

/-- **The Gaussian normalisation of the unit lattice** ([WL] `eq:gaussian-normalisation`):
`∫ δ(L Q̃ B) exp[-½ ⟨B, Δ B⟩] dB` over the functions `B` on `𝖻'` with values in `𝔤`, with the
Lebesgue measures of the scalar product of the Core on the functions on `𝖻'` and on `𝖼'`
(`LinearMap.constrainedGaussianIntegral`).  It is `0` when the constraint is not surjective and
when `e^{-⟨B, Δ B⟩/2}` is not integrable on its kernel.  On the torus it is `Z^{(n)}`
(`gaussianNormalisation`). -/
def unitGaussianNormalisation : ℝ :=
  (unitConstraint hG d).constrainedGaussianIntegral (unitFineForm hG d)

variable {hG d}

omit [NeZero N] in
theorem unitConstraint_apply (B : d.sets.fine → LieSpace hG) (c : d.sets.coarse) :
    unitConstraint hG d B c =
      LieSpace.proj hG (((L : ℂ) • unitQ d.r L d.config) (lieForm hG d.sets.fine B) c.1.1 c.1.2) :=
  rfl

theorem unitFineForm_apply (B : d.sets.fine → LieSpace hG) :
    unitFineForm hG d B =
      (unitForm hG d (lieForm hG d.sets.fine B) (lieForm hG d.sets.fine B)).re :=
  rfl

/-- **`Z > 0`** when the constraint is surjective and the form is positive definite on its
kernel (`LinearMap.constrainedGaussianIntegral_pos`). -/
theorem unitGaussianNormalisation_pos (hT : Surjective (unitConstraint hG d))
    (hQ : ((unitFineForm hG d).comp (LinearMap.ker (unitConstraint hG d)).subtype).PosDef) :
    0 < unitGaussianNormalisation hG d :=
  LinearMap.constrainedGaussianIntegral_pos _ _ hT hQ

/-! #### The map `C` on the functions with values in `𝔤` -/

variable (hG d) in
/-- **The map `C` of Core `def:unit-average`(iii) on the functions with values in `𝔤`**: a function
`B̃` on `𝖻'^*` goes to the function `C B̃ = B̃ - h L Q̃ B̃` on `𝖻'`, with its values projected onto
`𝔤` (`compressForms`), where they lie in a real setting (`lieForm_unitProjLie`). -/
def unitProjLie : (d.sets.starBonds → LieSpace hG) →ₗ[ℝ] (d.sets.fine → LieSpace hG) :=
  compressForms hG d.sets.starBonds d.sets.fine (d.proj.restrictScalars ℝ)

section Real

variable (hV : IsRealUnitAverage G d.r L d.config d.sets.coarse)
include hV

omit [NeZero N] in
/-- **In a real setting the constraint is `L Q̃` itself**: the projection onto `𝔤` in
`unitConstraint` does not change its values. -/
theorem val_unitConstraint_apply (B : d.sets.fine → LieSpace hG) (c : d.sets.coarse) :
    LieSpace.val (unitConstraint hG d B c) =
      ((L : ℂ) • unitQ d.r L d.config) (lieForm hG d.sets.fine B) c.1.1 c.1.2 :=
  val_compressForms_apply_of_mem <| by
    change ((L : ℂ) • unitQ d.r L d.config) (lieForm hG d.sets.fine B) c.1.1 c.1.2 ∈ G.lie
    rw [smul_apply, Pi.smul_apply, Pi.smul_apply, Nat.cast_smul_eq_nsmul]
    exact (lieSubmodule hG).nsmul_mem (hV.mem_lie c c.2 _ (lieForm_apply_mem _)) L

omit [NeZero N] in
/-- **In a real setting, `unitProjLie` is `C`**: the form of `unitProjLie B̃` is `C B̃`. -/
theorem lieForm_unitProjLie (x : d.sets.starBonds → LieSpace hG) :
    lieForm hG d.sets.fine (unitProjLie hG d x) = d.proj (lieForm hG d.sets.starBonds x) := by
  funext σ w
  by_cases h : (σ, w) ∈ d.sets.fine
  · rw [lieForm_apply_of_mem _ h]
    exact val_compressForms_apply_of_mem
      (hV.unitProj_apply_mem_lie hG (lieForm_apply_mem _) σ w)
  · rw [lieForm_apply_of_notMem _ h, UnitFormData.proj, ContinuousLinearMap.coe_coe,
      unitProj_lieForm_apply_of_notMem_fine subset_rfl x h]

/-- **The form of the unit lattice at `C B̃`**: `⟨C B̃, Δ C B̃⟩` is the form `Γ` of
`def:unit-form`(iii) (`unitRealForm`). -/
theorem unitFineForm_unitProjLie (x : d.sets.starBonds → LieSpace hG) :
    unitFineForm hG d (unitProjLie hG d x) = unitRealForm hG d d.sets.starBonds x := by
  rw [unitFineForm_apply, lieForm_unitProjLie hV, unitRealForm_apply]

end Real

/-! #### The chart `B = C B̃ + h μ` -/

variable [NeZero m] (hL : Odd L) (hm : 3 ≤ m)
include hL hm

/-- **The constraint at the central bonds**: on the functions carried by the central bonds, with
the values `ν(c)` at `b_0(c)`, `L Q̃` is `ν ↦ (L q_c ν(c))_c` (the central bond of `c'` enters the
average of `c'` alone, `unitQ_single_unitCentralBond_of_ne`). -/
theorem unitConstraint_piInr (ν : d.sets.coarse → LieSpace hG) :
    unitConstraint hG d (ContinuousLinearMap.piInr (d.sets.bondEquiv hL) ℝ (LieSpace hG) ν) =
      fun c ↦ unitQcLie hG d.r L d.config c.1 (ν c) := by
  funext c
  rw [unitConstraint_apply, lieForm_piInr, map_sum,
    Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single c]
  · rfl
  · intro c' _ hne
    rw [smul_apply, Pi.smul_apply, Pi.smul_apply,
      unitQ_single_unitCentralBond_of_ne hL hm (Subtype.coe_ne_coe.2 hne), smul_zero]
  · simp

/-- **The constraint is block triangular** in the splitting `B ↦ (B̃, B ∘ b_0)`:
`L Q̃ B = L Q̃ (B̃, 0) + (L q_c B(b_0(c)))_c`. -/
theorem unitConstraint_eq (B : d.sets.fine → LieSpace hG) :
    unitConstraint hG d B =
      unitConstraint hG d ((d.sets.bondSplit hL ℝ (LieSpace hG)).symm
          ((d.sets.bondSplit hL ℝ (LieSpace hG) B).1, 0)) +
        fun c ↦
          unitQcLie hG d.r L d.config c.1 ((d.sets.bondSplit hL ℝ (LieSpace hG) B).2 c) := by
  set ι := d.sets.bondSplit hL ℝ (LieSpace hG)
  rw [← unitConstraint_piInr hL hm, ← CoordinateSets.bondSplit_symm_zero, ← map_add, ← map_add,
    Prod.mk_add_mk, add_zero,
    zero_add, Prod.mk.eta, ι.symm_apply_apply]

variable (hV : IsRealUnitAverage G d.r L d.config d.sets.coarse)
include hV

omit [NeZero N] in
/-- **`L Q̃ C B̃ = 0`** in a real setting (Core, `def:unit-average`(iii), `unitQ_unitProj`). -/
theorem unitConstraint_unitProjLie (x : d.sets.starBonds → LieSpace hG) :
    unitConstraint hG d (unitProjLie hG d x) = 0 := by
  funext c
  rw [unitConstraint_apply, lieForm_unitProjLie hV, Pi.zero_apply, smul_apply, Pi.smul_apply,
    Pi.smul_apply, UnitFormData.proj, ContinuousLinearMap.coe_coe,
    unitQ_unitProj hL hm c.2 (hV.isUnit c c.2), smul_zero, map_zero]

omit [NeZero N] hm hV in
/-- **`C B̃ = B̃` on `𝖻'^*`** (Core, `def:unit-average`(iii), `unitProj_apply_of_forall_ne`). -/
theorem bondSplit_unitProjLie_fst (x : d.sets.starBonds → LieSpace hG) :
    (d.sets.bondSplit hL ℝ (LieSpace hG) (unitProjLie hG d x)).1 = x := by
  funext b
  rw [CoordinateSets.bondSplit_apply_fst, unitProjLie, compressForms_apply, UnitFormData.proj,
    LinearMap.restrictScalars_apply, ContinuousLinearMap.coe_coe,
    unitProj_apply_of_forall_ne fun c hc e ↦ (CoordinateSets.mem_starBonds.1 b.2).2 c hc e,
    lieForm_apply_of_mem x b.2, LieSpace.proj_val]

/-- **The change of variables of [WL] `lem:zero-coupling-family`**: in a real setting with `L q_c`
invertible (`IsRealUnitAverage`), for an odd `L` and a block lattice with at least three points per
side,

`∫ δ(L Q̃ B) e^{-⟨B, Δ B⟩/2} dB = ∏_{c ∈ 𝖼'} |det(L q_c)|⁻¹ ∫ e^{-⟨C B̃, Δ C B̃⟩/2} dB̃`,

the determinants being those of the real linear maps `L q_c` of `𝔤` (`centralFactor`) and the
form in the integral the form `Γ` of Core `def:unit-form`(iii) (`unitRealForm`).  The map
`B ↦ (B̃, L Q̃ B)` is block triangular in the splitting `B ↦ (B̃, B ∘ b_0)` (`unitConstraint_eq`),
with the diagonal blocks `1` and `L q_c`, and its inverse is `(B̃, μ) ↦ C B̃ + h μ`. -/
theorem unitGaussianNormalisation_eq :
    unitGaussianNormalisation hG d = centralFactor hG d.r L d.config d.sets.coarse *
      ∫ x, Real.exp (-unitRealForm hG d d.sets.starBonds x / 2) := by
  set ι := d.sets.bondSplit hL ℝ (LieSpace hG)
  set T := unitConstraint hG d
  -- the diagonal block `ν ↦ (L q_c ν(c))_c`
  set D : (d.sets.coarse → LieSpace hG) →ₗ[ℝ] (d.sets.coarse → LieSpace hG) :=
    LinearMap.pi fun c ↦ (unitQcLie hG d.r L d.config c.1).comp (LinearMap.proj c)
  have hDinj : Injective D := fun ν ν' h ↦ funext fun c ↦
    (hV.bijective_unitQcLie hG c.2).1 (congrFun h c)
  set Dₑ := (LinearEquiv.ofBijective D
    ⟨hDinj, LinearMap.injective_iff_surjective.1 hDinj⟩).toContinuousLinearEquiv
  -- the off-diagonal block `B̃ ↦ L Q̃ (B̃, 0)`
  set A := (T ∘ₗ ι.symm.toLinearMap ∘ₗ LinearMap.inl ℝ _ _).toContinuousLinearMap
  have hT : ∀ B, T B = A (ι B).1 + Dₑ (ι B).2 := fun B ↦ by
    rw [unitConstraint_eq hL hm B]
    rfl
  rw [unitGaussianNormalisation, LinearMap.constrainedGaussianIntegral_eq_of_triangular volume
    volume _ volume volume ι (CoordinateSets.measurePreserving_bondSplit _ hL _) Dₑ A hT,
    ContinuousLinearEquiv.coe_addHaarScalarFactor_self_eq_abs_det]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [centralFactor, ← Finset.prod_coe_sort, Finset.prod_inv_distrib, ← Finset.abs_prod,
      ← LinearMap.det_pi]
    rfl
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hx : ι.symm (x, Dₑ.symm (-A x)) = unitProjLie hG d x := by
      rw [ContinuousLinearEquiv.symm_apply_eq]
      refine Prod.ext (bondSplit_unitProjLie_fst hL x).symm ?_
      have h := hT (unitProjLie hG d x)
      rw [unitConstraint_unitProjLie hL hm hV, bondSplit_unitProjLie_fst hL] at h
      rw [ContinuousLinearEquiv.symm_apply_eq, neg_eq_iff_add_eq_zero, ← h]
    simp only [hx, unitFineForm_unitProjLie hV]

/-- **`Z > 0`** in a real setting when the form `Γ = C^* Δ C` on the functions on `𝖻'^*` is
positive definite (Core, `thm:unit-lattice`(i)): both factors of `unitGaussianNormalisation_eq`
are positive. -/
theorem unitGaussianNormalisation_pos_of_posDef
    (hΓ : (unitRealForm hG d d.sets.starBonds).PosDef) : 0 < unitGaussianNormalisation hG d := by
  rw [unitGaussianNormalisation_eq hL hm hV]
  exact mul_pos (hV.centralFactor_pos hG)
    (hΓ.integral_exp_neg_half_pos volume)

end Normalisation

/-! ### The torus -/

section Torus

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : Scales) (e : ℕ) (he : e ≤ S.mT)
  (R : ℕ) [NeZero R] (r : ℝ) (n : ℕ) (hn : n + 1 ≤ S.k)

/-- **The data of the form of the unit lattice of the step `n` on the torus** at a configuration
`U` of the fine lattice: the data of the torus sequence `𝕋 = Ω_1 = ⋯ = Ω_{n+1}`
(`DomainSeq.torus`, the torus setting of Core `thm:small-field-step`) at the pair `(U, J(U))`,
`J(U)` the current of `U` with the fine spacing (Core, `eq:current`).  Its sets are `𝖻' = 𝖻(𝕋)`
and `𝖼' = 𝖼(𝕋)`, and its form is `Δ^{(n)}(U)` of Core `eq:unit-form`. -/
def torusUnitData (U : Config N S.size) : UnitFormData N S.L (S.cellNum (n + 1)) :=
  (DomainSeq.torus S e he R (n + 1) hn).stepData r n hn U (current (S.spacing 0 : ℂ) hG U)

/-- **The Gaussian normalisation `Z^{(n)}(U)`** ([WL] `eq:gaussian-normalisation`), the
normalisation of the step from the scale `n` to the scale `n + 1` ([WL]'s step `n + 1`), at a
configuration `U` of the fine lattice of the torus:
`∫ δ(L Q̃ B) exp[-½ ⟨B, Δ^{(n)}(U) B⟩] dB` over the functions `B` on `𝖻(𝕋)` with values in `𝔤`
(`unitGaussianNormalisation` at `torusUnitData`).  It should not depend on the block size
`M = L^e` and the separation `R` of the torus sequence; that is not proved here (owed). -/
def gaussianNormalisation (U : Config N S.size) : ℝ :=
  unitGaussianNormalisation hG (torusUnitData hG S e he R r n hn U)

/-- **`Z^{(n)}` at the background of the torus setting** is the normalisation of the data of the
step at the background (`DomainSeq.stepBackgroundData`). -/
theorem gaussianNormalisation_stepBackground [CompactSpace G.carrier] (hr : G.IsLogRadius r)
    (𝔱 : TransportRule G S) (a₀v a₁v : ℝ) (V : Data G S) :
    gaussianNormalisation hG S e he R r n hn
        ((DomainSeq.torus S e he R (n + 1) hn).stepBackground hr hG 𝔱 a₀v a₁v V) =
      unitGaussianNormalisation hG
        ((DomainSeq.torus S e he R (n + 1) hn).stepBackgroundData hr hG 𝔱 a₀v a₁v n hn V) :=
  rfl

variable {hG S e he R r n hn} {U : Config N S.size}

/-- **The closed form of `Z^{(n)}(U)`** ([WL], the proof of `lem:zero-coupling-family`): in a real
setting, `Z^{(n)}(U) = ∏_{c ∈ 𝖼(𝕋)} |det(L q_c)|⁻¹ ∫ e^{-⟨A, Γ A⟩/2} dA`, with
`Γ = C^* Δ^{(n)}(U) C` on the functions on `𝖻^*(𝕋)` (`unitGaussianNormalisation_eq`). -/
theorem gaussianNormalisation_eq
    (hV : IsRealUnitAverage G r S.L (torusUnitData hG S e he R r n hn U).config
      (torusUnitData hG S e he R r n hn U).sets.coarse) :
    gaussianNormalisation hG S e he R r n hn U =
      centralFactor hG r S.L (torusUnitData hG S e he R r n hn U).config
          (torusUnitData hG S e he R r n hn U).sets.coarse *
        ∫ x, Real.exp (-unitRealForm hG (torusUnitData hG S e he R r n hn U)
          (torusUnitData hG S e he R r n hn U).sets.starBonds x / 2) :=
  unitGaussianNormalisation_eq S.odd_L (S.three_le_cellNum_succ hn) hV

/-- **`Z^{(n)}(U) > 0`** in a real setting when `Γ = C^* Δ^{(n)}(U) C` is positive definite on
the functions on `𝖻^*(𝕋)`. -/
theorem gaussianNormalisation_pos_of_posDef
    (hV : IsRealUnitAverage G r S.L (torusUnitData hG S e he R r n hn U).config
      (torusUnitData hG S e he R r n hn U).sets.coarse)
    (hΓ : (unitRealForm hG (torusUnitData hG S e he R r n hn U)
      (torusUnitData hG S e he R r n hn U).sets.starBonds).PosDef) :
    0 < gaussianNormalisation hG S e he R r n hn U :=
  unitGaussianNormalisation_pos_of_posDef S.odd_L (S.three_le_cellNum_succ hn) hV hΓ

end Torus

section TorusBackground

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **At the background of a step, the average is real and `Γ = C^* Δ^{(n)} C` is positive
definite, with numbers uniform in the construction** (Core, `prop:unit-linearising`(iv) and
`thm:unit-lattice`(i) at the background of a step): for a connected `G` there is a block size
`M_c ≥ L`, depending on `L` and `G` only, and for every logarithm radius `r` a number `a₉ > 0`,
depending on `L`, `G` and `r` only, such that at every point of a step with the scale factor `L`,
in the setting of a step for `M_c`, with `M max(B₃, 0) ε₁ ≤ a₉`, the average `V^{(n)}` of the data
of the form at the background is a real invertible average at the bonds of `𝖼(𝒪)`
(`StepPoint.exists_isRealUnitAverage_background`) and the form `Γ` on the functions on `𝖻^*(𝒪)`
is positive definite (`DomainSeq.exists_unitLattice_posDef`), for all numbers `a^v_0, a^v_1, B₃`
and every transport rule.  These are the hypotheses of the closed form of the Gaussian
normalisation (`unitGaussianNormalisation_eq`, `unitGaussianNormalisation_pos_of_posDef`). -/
theorem StepPoint.exists_isRealUnitAverage_posDef_background
    [ConnectedSpace G.carrier] (hG : G.LieInput)
    (L : ℕ) :
    ∃ Mc ≥ L, ∀ {r : ℝ} (hr : G.IsLogRadius r), ∃ a₉ > (0 : ℝ),
      ∀ p : StepPoint G, p.S.L = L → p.IsStepSetting hr hG Mc →
        (p.blockSize : ℝ) * (max p.B₃ 0 * p.ε₁) ≤ a₉ →
          IsRealUnitAverage G r p.S.L (p.backgroundData hr hG).config
              (p.backgroundData hr hG).sets.coarse ∧
            (unitRealForm hG (p.backgroundData hr hG)
              (p.backgroundData hr hG).sets.starBonds).PosDef := by
  obtain ⟨Mc, hLMc, hpd⟩ := DomainSeq.exists_unitLattice_posDef hG L
  refine ⟨Mc, hLMc, fun {r} hr ↦ ?_⟩
  obtain ⟨a₉, ha₉, hpd⟩ := hpd hr
  obtain ⟨β, hβ, hreal⟩ := StepPoint.exists_isRealUnitAverage_background hr hG L
  exact ⟨min a₉ β, lt_min ha₉ hβ, fun p hS hset hαM ↦
    ⟨hreal p hS hLMc hset (hαM.trans (min_le_right _ _)),
      hpd p hS hset (hαM.trans (min_le_left _ _)) _
        (p.D.starBonds_stepCoordinateSets p.n p.succ_le_k).subset⟩⟩

/-- **`Z^{(n)} > 0` at the background of the torus setting, with numbers uniform in the
construction** (Core, `thm:small-field-step`(iii): up to the constants `c_N` and `σ_0`,
`Z^{(n)}(U_{n+1}) = ∏_c |det(L q_c)|⁻¹ ∫ e^{-⟨A, Γ A⟩/2} dA` is the factor in front of the second
integral of `eq:step-torus-identity`).  For a connected `G` there is a block size `M_c ≥ L`,
depending on `L` and `G` only, and for every logarithm radius `r` a number `a₉ > 0`, depending on
`L`, `G` and `r` only, such that at every point of a step on the torus with the scale factor `L`,
in the setting of a step for `M_c`, with `M max(B₃, 0) ε₁ ≤ a₉`, `Z^{(n)} > 0` at the background,
for all numbers `a^v_0, a^v_1, B₃` of `thm:minimiser` and every transport rule: the average
`V^{(n)}` of the background is real and the form `Γ` is positive definite there
(`StepPoint.exists_isRealUnitAverage_posDef_background`).  The uniformity in `r` and in the
numbers of `thm:minimiser` is what a statement over the settings of the construction needs
(`eventually_pos_gaussianNormalisation_torusMovedMinimiser`). -/
theorem exists_pos_gaussianNormalisation_stepBackground
    [ConnectedSpace G.carrier] (hG : G.LieInput)
    (L : ℕ) :
    ∃ Mc ≥ L, ∀ {r : ℝ} (hr : G.IsLogRadius r), ∃ a₉ > (0 : ℝ),
      ∀ p : StepPoint G, p.S.L = L → p.IsStepSetting hr hG Mc →
        (p.blockSize : ℝ) * (max p.B₃ 0 * p.ε₁) ≤ a₉ →
        p.D = DomainSeq.torus p.S p.e p.e_le_mT p.R (p.n + 1) p.succ_le_k →
          0 < gaussianNormalisation hG p.S p.e p.e_le_mT p.R r p.n p.succ_le_k
            (p.background hr hG) := by
  obtain ⟨Mc, hLMc, h⟩ := StepPoint.exists_isRealUnitAverage_posDef_background hG L
  refine ⟨Mc, hLMc, fun {r} hr ↦ ?_⟩
  obtain ⟨a₉, ha₉, h⟩ := h hr
  refine ⟨a₉, ha₉, fun p hS hset hαM hD ↦ ?_⟩
  obtain ⟨hV, hp⟩ := h p hS hset hαM
  obtain ⟨S, e, he, R, D, 𝔱, n, hn, V, a₀v, a₁v, B₃, ε₁⟩ := p
  dsimp only at hD hp hV ⊢
  generalize_proofs at hD
  subst hD
  exact gaussianNormalisation_pos_of_posDef hV hp

/-- **`Z^{(n)} > 0` at the background of the torus setting** (Core, `thm:small-field-step`(iii):
up to the constants `c_N` and `σ_0`, `Z^{(n)}(U_{n+1}) = ∏_c |det(L q_c)|⁻¹ ∫ e^{-⟨A, Γ A⟩/2} dA` is
the factor in front of the second integral of `eq:step-torus-identity`): for a connected `G`, at
the steps with data small on the scale of the blocks (`StepPoint.blockSmallSteps`) with a given
`B₃` whose sequence is the torus, `Z^{(n)} > 0` at the background: the background is a real
setting of the coordinates (Core `prop:unit-linearising`(iv)) and the form `Γ` is positive definite
(`thm:unit-lattice`(i)).  The form with the numbers explicit and uniform in `r`, `a^v_0`, `a^v_1`,
`B_3` is `exists_pos_gaussianNormalisation_stepBackground`. -/
theorem gaussianNormalisation_stepBackground_pos
    [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (B₃ : ℝ) :
    ∀ᶠ p : StepPoint G in StepPoint.blockSmallSteps hr hG L, p.B₃ = B₃ →
      p.D = DomainSeq.torus p.S p.e p.e_le_mT p.R (p.n + 1) p.succ_le_k →
        0 < gaussianNormalisation hG p.S p.e p.e_le_mT p.R r p.n p.succ_le_k
          (p.background hr hG) := by
  obtain ⟨Mc, hLMc, h⟩ := exists_pos_gaussianNormalisation_stepBackground hG L
  obtain ⟨a₉, ha₉, h⟩ := h hr
  exact StepPoint.eventually_blockSmallSteps_of_forall hLMc ha₉ h B₃

end TorusBackground

end WilsonLoop

end CoreLean
