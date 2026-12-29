module

public import CoreLean.WilsonLoop.Core.UnitCovariance
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.Constrained

/-!
# Gaussian normalisation on the unit lattice

The proof of [WL] `lem:zero-coupling-family` solves the constraint `L Q̃ B = 0` in the chart
`B = C B̃ + h μ` of Core `def:unit-average`. The calculation uses only `UnitFormData` and the
real average at the central bonds. The torus specialisation is in `Core/GaussianNormalisation.lean`.

## Main definitions

* `CoreLean.WilsonLoop.unitConstraint hG d`: the constraint `B ↦ L Q̃ B` from the functions on `𝖻'`
  to those on `𝖼'`, with values in `𝔤`.
* `CoreLean.WilsonLoop.unitFineForm hG d`: the form `B ↦ ⟨B, Δ B⟩` on the functions on `𝖻'`.
* `CoreLean.WilsonLoop.unitGaussianNormalisation hG d`: `∫ δ(L Q̃ B) e^{-⟨B, Δ B⟩/2} dB`
  (`LinearMap.constrainedGaussianIntegral`).

## Main statements

* `CoreLean.WilsonLoop.unitGaussianNormalisation_eq`: **the change of variables of [WL]
  `lem:zero-coupling-family`**,
  `Z = ∏_{c ∈ 𝖼'} |det(L q_c)|⁻¹ ∫ e^{-⟨C B̃, Δ C B̃⟩/2} dB̃` (`centralFactor`, `unitRealForm`).
* `CoreLean.WilsonLoop.unitGaussianNormalisation_pos`,
  `CoreLean.WilsonLoop.unitGaussianNormalisation_pos_of_posDef`: `Z > 0`.
* `CoreLean.WilsonLoop.unitGaussianNormalisation_congr_radius`: what `Z` reads of the radius of the
  logarithm.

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

## References

* [WL] `eq:gaussian-normalisation`, `lem:zero-coupling-family` and its proof.
* Core `def:unit-average`, `def:coordinate-setting`, `lem:unit-average-bond`, `def:unit-form`.
-/

@[expose] public section

open MeasureTheory Function

noncomputable section

namespace CoreLean

variable {N : ℕ}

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

/-- **The Gaussian normalisation at another radius of the logarithm**: it reads the radius through
the configuration of the unit lattice, `Q̃` and the form only (`unitForm_congr_radius`). -/
theorem unitGaussianNormalisation_congr_radius {r : ℝ}
    (hcfg : ({ d with r := r } : UnitFormData N L m).config = d.config)
    (hQ : unitQ r L d.config = unitQ d.r L d.config)
    (hf : unitForm hG { d with r := r } = unitForm hG d) :
    unitGaussianNormalisation hG { d with r := r } = unitGaussianNormalisation hG d := by
  unfold unitGaussianNormalisation unitConstraint unitFineForm
  rw [hf, hcfg]
  simp only [hQ]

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

end WilsonLoop

end CoreLean
