module

public import CoreLean.WilsonLoop.Core.BoxBackgroundCovariance
public import CoreLean.WilsonLoop.Core.BoxSlice

/-!
# The density of the box average is gauge invariant

The density `w^r_X(V^{u_V})/𝒩^r_X(V)` of the average `ν̄^r_X` over the box of a small and old
component `X` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:box-weight`, `lem:box-slice`)
is invariant under every gauge transformation `u` of `T^{(n)}`, not only under those of the points
in `Λ_X` (`Label.boxDensity_smul_of_mem_trivialOff`).

Let `u'` be the correction of `u` which preserves the slice of `G_r`
(`exists_isSliceCorrection_gaugeTree`).

* The weight `w^r_X` is invariant under `u'`: the background `V^r_Λ` and the field are transformed
  by `u'` together, and where `V^r_Λ` does not exist the weight is `0` on both sides.
* The normalisation `𝒩^r_X` reads the outer field only, so it is the same at `V^u` and at `V^{u'}`;
  and `u'` preserves the Haar measure of the slice.
* The representative of `V^u` in the slice is the transform by `u'` of that of `V`
  (`RootedForest.transform_smul_smul_of_isSliceCorrection`).

## Main statements

* `CoreLean.WilsonLoop.Label.boxWeight_smul_of_isSliceCorrection`: the weight.
* `CoreLean.WilsonLoop.Label.IsSmallOld.boxNormaliser_smul`,
  `Label.IsSmallOld.boxDensity_smul`: the normalisation and the density.
* `CoreLean.WilsonLoop.Label.rBoxDensity_smul`: the product of the densities of the boxes.
* `CoreLean.WilsonLoop.Label.rBoxDensity_gauge`: the same for a gauge transformation of the fine
  lattice, acting on the data of all scales.

## References

* Core, `def:box-weight`, `lem:box-slice`, `lem:r-term`, `def:box-background`(iii),
  `lem:problem-covariance`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-! ### The weighted action reads the plaquettes with a nonzero weight -/

/-- **The weighted action `A(ζ, U)` reads the configuration on the bonds in `D` only**, if `ζ`
vanishes at the plaquettes with a corner off `D`.  A general statement on the lattice, whose home is
next to `plaquetteAction` (`Lattice/WeightedAction.lean`); it is here because most of the library
imports that file. -/
theorem plaquetteAction_congr_of_eqOnBondsIn {N m : ℕ} [NeZero m] {D : Finset (Site m)}
    {ζ : Site m × Fin 4 × Fin 4 → ℝ} (hζ : ∀ p, ¬plaqCorners p.1 p.2.1 p.2.2 ⊆ D → ζ p = 0)
    {U U' : Config N m} (h : EqOnBondsIn D U U') : plaquetteAction ζ U = plaquetteAction ζ U' := by
  unfold plaquetteAction
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun μ _ ↦
    Finset.sum_congr rfl fun ν _ ↦ ?_
  by_cases hp : plaqCorners x μ ν ⊆ D
  · rw [actionTerm, actionTerm, plaq_congr_of_bondsIn h hp]
  · rw [hζ (x, μ, ν) hp, Complex.ofReal_zero, zero_mul, zero_mul]

namespace Label

variable {N : ℕ} [NeZero N] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N}
  [CompactSpace G.carrier] {P : ROperationParams} {𝔫 : StageNumbers C G} {s : ℝ}

section Box

variable {X : Finset (C.pi n ℓ.ord_le).Idx} {R : SignedPerm (Fin 4)} {B₃ : ℝ}

/-- **The box of a small and old component has the correction** of
`exists_isSliceCorrection_gaugeTree` for every gauge transformation of `T^{(n)}`: the points of
`T^{(n)}` in `Λ_X` form a box shorter than the torus. -/
theorem IsSmallOld.exists_isSliceCorrection {K : Type*} (hX : ℓ.IsSmallOld P.toOperationParams X)
    (R : SignedPerm (Fin 4)) (u : GaugeTransform K (C.cellNum n)) :
    ∃ (k : K) (u' : GaugeTransform K (C.cellNum n)), (∀ x ∈ ℓ.treatedBoxPoints P X, u' x = k) ∧
      GaugeTransform.IsSliceCorrection (ℓ.treatedBoxPoints P X : Set (Site (C.cellNum n)))
        (ℓ.boxGaugeTreeAt P X R : Set (Fin 4 × Site (C.cellNum n))) u u' := by
  have hU := hX.isUnion_treatedBox.of_dvd (C.cells_side_dvd_pi ℓ.ord_le)
  exact exists_isSliceCorrection_gaugeTree _ (hU.isBox_pointsIn hX.isBox_treatedBox)
    (hU.inShortBox_pointsIn hX.inShortBox_treatedBox) u

variable (H : (𝔫.cubeTest.freeSeq n ℓ.ord_le
    ((C.pi n ℓ.ord_le).unionSites X)).MinimiserUniquenessHyp 𝔫.cubeTest.hr
    ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)
include H

/-- **The weight of the box is invariant under the gauge transformations which preserve the slice
of `G_r`** (Core, `def:box-weight`(i)). -/
theorem boxWeight_smul_of_isSliceCorrection {u u' : GaugeTransform G.carrier (C.cellNum n)}
    (hu : GaugeTransform.IsSliceCorrection (ℓ.treatedBoxPoints P X : Set (Site (C.cellNum n)))
      (ℓ.boxGaugeTreeAt P X R : Set (Fin 4 × Site (C.cellNum n))) u u')
    (V : GField G (C.cellNum n)) :
    ℓ.boxWeight P X 𝔫 R s (u' • V) = ℓ.boxWeight P X 𝔫 R s V := by
  by_cases hbb : 𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V
  · have hb : ℓ.boxBackgroundAt P X 𝔫 R s (u' • V) = u' • ℓ.boxBackgroundAt P X 𝔫 R s V :=
      CubeTestParams.boxBackground_smul H hu.self hbb
    have hdef : ℓ.IsBoxWeightDefined P X 𝔫 R s (u' • V) ↔ ℓ.IsBoxWeightDefined P X 𝔫 R s V := by
      rw [IsBoxWeightDefined, IsBoxWeightDefined, CubeTestParams.isBoxWeightDefined_iff,
        CubeTestParams.isBoxWeightDefined_iff, CubeTestParams.hasBoxBackground_smul_iff H hu.self,
        CubeTestParams.isFreeDefined_smul_iff H]
      refine and_congr_right' (and_congr_left' (forall₂_congr fun b _ ↦ ?_))
      rw [← boxBackgroundAt_def, ← boxBackgroundAt_def, hb]
      exact iff_of_eq (congrArg (· < 1) (bondDeviation_gauge _ _ u' b))
    by_cases hW : ℓ.IsBoxWeightDefined P X 𝔫 R s V
    · have hcut : ℓ.boxWeightCutoff P X 𝔫 R s (u' • V) = ℓ.boxWeightCutoff P X 𝔫 R s V :=
        Finset.prod_congr rfl fun b _ ↦ by
          rw [← boxBackgroundAt_def, ← boxBackgroundAt_def, hb]
          exact congrArg (fun t ↦ softChiReal 𝔫.κs (t / (P.M₀ * (𝔫.ε n).toReal)))
            (norm_bondLog_gauge _ _ u' b)
      have hact : ℓ.boxWeightAction X 𝔫 (u' • V) = ℓ.boxWeightAction X 𝔫 V := by
        rw [boxWeightAction, boxWeightAction,
          CubeTestParams.freeMinimiser_smul H u' hW.isFreeDefined,
          plaquetteAction_congr_of_eqOnBondsIn (fun p hp ↦ ?_)
            (SupportField.eqOnBondsIn_extend_gauge _ _), plaquetteAction_gauge]
        obtain ⟨c, hc, hcX⟩ := Finset.not_subset.1 hp
        exact boxActionWeight_eq_zero_of_dinf_le hc hcX
          (by simp only [Blocks.dinf_self, Nat.cast_zero]; positivity)
      rw [boxWeight_of_isBoxWeightDefined (hdef.2 hW), boxWeight_of_isBoxWeightDefined hW, hcut,
        hact]
    · rw [boxWeight_of_not_isBoxWeightDefined hW,
        boxWeight_of_not_isBoxWeightDefined (hdef.not.2 hW)]
  · rw [boxWeight_of_not_isBoxWeightDefined fun h ↦ hbb h.hasBoxBackground,
      boxWeight_of_not_isBoxWeightDefined fun h ↦
        hbb ((CubeTestParams.hasBoxBackground_smul_iff H hu.self).1 h.hasBoxBackground)]

namespace IsSmallOld

variable (hX : ℓ.IsSmallOld P.toOperationParams X) (u : GaugeTransform G.carrier (C.cellNum n))
  (V : GField G (C.cellNum n))
include hX

/-- **The normalisation `𝒩^r_X` is gauge invariant** (Core, `def:box-weight`(ii)), under every gauge
transformation of `T^{(n)}`. -/
theorem boxNormaliser_smul : ℓ.boxNormaliser P X 𝔫 R s (u • V) = ℓ.boxNormaliser P X 𝔫 R s V := by
  obtain ⟨_, u', -, hu⟩ := hX.exists_isSliceCorrection R u
  have e : u' • V = (u' * u⁻¹) • u • V := by rw [mul_smul, inv_smul_smul]
  rw [← boxNormaliser_smul_of_mem_trivialOff hu.mul_inv_mem_trivialOff (u • V), ← e,
    boxNormaliser_eq_lintegral, boxNormaliser_eq_lintegral]
  refine ((hu.measurePreserving_smul (ℓ.treatedBoxBonds P X)).lintegral_comp_emb
    (measurableEmbedding_const_smul u') _).symm.trans (lintegral_congr fun v ↦ ?_)
  rw [← GField.smul_glue, boxWeight_smul_of_isSliceCorrection H hu]

/-- **The density of the average over the box is gauge invariant** (Core, `lem:box-slice`), under
every gauge transformation of `T^{(n)}`; `Label.boxDensity_smul_of_mem_trivialOff` is the case of
the transformations of the points in `Λ_X`, which needs no hypothesis on the minimisers. -/
theorem boxDensity_smul : ℓ.boxDensity P X 𝔫 R s (u • V) = ℓ.boxDensity P X 𝔫 R s V := by
  obtain ⟨_, u', -, hu⟩ := hX.exists_isSliceCorrection R u
  rw [boxDensity, boxDensity, boxNormaliser_smul H hX, boxGauge_eq_transform (hX.boxGaugeForest R),
    boxGauge_eq_transform (hX.boxGaugeForest R),
    (hX.boxGaugeForest R).transform_smul_smul_of_isSliceCorrection hu,
    boxWeight_smul_of_isSliceCorrection H hu]

end IsSmallOld

end Box

/-! ### The product of the densities of the boxes -/

variable {r : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {B₃ : ℝ}

/-- **The product of the densities of the boxes is gauge invariant** (Core, `lem:box-slice`,
`lem:r-term`), under every gauge transformation of `T^{(n)}`, for a set `𝒳` of small and old
components. -/
theorem rBoxDensity_smul (h𝒳 : ∀ X ∈ 𝒳, ℓ.IsSmallOld P.toOperationParams X)
    (H : ∀ X ∈ 𝒳, (𝔫.cubeTest.freeSeq n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X)).MinimiserUniquenessHyp 𝔫.cubeTest.hr
        ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)
    (u : GaugeTransform G.carrier (C.cellNum n)) (V : GField G (C.cellNum n)) :
    ℓ.rBoxDensity P 𝔫 r s 𝒳 (u • V) = ℓ.rBoxDensity P 𝔫 r s 𝒳 V :=
  Finset.prod_congr rfl fun X hX ↦
    measurableOrConst_apply_congr ((h𝒳 X hX).boxDensity_smul (H X hX) u V)

/-- **The product of the densities of the boxes is invariant under the gauge transformations of the
fine lattice** acting on the data of all scales (`rBoxDensity_smul`), in the setting of
`thm:minimiser`: it reads the field of the scale `n`. -/
theorem rBoxDensity_gauge {ρ : ℝ} {L : ℕ} {K : MinimiserConstants G ρ L} {hr : G.IsLogRadius ρ}
    {hG : G.LieInput} {eMc : ℕ} (hS : 𝔫.toHistoryTests.MinimiserSetting K hr hG eMc)
    (h𝒳 : ∀ X ∈ 𝒳, ℓ.IsSmallOld P.toOperationParams X) (W : Data G C.toScales)
    (w : Site C.size → G.carrier) :
    ℓ.rBoxDensity P 𝔫 r s 𝒳 (W.gauge w n) = ℓ.rBoxDensity P 𝔫 r s 𝒳 (W n) := by
  rw [Data.gauge_apply_of_le _ _ ℓ.ord_le]
  exact rBoxDensity_smul h𝒳 (fun X hX ↦ (hS.minimiserHyp_freeSeq ℓ.ord_le
    ((h𝒳 X hX).isUnion_r.of_dvd (C.pi_side_dvd_r _))).toMinimiserUniquenessHyp) (.ofFun _) (W n)

end Label

end WilsonLoop

end CoreLean

end
