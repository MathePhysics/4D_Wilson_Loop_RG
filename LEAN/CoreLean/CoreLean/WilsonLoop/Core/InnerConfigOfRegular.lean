module

public import CoreLean.WilsonLoop.Core.CollarFlowBase
public import CoreLean.WilsonLoop.Core.GluedConfigOperation

/-!
# The regular configuration of the inner problem is an inner configuration

Core, `lem:inner-regular`, `eq:third-constraint`: the configuration `U₂` of the inner problem is `1` on the bonds which do not lie in `𝒲₂`, and its averages on the bonds of the inner sequence in `𝒲₂` are the data of the inner problem.  On the bonds which lie in `W⁺` this is the constraint of the minimal configuration; the other bonds have the order zero, and there `U₂` is its datum by definition.

## Main statements

* `Label.AreSmallOld.IsInnerRegular.exists_isInnerConfig`: the conclusions of `lem:inner-regular` imply `Label.AreSmallOld.IsInnerConfig`.

## References

* Core, `lem:inner-regular`, `eq:third-constraint`, `lem:average-domain`(ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator CoreLean.WilsonLoop.Label

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Finset

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The configuration of the inner problem has the data of the inner problem as its holomorphic averages** (Core, `lem:inner-regular`, `eq:third-constraint`): if the conclusions of `lem:inner-regular` hold with a constant `α`, `L²α ≤ c`, then `U₂` is `1` on the bonds which are not bonds of `𝒲₂`, and its averages on the bonds of the inner sequence in `𝒲₂` are the data `V^c`. -/
theorem IsInnerRegular.exists_isInnerConfig {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔫 : StageNumbers C G), 𝔫.cubeTest.r = r →
    ∀ (hL : 28 ≤ C.L) {F : Data G C.toScales} {K : MinimiserConstants G 𝔫.toBoundaryParams.r C.L}, 𝔫.toBoundaryParams.IsOfMinimiser K → K.IsMinimalOrbit 𝔫.toBoundaryParams.hr 𝔫.toBoundaryParams.hG → ∀ {α : ℝ}, 0 ≤ α → α * (C.L : ℝ) ^ 2 ≤ c →
      h𝒳.IsInnerRegular 𝔫.toBoundaryParams hL F α → h𝒳.IsInnerConfig 𝔫 hL F (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig := by
  obtain ⟨c, hc, Hav⟩ : ∃ c > (0 : ℝ), ∀ {S : Scales}, S.L = L → ∀ {e R : ℕ} {he : e ≤ S.mT} {D : DomainSeq S e he R}, 2 * S.L ≤ R * S.L ^ e → ∀ {X : Finset (Site S.size)} {U : GField G S.size} {α : ℝ}, 0 ≤ α → α * (S.L : ℝ) ^ 2 ≤ c →
      D.HasSmallPlaquettesOn X U α → ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, S.bondCells hi b ⊆ X → S.complexAverages U.toConfig i b.1 b.2 = (Data.averages hr U i b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) :=
    DomainSeq.HasSmallPlaquettesOn.exists_complexAverages_eq_averages hr L
  refine ⟨c, hc, fun {C} hCL {n ℓ P 𝒳} h𝒳 𝔫 h𝔫 hL {F K} hK hKo {α} hα hαc h ↦ ⟨fun b hb ↦ ?_, fun j hj b hb hbW ↦ ?_⟩⟩
  · -- outside `𝒲₂`
    change (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) = 1
    rw [h𝒳.chainInnerField_of_notMem (𝔟 := 𝔫.toBoundaryParams) (F := F) hL hb, OneMemClass.coe_one]
  subst h𝔫
  have hM : (h𝒳.chainInnerSeq hL 𝔫.toBoundaryParams.M₁ 𝔫.toBoundaryParams.eMc_le_eM).MinimiserHyp 𝔫.toBoundaryParams.hr (ℓ.chainInnerSites P 𝒳) 𝔫.toBoundaryParams.hG 𝔫.toBoundaryParams.a₀v 𝔫.toBoundaryParams.a₁v K.B₃ := hK.minimiserHyp_chainInnerSeq h𝒳 hL hKo
  have hΩ : ∀ i : ℕ, (h𝒳.chainInnerSeq hL 𝔫.toBoundaryParams.M₁ 𝔫.toBoundaryParams.eMc_le_eM).Ω i ⊆ (h𝒳.chainOldSeq hL).Ω i := fun i ↦ by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [h𝒳.chainOldSeq_Ω hL, chainOldΩ_zero]
      exact subset_univ ((h𝒳.chainInnerSeq hL 𝔫.toBoundaryParams.M₁ 𝔫.toBoundaryParams.eMc_le_eM).Ω 0)
    · rw [h𝒳.chainInnerSeq_Ω hL 𝔫.toBoundaryParams.eMc_le_eM hi, h𝒳.chainOldSeq_Ω hL]
      exact inter_subset_left.trans (chainCutΩ_subset_chainOldΩ i)
  have hΩ₁ : (h𝒳.chainInnerSeq hL 𝔫.toBoundaryParams.M₁ 𝔫.toBoundaryParams.eMc_le_eM).Ω 1 ⊆ ℓ.toDomainSeq.Ω 1 := (hΩ 1).trans h𝒳.chainOldΩ_one.subset
  have hcol : (h𝒳.chainInnerSeq hL 𝔫.toBoundaryParams.M₁ 𝔫.toBoundaryParams.eMc_le_eM).HasCollar ℓ.supportPlus := ℓ.hasCollar_supportPlus.of_Ω_one_subset hΩ₁
  rw [Data.toComplex_apply]
  by_cases hbs : b ∈ C.bondsWithin j hj (ℓ.chainInnerSites P 𝒳)
  · -- a bond in `W⁺`: the constraint
    obtain ⟨h₁, h₂⟩ : (C.cells j hj).centre b.2 ∈ ℓ.chainInnerSites P 𝒳 ∧ (C.cells j hj).centre (b.2 + unit (C.cellNum j) b.1) ∈ ℓ.chainInnerSites P 𝒳 := Scales.mem_bondsWithin.1 hbs
    have hsm : (h𝒳.chainInnerSeq hL 𝔫.toBoundaryParams.M₁ 𝔫.toBoundaryParams.eMc_le_eM).HasSmallPlaquettesOn (ℓ.chainInnerSites P 𝒳) (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F) α :=
      (DomainSeq.HasSmallPlaquettesOn.of_restrict_mem_regularFields hα h.mem_regularFields).mono hΩ inter_subset_right
    have hav : C.complexAverages (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig j b.1 b.2 = (Data.averages hr (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F) j b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) :=
      Hav (S := C.toScales) hCL hM.two_mul_L_le hα hαc hsm j hj b hb (hM.containsLayerBlocks j hj b hb h₁ h₂)
    have hd : fieldAverage C.toScales 𝔫.toBoundaryParams.hr j hj (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F) b.1 b.2 = ℓ.chainInnerData P 𝒳 F j b.1 b.2 := h.isMinimal.1.2 j hj b hb h₁ h₂
    rw [hav, Data.averages_apply_of_le hr (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F) hj]
    exact congrArg Subtype.val hd
  · -- a bond of the order zero, where `U₂` is its datum
    obtain rfl : j = 0 := by
      by_contra hj₀
      have h₃ : b ∈ C.bondsWithin j hj ℓ.supportPlus := hcol.mem_bondsWithin hM.two_mul_L_le (Nat.one_le_iff_ne_zero.2 hj₀) hb
      exact hbs (Scales.mem_bondsWithin.2 ⟨mem_inter.2 ⟨(Scales.mem_bondsWithin.1 hbW).1, (Scales.mem_bondsWithin.1 h₃).1⟩, mem_inter.2 ⟨(Scales.mem_bondsWithin.1 hbW).2, (Scales.mem_bondsWithin.1 h₃).2⟩⟩)
    obtain ⟨μ, y⟩ := b
    obtain ⟨x, hy⟩ : ∃ x : Site C.size, y = x.cast C.toScales.cellNum_zero.symm := ⟨y.cast C.toScales.cellNum_zero, (Site.cast_symm_cast C.toScales.cellNum_zero y).symm⟩
    have hc₁ : (C.toScales.cells 0 (Nat.zero_le C.k)).centre y = x := by
      rw [hy]
      exact Scales.centre_cells_zero_cast (S := C.toScales) x
    have hc₂ : (C.toScales.cells 0 (Nat.zero_le C.k)).centre (y + unit (C.toScales.cellNum 0) μ) = x + unit C.size μ := by
      rw [hy]
      exact Scales.centre_cells_zero_cast_add_unit (S := C.toScales) x μ
    have hx : (μ, x) ∉ bondsIn (ℓ.chainInnerSites P 𝒳) := fun hx ↦ hbs (Scales.mem_bondsWithin.2
      ⟨(congrArg (fun w : Site C.size ↦ w ∈ ℓ.chainInnerSites P 𝒳) hc₁).mpr (mem_bondsIn.1 hx).1, (congrArg (fun w : Site C.size ↦ w ∈ ℓ.chainInnerSites P 𝒳) hc₂).mpr (mem_bondsIn.1 hx).2⟩)
    have hU : h𝒳.chainInnerField 𝔫.toBoundaryParams hL F μ x = (ℓ.chainInnerData P 𝒳 F).background μ x := SupportField.extend_of_notMem (ℓ.chainInnerData P 𝒳 F).background (h𝒳.chainInnerMinimiser 𝔫.toBoundaryParams hL F) hx
    change C.toScales.complexAverages (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig 0 μ y = (ℓ.chainInnerData P 𝒳 F 0 μ y : (Matrix (Fin N) (Fin N) ℂ)ˣ)
    rw [hy, complexAverages_zero_cast]
    change (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F μ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) = _
    rw [hU, Data.background_apply]

end CoreLean.WilsonLoop.Label.AreSmallOld

namespace CoreLean.WilsonLoop

open Filter

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The inner configuration at the numbers of `thm:minimiser`** (Core, `lem:inner-regular`, `eq:a-star`), for a connected `G`: there are a constant `Cu` and `a₂ > 0` such that for every large block size `M_c` and fields `F` whose data `D_h` are regular with `a ≤ a₂` in every component, the configuration `U₂` is regular with `Cu a`, and it is `1` outside `𝒲₂` and has the data of the inner problem as its averages. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_eventually_isInnerConfig [ConnectedSpace G.carrier] {r : ℝ} {L : ℕ} (hL₁ : 1 < L) {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} (hK : K.IsMinimalOrbit hr hG) :
    ∃ Cu a₂ : ℝ, 0 ≤ Cu ∧ 0 < a₂ ∧ ∀ᶠ eMc : ℕ in atTop, ∀ {C : CubeSystem} (𝔫 : StageNumbers C G), 𝔫.UsesMinimiserConstants K hr hG eMc → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) {F : Data G C.toScales} {a : ℝ}, 0 ≤ a → a ≤ a₂ →
      (∀ X ∈ 𝒳, IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfSites P X) (ℓ.boxHalfData P X F) a) →
        h𝒳.IsInnerRegular 𝔫.toBoundaryParams hL F (Cu * a) ∧ h𝒳.IsInnerConfig 𝔫 hL F (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig := by
  obtain ⟨Q, HQ⟩ : ∃ Q : ComparisonConstants, ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ a₂ : ℝ, 0 < a₂ ∧ a₂ ≤ K.a₁v ∧ ∀ᶠ eMc in atTop, K.IsInnerConstant hr hG (K.cutFactor Q Cs) a₂ eMc := MinimiserConstants.exists_forall_eventually_isInnerConstant L hr hG
  obtain ⟨Cs, -, a₂, ha₂, -, hev⟩ : ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ a₂ : ℝ, 0 < a₂ ∧ a₂ ≤ K.a₁v ∧ ∀ᶠ eMc in atTop, K.IsInnerConstant hr hG (K.cutFactor Q Cs) a₂ eMc := HQ K hK
  obtain ⟨c, hc, Hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔫 : StageNumbers C G), 𝔫.cubeTest.r = r →
    ∀ (hL : 28 ≤ C.L) {F : Data G C.toScales} {K : MinimiserConstants G 𝔫.toBoundaryParams.r C.L}, 𝔫.toBoundaryParams.IsOfMinimiser K → K.IsMinimalOrbit 𝔫.toBoundaryParams.hr 𝔫.toBoundaryParams.hG → ∀ {α : ℝ}, 0 ≤ α → α * (C.L : ℝ) ^ 2 ≤ c →
      h𝒳.IsInnerRegular 𝔫.toBoundaryParams hL F α → h𝒳.IsInnerConfig 𝔫 hL F (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig := Label.AreSmallOld.IsInnerRegular.exists_isInnerConfig (G := G) hr L
  have hCu : 0 ≤ K.cutFactor Q Cs := by
    have h₁ : K.B₃ * 1 ≤ K.cutFactor Q Cs * 1 := K.B₃_mul_le_cutFactor_mul Q Cs (a := 1) zero_le_one
    rw [mul_one, mul_one] at h₁
    exact (zero_le_one.trans K.one_le_B₃).trans h₁
  have hL₀ : (0 : ℝ) < (L : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 (zero_lt_one.trans hL₁)) 2
  have hq : 0 < (K.cutFactor Q Cs + 1) * (L : ℝ) ^ 2 := mul_pos (by linarith only [hCu]) hL₀
  refine ⟨K.cutFactor Q Cs, min a₂ (c / ((K.cutFactor Q Cs + 1) * (L : ℝ) ^ 2)), hCu, lt_min ha₂ (div_pos hc hq), ?_⟩
  filter_upwards [hev, eventually_ge_atTop (L * K.R₂ * K.M₁)] with eMc hin hMc C 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 hL F a ha₀ ha hF
  have hreg : h𝒳.IsInnerRegular 𝔫.toBoundaryParams hL F (K.cutFactor Q Cs * a) := hin 𝔫 h𝔫 h𝒳 hL ha₀ (ha.trans (min_le_left _ _)) hF
  refine ⟨hreg, ?_⟩
  have hLC : C.L = L := h𝔫.L_eq
  have hα : K.cutFactor Q Cs * a * (C.L : ℝ) ^ 2 ≤ c := by
    have h₁ : a * ((K.cutFactor Q Cs + 1) * (L : ℝ) ^ 2) ≤ c := (le_div_iff₀ hq).1 (ha.trans (min_le_right _ _))
    have h₂ : 0 ≤ a * (L : ℝ) ^ 2 := mul_nonneg ha₀ hL₀.le
    rw [hLC]
    linarith only [h₁, h₂]
  have hRM : L * K.R₂ * K.M₁ ≤ L ^ eMc := hMc.trans (Nat.lt_pow_self hL₁).le
  obtain rfl := hLC
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  exact Hc rfl h𝒳 𝔫 rfl hL (K := K) ⟨h𝔫.cubeTest_eq, hRM⟩ hK (mul_nonneg hCu ha₀) hα hreg

/-- **The inner configuration of an operation** (Core, `lem:inner-regular`), for small couplings: if the data `D_h` of the field of the chain are regular with the constant `a_⋆` in every treated component, then the configuration `U₂` of the inner problem is regular with the constant `Cu a_⋆`, and it is `1` outside `𝒲₂` and has the data of the inner problem as its averages. -/
theorem forSmall_innerConfig [ConnectedSpace G.carrier] (B : OperationBase G) : ∃ Cu : ℝ, 0 ≤ Cu ∧ ForSmallOperations B fun {_ _ _ _ _ _ _ n} S ↦ (∀ X ∈ S.ξ.treated, S.ℓ.IsBoxHalfRegular (S.op n) X S.A.𝔫 S.centre.oldField) →
    S.A.h𝒳.IsInnerRegular S.A.𝔫.toBoundaryParams S.A.hL S.centre.oldField (Cu * S.aStar) ∧ S.A.h𝒳.IsInnerConfig S.A.𝔫 S.A.hL S.centre.oldField (S.A.h𝒳.chainInnerField S.A.𝔫.toBoundaryParams S.A.hL S.centre.oldField).toConfig := by
  have hL₁ : 1 < B.L := lt_of_lt_of_le (by norm_num) B.hL
  obtain ⟨Cu, a₂, hCu, ha₂, m₀, hm₀⟩ : ∃ Cu a₂ : ℝ, 0 ≤ Cu ∧ 0 < a₂ ∧ ∃ m₀ : ℕ, ∀ eMc ≥ m₀, ∀ {C : CubeSystem} (𝔫 : StageNumbers C G), 𝔫.UsesMinimiserConstants B.Kₘ B.hr B.hG eMc → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) {F : Data G C.toScales} {a : ℝ}, 0 ≤ a → a ≤ a₂ →
      (∀ X ∈ 𝒳, IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfSites P X) (ℓ.boxHalfData P X F) a) →
        h𝒳.IsInnerRegular 𝔫.toBoundaryParams hL F (Cu * a) ∧ h𝒳.IsInnerConfig 𝔫 hL F (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig :=
    (B.hKₘ.exists_eventually_isInnerConfig hL₁).imp fun _ ↦ Exists.imp fun _ ↦ And.imp_right (And.imp_right eventually_atTop.1)
  refine ⟨Cu, hCu, m₀, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K hm _ _ ↦ ⟨1, 1, a₂, le_rfl, one_pos, ha₂, fun T f c ϖ _ _ _ _ hp hq hqq ↦ ?_⟩⟩
  have hp₀ : 0 < T.p₀ := by linarith only [hp]
  have hq₀ : 0 ≤ T.q₀ := by linarith only [hp₀, hq]
  refine (forSmall_basic T hp₀ hq₀ hqq (τ := 1) one_pos 0).mono fun a C _ n S _ _ haS hhalf ↦ ?_
  have huse : S.A.𝔫.UsesMinimiserConstants B.Kₘ B.hr B.hG K.eMc := by
    rw [S.h𝔫]
    exact S.hmin.usesMinimiserConstants B.hr B.hG
  have haS' : (S.op n).aStar = S.aStar := S.hop.aStar_eq n
  rw [← haS']
  exact hm₀ K.eMc hm S.A.𝔫 huse S.A.h𝒳 S.A.hL (F := S.centre.oldField) (a := (S.op n).aStar) (S.op n).aStar_pos.le (haS'.le.trans haS) fun X hX ↦ (hhalf X hX).1

end CoreLean.WilsonLoop

end
