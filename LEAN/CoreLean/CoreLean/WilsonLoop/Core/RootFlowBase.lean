module

public import CoreLean.WilsonLoop.Core.CentredMinimiserRestrict
public import CoreLean.WilsonLoop.Core.FlowBaseGauge
public import CoreLean.WilsonLoop.Core.PairBase
public import CoreLean.WalkBondAd

/-!
# The base of a pair is a base of the flow

Core, `lem:reference-field`(ii), `lem:root-base`, `lem:frame-base`: the base `W` of a pair is, up to a complex gauge transformation, the minimiser of a sequence of domains.  For every finer sequence on a smaller support it is there, up to a complex gauge transformation, the minimiser of the finer sequence at its own averages.  This is the condition on the base in `lem:collar-flow`
(`LocalisedSetting.IsFlowBase`).

## Main statements

* `HasSupportMovedMinimiser.exists_isFlowBase`: **the base of a pair in one setting of a chain**.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo RetainedVariational SupportField SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **The base of a pair is a base of the flow** (Core, `lem:reference-field`(ii), `lem:root-base`): there are `c > 0`, `A₁ ≥ 1` and `ϱ`, depending on `G` and on the numbers of `thm:minimiser` and `thm:background-field` only, with the following property.  Let `W` be a base over the gauge field `U` for a label whose domains contain those of the localised sequence of a setting, on a
set which contains the domain `Y'` of the setting, with the constants `ε ≤ c` and `η`, `A₁η ≤ ε`.  Let `U` be a reference field of the setting with its centre `Z` at data which is regular with the constant `ε`, and let `W = e^{ia₀𝐒}U` satisfy the conditions of a base with the constant `τ₀`.  Then `W` is a base of `lem:collar-flow` in the setting, with
`g₀(x) = v(x)v(c(x))⁻¹` for the transformation `v` of the base of the pair. -/
theorem HasSupportMovedMinimiser.exists_isFlowBase [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ c A₁ ϱ : ℝ, 0 < c ∧ 1 ≤ A₁ ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R'] (𝔖 : LocalisedSetting he R he' R') {ν : FlowNumbers}, K.Fits 𝔖.D' → ϱ ≤ ((R' * S.L ^ e' : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e' → 27 ≤ R' → ν.a₀v = K.a₀v →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (T : 𝔖.D'.Support K.eM₁ heM₁ K.R₂), T.sites = 𝔖.Y → ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ c → ∀ {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S} {t : ℝ}, IsReferenceField 𝔖 hG t U → 0 ≤ t → t ≤ c → 𝔖.IsReferenceCentre hr hG ν U Z → IsRegularData hr 𝔖.D' 𝔖.Y Z.data ε →
      𝔖.D'.IsCentreAt hr hG 𝔖.Y K.a₀v K.a₁v Kd ε Z.data Z → ∀ {τ₀ : ℝ} {A : Form1 N S.size} {W : Config N S.size}, IsBaseRep 𝔖 hG ν.βd τ₀ (U.extend 1).toConfig A W → ∀ {η : ℝ} {j : ℕ} {Λ : ℕ → Finset (Site S.size)} {X : Finset (Site S.size)}, 0 ≤ η → A₁ * η ≤ ε →
      K.IsMinimiserBase hr hG Kd S ϱ ε η j Λ X (U.extend 1).toConfig W → 𝔖.Y ⊆ X → (∀ l ≤ j, 𝔖.D'.Ω l ⊆ Λ l) → (∀ l, j < l → 𝔖.D'.Ω l = ∅) → ∃ g₀ : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, 𝔖.IsFlowBase hG ν U Z τ₀ ⟨W, A, g₀⟩ := by
  obtain ⟨c₁, A₂, ϱ₁, hc₁, hA₂, hres⟩ := hS.exists_centredMinimiser_restrict_eq hK
  obtain ⟨c₂, ϱ₂, hc₂, hcov⟩ := hS.exists_centredMinimiser_gauge_eq hK
  rcases Nat.eq_zero_or_pos (L / 2) with hL0 | hL0
  · refine ⟨1, 1, 1, one_pos, le_rfl, fun {S} hS ↦ absurd S.three_le_L ?_⟩
    omega
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  obtain ⟨c₃, hc₃, hreal⟩ := exists_fieldAverage_eq_complexAverage hr hL0
  refine ⟨min (min c₁ c₂) (min (c₃ / (L : ℝ) ^ 2) (1 / 4)), 6 * A₂, max ϱ₁ ϱ₂, by positivity, by linarith only [hA₂], ?_⟩
  intro S hSL hmT e e' he he' R R' _ 𝔖 ν hfit hϱ hM hR ha₀ heM₁ T hTY ε hε hεc U Z t hU ht htc hZ hreg hcen τ₀ A W hW η j Λ X hη hAη hbase hYX hΛ hΛ₀
  obtain ⟨e₁, he₁, R₁, _, D, heM₁', T₁, Z₁, V, g, u, ⟨hfit₁, hR₁, hM₁, hϱ'⟩, hΛD, hXT, hreg₁, hcen₁, hV, hg, hUu, hWv⟩ := hbase
  simp only [le_min_iff, max_le_iff] at hεc htc hϱ hϱ'
  have hYT := hYX.trans hXT
  have hΩ (l : ℕ) : 𝔖.D'.Ω l ⊆ D.Ω l := by
    by_cases hl : l ≤ j
    · exact (hΛ l hl).trans (hΛD l hl)
    · rw [hΛ₀ l (not_le.1 hl)]
      exact empty_subset _
  have hYX' := 𝔖.Y_subset_X
  have H := hK.minimiserHyp hfit T
  have hRM : 2 * S.L ≤ R' * S.L ^ e' := H.two_mul_L_le
  have hblocks : 𝔖.D'.ContainsLayerBlocks 𝔖.Y := hTY ▸ H.containsLayerBlocks
  obtain ⟨v, hv⟩ : ∃ v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, ∀ x, v x = g x * (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) := ⟨_, fun _ ↦ rfl⟩
  have hcells {i : ℕ} (hi : i ≤ S.k) {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ 𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y) : S.bondCells hi b ⊆ 𝔖.Y := by
    obtain ⟨h₁, h₂⟩ := mem_inter.1 hb
    exact hblocks i hi b h₁ (Scales.mem_bondsWithin.1 h₂).1 (Scales.mem_bondsWithin.1 h₂).2
  -- the averages on the bonds of the layers of a transform
  have havg {P Q : Config N S.size} {q : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hPQ : EqOnBondsIn 𝔖.Y P (Q.gauge q)) {i : ℕ} (hi : i ≤ S.k) {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ 𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y) :
      S.complexAverages P i b.1 b.2 = ComplexData.gauge (S.complexAverages Q) (𝔖.D'.cellGauge q) i b.1 b.2 := by
    have hl := (𝔖.D'.mem_layerBonds.1 (mem_inter.1 hb).1).2
    rw [ComplexData.gauge_apply_of_le _ _ hi, Scales.complexAverages_of_le _ hi, Scales.complexAverages_of_le _ hi, Scales.complexAverage_congr (hPQ.mono (hcells hi hb)), Scales.complexAverage_gauge]
    have e₂ := DomainSeq.cellGauge_centre_of_notMem q hi hl.2
    simp only [Config.gauge, DomainSeq.cellGauge_centre_of_notMem _ hi hl.1]
    exact congrArg (fun w ↦ _ * w⁻¹) e₂.symm
  -- the data of the centre are the averages of the gauge field
  have hdata {i : ℕ} (hi : i ≤ S.k) {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ 𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y) : Z.data.toComplex i b.1 b.2 = S.complexAverages (U.extend 1).toConfig i b.1 b.2 := by
    have hplaq : 𝔖.D'.PlaqDevLE 𝔖.Y t (U.extend 1) := fun j hj p hp ↦ hU.mem_regularFields.1 j hj p (plaquettesIn_mono (Finset.inter_subset_inter hYX' (𝔖.Ω_subset j)) hp)
    have hbΩ : b ∈ S.bondsMeeting i hi (𝔖.D'.Ω i) := Scales.mem_bondsMeeting.2 (𝔖.D'.mem_layerBonds.1 (mem_inter.1 hb).1).1
    have h₁ := 𝔖.D'.plaqLeOnBlocks_of_plaqDev_le hRM ht hplaq hi hbΩ (hcells hi hb)
    have h₂ : (S.L : ℝ) ^ 2 * t ≤ c₃ := by
      have := htc.2.1
      rw [← hSL, le_div_iff₀' (by rw [hSL]; positivity)] at this
      exact this
    have h₃ := hreal (by have := S.L_eq_two_mul_blockRadius_add_one; omega) (hn := hi) (by positivity) h₂ h₁
    rw [Scales.complexAverages_of_le _ hi, ← h₃, Data.toComplex_apply, hZ.data_eq i hi b (mem_inter.1 hb).1 (mem_inter.1 hb).2, Data.averages_apply_of_le]
  -- the centre of the localised sequence for the field of the base
  obtain ⟨V₀, hV₀⟩ : ∃ V₀ : Data G S, V₀ = Z.data.gauge (𝔖.D'.cellGauge fun x ↦ (u x)⁻¹) := ⟨_, rfl⟩
  have hV₀u : V₀.gauge (𝔖.D'.cellGauge u) = Z.data := by
    rw [hV₀, Data.gauge_gauge]
    convert Data.gauge_one Z.data using 2
    funext x
    exact mul_inv_cancel _
  have hregV : IsRegularData hr 𝔖.D' T.sites V₀ ε := by
    rw [hTY, hV₀]
    exact (isRegularData_gauge_iff hr _ _ _ _ _).2 hreg
  obtain ⟨Z', hZ'⟩ := DomainSeq.exists_isCentreAt (D := 𝔖.D') (hr := hr) (hG := hG) (W := T.sites) (a₀v := K.a₀v) (a₁v := K.a₁v) (Kd := Kd) (ε := ε) V₀
  have hmove : ∀ i (hi : i ≤ S.k), G.IsMoveOn (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi T.sites) (V₀.toComplex i) 0 (S.complexAverages Z₁.field.toConfig i) := by
    intro i hi b hb
    rw [hTY] at hb
    refine ⟨0, (G.lieCSubmodule hG).zero_mem, norm_zero.le, ?_⟩
    have h₁ : EqOnBondsIn 𝔖.Y Z₁.field.toConfig ((U.extend 1).toConfig.gauge fun x ↦ (((u x)⁻¹ : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ)) := fun b hb ↦ by
      simp only [Config.gauge, hUu b (bondsIn_mono hYX hb), Subgroup.coe_inv]
      group
    rw [smul_zero, expU_zero, one_mul, havg h₁ hi hb, hV₀, Data.toComplex_gauge, ComplexData.gauge_apply_of_le _ _ hi, ComplexData.gauge_apply_of_le _ _ hi]
    simp only [Config.gauge, hdata hi hb]
    rfl
  -- the minimiser of the base is the one of the localised sequence, and its transform is that at the averages of `W`
  obtain ⟨r₁, r₂, r₃⟩ := hres hmT hfit₁ hϱ'.1 hM₁ hR₁ hfit hϱ.1 hM hR T₁ T (hTY ▸ hYT) hΩ hε hεc.1.1 hreg₁ hcen₁ hregV hZ' hη le_rfl (by linarith only [hAη, mul_nonneg (zero_le_one.trans hA₂) hη]) hmove hV
  rw [add_zero] at r₁
  obtain ⟨-, q₂, q₃⟩ := hcov hmT hfit hϱ.2 hM hR T (h₀ := u) (Z' := Z) hε hεc.1.2 hregV hZ' (by rw [hTY, hV₀u]; exact hcen) (η := A₂ * η) (mul_nonneg (zero_le_one.trans hA₂) hη) (by linarith only [hAη]) r₁ fun x ↦ (hg x).imp fun _ h ↦ ⟨h.1, h.2.1.trans (le_mul_of_one_le_left hη hA₂), h.2.2⟩
  rw [hTY] at q₂ q₃ r₃
  have hWc : ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y → S.complexAverages W i b.1 b.2 = ComplexData.gauge (S.complexAverages (D.centredMinimiser hG T₁.sites Z₁ V)) (𝔖.D'.cellGauge fun x ↦ g x * (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) i b.1 b.2 :=
    fun i hi b hb hbY ↦ havg (hWv.mono hYX) hi (mem_inter.2 ⟨hb, hbY⟩)
  have hAd (l : Matrix (Fin N) (Fin N) ℂ) (hl : ‖l‖ ≤ 1 / 24) (Y : Matrix (Fin N) (Fin N) ℂ) : ‖Ad (expU (Complex.I • l)) Y‖ ≤ 5 / 4 * ‖Y‖ := by
    have h₁ : Real.exp (1 / 24) * Real.exp (1 / 24) ≤ 5 / 4 := by
      have h₂ : 11 / 12 ≤ Real.exp (-(1 / 12)) := le_trans (by norm_num) (Real.add_one_le_exp _)
      rw [Real.exp_neg] at h₂
      rw [← Real.exp_add, (by norm_num : (1 : ℝ) / 24 + 1 / 24 = 1 / 12)]
      exact ((le_inv_comm₀ (by norm_num) (Real.exp_pos _)).1 h₂).trans (by norm_num)
    have h₂ : ‖(((expU (Complex.I • l))⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ Real.exp (1 / 24) := by
      rw [← expU_I_smul_neg]
      exact (CoreLean.WalkLocal.norm_expU_le _).trans (Real.exp_le_exp.2 (by rwa [norm_neg]))
    have h₃ := (CoreLean.WalkLocal.norm_expU_le l).trans (Real.exp_le_exp.2 hl)
    have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul h₃ h₂ (norm_nonneg _) (Real.exp_pos _).le) (norm_nonneg Y)
    refine ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans (le_trans (le_of_eq (by ring)) (h₄.trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg Y))))
  have hvm (y : Site S.size) : v y ∈ G.complexified := by
    obtain ⟨l, hl, -, e₁⟩ := hg y
    rw [hv, e₁]
    exact mul_mem (expU_mem_complexified hG hl) (carrier_le_complexified G G.isClosed_mats (isConnected_iff_connectedSpace.2 inferInstance) (u y).2)
  refine ⟨fun x ↦ v x * (v (bc 𝔖.D'.toDomSeq x))⁻¹, hW, ?_, ?_, fun x _ ↦ ?_, fun x _ ↦ ?_, fun x _ X ↦ ?_⟩
  · rw [ha₀]
    exact (DomainSeq.isMinimiserAtDefined_congr hWc).2 q₂
  · rw [DomainSeq.minimiserAt_congr hWc]
    intro b hb
    have h₁ : 𝔖.D'.minimiserAt hG 𝔖.Y Z _ b.1 b.2 = _ := q₃ b hb
    have h₂ := hWv b (bondsIn_mono hYX hb)
    have h₃ := r₃ b hb
    change W b.1 b.2 = v b.2 * (v (bc 𝔖.D'.toDomSeq b.2))⁻¹ * _ * (v (b.2 + unit _ b.1) * (v (bc 𝔖.D'.toDomSeq (b.2 + unit _ b.1)))⁻¹)⁻¹
    rw [h₂, h₁]
    simp only [Config.gauge, DomainSeq.cellGauge, hv, h₃]
    group
  · exact mul_mem (hvm x) (inv_mem (hvm _))
  · simp only [bc_bc, mul_inv_cancel]
  · have h₁ (y : Site S.size) (Y : Matrix (Fin N) (Fin N) ℂ) : ‖Ad (v y) Y‖ ≤ 5 / 4 * ‖Y‖ ∧ ‖Ad (v y)⁻¹ Y‖ ≤ 5 / 4 * ‖Y‖ := by
      obtain ⟨l, -, hl, e₁⟩ := hg y
      have hl' : ‖l‖ ≤ 1 / 24 := by nlinarith only [hl, hAη, hεc.2.2, hη, hA₂]
      rw [hv, mul_inv_rev, Ad_mul, Ad_mul, GaugeGroup.opNorm_Ad (inv_mem (u y).2), e₁, ← expU_I_smul_neg]
      exact ⟨(hAd l hl' _).trans_eq (by rw [GaugeGroup.opNorm_Ad (u y).2]), hAd _ (by rwa [norm_neg]) Y⟩
    have hX := norm_nonneg X
    rw [mul_inv_rev, inv_inv, Ad_mul, Ad_mul]
    exact ⟨by linarith only [(h₁ x (Ad (v (bc 𝔖.D'.toDomSeq x))⁻¹ X)).1, (h₁ (bc 𝔖.D'.toDomSeq x) X).2, hX], by linarith only [(h₁ (bc 𝔖.D'.toDomSeq x) (Ad (v x)⁻¹ X)).1, (h₁ x X).2, hX]⟩

end CoreLean.WilsonLoop

end
