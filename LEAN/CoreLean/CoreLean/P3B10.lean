module

public import CoreLean.P3B8
public import CoreLean.P3B9
public import CoreLean.LayerPairMainStatement

@[expose] public section

/-! # `lem:layer-pair`(i), P3B10: the deviation of the data of the moved configuration

On a support `W` with the collar, for a field `U` on the bonds of `W` with the plaquette bounds `α₀(a₀/a_i)²` on
`W ∩ Ω_i` and a form `A'` with `a_i‖A'‖ ≤ α₁` on the bonds of `W ∩ Ω_i`: at every layer bond `c` of `W`, of the layer
`j`, `M^j(𝐔)(c) = e^{iA}M^j(U)(c)` for the moved configuration `𝐔 = e^{ia₀A'}U`, with `‖A‖ ≤ K Lα₁`
(`prop:relative-average-order`(vi), `levels_moved_deviation`, with the scales `0` and `j`). For `j ≥ 1` the region of
`c` lies in `W ∩ Ω_{j-1}` (as in `supported_regular_data_of_plaq`); for `j = 0`, `A = a₀A'(c)`.
* `supportMove_value`, `bond_region_distance`, `supported_deviation`. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
  RetainedGauge RetainedInteriorStraddling RelativeAverage AxialReference LatticePaths
  RegularAverages BlockPaths LatticeKappa RetainedInteriorParentChain Metric
  RetainedStraddlingRegularity RetainedRegionalRegularAverages RetainedAxialSmallness WalkLocal
  AxialStraightLattice BoxGeometry RetainedCloseTransports LevelsBridge AverageHolo PairConcrete
  RetainedSmallField BlockFormDirichlet
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Level[" S ", " j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

/-- The form of the move on the torus: `a₀A'` on the bonds of the support, `0` elsewhere. -/
def supportMoveForm (T : SeqDom) (W : Set Fine[T]) (A' : supportBondSet T W → Mat) :
    Fin 4 → Fine[T] → Mat := fun ρ x => by
  classical
  exact if hb : (ρ, x) ∈ supportBondSet T W then aC T • A' ⟨(ρ, x), hb⟩ else 0

/-- The moved configuration, continued by the identity, is the continued configuration moved by `a₀A'`. -/
theorem supportMove_value (T : SeqDom) (W : Set Fine[T]) (U : SupportedConfig T W N)
    (A' : supportBondSet T W → Mat) :
    supportedConfigValue T W (supportMove U A') =
      moveC (supportedConfigValue T W U) (supportMoveForm T W A') := by
  classical
  funext ρ x
  by_cases hb : (ρ, x) ∈ supportBondSet T W
  · simp only [supportedConfigValue, supportMove, moveC, supportMoveForm, dite_eq_left hb, mul_smul]
  · simp only [supportedConfigValue, moveC, supportMoveForm, smul_zero, expU_zero, one_mul]
    rw [dif_neg hb, dif_neg hb, dif_neg hb, smul_zero, expU_zero, one_mul]

/-- The sites of the region of a bond of the level `J` lie within `(3/2)a_J` of both of its ends. -/
theorem bond_region_distance (S : SeqDom) {J : ℕ} (hJ : J ≤ S.k) (μ : Fin 4)
    (y : Level[S, J]) (x : Fin 4 → ℤ) (hx : Rg (hS S) J μ 0 x) (a : Bool) :
    dist (S.ef (img (hS S) (baseOf (hS S) S.mT S.k (fun σ => (y σ).val) J 0) 0 x))
      (levelPoint S J (if a then y + unit _ μ else y)) ≤ 3 / 2 * sp S.L S.k J := by
  obtain ⟨ν, hμν⟩ : ∃ ν : Fin 4, μ ≠ ν := by
    by_cases h : μ = 0
    · exact ⟨1, by simp [h]⟩
    · exact ⟨0, h⟩
  have hx' : RegularAverages.InR (hS S) J μ ν 0 x := by
    intro σ
    have h := hx σ
    refine ⟨h.1, h.2.trans ?_⟩
    have hp : 0 ≤ Lz (hS S) ^ J := pow_nonneg (Lz_pos _).le _
    by_cases h1 : σ = μ
    · simp [h1]
    · simp only [h1, or_self, ite_false, zero_add]
      split_ifs <;> linarith
  have H := plaq_region_corner_distance S hJ hμν y x hx' a false
  cases a <;> simpa [dataCorner] using H

/-- **The deviation on the layer bonds of a support** (see the module documentation). -/
theorem supported_deviation [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (T : SeqDom), hS T = h → ∀ (W : Set Fine[T]), SupportCollar T W →
      2 * T.L ≤ T.R * T.L ^ T.mM → ∀ (U : SupportedConfig T W N), (∀ b, U b ∈ G.carrier) →
      ∀ (A' : supportBondSet T W → Mat) (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ → (T.L : ℝ) ^ 2 * α₀ ≤ c →
      (T.L : ℝ) * α₁ ≤ c →
      (∀ i μ ν x, μ ≠ ν → PlaqIn (T.ef ⁻¹' T.Ω i ∩ W) μ ν x →
        hs ((plaq (supportedConfigValue T W U) μ ν x : Mat) - 1) ≤ α₀ * (a0 T / sp T.L T.k i) ^ 2) →
      (∀ i (b : supportBondSet T W), b.val ∈ supportBondSet T (T.ef ⁻¹' T.Ω i ∩ W) →
        sp T.L T.k i * ‖A' b‖ ≤ α₁) →
      ∀ cb ∈ retainedLayerBonds T (T.ef '' W), ∃ A : Mat,
        layerData T (supportedConfigValue T W (supportMove U A')) cb =
          expU (Complex.I • A) * layerData T (supportedConfigValue T W U) cb ∧
        ‖A‖ ≤ K * ((T.L : ℝ) * α₁) := by
  classical
  obtain ⟨c, Ko, hc, hKo, hDev⟩ := levels_moved_deviation G hGc h hh
  refine ⟨c, Ko + 1, hc, by linarith, ?_⟩
  intro T hTh W hW hRM U hUG A' α₀ α₁ hα₀ hα₁ hαc hα₁c hPl hA cb hcb
  subst hTh
  have hInj : Function.Injective T.ef := fun x y h =>
    (crd_zero_emb T x).symm.trans ((congrArg (crd T 0) h).trans (crd_zero_emb T y))
  have hLpos : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have ha0 : a0 T = sp T.L T.k 0 := by simp [sp, a0]
  have hnormX (ρ : Fin 4) (x : Fine[T]) (b : supportBondSet T W) (hb : b.val = (ρ, x)) :
      ‖supportMoveForm T W A' ρ x‖ ≤ a0 T * ‖A' b‖ := by
    obtain ⟨⟨ρ', x'⟩, hb'⟩ := b
    simp only at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
    unfold supportMoveForm
    rw [dif_pos hb', norm_smul]
    simp [aC, abs_of_pos (a0_pos T)]
  have hnormX0 (ρ : Fin 4) (x : Fine[T]) (hb : (ρ, x) ∉ supportBondSet T W) :
      supportMoveForm T W A' ρ x = 0 := by
    unfold supportMoveForm
    rw [dif_neg hb]
  obtain ⟨⟨j, p, μ⟩, hLB⟩ := cb
  obtain ⟨hp, hq⟩ := hcb
  change p ∈ T.ef '' W at hp
  change T.bend j p μ ∈ T.ef '' W at hq
  have hjk : j ≤ T.k := hLB.1
  let y : Level[T, j] := crd T j p
  have hyp : levelPoint T j y = p := RetainedGauge.levelPoint_crd T hjk hLB.2.1
  have hyq : levelPoint T j (y + unit _ μ) = T.bend j p μ := by
    rw [levelPoint_step T hjk, hyp, SFBounds.bend_eq_step]
  let U0 := supportedConfigValue T W U
  let X := supportMoveForm T W A'
  have hU0 : IsGField G U0 := by
    intro ρ x
    change supportedConfigValue T W U ρ x ∈ G.carrier
    unfold supportedConfigValue
    split_ifs
    · exact hUG _
    · exact G.carrier.one_mem
  rw [supportMove_value]
  show ∃ A : Mat, averaged T (moveC U0 X) j μ y = expU (Complex.I • A) * averaged T U0 j μ y ∧
    ‖A‖ ≤ (Ko + 1) * ((T.L : ℝ) * α₁)
  rcases Nat.eq_zero_or_pos j with hj0 | hjpos
  · -- the layer `0`: `A = a₀A'(c)`
    subst hj0
    refine ⟨X μ y, rfl, ?_⟩
    have hyW : y ∈ W := by
      obtain ⟨w, hwW, he⟩ := hp
      have : w = y := hInj (he.trans hyp.symm)
      exact this ▸ hwW
    have hy1W : y + unit _ μ ∈ W := by
      obtain ⟨w, hwW, he⟩ := hq
      have : w = y + unit _ μ := hInj (he.trans hyq.symm)
      exact this ▸ hwW
    have hbW : (μ, y) ∈ supportBondSet T W := ⟨hyW, hy1W⟩
    have hΩ (z : Fine[T]) : z ∈ T.ef ⁻¹' T.Ω 0 := by
      change T.ef z ∈ T.Ω 0
      rw [T.Ω_zero]; trivial
    have hb0 : (μ, y) ∈ supportBondSet T (T.ef ⁻¹' T.Ω 0 ∩ W) := ⟨⟨hΩ _, hyW⟩, ⟨hΩ _, hy1W⟩⟩
    have h1 := hnormX μ y ⟨(μ, y), hbW⟩ rfl
    have h2 := hA 0 ⟨(μ, y), hbW⟩ hb0
    rw [← ha0] at h2
    calc ‖X μ y‖ ≤ a0 T * ‖A' ⟨(μ, y), hbW⟩‖ := h1
      _ ≤ α₁ := h2
      _ ≤ (T.L : ℝ) * α₁ := le_mul_of_one_le_left hα₁ hL1
      _ ≤ (Ko + 1) * ((T.L : ℝ) * α₁) := le_mul_of_one_le_left (by positivity) (by linarith)
  · -- the layers `j ≥ 1`
    obtain ⟨d, rfl⟩ : ∃ d, j = d + 1 := ⟨j - 1, by omega⟩
    let hS' := hS T
    let K : ℝ := (((2 * hS T + 1 : ℕ) : ℝ) ^ 2)⁻¹
    have hK : K = (((T.L : ℝ)) ^ 2)⁻¹ := by
      change (((2 * hS T + 1 : ℕ) : ℝ) ^ 2)⁻¹ = _
      rw [← L_eq]
    have hK1 : ((((2 * hS T + 1 : ℕ) : ℝ)) ^ (d + 1))⁻¹ = ((T.L : ℝ) ^ (d + 1))⁻¹ := by rw [← L_eq]
    have hSize : ∀ l < d + 1, 4 * hS T + 4 ≤ nn (hS T) T.mT T.k l := by
      intro l hl
      have hExp : 2 ≤ T.mT + (T.k - l) := by have := T.one_le_mT; omega
      have hPow := Nat.pow_le_pow_right T.Lpos hExp
      have hL := L_eq T
      have h3 := T.three_le_L
      change 4 * hS T + 4 ≤ nn (hS T) T.mT T.k l
      rw [nn, ← L_eq]
      nlinarith only [hL, h3, hPow]
    have hTop : baseOf (hS T) T.mT T.k (fun σ => (y σ).val) (d + 1) (d + 1) = y := by
      funext σ
      simp [baseOf]
    have hsp : sp T.L T.k (d + 1) = T.L * sp T.L T.k d := by
      simp only [Lattices.sp, pow_succ]; ring
    have hspd := Lattices.sp_pos (k := T.k) T.Lpos d
    have hRMr : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by exact_mod_cast hRM
    -- an end of `c` in `Ω_{d+1}`
    obtain ⟨a, haΩ⟩ : ∃ a : Bool, levelPoint T (d + 1) (if a then y + unit _ μ else y) ∈ T.Ω (d + 1) := by
      rcases hLB.2.2.1 with h0 | h1
      · exact ⟨false, by simpa [hyp] using h0⟩
      · refine ⟨true, ?_⟩
        simp only [ite_true]
        rw [hyq, SFBounds.bend_eq_step]
        exact h1
    -- the region of `c` lies in `W ∩ Ω_d`
    let base := baseOf (hS T) T.mT T.k (fun σ => (y σ).val) (d + 1)
    have hRegion (x : Fin 4 → ℤ) (hx : Rg (hS T) (d + 1) μ 0 x) :
        img (hS T) (base 0) 0 x ∈ T.ef ⁻¹' T.Ω d ∩ W := by
      have hdist := bond_region_distance T hjk μ y x hx a
      set s := img (hS T) (base 0) 0 x
      have hsΩ : T.ef s ∈ T.Ω d := by
        rcases Nat.eq_zero_or_pos d with hd0 | hd
        · rw [hd0, T.Ω_zero]; trivial
        · by_contra hns
          have hk : d < T.k := by omega
          have hsep := T.sep d hd hk ⟨_, hns⟩ ⟨_, haΩ⟩
          have h2 := setDist_le (show T.ef s ∈ (T.Ω d)ᶜ from hns) haΩ
          have h3 : 3 / 2 * sp T.L T.k (d + 1) < ((T.R * T.L ^ T.mM : ℕ) : ℝ) * sp T.L T.k d := by
            rw [hsp]; nlinarith
          linarith
      refine ⟨hsΩ, ?_⟩
      rcases Nat.eq_zero_or_pos d with hd0 | hd
      · subst hd0
        refine hW s _ haΩ (hdist.trans ?_)
        have := Lattices.sp_pos (k := T.k) T.Lpos 1
        linarith
      · refine hW s (T.ef s) (T.Ω_anti (by omega) hsΩ) ?_
        rw [dist_self]
        exact mul_nonneg (by norm_num) (Lattices.sp_pos T.Lpos _).le
    have hShift0 (x : Fin 4 → ℤ) (σ : Fin 4) : img (hS T) (base 0) 0 (x + Pi.single σ 1) =
        img (hS T) (base 0) 0 x + unit _ σ := by
      simpa only [pow_zero, one_smul] using (img_unit (base 0) (AxialRegular.lat_zero' x) σ).symm
    -- the plaquettes of the region
    have hScale : (T.L : ℝ) ^ 2 * α₀ * K ^ (d + 1) = α₀ * (a0 T / sp T.L T.k d) ^ 2 := by
      have hCancel : (T.L : ℝ) ^ 2 * K = 1 := by
        rw [hK, mul_inv_cancel₀ (pow_ne_zero 2 hLpos.ne')]
      rw [CoreLean.RetainedStraddlingRegularity.fine_ratio_sq T d, ← hK, pow_succ]
      calc (T.L : ℝ) ^ 2 * α₀ * (K ^ d * K) = α₀ * K ^ d * ((T.L : ℝ) ^ 2 * K) := by ring
        _ = α₀ * K ^ d := by rw [hCancel, mul_one]
    have hPlR : ∀ ν' κ x, Lat (Lz (hS T)) 0 x → Rg (hS T) (d + 1) μ 0 x →
        Rg (hS T) (d + 1) μ 0 (x + Pi.single ν' 1) → Rg (hS T) (d + 1) μ 0 (x + Pi.single κ 1) →
        Rg (hS T) (d + 1) μ 0 (x + Pi.single ν' 1 + Pi.single κ 1) →
        hs (((plaq U0 ν' κ (img (hS T) (base 0) 0 x) : Matˣ) : Mat) - 1) ≤
          ((T.L : ℝ) ^ 2 * α₀) * ((((2 * hS T + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ (d + 1) := by
      intro ν' κ x _ r₀ r₁ r₂ r₃
      by_cases hνκ : ν' = κ
      · subst κ
        rw [plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
        have : (0 : ℝ) ≤ K := by positivity
        positivity
      · change _ ≤ (T.L : ℝ) ^ 2 * α₀ * K ^ (d + 1)
        rw [hScale]
        apply hPl d ν' κ _ hνκ
        refine ⟨hRegion x r₀, ?_, ?_, ?_⟩
        · rw [← hShift0 x ν']; exact hRegion _ r₁
        · rw [← hShift0 x κ]; exact hRegion _ r₂
        · rw [← hShift0 x ν', ← hShift0 (x + Pi.single ν' 1) κ]; exact hRegion _ r₃
    -- the move on the region
    have hXR : ∀ ρ x, Lat (Lz (hS T)) 0 x → Rg (hS T) (d + 1) μ 0 x →
        Rg (hS T) (d + 1) μ 0 (x + Lz (hS T) ^ 0 • Pi.single ρ 1) →
        ‖X ρ (img (hS T) (base 0) 0 x)‖ ≤ ((T.L : ℝ) * α₁) * ((((2 * hS T + 1 : ℕ) : ℝ)) ^ (d + 1))⁻¹ := by
      intro ρ x _ r₀ r₁
      rw [pow_zero, one_smul] at r₁
      have hs0 := hRegion x r₀
      have hs1 : img (hS T) (base 0) 0 x + unit _ ρ ∈ T.ef ⁻¹' T.Ω d ∩ W := by
        rw [← hShift0 x ρ]; exact hRegion _ r₁
      have hRHS : 0 ≤ ((T.L : ℝ) * α₁) * ((((2 * hS T + 1 : ℕ) : ℝ)) ^ (d + 1))⁻¹ := by positivity
      by_cases hb : (ρ, img (hS T) (base 0) 0 x) ∈ supportBondSet T W
      · have h1 := hnormX ρ _ ⟨_, hb⟩ rfl
        have h2 := hA d ⟨_, hb⟩ ⟨hs0, hs1⟩
        refine h1.trans ?_
        rw [hK1]
        have hratio : a0 T = sp T.L T.k d * ((T.L : ℝ) ^ d)⁻¹ := by
          rw [ha0]; simp only [Lattices.sp, pow_zero, one_mul]
          field_simp
        rw [hratio]
        have hpow : ((T.L : ℝ) ^ (d + 1))⁻¹ * T.L = ((T.L : ℝ) ^ d)⁻¹ := by
          rw [pow_succ]; field_simp
        calc sp T.L T.k d * ((T.L : ℝ) ^ d)⁻¹ * ‖A' ⟨_, hb⟩‖
            = (sp T.L T.k d * ‖A' ⟨_, hb⟩‖) * ((T.L : ℝ) ^ d)⁻¹ := by ring
          _ ≤ α₁ * ((T.L : ℝ) ^ d)⁻¹ := mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = (T.L : ℝ) * α₁ * ((T.L : ℝ) ^ (d + 1))⁻¹ := by rw [← hpow]; ring
      · change ‖supportMoveForm T W A' ρ _‖ ≤ _
        rw [hnormX0 ρ _ hb, norm_zero]
        exact hRHS
    have hαc' : (T.L : ℝ) ^ 2 * α₀ ≤ c := hαc
    obtain ⟨A, hAeq, hAn⟩ := hDev T.mT T.k (d + 1) μ hjk hSize (fun σ => (y σ).val) U0 X
      ((T.L : ℝ) ^ 2 * α₀) ((T.L : ℝ) * α₁) hU0 (by positivity) (by positivity) hαc' hα₁c
      hPlR hXR
    rw [hTop] at hAeq
    exact ⟨A, hAeq, hAn.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩

end

end CoreLean.RetainedVariational
