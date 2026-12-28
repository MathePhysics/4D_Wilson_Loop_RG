module

public import CoreLean.P3B13a
public import CoreLean.P3B11
public import CoreLean.P3B6
public import CoreLean.P3S1

@[expose] public section

/-! # `lem:layer-pair`(i), P3B13b: the chart exists

In the setting of `LayerPairItoVStatementT`: the localised sequence `𝖲_Y` has the wide collar (`localised_wideCollar`),
its reblocked sequence the collar and `2L ≤ RM`; the data `V₀` of `U` are in `G` (`layerData_mem`) and regular with
`2L²α₀` (`supported_regular_data_of_plaq`, `lem:two-minimisers`(i)); the deviation `B` is defined with
`‖B‖_∞ ≤ K Lα₁` (`supportDeviation_bound`); with `ε₁ = 2L²α₀ + 2(K + 1)Lα₁`, `‖B‖_∞ < ε₁ ≤ C_dε₁`, and `ε₁` is
admissible for `c_dl` small. The orbit clause of `P₀` (`DerivedConstants.Good`) gives the orbit of the minimal
configurations, and `supportChart_exists` the chart. The conditions on the block sizes: `M_c ≥ LR₂M₁` and
`27M_c ≥ ϱ_b ≥ ϱ` (`eq:layer-condition`, `eq:layer-condition-operators`), `R₂ ≥ 2`, `M ≥ 2(27 + L)M_c`, `m_M ≤ m_𝕋`.
* `localisedDomain_subset`, `localisedDomain_empty`, `layerPair_chart_exists`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  LatticeKappa WalkFamilies

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Torus[" T "]" => Tor (ellT (SeqDom.L T) (SeqDom.mT T))

/-- The domains of the localised sequence lie in those of the sequence. -/
theorem localisedDomain_subset (S : SeqDom) (m₁ mc p : ℕ) (X : Set (Torus[S])) (i : ℕ) :
    localisedDomain S m₁ mc p X i ⊆ S.Ω i := by
  unfold localisedDomain
  split_ifs with h0 hp
  · subst h0; rw [S.Ω_zero]
  · exact iUnion₂_subset fun c hc => hc.1.2
  · exact empty_subset _

theorem localisedDomain_empty (S : SeqDom) (m₁ mc p : ℕ) (X : Set (Torus[S])) {i : ℕ} (hi : p < i) :
    localisedDomain S m₁ mc p X i = ∅ := by
  unfold localisedDomain
  rw [if_neg (by omega), if_neg (by omega)]

/-- The conditions on the block sizes of a setting `Q` (`eq:layer-condition`, `eq:layer-condition-operators`). -/
theorem pairSetting_geometry {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S)
    (hR₂ : 2 ≤ Q.P.R₂) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) :
    S.L * Q.P.R₂ * S.L ^ Q.P.m₁ ≤ S.L ^ Q.mc ∧ Q.P.ϱ ≤ ((27 * S.L ^ Q.mc : ℕ) : ℝ) ∧ 1 ≤ Q.mc ∧
      Q.mc + 1 ≤ S.mM ∧ 10 * S.L ^ Q.mc < S.L ^ S.mT ∧ Q.P.R₂ ≤ 27 * S.L ^ (Q.mc - Q.P.m₁) := by
  have hCond := Q.isMc.1
  have hMesh_r : (S.L : ℝ) * Q.layer.R₂ * Q.layer.M₁ ≤ (S.L : ℝ) ^ Q.mc := hCond.1
  rw [Q.layer_R₂, Q.layer_M₁] at hMesh_r
  have hMesh : S.L * Q.P.R₂ * S.L ^ Q.P.m₁ ≤ S.L ^ Q.mc := by exact_mod_cast hMesh_r
  have hϱ27 : Q.P.ϱ ≤ ((27 * S.L ^ Q.mc : ℕ) : ℝ) := by
    have h1 := hCond.ϱb_le
    push_cast
    linarith
  have hL2 : 2 ≤ S.L := by have := S.three_le_L; omega
  have hmc1 : 1 ≤ Q.mc := by
    by_contra h0
    have h00 : Q.mc = 0 := by omega
    rw [h00, pow_zero] at hMesh
    have h1 : 1 ≤ S.L ^ Q.P.m₁ := Nat.one_le_pow _ _ S.Lpos
    have : 2 * 2 * 1 ≤ S.L * Q.P.R₂ * S.L ^ Q.P.m₁ := Nat.mul_le_mul (Nat.mul_le_mul hL2 hR₂) h1
    omega
  have hpos : 0 < S.L ^ Q.mc := pow_pos S.Lpos _
  have hlt : S.L ^ Q.mc * S.L < 2 * (27 + S.L) * S.L ^ Q.mc := by
    rw [mul_comm (S.L ^ Q.mc)]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hpos
  have hmcM : Q.mc + 1 ≤ S.mM := by
    have h1 : S.L ^ (Q.mc + 1) < S.L ^ S.mM := by
      rw [pow_succ]; exact lt_of_lt_of_le hlt hM
    exact ((Nat.pow_lt_pow_iff_right (by omega)).1 h1).le
  have hTor : 10 * S.L ^ Q.mc < S.L ^ S.mT := by
    have h10 : 10 * S.L ^ Q.mc < 2 * (27 + S.L) * S.L ^ Q.mc :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    exact lt_of_lt_of_le h10 (hM.trans (Nat.pow_le_pow_right S.Lpos S.mM_le))
  have hR₂TY : Q.P.R₂ ≤ 27 * S.L ^ (Q.mc - Q.P.m₁) := by
    have hsplit : S.L ^ Q.mc = S.L ^ (Q.mc - Q.P.m₁) * S.L ^ Q.P.m₁ := by
      rw [← pow_add, Nat.sub_add_cancel Q.m₁_le]
    rw [hsplit] at hMesh
    have h1 : S.L * Q.P.R₂ ≤ S.L ^ (Q.mc - Q.P.m₁) :=
      Nat.le_of_mul_le_mul_right hMesh (pow_pos S.Lpos _)
    have h2 : Q.P.R₂ ≤ S.L * Q.P.R₂ := Nat.le_mul_of_pos_left _ S.Lpos
    omega
  exact ⟨hMesh, hϱ27, hmc1, hmcM, hTor, hR₂TY⟩

/-- `L²α₀ ≤ c` and `Lα₁ ≤ c` from `L^{m_M}(α₀ + α₁) ≤ c`, `m_M ≥ 2`. -/
theorem chart_small {Lr : ℝ} (hL : 1 ≤ Lr) {mM : ℕ} (hm : 2 ≤ mM) {α₀ α₁ c : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁)
    (h : Lr ^ mM * (α₀ + α₁) ≤ c) : Lr ^ 2 * α₀ ≤ c ∧ Lr * α₁ ≤ c := by
  have h2 : Lr ^ 2 ≤ Lr ^ mM := pow_le_pow_right₀ hL hm
  have h1 : Lr ≤ Lr ^ mM := by
    calc Lr = Lr ^ 1 := (pow_one _).symm
      _ ≤ Lr ^ mM := pow_le_pow_right₀ hL (by omega)
  have hp : 0 ≤ Lr ^ mM := by positivity
  constructor
  · calc Lr ^ 2 * α₀ ≤ Lr ^ mM * α₀ := mul_le_mul_of_nonneg_right h2 hα₀
      _ ≤ Lr ^ mM * (α₀ + α₁) := mul_le_mul_of_nonneg_left (by linarith) hp
      _ ≤ c := h
  · calc Lr * α₁ ≤ Lr ^ mM * α₁ := mul_le_mul_of_nonneg_right h1 hα₁
      _ ≤ Lr ^ mM * (α₀ + α₁) := mul_le_mul_of_nonneg_left (by linarith) hp
      _ ≤ c := h

/-- The hypotheses of `lem:layer-pair` on the localised sequence `T_Y`: its domains lie in those of `S` and are empty
beyond `n + 1`. -/
theorem layerPair_hyps {G : GaugeGroup N} {hG : G.LieInput} (S : SeqDom) (n : ℕ) (Q : PairSetting hG S)
    (hn : n < S.k) (h27 : 27 ≤ S.R) (hmc : Q.mc ≤ S.mM) (Y Ys : Set (Tor (ellT S.L S.mT))) :
    let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' Ys
    ∀ (U : SupportedConfig TY Yf N) (A' : supportBondSet TY Yf → Mat) (α₀ α₁ : ℝ),
      (∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i)) μ ν x →
        hs ((plaq (supportedConfigValue TY Yf U) μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k i) ^ 2) →
      (∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf, b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i)) →
        sp S.L S.k i * ‖A' b‖ ≤ α₁) →
      (∀ i μ ν x, μ ≠ ν → PlaqIn (TY.ef ⁻¹' TY.Ω i ∩ Yf) μ ν x →
        hs ((plaq (supportedConfigValue TY Yf U) μ ν x : Mat) - 1) ≤ α₀ * (a0 TY / sp TY.L TY.k i) ^ 2) ∧
      (∀ i (b : supportBondSet TY Yf), b.val ∈ supportBondSet TY (TY.ef ⁻¹' TY.Ω i ∩ Yf) →
        sp TY.L TY.k i * ‖A' b‖ ≤ α₁) := by
  intro SY TY Yf U A' α₀ α₁ hPl0 hA0
  constructor
  · intro i μ ν x hμν hx
    by_cases hi : i ≤ n + 1
    · have hsub : TY.ef ⁻¹' TY.Ω i ∩ Yf ⊆ SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i) := fun z hz =>
        ⟨hz.2, localisedDomain_subset S Q.P.m₁ Q.mc (n + 1) Y i hz.1⟩
      exact hPl0 i hi μ ν x hμν ⟨hsub hx.1, hsub hx.2.1, hsub hx.2.2.1, hsub hx.2.2.2⟩
    · have hE : TY.Ω i = ∅ := localisedDomain_empty S Q.P.m₁ Q.mc (n + 1) Y (by omega)
      have h1 := hx.1.1
      rw [Set.mem_preimage, hE] at h1
      exact absurd h1 (Set.notMem_empty _)
  · intro i b hb
    by_cases hi : i ≤ n + 1
    · have hsub : TY.ef ⁻¹' TY.Ω i ∩ Yf ⊆ SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i) := fun z hz =>
        ⟨hz.2, localisedDomain_subset S Q.P.m₁ Q.mc (n + 1) Y i hz.1⟩
      exact hA0 i hi b ⟨hsub hb.1, hsub hb.2⟩
    · have hE : TY.Ω i = ∅ := localisedDomain_empty S Q.P.m₁ Q.mc (n + 1) Y (by omega)
      have h1 := hb.1.1
      rw [Set.mem_preimage, hE] at h1
      exact absurd h1 (Set.notMem_empty _)

/-- **The chart of `lem:layer-pair`(i) exists** (see the module documentation). -/
theorem layerPair_chart_exists (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ cdl K : ℝ, 0 < cdl ∧ 0 ≤ K ∧ ∀ (S : SeqDom) (n : ℕ) (Q : PairSetting hG S), S.L = R₀.L →
      Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb → (hn : n < S.k) → (h27 : 27 ≤ S.R) →
      (hmc : Q.mc ≤ S.mM) → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ Y : Set (Tor (ellT S.L S.mT)), IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y →
  ∀ Ys : Set (Tor (ellT S.L S.mT)), LayerSupport S Y Ys →
    let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' Ys
    ∀ α₀ α₁ : ℝ, 0 < α₀ → 0 < α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ cdl →
    ∀ (U : SupportedConfig TY Yf N) (A' : supportBondSet TY Yf → Mat),
      (∀ b, U b ∈ G.carrier) →
      (∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i)) μ ν x →
        hs ((plaq (supportedConfigValue TY Yf U) μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k i) ^ 2) →
      (∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf, b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i)) →
        sp S.L S.k i * ‖A' b‖ ≤ α₁) →
      Nonempty (SupportChart hG SY Q.P Q.m₁_le Ys U (supportMove U A')) ∧
        ‖supportDeviation hG SY Q.P Q.m₁_le Ys U (supportMove U A')‖ ≤ K * ((S.L : ℝ) * α₁) ∧
        ∃ ε₁ : ℝ, 0 ≤ ε₁ ∧ ε₁ ≤ (2 + 2 * (K + 1)) * ((S.L : ℝ) ^ 2 * α₀ + (S.L : ℝ) * α₁) ∧
          RetainedSupportedMinimalOrbitAt hG TY Yf (supportData hG SY Q.P Q.m₁_le Ys U) Q.P.aV0 (Q.P.B₃ * ε₁) := by
  classical
  let h := hS R₀
  have hh : 1 ≤ h := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨c8, hc8, hReg⟩ := supported_regular_data_of_plaq G hGc h hh
  obtain ⟨cdev, K, hcdev, hK, hDev⟩ := supportDeviation_bound G hGc h hh
  obtain ⟨cmem, hcmem, hMem⟩ := layerData_mem G hGc h hh
  obtain ⟨cSmall, hcSmall, hChart⟩ := supportChart_exists G hG hGc hconn h hh
  obtain ⟨hm₂, hR₁, hR₂, haV0, haV1, hB₃, hOrb⟩ := hP₀
  set L : ℝ := (R₀.L : ℝ) with hLdef
  have hL3 : (3 : ℝ) ≤ L := by rw [hLdef]; exact_mod_cast R₀.three_le_L
  have hLpos : 0 < L := by linarith
  let E : ℝ := 2 + 2 * (K + 1)
  have hE : 0 < E := by positivity
  have hB₃pos : 0 < P₀.B₃ := by linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨cdl, hcdl, k1, k2, k3, k4, k5, k6, k7⟩ : ∃ cdl : ℝ, 0 < cdl ∧ cdl ≤ c8 ∧ cdl ≤ cdev ∧ cdl ≤ cmem ∧
      cdl ≤ Real.log 2 / (2 * (K + 1)) ∧ cdl ≤ P₀.aV1' / (P₀.C_d' * E) ∧
      cdl ≤ cSmall / (L ^ 2 * P₀.B₃ * E) ∧ cdl ≤ P₀.aV1 / E := by
    have := P₀.aV1'_pos
    have := P₀.C_d'_pos
    refine ⟨min (min (min c8 cdev) (min cmem (Real.log 2 / (2 * (K + 1)))))
      (min (min (P₀.aV1' / (P₀.C_d' * E)) (cSmall / (L ^ 2 * P₀.B₃ * E))) (P₀.aV1 / E)),
      lt_min (lt_min (lt_min hc8 hcdev) (lt_min hcmem (by positivity)))
        (lt_min (lt_min (by positivity) (by positivity)) (by positivity)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    · exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    · exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨cdl, K, hcdl, hK, ?_⟩
  intro S n Q hSL hSame hϱ hn h27 hmc hM Y hY Ys hYs SY TY Yf α₀ α₁ hα₀ hα₁ hsmall U A' hUG hPl0 hA0
  obtain ⟨e_m₁, e_R₁, e_R₂, e_aV0, e_aV1, e_B₃, e_Cd, e_Cd', -, e_aV1', -, -, -, -, -⟩ := hSame
  have hSLr : (S.L : ℝ) = L := by rw [hLdef]; exact_mod_cast hSL
  -- the conditions on the block sizes
  have hR₂2 : 2 ≤ Q.P.R₂ := by rw [e_R₂]; omega
  obtain ⟨hMesh, hϱ27', hmc1, hmcM, hTor, hR₂TY'⟩ := pairSetting_geometry Q hR₂2 hM hϱ
  have hϱ27 : Q.P.ϱ ≤ ((SY.R * SY.L ^ SY.mM : ℕ) : ℝ) := hϱ27'
  have hmM2 : 2 ≤ S.mM := by omega
  -- the collars
  have hWide : RetainedSupportWideCollar SY Q.P.m₁ Q.P.R₂ Ys :=
    LayerSupport.wideCollar hn hmc h27 hmcM hY hYs hMesh
  have hcol : SupportCollar TY Yf := supportCollar_of_wide SY Q.m₁_le _ hWide hR₂2
  have hRM : 2 * TY.L ≤ TY.R * TY.L ^ TY.mM :=
    reblock_two_L_le SY Q.m₁_le _ (by change 2 ≤ 27; norm_num) hmc1
  have hTh : hS TY = h := by
    change (S.L - 1) / 2 = (R₀.L - 1) / 2
    rw [hSL]
  -- the hypotheses on the localised sequence
  obtain ⟨hPl, hA⟩ := layerPair_hyps S n Q hn h27 hmc Y Ys U A' α₀ α₁ hPl0 hA0
  -- the smallness
  obtain ⟨hα₀c, hα₁c⟩ := chart_small (by exact_mod_cast S.Lpos : (1 : ℝ) ≤ S.L) hmM2 hα₀.le hα₁.le hsmall
  have hTL : (TY.L : ℝ) = S.L := rfl
  -- the deviation
  have hlogK : K * ((TY.L : ℝ) * α₁) < Real.log 2 := by
    rw [hTL]
    have h1 : K * ((S.L : ℝ) * α₁) ≤ (K + 1) * cdl :=
      (mul_le_mul_of_nonneg_left hα₁c hK).trans (mul_le_mul_of_nonneg_right (by linarith) hcdl.le)
    have h2 : (K + 1) * cdl ≤ Real.log 2 / 2 := by
      have := mul_le_mul_of_nonneg_left k4 (by linarith : (0 : ℝ) ≤ K + 1)
      rw [show (K + 1) * (Real.log 2 / (2 * (K + 1))) = Real.log 2 / 2 by field_simp] at this
      exact this
    linarith
  obtain ⟨hdef, hBn⟩ := hDev hG SY Q.P Q.m₁_le Ys hTh hcol hRM U hUG A' α₀ α₁ hα₀.le hα₁.le
    (hα₀c.trans k2) (hα₁c.trans k2) hlogK hPl hA
  -- the data
  have hU0 : LatticeKappa.IsGField G (supportedConfigValue TY Yf U) := by
    intro ρ x
    unfold supportedConfigValue
    split_ifs
    · exact hUG _
    · exact G.carrier.one_mem
  have hdata_mem : ∀ c, supportData hG SY Q.P Q.m₁_le Ys U c ∈ G.carrier :=
    hMem TY hTh Yf hcol hRM _ hU0 α₀ hα₀.le (hα₀c.trans k3) hPl
  have hdata2 := hReg TY hTh Yf hcol hRM _ hU0 α₀ hα₀.le (hα₀c.trans k1) hPl
  let ε₁ : ℝ := 2 * ((S.L : ℝ) ^ 2 * α₀) + 2 * (K + 1) * ((S.L : ℝ) * α₁)
  have hε₁0 : 0 ≤ ε₁ := by positivity
  have hε₁E : ε₁ ≤ E * cdl := by
    have h1 : 2 * ((S.L : ℝ) ^ 2 * α₀) ≤ 2 * cdl := by linarith
    have h2 : 2 * (K + 1) * ((S.L : ℝ) * α₁) ≤ 2 * (K + 1) * cdl :=
      mul_le_mul_of_nonneg_left hα₁c (by positivity)
    change _ ≤ (2 + 2 * (K + 1)) * cdl
    linarith
  have hdata : SupportedRegularData TY Yf (supportData hG SY Q.P Q.m₁_le Ys U) ε₁ := by
    intro j μ ν x hp hw
    refine (hdata2 j μ ν x hp hw).trans ?_
    rw [hTL]
    have : 0 ≤ 2 * (K + 1) * ((S.L : ℝ) * α₁) := by positivity
    change _ ≤ 2 * ((S.L : ℝ) ^ 2 * α₀) + _
    linarith
  have hsmallB : ‖supportDeviation hG SY Q.P Q.m₁_le Ys U (supportMove U A')‖ < Q.P.C_d * ε₁ := by
    refine hBn.trans_lt ?_
    rw [hTL]
    have hSLpos : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
    have hpos : 0 < (S.L : ℝ) * α₁ := mul_pos hSLpos hα₁
    have h1 : K * ((S.L : ℝ) * α₁) < ε₁ := by
      have : 0 < 2 * ((S.L : ℝ) ^ 2 * α₀) := by positivity
      change _ < 2 * ((S.L : ℝ) ^ 2 * α₀) + 2 * (K + 1) * ((S.L : ℝ) * α₁)
      nlinarith
    have h2 : ε₁ ≤ Q.P.C_d * ε₁ := le_mul_of_one_le_left hε₁0 Q.P.one_le_C_d
    linarith
  have hadm : Q.P.C_d' * ε₁ ≤ Q.P.aV1' := by
    rw [e_Cd', e_aV1']
    have := P₀.C_d'_pos
    calc P₀.C_d' * ε₁ ≤ P₀.C_d' * (E * cdl) := mul_le_mul_of_nonneg_left hε₁E this.le
      _ ≤ P₀.C_d' * (E * (P₀.aV1' / (P₀.C_d' * E))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k5 hE.le) this.le
      _ = P₀.aV1' := by field_simp
  have hcs : (TY.L : ℝ) ^ 2 * (Q.P.B₃ * ε₁) ≤ cSmall := by
    rw [hTL, hSLr, e_B₃]
    calc L ^ 2 * (P₀.B₃ * ε₁) ≤ L ^ 2 * (P₀.B₃ * (E * cdl)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hε₁E hB₃pos.le) (by positivity)
      _ ≤ L ^ 2 * (P₀.B₃ * (E * (cSmall / (L ^ 2 * P₀.B₃ * E)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left k6 hE.le) hB₃pos.le) (by positivity)
      _ = cSmall := by field_simp
  have hεa : ε₁ ≤ P₀.aV1 := by
    calc ε₁ ≤ E * cdl := hε₁E
      _ ≤ E * (P₀.aV1 / E) := mul_le_mul_of_nonneg_left k7 hE.le
      _ = P₀.aV1 := by field_simp
  -- the orbit
  have hR₂TY : P₀.R₂ ≤ TY.R := by rw [← e_R₂]; exact hR₂TY'
  have hTorTY : 10 * TY.L ^ TY.mM < TY.L ^ TY.mT := by
    change 10 * S.L ^ Q.P.m₁ < S.L ^ S.mT
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right S.Lpos Q.m₁_le)) hTor
  have hWideTY : RetainedSupportWideCollar TY P₀.m₁ P₀.R₂ Ys := by
    rw [← e_m₁, ← e_R₂]; exact hWide
  have hOrbit := hOrb TY (hSL) (by rw [← e_m₁]; rfl) hR₂TY hTorTY Ys hWideTY
    (supportData hG SY Q.P Q.m₁_le Ys U) ε₁ hε₁0 hεa hdata_mem hdata
  rw [← e_aV0, ← e_B₃] at hOrbit
  have h27' : 27 ≤ SY.R := by change 27 ≤ 27; exact le_rfl
  have hB₃Q : 0 ≤ Q.P.B₃ := by rw [e_B₃]; linarith
  refine ⟨hChart SY hTh Q.P Q.m₁_le Ys hMesh h27' hϱ27 (by change 10 * S.L ^ Q.mc < S.L ^ S.mT; exact hTor)
    hWide hcol hRM U (supportMove U A') hε₁0 hadm hcs hB₃Q hdata_mem hdata hdef hsmallB hOrbit,
    by rw [← hTL]; exact hBn, ε₁, hε₁0, ?_, hOrbit⟩
  have ha : 0 ≤ (S.L : ℝ) ^ 2 * α₀ := by positivity
  have hb : 0 ≤ (S.L : ℝ) * α₁ := by positivity
  calc ε₁ = 2 * ((S.L : ℝ) ^ 2 * α₀) + 2 * (K + 1) * ((S.L : ℝ) * α₁) := rfl
    _ ≤ (2 + 2 * (K + 1)) * ((S.L : ℝ) ^ 2 * α₀) + (2 + 2 * (K + 1)) * ((S.L : ℝ) * α₁) :=
        add_le_add (mul_le_mul_of_nonneg_right (by linarith) ha) (mul_le_mul_of_nonneg_right (by linarith) hb)
    _ = (2 + 2 * (K + 1)) * ((S.L : ℝ) ^ 2 * α₀ + (S.L : ℝ) * α₁) := by ring

end CoreLean.RetainedSmallField

end
