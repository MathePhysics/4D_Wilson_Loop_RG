module

public import CoreLean.LP5i
public import CoreLean.P3B13b
public import CoreLean.LocalUnitsUnits

@[expose] public section

/-! # `lem:layer-pair`(v), LP5j: the wide charts

The construction of `layerPair_chart_exists` with `ε₁ = 2L²α₀ + 16(K + 1)Lα₁` (in place of `2(K + 1)`), through
`supportChart_exists_eps`, so that the chart's `ε₁` is this number: its polydisc `‖B‖_∞ < C_dε₁` contains the ball of
radius `16(K + 1)Lα₁ ≥ 16ρ`, `ρ = (K + 1)Lα₁ ≥ ‖B‖_∞`, which `lem:derived-real-part` needs.
* `layerPair_chart_wide`. -/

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

/-- **The wide charts**: `layerPair_chart_exists` with `ε₁ = 2L²α₀ + 16(K + 1)Lα₁` and the chart's `ε₁` exposed. -/
theorem layerPair_chart_wide (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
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
      (∃ d : SupportChart hG SY Q.P Q.m₁_le Ys U (supportMove U A'),
          d.ε₁ = 2 * ((S.L : ℝ) ^ 2 * α₀) + 16 * (K + 1) * ((S.L : ℝ) * α₁)) ∧
        ‖supportDeviation hG SY Q.P Q.m₁_le Ys U (supportMove U A')‖ ≤ K * ((S.L : ℝ) * α₁) ∧
        ∃ ε₁ : ℝ, 0 ≤ ε₁ ∧ ε₁ ≤ (2 + 16 * (K + 1)) * ((S.L : ℝ) ^ 2 * α₀ + (S.L : ℝ) * α₁) ∧
          RetainedSupportedMinimalOrbitAt hG TY Yf (supportData hG SY Q.P Q.m₁_le Ys U) Q.P.aV0 (Q.P.B₃ * ε₁) := by
  classical
  let h := hS R₀
  have hh : 1 ≤ h := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨c8, hc8, hReg⟩ := supported_regular_data_of_plaq G hGc h hh
  obtain ⟨cdev, K, hcdev, hK, hDev⟩ := supportDeviation_bound G hGc h hh
  obtain ⟨cmem, hcmem, hMem⟩ := layerData_mem G hGc h hh
  obtain ⟨cSmall, hcSmall, hChart⟩ := supportChart_exists_eps G hG hGc hconn h hh
  obtain ⟨hm₂, hR₁, hR₂, haV0, haV1, hB₃, hOrb⟩ := hP₀
  set L : ℝ := (R₀.L : ℝ) with hLdef
  have hL3 : (3 : ℝ) ≤ L := by rw [hLdef]; exact_mod_cast R₀.three_le_L
  have hLpos : 0 < L := by linarith
  let E : ℝ := 2 + 16 * (K + 1)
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
  let ε₁ : ℝ := 2 * ((S.L : ℝ) ^ 2 * α₀) + 16 * (K + 1) * ((S.L : ℝ) * α₁)
  have hε₁0 : 0 ≤ ε₁ := by positivity
  have hε₁E : ε₁ ≤ E * cdl := by
    have h1 : 2 * ((S.L : ℝ) ^ 2 * α₀) ≤ 2 * cdl := by linarith
    have h2 : 16 * (K + 1) * ((S.L : ℝ) * α₁) ≤ 16 * (K + 1) * cdl :=
      mul_le_mul_of_nonneg_left hα₁c (by positivity)
    change _ ≤ (2 + 16 * (K + 1)) * cdl
    linarith
  have hdata : SupportedRegularData TY Yf (supportData hG SY Q.P Q.m₁_le Ys U) ε₁ := by
    intro j μ ν x hp hw
    refine (hdata2 j μ ν x hp hw).trans ?_
    rw [hTL]
    have : 0 ≤ 16 * (K + 1) * ((S.L : ℝ) * α₁) := by positivity
    change _ ≤ 2 * ((S.L : ℝ) ^ 2 * α₀) + _
    linarith
  have hsmallB : ‖supportDeviation hG SY Q.P Q.m₁_le Ys U (supportMove U A')‖ < Q.P.C_d * ε₁ := by
    refine hBn.trans_lt ?_
    rw [hTL]
    have hSLpos : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
    have hpos : 0 < (S.L : ℝ) * α₁ := mul_pos hSLpos hα₁
    have h1 : K * ((S.L : ℝ) * α₁) < ε₁ := by
      have : 0 < 2 * ((S.L : ℝ) ^ 2 * α₀) := by positivity
      change _ < 2 * ((S.L : ℝ) ^ 2 * α₀) + 16 * (K + 1) * ((S.L : ℝ) * α₁)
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
  calc ε₁ = 2 * ((S.L : ℝ) ^ 2 * α₀) + 16 * (K + 1) * ((S.L : ℝ) * α₁) := rfl
    _ ≤ (2 + 16 * (K + 1)) * ((S.L : ℝ) ^ 2 * α₀) + (2 + 16 * (K + 1)) * ((S.L : ℝ) * α₁) :=
        add_le_add (mul_le_mul_of_nonneg_right (by linarith) ha) (mul_le_mul_of_nonneg_right (by linarith) hb)
    _ = (2 + 16 * (K + 1)) * ((S.L : ℝ) ^ 2 * α₀ + (S.L : ℝ) * α₁) := by ring

end CoreLean.RetainedSmallField

end
