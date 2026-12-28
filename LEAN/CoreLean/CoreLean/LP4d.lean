module

public import CoreLean.LP4a
public import CoreLean.LP4c

@[expose] public section

/-! # `lem:layer-pair`(iv), LP4d: the derived minimiser of `□₀` is defined

The step "(iv), the derived minimiser" of the core's proof, first sentence: on the minimal sequence `𝖲_□` of `□₀` of the
order `l` (LP4c), the data of `U₀` is regular and the deviation of the data of `𝐔^Y = e^{ia₀𝓗}U₀` from it is small,
for plaquettes of `U₀` at most `c₀(a₀/a_l)²` and `a_l‖𝓗‖ ≤ c₁` on `□₀` (the units of `𝖲_□` being at most `a_l`):
`supported_regular_data_of_plaq`, `layerData_mem` and `supportDeviation_bound` on `𝖲_□`, with
`ε₁ = 2L²c₀ + 2(K + 1)Lc₁` as in `layerPair_chart_exists`.
* `cube_derived_def`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The derived minimiser of `□₀` is defined** (see the module documentation). -/
theorem cube_derived_def (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) :
    ∃ cD : ℝ, 0 < cD ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → 2 ≤ Q.P.R₂ →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.P.ϱ ≤ Q.layer.ϱb →
    ∀ (l : ℕ), 1 ≤ l → ∀ (hl : l ≤ S.k) (Qc : Set (Tor (ellT S.L S.mT))), IsScaleCube S (l - 1) Qc →
    let Q0 := tildeIter S (gridSide S (S.L ^ S.mM) (l - 1)) 5 Qc
    ∀ (U₀ : Config N (SequenceAverages.N0 S)) (H : Form1 N (SequenceAverages.N0 S)) (c₀ c₁ : ℝ), 0 ≤ c₀ → 0 < c₁ →
      (S.L : ℝ) ^ 2 * c₀ ≤ cD → (S.L : ℝ) * c₁ ≤ cD → LatticeKappa.IsGField G U₀ →
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S Q0) μ ν x →
        hs ((plaq U₀ μ ν x : Mat) - 1) ≤ c₀ * (a0 S / sp S.L S.k l) ^ 2) →
      (∀ μ x, x ∈ bondsOf (fineSet S Q0) μ → sp S.L S.k l * ‖H μ x‖ ≤ c₁) →
      DerivedHypotheses S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Q0
        (supportedConfigValue S (fineSet S Q0) (restrictSupport S (fineSet S Q0) U₀))
        (supportedConfigValue S (fineSet S Q0)
          (restrictSupport S (fineSet S Q0) (AverageHolo.moveC U₀ (aC S • H)))) := by
  classical
  let h := hS R₀
  have hh : 1 ≤ h := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨c8, hc8, hReg⟩ := supported_regular_data_of_plaq G hGc h hh
  obtain ⟨cdev, K, hcdev, hK, hDev⟩ := supportDeviation_bound G hGc h hh
  obtain ⟨cmem, hcmem, hMem⟩ := layerData_mem G hGc h hh
  have hCd' := P₀.C_d'_pos
  have haV1' := P₀.aV1'_pos
  set E : ℝ := 2 + 2 * (K + 1) with hEdef
  have hE : 0 < E := by positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set cD : ℝ := min (min c8 cdev) (min cmem (min (Real.log 2 / (2 * (K + 1))) (P₀.aV1' / (P₀.C_d' * E))))
    with hcDdef
  refine ⟨cD, lt_min (lt_min hc8 hcdev) (lt_min hcmem (lt_min (by positivity) (by positivity))), ?_⟩
  intro S Q hSL hSame hR₂2 hM hϱ l hl1 hl Qc hQc Q0 U₀ H c₀ c₁ hc₀ hc₁ hc₀D hc₁D hU₀G hPlU hHb
  have k1 : cD ≤ c8 := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : cD ≤ cdev := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : cD ≤ cmem := (min_le_right _ _).trans (min_le_left _ _)
  have k4 : cD ≤ Real.log 2 / (2 * (K + 1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have k5 : cD ≤ P₀.aV1' / (P₀.C_d' * E) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have e_Cd' : Q.P.C_d' = P₀.C_d' := hSame.2.2.2.2.2.2.2.1
  have e_aV1' : Q.P.aV1' = P₀.aV1' := hSame.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hcol, hRM, hempty⟩ := cube_seq_facts S Q hR₂2 hM hϱ hl1 hl hQc
  set T := derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Q0 with hTdef
  have hTh : hS T = h := by change (S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
  set U : SupportedConfig T (SeqDom.ef T ⁻¹' Q0) N := restrictSupport S (fineSet S Q0) U₀ with hUdef
  set A' : supportBondSet T (SeqDom.ef T ⁻¹' Q0) → Mat := fun b => H b.val.1 b.val.2 with hA'def
  have hUG : ∀ b, U b ∈ G.carrier := fun b => hU₀G b.val.1 b.val.2
  have hFG : LatticeKappa.IsGField G (supportedConfigValue T (SeqDom.ef T ⁻¹' Q0) U) := by
    intro μ x
    unfold supportedConfigValue
    split_ifs
    · exact hU₀G _ _
    · exact G.carrier.one_mem
  -- the units of `𝖲_□` are at most `a_l`
  have hspmono : ∀ i, i ≤ l → sp S.L S.k i ≤ sp S.L S.k l := fun i hi => by
    unfold Lattices.sp
    have := Lattices.sp_pos (k := S.k) S.Lpos 0
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast S.Lpos) hi)
      (by simpa [Lattices.sp] using this.le)
  have hPl : ∀ i μ ν x, μ ≠ ν → PlaqIn (T.ef ⁻¹' T.Ω i ∩ SeqDom.ef T ⁻¹' Q0) μ ν x →
      hs ((plaq (supportedConfigValue T (SeqDom.ef T ⁻¹' Q0) U) μ ν x : Mat) - 1) ≤
        c₀ * (a0 T / sp T.L T.k i) ^ 2 := by
    intro i μ ν x hμν hP
    by_cases hi : i ≤ l
    · have hPX : PlaqIn (fineSet S Q0) μ ν x := ⟨hP.1.2, hP.2.1.2, hP.2.2.1.2, hP.2.2.2.2⟩
      have e : plaq (supportedConfigValue T (SeqDom.ef T ⁻¹' Q0) U) μ ν x = plaq U₀ μ ν x :=
        plaq_restrict_eq S Q0 U₀ hPX
      rw [e]
      exact (hPlU μ ν x hμν hPX).trans (sq_ratio_mono S (l := i) hc₀ (hspmono i hi))
    · exfalso
      have h0 := hP.1.1
      have : T.Ω i = ∅ := hempty i (by omega)
      rw [mem_preimage, this] at h0
      exact h0
  have hA : ∀ i (b : supportBondSet T (SeqDom.ef T ⁻¹' Q0)),
      b.val ∈ supportBondSet T (T.ef ⁻¹' T.Ω i ∩ SeqDom.ef T ⁻¹' Q0) → sp T.L T.k i * ‖A' b‖ ≤ c₁ := by
    intro i b hb
    by_cases hi : i ≤ l
    · have h1 := hHb b.val.1 b.val.2 b.property
      exact (mul_le_mul_of_nonneg_right (hspmono i hi) (norm_nonneg _)).trans h1
    · exfalso
      have h0 := hb.1.1
      have : T.Ω i = ∅ := hempty i (by omega)
      rw [mem_preimage, this] at h0
      exact h0
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hTL : ((T.L : ℕ) : ℝ) = S.L := rfl
  -- the data
  have hmem := hMem T hTh _ hcol hRM _ hFG c₀ hc₀ (by rw [hTL]; linarith) hPl
  have hdata2 := hReg T hTh _ hcol hRM _ hFG c₀ hc₀ (by rw [hTL]; linarith) hPl
  -- the deviation
  have hKL : K * ((T.L : ℝ) * c₁) < Real.log 2 := by
    rw [hTL]
    have h1 : K * ((S.L : ℝ) * c₁) ≤ (K + 1) * cD :=
      (mul_le_mul_of_nonneg_left hc₁D hK).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have h2 := mul_le_mul_of_nonneg_left k4 (by linarith : (0 : ℝ) ≤ K + 1)
    rw [show (K + 1) * (Real.log 2 / (2 * (K + 1))) = Real.log 2 / 2 by field_simp] at h2
    linarith
  obtain ⟨hdef, hBn⟩ := hDev hG (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Q0) Q.P Q.m₁_le Q0 hTh hcol hRM U hUG A' c₀ c₁
    hc₀ hc₁.le (by rw [hTL]; linarith) (by rw [hTL]; linarith) hKL hPl hA
  have hmove : supportMove U A' = restrictSupport S (fineSet S Q0) (AverageHolo.moveC U₀ (aC S • H)) := by
    funext b
    show expU ((Complex.I * aC T) • H b.val.1 b.val.2) * U₀ b.val.1 b.val.2 =
      expU (Complex.I • (aC S • H b.val.1 b.val.2)) * U₀ b.val.1 b.val.2
    rw [smul_smul]
    rfl
  set ε₁ : ℝ := 2 * ((S.L : ℝ) ^ 2 * c₀) + 2 * (K + 1) * ((S.L : ℝ) * c₁) with hε₁
  have hε₁0 : 0 ≤ ε₁ := by positivity
  have hε₁E : ε₁ ≤ E * cD := by
    have h1 : 2 * ((S.L : ℝ) ^ 2 * c₀) ≤ 2 * cD := by linarith
    have h2 : 2 * (K + 1) * ((S.L : ℝ) * c₁) ≤ 2 * (K + 1) * cD :=
      mul_le_mul_of_nonneg_left hc₁D (by positivity)
    rw [hEdef]; linarith
  have hr : restrictSupport T (SeqDom.ef T ⁻¹' Q0) (supportedConfigValue S (fineSet S Q0) U) = U :=
    support_config_restrict (S := T) _ U
  have hr' : restrictSupport T (SeqDom.ef T ⁻¹' Q0) (supportedConfigValue S (fineSet S Q0)
      (restrictSupport S (fineSet S Q0) (AverageHolo.moveC U₀ (aC S • H)))) =
      restrictSupport S (fineSet S Q0) (AverageHolo.moveC U₀ (aC S • H)) :=
    support_config_restrict (S := T) _ _
  unfold DerivedHypotheses
  rw [hr, hr']
  refine ⟨ε₁, hε₁0, ?_, hmem, ?_, ?_, ?_⟩
  · rw [e_Cd', e_aV1']
    calc P₀.C_d' * ε₁ ≤ P₀.C_d' * (E * cD) := mul_le_mul_of_nonneg_left hε₁E hCd'.le
      _ ≤ P₀.C_d' * (E * (P₀.aV1' / (P₀.C_d' * E))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k5 hE.le) hCd'.le
      _ = P₀.aV1' := by field_simp
  · intro j μ ν x hp hw
    refine (hdata2 j μ ν x hp hw).trans ?_
    rw [hTL]
    have : 0 ≤ 2 * (K + 1) * ((S.L : ℝ) * c₁) := by positivity
    linarith
  · rw [← hmove]; exact hdef
  · have h1 : K * ((S.L : ℝ) * c₁) < ε₁ := by
      have hp : 0 < (S.L : ℝ) * c₁ := by positivity
      have : 0 ≤ 2 * ((S.L : ℝ) ^ 2 * c₀) := by positivity
      rw [hε₁]; nlinarith
    have h2 : ε₁ ≤ Q.P.C_d * ε₁ := le_mul_of_one_le_left hε₁0 Q.P.one_le_C_d
    rw [← hmove]
    exact lt_of_le_of_lt (hBn.trans (by rw [hTL])) (lt_of_lt_of_le h1 h2)

end RetainedSmallField
end CoreLean

end
