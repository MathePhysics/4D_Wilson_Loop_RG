import CoreLean.NearZoneReal

/-! # `prop:near-pairs`, step 9c–9e: the derived configurations on a union of cubes, the condition (iv)

* `zone_derived_def`: the hypotheses of `def:derived-minimiser` on a union `Z` of cubes of `π_{l−1}` at
  `(U₀, e^{ia₀H}U₀)`, for `U₀` with small plaquettes and `H` small on the bonds of `Z` (as `cube_derived_def`).
* `zone_W_facts`: the transports of the minimal sequence of `Z` at `e^{ia₀H}U₀` lie in `G^c` and `Ad` of them is at
  most `2` (as `cube_W_facts`).
* `zone_Ω_sub`, `vbs_zone_le`: the domains of the sequence of `Z ⊂ □₀` of the order `m ⩽ j` lie in those of `𝖲_j`,
  and its spacings are at most those of `𝖲_j`.
* `isInteriorBond_mono`, `gauge_bounds_tildeNeg_K`: the plaquettes and the current of `𝐔^g` on `X^{∼−2}`, with the
  factor `‖g‖‖g^{−1}‖`.
* `nearE_eq_moveC`, `nearE_zero`, `zone_theta_bound`: `W(y, x) = v(y)^{−1}v(x)` with `‖v^{±1} − id‖ ⩽ C|C_mm|‖B‖`.
* `ratio_plaq_le`, `ratio_current_le`, `near_derived_bounds`: the condition (iv) of `def:pair-space` for the
  representative `(id, 𝓗(B))`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  StepCubes Transports RetainedAxialRepresentative SupportCont RetainedInteriorParentChain
  RetainedChainTransport RetainedAdmissiblePair

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- (As `cube_derived_def`, for a union `Z` of cubes of `π_{l−1}`.) **The derived minimiser of `□₀` is defined** (see the module documentation). -/
theorem zone_derived_def (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) :
    ∃ cD : ℝ, 0 < cD ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → 2 ≤ Q.P.R₂ →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.P.ϱ ≤ Q.layer.ϱb →
    ∀ (l : ℕ), 1 ≤ l → ∀ (hl : l ≤ S.k) (Q0 : Set (Tor (ellT S.L S.mT))),
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (l - 1)) Q0 →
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
  intro S Q hSL hSame hR₂2 hM hϱ l hl1 hl Q0 hQc U₀ H c₀ c₁ hc₀ hc₁ hc₀D hc₁D hU₀G hPlU hHb
  have k1 : cD ≤ c8 := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : cD ≤ cdev := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : cD ≤ cmem := (min_le_right _ _).trans (min_le_left _ _)
  have k4 : cD ≤ Real.log 2 / (2 * (K + 1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have k5 : cD ≤ P₀.aV1' / (P₀.C_d' * E) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have e_Cd' : Q.P.C_d' = P₀.C_d' := hSame.2.2.2.2.2.2.2.1
  have e_aV1' : Q.P.aV1' = P₀.aV1' := hSame.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hMesh, -, hmc1, hmcM, -, -⟩ := pairSetting_geometry Q hR₂2 hM hϱ
  have hX : IsCubeUnion S (gridSide S (S.L ^ Q.mc) (S.mM - Q.mc + (l - 1))) Q0 := by
    rw [← gridSide_eq_mc S (by omega : Q.mc ≤ S.mM)]; exact hQc
  have hWide0 := minimal_support_collar S (m₁ := Q.P.m₁) (by omega : 1 ≤ S.mM - Q.mc + (l - 1))
    (by have := S.mM_le; omega) hl Q.mc_le hX hMesh
  have hcol : SupportCollar (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Q0)
      (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Q0) ⁻¹' Q0) :=
    WalkFamilies.supportCollar_of_wide _ Q.m₁_le _ hWide0 hR₂2
  have hRM : 2 * (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Q0).L ≤
      (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Q0).R *
        (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Q0).L ^
          (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Q0).mM :=
    WalkFamilies.reblock_two_L_le _ Q.m₁_le _ (by change 2 ≤ 27; norm_num) hmc1
  have hempty : ∀ i, l < i → (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Q0).Ω i = ∅ :=
    fun i hi => minimalSeq_Ω_of_lt hl Q.mc_le hi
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

/-- (As `cube_W_facts`, for a union `Z` of cubes of `π_{l−1}`.) **The transports of `𝖲_□` at `e^{ia₀H}U_b`** (see the module documentation). -/
theorem zone_W_facts (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (l : ℕ), 1 ≤ l → ∀ (hl : l ≤ S.k) (Q0 : Set (Tor (ellT S.L S.mT))),
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (l - 1)) Q0 →
    let DQ := derivedSeq S hG Q.P Q.mc l hl Q.mc_le Q0
    ∀ (Ub : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G Ub → ∀ (c₀ c₁ : ℝ), 0 ≤ c₀ → 0 < c₁ →
      (S.L : ℝ) ^ 2 * c₀ ≤ c → (S.L : ℝ) * c₁ ≤ c →
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S Q0) μ ν x →
        hs ((plaq Ub μ ν x : Mat) - 1) ≤ c₀ * (a0 S / sp S.L S.k l) ^ 2) →
    ∀ H : Form1 N (SequenceAverages.N0 S), (∀ μ x, x ∈ bondsOf (fineSet S Q0) μ →
      H μ x ∈ G.lieC ∧ sp S.L S.k l * ‖H μ x‖ ≤ c₁) →
    (∀ x (Z : Mat), ‖Ad (blockChainTransport DQ (AverageHolo.moveC Ub (aC S • H)) x) Z‖ ≤ 2 * ‖Z‖ ∧
      ‖Ad (blockChainTransport DQ (AverageHolo.moveC Ub (aC S • H)) x)⁻¹ Z‖ ≤ 2 * ‖Z‖) ∧
    ∀ x, blockChainTransport DQ (AverageHolo.moveC Ub (aC S • H)) x ∈ G.complexified := by
  have hh : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨cB, hcB, hWB⟩ := supported_W_bound G hG hGc (hS R₀) hh
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨cC, hcC, hWC⟩ := supported_W_Gc G hG hGc hComplex (hS R₀) hh
  refine ⟨min cB cC, lt_min hcB hcC, ?_⟩
  intro S Q hSL hSame hϱ hM l hl1 hl Q0 hQc DQ Ub hUbG c₀ c₁ hc₀ hc₁ hc₀c hc₁c hPlU H hH
  obtain ⟨hcol, hRM, hTh, -, -, hmT, -, -, -, -, -, hempty, -⟩ :=
    zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hl1 hl hQc
  set TQ := derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Q0
  set Xf := SeqDom.ef TQ ⁻¹' Q0
  set Ub' : SupportedConfig TQ Xf N := restrictSupport TQ Xf Ub
  set A : supportBondSet TQ Xf → Mat := fun b => H b.val.1 b.val.2
  set Z := AverageHolo.moveC Ub (aC S • H)
  have hVZ : supportMove Ub' A = restrictSupport TQ Xf Z := by
    funext b
    show expU ((Complex.I * aC TQ) • H b.val.1 b.val.2) * Ub b.val.1 b.val.2 =
      expU (Complex.I • (aC S • H b.val.1 b.val.2)) * Ub b.val.1 b.val.2
    rw [smul_smul]
    rfl
  obtain ⟨hPl, hAl⟩ := cube_layer_bounds S Q hl Q0 hempty Ub (c₁ := c₁) hc₀ hPlU
  have hAT := hAl A (fun b => (hH b.val.1 b.val.2 b.property).2)
  have hUbG' : ∀ b, Ub' b ∈ G.carrier := fun b => hUbG b.val.1 b.val.2
  have hAl' : ∀ b, A b ∈ G.lieC := fun b => (hH b.val.1 b.val.2 b.property).1
  have hT : ∀ y, blockChainTransport TQ (supportedConfigValue TQ Xf (supportMove Ub' A)) y =
      blockChainTransport DQ Z y := fun y => by
    rw [hVZ]
    exact (derived_blockChainTransport_eq S Q.P Q.mc l hl Q.mc_le Q.m₁_le Q0 _ y).trans
      (derived_blockChainTransport_local S Q.P Q.mc l hl Q.mc_le Q0 _ Z
        (fun ν z h1 h2 => support_config_value_on TQ _ Z ν z ⟨h1, h2⟩) y)
  refine ⟨fun x Z' => ?_, fun x => ?_⟩
  · have h := hWB TQ hTh hmT Xf hcol hRM Ub' hUbG' A hAl' c₀ c₁ hc₀ hc₁ (hc₀c.trans (min_le_left _ _))
      (hc₁c.trans (min_le_left _ _)) hPl hAT x Z'
    rw [hT x] at h
    exact h
  · have h := hWC TQ hTh hmT Xf hcol hRM Ub' hUbG' A hAl' c₀ c₁ hc₀ hc₁ (hc₀c.trans (min_le_right _ _))
      (hc₁c.trans (min_le_right _ _)) hPl hAT x
    rw [hT x] at h
    exact h

/-- **The domains of the minimal sequence of `Z ⊂ □₀` of the order `m ⩽ j` lie in those of `𝖲_j`.** -/
theorem zone_Ω_sub {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S) {n : ℕ} (k : Fin 4 → Fin (stepQ S n))
    {j : ℕ} (hj : j ≤ S.k) {m : ℕ} (hm : m ≤ j) {Z : Set (Tor (ellT S.L S.mT))} (hZ0 : Z ⊆ cube0 S n k) (i : ℕ) :
    (derivedSeq S hG Q.P Q.mc m (hm.trans hj) Q.mc_le Z).Ω i ⊆
      (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)).Ω i := by
  rcases le_or_gt i m with hi | hi
  · rw [minimalSeq_Ω (hm.trans hj) Q.mc_le hi, minimalSeq_Ω hj Q.mc_le (hi.trans hm)]
    exact minimalDomain_mono_set S _ _ hZ0 i
  · rw [minimalSeq_Ω_of_lt (hm.trans hj) Q.mc_le hi]
    exact empty_subset _

/-- **The spacing of a point in the minimal sequence of `Z` is at most its spacing in `𝖲_j`** (`zone_Ω_sub`). -/
theorem vbs_zone_le {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S) {n : ℕ} (k : Fin 4 → Fin (stepQ S n))
    {j : ℕ} (hj : j ≤ S.k) {m : ℕ} (hm : m ≤ j) {Z : Set (Tor (ellT S.L S.mT))} (hZ0 : Z ⊆ cube0 S n k)
    (x : Site (SequenceAverages.N0 S)) :
    vectorBlockSpacing (derivedSeq S hG Q.P Q.mc m (hm.trans hj) Q.mc_le Z) x ≤
      vectorBlockSpacing (nearT S Q n k j hj) x := by
  let Dm := derivedSeq S hG Q.P Q.mc m (hm.trans hj) Q.mc_le Z
  let D := derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)
  have hxm : Dm.ef x ∈ Dm.Ω (Dm.toDomSeq.sc x) :=
    (mem_toDomSeq_Ω Dm).1 ((Dm.toDomSeq.mem_iff x _).2 le_rfl)
  have hx : D.ef x ∈ D.Ω (Dm.toDomSeq.sc x) := zone_Ω_sub S Q k hj hm hZ0 _ hxm
  have hsc : Dm.toDomSeq.sc x ≤ D.toDomSeq.sc x := (D.toDomSeq.mem_iff x _).1 ((mem_toDomSeq_Ω D).2 hx)
  exact spacing_le_of_sc D hsc

/-- **An interior bond of `W` is an interior bond of every `W′ ⊃ W`.** -/
theorem isInteriorBond_mono (S : SeqDom) {W W' : Set (Site (SequenceAverages.N0 S))} (hW : W ⊆ W') {μ : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (h : IsInteriorBond S W μ x) : IsInteriorBond S W' μ x := by
  refine ⟨⟨hW h.1.1, hW h.1.2⟩, fun ν hν => ?_⟩
  obtain ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩ := h.2 ν hν
  exact ⟨⟨hW a0, hW a1, hW a2, hW a3⟩, ⟨hW b0, hW b1, hW b2, hW b3⟩⟩

/-- **The plaquettes and the current of a gauge transform on `X^{∼−2}`, with the factor `‖g‖‖g^{−1}‖ ⩽ K`** (as
`gauge_bounds_tildeNeg`, with `hs_plaq_gauge_le` and `norm_current_gauge_le` in the place of the factor `2`). -/
theorem gauge_bounds_tildeNeg_K {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) {n : ℕ} (hnk : n ≤ S.k)
    (hmM : 1 ≤ S.mM) (X : Set (Tor (ellT S.L S.mT))) (W₀ V : Config N (SequenceAverages.N0 S))
    (g : Site (SequenceAverages.N0 S) → Matˣ) (hgc : ∀ x, g x ∈ G.complexified) {K : ℝ}
    (hK : ∀ x, ‖((g x : Matˣ) : Mat)‖ * ‖(((g x)⁻¹ : Matˣ) : Mat)‖ ≤ K)
    (hW : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → W₀ μ x = (V.gauge g) μ x) :
    (∀ μ ν x, PlaqIn (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 X)) μ ν x →
      PlaqIn (fineSet S X) μ ν x ∧ hs ((plaq W₀ μ ν x : Mat) - 1) ≤ K * hs ((plaq V μ ν x : Mat) - 1)) ∧
    (∀ μ x, x ∈ bondsOf (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 X)) μ →
      IsInteriorBond S (fineSet S X) μ x ∧
      ‖current (aC S) hG W₀ μ x‖ ≤ K * ‖current (aC S) hG V μ x‖) := by
  have hsM := gridSide_pos S S.mM n
  have hM0 : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)) := by have := S.Lpos; positivity
  have hp := ellT_eq_gridSide S (m := S.mM) (j := n) (by have := S.mM_le; omega)
  have hsub : ∀ y : Site (SequenceAverages.N0 S), y ∈ fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 X) →
      y ∈ fineSet S X := fun y hy =>
    tildeNeg_subset S hsM hM0 hp X (tilde_tildeNeg_two S hsM hM0 hp X (Or.inl hy))
  refine ⟨fun μ ν x hP => ?_, fun μ x hx => ?_⟩
  · obtain ⟨h0, h1, h2, h3⟩ := hP
    have hPX : PlaqIn (fineSet S X) μ ν x := ⟨hsub _ h0, hsub _ h1, hsub _ h2, hsub _ h3⟩
    refine ⟨hPX, ?_⟩
    obtain ⟨k0, k1, k2, k3⟩ := hPX
    have hν3 : x + unit _ ν + unit _ μ ∈ fineSet S X := by rwa [add_right_comm]
    have e : plaq W₀ μ ν x = plaq (V.gauge g) μ ν x :=
      SmallPlaquettes.plaq_congr _ _ μ ν x (hW μ x ⟨k0, k1⟩) (hW ν _ ⟨k1, k3⟩) (hW μ _ ⟨k2, hν3⟩) (hW ν x ⟨k0, k2⟩)
    rw [e]
    exact (hs_plaq_gauge_le V g μ ν x).trans (mul_le_mul_of_nonneg_right (hK x) (hs_nonneg _))
  · have hint := interior_of_tildeNeg_two S hnk hmM X μ x hx
    refine ⟨hint, ?_⟩
    have hsix := six_of_interior (U₁ := W₀) (U₂ := V.gauge g) hW hint
    rw [current_local (aC S) hG W₀ (V.gauge g) μ x hsix]
    exact (norm_current_gauge_le (aC S) hG V hgc μ x).trans (mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _))

/-- **`e^{ia₀𝓗(B)} = e^{ia₀𝓗(B)}·id`**, the move of the trivial configuration. -/
theorem nearE_eq_moveC {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)}
    {j : ℕ} {hj : j ≤ S.k} (c : NearChart S Q n k j hj) (B : LBond (nearT S Q n k j hj) → Mat) :
    nearE (S := S) c B = AverageHolo.moveC (fun _ _ => 1) (aC S • nearH c B) := by
  unfold nearE
  rw [nearOne_value]
  rfl

/-- **`e^{ia₀𝓗(0)} = id`**: `𝓗(0) = 0` (`RetainedSupportMovedMinimiserAt`). -/
theorem nearE_zero {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)}
    {j : ℕ} {hj : j ≤ S.k} (c : NearChart S Q n k j hj) : nearE (S := S) c 0 = fun _ _ => 1 := by
  obtain ⟨hA0, -, -⟩ := c.move
  rw [nearE_eq_moveC, show nearH c 0 = 0 from hA0]
  exact moveC_oneC_zero S

/-- **The transports of the minimal sequence of `Z` at `e^{ia₀𝓗(B)}` are within `(1 + Cρ)²` of norm `1`**, with
`ρ = |C_mm|‖B‖`: `W(y, x) = v(y)^{−1}v(x)` for the admissible transformation `v` at the base `id`
(`blockChainTransport_eq_admissible`), and `‖v − id‖, ‖v^{−1} − id‖ ⩽ Cρ` (`admissible_oneC_size`), since
`a‖𝓗(B)‖ ⩽ ‖𝓗(B)‖_{∞,*} ⩽ C_mm‖B‖` with the spacings of the sequence of `Z` at most those of `𝖲_j`
(`vbs_zone_le`, `vbs_le_landau`). -/
theorem zone_theta_bound (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ cs C : ℝ, 0 < cs ∧ 0 ≤ C ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hj : j ≤ S.k) (m : ℕ) (hm : m ≤ j)
      (Z : Set (Tor (ellT S.L S.mT))), Z ⊆ cube0 S n k →
    ∀ (c : NearChart S Q n k j hj) (B : LBond (nearT S Q n k j hj) → Mat), ‖B‖ < Q.P.C_d * cubeEps S Q →
      (∀ cb, B cb ∈ G.lieC) → |Q.P.Cmm| * ‖B‖ ≤ cs → ∀ x : Site (SequenceAverages.N0 S),
        ‖((blockChainTransport (derivedSeq S hG Q.P Q.mc m (hm.trans hj) Q.mc_le Z) (nearE (S := S) c B) x :
          Matˣ) : Mat)‖ ≤ (1 + C * (|Q.P.Cmm| * ‖B‖)) ^ 2 ∧
        ‖(((blockChainTransport (derivedSeq S hG Q.P Q.mc m (hm.trans hj) Q.mc_le Z) (nearE (S := S) c B) x)⁻¹ :
          Matˣ) : Mat)‖ ≤ (1 + C * (|Q.P.Cmm| * ‖B‖)) ^ 2 := by
  have hh : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨cs, C, hcs, hC, hAdm⟩ := admissible_oneC_size G hGc (hS R₀) hh
  refine ⟨cs, C, hcs, hC, ?_⟩
  intro S Q hSL hSame hϱ hM n k j hj m hm Z hZ0 c B hB hBl hρc x₀
  have hP₀' := hP₀
  obtain ⟨-, -, hR₂, -, -, -, -⟩ := hP₀'
  have e_R₂ : Q.P.R₂ = P₀.R₂ := hSame.2.2.1
  have hR₂2 : 2 ≤ Q.P.R₂ := by rw [e_R₂]; have := R₀.three_le_L; nlinarith
  obtain ⟨-, -, hmc1, -, -, -⟩ := pairSetting_geometry Q hR₂2 hM hϱ
  set DQ := derivedSeq S hG Q.P Q.mc m (hm.trans hj) Q.mc_le Z with hDQ
  have hTh : hS DQ = hS R₀ := by change (S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
  have hRM : 2 * (DQ.L : ℝ) ≤ ((DQ.R * DQ.L ^ DQ.mM : ℕ) : ℝ) := by
    change 2 * (S.L : ℝ) ≤ ((27 * S.L ^ Q.mc : ℕ) : ℝ)
    have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have h1 : (S.L : ℝ) ≤ (S.L : ℝ) ^ Q.mc := le_self_pow₀ hL (by omega)
    push_cast
    linarith
  -- `a‖𝓗(B)‖ ⩽ |C_mm|‖B‖` with the spacings of the sequence of `Z`
  obtain ⟨-, -, hAll⟩ := c.move
  obtain ⟨-, -, -, -, -, hland, -⟩ := hAll B hB hBl
  have hn3 : ∀ f : Fin 4 → Site (SequenceAverages.N0 S) → Mat,
      0 ≤ landauValueNorm (S := nearT S Q n k j hj) (fun _ => 1) (-3) f := fun f => by
    have h := le_landauValueNorm (S := nearT S Q n k j hj) (fun _ => 1) (-3) f 0 x₀
    simp only [landauSiteWeight, one_mul] at h
    exact le_trans (mul_nonneg (Real.rpow_nonneg (vectorBlockSpacing_pos _ _).le _) (norm_nonneg _)) h
  have hF := le_trans (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl (hn3 _)) (hn3 _)) hland
  have hρ : ∀ μ y, vectorBlockSpacing DQ y * ‖nearH c B μ y‖ ≤ |Q.P.Cmm| * ‖B‖ := fun μ y =>
    calc vectorBlockSpacing DQ y * ‖nearH c B μ y‖
        ≤ vectorBlockSpacing (nearT S Q n k j hj) y * ‖nearH c B μ y‖ :=
          mul_le_mul_of_nonneg_right (vbs_zone_le S Q k hj hm hZ0 y) (norm_nonneg _)
      _ ≤ _ := vbs_le_landau (nearT S Q n k j hj) _ (nearH c B) μ y
      _ ≤ Q.P.Cmm * ‖B‖ := hF
      _ ≤ |Q.P.Cmm| * ‖B‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
  have hρ0 : 0 ≤ |Q.P.Cmm| * ‖B‖ := by positivity
  have hE : nearE (S := S) c B =
      AverageHolo.moveC (RelativeAverage.oneC : Config N (SequenceAverages.N0 DQ)) (aC DQ • nearH c B) :=
    nearE_eq_moveC c B
  erw [blockChainTransport_eq_admissible DQ _ x₀]
  rw [hE]
  set y := SFCov.ups (hS DQ) (SeqDom.mT DQ) (SeqDom.k DQ) (determiningBlockOfFine DQ x₀).val.1
    (crd DQ (determiningBlockOfFine DQ x₀).val.1 (determiningBlockOfFine DQ x₀).val.2)
  obtain ⟨hx1, hx2, -⟩ := hAdm DQ hTh hRM (nearH c B) _ hρ0 hρc hρ x₀
  obtain ⟨hy1, hy2, -⟩ := hAdm DQ hTh hRM (nearH c B) _ hρ0 hρc hρ y
  set vx := admissibleTransformation DQ .mean RelativeAverage.oneC
    (AverageHolo.moveC RelativeAverage.oneC (aC DQ • nearH c B)) x₀
  set vy := admissibleTransformation DQ .mean RelativeAverage.oneC
    (AverageHolo.moveC RelativeAverage.oneC (aC DQ • nearH c B)) y
  have nx := norm_le_one_add_of_sub hx1
  have nx' := norm_le_one_add_of_sub hx2
  have ny := norm_le_one_add_of_sub hy1
  have ny' := norm_le_one_add_of_sub hy2
  have hpos : 0 ≤ C * (|Q.P.Cmm| * ‖B‖) := mul_nonneg hC hρ0
  constructor
  · calc ‖((vy⁻¹ * vx : Matˣ) : Mat)‖ ≤ ‖((vy⁻¹ : Matˣ) : Mat)‖ * ‖((vx : Matˣ) : Mat)‖ := by
          rw [Units.val_mul]; exact norm_mul_le _ _
      _ ≤ (1 + C * (|Q.P.Cmm| * ‖B‖)) * (1 + C * (|Q.P.Cmm| * ‖B‖)) :=
          mul_le_mul ny' nx (norm_nonneg _) (by linarith)
      _ = _ := by ring
  · calc ‖(((vy⁻¹ * vx)⁻¹ : Matˣ) : Mat)‖ = ‖((vx⁻¹ : Matˣ) : Mat) * ((vy : Matˣ) : Mat)‖ := by
          rw [mul_inv_rev, inv_inv, Units.val_mul]
      _ ≤ ‖((vx⁻¹ : Matˣ) : Mat)‖ * ‖((vy : Matˣ) : Mat)‖ := norm_mul_le _ _
      _ ≤ (1 + C * (|Q.P.Cmm| * ‖B‖)) * (1 + C * (|Q.P.Cmm| * ‖B‖)) :=
          mul_le_mul nx' ny (norm_nonneg _) (by linarith)
      _ = _ := by ring

/-- `α(a/a_j)² ⩽ (a_m/a_j)α(a/a_m)²` for `0 < a_m ⩽ a_j`, `α ⩾ 0`. -/
theorem ratio_plaq_le {α a am aj : ℝ} (hα : 0 ≤ α) (ham : 0 < am) (hle : am ≤ aj) :
    α * (a / aj) ^ 2 ≤ am / aj * α * (a / am) ^ 2 := by
  have haj : 0 < aj := ham.trans_le hle
  have e : (a / aj) ^ 2 = (am / aj) ^ 2 * (a / am) ^ 2 := by field_simp
  have h0 : 0 ≤ am / aj := div_nonneg ham.le haj.le
  have h1 : am / aj ≤ 1 := (div_le_one₀ haj).2 hle
  have h2 : (am / aj) ^ 2 ≤ am / aj := by
    rw [sq]; exact mul_le_of_le_one_left h0 h1
  rw [e]
  calc α * ((am / aj) ^ 2 * (a / am) ^ 2) = (am / aj) ^ 2 * (α * (a / am) ^ 2) := by ring
    _ ≤ am / aj * (α * (a / am) ^ 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = am / aj * α * (a / am) ^ 2 := by ring

/-- `a_m³w ⩽ (a_m/a_j)α` for `w ⩽ Kx`, `a_j³x ⩽ β`, `Kβ ⩽ α`, `0 < a_m ⩽ a_j`. -/
theorem ratio_current_le {K β α am aj w x : ℝ} (hK : 0 ≤ K) (hβ : 0 ≤ β) (ham : 0 < am) (hle : am ≤ aj)
    (hx : aj ^ 3 * x ≤ β) (hw : w ≤ K * x) (hKβ : K * β ≤ α) : am ^ 3 * w ≤ am / aj * α := by
  have haj : 0 < aj := ham.trans_le hle
  have h0 : 0 ≤ am / aj := div_nonneg ham.le haj.le
  have h1 : am / aj ≤ 1 := (div_le_one₀ haj).2 hle
  have hα : 0 ≤ α := (mul_nonneg hK hβ).trans hKβ
  have e : am ^ 3 * (K * x) = K * (am / aj) ^ 3 * (aj ^ 3 * x) := by field_simp
  have h3 : (am / aj) ^ 3 ≤ am / aj := by
    calc (am / aj) ^ 3 = am / aj * (am / aj) ^ 2 := by ring
      _ ≤ am / aj * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ h0 h1) h0
      _ = am / aj := mul_one _
  calc am ^ 3 * w ≤ am ^ 3 * (K * x) := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = K * (am / aj) ^ 3 * (aj ^ 3 * x) := e
    _ ≤ K * (am / aj) ^ 3 * β := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = (am / aj) ^ 3 * (K * β) := by ring
    _ ≤ (am / aj) ^ 3 * α := mul_le_mul_of_nonneg_left hKβ (by positivity)
    _ ≤ am / aj * α := mul_le_mul_of_nonneg_right h3 hα

open Classical in
/-- **The condition (iv) of `def:pair-space` for the near pairs** (`prop:near-pairs`, "The condition (iv)"): for data
`B` of the near chart in a polydisc of radius `r` and a set `X ⊂ □^{∼2}` on which the plaquettes and the current of
`e^{ia₀𝓗(B)}` are bounded by `β(a₀/a_j)²` and `βa_j^{−3}`, the derived configurations of `(id, e^{ia₀𝓗(B)})` and
`(id, id)` on the unions `Z ⊂ X` of cubes of `π_{m−1}`, `m ⩽ j`, are defined and satisfy `eq:pair-space-derived`
for every `α₀ ⩾ (1 + C‖B‖)⁴β`. The derived configuration of `(id, e^{ia₀𝓗(B)})` on `Z` is `(e^{ia₀𝓗(B)})^{θ}` on the
bonds of `Z` (`zone_family_identity`, with the real points of `zone_restrict_minimal` and
`near_field_critical_real`), `θ` the transports of the minimal sequence of `Z`, in `G^c` (`zone_W_facts`) with
`‖θ‖‖θ^{−1}‖ ⩽ (1 + C‖B‖)⁴` (`zone_theta_bound`); that of `(id, id) = (id, e^{ia₀𝓗(0)})` is `id^{θ₀}`; the
hypotheses of `def:derived-minimiser` hold by `zone_derived_def`; and the bounds on `Z^{∼−2}` follow by
`gauge_bounds_tildeNeg_K` and `a_m ⩽ a_j`. -/
theorem near_derived_bounds (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (n : ℕ), n + 1 ≤ S.k → ∀ (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hj : j ≤ S.k), 1 ≤ j → j ≤ n + 1 →
    ∀ (c : NearChart S Q n k j hj) (B : LBond (nearT S Q n k j hj) → Mat), ‖B‖ < r → (∀ cb, B cb ∈ G.lieC) →
    ∀ (X : Set (Tor (ellT S.L S.mT))), X ⊆ cube2 S n k → ∀ β α₀ : ℝ, 0 ≤ β →
      (1 + C * ‖B‖) ^ 4 * β ≤ α₀ →
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x →
        hs ((plaq (nearE (S := S) c B) μ ν x : Mat) - 1) ≤ β * (a0 S / sp S.L S.k j) ^ 2) →
      (∀ μ x, IsInteriorBond S (fineSet S X) μ x →
        sp S.L S.k j ^ 3 * ‖current (aC S) hG (nearE (S := S) c B) μ x‖ ≤ β) →
      DerivedBounds S Q.P Q.mc Q.mc_le Q.m₁_le j X α₀ (fun _ _ => 1) (nearE (S := S) c B) := by
  classical
  have hP₀' := hP₀
  obtain ⟨-, -, hR₂, haV0, -, hB₃, -⟩ := hP₀'
  set L : ℝ := (R₀.L : ℝ) with hLdef
  have hL1 : (1 : ℝ) ≤ L := by rw [hLdef]; exact_mod_cast R₀.Lpos
  have hL0 : 0 < L := by linarith
  obtain ⟨cF, hcF, hFam⟩ := zone_family_identity G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cK, hcK, hRestr⟩ := zone_restrict_minimal G hG hGc hconn R₀ P₀ hP₀
  have hB₃0 : 0 < P₀.B₃ := by linarith
  set aS : ℝ := min (min cK P₀.aV0) (cF / (2 * P₀.B₃ * L ^ 4)) with haSdef
  have haS : 0 < aS := lt_min (lt_min hcK haV0) (by positivity)
  obtain ⟨rR, hrR, hCrit⟩ := near_field_critical_real G hG hGc hconn R₀ P₀ hP₀ haS
  obtain ⟨cD, hcD, hDef⟩ := zone_derived_def G hG hGc R₀ P₀
  obtain ⟨cW, hcW, hWf⟩ := zone_W_facts G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cs, Cθ, hcs, hCθ, hθ⟩ := zone_theta_bound G hG hGc R₀ P₀ hP₀
  set cm : ℝ := min (min cF cD) cW with hcmdef
  have hcm : 0 < cm := lt_min (lt_min hcF hcD) hcW
  set M : ℝ := |P₀.Cmm| + 1 with hMdef
  have hM0 : 0 < M := by positivity
  have hCd := P₀.one_le_C_d
  set rCh : ℝ := P₀.C_d * (P₀.aV1' / P₀.C_d') with hrChdef
  have hrCh : 0 < rCh := mul_pos (zero_lt_one.trans_le hCd) (div_pos P₀.aV1'_pos P₀.C_d'_pos)
  set r : ℝ := min (min rCh rR) (min (cm / (L * M)) (cs / M)) with hrdef
  have hr : 0 < r := lt_min (lt_min hrCh hrR) (lt_min (by positivity) (by positivity))
  have kCh : r ≤ rCh := (min_le_left _ _).trans (min_le_left _ _)
  have kR : r ≤ rR := (min_le_left _ _).trans (min_le_right _ _)
  have kcm : r ≤ cm / (L * M) := (min_le_right _ _).trans (min_le_left _ _)
  have kcs : r ≤ cs / M := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r, Cθ * |P₀.Cmm|, hr, by positivity, ?_⟩
  intro S Q hSL hSame hϱ hM n hn k j hj hj1 hjn c B hB hBl X hX β α₀ hβ hβα hPl hJ m hm1 hmj hmk Z hZX hZ
  have e_R₂ : Q.P.R₂ = P₀.R₂ := hSame.2.2.1
  have e_aV0 : Q.P.aV0 = P₀.aV0 := hSame.2.2.2.1
  have e_B₃ : Q.P.B₃ = P₀.B₃ := hSame.2.2.2.2.2.1
  have e_Cd : Q.P.C_d = P₀.C_d := hSame.2.2.2.2.2.2.1
  have e_Cd' : Q.P.C_d' = P₀.C_d' := hSame.2.2.2.2.2.2.2.1
  have e_aV1' : Q.P.aV1' = P₀.aV1' := hSame.2.2.2.2.2.2.2.2.2.1
  have e_Cmm : Q.P.Cmm = P₀.Cmm := hSame.2.2.2.2.2.2.2.2.2.2.1
  have hR₂2 : 2 ≤ Q.P.R₂ := by rw [e_R₂]; have := R₀.three_le_L; nlinarith
  have hSLr : (S.L : ℝ) = L := by rw [hLdef]; exact_mod_cast hSL
  have hZ2 : Z ⊆ cube2 S n k := hZX.trans hX
  have hZ0 : Z ⊆ cube0 S n k := hZ2.trans (tildeIter_mono S _ _ (by norm_num))
  have hpoly : ∀ z : LBond (nearT S Q n k j hj) → Mat, ‖z‖ < r → ‖z‖ < Q.P.C_d * cubeEps S Q := fun z hz => by
    rw [e_Cd]; unfold cubeEps; rw [e_aV1', e_Cd']
    exact lt_of_lt_of_le hz kCh
  set c₁ : ℝ := M * r with hc₁def
  have hc₁ : 0 < c₁ := mul_pos hM0 hr
  have hLc₁ : (S.L : ℝ) * c₁ ≤ cm := by
    rw [hSLr, hc₁def]
    have := mul_le_mul_of_nonneg_left kcm (by positivity : (0 : ℝ) ≤ L * M)
    rw [mul_div_cancel₀ _ (by positivity : L * M ≠ 0)] at this
    calc L * (M * r) = L * M * r := by ring
      _ ≤ cm := this
  have kF : cm ≤ cF := (min_le_left _ _).trans (min_le_left _ _)
  have kD : cm ≤ cD := (min_le_left _ _).trans (min_le_right _ _)
  have kW : cm ≤ cW := min_le_right _ _
  have hspm : sp S.L S.k m ≤ sp S.L S.k j := sp_mono (S := S) hmj
  have hspm0 := Lattices.sp_pos (k := S.k) S.Lpos m
  -- the field on the bonds of `Z`
  have hHb : ∀ z : LBond (nearT S Q n k j hj) → Mat, ‖z‖ < r → (∀ cb, z cb ∈ G.lieC) →
      ∀ μ x, x ∈ bondsOf (fineSet S Z) μ → nearH c z μ x ∈ G.lieC ∧ sp S.L S.k m * ‖nearH c z μ x‖ ≤ c₁ :=
    fun z hz hzl μ x hx => by
      refine ⟨nearH_mem c z (hpoly z hz) hzl μ x, ?_⟩
      have h1 := (near_form_bounds S Q hn k hM hj hjn c z (hpoly z hz) hzl x (hZ2 hx.1)).1 μ
      rw [e_Cmm] at h1
      calc sp S.L S.k m * ‖nearH c z μ x‖ ≤ sp S.L S.k j * ‖nearH c z μ x‖ :=
            mul_le_mul_of_nonneg_right hspm (norm_nonneg _)
        _ ≤ P₀.Cmm * ‖z‖ := h1
        _ ≤ |P₀.Cmm| * r := mul_le_mul (le_abs_self _) hz.le (norm_nonneg _) (abs_nonneg _)
        _ ≤ (|P₀.Cmm| + 1) * r := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.le
        _ = c₁ := by rw [hc₁def, hMdef]
  have hOneG : LatticeKappa.IsGField G (fun _ _ => (1 : Matˣ) : Config N (SequenceAverages.N0 S)) :=
    fun _ _ => G.carrier.one_mem
  have hPl0 : ∀ μ ν y, μ ≠ ν → PlaqIn (fineSet S Z) μ ν y →
      hs ((plaq (fun _ _ => (1 : Matˣ) : Config N (SequenceAverages.N0 S)) μ ν y : Mat) - 1) ≤
        0 * (a0 S / sp S.L S.k m) ^ 2 := fun μ ν y _ _ => by
    rw [plaq_one, Units.val_one, sub_self, zero_mul, RegularAverages.hs_zero']
  -- the real points
  have hReal : ∀ z : LBond (nearT S Q n k j hj) → Mat, ‖z‖ < r → (∀ cb, z cb ∈ G.lie) →
      (∀ μ x, x ∈ bondsOf (fineSet S Z) μ → nearH c z μ x ∈ G.lie) ∧ ∃ α : ℝ, 0 ≤ α ∧ (S.L : ℝ) ^ 2 * α ≤ cF ∧
        SupportedMinimalField (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) hG
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) Q.P.aV0
          (layerData (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
            (AverageHolo.moveC (fun _ _ => 1) (aC S • nearH c z)))
          (restrictSupport (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
            (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z)
            (AverageHolo.moveC (fun _ _ => 1) (aC S • nearH c z))) ∧
        RetainedSupportedMinimalOrbitAt hG (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z)
          (layerData (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
            (AverageHolo.moveC (fun _ _ => 1) (aC S • nearH c z))) Q.P.aV0 α := by
    intro z hz hzr
    have hzl : ∀ cb, z cb ∈ G.lieC := fun cb => G.lie_subset_lieC (hzr cb)
    obtain ⟨-, -, hAll⟩ := c.move
    obtain ⟨-, -, -, -, -, -, -, -, hreal, -⟩ := hAll z (hpoly z hz) hzl
    have hlie := (hreal hzr).1
    obtain ⟨α₁, hα₁, hα₁a, hcr, hrg⟩ := hCrit S Q hSL hSame hϱ hM n hn k hj hj1 hjn c z (hz.le.trans kR) hzr
    have hα₁K : α₁ ≤ cK := hα₁a.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hα₁V : α₁ ≤ Q.P.aV0 := by
      rw [e_aV0]; exact hα₁a.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hα₁F : α₁ ≤ cF / (2 * P₀.B₃ * L ^ 4) := hα₁a.trans (min_le_right _ _)
    obtain ⟨hmin, horb⟩ := hRestr S Q hSL hSame hϱ hM n hn k hj m hm1 hmj Z hZ hZ0 (nearE (S := S) c z) α₁ hα₁
      hα₁K hα₁V hcr hrg
    rw [nearE_eq_moveC] at hmin horb
    refine ⟨fun μ x _ => hlie μ x, Q.P.B₃ * (2 * ((S.L : ℝ) ^ 2 * α₁)), by rw [e_B₃]; positivity, ?_, hmin, horb⟩
    rw [e_B₃, hSLr]
    have h2 := mul_le_mul_of_nonneg_left hα₁F (by positivity : (0 : ℝ) ≤ 2 * P₀.B₃ * L ^ 4)
    rw [mul_div_cancel₀ _ (by positivity : 2 * P₀.B₃ * L ^ 4 ≠ 0)] at h2
    calc L ^ 2 * (P₀.B₃ * (2 * (L ^ 2 * α₁))) = 2 * P₀.B₃ * L ^ 4 * α₁ := by ring
      _ ≤ cF := h2
  -- the analyticity of the field
  have hHan : ∀ z : LBond (nearT S Q n k j hj) → Mat, ‖z‖ < r → (∀ cb, z cb ∈ G.lieC) →
      AnalyticAt ℂ (fun w : LBond (nearT S Q n k j hj) → Mat =>
        (nearH c w : Form1 N (SequenceAverages.N0 S))) z := fun z hz hzl => by
    obtain ⟨-, -, hAll⟩ := c.move
    exact (hAll z (hpoly z hz) hzl).1
  -- the key facts at a point `D` of the polydisc
  have hkey : ∀ D : LBond (nearT S Q n k j hj) → Mat, ‖D‖ < r → (∀ cb, D cb ∈ G.lieC) →
      DerivedHypotheses S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z (fun _ _ => 1) (nearE (S := S) c D) ∧
      ∃ θ : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, θ x ∈ G.complexified) ∧
        (∀ x, ‖((θ x : Matˣ) : Mat)‖ * ‖(((θ x)⁻¹ : Matˣ) : Mat)‖ ≤ (1 + Cθ * |P₀.Cmm| * ‖D‖) ^ 4) ∧
        ∀ μ x, x ∈ bondsOf (fineSet S Z) μ →
          derivedMinimiser S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z (fun _ _ => 1) (nearE (S := S) c D) μ x =
            ((nearE (S := S) c D).gauge θ) μ x := by
    intro D hD hDl
    have hDH := hDef S Q hSL hSame hR₂2 hM hϱ m hm1 hmk Z hZ (fun _ _ => 1) (nearH c D) 0 c₁ le_rfl hc₁
      (by rw [mul_zero]; exact hcD.le) (hLc₁.trans kD) hOneG hPl0 (fun μ x hx => (hHb D hD hDl μ x hx).2)
    refine ⟨?_, blockChainTransport (derivedSeq S hG Q.P Q.mc m hmk Q.mc_le Z) (nearE (S := S) c D),
      fun x => ?_, fun x => ?_, fun μ x hx => ?_⟩
    · unfold DerivedHypotheses at hDH ⊢
      have e1 : ∀ V : Config N (SequenceAverages.N0 S),
          restrictSupport (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
            (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z)
            (supportedConfigValue S (fineSet S Z) (restrictSupport S (fineSet S Z) V)) =
          restrictSupport (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
            (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) V := fun V => by
        funext b
        exact dite_eq_left b.property
      rw [e1, e1] at hDH
      rw [nearE_eq_moveC]
      exact hDH
    · have h := (hWf S Q hSL hSame hϱ hM m hm1 hmk Z hZ (fun _ _ => 1) hOneG 0 c₁ le_rfl hc₁
        (by rw [mul_zero]; exact hcW.le) (hLc₁.trans kW) hPl0 (nearH c D) (hHb D hD hDl)).2 x
      rw [nearE_eq_moveC]
      exact h
    · have hρc : |Q.P.Cmm| * ‖D‖ ≤ cs := by
        rw [e_Cmm]
        have h1 : ‖D‖ ≤ cs / M := hD.le.trans kcs
        rw [le_div_iff₀ hM0] at h1
        have : |P₀.Cmm| * ‖D‖ ≤ ‖D‖ * M := by
          calc |P₀.Cmm| * ‖D‖ ≤ (|P₀.Cmm| + 1) * ‖D‖ :=
                mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
            _ = ‖D‖ * M := by rw [hMdef, mul_comm]
        exact this.trans h1
      obtain ⟨h1, h2⟩ := hθ S Q hSL hSame hϱ hM n k hj m hmj Z hZ0 c D (hpoly D hD) hDl hρc x
      rw [e_Cmm] at h1 h2
      have e : (1 + Cθ * |P₀.Cmm| * ‖D‖) ^ 4 =
          (1 + Cθ * (|P₀.Cmm| * ‖D‖)) ^ 2 * (1 + Cθ * (|P₀.Cmm| * ‖D‖)) ^ 2 := by ring
      rw [e]
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    · have h := hFam S Q hSL hSame hϱ hM m hm1 hmk Z hZ (fun _ _ => 1) hOneG 0 c₁ le_rfl hc₁
        (by rw [mul_zero]; exact hcF.le) (hLc₁.trans kF) hPl0 (nearT S Q n k j hj) r hr
        (fun z => (nearH c z : Form1 N (SequenceAverages.N0 S))) hHan hHb hReal D hD hDl μ x hx
      rw [nearE_eq_moveC]
      exact h
  -- the two derived configurations
  have h0r : ‖(0 : LBond (nearT S Q n k j hj) → Mat)‖ < r := by rw [norm_zero]; exact hr
  have h0l : ∀ cb, (0 : LBond (nearT S Q n k j hj) → Mat) cb ∈ G.lieC := fun _ => (G.lieCSubmodule hG).zero_mem
  obtain ⟨hDB, θ, hθc, hθK, hθeq⟩ := hkey B hB hBl
  obtain ⟨hD0, θ₀, hθ₀c, hθ₀K, hθ₀eq⟩ := hkey 0 h0r h0l
  rw [nearE_zero c] at hD0 hθ₀eq
  refine ⟨hDB, hD0, fun W hW => ?_⟩
  obtain ⟨-, -, hmc1, hmcM, -, -⟩ := pairSetting_geometry Q hR₂2 hM hϱ
  have hmM : 1 ≤ S.mM := by omega
  have hnk : m - 1 ≤ S.k := by omega
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hK0 : 0 ≤ (1 + Cθ * |P₀.Cmm| * ‖B‖) ^ 4 := by positivity
  have hKβ : (1 + Cθ * |P₀.Cmm| * ‖B‖) ^ 4 * β ≤ α₀ := hβα
  rcases hW with rfl | rfl
  · obtain ⟨hPW, hJW⟩ := gauge_bounds_tildeNeg_K hG S hnk hmM Z _ (nearE (S := S) c B) θ hθc hθK hθeq
    refine ⟨fun μ ν x hμν hP => ?_, fun μ x hx => ?_⟩
    · obtain ⟨hPZ, hb⟩ := hPW μ ν x hP
      have hPX : PlaqIn (fineSet S X) μ ν x := ⟨hZX hPZ.1, hZX hPZ.2.1, hZX hPZ.2.2.1, hZX hPZ.2.2.2⟩
      have h1 := hPl μ ν x hμν hPX
      have h2 := hb.trans (mul_le_mul_of_nonneg_left h1 hK0)
      have h3 : (1 + Cθ * |P₀.Cmm| * ‖B‖) ^ 4 * (β * (a0 S / sp S.L S.k j) ^ 2) ≤
          α₀ * (a0 S / sp S.L S.k j) ^ 2 := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hKβ (sq_nonneg _)
      exact (h2.trans h3).trans (ratio_plaq_le ((mul_nonneg hK0 hβ).trans hKβ) hspm0 hspm)
    · obtain ⟨hI, hb⟩ := hJW μ x hx
      have h1 := hJ μ x (isInteriorBond_mono S (fun y hy => hZX hy) hI)
      exact ratio_current_le hK0 hβ hspm0 hspm h1 hb hKβ
  · obtain ⟨hPW, hJW⟩ := gauge_bounds_tildeNeg_K hG S hnk hmM Z _ (fun _ _ => 1) θ₀ hθ₀c hθ₀K hθ₀eq
    have hα₀ : 0 ≤ α₀ := (mul_nonneg hK0 hβ).trans hKβ
    have hR : 0 ≤ sp S.L S.k m / sp S.L S.k j * α₀ := mul_nonneg (div_nonneg hspm0.le hsj.le) hα₀
    refine ⟨fun μ ν x hμν hP => ?_, fun μ x hx => ?_⟩
    · obtain ⟨-, hb⟩ := hPW μ ν x hP
      have e : hs ((plaq (fun _ _ => (1 : Matˣ) : Config N (SequenceAverages.N0 S)) μ ν x : Mat) - 1) = 0 := by
        rw [plaq_one, Units.val_one, sub_self, RegularAverages.hs_zero']
      rw [e, mul_zero] at hb
      exact hb.trans (mul_nonneg hR (sq_nonneg _))
    · obtain ⟨-, hb⟩ := hJW μ x hx
      have e : current (aC S) hG (fun _ _ => (1 : Matˣ) : Config N (SequenceAverages.N0 S)) μ x = 0 := by
        rw [show (fun _ _ => (1 : Matˣ) : Config N (SequenceAverages.N0 S)) = 1 from rfl,
          WilsonLoop.current_one]
        rfl
      simp only [e, norm_zero, mul_zero] at hb
      have hW0 : ‖current (aC S) hG (derivedMinimiser S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z (fun _ _ => 1)
          (fun _ _ => 1)) μ x‖ = 0 := le_antisymm hb (norm_nonneg _)
      rw [hW0, mul_zero]
      exact hR

end RetainedSmallField
end CoreLean

end
