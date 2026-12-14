import CoreLean.RetainedDivergenceOperatorsUniform
import CoreLean.RetainedPairOperatorsDisc
import CoreLean.RetainedPairOperatorsPropagatorCutoff
import CoreLean.RetainedPairOperatorsProjection
import CoreLean.RetainedPairOperatorsReference
import CoreLean.RetainedAverageWeightedTheorem
import CoreLean.RetainedLandauDivergenceSetup
import CoreLean.RetainedLandauOperatorsLayerWide

/-! The uniform physical pair chart for divergence-form sources. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators WalkBridge
  BlockFormDirichlet BlockHolonomies SmallFieldBlocks SFBounds MultiscaleAverages
  BlockFormDirichlet.LayerBump PairConcrete CompressedInverse Transports
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S T : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

private theorem divergenceChart_r1_eq (hL : S.L = T.L) (t : ℝ) :
    S.toContSeq.r1 (1 / 2) t = T.toContSeq.r1 (1 / 2) t := by
  simp only [Summation.ContSeq.r1, show S.toContSeq.L = S.L from rfl,
    show T.toContSeq.L = T.L from rfl, hL]

private theorem divergenceChart_c1_eq (hL : S.L = T.L) (b t : ℝ) :
    S.toContSeq.c1 b t = T.toContSeq.c1 b t := by
  simp only [Summation.ContSeq.c1, show S.toContSeq.L = S.L from rfl,
    show T.toContSeq.L = T.L from rfl, hL]

omit [NeZero N] in
private theorem divergenceChart_probe_mono {V : Config N (SequenceAverages.N0 S)} {C C' : ℝ}
    (hC : C ≤ C') (h : RetainedPairQuadraticProbe V C) : RetainedPairQuadraticProbe V C' := by
  refine ⟨h.regularity, fun A i x Z c m hm hA => (h.bound A i x Z c m hm hA).trans ?_⟩
  split_ifs
  · have ha := c.ac_pos
    have ha₀ := a0_pos S
    gcongr
  · rfl

private theorem divergenceChart_reference_on_disc (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (X : Forms) {r CQ Bg κ cz α B₀ Bβ B'₀ B'β : ℝ}
    (hα : 0 ≤ α) (hcz : 0 < cz) (hαcz : α ≤ cz / 2) (hCQ : 0 ≤ CQ)
    (hκ : Real.sqrt N * retainedAverageEntryConstant (N := N) S r CQ * Bg ≤ κ)
    (hSep : S.toContSeq.r1 (1 / 2) (r / 8) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hZero : α = 0 → AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X) = U)
    (hPhysical : RetainedPropagatorInvertible hG ΩD U → RetainedPropagatorPositivity hG ΩD U →
      RetainedPairReferencePhysical hG ΩD U CQ) :
    let D := S.ef ⁻¹' ΩD
    let V (z : ℂ) := AverageHolo.moveC U (truncD S D (z • X))
    let W := AverageHolo.moveC U (truncD S D X)
    let F (V : Cfg) := GsD S hG (fun _ => True) logM V 1 D (aC_ne S)
    (∀ z : ℂ, ‖z‖ * α ≤ cz →
      RetainedPropagatorConclusion hG ΩD U (z • X) r (1 / 2) (1 / 2) B₀ Bβ B'₀ B'β) →
    (∀ z : ℂ, ‖z‖ * α ≤ cz → RetainedPairAverageAnalytic ΩD U (z • X)) →
    (∀ z : ℂ, ‖z‖ * α ≤ cz → RetainedAverageWeighted S hG (V z) r CQ) →
    (∀ z : ℂ, ‖z‖ * α ≤ cz → RetainedAverageGreenBound S r (F (V z)) Bg) →
    RetainedPairReferenceBlock hG ΩD U W (F U) (F W) r κ (4 * torusBlockEnergyCoefficient N CQ)⁻¹
      (2 * retainedPairSchurConstant S N r CQ * Bg / cz) α := by
  intro D V W F hPropZ hAnZ hAvgZ hGreenZ
  have hV0 : V 0 = U := by
    funext i x
    simp [V, truncD, AverageHolo.moveC]
  have hV1 : V 1 = W := by simp only [V, W, one_smul]
  have hScale (z : ℂ) : AnalyticAt ℂ (fun w : ℂ => w • X) z := analyticAt_id.fun_smul analyticAt_const
  have hQline (z : ℂ) (hz : ‖z‖ * α ≤ cz) (A : Forms) :
      AnalyticAt ℂ (fun w => Qseq S (fun _ => True) logM (V w) A) z :=
    ((hAnZ z hz).average A).comp (f := fun w : ℂ => w • X) (hScale z)
  have hGline (z : ℂ) (hz : ‖z‖ * α ≤ cz) (A : Forms) :
      AnalyticAt ℂ (fun w => F (V w) A) z :=
    ((hPropZ z hz).analytic.2.2.2.2 A).comp (f := fun w : ℂ => w • X) (hScale z)
  have hDiff := retained_pair_schwarz_of_relative hG ΩD V hα hcz hαcz hSep
    (fun h => hV1.trans ((hZero h).trans hV0.symm)) hAvgZ hGreenZ hQline hGline
  rw [hV0, hV1] at hDiff
  have h0 : ‖(0 : ℂ)‖ * α ≤ cz := by simpa only [norm_zero, zero_mul] using hcz.le
  have hProp0 := hPropZ 0 h0
  have hUnit0 : RetainedPropagatorInvertible hG ΩD U := by
    have hu : RetainedPropagatorInvertible hG ΩD (V 0) := hProp0.invertible
    rwa [hV0] at hu
  have hRef := hPhysical hUnit0 hProp0.positive
  have hAvg0 : RetainedAverageWeighted S hG U r CQ := by rw [← hV0]; exact hAvgZ 0 h0
  have hGreen0 : RetainedAverageGreenBound S r (F U) Bg := by rw [← hV0]; exact hGreenZ 0 h0
  have h := retained_pair_reference_block_of_physical hG U W (F U) (F W) hAvg0 hGreen0
    hRef.1 hRef.2.1 hRef.2.2 hCQ hDiff
  exact ⟨fun c p => (h.decay c p).trans (mul_le_mul_of_nonneg_right hκ (Real.exp_pos _).le),
    h.real, h.symmetric, h.coercive, h.perturbation⟩

set_option linter.constructorNameAsVariable false in
-- The proof term exceeds the constructor-name linter's own recursion limit.
/-- The fixed-ratio chart and its constants are chosen before the source and Hölder exponent. -/
theorem retained_divergence_operator_uniform_chart (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ))
    (L : ℕ) (hOdd : Odd L) (hL : 3 ≤ L) {cAvg a : ℝ} (hcAvg : 0 < cAvg) (ha : 0 < a)
    (c₆ cS : ℝ) : RetainedDivergenceOperatorUniformChart hG L cAvg c₆ cS a := by
  -- a sequence at the lattice ratio `L`; only `T.L = L` is used
  obtain ⟨T, hTLL⟩ : ∃ T : SeqDom, T.L = L := ⟨{
    L := L
    L_odd := hOdd
    three_le_L := hL
    k := 0
    mT := 1
    one_le_mT := le_rfl
    mM := 0
    mM_le := Nat.zero_le _
    R := 1
    one_le_R := le_rfl
    Ω := fun j => if j = 0 then Set.univ else ∅
    Ω_zero := if_pos rfl
    Ω_succ := fun j => by rw [if_neg (Nat.succ_ne_zero j)]; exact Set.empty_subset _
    Ω_top := fun j hj => if_neg (Nat.pos_iff_ne_zero.mp hj)
    cubes := fun j hj hk => absurd (hj.trans hk) (Nat.not_succ_le_zero 0)
    sep := fun j _ hk => absurd hk (Nat.not_lt_zero j) }, rfl⟩
  have hL₁ : 1 ≤ L := by omega
  have hLp : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  let h := (L - 1) / 2
  have hh : 1 ≤ h := by dsimp only [h]; omega
  obtain ⟨eW, heW, hAverage⟩ := retained_average_weighted hG h hh
  obtain ⟨eQ, CQ₀, heQ, _, hQuadratic⟩ := retained_pair_quadratic_probe_of_small_level_data (N := N) h hh
  let e := min eW eQ
  let CQ := max 3 CQ₀
  have he : 0 < e := lt_min heW heQ
  have hCQ : 3 ≤ CQ := le_max_left _ _
  have hCQn : 0 ≤ CQ := (by norm_num : (0 : ℝ) ≤ 3).trans hCQ
  obtain ⟨aL, haL, hLevels⟩ := layerAverageLevelData_of_wide_regular G hGc hconn L hL he
  obtain ⟨aA, haA, hAnalytic⟩ := retained_pair_average_analytic_uniform G hGc L hL
  obtain ⟨aS, haS, hSetup⟩ := retained_landau_divergence_setup_of_wide_regular G hG hGc hconn hL
  obtain ⟨aQ, haQ, hLieAverage⟩ := retained_landau_Qseq_complex_of_wide_regular G hGc hG hconn L hL
  obtain ⟨eRef, heRef, hReference⟩ := retained_pair_reference_physical_of_local_plaquettes hG hGc L hL
  let cap := min a (min (min aL aA) (min aS aQ))
  have hCapPos : 0 < cap := lt_min ha (lt_min (lt_min haL haA) (lt_min haS haQ))
  obtain ⟨P, hCap, hCor⟩ := retained_propagator_corollary_with_cutoff hG hL₁ hcAvg hCapPos
    (retained_propagator_corollary G hGc hG hconn L hL hcAvg)
  obtain ⟨_, hm_sf, hCut, _, hr, _, hProp⟩ := hCor
  let r := P.rate
  let B₀ := P.coefficient N
  let Bβ := P.B_G_holder (1 / 2)
  let B'₀ := P.B_G_mixed (1 / 2) 0
  have hB₀ : 0 ≤ B₀ := P.B_sf_pos.le.trans (P.B_G_ge.trans (le_max_left _ _))
  have hBPos (β : ℝ) (hβ : 0 < β) (hβ₁ : β < 1) :
      0 ≤ P.B_G_holder β ∧ 0 ≤ P.B_G_mixed β 0 := by
    obtain ⟨hBsf, hBsf'₀, _, _, _⟩ := hProp β β hβ.le hβ₁ hβ hβ₁.le
    exact ⟨hBsf.trans (P.B_G_holder_ge β hβ.le hβ₁),
      hBsf'₀.trans (P.B_G_mixed_ge β 0 hβ hβ₁.le le_rfl zero_lt_one)⟩
  obtain ⟨hBβ, hB'₀⟩ := hBPos (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨_, _, _, _, hPropHalf⟩ := hProp (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let abar := P.cutoff N cAvg
  let cz := retainedPairDiscRadius L abar cAvg
  have hcz : 0 < cz := by unfold cz retainedPairDiscRadius; positivity
  let Bg := retainedGlobalBoundConstant T r B₀
  let CP := retainedPairProjectionValueConstant T r B₀
  let CT := Real.sqrt N * retainedPairProjectionLieResponseConstant T r B₀ Bβ B'₀
  have hBg : 0 ≤ Bg := by dsimp only [Bg, retainedGlobalBoundConstant, Summation.ContSeq.c1]; positivity
  have hCP : 0 ≤ CP := by
    dsimp only [CP, retainedPairProjectionValueConstant, retainedHolderNeighbourConstant, retainedGlobalBoundConstant,
      Summation.ContSeq.c1]
    positivity
  have hCT : 0 ≤ CT := by
    dsimp only [CT, retainedPairProjectionLieResponseConstant, retainedHolderNeighbourConstant, retainedGlobalBoundConstant,
      retainedGlobalMixedHolderConstant, retainedGlobalSourceHolderConstant, Summation.ContSeq.c1]
    positivity
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = max 1 (Real.sqrt N * retainedAverageEntryConstant (N := N) T r CQ * Bg) :=
    ⟨_, rfl⟩
  have hκ : 1 ≤ κ := hκdef ▸ le_max_left _ _
  let C := torusBlockEnergyCoefficient N CQ
  let γb := (4 * C)⁻¹
  have hC : 1 ≤ C := by
    have hn : 0 ≤ functionFieldC1 N CQ := by unfold functionFieldC1; positivity
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith only [hn]))
  have hγb : 0 < γb := inv_pos.mpr (by linarith only [hC])
  have hγb₁ : γb ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hC])
  let δ := min (r / 8) 1
  have hδ : 0 < δ := lt_min (by positivity) one_pos
  let θ := min (r / 16) (min (δ / 2) (γb * δ / (24 * κ * T.toContSeq.c1 (1 / 2) (δ / 2))))
  have hθ : 0 < θ := by
    have hSum : 0 < T.toContSeq.c1 (1 / 2) (δ / 2) := by
      have hTL : 0 < (T.toContSeq.L : ℝ) := by
        rw [show T.toContSeq.L = T.L from rfl, hTLL]; exact hLp
      unfold Summation.ContSeq.c1
      positivity
    have hκp : 0 < κ := zero_lt_one.trans_le hκ
    exact lt_min (div_pos hr (by norm_num)) (lt_min (half_pos hδ)
      (div_pos (mul_pos hγb hδ) (mul_pos (mul_pos (by norm_num) hκp) hSum)))
  have hθr : θ ≤ r / 16 := min_le_left _ _
  let ϱ := max (8 * (L : ℝ)^2) (max (T.toContSeq.r1 (1 / 2) (θ / 2)) (12 * θ⁻¹ * Real.log L))
  let CS := retainedPairSchurConstant T N r CQ
  let CT₀ := 2 * CS * Bg / cz
  have hCS : 0 ≤ CS := by
    dsimp only [CS, retainedPairSchurConstant, retainedAverageEntryConstant, Summation.ContSeq.c1]
    positivity
  have hCT₀ : 0 ≤ CT₀ := by dsimp only [CT₀]; positivity
  let cε := min eRef (1 / (512 * Real.sqrt N))
  let cα := min (cz / 2) (min (1 / (32 * (L : ℝ))) (γb / (8 * (CT₀ + 1))))
  let cPair := min cε cα
  have hcPair : 0 < cPair := by
    have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    dsimp only [cPair, cε, cα]
    positivity
  have hcPε : cPair ≤ cε := min_le_left _ _
  have hcPα : cPair ≤ cα := min_le_right _ _
  clear_value cPair
  refine ⟨P, cPair, θ, ϱ, CQ, κ, γb, CT₀, CP, CT, hcPair, hθ, hr, hθr, hCQ,
    hκ, hγb, hγb₁, hCT₀, hCP, hCT, hB₀, hBPos, ?_⟩
  intro S hSL ΩD U X α₀ α εp P' hSetting hSizeBranch
  have hCT₀def : CT₀ = 2 * CS * Bg / cz := rfl
  clear_value CT₀
  obtain ⟨hGeo, hU, hReg, hα₀, hMα', hPlaq, hα, hX, hRegX, hεp, hεc, hαc, _, _, _, _⟩ := hSetting
  obtain ⟨hWide, hR', hρ', hTor, hGeoBranch⟩ := hGeo
  have hR : P.size.R_sf ≤ S.R := by subst hSL; exact hR'
  have hMα : (S.L : ℝ)^S.mM * α₀ ≤ abar / 2 := by subst hSL; exact hMα'
  have hGeoBranch' : (P.size.m₁ ≤ S.mM ∧
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) ∨
      (P.size.m_sf ≤ S.mM ∧ ∃ u : Site (SequenceAverages.N0 S) → Matˣ,
        (∀ x, u x ∈ G.carrier) ∧ U = (RelativeAverage.oneC (N := N)).gauge u) := by
    subst hSL
    exact hGeoBranch
  have hRegime : (P.size.m₁ ≤ S.mM ∧ 10 * S.L ^ S.mM < S.L ^ S.mT ∧
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) ∨
      (P.size.m_sf ≤ S.mM ∧ ∃ u : Site (SequenceAverages.N0 S) → Matˣ,
        (∀ x, u x ∈ G.carrier) ∧ U = (RelativeAverage.oneC (N := N)).gauge u) := by
    rcases hSizeBranch with hWalk | hTriv
    · exact hGeoBranch'.elim (fun hGrid => Or.inl ⟨hGrid.1, hWalk, hGrid.2⟩) Or.inr
    · subst hSL
      exact Or.inr hTriv
  let D := S.ef ⁻¹' ΩD
  let V (z : ℂ) := AverageHolo.moveC U (truncD S D (z • X))
  let RM := ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  have hρ : ϱ ≤ RM := (le_max_left _ _).trans hρ'
  have hFine := (retained_landau_wide_domain_conditions ΩD hWide).1
  have hR₁ : 21 * S.L ≤ S.R := by rw [hSL]; exact P.size.R_sf_ge.trans hR
  have hm₂ : 2 ≤ S.mM := P.size.m_sf_two.trans
    (hRegime.elim (fun hw => hm_sf.trans hw.1) (fun ht => ht.1))
  have hn := hn_of_mM S hm₂
  have hhS : hS S = h := by dsimp only [h, hS]; rw [hSL]
  have hL₀ : 0 < (S.L : ℝ) := by rw [hSL]; exact hLp
  have hL' : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hRM₈ : 8 * (S.L : ℝ)^2 ≤ RM := by rw [hSL]; exact (le_max_left _ _).trans hρ
  have hRM₄ : 4 * (S.L : ℝ) ≤ RM :=
    (show 4 * (S.L : ℝ) ≤ 8 * (S.L : ℝ)^2 by nlinarith only [hL']).trans hRM₈
  have hRM : 4 * S.L ≤ S.R * S.L ^ S.mM := by
    exact_mod_cast (show 4 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) from hRM₄)
  have hST : S.L = T.L := hSL.trans hTLL.symm
  have hSepθ : S.toContSeq.r1 (1 / 2) (θ / 2) ≤ RM := by
    rw [divergenceChart_r1_eq hST]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans hρ
  have hSepR : S.toContSeq.r1 (1 / 2) (r / 2) ≤ RM :=
    (retained_pair_r1_le_of_le (r := θ / 2) (t := r / 2) (by positivity)
      (by linarith only [hθr, hr])).trans hSepθ
  have hSepSchur : S.toContSeq.r1 (1 / 2) (r / 8) ≤ RM :=
    (retained_pair_r1_le_of_le (r := θ / 2) (t := r / 8) (by positivity)
      (by linarith only [hθr, hr])).trans hSepθ
  have hLogθ : 12 * θ⁻¹ * Real.log S.L ≤ RM := by
    rw [hSL]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans hρ
  have hLog : 32 * Real.log S.L / r ≤ RM := by
    refine (show 32 * Real.log S.L / r ≤ (12 * Real.log S.L) / θ from ?_).trans ?_
    · apply (div_le_div_iff₀ hr hθ).mpr
      have hl := Real.log_nonneg hL'
      nlinarith only [mul_le_mul_of_nonneg_right (show 32 * θ ≤ 12 * r by linarith only [hθr, hr]) hl]
    · exact (le_of_eq (by rw [div_eq_mul_inv]; ring)).trans hLogθ

  have hαcap : α ≤ cα := hαc.trans hcPα
  have hαcz : α ≤ cz / 2 := hαcap.trans (min_le_left _ _)
  have hα32 : 32 * (S.L : ℝ) * α ≤ 1 := by
    rw [hSL, mul_comm]
    exact (le_div_iff₀ (show 0 < 32 * (L : ℝ) by positivity)).mp
      (hαcap.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hα512 : (S.L : ℝ)^2 * α ≤ 1 / 512 := by
    rw [hSL, mul_comm]
    apply (le_div_iff₀ (pow_pos hLp 2)).mp
    have hcz512 : cz ≤ 1 / (512 * (L : ℝ)^2) := (min_le_right _ _).trans (min_le_right _ _)
    exact (hαcz.trans ((half_le_self hcz.le).trans hcz512)).trans_eq (by ring)
  have hSlack : CT₀ * α ≤ γb / 8 := by
    have hαslack := hαcap.trans ((min_le_right _ _).trans (min_le_right _ _))
    have he := (le_div_iff₀ (show 0 < 8 * (CT₀ + 1) by linarith only [hCT₀])).mp hαslack
    nlinarith only [he, hα]
  have hεcap : εp ≤ cε := hεc.trans hcPε
  have hεRef : εp ≤ eRef := hεcap.trans (min_le_left _ _)
  have hε512 : Real.sqrt N * εp ≤ 1 / 512 := by
    have hp : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
    rw [mul_comm]
    exact (le_div_iff₀ hp).mp ((hεcap.trans (min_le_right _ _)).trans_eq (by ring))
  have hcza : cz ≤ abar / 2 := min_le_left _ _
  have hSmallOn (z : ℂ) (hz : ‖z‖ * α ≤ cz) : (S.L : ℝ)^S.mM * α₀ + ‖z‖ * α ≤ abar := by
    linarith only [hMα, hz.trans hcza]
  have hLie (z : ℂ) i x (hx : x ∈ nearD S D) : (z • X) i x ∈ G.lieC :=
    (GaugeGroup.lieCSubmodule hG).smul_mem z (hX i x hx)
  have hPropZ (z : ℂ) (hz : ‖z‖ * α ≤ cz) :=
    (hPropHalf S hSL hR ΩD hFine U α₀ hα₀ hU hReg (z • X) (hLie z) _
      (mul_nonneg (norm_nonneg z) hα) (regCovFieldOn_scale hRegX z) (hSmallOn z hz) hRegime).1
  have hAnZ (z : ℂ) (hz : ‖z‖ * α ≤ cz) :=
    hAnalytic S hSL hR₁ hm₂ hFine U α₀ hα₀ hU hReg (z • X) _
      (mul_nonneg (norm_nonneg z) hα) (regCovFieldOn_scale hRegX z)
      ((hSmallOn z hz).trans (hCap.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))
  have hLevelZ (z : ℂ) (hz : ‖z‖ * α ≤ cz) (c : LBond S) :=
    Classical.choice (hLevels S hSL hR₁ hn hFine U α₀ hα₀ hU hReg (z • X) (hLie z) _
      (mul_nonneg (norm_nonneg z) hα) (regCovFieldOn_scale hRegX z)
      ((hSmallOn z hz).trans (hCap.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))) c)
  have hAvgZ (z : ℂ) (hz : ‖z‖ * α ≤ cz) : RetainedAverageWeighted S hG (V z) r CQ :=
    hAverage S hhS (V z) hn he.le (min_le_left _ _) (hLevelZ z hz) r CQ hr (by linarith only [hCQ]) hRM₄
  have hGlobalZ (z : ℂ) (hz : ‖z‖ * α ≤ cz) :=
    (retained_global_bounds hG (hPropZ z hz).bounds hr hB₀ hLog hSepR).1
  have h1 : ‖(1 : ℂ)‖ * α ≤ cz := by
    simpa only [norm_one, one_mul] using hαcz.trans (half_le_self hcz.le)
  have hV1 : V 1 = AverageHolo.moveC U (truncD S D X) := by simp [V]
  have hSmall1 : (S.L : ℝ)^S.mM * α₀ + α ≤ abar := by simpa using hSmallOn 1 h1
  have hProbe := divergenceChart_probe_mono (N := N) (le_max_right 3 CQ₀)
    (hQuadratic S hhS (V 1) hn he.le (min_le_right _ _) (hLevelZ 1 h1))
  have hGood := hSetup S hSL hR₁ hm₂ ΩD hFine U α₀ hα₀ hU hReg X hX α hα hα32 hRegX
    (hSmall1.trans (hCap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  let W := AverageHolo.moveC U (truncD S D X)
  have hProp1 := hPropZ 1 h1
  simp only [one_smul] at hProp1
  have hAn1 := hAnZ 1 h1
  simp only [one_smul] at hAn1
  have hBgS : retainedGlobalBoundConstant S r B₀ = Bg := by
    simp only [Bg, retainedGlobalBoundConstant, hST, divergenceChart_c1_eq hST]
  have hAverageGreenZ (z : ℂ) (hz : ‖z‖ * α ≤ cz) :
      RetainedAverageGreenBound S r (GsD S hG (fun _ => True) logM (V z) 1 D (aC_ne S)) Bg := by
    rw [← hBgS]
    exact retained_pair_disc_weighted_green hG (by rw [hBgS]; exact hBg) (hGlobalZ z hz)
  have hCSS : retainedPairSchurConstant S N r CQ = CS := by
    simp only [CS, retainedPairSchurConstant, retainedAverageEntryConstant, retainedAverageWeightLoss,
      hST, divergenceChart_c1_eq hST]
  have hκS : κ = max 1 (Real.sqrt N * retainedAverageEntryConstant (N := N) S r CQ * Bg) := by
    simp only [hκdef, retainedAverageEntryConstant, retainedAverageWeightLoss, hST]
  have hZero (hαz : α = 0) : W = U := by
    have hXzero (i x) (hx : x ∈ nearD S D) : X i x = 0 := by
      have hz := hRegX.value 0 i x hx (by simp [S.Ω_zero]) (by simp [S.Ω_zero])
      have hz' : ‖X i x‖ ≤ 0 := by simpa [hαz] using hz
      exact norm_eq_zero.mp (le_antisymm hz' (norm_nonneg _))
    have ht : truncD S D X = 0 := by
      funext i x
      by_cases hx : x ∈ nearD S D <;> simp [truncD, hx, hXzero]
    change AverageHolo.moveC U (truncD S D X) = U
    rw [ht, RelativeAverage.moveC_zero]
  have hκAt : Real.sqrt N * retainedAverageEntryConstant (N := N) S r CQ * Bg ≤ κ := by
    rw [hκS]
    exact le_max_right _ _
  have hRef := divergenceChart_reference_on_disc hG ΩD U X hα hcz hαcz hCQn hκAt hSepSchur hZero
    (fun hUnit hPos => hReference S hSL hRM ΩD hWide hFine U hU hUnit hPos εp hεp hεRef hn hPlaq CQ hCQ)
    hPropZ hAnZ hAvgZ hAverageGreenZ
  rw [hCSS, ← hCT₀def] at hRef
  have hWplaq := (retained_pair_moved_plaquettes hG ΩD hFine U hU X hα hεp hX hRegX hPlaq hε512 hα512).2
  have hRegA : RegA S.toDomSeq (truncD S D X) α := by
    have h := regCovField_truncD G hU hα hFine hRegX
    intro j _ i x hx hx'
    apply (le_div_iff₀ (pow_pos hL₀ _)).mpr
    rw [mul_comm]
    exact h.value j i x trivial (S.mem_toDomSeq_Ω.1 hx) (S.mem_toDomSeq_Ω.1 hx')
  have hCPS : retainedPairProjectionValueConstant S r B₀ = CP := by
    simp only [CP, retainedPairProjectionValueConstant, retainedGlobalBoundConstant,
      retainedHolderNeighbourConstant, divergenceChart_c1_eq hST, hST]
  have hCTS : Real.sqrt N * retainedPairProjectionLieResponseConstant S r B₀ Bβ B'₀ = CT := by
    simp only [CT, retainedPairProjectionLieResponseConstant, retainedGlobalBoundConstant,
      retainedGlobalMixedHolderConstant, retainedGlobalSourceHolderConstant, retainedHolderNeighbourConstant,
      divergenceChart_c1_eq hST, hST]
  have hProjection (J : Form1 N (SequenceAverages.N0 S)) :
      RetainedPairProjectionBounds hG ⟨fun _ => True, logM, W, J, 1, D⟩ r CP CT := by
    have hp := retained_pair_projection_bounds_at_chart hG ΩD U X J hU hα32
      hr hB₀ hBβ hB'₀ hLog hSepR hRM₈ hRegA hGood.2.1 hGood.2.2.1 hProp1.bounds
      hProp1.invertible.1 hProp1.invertible.2.1 hProp1.invertible.2.2
    rw [hCPS, hCTS] at hp
    exact hp
  have hVector (A : Form1 N (SequenceAverages.N0 S)) (hA : piF1 hG D A = A) :
      ∀ c : LBond S, Qseq S (fun _ => True) logM W A c ∈ G.lieC := by
    have hLieA (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : A i x ∈ G.lieC := by
      rw [← hA]
      change (bondsOf D i).indicator (fun y => piProj hG (A i y)) x ∈ G.lieC
      by_cases hx : x ∈ bondsOf D i
      · simpa only [Set.indicator_of_mem hx] using proj_mem hG (A i x)
      · rw [Set.indicator_of_notMem hx]
        exact (G.lieCSubmodule hG).zero_mem
    exact hLieAverage S hSL hR₁ hn hFine U α₀ hα₀ hU hReg X α hα hRegX hX
      (hSmall1.trans (hCap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))) A hLieA
  refine ⟨hWide, hFine, hR₁, hm₂, hTor, hRM₈, hRM, hSepR, hSepθ, hLog, ?_, hSlack,
    hSmall1.trans (hCap.trans (min_le_left _ _)), hα32, hRegA, hGood.2.1, hGood.2.2.1,
    hWplaq, hGood.2.2.2, fun A hA c => hVector A hA c.val, ?_, ?_, ?_, hAn1, ?_, hRef,
    fun J => (hProjection J).value, fun J => (hProjection J).response⟩
  · change θ ≤ min (r / 16) (min (δ / 2) (γb * δ / (24 * κ * S.toContSeq.c1 (1 / 2) (δ / 2))))
    rw [divergenceChart_c1_eq hST]
  · intro β hβ hβ₁
    exact ((hProp β β hβ.le hβ₁ hβ hβ₁.le).2.2.2.2 S hSL hR ΩD hFine U α₀ hα₀ hU hReg
      X hX α hα hRegX hSmall1 hRegime).1
  · simpa only [one_smul] using hGlobalZ 1 h1
  · have hAvg := hAvgZ 1 h1
    rwa [hV1] at hAvg
  · rwa [hV1] at hProbe

/-- Proposition `prop:divergence-operators` at the actual retained pair. -/
theorem retained_divergence_operators (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (T : SeqDom)
    {cAvg c₆ cS : ℝ} (hcAvg : 0 < cAvg) (hcS : cS ≤ retainedVectorSchauderGaugeCutoff N) :
    RetainedDivergenceOperatorsTheorem hG T.L cAvg c₆ cS := by
  obtain ⟨a, ha, hDiv⟩ := retained_landau_divergence_with_global_constants_positive_uniform hG hGc hconn T.three_le_L
  exact retained_divergence_operators_of_uniform_chart hG hGc hconn T hcS
    (retained_divergence_operator_uniform_chart G hGc hG hconn T.L T.L_odd T.three_le_L hcAvg ha c₆ cS) hDiv

end

end CoreLean.WalkLocal
