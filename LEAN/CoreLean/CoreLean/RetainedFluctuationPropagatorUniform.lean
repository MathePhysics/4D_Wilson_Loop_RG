import CoreLean.RetainedFluctuationPropagatorWeightedLandau
import CoreLean.RetainedFluctuationPropagatorChartData
import CoreLean.WalkVectorDirichletMixedSummation

/-! Uniform fluctuation constants from the common Landau pair estimates. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators SmallFieldBlocks SFBounds
  ConcretePairing PairConcrete VecUnits CompressedInverse BlockFormDirichlet WalkBridge
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
set_option quotPrecheck false in
local notation "RM[" S "]" => ((SeqDom.R S * SeqDom.L S ^ SeqDom.mM S : ℕ) : ℝ)

set_option maxRecDepth 5600 in
set_option maxHeartbeats 6500000 in
-- Choose the larger separation and the common chart cutoff before the sequence.
/-- Uniform fluctuation estimates from the weighted fine and layer
responses and the current clauses of the same wide Landau pair.
Only the pointwise and analytic assertions needed by the fluctuation
result are used, so no cutoff estimate on the lift is required. -/
theorem retainedFluctuation_theorem_of_uniform_landau_pairs
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ))
    (L m₀ R₀ : ℕ) (hL : 3 ≤ L) {ϱ₀ a₀ r ρ θ B₀ Bβ B'₀ B'β Bfine Clayer Bh CQ Krow : ℝ}
    (ha₀ : 0 < a₀) (hr : 0 < r) (hθ : 0 < θ)
    (hθρ : θ / 2 ≤ ρ) (hρr : θ / 2 ≤ (r / 2) / 8)
    (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀) (hB'β : 0 ≤ B'β)
    (hBfine : 0 ≤ Bfine) (hBh : 0 ≤ Bh) (hCQ : 0 ≤ CQ) (hKrow : 0 ≤ Krow)
    (hPairs : ∀ S : SeqDom, S.L = L → m₀ ≤ S.mM → R₀ ≤ S.R → ϱ₀ ≤ RM[S] →
      21 * S.L ≤ S.R → 10 * S.L ^ S.mM < S.L ^ S.mT →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)),
        (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
        S.IsWide ΩD →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        LatticeKappa.IsGField G U → S.toDomSeq.RegWide G S.mM U α₀ Set.univ →
      ∀ (X J : Forms[S]) (α₁ γ : ℝ), 0 ≤ α₁ → 0 ≤ γ →
        (∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X i x ∈ G.lieC) →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ →
        (∀ i x, J i x ∈ G.lieC) →
        (∀ i x, vectorBlockSpacing S x ^ 3 * ‖J i x‖ ≤ γ) →
        (S.L : ℝ)^S.mM * α₀ + α₁ + γ ≤ a₀ →
      let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
      PhysicalPropagatorBounds hG ΩD U V r (1 / 2) (1 / 4) B₀ Bβ B'₀ B'β ∧
      RetainedLandauWeightedPairData hG ΩD V J ρ θ Bfine Clayer Bh CQ ∧
      (∀ (A : Forms[S]) (q : ℕ × Site (SequenceAverages.N0 S) × Fin 4), q ∈ QB S →
        ‖Qat S V A q‖ ≤ Krow * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ *
          ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖) ∧
      RetainedLandauCurrentClauses hG ΩD V J) :
    ∃ m₁ R₁ : ℕ, ∃ ϱ a₂ B₁ : ℝ,
      m₀ ≤ m₁ ∧ R₀ ≤ R₁ ∧ ϱ₀ ≤ ϱ ∧ 0 < a₂ ∧ a₂ ≤ a₀ ∧ 0 ≤ B₁ ∧
      RetainedFluctuationTheorem hG L (L ^ m₁) R₁ ϱ a₂ B₁ (θ / 4) := by
  obtain ⟨mC, aC', haC', hChart⟩ :=
    retainedFluctuation_chart_data_of_wide_regular G hGc hG hconn L hL ha₀
  obtain ⟨mA, aA, haA, _, hAnalytic⟩ :=
    retainedFluctuation_analyticAt_of_wide_regular G hGc hG hconn L hL ha₀
  obtain ⟨ϱs, c, _, hc, hSummation⟩ := exists_vector_mixed_summation_threshold L hL
    (d := r) (r := r / 4) hr (by positivity)
  let m₁ := max m₀ (max mC mA)
  let R₁ := max R₀ (21 * L)
  let ϱ := max ϱ₀ (max ϱs (max (8 * (L : ℝ)^2) (max (18 * (L : ℝ)) (12 * Real.log L / θ))))
  let a := min a₀ (min aC' (min aA (1 / (32 * (L : ℝ)))))
  let a₂ := a / (L : ℝ)^3
  let Bback := retainedFluctuationC5Coefficient L N (θ / 2) (r / 64) a
    2 B₀ Bβ B'β c a Bfine CQ
  let B₁ := retainedFluctuationBlockCoefficient L N (θ / 2) a 2 B₀ Bβ B'₀ c Bfine Bback Bh Krow
  have hLp : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL₃ : (1 : ℝ) ≤ (L : ℝ)^3 := one_le_pow₀ hL₁
  have ha : 0 < a := lt_min ha₀ (lt_min haC' (lt_min haA (by positivity)))
  have ha₂ : 0 < a₂ := div_pos ha (pow_pos hLp _)
  have ha₂a : a₂ ≤ a := (div_le_self ha.le hL₃)
  have hBback : 0 ≤ Bback := by dsimp only [Bback, retainedFluctuationC5Coefficient]; positivity
  have hB₁ : 0 ≤ B₁ := by dsimp only [B₁, retainedFluctuationBlockCoefficient]; positivity
  refine ⟨m₁, R₁, ϱ, a₂, B₁, le_max_left _ _, le_max_left _ _, le_max_left _ _,
    ha₂, ha₂a.trans (min_le_left _ _), hB₁, ?_⟩
  intro S hSL hM hR hϱ hTor hn ΩD hGrid hWide U α₀ hα₀ hU hReg
    X J α₁ γ hα₁ hγ hXlie hX hJlie hJ hSmall
  have hm : m₁ ≤ S.mM := by
    by_contra hn
    apply (not_lt_of_ge hM)
    rw [hSL]
    exact Nat.pow_lt_pow_right (by omega : 1 < L) (lt_of_not_ge hn)
  let D := S.ef ⁻¹' ΩD
  let V := AverageHolo.moveC U (truncD S D X)
  let γ' := (S.L : ℝ)^3 * γ
  have hγ' : 0 ≤ γ' := by positivity
  have hR' : 21 * S.L ≤ S.R := by rw [hSL]; exact (le_max_right _ _).trans hR
  have hsize : (S.L : ℝ)^S.mM * α₀ + α₁ + γ' ≤ a := by
    rw [hSL] at hSmall ⊢
    change (L : ℝ)^S.mM * α₀ + α₁ + (S.L : ℝ)^3 * γ ≤ a
    rw [hSL]
    have hn : 0 ≤ (L : ℝ)^S.mM * α₀ + α₁ := by positivity
    calc
      _ ≤ (L : ℝ)^3 * ((L : ℝ)^S.mM * α₀ + α₁ + γ) := by nlinarith
      _ ≤ (L : ℝ)^3 * a₂ := mul_le_mul_of_nonneg_left hSmall (by positivity)
      _ = _ := by dsimp only [a₂]; field_simp
  have hsizeX : (S.L : ℝ)^S.mM * α₀ + α₁ ≤ a :=
    (le_add_of_nonneg_right hγ').trans hsize
  have hαa : α₁ ≤ a := (le_add_of_nonneg_left (by positivity)).trans hsizeX
  have hγa : γ' ≤ a := (le_add_of_nonneg_left (by positivity)).trans hsize
  have hsizes : ϱs ≤ RM[S] ∧ 8 * (S.L : ℝ)^2 ≤ RM[S] ∧
      18 * (S.L : ℝ) ≤ RM[S] ∧ 12 * Real.log S.L / θ ≤ RM[S] := by
    have hx : max ϱs (max (8 * (L : ℝ)^2) (max (18 * (L : ℝ)) (12 * Real.log L / θ))) ≤ RM[S] :=
      (le_max_right _ _).trans hϱ
    simpa only [hSL, max_le_iff] using hx
  obtain ⟨hϱs, hRM, hRMQ, hSep₀⟩ := hsizes
  have hSep : 12 * Real.log S.L ≤ θ * RM[S] := by
    simpa only [mul_comm θ] using (div_le_iff₀ hθ).mp hSep₀
  have hSumm := hSummation S hSL hϱs
  have hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM[S] := by
    have hx := (div_le_iff₀ S.RMS_pos).mp hSumm.1.2
    nlinarith only [hx, show 0 ≤ r * RM[S] from mul_nonneg hr.le S.RMS_pos.le]
  have hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c :=
    hSumm.2 _ (by linarith)
  have hRNat : 2 * S.L ≤ S.R * S.L ^ S.mM :=
    (show 2 * S.L ≤ S.R by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hWdom := retainedFluctuation_wideDom_of_isWide hWide
  have hMargin := retainedFluctuation_margin_of_isWide hWide
  have hJw := retainedFluctuation_current_size_on_blocks J (by omega : 1 ≤ S.R * S.L ^ S.mM) hJ
  have hJblock (i : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      vectorBlockSpacing S x ^ 3 * ‖J i x‖ ≤ γ' := by
    let p : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    have hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1 := mem_blk_bc S x
    simpa only [vectorBlockSpacing, aB, sc_of_mem_blk S p.2 hx, γ'] using hJw p i x hx
  obtain ⟨hPhys, hData, hRow, hCur⟩ := hPairs S hSL ((le_max_left _ _).trans hm)
    ((le_max_left _ _).trans hR) ((le_max_left _ _).trans hϱ) hR' hTor hn ΩD hGrid hWide
    U α₀ hα₀ hU hReg X J α₁ γ' hα₁ hγ' hXlie hX hJlie hJblock (hsize.trans (min_le_left _ _))
  have hmC := ((le_max_left mC mA).trans (le_max_right m₀ (max mC mA))).trans hm
  have hmA := ((le_max_right mC mA).trans (le_max_right m₀ (max mC mA))).trans hm
  have hSmallC := hsizeX.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hSmallA := hsizeX.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨_, _, hV, hW, hGood, hReal⟩ := hChart S hSL hmC hR' hTor hn ΩD hGrid hWide
    U α₀ hα₀ hU hReg X α₁ hα₁ hXlie hX hSmallC
  have hRegD : S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) :=
    fun j hj c s hCube _ => hReg j hj c s hCube (fun _ _ => Set.mem_univ _)
  obtain ⟨hAP, hAC⟩ := hAnalytic S hSL hmA hR' hTor hn ΩD hGrid hWdom U α₀ hα₀ hU hRegD
    X hXlie α₁ hα₁ hX hSmallA J hData.firstUnit hData.firstLayer.1 hData.fullUnit hData.fullLayer.1
  have hαs : 32 * (S.L : ℝ) * α₁ ≤ 1 := by
    rw [hSL]
    rw [mul_comm (32 * (L : ℝ)) α₁]
    apply (le_div_iff₀ (by positivity : 0 < 32 * (L : ℝ))).mp
    refine hαa.trans ?_
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hTrans := retained_landau_vector_transports_at_regular_move hWdom
    (show 3 * (S.L : ℝ) ≤ RM[S] by linarith [Nat.cast_nonneg (α := ℝ) S.L]) U hU X hα₁ hαs hX
  have hBounds := retainedFluctuation_uniform_block_coefficient S L N hSL
    (show 0 ≤ θ / 2 by positivity) hScale hα₁ hαa (by norm_num : 0 ≤ (2 : ℝ))
    hB₀ hBβ hB'₀ hB'β hc hγ' hγa hBfine hCQ hBh hKrow
  let σ := θ / 2
  have hσ : 0 ≤ σ := by dsimp only [σ]; positivity
  have hPointwise := retainedFluctuation_pointwise_at_weighted_pair hG hPhys hPhys.projection hData.units
    hr.le hθ hρr hScale hSep hSum hRM hRMQ hTrans (by norm_num : 1 ≤ (2 : ℝ))
    hB₀ hBβ hB'₀ hB'β (by norm_num : 0 ≤ (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    hWdom hU X hα₁ hαs hX (show V = _ from rfl) J hγ' hV hJlie hJw hBfine hCQ hBh
    hKrow hData.fullUnit hRow hBounds (hData.quadraticInput σ hσ hθρ)
    (fun base ν M hM hν => (hData.layerWeighted σ hσ le_rfl base ν M hM hν).2)
    (hData.relative σ hσ hθρ)
    (fun base f M hM hf => (hData.fineWeighted σ hσ hθρ base f M hM hf).2)
  refine retainedFluctuation_claims_at_pair hG ΩD U X J B₁ (θ / 4) hAP hAC hPointwise
    hV hWdom hW hData.units hn hRNat hGood hData.firstUnit hData.fullUnit hData.fullLayer.1
    fun hJcur hVr => ?_
  obtain ⟨hWR, hQR, h₂, hC₂⟩ := hReal hVr
  have hRealCur := (hCur hJcur).2.2.2.2 hVr
  have hPositive (A : Forms[S]) (hA : A ∈ retainedRealForms hG ΩD) (hA0 : A ≠ 0) :
      0 < (pairForm1 (aC S) (dirichletG1 hG ΩD V J A) A).re := by
    apply hRealCur.2.1 (dirichletG1 hG ΩD V J) _ A hA.1 hA.2 hA0
    exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  exact retainedFluctuation_real_covariance_at_current hG ΩD V J hJcur hVr hV hWdom hW hWR
    hData.units hn hRNat hGood hMargin hQR h₂ hC₂ hPositive hData.firstUnit hData.firstLayer.1
    hData.fullUnit hData.fullLayer.1

end

end CoreLean.WalkLocal
