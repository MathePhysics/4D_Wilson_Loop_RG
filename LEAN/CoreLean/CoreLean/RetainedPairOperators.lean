import CoreLean.RetainedPairOperatorsAssembly
import CoreLean.RetainedPairOperatorsDisc
import CoreLean.RetainedPairOperatorsPropagatorCutoff
import CoreLean.RetainedPairOperatorsProjection
import CoreLean.RetainedPairOperatorsReference
import CoreLean.RetainedAverageWeightedTheorem
import CoreLean.RetainedPairDiscTransport
import CoreLean.RetainedLandauDivergenceCanonical
import CoreLean.RetainedLandauOperatorsLayerWide

/-! The uniform proposition on the operators at a pair. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators WalkBridge
  BlockFormDirichlet BlockHolonomies SmallFieldBlocks SFBounds MultiscaleAverages
  BlockFormDirichlet.LayerBump PairConcrete CompressedInverse Transports
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S T : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

/-- The contraction coefficient from the divergence-form proposition for
the value-only current. -/
private def retainedPairCurrentConstant (S : SeqDom) (L : ℕ) (r B₀ Bβ B'₀ : ℝ) : ℝ :=
  let E := retainedHolderNeighbourConstant S r
  let Bg := retainedGlobalBoundConstant S r B₀
  let Bh := retainedGlobalMixedHolderConstant S r B₀ B'₀
  let Bph := retainedGlobalSourceHolderConstant S r B₀ Bβ
  let LR := 8 * E * (1 + Bg)
  let Θ := E^3 * (1 + Bg) * (1 + LR)
  let Cψ := (1 + 4 * E * Bg) * (5 + 6 * E * Bg * 400 + 6 * Bph * 400)
  Θ * (Bg + Bh) * (30 + 80 * (L : ℝ)^2 * E * Cψ + 2 * 400)

private theorem retainedPair_r1_eq (hL : S.L = T.L) (t : ℝ) :
    S.toContSeq.r1 (1 / 2) t = T.toContSeq.r1 (1 / 2) t := by
  simp only [Summation.ContSeq.r1, show S.toContSeq.L = S.L from rfl,
    show T.toContSeq.L = T.L from rfl, hL]

private theorem retainedPair_c1_eq (hL : S.L = T.L) (a t : ℝ) :
    S.toContSeq.c1 a t = T.toContSeq.c1 a t := by
  simp only [Summation.ContSeq.c1, show S.toContSeq.L = S.L from rfl,
    show T.toContSeq.L = T.L from rfl, hL]

omit [NeZero N] in
private theorem retainedPair_zero_local {ι : Type*} (V : Config N (SequenceAverages.N0 S))
    (r σ : ℝ) : landauLocalHolderNorm V (fun _ => 1) r σ (fun (_ : ι) _ => 0) ≤ 0 := by
  unfold landauLocalHolderNorm
  let : Nonempty (Bp S) := ⟨⟨_, bc_mem_detB S 0⟩⟩
  apply ciSup_le
  intro y
  simp only [Ad, Matrix.zero_mul, sub_zero, norm_zero, mul_zero, one_mul]
  have h₀ {A : Set ℝ} (hA : ∀ t ∈ A, t = 0) : sSup A = 0 := by
    by_cases h : A.Nonempty
    · exact le_antisymm (csSup_le h (fun t ht => (hA t ht).le))
        (by obtain ⟨t, ht⟩ := h; exact (hA t ht).symm.le.trans (le_csSup ⟨0, fun t ht => (hA t ht).le⟩ ht))
    · rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty]
  rw [h₀ (by rintro _ ⟨i, x, h, rfl⟩; rfl), h₀ (by rintro _ ⟨i,x,x',p,h₁,h₂,h₃,h₄,h₅,rfl⟩; rfl)]
  simp

omit [NeZero N] in
private theorem retainedPair_probe_mono {V : Config N (SequenceAverages.N0 S)} {C C' : ℝ}
    (hC : C ≤ C') (h : RetainedPairQuadraticProbe V C) : RetainedPairQuadraticProbe V C' := by
  refine ⟨h.regularity, fun A i x Z c m hm hA => (h.bound A i x Z c m hm hA).trans ?_⟩
  split_ifs
  · have ha := c.ac_pos
    have ha₀ := a0_pos S
    gcongr
  · rfl

private theorem retainedPair_block_budget {CT CS C Bg γb α γ : ℝ}
    (hCT : 0 ≤ CT) (hCS : 0 ≤ CS) (hC : 0 ≤ C) (hBg : 0 ≤ Bg) (hγb : 0 < γb)
    (hα : α ≤ γb / (8 * (CT + 2 * CS * C * Bg + 1)))
    (hγ : γ ≤ γb / (8 * (CT + 2 * CS * C * Bg + 1))) :
    CT * α + CS * (2 * C * Bg * γ) ≤ γb / 4 := by
  let A := 2 * CS * C * Bg
  let Q := CT + A + 1
  let t := γb / (8 * Q)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hQ : 0 < Q := by dsimp only [Q]; linarith only [hCT, hA]
  have ht : 0 ≤ t := div_nonneg hγb.le (by positivity)
  have hJ : CS * (2 * C * Bg * γ) ≤ A * t := calc
    _ = A * γ := by dsimp only [A]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hγ hA
  calc
    _ ≤ (CT + A) * t := (add_le_add (mul_le_mul_of_nonneg_left hα hCT) hJ).trans_eq (add_mul CT A t).symm
    _ ≤ Q * t := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ht
    _ = γb / 8 := by dsimp only [t]; field_simp [hQ.ne']
    _ ≤ γb / 4 := by linarith only [hγb]

set_option linter.constructorNameAsVariable false in
-- The proof term exceeds the constructor-name linter's own recursion limit.
set_option backward.isDefEq.respectTransparency false in
/-- Proposition on the operators at a pair, with one set of bounds for
all sequences of the fixed lattice ratio and the two gauge regimes. -/
theorem retained_pair_operators (T : SeqDom) (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) {c₄ : ℝ} (hc₄ : 0 < c₄) :
    ∃ CQ : ℝ, 3 ≤ CQ ∧ RetainedPairOperatorsTheorem hG T.L c₄ CQ := by
  let L := T.L
  have hL : 3 ≤ L := T.three_le_L
  have hL₁ : 1 ≤ L := by omega
  have hLp : (0 : ℝ) < L := by exact_mod_cast (show 0 < L from by omega)
  let h := hS T
  have hh : 1 ≤ h := by unfold h hS; omega
  obtain ⟨eW, heW, hAverage⟩ := retained_average_weighted hG h hh
  obtain ⟨eQ, CQ₀, heQ, hCQ₀, hQuadratic⟩ := retained_pair_quadratic_probe_of_small_level_data (N := N) h hh
  let e := min eW eQ
  let CQ := max 3 CQ₀
  have he : 0 < e := lt_min heW heQ
  have hCQ : 3 ≤ CQ := le_max_left _ _
  have hCQn : 0 ≤ CQ := by linarith only [hCQ]
  obtain ⟨aL, haL, hLevels⟩ := layerAverageLevelData_of_wide_regular G hGc hconn L hL he
  obtain ⟨aA, haA, hAnalytic⟩ := retained_pair_average_analytic_uniform G hGc L hL
  obtain ⟨aS, haS, hSetup⟩ := retained_landau_divergence_setup_of_wide_regular G hG hGc hconn hL
  obtain ⟨P₀, hP₀⟩ := (retained_propagator_corollary_iff_at hG c₄).1
    (retained_propagator_corollary G hGc hG hconn L hL hc₄)
  let r := P₀.rate
  let B₀ := P₀.coefficient N
  let Bβ := P₀.B_G_holder (1 / 2)
  let B'₀ := P₀.B_G_mixed (1 / 2) 0
  let B'β := P₀.B_G_mixed (1 / 2) (1 / 2)
  have hr : 0 < r := hP₀.2.2.2.2.1
  have hB₀ : 0 ≤ B₀ := P₀.B_sf_pos.le.trans (P₀.B_G_ge.trans (le_max_left _ _))
  obtain ⟨hBsf, hBsf'₀, _, _, _⟩ := hP₀.2.2.2.2.2.2 (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hBβ : 0 ≤ Bβ := hBsf.trans (P₀.B_G_holder_ge _ (by norm_num) (by norm_num))
  have hB'₀ : 0 ≤ B'₀ := hBsf'₀.trans (P₀.B_G_mixed_ge _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  obtain ⟨aD, haD, hDiv⟩ := retained_landau_divergence_with_global_constants hG hGc hconn hL
    (r := r) (β := 1 / 2) (B'β := B'β) (by norm_num) (by norm_num) hr hB₀ hBβ hB'₀
  let a := min (min aL aA) (min aS aD)
  have ha : 0 < a := lt_min (lt_min haL haA) (lt_min haS haD)
  let P : RetainedPropagatorCorollaryParameters L :=
    { P₀ with a_sf := min P₀.a_sf a, a_sf_pos := lt_min P₀.a_sf_pos ha }
  have hSelected : P.cutoff N c₄ ≤ a ∧ RetainedPropagatorCorollaryAt hG c₄ P :=
    retained_propagator_corollary_at_with_cutoff hG hL₁ hc₄ ha P₀ hP₀
  obtain ⟨hCap, hm₁, hm_sf, hCut, hCutCap, _, _, hProp⟩ := hSelected
  obtain ⟨_, _, _, _, hPropHalf⟩ := hProp (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let abar := P.cutoff N c₄
  let cz := retainedPairDiscRadius L abar c₄
  have hcz : 0 < cz := by unfold cz retainedPairDiscRadius; positivity
  let Bg := retainedGlobalBoundConstant T r B₀
  let CK := retainedPairCurrentConstant T L r B₀ Bβ B'₀
  let CP := retainedPairProjectionValueConstant T r B₀
  let CT := Real.sqrt N * retainedPairProjectionLieResponseConstant T r B₀ Bβ B'₀
  have hBg : 0 ≤ Bg := by dsimp only [Bg, retainedGlobalBoundConstant, Summation.ContSeq.c1]; positivity
  have hCK : 0 ≤ CK := by
    dsimp only [CK, retainedPairCurrentConstant, retainedHolderNeighbourConstant, retainedGlobalBoundConstant,
      retainedGlobalMixedHolderConstant, retainedGlobalSourceHolderConstant, Summation.ContSeq.c1]
    positivity
  have hCP : 0 ≤ CP := by
    dsimp only [CP, retainedPairProjectionValueConstant, retainedHolderNeighbourConstant, retainedGlobalBoundConstant,
      Summation.ContSeq.c1]
    positivity
  have hCT : 0 ≤ CT := by
    dsimp only [CT, retainedPairProjectionLieResponseConstant, retainedHolderNeighbourConstant,
      retainedGlobalBoundConstant, retainedGlobalMixedHolderConstant, retainedGlobalSourceHolderConstant,
      Summation.ContSeq.c1]
    positivity
  let E := retainedAverageWeightLoss T r
  have hE : 0 ≤ E := by dsimp only [E, retainedAverageWeightLoss]; positivity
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
    have hSum : 0 < T.toContSeq.c1 (1 / 2) (δ / 2) :=
      zero_lt_one.trans_le (T.toContSeq.one_le_c1 (by norm_num) (by positivity))
    have hκp : 0 < κ := zero_lt_one.trans_le hκ
    exact lt_min (by positivity) (lt_min (by positivity)
      (div_pos (mul_pos hγb hδ) (mul_pos (mul_pos (by norm_num) hκp) hSum)))
  have hθr : θ ≤ r / 16 := min_le_left _ _
  let ϱ := max (8 * (L : ℝ)^2) (max (T.toContSeq.r1 (1 / 2) (θ / 2)) (12 * θ⁻¹ * Real.log L))
  let sc : RetainedPairEstimateConstants T N r CQ θ γb Bg CK CP CT := {}
  have hInv : 0 < sc.BInv := by
    have hSum : 0 < T.toContSeq.c1 (1 / 2) θ :=
      zero_lt_one.trans_le (T.toContSeq.one_le_c1 (by norm_num) hθ)
    have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    exact mul_pos (mul_pos (by norm_num) hSum) (mul_pos (div_pos (by norm_num) hγb) (Real.sqrt_pos.2 hN))
  have hC1 : 0 ≤ sc.C1 := by
    change 0 ≤ CK + (Bg + CP * CT) * (32 * (N : ℝ) * CQ * (4 * E * Bg * sc.BInv)) * E^2
    positivity
  let CS := retainedPairSchurConstant T N r CQ
  let CT₀ := 2 * CS * Bg / cz
  have hCS : 0 ≤ CS := by
    dsimp only [CS, retainedPairSchurConstant, retainedAverageEntryConstant, Summation.ContSeq.c1]
    positivity
  have hCT₀ : 0 ≤ CT₀ := by dsimp only [CT₀]; positivity
  obtain ⟨cw, hcw, hW⟩ := Wf_mem_G_of_scaled_plaquettes h hh G hGc
  obtain ⟨cq, hcq, hQ⟩ := Qseq_mem_lie_of_plaquettes_uniform G hGc hG L hL
  let cb := LayerBump.blockFormPlaquetteThresholdFor hG hGc L hL
  have hcb : 0 < cb := LayerBump.blockFormPlaquetteThresholdFor_pos hG hGc L hL
  let cε := min (cw / (L : ℝ)^2) (min cq (min cb (min (c₄ / (L : ℝ)^2) (1 / (512 * Real.sqrt N)))))
  have hcε : 0 < cε := by
    have : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    dsimp only [cε]
    positivity
  let cα := min (cz / 2) (1 / (32 * L))
  let cγ := min (1 / (2 * (sc.C1 + 1))) (γb / (8 * (CT₀ + 2 * CS * sc.C1 * Bg + 1)))
  let cPair := min (min cε cα) cγ
  have hcPair : 0 < cPair := by dsimp only [cPair, cα, cγ]; positivity
  have hcPε : cPair ≤ cε := (min_le_left _ _).trans (min_le_left _ _)
  have hcPα : cPair ≤ cα := (min_le_left _ _).trans (min_le_right _ _)
  have hcPγ : cPair ≤ cγ := min_le_right _ _
  clear_value cPair
  have hBInvBb : sc.BInv ≤ sc.Bb := le_max_left _ _
  have hBb : 0 < sc.Bb := by
    generalize sc.Bb = x at hBInvBb ⊢
    exact hInv.trans_le hBInvBb
  refine ⟨CQ, hCQ, P, hm₁, hm_sf, ?_⟩
  refine ⟨hCut, hr, cPair, θ, ϱ, ?_⟩
  refine ⟨sc.Bb, κ, γb, CT₀, hcPair, ?_⟩
  refine ⟨hθ, hθr, ?_, hκ, ?_⟩
  · generalize sc.Bb = x at hBb ⊢
    exact hBb
  refine ⟨hγb, hγb₁, rfl, hCT₀, ?_⟩
  refine ⟨?_, ?_⟩
  · exact max_le_max (by nlinarith only [sq_nonneg (L : ℝ)]) le_rfl
  · intro S hSL hR hρ ΩD hWide U hU α₀ hα₀ hReg hMα hRegime εp hεp hεc hPlaq
      X hX α hα hαc hRegX J hJ γ hγ hγc hJsize
    let D := S.ef ⁻¹' ΩD
    let V (z : ℂ) := AverageHolo.moveC U (truncD S D (z • X))
    let RM := ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    have hFine := (retained_landau_wide_domain_conditions ΩD hWide).1
    have hR₁ : 21 * S.L ≤ S.R := by rw [hSL]; exact P.size.R_sf_ge.trans hR
    have hm₂ : 2 ≤ S.mM := P.size.m_sf_two.trans
      (hRegime.elim (fun hw => hm_sf.trans hw.1) (fun ht => ht.1))
    have hn := hn_of_mM S hm₂
    have hhS : hS S = h := by dsimp only [h, hS]; rw [hSL]
    have hL₀ : 0 < (S.L : ℝ) := by rw [hSL]; exact hLp
    have hL' : (1 : ℝ) ≤ S.L := by exact_mod_cast (show 1 ≤ S.L from by have := S.Lpos; omega)
    have hRM₈ : 8 * (S.L : ℝ)^2 ≤ RM := by rw [hSL]; exact (le_max_left _ _).trans hρ
    have hRM₄ : 4 * (S.L : ℝ) ≤ RM :=
      (show 4 * (S.L : ℝ) ≤ 8 * (S.L : ℝ)^2 by nlinarith only [hL']).trans hRM₈
    have hRM : 4 * S.L ≤ S.R * S.L ^ S.mM := by
      exact_mod_cast (show 4 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) from hRM₄)
    have hSepθ : S.toContSeq.r1 (1 / 2) (θ / 2) ≤ RM := by
      rw [retainedPair_r1_eq hSL]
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
    have hαcz : α ≤ cz / 2 := (hαc.trans hcPα).trans (min_le_left _ _)
    have hα32 : 32 * (S.L : ℝ) * α ≤ 1 := by
      rw [hSL, mul_comm]
      apply (le_div_iff₀ (show 0 < 32 * (L : ℝ) by positivity)).mp
      exact (hαc.trans hcPα).trans (min_le_right _ _)
    have hεcap : εp ≤ cε := hεc.trans hcPε
    have hεW : εp * (S.L : ℝ)^2 ≤ cw := by
      rw [hSL]
      exact (le_div_iff₀ (pow_pos hLp _)).mp (hεcap.trans (min_le_left _ _))
    have hεQ : εp ≤ cq := hεcap.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hεb : εp ≤ LayerBump.blockFormPlaquetteThreshold S hG hGc := by
      have hεb' : εp ≤ cb :=
        hεcap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hSize : (⟨S.L, S.three_le_L⟩ : {n : ℕ // 3 ≤ n}) = ⟨L, hL⟩ := Subtype.ext hSL
      have heq := congrArg
        (fun l : {n : ℕ // 3 ≤ n} => LayerBump.blockFormPlaquetteThresholdFor hG hGc l.1 l.2) hSize
      exact hεb'.trans_eq heq.symm
    have hεc₄ : (S.L : ℝ)^2 * εp ≤ c₄ := by
      rw [hSL, mul_comm]
      exact (le_div_iff₀ (pow_pos hLp _)).mp
        (hεcap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
    have hε512 : Real.sqrt N * εp ≤ 1 / 512 := by
      have hp : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
      have hε' : εp ≤ 1 / (512 * Real.sqrt N) := hεcap.trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      rw [mul_comm]
      apply (le_div_iff₀ hp).mp
      exact hε'.trans_eq (by field_simp)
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
        ((hSmallOn z hz).trans (hCap.trans ((min_le_left _ _).trans (min_le_right _ _))))
    have hLevelZ (z : ℂ) (hz : ‖z‖ * α ≤ cz) (c : LBond S) :=
      Classical.choice (hLevels S hSL hR₁ hn hFine U α₀ hα₀ hU hReg (z • X) (hLie z) _
        (mul_nonneg (norm_nonneg z) hα) (regCovFieldOn_scale hRegX z)
        ((hSmallOn z hz).trans (hCap.trans ((min_le_left _ _).trans (min_le_left _ _)))) c)
    have hAvgZ (z : ℂ) (hz : ‖z‖ * α ≤ cz) : RetainedAverageWeighted S hG (V z) r CQ :=
      hAverage S hhS (V z) hn he.le (min_le_left _ _) (hLevelZ z hz) r CQ hr (by linarith only [hCQ]) hRM₄
    have hGlobalZ (z : ℂ) (hz : ‖z‖ * α ≤ cz) :=
      (retained_global_bounds hG (hPropZ z hz).bounds hr hB₀ hLog hSepR).1
    have h0 : ‖(0 : ℂ)‖ * α ≤ cz := by simpa using hcz.le
    have h1 : ‖(1 : ℂ)‖ * α ≤ cz := by
      simpa only [norm_one, one_mul] using (show α ≤ cz by linarith only [hαcz, hcz])
    have hV0 : V 0 = U := by
      funext i x
      simp [V, truncD, AverageHolo.moveC]
    have hV1 : V 1 = AverageHolo.moveC U (truncD S D X) := by simp [V]
    have hSmall1 : (S.L : ℝ)^S.mM * α₀ + α ≤ abar := by simpa using hSmallOn 1 h1
    have hProbe := retainedPair_probe_mono (N := N) (le_max_right 3 CQ₀)
      (hQuadratic S hhS (V 1) hn he.le (min_le_right _ _) (hLevelZ 1 h1))
    have hGood := hSetup S hSL hR₁ hm₂ ΩD hFine U α₀ hα₀ hU hReg X hX α hα hα32 hRegX
      (hSmall1.trans (hCap.trans ((min_le_right _ _).trans (min_le_left _ _))))
    let W := AverageHolo.moveC U (truncD S D X)
    have hProp1 := hPropZ 1 h1
    simp only [one_smul] at hProp1
    have hAn1 := hAnZ 1 h1
    simp only [one_smul] at hAn1
    have hBgS : retainedGlobalBoundConstant S r B₀ = Bg := by
      simp only [Bg, retainedGlobalBoundConstant, hSL, retainedPair_c1_eq hSL]
    have hAverageGreenZ (z : ℂ) (hz : ‖z‖ * α ≤ cz) :
        RetainedAverageGreenBound S r (GsD S hG (fun _ => True) logM (V z) 1 D (aC_ne S)) Bg := by
      rw [← hBgS]
      exact retained_pair_disc_weighted_green hG (by rw [hBgS]; exact hBg) (hGlobalZ z hz)
    have hCSS : retainedPairSchurConstant S N r CQ = CS := by
      simp only [CS, retainedPairSchurConstant, retainedAverageEntryConstant, retainedAverageWeightLoss,
        hSL, retainedPair_c1_eq hSL]
    have hκS : κ = max 1 (Real.sqrt N * retainedAverageEntryConstant (N := N) S r CQ * Bg) := by
      simp only [hκdef, retainedAverageEntryConstant, retainedAverageWeightLoss, hSL]
    have hScaleAnalytic (z₀ : ℂ) : AnalyticAt ℂ (fun z : ℂ => z • X) z₀ :=
      (analyticAt_id : AnalyticAt ℂ (fun z : ℂ => z) z₀).fun_smul analyticAt_const
    have hQline (z₀ : ℂ) (hz : ‖z₀‖ * α ≤ cz) (A : Form1 N (SequenceAverages.N0 S)) :
        AnalyticAt ℂ (fun z => Qseq S (fun _ => True) logM (V z) A) z₀ := by
      exact ((hAnZ z₀ hz).average A).comp (f := fun z : ℂ => z • X) (hScaleAnalytic z₀)
    have hGline (z₀ : ℂ) (hz : ‖z₀‖ * α ≤ cz) (A : Form1 N (SequenceAverages.N0 S)) :
        AnalyticAt ℂ (fun z => GsD S hG (fun _ => True) logM (V z) 1 D (aC_ne S) A) z₀ := by
      exact ((hPropZ z₀ hz).analytic.2.2.2.2 A).comp (f := fun z : ℂ => z • X) (hScaleAnalytic z₀)
    have hZero (hαz : α = 0) : V 1 = V 0 := by
      have hXzero (i x) (hx : x ∈ nearD S D) : X i x = 0 := by
        have hz := hRegX.value 0 i x hx (by simp [S.Ω_zero]) (by simp [S.Ω_zero])
        have hz' : ‖X i x‖ ≤ 0 := by simpa [hαz] using hz
        exact norm_eq_zero.mp (le_antisymm hz' (norm_nonneg _))
      funext i x
      by_cases hx : x ∈ nearD S D <;> simp [V, truncD, hx, hXzero, AverageHolo.moveC]
    have hDiff := retained_pair_schwarz_of_relative hG ΩD V hα hcz hαcz hSepSchur hZero hAvgZ
      hAverageGreenZ hQline hGline
    rw [hCSS, hV0, hV1] at hDiff
    have hUnit₀ : RetainedPropagatorInvertible hG ΩD U := by
      have hUnit : RetainedPropagatorInvertible hG ΩD (V 0) := (hPropZ 0 h0).invertible
      rwa [hV0] at hUnit
    have hWU := hW S hhS (by linarith only [hRM₄, hL₀]) hn U hU εp hεp hεW hPlaq
    have hQU := hQ S hSL hRM hn U hU hεp hεQ hPlaq
    have hPhysical := retained_pair_reference_physical hG hGc hWide U hU hUnit₀
      (hPropZ 0 h0).positive hRM hn (fun y hy x _ => G.unitary _ (hWU y hy x)) hQU hCQ hεp hεb hPlaq
    let F₀ := GsD S hG (fun _ => True) logM U 1 D (aC_ne S)
    let F := GsD S hG (fun _ => True) logM W 1 D (aC_ne S)
    have hAvg₀ : RetainedAverageWeighted S hG U r CQ := by rw [← hV0]; exact hAvgZ 0 h0
    have hGreen₀ : RetainedAverageGreenBound S r F₀ Bg := by
      dsimp only [F₀]
      rw [← hV0]
      exact hAverageGreenZ 0 h0
    have hRef := retained_pair_reference_block_of_physical hG (ΩD := ΩD) U W F₀ F hAvg₀ hGreen₀
      hPhysical.1 hPhysical.2.1 hPhysical.2.2 hCQn hDiff
    have hRef' : RetainedPairReferenceBlock hG ΩD U W F₀ F r κ γb CT₀ α := by
      refine ⟨fun c p => (hRef.decay c p).trans ?_, hRef.real, hRef.symmetric, hRef.coercive, hRef.perturbation⟩
      rw [hκS]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    let Xphys := (aC S)⁻¹ • truncD S D X
    obtain ⟨hPhysReg, hPhysLie, _, hPhysMove⟩ :=
      retained_pair_disc_truncation hG D U hU X hα hFine hRegX hX
    have hGeom := retained_pair_disc_geometry hG U hU Xphys hPhysLie hα hεp hPhysReg hMα hPlaq
      hε512 hεc₄ hRM 1 (by simpa only [hSL] using h1)
    have hWplaq (j : ℕ) (hj : j ≤ S.k) : LatticePaths.PlaqBound W (S.toDomSeq.Ω j)
        ((1 / 4 : ℝ) * (a0 S / sp S.L S.k j)^2) := by
      have h := (hGeom.plaquettes j hj).2
      rw [hPhysMove 1] at h
      simpa only [one_smul] using h
    have hRegA : RegA S.toDomSeq (truncD S D X) α := by
      have h := regCovField_truncD G hU hα hFine hRegX
      intro j _ i x hx hx'
      apply (le_div_iff₀ (pow_pos hL₀ _)).mpr
      rw [mul_comm]
      exact h.value j i x trivial (S.mem_toDomSeq_Ω.1 hx) (S.mem_toDomSeq_Ω.1 hx')
    have hProjection := retained_pair_projection_bounds_at_chart hG ΩD U X J hU hα32
      hr hB₀ hBβ hB'₀ hLog hSepR hRM₈ hRegA hGood.2.1 hGood.2.2.1 hProp1.bounds
      hProp1.invertible.1 hProp1.invertible.2.1 hProp1.invertible.2.2
    have hCPS : retainedPairProjectionValueConstant S r B₀ = CP := by
      simp only [CP, retainedPairProjectionValueConstant, retainedGlobalBoundConstant,
        retainedHolderNeighbourConstant, retainedPair_c1_eq hSL, hSL]
    have hCTS : Real.sqrt N * retainedPairProjectionLieResponseConstant S r B₀ Bβ B'₀ = CT := by
      simp only [CT, retainedPairProjectionLieResponseConstant, retainedGlobalBoundConstant,
        retainedGlobalMixedHolderConstant, retainedGlobalSourceHolderConstant, retainedHolderNeighbourConstant,
        retainedPair_c1_eq hSL, hSL]
    rw [hCPS, hCTS] at hProjection
    have hSL' : S.L = L := hSL
    have hRMDiv : max (S.toContSeq.r1 (1 / 2) (r / 2))
        (max (32 * r⁻¹ * Real.log L) ((L : ℝ)^2)) ≤ RM := by
      refine max_le hSepR (max_le ?_ ?_)
      · rw [← hSL']
        exact (le_of_eq (by rw [div_eq_mul_inv]; ring)).trans hLog
      · rw [← hSL']
        exact (show (S.L : ℝ)^2 ≤ 8 * (S.L : ℝ)^2 by nlinarith only [sq_nonneg (S.L : ℝ)]).trans hRM₈
    have hJmove : landauDivergenceCurrent W 0 0 J = J := by
      funext i x
      simp [landauDivergenceCurrent, Ds2, D0, Dfw, Dbw, Ad]
    have hCKS : retainedPairCurrentConstant S L r B₀ Bβ B'₀ = CK := by
      simp only [CK, retainedPairCurrentConstant, retainedHolderNeighbourConstant, retainedGlobalBoundConstant,
        retainedGlobalMixedHolderConstant, retainedGlobalSourceHolderConstant, retainedPair_c1_eq hSL, hSL]
    have hDivergence : ∀ (w : Bp S → ℝ), landauWeightOfRate (r / 8) w →
        ∀ A : Form1 N (SequenceAverages.N0 S), piF1 hG D A = A →
        landauFieldNorm W w (F (dirichletDeltaPi S hG
          ⟨fun _ => True, logM, W, landauDivergenceCurrent W 0 0 J, 1, D⟩ A)) ≤
          retainedPairCurrentConstant S L r B₀ Bβ B'₀ * γ * landauFieldNorm W w A :=
      (hDiv S hSL hR₁ hm₂ hRMDiv ΩD hFine U α₀ hα₀ hU hReg
        X hX α hα (by simpa only [hSL'] using hα32) hRegX
        (hSmall1.trans (hCap.trans ((min_le_right _ _).trans (min_le_right _ _))))
        hProp1 hWplaq 0 0 J γ hγ
        (by simp) (fun _ _ _ => (GaugeGroup.lieCSubmodule hG).zero_mem)
        (fun _ => (GaugeGroup.lieCSubmodule hG).zero_mem) hJ
        ((retainedPair_zero_local (ι := Fin 4 × Fin 4) W _ _).trans hγ)
        ((retainedPair_zero_local (ι := Unit) W _ _).trans hγ) hJsize).1
    have hFirst (w : Bp S → ℝ) (hw : landauWeightOfRate (r / 8) w)
        (A : Form1 N (SequenceAverages.N0 S)) (hA : piF1 hG D A = A) :
        landauFieldNorm W w (F (dirichletDeltaPi S hG ⟨fun _ => True, logM, W, J, 1, D⟩ A)) ≤
          CK * γ * landauFieldNorm W w A := by
      rw [hJmove, hCKS] at hDivergence
      exact hDivergence w hw A hA
    have hGlobal1 : RetainedGlobalGreenClaims hG ΩD W r Bg := by
      have h : RetainedGlobalGreenClaims hG ΩD (V 1) r (retainedGlobalBoundConstant S r B₀) := hGlobalZ 1 h1
      rw [hV1, hBgS] at h
      exact h
    let scS : RetainedPairEstimateConstants S N r CQ θ γb Bg CK CP CT := {}
    have hEYS : retainedAverageWeightLoss S r = E := by simp only [E, retainedAverageWeightLoss, hSL]
    have hInvS : scS.BInv = sc.BInv := by
      change 4 * S.toContSeq.c1 (1 / 2) θ * _ = 4 * T.toContSeq.c1 (1 / 2) θ * _
      rw [retainedPair_c1_eq hSL]
    have hCmS : scS.Cm = sc.Cm := by
      change 4 * retainedAverageWeightLoss S r * Bg * scS.BInv = 4 * E * Bg * sc.BInv
      rw [hEYS, hInvS]
    have hCDS : scS.CD = sc.CD := by change 32 * (N : ℝ) * CQ * scS.Cm = _; rw [hCmS]
    have hC1S : scS.C1 = sc.C1 := by
      change CK + (Bg + CP * CT) * scS.CD * retainedAverageWeightLoss S r ^ 2 = _
      rw [hEYS, hCDS]
    have hCHS : scS.CH = sc.CH := by
      change 32 * (N : ℝ) * CQ * retainedAverageWeightLoss S r * scS.BInv * Bg = _
      rw [hEYS, hInvS]
    have hBbS : scS.Bb = sc.Bb := by
      change max scS.BInv (max scS.CH (max (2 * scS.Cm) (max scS.CD (2 * scS.C1 * Bg)))) = _
      rw [hInvS, hCHS, hCmS, hCDS, hC1S]
    have hθS : θ ≤ min (r / 16) (min (δ / 2) (γb * δ / (24 * κ * S.toContSeq.c1 (1 / 2) (δ / 2)))) := by
      rw [retainedPair_c1_eq hSL]
    have hγcap : γ ≤ cγ := hγc.trans hcPγ
    have hαcap : α ≤ cγ := hαc.trans hcPγ
    have hSmallγ : scS.C1 * γ ≤ 1 / 2 := by
      rw [hC1S]
      have hcγ₁ : cγ ≤ 1 / (2 * (sc.C1 + 1)) := min_le_left _ _
      have h1 := hγcap.trans hcγ₁
      have hC1' := hC1
      generalize sc.C1 = x at h1 hC1' ⊢
      have hpos : 0 < 2 * (x + 1) := by linarith only [hC1']
      have hs := (le_div_iff₀ hpos).mp h1
      nlinarith only [hs, hγ]
    have hBlockSmall : CT₀ * α + retainedPairSchurConstant S N r CQ * (2 * scS.C1 * Bg * γ) ≤ γb / 4 := by
      rw [hCSS, hC1S]
      exact retainedPair_block_budget hCT₀ hCS hC1 hBg hγb
        (hαcap.trans (min_le_right _ _)) (hγcap.trans (min_le_right _ _))
    have hAvg₁ : RetainedAverageWeighted S hG W r CQ := by
      have h := hAvgZ 1 h1
      rw [hV1] at h
      exact h
    have hProbe₁ : RetainedPairQuadraticProbe W CQ := by
      rw [hV1] at hProbe
      exact hProbe
    have hResult : RetainedPairOperatorsAt hG ΩD U X J r Bg θ scS.Bb κ γb CT₀ α γ :=
      retained_pair_operators_of_bounds hG ΩD U X J
        (δ₀ := r) (Bg := Bg) (θ := θ) (κ := κ) (γb := γb) (CT₀ := CT₀)
        (α₁ := α) (γ := γ) (CQ := CQ) (CK := CK) (CP := CP) (CT := CT)
        hr hBg hθ hκ hγb hγb₁ hCQn hCK hCP hCT hγ hRM hSepθ hJsize hθS hSmallγ hBlockSmall
        hProp1.invertible hProp1.analytic hAn1 hAvg₁ hProbe₁ hRef' hFirst
        (retained_pair_green_field_norm hG hGlobal1) hProjection.value hProjection.response
    change RetainedPairOperatorsAt hG ΩD U X J r (retainedGlobalBoundConstant S r B₀) θ sc.Bb κ γb CT₀ α γ
    rw [hBgS, ← hBbS]
    exact hResult

/-- The uniform pair-operator proposition for a fixed lattice ratio,
without a choice of sequence among its hypotheses. -/
theorem retained_pair_operators_uniform (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ))
    (L : ℕ) (hOdd : Odd L) (hL : 3 ≤ L) {c₄ : ℝ} (hc₄ : 0 < c₄) :
    ∃ CQ : ℝ, 3 ≤ CQ ∧ RetainedPairOperatorsTheorem hG L c₄ CQ := by
  let T₀ : SeqDom := {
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
    Ω_zero := by simp
    Ω_succ := by intro j; simp
    Ω_top := by intro j hj; simp [show j ≠ 0 by omega]
    cubes := by intro j hj hk; omega
    sep := by intro j hj hk; omega }
  exact retained_pair_operators T₀ G hGc hG hconn hc₄

end

end CoreLean.WalkLocal
