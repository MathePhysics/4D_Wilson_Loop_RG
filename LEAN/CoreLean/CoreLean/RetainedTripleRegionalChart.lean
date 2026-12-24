module

public import CoreLean.RetainedTripleFixedPointStatement
public import CoreLean.RetainedDivergenceFixedRemainderChart
public import CoreLean.RetainedDivergenceFixedRadii
public import CoreLean.RetainedLandauDivergenceSetup

@[expose] public section

/-! The regional chart needed by the functions of a supported triple. -/

namespace CoreLean.WalkLocal

open Lattices LatticePaths SeqDom SequenceIndex SequenceAverages SequenceOperators
  PairConcrete SmallFieldBlocks SFBounds BlockFormDirichlet
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "RM" => ((S.R * S.L^S.mM : ℕ) : ℝ)
local notation "t[" A "]" => ((S.L : ℝ) * landauValueNorm (fun _ => 1) (-1) A)

theorem retainedTriple_pair_geometry_size (P : RetainedPropagatorCorollaryParameters S.L)
    (ΩD : Set Torus) (U : Cfg) {θb ϱ : ℝ} (h : RetainedPairSettingGeometry G ΩD U P θb ϱ) :
    2 ≤ S.mM ∧ 21 * S.L ≤ S.R ∧ 8 * S.L^2 ≤ S.R * S.L^S.mM := by
  obtain ⟨_,hR,_,_,hCases⟩ := h
  have hR' := P.size.R_sf_ge.trans hR
  have hL₃ := S.three_le_L
  have hL : 1 < (S.L : ℝ) := by exact_mod_cast (show 1 < S.L from by omega)
  have hm (m m' : ℕ) (hpow : (S.L : ℝ)^m ≤ (S.L : ℝ)^m') : m ≤ m' :=
    (pow_le_pow_iff_right₀ hL).mp hpow
  have h₀ : P.size.m_sf ≤ P.size.m₀ := hm _ _ (P.size.M₀star_ge.trans P.size.m₀_least.1)
  have hLr : 1 ≤ (S.L : ℝ) * (S.L : ℝ)^P.size.r₀ :=
    one_le_mul_of_one_le_of_one_le hL.le (one_le_pow₀ hL.le)
  have h₁ : P.size.m₀ ≤ P.size.m₁ := hm _ _
    ((le_mul_of_one_le_left (by positivity) hLr).trans ((le_max_right _ _).trans P.size.m₁_least.1))
  have hM : 2 ≤ S.mM := P.size.m_sf_two.trans
    (hCases.elim (fun H => h₀.trans (h₁.trans H.1)) And.left)
  exact ⟨hM,hR',Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right S.Lpos hM)⟩

private theorem triple_walk_cutoff_le (P : RetainedPropagatorCorollaryParameters S.L) {c : ℝ} (hc : 0 ≤ c) :
    P.cutoff N c ≤ c := by
  have hN : 1 ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    exact_mod_cast (show 1 ≤ N from NeZero.pos N)
  have hL : 1 ≤ (S.L : ℝ) := by exact_mod_cast (show 1 ≤ S.L from S.Lpos)
  have hD : 1 ≤ Real.sqrt N * (S.L : ℝ)^2 := one_le_mul_of_one_le_of_one_le hN (one_le_pow₀ hL)
  have hQ : 1 ≤ 40 * (S.L : ℝ)^3 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hL)
  unfold RetainedPropagatorCorollaryParameters.cutoff retainedWalkThreshold
  refine (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
  exact (div_le_self (div_nonneg hc (by positivity)) hQ).trans (div_le_self hc hD)

/-- The rate in the proposition gives a summation constant depending
only on the block size and that rate. -/
theorem retainedTriple_regional_block_sum {θ : ℝ} (hθ : 0 < θ)
    (hSep : S.toContSeq.r1 (1/2) θ ≤ RM) (c : Bp S) :
    (∑ y : Bp S, Real.exp (-((θ/2)*dB S y c))) ≤
      2^21 * (S.L : ℝ)^8 * Real.exp θ * (θ/2)⁻¹^4 := by
  have hEq : S.toContSeq.r1 1 (θ/2) = S.toContSeq.r1 (1/2) θ := by
    unfold Summation.ContSeq.r1
    rw [show 1*(θ/2) = (1/2)*θ by ring]
  have h := sum_dB_le S (show 0 < θ/2 by positivity) (hEq.trans_le hSep) c
  have hC : S.toContSeq.c1 1 (θ/2) = 2^21 * (S.L : ℝ)^8 * Real.exp θ * (θ/2)⁻¹^4 := by
    simp only [Summation.ContSeq.c1,show S.toContSeq.L = S.L from rfl,one_mul]
    rw [show 2 * (θ/2) = θ by ring]
  rw [← hC]
  refine (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)).trans h
  rw [show dB S y c = dB S c y from S.dF_comm y.val c.val]

/-- Uniform regional data for the canonical source and linearising
chart of an arbitrary physical triple. -/
structure RetainedTripleRegionalChart (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (X : Forms)
    (δ ε r η C₂ C₃ C_Q C_K e : ℝ) : Prop where
  rm : 8 * (S.L : ℝ)^2 ≤ RM
  rmL : S.L ≤ S.R * S.L^S.mM
  localSmall : (S.L : ℝ)^2 * e ≤ (48 * Real.sqrt N)⁻¹
  complexified : ∀ i x,
    (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) i x ∈ G.complexified
  transports : ∀ y : Bp S, VectorBlockTransports S (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) y 2
  bond : let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
    ∀ i x (Z : Mat), ‖Ad (V i x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V i x)⁻¹ Z‖ ≤ 2 * ‖Z‖
  curvature : let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
    ∀ j ≤ S.k, PlaqBound V (S.toDomSeq.Ω j ∩ nearD S (S.ef ⁻¹' ΩD)) (e * (a0 S / sp S.L S.k j)^2)
  row : ConstraintRemainderRowBounds (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) ε C₂ C₃ C_Q C_K
  remainder : RetainedConstraintRemainderAt ΩD (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X))
    δ r η C₂ C₃ C_Q C_K
  remainderLie : ∀ A : Forms, (∀ i x, A i x ∈ G.lieC) → t[A] ≤ r →
    ∀ c, retainedConstraintRemainder ΩD (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) A c ∈ G.lieC
  remainderJoint : ∀ A : Forms, t[A] ≤ r → AnalyticAt ℂ (fun p : Forms × Forms =>
    retainedConstraintRemainder ΩD (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) p.1)) p.2) (X,A)
  quadraticJoint : ∀ A B : Forms, AnalyticAt ℂ (fun p =>
    retainedConstraintQuadratic ΩD (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) p)) A B) X

/-- Choose the regional chart before selecting the pair, its current,
or the operator triple. -/
theorem retained_triple_regional_uniform (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) {θ : ℝ}
    (hθ : 0 < θ) :
    ∃ cPair cAvg c₆ ε r η C₂ C₃ C_Q C_K : ℝ, 0 < cPair ∧ 0 < cAvg ∧ 0 < c₆ ∧ 0 < ε ∧
      0 < r ∧ 0 < η ∧ η ≤ ε ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 ≤ C_Q ∧ 0 ≤ C_K ∧ c₆ ≤ 1/512 ∧
      ∀ S : SeqDom, S.L = L →
      ∀ (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
        (X : Form1 N (SequenceAverages.N0 S)) (P : RetainedPropagatorCorollaryParameters S.L) (θb ϱ α₀ α₁ εp : ℝ),
      RetainedTriplePairBackground (G := G) ΩD U X P cPair cAvg c₆ θb ϱ α₀ α₁ εp →
      RetainedTripleRegionalChart hG ΩD U X (8*θ) ε r η C₂ C₃ C_Q C_K (c₆/(S.L : ℝ)^2) := by
  obtain ⟨aR,ε,η,C₂,C₃,C_Q,C_K,haR,hε,hη,hηε,hC₂,hC₃,hCQ,hCK,hRow⟩ :=
    retained_constraint_remainder_of_wide_row_chart G hGc hconn L hL
  obtain ⟨aV,haV,hSetup⟩ := retained_landau_divergence_setup_of_wide_regular G hG hGc hconn hL
  obtain ⟨aL,rL,haL,hrL,hLie⟩ := retainedConstraintRemainder_lie_of_wide_regular G hGc hG hconn L hL
  obtain ⟨aA,rA,haA,hrA,hAnalytic⟩ := retained_constraint_remainder_joint_chart G hGc hconn L hL
  obtain ⟨aQ,haQ,hQuadratic⟩ := C2_background_analyticAt_of_wide_regular G hGc L hL
  let a := min aR (min aV (min aL (min aA aQ)))
  let r := min ε (min rL rA)
  let c := min (a/2) (1/32)
  let c₆ := min (1/512) ((48 * Real.sqrt N)⁻¹)
  have ha : 0 < a := lt_min haR (lt_min haV (lt_min haL (lt_min haA haQ)))
  have hr : 0 < r := lt_min hε (lt_min hrL hrA)
  have hc : 0 < c := lt_min (by positivity) (by norm_num)
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hc₆ : 0 < c₆ := lt_min (by norm_num) (by positivity)
  refine ⟨c,c,c₆,ε,r,η,C₂,C₃,C_Q,C_K,hc,hc,hc₆,hε,hr,hη,hηε,hC₂,hC₃,hCQ,hCK,min_le_left _ _,?_⟩
  intro S hSL ΩD U X P θb ϱ α₀ α₁ εp h
  let e := c₆/(S.L : ℝ)^2
  let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
  obtain ⟨hGeo,hU,hReg,hα₀,hα₀cap,hP,hα₁,hX,hCov,hεp,_,hα₁cap,_,hScale,hMove⟩ := h
  obtain ⟨hM,hR,hRM⟩ := retainedTriple_pair_geometry_size P ΩD U hGeo
  have hWide := hGeo.1
  have hWide' := retainedFluctuation_wideDom_of_isWide hWide
  have hL₁ : 1 ≤ (S.L : ℝ) := by exact_mod_cast (show 1 ≤ S.L from S.Lpos)
  have hLs : 1 ≤ (S.L : ℝ)^2 := one_le_pow₀ hL₁
  have hA : (S.L : ℝ)^S.mM * α₀ + α₁ ≤ a := by
    have hα : P.cutoff N c / 2 ≤ c/2 :=
      div_le_div_of_nonneg_right (triple_walk_cutoff_le (N := N) P hc.le) (by norm_num)
    have hc' : c ≤ a/2 := min_le_left _ _
    have hα' : (S.L : ℝ)^S.mM * α₀ ≤ c/2 := hα₀cap.trans hα
    exact (add_le_add hα' hα₁cap).trans (by linarith only [hc',ha])
  have hSmall : 32 * (S.L : ℝ) * α₁ ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_left hScale (by norm_num : (0 : ℝ) ≤ 32),show c ≤ 1/32 from min_le_right _ _]
  obtain ⟨hRM',hV,hTrans,_⟩ := hSetup S hSL hR hM ΩD hWide' U α₀ hα₀ hU hReg X hX α₁ hα₁ hSmall hCov
    (hA.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hRM₄ : 4 * S.L^2 ≤ S.R * S.L^S.mM := (Nat.mul_le_mul_right (S.L^2) (by norm_num)).trans hRM
  have hRML : S.L ≤ S.R * S.L^S.mM := by
    exact (Nat.le_self_pow (by norm_num) S.L).trans ((Nat.le_mul_of_pos_left _ (by norm_num : 0 < (4 : ℕ))).trans hRM₄)
  have hRM₂ : 2 * (S.L : ℝ) ≤ ((S.R * S.L^S.mM : ℕ) : ℝ) := by nlinarith only [hRM',hL₁]
  have he : e ≤ 1/512 := (div_le_self hc₆.le hLs).trans (min_le_left _ _)
  obtain ⟨hBond,hP'⟩ := retainedDivergence_fixed_local_data hG ΩD U X hU hα₁ hεp
    hWide' hRML hSmall hMove he hX hCov hP
  obtain ⟨hRemainder,hRows⟩ := hRow S hSL hM hR hRM₄ ΩD hWide U α₀ hα₀ hU hReg X α₁ (8*θ)
    hα₁ (by positivity) hX hCov (hA.trans (min_le_left _ _))
  have he' : (S.L : ℝ)^2 * e ≤ (48 * Real.sqrt N)⁻¹ := by
    dsimp only [e]
    rw [mul_div_cancel₀ _ (by positivity : ((S.L : ℝ)^2) ≠ 0)]
    exact min_le_right _ _
  refine ⟨hRM',hRML,he',hV,hTrans,hBond,hP',hRows,
    retainedConstraintRemainder_shrink hr (min_le_left _ _) hC₃ hRemainder,?_,?_,?_⟩
  · intro A hAL hAT
    exact hLie S hSL hM hR hRM₂ ΩD hWide U α₀ hα₀ hU hReg X α₁ hα₁ hX hCov
      (hA.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) A hAL
      (hAT.trans ((min_le_right _ _).trans (min_le_left _ _)))
  · intro A hAT
    exact hAnalytic S hSL hM hR hRM₂ ΩD hWide U α₀ hα₀ hU hReg X α₁ hα₁ hX hCov
      (hA.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))) A
      (hAT.trans ((min_le_right _ _).trans (min_le_right _ _)))
  · intro A B
    have hN := CoreLean.SFBounds.hn_of_mM S hM
    apply analyticAt_pi_iff.2
    intro b
    exact hQuadratic S hSL hR hN hWide' U α₀ hα₀ hU hReg X α₁ hα₁ hCov
      (hA.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))) A B b.val

end

end CoreLean.WalkLocal
