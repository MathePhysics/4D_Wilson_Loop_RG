module

public import CoreLean.RetainedBackgroundTripleSolution
public import CoreLean.RetainedCriticalReference
public import CoreLean.RetainedDivergenceFixedPoints
public import CoreLean.RetainedNearbyCriticalUniform

@[expose] public section

/-! The uniform triple constants at the actual reference current. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal
  PairConcrete SFBounds LatticePaths LatticeKappa BlockHolonomies
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Ω[" S "]" => (Set.univ : Set (Tor (ellT (SeqDom.L S) (SeqDom.mT S))))

omit [NeZero N] in
private theorem background_parameter_cast {L L' : ℕ} (e : L = L')
    (P : RetainedPropagatorCorollaryParameters L) (a : ℝ) :
    (e ▸ P).size.m₁ = P.size.m₁ ∧ (e ▸ P).size.R_sf = P.size.R_sf ∧
      (e ▸ P).cutoff N a = P.cutoff N a ∧ (e ▸ P).rate = P.rate := by
  cases e
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- The physical triple and its fixed points with common constants
chosen before the domain and field. -/
theorem retained_background_uniform_triple (T : SeqDom) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ (mMin RMin : ℕ) (ϱ c B θ c₄ κ κ' aTr C₇ : ℝ),
      2 ≤ mMin ∧ 0 < ϱ ∧ 0 < c ∧ 1 ≤ B ∧ 0 < θ ∧ 0 < c₄ ∧ 0 < κ ∧ 0 < κ' ∧
      0 < aTr ∧ 1 ≤ C₇ ∧ 4 * aTr ≤ retainedLinearisingRadius T.L c₄ κ κ' B ∧
    ∀ (S : SeqDom), S.L = T.L → mMin ≤ S.mM → RMin ≤ S.R →
      ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → RegularField S hG U α →
      S.toDomSeq.RegWide G S.mM U α Set.univ true → (S.L : ℝ)^S.mM * α ≤ c →
      RetainedTripleOperatorBounds hG Ω[S] U
        (retainedBackgroundTripleOperators hG Ω[S] U (current (aC S) hG U)) β B θ ∧
      ((S.L : ℝ)^3 * α ≤ 1 / C₇) ∧ RetainedBackgroundTripleFixedAt hG U β B θ ((S.L : ℝ)^3 * α) c₄ κ κ' aTr C₇ := by
  let L := T.L
  have hL : 3 ≤ L := T.three_le_L
  have hLpos : (0 : ℝ) < L := by exact_mod_cast T.Lpos
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  let cAvg : ℝ := 1
  let c₆ := min (1 / 512 : ℝ) ((48 * Real.sqrt N)⁻¹)
  let cS := retainedVectorSchauderGaugeCutoff N
  have hcAvg : 0 < cAvg := zero_lt_one
  have hc₆ : 0 < c₆ := by unfold c₆; positivity
  have hcS : 0 < cS := by unfold cS retainedVectorSchauderGaugeCutoff; positivity
  obtain ⟨P,cPair,θb,ϱb,hcPair,hθb,hRate,hθRate,hOps⟩ :=
    retained_divergence_fixed_points_with_operators G hGc hG hconn T hcAvg hc₆.le
      (min_le_left _ _) (min_le_right _ _) le_rfl
  obtain ⟨cDiv,Bd,_,_,_,_,_,_,_,hcDiv,_,hBd,_,_,_,_,_,_,_,_,hPair⟩ := hOps β hβ hβ₁
  let θ := θb / 2
  have hθ : 0 < θ := half_pos hθb
  let B := max 1 ((2 + (252 * (N : ℝ) * Real.sqrt N * Real.sqrt N * (L : ℝ)^3 * (1/2)) *
    Real.exp (θ * (4 + 3 * (L : ℝ)))) * Bd)
  have hB : 1 ≤ B := le_max_left _ _
  obtain ⟨cPair',cAvg',c₆',c₄,κ,κ',aTr,C₇,hcPair',hcAvg',hc₆',hc₄,hκ,hκ',haTr,hC₇,hRad,hTriple⟩ :=
    retained_background_triple_fixed_points hG hGc hconn L hL hθ hB (β := β)
  let cut₀ := retainedRegularSettingCutoff (S := T) P N cPair cAvg c₆ cS
  let cut₁ := retainedRegularSettingCutoff (S := T) P N cPair' cAvg' c₆' cS
  have hc₀ := (retained_propagator_corollary_cutoff_bounds (N := N) (Nat.succ_le_of_lt T.Lpos) P hcAvg).1
  have hc₁ := (retained_propagator_corollary_cutoff_bounds (N := N) (Nat.succ_le_of_lt T.Lpos) P hcAvg').1
  have hcut₀ : 0 < cut₀ := by unfold cut₀ retainedRegularSettingCutoff; positivity
  have hcut₁ : 0 < cut₁ := by unfold cut₁ retainedRegularSettingCutoff; positivity
  let K := (L : ℝ)^3
  let D := 30 * (N : ℝ) * K
  let ϱ := max ϱb (max (4 * (L : ℝ)^2) (T.toContSeq.r1 (1 / 2) θ))
  let c := min (1 / (2 * Real.sqrt N))
    (min (cDiv / K) (min (1 / (C₇*K)) (min (cut₀ / D) (cut₁ / D))))
  have hc : 0 < c := by
    have hC := zero_lt_one.trans_le hC₇
    unfold c K D
    positivity
  have hϱ : 0 < ϱ := (by positivity : 0 < 4 * (L : ℝ)^2).trans_le
    ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨max 2 P.size.m₁,P.size.R_sf,ϱ,c,B,θ,c₄,κ,κ',aTr,C₇,le_max_left _ _,hϱ,hc,hB,hθ,hc₄,hκ,hκ',haTr,hC₇,hRad,?_⟩
  intro S hSL hm hRS hSep hWalk U α hα hReg hWide hSmall
  have hSᵣ : (S.L : ℝ) = L := by exact_mod_cast hSL
  let M := (S.L : ℝ)^S.mM
  have hM : 1 ≤ M := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hαc : α ≤ c := (le_mul_of_one_le_left hα hM).trans hSmall
  have hCuts : c ≤ cDiv / K ∧ c ≤ 1 / (C₇ * K) ∧ c ≤ cut₀ / D ∧ c ≤ cut₁ / D := by
    have h := le_refl c
    simp only [c, le_min_iff] at h
    exact h.2
  have hR1 : S.toContSeq.r1 (1 / 2) θ ≤ T.toContSeq.r1 (1 / 2) θ := by
    simp only [Summation.ContSeq.r1, show S.toContSeq.L = S.L from rfl,
      show T.toContSeq.L = T.L from rfl, hSL]
    exact le_rfl
  let RM := ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  have hS4 : 4 * (S.L : ℝ)^2 ≤ RM := by
    rw [hSᵣ]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans hSep
  have hRM : 4 * S.L ≤ S.R * S.L ^ S.mM := by
    have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have h : 4 * (S.L : ℝ) ≤ RM := (by nlinarith only [hL₁] : 4*(S.L : ℝ) ≤ 4*(S.L : ℝ)^2).trans hS4
    unfold RM at h
    exact_mod_cast h
  have hSep' : max ϱb (max (4 * (S.L : ℝ)^2) (S.toContSeq.r1 (1 / 2) θ)) ≤ RM :=
    max_le ((le_max_left _ _).trans hSep) (max_le hS4 (hR1.trans ((le_max_right _ _).trans ((le_max_right _ _).trans hSep))))
  have hT : 16 ≤ ellT S.L S.mT := by
    have hp : 1 ≤ S.L ^ S.mM := Nat.one_le_of_lt (pow_pos S.Lpos _)
    have hi : 8 ≤ S.L ^ S.mT := by omega
    unfold ellT
    exact_mod_cast Nat.mul_le_mul_left 2 hi
  let P' : RetainedPropagatorCorollaryParameters S.L := hSL.symm ▸ P
  obtain ⟨hm',hR',hc',hRateP⟩ := background_parameter_cast (N := N) hSL.symm P cAvg
  have hc'' := (background_parameter_cast (N := N) hSL.symm P cAvg').2.2.1
  have hD : D * (M * α) = 30 * (N : ℝ) * (S.L : ℝ)^3 * (S.L : ℝ)^S.mM * α := by
    rw [hSᵣ]
    unfold D K M
    rw [hSᵣ]
    ring
  have hBudget (cCut : ℝ) (hCut : c ≤ cCut / D) :
      30 * (N : ℝ) * (S.L : ℝ)^3 * (S.L : ℝ)^S.mM * α ≤ cCut := by
    rw [← hD, mul_comm]
    exact (le_div_iff₀ (by unfold D K; positivity)).1 (hSmall.trans hCut)
  have hB₀ : 30 * (N : ℝ) * (S.L : ℝ)^3 * (S.L : ℝ)^S.mM * α ≤
      retainedRegularSettingCutoff P' N cPair cAvg c₆ cS := by
    unfold retainedRegularSettingCutoff
    rw [hc',hSᵣ]
    simpa only [hSᵣ, cut₀, retainedRegularSettingCutoff] using hBudget cut₀ hCuts.2.2.1
  have hB₁ : 30 * (N : ℝ) * (S.L : ℝ)^3 * (S.L : ℝ)^S.mM * α ≤
      retainedRegularSettingCutoff P' N cPair' cAvg' c₆' cS := by
    unfold retainedRegularSettingCutoff
    rw [hc'',hSᵣ]
    simpa only [hSᵣ, cut₁, retainedRegularSettingCutoff] using hBudget cut₁ hCuts.2.2.2
  have hmP := hm'.trans_le ((le_max_right _ _).trans hm)
  have hRP := hR'.trans_le hRS
  have hSet₀ := retained_critical_reference_pair_setting hG hGc hconn P' cPair cAvg c₆ cS θb ϱb hcAvg
    U α hα hReg hWide hRP hmP hSep' hT hB₀
  have hSet₁ := retained_critical_reference_pair_setting hG hGc hconn P' cPair' cAvg' c₆' cS θb ϱb hcAvg'
    U α hα hReg hWide hRP hmP hSep' hT hB₁
  let J := current (aC S) hG U
  let γ := (S.L : ℝ)^3 * α
  have hγ : 0 ≤ γ := by unfold γ; positivity
  have hγEq : γ = K * α := by unfold γ K; rw [hSᵣ]
  have hγDiv : γ ≤ cDiv := by
    rw [hγEq, mul_comm]
    exact (le_div_iff₀ (by unfold K; positivity)).1 (hαc.trans hCuts.1)
  have hγTr : γ ≤ 1 / C₇ := by
    rw [hγEq, mul_comm, ← le_div_iff₀ (show 0 < K from by unfold K; positivity), div_div]
    exact hαc.trans hCuts.2.1
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hJLie := current_mem (aC S) hG (fun i x => hComplex (hReg.1 i x))
  have hJNorm := retained_critical_reference_current_norm hG U hReg hRM
  have hWitness : RetainedPairDivergenceWitness G
      (AverageHolo.moveC U (truncD S (S.ef ⁻¹' Ω[S]) 0))
      (landauDivergenceCurrent (AverageHolo.moveC U (truncD S (S.ef ⁻¹' Ω[S]) 0)) 0 0 J) β γ 0 0 J := by
    rw [retained_critical_moved_zero U]
    have hJ : landauDivergenceCurrent U 0 0 J = J := by
      funext i x
      simp [J, landauDivergenceCurrent, Ds2, Dbw, Dfw, Ad, D0]
    rw [hJ]
    exact retained_critical_current_as_value hG U β γ hγ hJLie hJNorm
  obtain ⟨_,a,CQ,κRef,γb,CT₀,CP,CT,r₃,C₂,C₃,C_Q,C_Q',_,_,_,_,_,hOperators,_⟩ :=
    hPair.2 S hSL Ω[S] U 0 0 0 J α 0 _ γ hγ hγDiv hSet₀ (Or.inl hWalk) hWitness
  have hPlaq (j : ℕ) (hj : j ≤ S.k) :
      PlaqBound U (S.toDomSeq.Ω j ∩ nearD S (S.ef ⁻¹' Ω[S])) ((1/2 : ℝ) * (a0 S / sp S.L S.k j)^2) := by
    intro i l x hil hx
    have hp := (hReg.2 j hj).1 i l x hil ⟨hx.1.1,hx.2.1.1,hx.2.2.1.1,hx.2.2.2.1⟩
    have hαhalf : Real.sqrt N * α ≤ 1 / 2 := by
      have h := (le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt N)).1 (hαc.trans (min_le_left _ _))
      nlinarith only [h]
    exact (opNorm_le_sqrt_mul_hs _).trans ((mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hαhalf (sq_nonneg _)))
  have hOp := retained_background_triple_operator_bounds hG U J hθb.le (zero_le_one.trans hBd)
    hOperators hReg.1 hComplex (Nat.mul_pos S.one_le_R (pow_pos S.Lpos _)) (by norm_num) le_rfl hPlaq
  have hOp' : RetainedTripleOperatorBounds hG Ω[S] U (retainedBackgroundTripleOperators hG Ω[S] U J) β B θ := by
    simpa only [B, θ, hSᵣ] using hOp
  refine ⟨hOp', hγTr, ?_⟩
  have hStack : RetainedTriplePairBackground (G := G) Ω[S] U 0 P' cPair' cAvg' c₆' θb ϱb α 0
      (30 * Real.sqrt N * (S.L : ℝ)^3 * (S.L : ℝ)^S.mM * α) := by
    obtain ⟨hGeo,hU,hReg,hα₀,hα₀cap,hP,hα₁,hX,hCov,hεp,hεpPair,hαpair,hεpAvg,hαAvg,hTotal,_⟩ := hSet₁
    exact ⟨hGeo,hU,hReg,hα₀,hα₀cap,hP,hα₁,hX,hCov,hεp,hεpPair,hαpair,hεpAvg,hαAvg,hTotal⟩
  have hRate' : θ ≤ P'.rate / 8 := by
    change (θ ≤ (hSL.symm ▸ P).rate / 8)
    rw [hRateP]
    unfold θ
    linarith only [hθRate,hRate]
  exact hTriple S hSL U P' θb ϱb α _ γ hRate' (hR1.trans ((le_max_right _ _).trans ((le_max_right _ _).trans hSep)))
    hγ hγTr hStack hJLie hJNorm hOp'

end

end CoreLean.RetainedVariational
