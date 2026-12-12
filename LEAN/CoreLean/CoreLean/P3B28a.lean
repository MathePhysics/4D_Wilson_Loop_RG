import CoreLean.RetainedTwoMovesGauge

/-! # `lem:layer-pair`(i), P3B28a: the principal gauge of a move is holomorphic in the move, and `G`-valued for real moves

At a site `x` of a determining block `p`, for a move `K` with `a_p‖K‖ ≤ r/2` on the bonds of the block,
`K' ↦ w(K')(x)`, `w(K') = principal admissible transformation of e^{ia₀K'}U at U`, agrees near `K` with
`K' ↦ pairTransformation(U, 0, 1_p K')(x)` (`1_p` the mask of the block): by the locality of the principal
transformation in the block and the identification with the pair transformation, which hold for every `K'` with
`‖1_pK'‖ ≤ r/a_p`, an open condition at `K`. The pair transformation is holomorphic and `G`-valued for real arguments
(`AdmissiblePairAt`, through `retained_admissible_pair_small_fields_of_block_charts`), as in
`retained_two_moves_principal_gauge_bound`.
* `blockMask_sub`, `blockMask_norm_le`, `blockMask_norm`, `blockMask_analytic`, `principal_gauge_analytic`. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete RetainedGauge RetainedAdmissiblePair
  RelativeAverage LatticeKappa WalkLocal Metric MultiscaleAverages
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)

theorem blockMask_sub (S : SeqDom) (p : BPt S) (K₁ K₂ : Forms[S]) :
    determiningBlockForm S p K₂ - determiningBlockForm S p K₁ = determiningBlockForm S p (K₂ - K₁) := by
  classical
  funext i z
  simp only [determiningBlockForm, Pi.sub_apply]
  split_ifs <;> simp

theorem blockMask_norm_le (S : SeqDom) (p : BPt S) (K : Forms[S]) :
    ‖determiningBlockForm S p K‖ ≤ ‖K‖ := by
  classical
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg K)).2 fun i =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg K)).2 fun z => ?_
  unfold determiningBlockForm
  split_ifs
  · exact (norm_le_pi_norm (K i) z).trans (norm_le_pi_norm K i)
  · rw [norm_zero]; exact norm_nonneg K

theorem blockMask_norm (S : SeqDom) (p : BPt S) (K : Forms[S]) {η : ℝ} (hη : 0 ≤ η)
    (hK : ∀ i x, S.ef x ∈ S.Δy p.val → S.ef (x + unit _ i) ∈ S.Δy p.val →
      sp S.L S.k p.val.1 * ‖K i x‖ ≤ η) :
    ‖determiningBlockForm S p K‖ ≤ η / sp S.L S.k p.val.1 := by
  classical
  have ha : 0 < sp S.L S.k p.val.1 := Lattices.sp_pos S.Lpos _
  have he : 0 ≤ η / sp S.L S.k p.val.1 := div_nonneg hη ha.le
  refine (pi_norm_le_iff_of_nonneg he).2 fun i => (pi_norm_le_iff_of_nonneg he).2 fun x => ?_
  unfold determiningBlockForm
  split_ifs with h
  · exact (le_div_iff₀ ha).2 (by rw [mul_comm]; exact hK i x h.1 h.2)
  · simpa only [norm_zero] using he

theorem blockMask_analytic (S : SeqDom) (p : BPt S) (A : Forms[S]) :
    AnalyticAt ℂ (fun B : Forms[S] => ((0 : Forms[S]), determiningBlockForm S p B)) A := by
  refine analyticAt_const.prod ?_
  refine analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun z => ?_
  classical
  unfold determiningBlockForm
  split_ifs
  · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fine[S] => Mat) z).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Fine[S] → Mat) i)).analyticAt A
  · exact analyticAt_const

/-- **The principal gauge of a move is holomorphic in the move, and `G`-valued for real moves** (see the module
documentation). -/
theorem principal_gauge_analytic (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ r : ℝ, 0 < r ∧
      ∀ (S : SeqDom), hS S = h → ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ)^2 * α ≤ 2 * r →
      IsGField G U → (∀ p : BPt S, 1 ≤ p.val.1 → DeterminingBlockPlaquetteChart S p U α) →
      ∀ (p : BPt S) (K : Forms[S]),
        (∀ i x, S.ef x ∈ S.Δy p.val → S.ef (x + unit _ i) ∈ S.Δy p.val →
          sp S.L S.k p.val.1 * ‖K i x‖ ≤ r / 2) →
        ∀ x : Fine[S], S.ef x ∈ S.Δy p.val →
          AnalyticAt ℂ (fun K' : Forms[S] =>
            (principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • K')) x : Mat)) K ∧
          ((∀ i z, K i z ∈ G.lie) →
            principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • K)) x ∈ G.carrier) := by
  obtain ⟨c₄, _, cSmall, C₁, C₂, _, _, hc, _, _, _, _, _, hPair⟩ :=
    retained_admissible_pair_small_fields_of_block_charts G hGc h hh (r₀ := 1 / 4) (by norm_num)
  let r := cSmall / 2
  have hr : 0 < r := half_pos hc
  refine ⟨r, hr, ?_⟩
  intro S hSh U α hα hSmall hU hPla p K hK x hx
  have hScale : (S.L : ℝ)^2 * α ≤ cSmall := hSmall.trans_eq (by dsimp [r]; ring)
  let a := sp S.L S.k p.val.1
  have ha : 0 < a := Lattices.sp_pos S.Lpos _
  let F (A : Forms[S]) : Mat := (pairTransformation S U 0 (determiningBlockForm S p A) x : Mat) - 1
  have hInstance (A : Forms[S]) (hA : ‖determiningBlockForm S p A‖ ≤ r / a) :
      AdmissiblePairAt G S U 0 (determiningBlockForm S p A) c₄ C₁ C₂ := by
    have hB := hPair S hSh U 0 (determiningBlockForm S p A) α hα hScale hU hPla
    have hPoint (i : Fin 4) (z : Fine[S]) : vectorBlockSpacing S z * ‖determiningBlockForm S p A i z‖ ≤ r := by
      classical
      have hMz : ‖determiningBlockForm S p A i z‖ ≤ r / a :=
        ((norm_le_pi_norm (determiningBlockForm S p A i) z).trans
          (norm_le_pi_norm (determiningBlockForm S p A) i)).trans hA
      unfold determiningBlockForm at hMz ⊢
      split_ifs with hz
      · rw [if_pos hz] at hMz
        rw [determiningBlock_local_spacing S p z hz.1]
        exact (mul_comm a _).trans_le ((le_div_iff₀ ha).mp hMz)
      · rw [norm_zero, mul_zero]
        exact hr.le
    obtain ⟨hPairAt, -⟩ := hB fun i z =>
      ⟨by simpa only [Pi.zero_apply, norm_zero, mul_zero] using hr.le, hPoint i z⟩
    exact hPairAt
  have hIdem (A : Forms[S]) : determiningBlockForm S p (determiningBlockForm S p A) = determiningBlockForm S p A := by
    classical
    funext i z
    simp only [determiningBlockForm]
    split_ifs <;> rfl
  have hAnalytic (A : Forms[S]) (hA : ‖determiningBlockForm S p A‖ ≤ r / a) : AnalyticAt ℂ F A := by
    have hPairA := (hInstance A hA).holomorphic x
    have hComp := hPairA.comp_of_eq (blockMask_analytic S p A) rfl
    exact hComp.sub analyticAt_const
  have hWu (K' : Forms[S]) (hNorm : ‖determiningBlockForm S p K'‖ ≤ r / a) :
      principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • K')) x =
        pairTransformation S U 0 (determiningBlockForm S p K') x := by
    have hSize (j : ℕ) (hj : j < p.val.1) : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j :=
      (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans
        (RetainedInteriorAveragesStep.level_size S (hj.trans_le p.property.1))
    have hAgree : ∀ i z, S.ef z ∈ S.Δy p.val → S.ef (z + unit _ i) ∈ S.Δy p.val →
        K' i z = determiningBlockForm S p K' i z := by
      classical
      intro i z h₁ h₂
      rw [determiningBlockForm, if_pos ⟨h₁, h₂⟩]
    have hLocal := principalAdmissibleTransformation_move_congr_on_determining_block S .mean p hSize
      (U₀ := U) (U₀' := U) (fun _ _ _ _ => rfl) hAgree x hx
    have hPrincipal := (hInstance (determiningBlockForm S p K') (by rw [hIdem]; exact hNorm)).principal x
    simp only [hIdem, smul_zero, moveC_zero] at hPrincipal
    rw [hLocal, hPrincipal]
  have hK0 : ‖determiningBlockForm S p K‖ ≤ (r / a) / 2 :=
    (blockMask_norm S p K (div_nonneg hr.le (by norm_num)) hK).trans_eq (by ring)
  have hK0' : ‖determiningBlockForm S p K‖ ≤ r / a := hK0.trans (by linarith [div_pos hr ha])
  refine ⟨?_, fun hreal => ?_⟩
  · have hEv : (fun K' => F K' + 1) =ᶠ[𝓝 K] fun K' : Forms[S] =>
        (principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • K')) x : Mat) := by
      have hball : Metric.ball K ((r / a) / 2) ∈ 𝓝 K := Metric.ball_mem_nhds _ (by positivity)
      filter_upwards [hball] with K' hK'
      have hd : ‖K' - K‖ < (r / a) / 2 := by rwa [Metric.mem_ball, dist_eq_norm] at hK'
      have hN : ‖determiningBlockForm S p K'‖ ≤ r / a := by
        have e : determiningBlockForm S p K' = determiningBlockForm S p K + determiningBlockForm S p (K' - K) := by
          rw [← blockMask_sub]; abel
        rw [e]
        calc ‖determiningBlockForm S p K + determiningBlockForm S p (K' - K)‖
            ≤ ‖determiningBlockForm S p K‖ + ‖determiningBlockForm S p (K' - K)‖ := norm_add_le _ _
          _ ≤ (r / a) / 2 + ‖K' - K‖ := add_le_add hK0 (blockMask_norm_le S p _)
          _ ≤ r / a := by linarith
      rw [hWu K' hN]
      simp only [F, sub_add_cancel]
    exact ((hAnalytic K hK0').add analyticAt_const).congr hEv
  · classical
    rw [hWu K hK0']
    refine (hInstance K hK0').real (fun _ _ => G.zero_mem_lie) (fun μ z => ?_) x
    unfold determiningBlockForm
    split_ifs
    · exact hreal μ z
    · exact G.zero_mem_lie

end

end CoreLean.RetainedVariational
