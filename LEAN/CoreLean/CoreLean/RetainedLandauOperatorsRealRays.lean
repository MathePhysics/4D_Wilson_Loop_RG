import CoreLean.RetainedLandauOperatorsRealQuadratic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Group.Quotient

/-! Real values of the nonlinear remainder on a real analytic
averaging cone. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete Filter
  MultiscaleAverages RelativeAverage LocalLevels SFAnalytic
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

variable {N : ℕ} [NeZero N] {n : ℕ} [NeZero n] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

private def retainedLandauLie (hG : G.LieInput) : Submodule ℝ Mat where
  carrier := G.lie
  zero_mem' := G.zero_mem_lie
  add_mem' hX hY := hG.add_mem _ hX _ hY
  smul_mem' t X hX := G.smul_mem_lie hX t

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1700000 in
-- Analytically continue the quotient of the logarithm along each real ray.
/-- Real values of a relative logarithm on every small real ray imply
real values on the real part of a common analytic ball. -/
theorem retained_landau_relLog_lie_on_ball (hG : G.LieInput) (hGc : IsClosed G.mats)
    (V : Config N n) (y : Site n) (i : Fin 4) (h : ℕ)
    (hAn : AnAt V y i h) (hReal : QLie.RayLie G V y i h) :
    ∃ r : ℝ, 0 < r ∧ ∀ A : Form1 N n, ‖A‖ < r →
      (∀ μ x, A μ x ∈ G.lie) → relLog V A y i h ∈ G.lie := by
  let F (A : Form1 N n) := relLog V A y i h
  have hF₀ : AnalyticAt ℂ F 0 := hAn
  obtain ⟨r, hr, hF⟩ := Metric.mem_nhds_iff.mp hF₀.eventually_analyticAt
  refine ⟨r, hr, fun A hA hAlie => ?_⟩
  let L := retainedLandauLie hG
  letI : IsClosed (L : Set Mat) := GaugeGroup.isClosed_lie hGc
  let q : Mat →L[ℝ] (Mat ⧸ L) := L.mkQL
  let g (t : ℝ) := q (F ((t : ℂ) • A))
  have hg : AnalyticOnNhd ℝ g (Set.Icc 0 1) := by
    intro t ht
    have ht' : ‖(t : ℂ) • A‖ < r := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hA
    have hFt : AnalyticAt ℂ F ((t : ℂ) • A) :=
      hF (by simpa only [Metric.mem_ball, dist_zero_right] using ht')
    have hLin : AnalyticAt ℝ (fun s : ℝ => (s : ℂ) • A) t :=
      (Complex.ofRealCLM.analyticAt t).smul analyticAt_const
    have ha : AnalyticAt ℝ F ((t : ℂ) • A) := hFt.restrictScalars
    have hComp : AnalyticAt ℝ (fun s : ℝ => F ((s : ℂ) • A)) t :=
      AnalyticAt.comp (g := F) (f := fun s : ℝ => (s : ℂ) • A) ha hLin
    exact AnalyticAt.comp (g := q) (f := fun s : ℝ => F ((s : ℂ) • A))
      (q.analyticAt (F ((t : ℂ) • A))) hComp
  have hzero : g =ᶠ[𝓝 (0 : ℝ)] (fun _ => 0) := by
    filter_upwards [hReal A hAlie] with t ht
    change L.mkQL (F ((t : ℂ) • A)) = 0
    rw [Submodule.mkQL_apply, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact ht
  have e := hg.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_Icc (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) hzero
  have he : g 1 = 0 := e (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)
  change L.mkQL (F ((1 : ℂ) • A)) = 0 at he
  rw [one_smul, Submodule.mkQL_apply, ← LinearMap.mem_ker, Submodule.ker_mkQ] at he
  exact he

variable {h m k : ℕ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
-- At each step only the previous fields restricted to the finite box are used.
/-- The nonlinear chain is real on a small real ray throughout a good
averaging cone. The real and analytic input conditions are the same
ones used for the reality and holomorphy of the linear average. -/
theorem retained_landau_Bseq_lie_real_ray (hG : G.LieInput) (hGc : IsClosed G.mats)
    (V : Config N (nn h m k 0)) (hn : ∀ l, 4 * h + 4 ≤ nn h m k l)
    (A : Form1 N (nn h m k 0)) (hA : ∀ i x, A i x ∈ G.lie) :
    ∀ j ≤ k, ∀ i x, SFCov.QGood1 h m k V j i x → QLie.QGoodLie G h m k V j i x →
      ∀ᶠ t : ℝ in 𝓝 0, Bseq h m k (fun _ => True) logM V ((t : ℂ) • A) j i x ∈ G.lie := by
  classical
  intro j
  induction j with
  | zero =>
      intro _ i x _ _
      exact Eventually.of_forall fun t => G.smul_mem_lie (hA i x) t
  | succ j ih =>
      intro hj i x hGood hReal
      obtain ⟨hg, hg', hl, hprev⟩ := hGood
      obtain ⟨hRay, hprevR⟩ := hReal
      let y := up h m k j x
      let Vj := Mpow h m k (fun _ => True) logM V j
      let P (z : ℂ) := restrictF (Bseq h m k (fun _ => True) logM V (z • A) j) (InBoxB y h i)
      have hAn : AnAt Vj y i h := relLog_analyticAt hg hg' hl
      obtain ⟨r, hr, hR⟩ := retained_landau_relLog_lie_on_ball hG hGc Vj y i h hAn hRay
      have hPrev : ∀ᶠ t : ℝ in 𝓝 0, ∀ ρ z, P (t : ℂ) ρ z ∈ G.lie := by
        refine Filter.eventually_all.2 fun ρ => Filter.eventually_all.2 fun z => ?_
        by_cases hz : BoxBond y h i ρ z
        · have hprevZ := ih (by omega) ρ z (hprev ρ z hz) (hprevR ρ z hz.1 hz.2)
          filter_upwards [hprevZ] with t ht
          change restrictF (Bseq h m k (fun _ => True) logM V ((t : ℂ) • A) j) (InBoxB y h i) ρ z ∈ G.lie
          rw [restrictF_box_apply _ hz]
          exact ht
        · exact Eventually.of_forall fun _ => by
            change restrictF _ _ ρ z ∈ G.lie
            rw [restrictF_box_apply' _ hz]
            exact G.zero_mem_lie
      have hAnP : AnalyticAt ℂ P 0 := by
        refine analyticAt_pi_iff.2 fun ρ => analyticAt_pi_iff.2 fun z => ?_
        by_cases hz : BoxBond y h i ρ z
        · have hd := Bseq_joint_analyticAt (E := ℂ) (p₀ := 0) (fun _ => V)
            (fun j z => analyticAt_const) hn j (by omega) ρ z (hprev ρ z hz)
          have hh : AnalyticAt ℂ (fun t : ℂ => ((0 : ℂ), t • A)) 0 :=
            analyticAt_const.prod (analyticAt_id.smul analyticAt_const)
          have hb := hd.comp_of_eq hh (by simp)
          exact hb.congr (Eventually.of_forall fun t => (restrictF_box_apply _ hz).symm)
        · have hc : AnalyticAt ℂ (fun _ : ℂ => (0 : Mat)) 0 := analyticAt_const
          exact hc.congr (Filter.Eventually.of_forall fun t => (restrictF_box_apply' _ hz).symm)
      have hP₀ : P 0 = 0 := by
        dsimp only [P]
        rw [zero_smul, RemainderLink.Bseq_zero]
        funext ρ z
        simp [restrictF]
      have hc : Tendsto (fun t : ℝ => P (t : ℂ)) (𝓝 0) (𝓝 (0 : Form1 N (nn h m k j))) := by
        have htend := hAnP.continuousAt.tendsto.comp (Complex.continuous_ofReal.tendsto 0)
        change Tendsto (P ∘ Complex.ofReal) (𝓝 0) (𝓝 (0 : Form1 N (nn h m k j)))
        simpa only [Complex.ofReal_zero, hP₀] using htend
      have hb : ∀ᶠ t : ℝ in 𝓝 0, ‖P (t : ℂ)‖ < r := by
        have ht := hc.eventually (Metric.ball_mem_nhds (0 : Form1 N (nn h m k j)) hr)
        exact ht.mono fun _ hz => by simpa only [Metric.mem_ball, dist_zero_right] using hz
      filter_upwards [hPrev, hb] with t ht ht'
      change relLog Vj (Bseq h m k (fun _ => True) logM V ((t : ℂ) • A) j) y i h ∈ G.lie
      rw [relLog_restrict (by have := hn j; omega)]
      exact hR _ ht' ht

variable {S : SeqDom}

/-- Supply the real-ray input of the quadratic coefficient from the
usual two good cone conditions on a retained layer bond. -/
theorem retained_landau_remMap_lie_real_ray (hG : G.LieInput) (hGc : IsClosed G.mats)
    (V : Config N (SequenceAverages.N0 S)) (c : LBond S)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hGood : SFCov.QGood1 (hS S) S.mT S.k V c.scale c.1.2.2 (crd S c.scale c.1.2.1))
    (hReal : QLie.QGoodLie G (hS S) S.mT S.k V c.scale c.1.2.2 (crd S c.scale c.1.2.1))
    (A : Form1 N (SequenceAverages.N0 S)) (hA : ∀ i x, A i x ∈ G.lie) :
    ∀ᶠ t : ℝ in 𝓝 0, remMap S (fun _ => True) logM V c ((t : ℂ) • A) ∈ G.lie := by
  have hA' (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : (aC S • A) i x ∈ G.lie :=
    G.smul_mem_lie (hA i x) (a0 S)
  filter_upwards [retained_landau_Bseq_lie_real_ray hG hGc V hn (aC S • A) hA'
    c.scale c.property.1 _ _ hGood hReal] with t ht
  change Bseq (hS S) S.mT S.k (fun _ => True) logM V (aC S • ((t : ℂ) • A))
    c.scale c.1.2.2 (crd S c.scale c.1.2.1) ∈ G.lie
  rw [smul_comm (aC S) (t : ℂ)]
  exact ht

end

end CoreLean.WalkLocal
