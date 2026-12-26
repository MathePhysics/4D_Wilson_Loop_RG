module

public import CoreLean.RetainedLandauOperatorsRealQuadratic
public import CoreLean.SFQReal
public import CoreLean.WilsonLoop.Core.CriticalPathLinear
public import CoreLean.WilsonLoop.Core.SequenceAveragesNearOne

/-!
# The second-order part of the averages near `U = 1` preserves `𝔤`

The bilinear maps `𝖢^{(2)}` of the averages of a sequence (Core `def:landau-operators`(iii)) at the
configurations `e^{iX}`, `X` small with values in `𝔤`, map the `1`-forms with values in `𝔤` to
functions with values in `𝔤`.
Upstream has this for its holomorphic averages with the reality of the nonlinear average along the
real lines (`WalkLocal.retained_landau_C2_mem_lie_of_real_rays`,
`WalkLocal.retained_landau_Bseq_lie_real_ray`).  At `U = 1` the averages of Core `def:average`, with
the domain a ball and the logarithm `Average.logU`, are the holomorphic ones, all the averages
`M^j(1)` being `1`.

## Main statements

* `PairConcrete.C2_one_eq`: `𝖢^{(2)}(1)` does not depend on the domain of the group mean.
* `PairConcrete.eventually_C2_cfgX_mem_lie`: `𝖢^{(2)}(e^{iX})` preserves `𝔤` for small `X`.
* `PairConcrete.C2_one_mem_lie`: `𝖢^{(2)}(1)` preserves `𝔤`.

## References

Core `def:average`, `def:relative-average-order`, `def:landau-operators`(iii).
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.PairConcrete

open Lattices MultiscaleAverages RelativeAverage SequenceAverages SequenceIndex WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

omit [NeZero N] in
/-- **`𝖢^{(2)}(1)` is upstream's holomorphic one** (Core `def:average`,
`def:landau-operators`(iii)): both means keep the trivial configuration. -/
theorem C2_one_eq (S : SeqDom) {r : ℝ} :
    C2 S (Average.InBall r) Average.logU (1 : Config N (SequenceAverages.N0 S)) =
      C2 S (fun _ ↦ True) (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) 1 := by
  have h : remMap S (Average.InBall r) Average.logU (1 : Config N (SequenceAverages.N0 S)) =
      remMap S (fun _ ↦ True) (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) 1 := by
    refine funext fun c ↦ funext fun A ↦ ?_
    refine congrFun (congrFun (Bseq_congr_Mpow _ _ fun i hi ↦ ?_) _) _
    rw [Mpow_inBall_one (by have := c.2.1; omega)]
    exact (LevelsBridge.mpow_oneC (N := N) _ _ _ i).symm
  refine LinearMap.ext₂ fun A₁ A₂ ↦ funext fun c ↦ ?_
  simp only [C2, LinearMap.mk₂_apply, h]

/-- **The second-order part of the averages preserves `𝔤` near the trivial configuration** (Core
`def:landau-operators`(iii)): on a sequence whose lattices hold the boxes of the averages, for the
holomorphic averages at `e^{iX}`, `X` small with values in `𝔤`. -/
theorem eventually_C2_cfgX_mem_lie (hG : G.LieInput) (hGc : IsClosed G.mats) (S : SeqDom)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) :
    ∀ᶠ X : Form1 N (SequenceAverages.N0 S) in 𝓝 0, (∀ i x, X i x ∈ G.lie) →
      ∀ A B : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) → (∀ i x, B i x ∈ G.lie) →
        ∀ c, C2 S (fun _ ↦ True) (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) (SFBox.cfgX X)
          A B c ∈ G.lie := by
  have hh : 1 ≤ hS S := by have := S.three_le_L; unfold hS; omega
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  obtain ⟨c₁, hc₁, h₁⟩ := SFBounds.QGoodLie_torus (hS S) hh G hGc (NeZero.one_le) hG
  obtain ⟨c₂, hc₂, h₂⟩ := RetainedSmallField.qGood1_moveC_small hG hGc S hh hn
  have ha : Tendsto (fun X : Form1 N (SequenceAverages.N0 S) ↦
      2 * ‖X‖ * (S.L : ℝ) ^ (2 * S.k) * S.L) (𝓝 0) (𝓝 0) := by
    refine Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hb : Tendsto (fun X : Form1 N (SequenceAverages.N0 S) ↦ ‖X‖) (𝓝 0) (𝓝 0) :=
    continuous_norm.tendsto' _ _ norm_zero
  filter_upwards [ha.eventually_lt_const hc₁, hb.eventually_lt_const
    (show 0 < c₂ * ((S.L : ℝ) ^ S.k)⁻¹ by positivity)] with X hX₁ hX₂ hX A B hA hB c
  have hcfg : AverageHolo.moveC oneC X = SFBox.cfgX X := by
    refine funext fun μ ↦ funext fun x ↦ ?_
    simp [oneC_eq_one, AverageHolo.moveC, SFBox.cfgX]
  have hle (i : ℕ) (x) (hx : S.ef x ∈ S.Ω i) : i ≤ S.k := by
    by_contra h
    rw [S.Ω_top i (by omega)] at hx
    exact hx
  have hmul {a : ℝ} (ha : a ≤ 2 * ‖X‖) {i : ℕ} (hi : i ≤ 2 * S.k) :
      a ≤ 2 * ‖X‖ * (S.L : ℝ) ^ (2 * S.k) * ((S.L : ℝ) ^ i)⁻¹ := by
    refine ha.trans ?_
    rw [mul_assoc]
    refine le_mul_of_one_le_right (by positivity) ?_
    rw [← div_eq_mul_inv, one_le_div (by positivity)]
    exact pow_le_pow_right₀ hL1 hi
  have hXx (μ x) : ‖X μ x‖ ≤ ‖X‖ := (norm_le_pi_norm (X μ) x).trans (norm_le_pi_norm X μ)
  have hreg : SFBox.SeqDomBox.RegField (N := N) S X (2 * ‖X‖ * (S.L : ℝ) ^ (2 * S.k)) := by
    refine ⟨fun i x μ hx _ ↦ hmul ?_ (by have := hle i x hx; omega),
      fun i x μ ν hx _ ↦ hmul ?_ (by have := hle i x hx; omega)⟩
    · linarith [hXx μ x, norm_nonneg X]
    · linarith [norm_sub_le (X μ (x + unit _ ν)) (X μ x), hXx μ x, hXx μ (x + unit _ ν)]
  have hq := h₁ S rfl (by exact_mod_cast hRM) hn hreg (by positivity) hX hX₁ c
  have hg := h₂ X (fun μ x ↦ GaugeGroup.lie_subset_lieC (hX μ x)) hX₂ c
  rw [hcfg] at hg
  have h := WalkLocal.remMap_joint_analyticAt (E := ℂ) (p₀ := 0)
    (fun _ ↦ SFBox.cfgX X) (fun _ _ ↦ analyticAt_const) hn c hg
  have hc : AnalyticAt ℂ (fun A : Form1 N (SequenceAverages.N0 S) ↦ ((0 : ℂ), A)) 0 :=
    analyticAt_const.prod analyticAt_id
  exact WalkLocal.retained_landau_C2_mem_lie_of_real_rays hG hGc (SFBox.cfgX X) c
    (h.comp_of_eq hc rfl) (WalkLocal.retained_landau_remMap_lie_real_ray hG hGc _ c hn hg hq)
    A B hA hB

/-- **The second-order part of the averages at the trivial configuration preserves `𝔤`** (Core
`def:landau-operators`(iii)): on a sequence whose lattices hold the boxes of the averages. -/
theorem C2_one_mem_lie (hG : G.LieInput) (hGc : IsClosed G.mats) (S : SeqDom)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    {r : ℝ} {A B : Form1 N (SequenceAverages.N0 S)} (hA : ∀ i x, A i x ∈ G.lie)
    (hB : ∀ i x, B i x ∈ G.lie) (c : LBond S) :
    C2 S (Average.InBall r) Average.logU 1 A B c ∈ G.lie := by
  have h := (eventually_C2_cfgX_mem_lie hG hGc S hn hRM).self_of_nhds (fun _ _ ↦ G.zero_mem_lie)
    A B hA hB c
  rwa [SFBox.cfgX_zero, oneC_eq_one, ← C2_one_eq S] at h

end CoreLean.PairConcrete
