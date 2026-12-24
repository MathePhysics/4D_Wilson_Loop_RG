module

public import CoreLean.UnitInverseTransfer

@[expose] public section

/-! # `lem:unit-inverse-walks`(i): the lemma of Schwarz along `𝐔_t = e^{ia₀t𝐁}`

BALABAN_CORE.tex, l. 10759 and l. 10763: "For `|t| ≤ t₀` the pair `(𝐔_t, 0)` is therefore as in
Lemma `unit-form-walks`(i), so that `Γ_S(𝐔_t, 0) = Σ_ιΓ_ι` there, with entries which are holomorphic in `t`, the
series converging uniformly by the bound of the entries, and bounded by `eq:unit-entries` … By the lemma of Schwarz for
the holomorphic function `t ↦ Γ_S(𝐔_t, 0)[c, c'] - Γ_S(𝐔_0, 0)[c, c']` on the disc `|t| < t₀`, which vanishes at `0`
and is bounded by twice the right side of `eq:unit-entries`, the entries of `𝒯₁` are at most
`2N_𝒟C_Ut₀^{-1}e^{-δ_Ud(c₋, c'₋)}`."

* `schwarz_diff_vec`: `‖f(1) - f(0)‖ ≤ 2M/K` for `f` holomorphic on `|t| < K`, `K > 1`, with `‖f‖ ≤ M` there, with
  values in a normed space (`Complex.dist_le_div_mul_dist_of_mapsTo_ball`, as `schwarz_diff`);
* `tsum_analytic_of_ball`: the series of the terms of a family is holomorphic along a direction `φ` at a point near
  which the quadruples are admissible (as `trunc_analytic`, with the admissibility on a ball given in place of the
  openness of the local domains);
* `pathQ`: the quadruples `(e^{ia₀t𝐁}, 0) = Quad.move 1 (t a₀^{-1}𝐁, 0, 0, 0)`;
* `schwarz_entries`: if the pairs `(e^{ia₀t𝐁}, 0)` are admissible on `T^{(0)}` for `|t| < t₀`, `t₀ > 1`, the entries
  of `Σ_ι𝒦_ι(e^{ia₀𝐁}, 0) - Σ_ι𝒦_ι(1, 0)` are at most `2N_𝒟Ba_c^pt₀^{-1}e^{-δd(c₋, c'₋)}`
  (`expansion_entry_le` on the disc). -/

open scoped Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity SFBounds

/-- **The lemma of Schwarz on a disc**, with values in a normed space. -/
lemma schwarz_diff_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {K M : ℝ} (hK : 1 < K)
    (hf : ∀ t : ℂ, ‖t‖ < K → AnalyticAt ℂ f t) (hb : ∀ t : ℂ, ‖t‖ < K → ‖f t‖ ≤ M) :
    ‖f 1 - f 0‖ ≤ 2 * M / K := by
  have hd : DifferentiableOn ℂ f (Metric.ball 0 K) := fun t ht =>
    (hf t (by simpa using ht)).differentiableAt.differentiableWithinAt
  have h0 : ‖f 0‖ ≤ M := hb 0 (by simp only [norm_zero]; linarith)
  have hmaps : Set.MapsTo f (Metric.ball 0 K) (Metric.closedBall (f 0) (2 * M)) := by
    intro t ht
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 := hb t (by simpa using ht)
    calc ‖f t - f 0‖ ≤ ‖f t‖ + ‖f 0‖ := norm_sub_le _ _
      _ ≤ 2 * M := by linarith
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hmaps
    (show (1 : ℂ) ∈ Metric.ball (0 : ℂ) K by simpa using hK)
  rw [dist_eq_norm, dist_eq_norm, sub_zero, norm_one, mul_one] at h
  exact h

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}
variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B : ℝ}
  {p : ℤ} {δ : ℝ} {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ}
  {K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Q4" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
  Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)

/-- **The series of the terms is holomorphic** along a direction `φ` at a point near which the quadruples are
admissible. -/
theorem tsum_analytic_of_ball (hRM : S.L ≤ S.R * S.L ^ S.mM) (hδ : 0 ≤ δ)
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K) (U : Config N (SequenceAverages.N0 S)) (v : Q4)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (φ : W →L[ℂ] Q4) (hv : ∀ w, LieCQuad G (v + φ w))
    {ε : ℝ} (hε : 0 < ε) (hball : ∀ w ∈ Metric.ball (0 : W) ε, Admissible hD RW 𝔔 Set.univ (Quad.move U (v + φ w))) :
    AnalyticAt ℂ (fun w => ∑' ι, K ι (Quad.move U (v + φ w))) 0 := by
  have hfa : ∀ ι, AnalyticOnNhd ℂ (fun w => K ι (Quad.move U (v + φ w))) (Metric.ball 0 ε) := fun ι w hw => by
    have h1 := hK.holo ι U (v + φ w) φ (fun w'' => by
      have := hv (w + w'')
      rwa [map_add, ← add_assoc] at this) ((hball w hw).mono (Set.subset_univ _))
    have h2 : AnalyticAt ℂ (fun w' : W => w' - w) w := analyticAt_id.sub analyticAt_const
    have h1' : AnalyticAt ℂ (fun w'' => K ι (Quad.move U (v + φ w + φ w''))) ((fun w' : W => w' - w) w) := by
      simpa using h1
    have h3 := AnalyticAt.comp (g := fun w'' => K ι (Quad.move U (v + φ w + φ w'')))
      (f := fun w' : W => w' - w) h1' h2
    have h4 : (fun w'' => K ι (Quad.move U (v + φ w + φ w''))) ∘ (fun w' : W => w' - w) =
        fun w' => K ι (Quad.move U (v + φ w')) := by
      funext w'
      show K ι (Quad.move U (v + φ w + φ (w' - w))) = K ι (Quad.move U (v + φ w'))
      rw [show v + φ w + φ (w' - w) = v + φ w' by rw [map_sub]; abel]
    rwa [h4] at h3
  have hfb : ∀ ι, ∀ w ∈ Metric.ball (0 : W) ε, ‖K ι (Quad.move U (v + φ w))‖ ≤ dataConst S p * b ι :=
    fun ι w hw => term_clm_le hRM hδ hK ι _ ((hball w hw).mono (Set.subset_univ _))
  exact AnalyticSeries.analyticAt_tsum hε hfa hfb ((b_summable hK).mul_left (dataConst S p))

/-- The direction of the path: `(a₀^{-1}𝐁, 0, 0, 0)`. -/
def pathDir (Bf : Form1 N (SequenceAverages.N0 S)) : Q4 :=
  ((((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • Bf, 0, 0, 0)

/-- **The quadruples of the path**: `Quad.move 1 (t(a₀^{-1}𝐁, 0, 0, 0)) = (e^{ia₀t𝐁}, 0)` (the exponent written as
`t𝐁`, in the convention of `SmallWith`). -/
lemma pathQ (Bf : Form1 N (SequenceAverages.N0 S)) (t : ℂ) :
    Quad.move (1 : Config N (SequenceAverages.N0 S)) (t • pathDir Bf) =
      Quad.ofPair (AverageHolo.moveC 1 (t • Bf)) 0 := by
  have ha : (((SequenceAverages.a0 S : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast (SequenceAverages.a0_pos (S := S)).ne'
  simp only [Quad.move, Quad.ofPair, pathDir, Prod.smul_mk, smul_zero]
  congr 2
  rw [smul_comm t, smul_smul, mul_inv_cancel₀ ha, one_smul]

/-- `LieCQuad` along the path. -/
lemma lieCQuad_path {Bf : Form1 N (SequenceAverages.N0 S)} (hG : G.LieInput) (hB : ∀ μ x, Bf μ x ∈ G.lieC)
    (t : ℂ) : LieCQuad G (t • pathDir Bf) := by
  have h0 : (0 : Mat) ∈ G.lieC := (GaugeGroup.mem_lieCSubmodule hG).1 (zero_mem _)
  refine ⟨fun μ x => ?_, fun μ ν x => ?_, fun x => ?_, fun μ x => ?_⟩
  · show t • ((((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • Bf μ x) ∈ G.lieC
    exact (GaugeGroup.mem_lieCSubmodule hG).1 ((GaugeGroup.lieCSubmodule hG).smul_mem _
      ((GaugeGroup.lieCSubmodule hG).smul_mem _ ((GaugeGroup.mem_lieCSubmodule hG).2 (hB μ x))))
  · show t • (0 : Mat) ∈ G.lieC
    rw [smul_zero]; exact h0
  · show t • (0 : Mat) ∈ G.lieC
    rw [smul_zero]; exact h0
  · show t • (0 : Mat) ∈ G.lieC
    rw [smul_zero]; exact h0

open Classical in
/-- The entry `Γ ↦ (Z ↦ Γ[c, c']Z)` as a continuous linear map. -/
def entryCLM (c c' : LBond S) : ((LBond S → Mat) →L[ℂ] (LBond S → Mat)) →L[ℂ] (Mat →L[ℂ] Mat) :=
  (ContinuousLinearMap.compL ℂ Mat (LBond S → Mat) Mat (ContinuousLinearMap.proj c)).comp
    ((ContinuousLinearMap.compL ℂ Mat (LBond S → Mat) (LBond S → Mat)).flip
      (ContinuousLinearMap.single ℂ (fun _ : LBond S => Mat) c'))

open Classical in
lemma entryCLM_apply (c c' : LBond S) (Γ : (LBond S → Mat) →L[ℂ] (LBond S → Mat)) (Z : Mat) :
    entryCLM c c' Γ Z = entry Γ c c' Z := by
  unfold entryCLM entry
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.single_apply]

/-- **The lemma of Schwarz for the entries along the path**: if the pairs `(e^{ia₀t𝐁}, 0)` are admissible on
`T^{(0)}` for `|t| < t₀`, `t₀ > 1`, the entries of `Σ_ι𝒦_ι(e^{ia₀𝐁}, 0) - Σ_ι𝒦_ι(1, 0)` are at most
`2N_𝒟Ba_c^pt₀^{-1}e^{-δd(c₋, c'₋)}‖Z‖`. -/
theorem schwarz_entries (hG : G.LieInput) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hδ : 0 ≤ δ) (hB0 : 0 ≤ B)
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K) {Bf : Form1 N (SequenceAverages.N0 S)}
    (hBf : ∀ μ x, Bf μ x ∈ G.lieC) {t₀ : ℝ} (ht₀ : 1 < t₀)
    (hadm : ∀ t : ℂ, ‖t‖ < t₀ → Admissible hD RW 𝔔 Set.univ (Quad.ofPair (AverageHolo.moveC 1 (t • Bf)) 0))
    (c c' : LBond S) (Z : Mat) :
    ‖entry (∑' ι, K ι (Quad.ofPair (AverageHolo.moveC 1 ((1 : ℂ) • Bf)) 0)) c c' Z -
        entry (∑' ι, K ι (Quad.ofPair (AverageHolo.moveC 1 ((0 : ℂ) • Bf)) 0)) c c' Z‖ ≤
      2 * (countND RW * B * vectorBlockSpacing S (cm c) ^ p * Real.exp (-(δ * S.dF (cm c) (cm c')))) / t₀ * ‖Z‖ := by
  have hRM : S.L ≤ S.R * S.L ^ S.mM := L_le_RM hR
  set M := countND RW * B * vectorBlockSpacing S (cm c) ^ p * Real.exp (-(δ * S.dF (cm c) (cm c'))) with hMdef
  have hM0 : 0 ≤ M := by
    have := zpow_pos (vectorBlockSpacing_pos S (cm c)) p
    have : (0 : ℝ) ≤ countND RW := by unfold countND; positivity
    positivity
  set f : ℂ → (Mat →L[ℂ] Mat) := fun t => entryCLM c c' (∑' ι, K ι (Quad.ofPair (AverageHolo.moveC 1 (t • Bf)) 0))
    with hf
  -- holomorphy on the disc
  have hana : ∀ t : ℂ, ‖t‖ < t₀ → AnalyticAt ℂ f t := by
    intro t₁ ht₁
    set x0 := pathDir (N := N) (S := S) Bf with hx0
    have hv : ∀ w : ℂ, LieCQuad G (t₁ • x0 + (ContinuousLinearMap.toSpanSingleton ℂ x0) w) := fun w => by
      rw [ContinuousLinearMap.toSpanSingleton_apply, ← add_smul]
      exact lieCQuad_path hG hBf _
    have hε : 0 < t₀ - ‖t₁‖ := by linarith
    have hball : ∀ w ∈ Metric.ball (0 : ℂ) (t₀ - ‖t₁‖),
        Admissible hD RW 𝔔 Set.univ (Quad.move 1 (t₁ • x0 + (ContinuousLinearMap.toSpanSingleton ℂ x0) w)) := by
      intro w hw
      rw [ContinuousLinearMap.toSpanSingleton_apply, ← add_smul, pathQ]
      refine hadm _ ?_
      have hw' : ‖w‖ < t₀ - ‖t₁‖ := by simpa using hw
      calc ‖t₁ + w‖ ≤ ‖t₁‖ + ‖w‖ := norm_add_le _ _
        _ < t₀ := by linarith
    have h1 := tsum_analytic_of_ball hRM hδ hK 1 (t₁ • x0) (ContinuousLinearMap.toSpanSingleton ℂ x0) hv hε hball
    have h2 : AnalyticAt ℂ (fun t : ℂ => t - t₁) t₁ := analyticAt_id.sub analyticAt_const
    have h1' : AnalyticAt ℂ (fun w => ∑' ι, K ι (Quad.move 1 (t₁ • x0 + (ContinuousLinearMap.toSpanSingleton ℂ x0) w)))
        ((fun t : ℂ => t - t₁) t₁) := by simpa using h1
    have h3 := AnalyticAt.comp
      (g := fun w => ∑' ι, K ι (Quad.move 1 (t₁ • x0 + (ContinuousLinearMap.toSpanSingleton ℂ x0) w)))
      (f := fun t : ℂ => t - t₁) h1' h2
    have h4 : (fun w => ∑' ι, K ι (Quad.move 1 (t₁ • x0 + (ContinuousLinearMap.toSpanSingleton ℂ x0) w))) ∘
        (fun t : ℂ => t - t₁) = fun t => ∑' ι, K ι (Quad.ofPair (AverageHolo.moveC 1 (t • Bf)) 0) := by
      funext t
      simp only [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
      rw [← add_smul, add_sub_cancel, pathQ]
    rw [h4] at h3
    refine AnalyticAt.comp (g := fun Γ => entryCLM (N := N) c c' Γ) ?_ h3
    exact ContinuousLinearMap.analyticAt _ _
  -- the bound on the disc
  have hbd : ∀ t : ℂ, ‖t‖ < t₀ → ‖f t‖ ≤ M := by
    intro t ht
    refine ContinuousLinearMap.opNorm_le_bound _ hM0 fun Z => ?_
    rw [hf, entryCLM_apply]
    have hΦ := hadm t ht
    have hsum := family_clm_summable hRM hδ hK _ hΦ
    have hexp : IsWalkExpansion K (Quad.ofPair (AverageHolo.moveC 1 (t • Bf)) 0)
        (∑' ι, K ι (Quad.ofPair (AverageHolo.moveC 1 (t • Bf)) 0)) := fun g => by
      rw [clm_tsum_apply hsum]
      exact (clm_summable_apply hsum g).hasSum
    exact expansion_entry_le hsep hδ hB0 hK _ hΦ _ hexp c c' Z
  have hS := schwarz_diff_vec ht₀ hana hbd
  have e : entry (∑' ι, K ι (Quad.ofPair (AverageHolo.moveC 1 ((1 : ℂ) • Bf)) 0)) c c' Z -
      entry (∑' ι, K ι (Quad.ofPair (AverageHolo.moveC 1 ((0 : ℂ) • Bf)) 0)) c c' Z = (f 1 - f 0) Z := by
    rw [ContinuousLinearMap.sub_apply, hf, entryCLM_apply, entryCLM_apply]
  rw [e]
  calc ‖(f 1 - f 0) Z‖ ≤ ‖f 1 - f 0‖ * ‖Z‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 2 * M / t₀ * ‖Z‖ := mul_le_mul_of_nonneg_right hS (norm_nonneg _)

end WalkFamilies
end CoreLean

end
