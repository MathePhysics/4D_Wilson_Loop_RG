import CoreLean.CubeCovB4
import CoreLean.CubeCovLine

/-! # `prop:cube-gauge`, CG7c-c2: the comparison solution commutes with `Ad_c`, `c ∈ G`, on the whole ball

Proof of `prop:cube-gauge`, "The covariance (iii)", continued. Let `φ` be the comparison solution at the trivial pair
and `c ∈ G`. Both `B ↦ φ(Ad_cB)` and `B ↦ Ad_cφ(B)` are holomorphic where `φ` is (`Ad_c` being linear and isometric),
and they agree at the real data near `0` (`comparison_Ad_real_germ`).
* Every `X ∈ 𝔤^c` is `A + iB` with `A, B ∈ 𝔤`, `‖A‖, ‖B‖ ≤ ‖X‖`, since `𝔤` consists of Hermitian matrices and
  `A = (X + X^*)/2`, `B = (X − X^*)/(2i)` (`lieC_decomp`, `rows_decomp`).
* Hence the two functions agree at the `𝔤^c`-valued data near `0` (`germ_of_real` on a ball where `φ` is
  holomorphic, `AnalyticAt.exists_ball_analyticOnNhd`).
* For `𝔤^c`-valued `B` with `‖B‖ < r`, along `z ↦ zB` on the disc `|z| < r/‖B‖` both are holomorphic (the inner
  background) and agree near `0`, hence at `z = 1` (`eq_of_line`).
The last two steps hold for every function `Φ` and continuous linear `L` (`cov_ball_of_real_germ`); at `Φ = φ`,
`L = Ad_c` they give `comparison_Ad_lieC_of_mem`.
* `lieC_decomp`, `rows_decomp`, `AdRowsL`, `AdFormsL`, `norm_AdRows_le`, `cov_ball_of_real_germ`,
  `comparison_Ad_lieC_of_mem`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages RelativeAverage
  RetainedVariational BlockPaths LatticePaths LevelsBridge PairConcrete SFBounds WalkLocal RetainedGauge AverageHolo
  BlockFormDirichlet

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- **`𝔤^c = 𝔤 ⊕ i𝔤` with the bounds of the parts.** -/
theorem lieC_decomp {G : GaugeGroup N} {X : Mat} (hX : X ∈ G.lieC) :
    ∃ A ∈ G.lie, ∃ B ∈ G.lie, X = A + Complex.I • B ∧ ‖A‖ ≤ ‖X‖ ∧ ‖B‖ ≤ ‖X‖ := by
  obtain ⟨A, hA, B, hB, rfl⟩ := hX
  refine ⟨A, hA, B, hB, rfl, ?_, ?_⟩
  · have hs : (A + Complex.I • B).conjTranspose = A - Complex.I • B := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hA.1, hB.1, Complex.star_def, Complex.conj_I,
        neg_smul, ← sub_eq_add_neg]
    have e : A = (1 / 2 : ℂ) • ((A + Complex.I • B) + (A + Complex.I • B).conjTranspose) := by
      rw [hs]; module
    calc ‖A‖ = ‖(1 / 2 : ℂ) • ((A + Complex.I • B) + (A + Complex.I • B).conjTranspose)‖ := by rw [← e]
      _ ≤ ‖(1 / 2 : ℂ)‖ * (‖A + Complex.I • B‖ + ‖(A + Complex.I • B).conjTranspose‖) := by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
      _ = ‖A + Complex.I • B‖ := by
        rw [Matrix.l2_opNorm_conjTranspose]; norm_num; ring
  · have hs : (A + Complex.I • B).conjTranspose = A - Complex.I • B := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hA.1, hB.1, Complex.star_def, Complex.conj_I,
        neg_smul, ← sub_eq_add_neg]
    have e : B = (-(Complex.I / 2)) • ((A + Complex.I • B) - (A + Complex.I • B).conjTranspose) := by
      rw [hs]
      have hI : -(Complex.I / 2) * (2 * Complex.I) = 1 := by
        rw [show -(Complex.I / 2) * (2 * Complex.I) = -(Complex.I * Complex.I) by ring, Complex.I_mul_I]; ring
      calc B = (1 : ℂ) • B := (one_smul _ _).symm
        _ = (-(Complex.I / 2) * (2 * Complex.I)) • B := by rw [hI]
        _ = _ := by module
    calc ‖B‖ = ‖(-(Complex.I / 2)) • ((A + Complex.I • B) - (A + Complex.I • B).conjTranspose)‖ := by rw [← e]
      _ ≤ ‖(-(Complex.I / 2))‖ * (‖A + Complex.I • B‖ + ‖(A + Complex.I • B).conjTranspose‖) := by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
      _ = ‖A + Complex.I • B‖ := by
        rw [Matrix.l2_opNorm_conjTranspose, norm_neg, norm_div, Complex.norm_I]; norm_num; ring

/-- **The decomposition of `𝔤^c`-valued data.** -/
theorem rows_decomp {ι : Type*} [Fintype ι] {G : GaugeGroup N} (B : ι → Mat) (hB : ∀ d, B d ∈ G.lieC) :
    ∃ v w : ι → Mat, (∀ d, v d ∈ G.lie) ∧ (∀ d, w d ∈ G.lie) ∧ B = v + Complex.I • w ∧ ‖v‖ ≤ ‖B‖ ∧
      ‖w‖ ≤ ‖B‖ := by
  choose v hv w hw he hvn hwn using fun d => lieC_decomp (hB d)
  refine ⟨v, w, hv, hw, funext fun d => by simp only [Pi.add_apply, Pi.smul_apply]; exact he d, ?_, ?_⟩
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun d => (hvn d).trans (norm_le_pi_norm B d)
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun d => (hwn d).trans (norm_le_pi_norm B d)

/-- `Ad_c` on data, as a linear map. -/
def AdRowsL {ι : Type*} (c : GLN) : (ι → Mat) →ₗ[ℂ] (ι → Mat) where
  toFun B d := Ad c (B d)
  map_add' B B' := funext fun d => Ad_add c (B d) (B' d)
  map_smul' z B := funext fun d => Ad_smul c z (B d)

/-- `Ad_c` on `1`-forms, as a linear map. -/
def AdFormsL {n : ℕ} (c : GLN) : Form1 N n →ₗ[ℂ] Form1 N n where
  toFun A := AdF1 (fun _ => c) A
  map_add' A A' := funext fun μ => funext fun x => Ad_add c (A μ x) (A' μ x)
  map_smul' z A := funext fun μ => funext fun x => Ad_smul c z (A μ x)

/-- `Ad_c` is an isometry on data for `c ∈ G`. -/
theorem norm_AdRows_le {ι : Type*} [Fintype ι] {G : GaugeGroup N} {c : GLN} (hc : c ∈ G.carrier) (B : ι → Mat) :
    ‖(fun d => Ad c (B d))‖ ≤ ‖B‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun d =>
    (SmallPlaquettes.norm_Ad_unitary G hc (B d)).le.trans (norm_le_pi_norm B d)

/-- **From the real germ to the ball, for `c ∈ G`**: a function `Φ` holomorphic at the `𝔤^c`-valued data of norm
`< r`, with `Φ(Ad_cB) = LΦ(B)` at the real data near `0`, satisfies it at every `𝔤^c`-valued datum of norm `< r`. -/
theorem cov_ball_of_real_germ {ι : Type*} [Fintype ι] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] {G : GaugeGroup N} (hG : G.LieInput) {c : GLN} (hcG : c ∈ G.carrier) (hcC : c ∈ G.complexified)
    (Φ : (ι → Mat) → Y) (L : Y →L[ℂ] Y) {r : ℝ} (hr : 0 < r)
    (hΦ : ∀ B : ι → Mat, (∀ d, B d ∈ G.lieC) → ‖B‖ < r → AnalyticAt ℂ Φ B)
    (hgerm : ∀ᶠ B in 𝓝 (0 : ι → Mat), (∀ d, B d ∈ G.lie) → Φ (fun d => Ad c (B d)) = L (Φ B)) :
    ∀ B : ι → Mat, (∀ d, B d ∈ G.lieC) → ‖B‖ < r → Φ (fun d => Ad c (B d)) = L (Φ B) := by
  set f : (ι → Mat) → Y := fun B => Φ (fun d => Ad c (B d)) with hfdef
  set g : (ι → Mat) → Y := fun B => L (Φ B) with hgdef
  have hAdR : ∀ B₀ : ι → Mat, AnalyticAt ℂ (fun B : ι → Mat => fun d => Ad c (B d)) B₀ := fun B₀ =>
    (LinearMap.toContinuousLinearMap (AdRowsL (ι := ι) c)).analyticAt B₀
  have hfA : ∀ B, AnalyticAt ℂ Φ (fun d => Ad c (B d)) → AnalyticAt ℂ f B := fun B h =>
    AnalyticAt.comp (g := Φ) (f := fun B : ι → Mat => fun d => Ad c (B d)) h (hAdR B)
  have hgA : ∀ B, AnalyticAt ℂ Φ B → AnalyticAt ℂ g B := fun B h =>
    AnalyticAt.comp (g := L) (f := Φ) (L.analyticAt _) h
  have hlieC0 : ∀ d : ι, (0 : ι → Mat) d ∈ G.lieC := fun _ =>
    (GaugeGroup.mem_lieCSubmodule hG).1 (Submodule.zero_mem _)
  obtain ⟨δ₀, hδ₀, hδB⟩ := Metric.eventually_nhds_iff.1 hgerm
  -- a ball where `Φ` is holomorphic
  obtain ⟨ρ₀, hρ₀, hball⟩ := (hΦ 0 hlieC0 (by rw [norm_zero]; exact hr)).exists_ball_analyticOnNhd
  have hball' : ∀ e : ι → Mat, ‖e‖ < ρ₀ → AnalyticAt ℂ Φ e := fun e he => hball e (by rwa [mem_ball_zero_iff])
  -- the complex germ
  have hcg := germ_of_real f g {B | ∀ d, B d ∈ G.lie}
    (fun v hv w hw t d => by
      simp only [Pi.add_apply, Pi.smul_apply]
      exact hG.add_mem _ (hv d) _ (G.smul_mem_lie (hw d) t))
    hρ₀ hδ₀ (fun e he => hfA e (hball' _ ((norm_AdRows_le hcG e).trans_lt he)))
    (fun e he => hgA e (hball' e he))
    (fun v hv hvn => hδB (by rwa [dist_zero_right]) hv)
  set m := min ρ₀ δ₀ / 4 with hm
  have hm0 : 0 < m := by positivity
  have hgerm' : ∀ B : ι → Mat, (∀ d, B d ∈ G.lieC) → ‖B‖ < m → f B = g B := by
    intro B hB hBn
    obtain ⟨v, w, hv, hw, rfl, hvn, hwn⟩ := rows_decomp B hB
    exact hcg v hv w hw (hvn.trans_lt hBn) (hwn.trans_lt hBn)
  have hsmul : ∀ (z : ℂ) (B : ι → Mat), (∀ d, B d ∈ G.lieC) → ∀ d, (z • B) d ∈ G.lieC := fun z B hB d =>
    (GaugeGroup.mem_lieCSubmodule hG).1 (Submodule.smul_mem _ z ((GaugeGroup.mem_lieCSubmodule hG).2 (hB d)))
  intro B hB hBr
  by_cases hB0 : B = 0
  · subst hB0
    exact hgerm' 0 hlieC0 (by rw [norm_zero]; exact hm0)
  have hBpos : 0 < ‖B‖ := norm_pos_iff.2 hB0
  have hρ : 1 < r / ‖B‖ := (one_lt_div hBpos).2 hBr
  have hzB : ∀ z : ℂ, ‖z‖ < r / ‖B‖ → ‖z • B‖ < r := fun z hz => by
    rw [norm_smul]; exact (lt_div_iff₀ hBpos).1 hz
  refine eq_of_line f g B hρ (fun z hz => hfA _ (hΦ _ (fun d => GaugeGroup.Ad_mem_lieC hG hcC (hsmul z B hB d))
    ((norm_AdRows_le hcG _).trans_lt (hzB z hz)))) (fun z hz => hgA _ (hΦ _ (hsmul z B hB) (hzB z hz))) ?_
  have hm' : 0 < m / ‖B‖ := div_pos hm0 hBpos
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hm'] with z hz
  rw [mem_ball_zero_iff] at hz
  refine hgerm' _ (hsmul z B hB) ?_
  rw [norm_smul]
  exact (lt_div_iff₀ hBpos).1 hz

variable [NeZero N]

/-- **The comparison solution at the trivial pair commutes with `Ad_c`, `c ∈ G`, at every `𝔤^c`-valued datum of
norm `< r`.** -/
theorem comparison_Ad_lieC_of_mem {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats) (T : SeqDom)
    (hh : 1 ≤ hS T) (hn : ∀ l, 4 * hS T + 4 ≤ nn (hS T) T.mT T.k l) (hRM : 2 * T.L ≤ T.R * T.L ^ T.mM)
    (hComplex : G.carrier ≤ G.complexified)
    (ΩD : Set (Tor (ellT T.L T.mT))) (hWide : T.IsWide ΩD)
    {V₀ : LBond T → GLN} (hV₀ : ∀ b, V₀ b = 1)
    (D : Form1 N (SequenceAverages.N0 T) → retainedLayerBonds T ΩD → Mat)
    (F₀ F₁ : lieForms (n := SequenceAverages.N0 T) hG → Form1 N (SequenceAverages.N0 T))
    {α a₅ B₅ r δ βb B₆ B₆' : ℝ} (ha₅ : 0 < a₅) (hr : 0 < r)
    (hC : RetainedPlaquetteCriticalSupportedConclusion (S := T) hG ΩD oneC D F₀ F₁ α a₅ B₅)
    (hInner : RetainedSupportedInnerBackgroundAt (S := T) hG ΩD oneC V₀ D F₀ r δ βb B₆ B₆')
    (hPhase : RetainedSupportedInnerRealPhase (S := T) hG ΩD oneC V₀ D F₀ r)
    (hRows : ∀ B : LBond T → Mat, ‖B‖ < r → (∀ d, B d ∈ G.lie) →
      retainedLinearisingConstraint (S := T) ΩD oneC (retainedSupportedComparisonSolution hG ΩD oneC V₀ D F₀ B) =
        retainedLayerRestrictL (S := T) ΩD (retainedBackgroundConstraint V₀ B))
    {c : GLN} (hcG : c ∈ G.carrier) :
    ∀ B : LBond T → Mat, (∀ d, B d ∈ G.lieC) → ‖B‖ < r →
      retainedSupportedComparisonSolution hG ΩD oneC V₀ D F₀ (fun d => Ad c (B d)) =
        AdF1 (fun _ => c) (retainedSupportedComparisonSolution hG ΩD oneC V₀ D F₀ B) :=
  cov_ball_of_real_germ hG hcG (hComplex hcG) (retainedSupportedComparisonSolution hG ΩD oneC V₀ D F₀)
    (LinearMap.toContinuousLinearMap (AdFormsL (N := N) (n := SequenceAverages.N0 T) c)) hr
    (fun B hB hBr => (hInner.2 B hB hBr.le).1)
    (comparison_Ad_real_germ hG hGc T hh hn hRM hComplex ΩD hWide hV₀ D F₀ F₁ ha₅ hr hC hInner hPhase hRows hcG)

end RetainedSmallField
end CoreLean

end
