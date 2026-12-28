module

public import CoreLean.StepActInt

@[expose] public section

/-! # The bound of a term of an activity (`lem:activity-term`)

BALABAN_CORE.tex, `lem:activity-term`, at a step. `fDP` is `f_{𝐃,P,𝔠}(s)`, with a factor `𝔠` in the place of the cut-offs and
with a source `r`; `r = 0` in the lemma, and `r = Q(s)ã_0` for data with a mean (`def:data-mean`(ii)). The quadruple is
`pt hG U w`, given by a gauge field `U` with values in `G` and by forms `w`, and the hypothesis `AdmT` is that of the case (b);
in the case (a) the forms are real, `q_t = q`, and it is the admissibility of `q`.
* `activity_term_general`: `eq:activity-term-general`; `activity_term`: `eq:activity-term`;
* `activity_term_analytic`: the holomorphy in `(s, λ)`;
* `activity_term_continuous`: the continuity in a parameter `h` of the data, uniformly for `s` in compact subsets. -/

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

section Data

variable {G : GaugeGroup N} {S : SeqDom} {n : ℕ} {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)}
  {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
  {Gm : Type*} {κ E₀ εV t : ℝ} (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t)

/-- **A factor `𝔠` in the place of the cut-offs** (`lem:activity-term`): Borel, zero unless the field is below the threshold on
the bonds of `Y_0(𝐃)`, and of the growth `K_𝔠e^{½Nγ₂|A|²}`, `γ₂ = g₂`. -/
structure IsFactor (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t) (𝔊' : Finset Gm)
    (D : Finset (Finset (scaleGrid S n).Idx)) (g₂ : ℝ) (𝔠 : Fd N S n → ℂ) (K : ℝ) : Prop where
  meas : Measurable 𝔠
  nonneg : 0 ≤ K
  zero : ∀ A : Fd N S n, (∀ μ y, A μ y ∈ G.lie) → (∃ b ∈ S₀ S n Sb (d.Y0 𝔊' D), t ≤ ‖A b.1 b.2‖) → 𝔠 A = 0
  bd : ∀ A : Fd N S n, (∀ μ y, A μ y ∈ G.lie) → ‖𝔠 A‖ ≤ K * Real.exp (1 / 2 * (N * g₂) * nrm2 A)

omit [NeZero N] in
lemma cut_measurable (R : Set (Bd S n)) : Measurable (cut (N := N) R) := by
  refine measurable_pi_iff.2 fun μ => measurable_pi_iff.2 fun y => ?_
  unfold cut
  split_ifs
  · exact (measurable_pi_apply y).comp (measurable_pi_apply μ)
  · exact measurable_const

/-- The parts of a field below the threshold on `Y_0(𝐃)` on the bonds of the domains and of the marked factors. -/
lemma FluctData.small_parts (ht : 0 < t) (𝔊' : Finset Gm) (D : Finset (Finset (scaleGrid S n).Idx)) {A : Fd N S n}
    (hA : ∀ μ y, A μ y ∈ G.lie) (hs : ∀ b ∈ S₀ S n Sb (d.Y0 𝔊' D), ‖A b.1 b.2‖ < t) :
    (∀ Y ∈ D, cut (S₀ S n Sb Y) A ∈ SmallFd G (S₀ S n Sb Y) t) ∧
      ∀ g ∈ 𝔊', cut (S₀ S n Sb (d.D g)) A ∈ SmallFd G (S₀ S n Sb (d.D g)) t := by
  have hsub : ∀ Y ∈ D, Y ⊆ d.Y0 𝔊' D := fun Y hY c hc => Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨Y, hY, hc⟩)
  have hsub' : ∀ g ∈ 𝔊', d.D g ⊆ d.Y0 𝔊' D := fun g hg c hc =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨g, hg, hc⟩)
  exact ⟨fun Y hY => cut_small ht (hsub Y hY) hA hs, fun g hg => cut_small ht (hsub' g hg) hA hs⟩

/-- The term is Borel in the field. -/
theorem FluctData.actTerm_meas (ht : 0 < t) (𝔊' : Finset Gm) {l : Pr} (hl : l ∈ 𝓛)
    {D : Finset (Finset (scaleGrid S n).Idx)} (hD : ∀ Y ∈ D, Meets Λ Y) {g₂ K : ℝ} {𝔠 : Fd N S n → ℂ}
    (h𝔠 : IsFactor d 𝔊' D g₂ 𝔠 K) : LieMeas (G := G) (d.actTerm 𝔊' l D 𝔠) := by
  refine ⟨fun A => 𝔠 A • ((∏ Y ∈ D, (Complex.exp ((SmallFd G (S₀ S n Sb Y) t).indicator (d.V Y l) (cut (S₀ S n Sb Y) A)) - 1)) •
    ∏ g ∈ 𝔊', (SmallFd G (S₀ S n Sb (d.D g)) t).indicator (d.X g l) (cut (S₀ S n Sb (d.D g)) A)), ?_, fun A hA => ?_⟩
  · refine h𝔠.meas.stronglyMeasurable.smul (StronglyMeasurable.smul (Measurable.stronglyMeasurable ?_) ?_)
    · exact Finset.measurable_prod _ fun Y hY =>
        (Complex.measurable_exp.comp ((d.V_meas Y (hD Y hY) l hl).comp (cut_measurable _))).sub_const 1
    · exact Finset.stronglyMeasurable_fun_prod _ fun g _ => (d.X_meas g l hl).comp_measurable (cut_measurable _)
  · by_cases hs : ∃ b ∈ S₀ S n Sb (d.Y0 𝔊' D), t ≤ ‖A b.1 b.2‖
    · show 𝔠 A • _ = 𝔠 A • _
      rw [h𝔠.zero A hA hs, zero_smul, zero_smul]
    · push Not at hs
      obtain ⟨h1, h2⟩ := d.small_parts ht 𝔊' D hA hs
      show 𝔠 A • ((∏ Y ∈ D, _) • ∏ g ∈ 𝔊', _) = _
      rw [Finset.prod_congr rfl fun Y hY => by rw [← Set.indicator_of_mem (h1 Y hY) (d.V Y l)],
        Finset.prod_congr rfl fun g hg => (Set.indicator_of_mem (h2 g hg) (d.X g l)).symm]

/-- The term is holomorphic in the parameters. -/
theorem FluctData.actTerm_holo (ht : 0 < t) (𝔊' : Finset Gm) {D : Finset (Finset (scaleGrid S n).Idx)}
    (hD : ∀ Y ∈ D, Meets Λ Y) {g₂ K : ℝ} {𝔠 : Fd N S n → ℂ} (h𝔠 : IsFactor d 𝔊' D g₂ 𝔠 K) {A : Fd N S n}
    (hA : ∀ μ y, A μ y ∈ G.lie) : AnalyticOnNhd ℂ (fun l => d.actTerm 𝔊' l D 𝔠 A) 𝓛 := by
  by_cases hs : ∃ b ∈ S₀ S n Sb (d.Y0 𝔊' D), t ≤ ‖A b.1 b.2‖
  · have e : (fun l => d.actTerm 𝔊' l D 𝔠 A) = fun _ => 0 := funext fun l => by
      unfold FluctData.actTerm; rw [h𝔠.zero A hA hs, zero_smul]
    rw [e]; exact fun _ _ => analyticAt_const
  · push Not at hs
    obtain ⟨h1, h2⟩ := d.small_parts ht 𝔊' D hA hs
    intro l hl
    have hV : AnalyticAt ℂ (fun l => d.mayer l D A) l := by
      unfold FluctData.mayer
      exact Finset.analyticAt_fun_prod _ fun Y hY => ((d.V_holo Y (hD Y hY) _ (h1 Y hY) l hl).cexp).sub analyticAt_const
    have hX : AnalyticAt ℂ (fun l => ∏ g ∈ 𝔊', d.X g l (cut (S₀ S n Sb (d.D g)) A)) l :=
      Finset.analyticAt_fun_prod _ fun g hg => d.X_holo g _ (h2 g hg) l hl
    have hc : AnalyticAt ℂ (fun _ : Pr => 𝔠 A) l := analyticAt_const
    exact hc.smul (hV.smul hX)

/-- The factor `K` of the bound of a term: `‖𝒳‖_sup·K_𝔠·∏_Y4e^{α₄}/R_Y`. -/
def FluctData.termBd (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t) (cA : ℝ) (𝔊' : Finset Gm)
    (D : Finset (Finset (scaleGrid S n).Idx)) (K : ℝ) : ℝ :=
  (∏ g ∈ 𝔊', d.Xs g) * K *
    ∏ Y ∈ D, (4 * Real.exp (alp4 cA E₀ ((S.L : ℝ) ^ S.mM)) / RY cA εV κ ((S.L : ℝ) ^ S.mM) (dn Y))

/-- **The cut-offs form a factor**, with `K = e^{-½γ₂r²#P}`, `r = ½t`. -/
theorem FluctData.cutF_factor (ht : 0 < t) {g₂ : ℝ} (hg₂ : 0 ≤ g₂) (𝔊' : Finset Gm)
    (D : Finset (Finset (scaleGrid S n).Idx)) (P : Finset (Bd S n)) :
    IsFactor d 𝔊' D g₂ (d.cutF 𝔊' D P) (Real.exp (-(1 / 2) * g₂ * (1 / 2 * t) ^ (2 : ℕ) * P.card)) where
  meas := by
    unfold FluctData.cutF
    refine Complex.measurable_ofReal.comp (Measurable.mul ?_ ?_)
    · exact Finset.measurable_prod _ fun b _ => (d.χ_meas b).comp ((measurable_pi_apply b.2).comp (measurable_pi_apply b.1))
    · exact Finset.measurable_prod _ fun b _ =>
        ((d.χ_meas b).comp ((measurable_pi_apply b.2).comp (measurable_pi_apply b.1))).const_sub 1
  nonneg := (Real.exp_pos _).le
  zero := fun A hA ⟨b, hb, hbt⟩ => by
    unfold FluctData.cutF
    rw [Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩) (d.χ_zero b _ (hA _ _) hbt), zero_mul,
      Complex.ofReal_zero]
  bd := fun A hA => by
    have h1 : ∀ b ∈ P, 1 - d.χ b (A b.1 b.2) ≤
        Real.exp (1 / 2 * g₂ * (N * hs2 (A b.1 b.2)) - 1 / 2 * g₂ * (1 / 2 * t) ^ (2 : ℕ)) := fun b _ => by
      by_cases hb : ‖A b.1 b.2‖ < 1 / 2 * t
      · rw [d.χ_one b _ (hA _ _) hb, sub_self]; exact (Real.exp_pos _).le
      · have h2 := pow_le_pow_left₀ (by linarith only [ht]) (not_lt.1 hb) 2
        have h3 := mul_le_mul_of_nonneg_left (h2.trans (norm_sq_le_hs2 _)) (show 0 ≤ 1 / 2 * g₂ by linarith only [hg₂])
        refine (sub_le_self _ (d.χ_nonneg b _)).trans (Real.one_le_exp (by linarith only [h3]))
    have h4 : ∏ b ∈ P, (1 - d.χ b (A b.1 b.2)) ≤ Real.exp (-(1 / 2) * g₂ * (1 / 2 * t) ^ (2 : ℕ) * P.card) *
        Real.exp (1 / 2 * (N * g₂) * nrm2 A) := by
      refine (Finset.prod_le_prod₀ (fun b _ => sub_nonneg.2 (d.χ_le b _)) h1).trans ?_
      rw [← Real.exp_sum, ← Real.exp_add, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
        ← Finset.mul_sum]
      refine Real.exp_le_exp.2 ?_
      have h5 : ∑ b ∈ P, hs2 (A b.1 b.2) ≤ nrm2 A := Finset.sum_le_univ_sum_of_nonneg fun b => hs2_nonneg _
      have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 1 / 2 * g₂ * N by positivity)
      linarith only [h6]
    have h7 : 0 ≤ ∏ b ∈ P, (1 - d.χ b (A b.1 b.2)) := Finset.prod_nonneg fun b _ => sub_nonneg.2 (d.χ_le b _)
    have h8 : ∏ b ∈ Finset.univ.filter (· ∈ S₀ S n Sb (d.Y0 𝔊' D)), d.χ b (A b.1 b.2) ≤ 1 :=
      Finset.prod_le_one₀ (fun b _ => d.χ_nonneg b _) fun b _ => d.χ_le b _
    have h9 : 0 ≤ ∏ b ∈ Finset.univ.filter (· ∈ S₀ S n Sb (d.Y0 𝔊' D)), d.χ b (A b.1 b.2) :=
      Finset.prod_nonneg fun b _ => d.χ_nonneg b _
    unfold FluctData.cutF
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h9 h7)]
    exact (mul_le_of_le_one_left h7 h8).trans h4

end Data

/-! ### The lemma -/

section Lemma

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)}
  {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
  [NormOneClass 𝔸] [CompleteSpace 𝔸] {Gm : Type*} {κ E₀ εV t : ℝ} (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t)
  {Z : Finset (scaleGrid S n).Idx}

/-- **`f_{𝐃,P,𝔠}(s)`** (`lem:activity-term`) at the quadruple `q`, with the source `r`. -/
def ActStep.fDP (Z : Finset (scaleGrid S n).Idx) (𝔊' : Finset Gm) (D : Finset (Finset (scaleGrid S n).Idx))
    (𝔠 : Fd N S n → ℂ) (s : (scaleGrid S (n + 1)).Idx → ℂ) (q : Quad (TT) N) (r : Cix hG (A.u₀ Sb Z) → ℂ) (l : Pr) : 𝔸 :=
  A.fI Sb Z s q r (d.actTerm 𝔊' l D 𝔠)

variable {cA CA Cr : ℝ} (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr)
  {W : Finset (scaleGrid S (n + 1)).Idx} (hW : coarseSet S hj Z ⊆ W) {κ' : ℝ} (hκ' : 0 ≤ κ')
  (hκM : 2 ^ 17 * κ' ≤ F.δI * (S.L : ℝ) ^ S.mM)
  (hexp : CA * Real.exp (32 * κ') * Real.exp (-cA * (S.L : ℝ) ^ S.mM) ≤ cA * (((S.L : ℝ) ^ S.mM) ^ (4 : ℕ))⁻¹)
  {U : Config N (SequenceAverages.N0 (TT))} (hU : ∀ μ x, U μ x ∈ G.carrier) (hSb : Sb ⊆ bStarO S n)
  (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ) (hκ1 : 1 ≤ κ) (hεV : 0 < εV) (ht : 0 < t)
  (hεA : 2 * εV * ((S.L : ℝ) ^ S.mM) ^ (8 : ℕ) ≤ cA)
  {𝔊' : Finset Gm} {D : Finset (Finset (scaleGrid S n).Idx)} (hD : ∀ Y ∈ D, Meets Λ Y)

include A hc hκ hκ1 hεV ht hεA hD in
/-- The step D for the term with the factor `𝔠`. -/
lemma actTerm_grow {l : Pr} (hl : l ∈ 𝓛) {𝔠 : Fd N S n → ℂ} {K : ℝ}
    (h𝔠 : IsFactor d 𝔊' D (gam2 cA ((S.L : ℝ) ^ S.mM)) 𝔠 K) :
    Grow (G := G) (d.actTerm 𝔊' l D 𝔠) (d.termBd cA 𝔊' D K) (alpG N cA ((S.L : ℝ) ^ S.mM)) := fun B hB =>
  d.actTerm_le (by omega) A.side_ge hκ hκ1 hεV ht hc.1 hεA 𝔊' hl D hD h𝔠.nonneg hB (h𝔠.zero B hB) (h𝔠.bd B hB)

include hc hW hκ' hκM hexp hU hSb hκ hκ1 hεV ht hεA hD in
/-- **`eq:activity-term-general`** (`lem:activity-term`): for `|s| ≤ e^{κ_1 + 1}`, `κ' = κ_1 + 1`, with a source `r`. -/
theorem activity_term_general {s : (scaleGrid S (n + 1)).Idx → ℂ} (hs0 : ∀ C, C ∉ W → s C = 0)
    (hs : ∀ C, C ∉ coarseSet S hj Z → ‖s C‖ ≤ Real.exp κ') {w : QuadCoord hG (S := TT)} (hw : A.AdmT W CA U w)
    {l : Pr} (hl : l ∈ 𝓛) {𝔠 : Fd N S n → ℂ} {K : ℝ} (h𝔠 : IsFactor d 𝔊' D (gam2 cA ((S.L : ℝ) ^ S.mM)) 𝔠 K)
    (r : Cix hG (A.u₀ Sb Z) → ℂ) :
    ‖A.fDP d Z 𝔊' D 𝔠 s (pt hG U w) r l‖ ≤
      d.termBd cA 𝔊' D K * Real.exp Z.card * Real.exp (Cr * (nsq (reV r) + nsq (imV r))) :=
  A.fI_le hc hW hκ' hκM hexp hU hSb hs0 hs hw (d.actTerm_meas ht 𝔊' hl hD h𝔠)
    (actTerm_grow A d hc hκ hκ1 hεV ht hεA hD hl h𝔠) r

include hc hW hκ' hκM hexp hU hSb hκ hκ1 hεV ht hεA hD in
/-- **`eq:activity-term`** (`lem:activity-term`). -/
theorem activity_term (P : Finset (Bd S n)) {s : (scaleGrid S (n + 1)).Idx → ℂ} (hs0 : ∀ C, C ∉ W → s C = 0)
    (hs : ∀ C, C ∉ coarseSet S hj Z → ‖s C‖ ≤ Real.exp κ') {w : QuadCoord hG (S := TT)} (hw : A.AdmT W CA U w)
    {l : Pr} (hl : l ∈ 𝓛) :
    ‖A.fDP d Z 𝔊' D (d.cutF 𝔊' D P) s (pt hG U w) 0 l‖ ≤ (∏ g ∈ 𝔊', d.Xs g) * Real.exp Z.card *
      Real.exp (-(1 / 2) * gam2 cA ((S.L : ℝ) ^ S.mM) * (1 / 2 * t) ^ (2 : ℕ) * P.card) *
        ∏ Y ∈ D, (4 * Real.exp (alp4 cA E₀ ((S.L : ℝ) ^ S.mM)) / RY cA εV κ ((S.L : ℝ) ^ S.mM) (dn Y)) := by
  have hg₂ : 0 ≤ gam2 cA ((S.L : ℝ) ^ S.mM) := mul_nonneg hc.1.le (by positivity)
  refine (activity_term_general A d hc hW hκ' hκM hexp hU hSb hκ hκ1 hεV ht hεA hD hs0 hs hw hl
    (d.cutF_factor ht hg₂ 𝔊' D P) 0).trans (le_of_eq ?_)
  have h0 : nsq (reV (0 : Cix hG (A.u₀ Sb Z) → ℂ)) + nsq (imV (0 : Cix hG (A.u₀ Sb Z) → ℂ)) = 0 := by
    simp [nsq, reV, imV]
  rw [h0, mul_zero, Real.exp_zero, mul_one, FluctData.termBd]
  ring

include hc hW hκ' hκM hexp hU hSb hκ hκ1 hεV ht hεA hD in
/-- **The holomorphy of `lem:activity-term`** in `(s, λ)`, `|s| < e^{κ_1 + 1}`, `λ ∈ 𝓛`; the forms of the quadruple may depend
holomorphically on `λ` at a fixed gauge field. -/
theorem activity_term_analytic [FiniteDimensional ℂ Pr] (h𝓛 : IsOpen 𝓛) {w : Pr → QuadCoord hG (S := TT)}
    (hw : AnalyticOnNhd ℂ w 𝓛) (hadm : ∀ l ∈ 𝓛, A.AdmT W CA U (w l)) {𝔠 : Fd N S n → ℂ} {K : ℝ}
    (h𝔠 : IsFactor d 𝔊' D (gam2 cA ((S.L : ℝ) ^ S.mM)) 𝔠 K) {O : Set (((scaleGrid S (n + 1)).Idx → ℂ) × Pr)}
    (hO : O = {p | (∀ C ∈ W, C ∉ coarseSet S hj Z → ‖p.1 C‖ < Real.exp κ') ∧ p.2 ∈ 𝓛})
    {r : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr → Cix hG (A.u₀ Sb Z) → ℂ} {ϱ : ℝ}
    (hr : ∀ p ∈ O, nsq (reV (r p)) + nsq (imV (r p)) ≤ ϱ) (hra : ∀ i, AnalyticOnNhd ℂ (fun p => r p i) O) :
    AnalyticOnNhd ℂ (fun p => A.fDP d Z 𝔊' D 𝔠 (A.ext0 Z W p.1) (pt hG U (w p.2)) (r p) p.2) O :=
  A.fI_analytic hc hW hκ' hκM hexp hU hSb h𝓛 hw hadm (Φ := fun l => d.actTerm 𝔊' l D 𝔠)
    (fun _ hl => d.actTerm_meas ht 𝔊' hl hD h𝔠) (fun _ hl => actTerm_grow A d hc hκ hκ1 hεV ht hεA hD hl h𝔠)
    (fun _ hB => d.actTerm_holo ht 𝔊' hD h𝔠 hB) hO hr hra

include hc hW hκ' hκM hexp hU hSb hκ hκ1 hεV hεA hD in
/-- **The continuity of `lem:activity-term`** in a parameter `h` of the potentials, the marked factors, the factor `𝔠`, and the
threshold, at a fixed quadruple, uniformly for `s` in compact subsets of the polydisc. -/
theorem activity_term_continuous {H : Type*} [TopologicalSpace H] [FirstCountableTopology H] {th : H → ℝ}
    (hth : ∀ h, 0 < th h) (dh : ∀ h, FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV (th h)) {h₀ : H}
    (hDg : ∀ h g, (dh h).D g = (dh h₀).D g) (hXs : ∀ h g, (dh h).Xs g = (dh h₀).Xs g)
    {w : QuadCoord hG (S := TT)} (hw : A.AdmT W CA U w) {l : Pr} (hl : l ∈ 𝓛) {𝔠 : H → Fd N S n → ℂ} {K : ℝ}
    (h𝔠 : ∀ h, IsFactor (dh h) 𝔊' D (gam2 cA ((S.L : ℝ) ^ S.mM)) (𝔠 h) K)
    (h𝔠c : ∀ᵐ x ∂(volume : Measure (Cix hG (A.u₀ Sb Z) → ℝ)),
      Tendsto (fun h => 𝔠 h (A.fld Sb Z x)) (𝓝 h₀) (𝓝 (𝔠 h₀ (A.fld Sb Z x))))
    (hVc : ∀ Y ∈ D, ∀ B : Fd N S n, (∀ᶠ h in 𝓝 h₀, B ∈ SmallFd G (S₀ S n Sb Y) (th h)) →
      Tendsto (fun h => (dh h).V Y l B) (𝓝 h₀) (𝓝 ((dh h₀).V Y l B)))
    (hXc : ∀ g ∈ 𝔊', ∀ B : Fd N S n, (∀ᶠ h in 𝓝 h₀, B ∈ SmallFd G (S₀ S n Sb ((dh h₀).D g)) (th h)) →
      Tendsto (fun h => (dh h).X g l B) (𝓝 h₀) (𝓝 ((dh h₀).X g l B)))
    {Ks : Set ((scaleGrid S (n + 1)).Idx → ℂ)} (hKs : IsCompact Ks)
    (hKs' : Ks ⊆ {s | ∀ C ∈ W, C ∉ coarseSet S hj Z → ‖s C‖ < Real.exp κ'}) :
    TendstoUniformlyOn (fun h s => A.fDP (dh h) Z 𝔊' D (𝔠 h) (A.ext0 Z W s) (pt hG U w) 0 l)
      (fun s => A.fDP (dh h₀) Z 𝔊' D (𝔠 h₀) (A.ext0 Z W s) (pt hG U w) 0 l) (𝓝 h₀) Ks := by
  have hbd : ∀ h K, (dh h).termBd cA 𝔊' D K = (dh h₀).termBd cA 𝔊' D K := fun h K => by
    unfold FluctData.termBd
    rw [Finset.prod_congr rfl fun g _ => hXs h g]
  have hY0 : ∀ h, (dh h).Y0 𝔊' D = (dh h₀).Y0 𝔊' D := fun h => by
    unfold FluctData.Y0
    exact congrArg _ (Finset.biUnion_congr rfl fun g _ => hDg h g)
  have hgr : ∀ h, Grow (G := G) ((dh h).actTerm 𝔊' l D (𝔠 h)) ((dh h₀).termBd cA 𝔊' D K)
      (alpG N cA ((S.L : ℝ) ^ S.mM)) := fun h => by
    rw [← hbd h]; exact actTerm_grow A (dh h) hc hκ hκ1 hεV (hth h) hεA hD hl (h𝔠 h)
  refine A.fI_tendsto hc hW hκ' hκM hexp hU hSb hw
    (Eventually.of_forall fun h => ⟨(dh h).actTerm_meas (hth h) 𝔊' hl hD (h𝔠 h), hgr h⟩)
    ((dh h₀).actTerm_meas (hth h₀) 𝔊' hl hD (h𝔠 h₀)) (hgr h₀) ?_ hKs hKs'
  filter_upwards [h𝔠c] with x hx
  obtain ⟨B, hB⟩ : ∃ B, B = A.fld Sb Z x := ⟨_, rfl⟩
  have hBl : ∀ μ y, B μ y ∈ G.lie := fun μ y => by rw [hB]; exact A.fld_lie x μ y
  rw [← hB] at hx ⊢
  by_cases h0 : 𝔠 h₀ B = 0
  · -- the term is at most a constant times the factor
    have e0 : (dh h₀).actTerm 𝔊' l D (𝔠 h₀) B = 0 := by unfold FluctData.actTerm; rw [h0, zero_smul]
    rw [e0]
    rw [h0] at hx
    have hle : ∀ h, ‖(dh h).actTerm 𝔊' l D (𝔠 h) B‖ ≤
        ‖𝔠 h B‖ * ((dh h₀).termBd cA 𝔊' D 1 * Real.exp (1 / 2 * alpG N cA ((S.L : ℝ) ^ S.mM) * nrm2 B)) := fun h => by
      have hg₂ : 0 ≤ gam2 cA ((S.L : ℝ) ^ S.mM) := mul_nonneg hc.1.le (by positivity)
      have h1 := (dh h).actTerm_le (by omega) A.side_ge hκ hκ1 hεV (hth h) hc.1 hεA 𝔊' hl D hD (norm_nonneg (𝔠 h B)) hBl
        ((h𝔠 h).zero B hBl) (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by
          have := nrm2_nonneg B; positivity)))
      refine h1.trans (le_of_eq ?_)
      rw [← hbd h, FluctData.termBd]; ring
    refine squeeze_zero_norm hle ?_
    have h2 := hx.norm.mul_const ((dh h₀).termBd cA 𝔊' D 1 * Real.exp (1 / 2 * alpG N cA ((S.L : ℝ) ^ S.mM) * nrm2 B))
    rwa [norm_zero, zero_mul] at h2
  · -- the field is below the thresholds near `h₀`
    have hne : ∀ᶠ h in 𝓝 h₀, 𝔠 h B ≠ 0 := hx.eventually_ne h0
    have hsm : ∀ᶠ h in 𝓝 h₀, (∀ Y ∈ D, cut (S₀ S n Sb Y) B ∈ SmallFd G (S₀ S n Sb Y) (th h)) ∧
        ∀ g ∈ 𝔊', cut (S₀ S n Sb ((dh h₀).D g)) B ∈ SmallFd G (S₀ S n Sb ((dh h₀).D g)) (th h) := by
      filter_upwards [hne] with h hh
      have h1 : ∀ b ∈ S₀ S n Sb ((dh h).Y0 𝔊' D), ‖B b.1 b.2‖ < th h := fun b hb => not_le.1 fun hle =>
        hh ((h𝔠 h).zero B hBl ⟨b, hb, hle⟩)
      have h2 := (dh h).small_parts (hth h) 𝔊' D hBl h1
      refine ⟨h2.1, fun g hg => ?_⟩
      have h3 := h2.2 g hg
      rwa [hDg h g] at h3
    unfold FluctData.actTerm FluctData.mayer
    refine hx.smul (Tendsto.smul (tendsto_finsetProd _ fun Y hY => ?_) (tendsto_finsetProd _ fun g hg => ?_))
    · exact ((Complex.continuous_exp.tendsto _).comp (hVc Y hY _ (hsm.mono fun h hh => hh.1 Y hY))).sub_const 1
    · have h3 := hXc g hg _ (hsm.mono fun h hh => hh.2 g hg)
      refine h3.congr fun h => ?_
      rw [hDg h g]

end Lemma

end WalkFamilies
end CoreLean

end
