/-
`lem:threshold-differences` of BALABAN_CORE.tex at the step: the activities for two thresholds `𝗍' ≤ 𝗍''`.

* `actHc_congr_data`: an activity depends on the integrands only;
* `cut_factor_diff`: the difference of the cut-off factors is a factor with `K = w = e^{-¼γ₂r'²}`, `r' = ½𝗍'`;
* `actH_threshold` ((i)): `|𝖧''(Z) - 𝖧'(Z)| ≤ 2¹¹ε_Δe^{-(5/4)κd(Z)}`, `ε_Δ = e^{-¼γ₂r'²}ε'_H`;
* `Eh_threshold` ((ii)): `|𝖤''(X) - 𝖤'(X)| ≤ 2¹³C₇ε_Δe^{-(κ' - κ₂)d(X)}`, for every rate `κ₂ ≤ κ' ≤ (5/4)κ`;
* `actH_free` ((iii)): the bound of the activities without potentials.

The rate `(5/4)κ` contains the core's `(11/10)κ`. The lower bound `½𝗍'' ≤ 𝗍'` of the core is not needed.
-/
module

public import CoreLean.ThresholdCutoff
public import CoreLean.StepActLin
public import CoreLean.StepActMeanW

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid

variable {N : ℕ} [NeZero N]

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)}
  {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr}
  {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] {Gm : Type*} {κ E₀ εV t t' : ℝ}

/-- **An activity depends on the integrands only.** -/
theorem actHc_congr_data {t₁ t₂ ε₁ ε₂ : ℝ} (d₁ : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ ε₁ t₁) (d₂ : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ ε₂ t₂)
    {𝔊' : Finset Gm} (hY : d₁.Y0 𝔊' = d₂.Y0 𝔊') (Z : Finset (scaleGrid S (n + 1)).Idx)
    {𝔠₁ 𝔠₂ : Finset (Finset (scaleGrid S n).Idx) → Finset (Bd S n) → Fd N S n → ℂ}
    (r : ∀ Z₀ : Finset (scaleGrid S n).Idx, ((scaleGrid S (n + 1)).Idx → ℂ) → Pr → Cix hG (A.u₀ Sb Z₀) → ℂ)
    (q : Quad (TT) N) (l : Pr) (h : ∀ D P, d₁.actTerm 𝔊' l D (𝔠₁ D P) = d₂.actTerm 𝔊' l D (𝔠₂ D P)) :
    A.actHc d₁ 𝔊' Z 𝔠₁ r q l = A.actHc d₂ 𝔊' Z 𝔠₂ r q l := by
  have hZ0 : d₁.Z0 𝔊' = d₂.Z0 𝔊' := by unfold FluctData.Z0; rw [hY]
  have hp : d₁.pairs hj 𝔊' Z = d₂.pairs hj 𝔊' Z := by unfold FluctData.pairs; rw [hY, hZ0]
  have e : A.fPair d₁ 𝔊' Z 𝔠₁ r q l = A.fPair d₂ 𝔊' Z 𝔠₂ r q l := by
    funext D P s
    rw [fPair_eq, fPair_eq, hZ0, h]
  unfold ActStep.actHc FluctData.actSum
  rw [hp, hZ0, e]

omit [NeZero N] in
lemma Y0_empty {t₁ t₂ ε₁ ε₂ : ℝ} (d₁ : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ ε₁ t₁) (d₂ : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ ε₂ t₂) :
    d₁.Y0 ∅ = d₂.Y0 ∅ := funext fun D => by
  unfold FluctData.Y0; rw [Finset.biUnion_empty, Finset.biUnion_empty]

/-- `w = e^{-¼γ₂r'²}`, `r' = ½𝗍'`. -/
def wT (cA M t' : ℝ) : ℝ := Real.exp (-(1 / 4) * gam2 cA M * (1 / 2 * t') ^ (2 : ℕ))

variable (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t) (d' : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t')

/-- **The difference of the cut-off factors** of two thresholds. -/
theorem cut_factor_diff (hn : n ≤ S.k) (hM : 6 ≤ (S.L : ℝ) ^ S.mM) (ht' : 0 < t') (htt : t' ≤ t) {cA : ℝ} (hcA : 0 ≤ cA)
    {D : Finset (Finset (scaleGrid S n).Idx)} (hD : ∀ Y ∈ D, Meets Λ Y) {P : Finset (Bd S n)}
    (hP : ∀ b ∈ P, b ∉ S₀ S n Sb (d.Y0 ∅ D)) :
    IsFactor d ∅ D (gam2 cA ((S.L : ℝ) ^ S.mM)) (fun B => d.cutF ∅ D P B - d'.cutF ∅ D P B)
      (wT cA ((S.L : ℝ) ^ S.mM) t' * wT cA ((S.L : ℝ) ^ S.mM) t' ^ P.card *
        ∏ Y ∈ D, (1 + 2 ^ 12 * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ) * (1 + dn Y))) := by
  have ht : 0 < t := ht'.trans_le htt
  have hg₂ : 0 ≤ gam2 cA ((S.L : ℝ) ^ S.mM) := mul_nonneg hcA (by positivity)
  have f1 := d.cutF_factor ht hg₂ ∅ D P
  have f2 := d'.cutF_factor ht' hg₂ ∅ D P
  have hY := Y0_empty d' d
  have hc : ∀ Y ∈ D, 0 ≤ dn Y := fun Y _ => dn_nonneg Y
  have hprod : 0 ≤ ∏ Y ∈ D, (1 + 2 ^ 12 * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ) * (1 + dn Y)) := Finset.prod_nonneg fun Y hY => by
    have := hc Y hY; positivity
  have hw : 0 < wT cA ((S.L : ℝ) ^ S.mM) t' := Real.exp_pos _
  refine ⟨f1.meas.sub f2.meas, mul_nonneg (mul_nonneg hw.le (pow_nonneg hw.le _)) hprod, fun B hB hb => ?_, fun B hB => ?_⟩
  · obtain ⟨b, hb1, hb2⟩ := hb
    show d.cutF ∅ D P B - d'.cutF ∅ D P B = 0
    rw [f1.zero B hB ⟨b, hb1, hb2⟩, f2.zero B hB ⟨b, by rw [hY]; exact hb1, htt.trans hb2⟩, sub_zero]
  · obtain ⟨Yb, hYb⟩ : ∃ Yb : Finset (Bd S n), Yb = Finset.univ.filter (· ∈ S₀ S n Sb (d.Y0 ∅ D)) := ⟨_, rfl⟩
    have hdis : Disjoint Yb P := Finset.disjoint_left.2 fun b hb hb' => by
      rw [hYb] at hb; exact hP b hb' (Finset.mem_filter.1 hb).2
    have h1 := Threshold.cutoff_difference (x := fun b : Bd S n => ‖B b.1 b.2‖) (r := 1 / 2 * t') (γ := gam2 cA ((S.L : ℝ) ^ S.mM))
      Yb P hdis (χ₁ := fun b => d'.χ b (B b.1 b.2)) (χ₂ := fun b => d.χ b (B b.1 b.2)) (fun b => d'.χ_nonneg b _)
      (fun b => d'.χ_le b _) (fun b => d.χ_nonneg b _) (fun b => d.χ_le b _) (fun b h => d'.χ_one b _ (hB _ _) h)
      (fun b h => d.χ_one b _ (hB _ _) (h.trans_le (by linarith only [htt]))) (by linarith only [ht']) hg₂ fun b => norm_nonneg _
    have e : ‖d.cutF ∅ D P B - d'.cutF ∅ D P B‖ = |(∏ b ∈ Yb, d.χ b (B b.1 b.2)) * ∏ b ∈ P, (1 - d.χ b (B b.1 b.2)) -
        (∏ b ∈ Yb, d'.χ b (B b.1 b.2)) * ∏ b ∈ P, (1 - d'.χ b (B b.1 b.2))| := by
      unfold FluctData.cutF
      rw [hY, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hYb]
    show ‖d.cutF ∅ D P B - d'.cutF ∅ D P B‖ ≤ _
    rw [e]
    refine h1.trans ?_
    -- the number of the bonds
    have h2 : (Yb.card : ℝ) + 1 ≤ ∏ Y ∈ D, (1 + 2 ^ 12 * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ) * (1 + dn Y)) := by
      refine Threshold.one_add_le_prod D (fun Y => 2 ^ 12 * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ) * (1 + dn Y)) (fun Y => ?_) ?_
      · have := dn_nonneg Y; positivity
      · have h3 := card_S₀_le S hn hM Sb (d.Y0 ∅ D)
        rw [hYb]
        refine h3.trans ?_
        have h4 : ((d.Y0 ∅ D).card : ℝ) ≤ ∑ Y ∈ D, 2 ^ 9 * (1 + dn Y) := by
          have h5 : (d.Y0 ∅ D).card ≤ ∑ Y ∈ D, Y.card := by
            unfold FluctData.Y0; rw [Finset.biUnion_empty, Finset.union_empty]; exact Finset.card_biUnion_le
          have h5' : ((d.Y0 ∅ D).card : ℝ) ≤ ∑ Y ∈ D, (Y.card : ℝ) := by exact_mod_cast h5
          exact h5'.trans <| Finset.sum_le_sum fun Y hY => card_le_dn (hD Y hY).1
        have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 8 * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ) by positivity)
        refine h6.trans (le_of_eq ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun Y _ => by ring
    -- the exponents
    have h7 : ∑ b ∈ Yb ∪ P, ‖B b.1 b.2‖ ^ (2 : ℕ) ≤ N * nrm2 B := by
      refine (Finset.sum_le_sum fun b _ => norm_sq_le_hs2 (B b.1 b.2)).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun b => hs2_nonneg _) (Nat.cast_nonneg _)
    have h8 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ gam2 cA ((S.L : ℝ) ^ S.mM) / 2 by linarith only [hg₂])
    have h9 : Real.exp (-(gam2 cA ((S.L : ℝ) ^ S.mM) * (1 / 2 * t') ^ 2 / 4)) *
        Real.exp (gam2 cA ((S.L : ℝ) ^ S.mM) / 2 * ∑ b ∈ Yb ∪ P, ‖B b.1 b.2‖ ^ 2) *
          Real.exp (-(gam2 cA ((S.L : ℝ) ^ S.mM) / 4 * (1 / 2 * t') ^ 2 * P.card)) ≤
        wT cA ((S.L : ℝ) ^ S.mM) t' * wT cA ((S.L : ℝ) ^ S.mM) t' ^ P.card *
          Real.exp (1 / 2 * (N * gam2 cA ((S.L : ℝ) ^ S.mM)) * nrm2 B) := by
      unfold wT
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith only [h8])
    refine (mul_le_mul h2 h9 (by positivity) hprod).trans (le_of_eq ?_)
    ring

/-! ### (i) -/

variable [NormOneClass 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℂ Pr] {cA CA Cr : ℝ}
  (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr) (hcond : ActCond F S cA CA κ εV t)
  {U : Config N (SequenceAverages.N0 (TT))} (hU : ∀ μ x, U μ x ∈ G.carrier) (hSb : Sb ⊆ bStarO S n) (h𝓛 : IsOpen 𝓛)
  {w : Pr → QuadCoord hG (S := TT)} (hw : AnalyticOnNhd ℂ w 𝓛)
  (hV : d'.V = d.V) (ht' : 0 < t') (htt : t' ≤ t)

omit [NeZero N] in
lemma epsH_mono {cA E₀ εV κ L M w w' : ℝ} (h : w ≤ w') : epsH cA E₀ εV κ L M w ≤ epsH cA E₀ εV κ L M w' := by
  unfold epsH
  refine (add_le_add_iff_left _).2 (mul_le_mul_of_nonneg_left h ?_)
  positivity

include hc hcond hU hSb h𝓛 hw hV ht' htt in
/-- **`lem:threshold-differences`(i).** -/
theorem actH_threshold {Z : Finset (scaleGrid S (n + 1)).Idx} (hZ : (scaleGrid S (n + 1)).Conn Z)
    (hadm : ∀ l ∈ 𝓛, A.AdmT Z CA U (w l))
    (hsmall : 2 ^ 9 * epsH cA E₀ εV κ S.L ((S.L : ℝ) ^ S.mM) (wT cA ((S.L : ℝ) ^ S.mM) t') ≤ 1) {l : Pr} (hl : l ∈ 𝓛) :
    ‖A.actH d ∅ Z (pt hG U (w l)) l - A.actH d' ∅ Z (pt hG U (w l)) l‖ ≤
      2 ^ 11 * (wT cA ((S.L : ℝ) ^ S.mM) t' * epsH cA E₀ εV κ S.L ((S.L : ℝ) ^ S.mM) (wT cA ((S.L : ℝ) ^ S.mM) t')) *
        Real.exp (-(5 / 4 * κ * (scaleGrid S (n + 1)).d Z ∅)) := by
  have hg₂ : 0 ≤ gam2 cA ((S.L : ℝ) ^ S.mM) := mul_nonneg hc.1.le (by positivity)
  have h0 : ∀ Z₀ : Finset (scaleGrid S n).Idx, nsq (reV (0 : Cix hG (A.u₀ Sb Z₀) → ℂ)) +
      nsq (imV (0 : Cix hG (A.u₀ Sb Z₀) → ℂ)) = 0 := fun Z₀ => by simp [nsq, reV, imV]
  have hw0 : 0 < wT cA ((S.L : ℝ) ^ S.mM) t' := Real.exp_pos _
  have hfac : ∀ p ∈ d.pairs hj ∅ Z, IsFactor d ∅ p.1 (gam2 cA ((S.L : ℝ) ^ S.mM))
      (fun B => d.cutF ∅ p.1 p.2 B - d'.cutF ∅ p.1 p.2 B)
      (wT cA ((S.L : ℝ) ^ S.mM) t' * wT cA ((S.L : ℝ) ^ S.mM) t' ^ p.2.card *
        ∏ Y ∈ p.1, (1 + 2 ^ 12 * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ) * (1 + dn Y))) := fun p hp =>
    cut_factor_diff d d' (Nat.le_of_succ_le hj) A.side_ge ht' htt hc.1.le (Finset.mem_filter.1 hp).2.1
      fun b hb => ((Finset.mem_filter.1 hp).2.2.1 b hb).2
  -- the activity for the lower threshold with the data of the upper one
  have e1 : A.actH d' ∅ Z (pt hG U (w l)) l = A.actHc d ∅ Z (d'.cutF ∅) (fun _ _ _ => 0) (pt hG U (w l)) l :=
    actHc_congr_data A d' d (Y0_empty d' d) Z _ _ l fun D P => funext fun B => by
      unfold FluctData.actTerm FluctData.mayer
      rw [hV, Finset.prod_empty, Finset.prod_empty]
  have hf' : ∀ p ∈ d.pairs hj ∅ Z, IsFactor d ∅ p.1 (gam2 cA ((S.L : ℝ) ^ S.mM)) (d'.cutF ∅ p.1 p.2)
      (Real.exp (-(1 / 2) * gam2 cA ((S.L : ℝ) ^ S.mM) * (1 / 2 * t') ^ (2 : ℕ) * p.2.card)) := fun p _ => by
    have h := d'.cutF_factor ht' hg₂ ∅ p.1 p.2
    refine ⟨h.meas, h.nonneg, fun B hB ⟨b, hb1, hb2⟩ => h.zero B hB ⟨b, ?_, htt.trans hb2⟩, h.bd⟩
    rw [Y0_empty d' d]; exact hb1
  have e2 : A.actHc d ∅ Z (fun D P B => d.cutF ∅ D P B - d'.cutF ∅ D P B) (fun _ _ _ => 0) (pt hG U (w l)) l =
      A.actHc d ∅ Z (d.cutF ∅) (fun _ _ _ => 0) (pt hG U (w l)) l +
        (-1 : ℂ) • A.actHc d ∅ Z (d'.cutF ∅) (fun _ _ _ => 0) (pt hG U (w l)) l :=
    actHc_lin A hc hcond hU hSb h𝓛 hw hadm d d d rfl rfl (r := fun _ _ _ => 0) (fun Z₀ _ => ⟨0, fun _ _ => (h0 Z₀).le⟩)
      (fun _ _ _ => analyticOnNhd_const) (fun p hp => ⟨_, hfac p hp⟩)
      (fun p _ => ⟨_, d.cutF_factor hcond.t0 hg₂ ∅ p.1 p.2⟩) (fun p hp => ⟨_, hf' p hp⟩) hl fun p _ B _ => by
        unfold FluctData.actTerm
        rw [sub_smul, neg_one_smul, ← sub_eq_add_neg]
  rw [neg_one_smul, ← sub_eq_add_neg, ← e1] at e2
  have h := actHc_le A d hc hcond hU hSb h𝓛 hZ hw hadm (𝔠 := fun D P B => d.cutF ∅ D P B - d'.cutF ∅ D P B)
    (r := fun _ _ _ => 0) (θ := 0) hw0.le hw0.le le_rfl zero_le_one hfac
    (fun Z₀ _ => ⟨0, by rw [mul_zero, zero_mul], fun _ _ => (h0 Z₀).le⟩) (fun _ _ _ => analyticOnNhd_const)
    (by rw [mul_zero, mul_zero, Real.exp_zero, one_mul, one_mul]; exact hsmall) hl
  rw [mul_zero, mul_zero, Real.exp_zero, one_mul, one_mul] at h
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq (by ring)))
  exact congrArg _ e2.symm

/-! ### (ii) -/

/-- The function `eq:polymer-logarithm` of the activities `𝖧(Z)`. -/
def ActStep.Eh (d : FluctData G S n Λ Sb 𝓛 ℂ Gm κ E₀ εV t) (q : Quad (TT) N) (l : Pr) (X : Finset (scaleGrid S (n + 1)).Idx) : ℂ :=
  TreeGraph.EX (PolymerGrid.incP (polyX Λ X)) Subtype.val (fun Z => A.actH d ∅ Z.1 q l) X

include hc hU hSb h𝓛 hw ht' htt in
/-- **`lem:threshold-differences`(ii)**, with a rate `κ' ∈ [κ₂, (5/4)κ]`. -/
theorem Eh_threshold (d : FluctData G S n Λ Sb 𝓛 ℂ Gm κ E₀ εV t) (d' : FluctData G S n Λ Sb 𝓛 ℂ Gm κ E₀ εV t')
    (hcond : ActCond F S cA CA κ εV t) (hV : d'.V = d.V)
    {X : Finset (scaleGrid S (n + 1)).Idx} (hadm : ∀ l ∈ 𝓛, A.AdmT X CA U (w l)) {κr : ℝ} (hκr : PolymerGrid.kappa2 ≤ κr)
    (hκr' : κr ≤ 5 / 4 * κ) (hε : 2 ^ 12 * epsH cA E₀ εV κ S.L ((S.L : ℝ) ^ S.mM) (wT cA ((S.L : ℝ) ^ S.mM) t') ≤
      PolymerGrid.c7 * Real.exp (-3 * κr)) (hlog : Real.log 2 ≤ 1 / 4 * gam2 cA ((S.L : ℝ) ^ S.mM) * (1 / 2 * t') ^ (2 : ℕ))
    {l : Pr} (hl : l ∈ 𝓛) :
    ‖A.Eh d (pt hG U (w l)) l X - A.Eh d' (pt hG U (w l)) l X‖ ≤ 2 ^ 13 * PolymerGrid.C7 *
      (wT cA ((S.L : ℝ) ^ S.mM) t' * epsH cA E₀ εV κ S.L ((S.L : ℝ) ^ S.mM) (wT cA ((S.L : ℝ) ^ S.mM) t')) *
        Real.exp (-((κr - PolymerGrid.kappa2) * (scaleGrid S (n + 1)).d X ∅)) := by
  have hs : 0 < gridSide S (S.L ^ S.mM) (n + 1) := gridSide_pos S S.mM (n + 1)
  have hcond' : ActCond F S cA CA κ εV t' := ⟨hcond.L49, hcond.κ10, hcond.κM, hcond.exp, hcond.εV0, ht', hcond.εA⟩
  have hε00 : ∀ ω : ℝ, 0 ≤ ω → 0 ≤ epsH cA E₀ εV κ S.L ((S.L : ℝ) ^ S.mM) ω := fun ω hω => by
    have h1 := hc.1
    have h2 := hcond.εV0
    have h3 := PolymerGrid.D7_pos
    unfold epsH; positivity
  have hg₂ : 0 ≤ gam2 cA ((S.L : ℝ) ^ S.mM) := mul_nonneg hc.1.le (by positivity)
  obtain ⟨ω, hω⟩ : ∃ ω, ω = wT cA ((S.L : ℝ) ^ S.mM) t' := ⟨_, rfl⟩
  have hω0 : 0 < ω := by rw [hω]; exact Real.exp_pos _
  have hω2 : ω ≤ 1 / 2 := by
    have h1 : Real.exp (-Real.log 2) = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    rw [hω, wT, ← h1]
    refine Real.exp_le_exp.2 ?_
    rw [h1, neg_mul, neg_mul]; exact neg_le_neg hlog
  have h0' : epsH0 cA E₀ εV κ S.L ((S.L : ℝ) ^ S.mM) t' ≤ epsH cA E₀ εV κ S.L ((S.L : ℝ) ^ S.mM) ω := by
    refine epsH_mono ?_
    rw [hω]
    refine Real.exp_le_exp.2 ?_
    have := mul_nonneg hg₂ (sq_nonneg (1 / 2 * t'))
    linarith only [this]
  rw [← hω] at hε ⊢
  have hεn := hε00 ω hω0.le
  have hsm : 2 ^ 9 * epsH cA E₀ εV κ S.L ((S.L : ℝ) ^ S.mM) ω ≤ 1 := by
    have h7 : PolymerGrid.c7 ≤ 1 := by
      have h1 : 1 ≤ PolymerGrid.D7 := by
        rw [PolymerGrid.D7_eq]; exact le_add_of_nonneg_left (pow_nonneg zero_le_two _)
      have h2 : (1 : ℝ) ≤ 9 * Real.exp (2 ^ 9) := by
        linarith only [Real.one_le_exp (show (0 : ℝ) ≤ 2 ^ 9 by norm_num)]
      exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le h2 h1)
    have h1 : PolymerGrid.c7 * Real.exp (-3 * κr) ≤ 1 * 1 := mul_le_mul h7
      (Real.exp_le_one_iff.2 (by linarith only [hκr, PolymerGrid.kappa2_nonneg])) (Real.exp_pos _).le zero_le_one
    linarith only [h1, hε, hεn]
  have hmem : ∀ Z ∈ polyX Λ X, (scaleGrid S (n + 1)).Conn Z ∧ Z ⊆ X := fun Z hZ =>
    ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hZ).1).2.1, (Finset.mem_filter.1 hZ).2⟩
  have hP : ∀ Z ∈ polyX Λ X, PolymerGrid.IsConn Z := fun Z hZ => (hmem Z hZ).1
  -- the two bounds
  have hrate : ∀ Z : polyX Λ X, Real.exp (-(5 / 4 * κ * (scaleGrid S (n + 1)).d Z.1 ∅)) ≤
      Real.exp (-κr * size (gridSide S (S.L ^ S.mM) (n + 1)) (scaleGrid S (n + 1)).n Z.1) := fun Z => by
    refine Real.exp_le_exp.2 ?_
    rw [d_eq_size]
    have h2 := mul_le_mul_of_nonneg_right hκr' (size_nonneg (N := (scaleGrid S (n + 1)).n) hs Z.1)
    linarith only [h2]
  have b1 : ∀ Z : polyX Λ X, ‖A.actH d' ∅ Z.1 (pt hG U (w l)) l‖ ≤
      2 ^ 11 * epsH cA E₀ εV κ S.L ((S.L : ℝ) ^ S.mM) ω *
        Real.exp (-κr * size (gridSide S (S.L ^ S.mM) (n + 1)) (scaleGrid S (n + 1)).n Z.1) := fun Z => by
    have h1 := (actH_le A d' hc hcond' hU hSb h𝓛 (hmem Z.1 Z.2).1 hw (fun l hl => (hadm l hl).mono (hmem Z.1 Z.2).2)
      (le_trans (mul_le_mul_of_nonneg_left h0' (by norm_num)) hsm)).2 l hl
    exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h0' (by norm_num)) (hrate Z) (Real.exp_pos _).le (by positivity))
  have b2 : ∀ Z : polyX Λ X, ‖A.actH d ∅ Z.1 (pt hG U (w l)) l - A.actH d' ∅ Z.1 (pt hG U (w l)) l‖ ≤
      2 ^ 11 * (ω * epsH cA E₀ εV κ S.L ((S.L : ℝ) ^ S.mM) ω) *
        Real.exp (-κr * size (gridSide S (S.L ^ S.mM) (n + 1)) (scaleGrid S (n + 1)).n Z.1) := fun Z => by
    have h1 := actH_threshold A d d' hc hcond hU hSb h𝓛 hw hV ht' htt (hmem Z.1 Z.2).1
      (fun l hl => (hadm l hl).mono (hmem Z.1 Z.2).2) (by rw [← hω]; exact hsm) hl
    rw [← hω] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hrate Z) (by positivity))
  unfold ActStep.Eh
  generalize epsH cA E₀ εV κ S.L ((S.L : ℝ) ^ S.mM) ω = ε₁ at hε hεn b1 b2 ⊢
  generalize hH' : (fun Z : polyX Λ X => A.actH d' ∅ Z.1 (pt hG U (w l)) l) = H'
  generalize hH : (fun Z : polyX Λ X => A.actH d ∅ Z.1 (pt hG U (w l)) l) = H
  have b1' : ∀ Z, ‖H' Z‖ ≤ 2 ^ 11 * ε₁ * Real.exp (-κr * size (gridSide S (S.L ^ S.mM) (n + 1)) (scaleGrid S (n + 1)).n Z.1) :=
    fun Z => by rw [← hH']; exact b1 Z
  have b2' : ∀ Z, ‖H Z - H' Z‖ ≤ 2 ^ 11 * (ω * ε₁) *
      Real.exp (-κr * size (gridSide S (S.L ^ S.mM) (n + 1)) (scaleGrid S (n + 1)).n Z.1) :=
    fun Z => by rw [← hH', ← hH]; exact b2 Z
  -- the family of activities
  have hb : ∀ u ∈ Metric.ball (0 : ℂ) ω⁻¹, ∀ Z, ‖H' Z + u * (H Z - H' Z)‖ ≤ 2 ^ 12 * ε₁ *
      Real.exp (-κr * size (gridSide S (S.L ^ S.mM) (n + 1)) (scaleGrid S (n + 1)).n Z.1) := fun u hu Z => by
    have h1 := (mem_ball_zero_iff.1 hu).le
    refine (norm_add_le _ _).trans ((add_le_add (b1' Z) ((norm_mul _ _).le.trans
      (mul_le_mul h1 (b2' Z) (norm_nonneg _) (inv_pos.2 hω0).le))).trans (le_of_eq ?_))
    field_simp; ring
  have hεn' : 0 ≤ 2 ^ 12 * ε₁ := by positivity
  have h1 := PolymerGrid.EX_analytic hs (polyX Λ X) hP hκr hεn' hε Metric.isOpen_ball
    (H := fun (u : ℂ) Z => H' Z + u * (H Z - H' Z))
    (fun Z => analyticOnNhd_const.add (analyticOnNhd_id.mul analyticOnNhd_const)) hb X
  have h2 : ∀ u ∈ Metric.ball (0 : ℂ) ω⁻¹, _ := fun u hu =>
    (PolymerGrid.polymer_logarithm hs (polyX Λ X) hP hκr hεn' hε (fun Z => H' Z + u * (H Z - H' Z)) (hb u hu)).2.2.2.2.2.2 X
  have h3 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) ω⁻¹ := by
    rw [mem_ball_zero_iff, norm_one]
    exact (one_lt_inv₀ hω0).2 (by linarith only [hω2])
  have h4 := SchwarzCauchy.schwarz_one (fun u hu => (h1 u hu).differentiableAt.differentiableWithinAt) (fun u hu =>
    (norm_sub_le _ _).trans (add_le_add (h2 u hu) (h2 0 (Metric.mem_ball_self (inv_pos.2 hω0))))) h3
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel, sub_zero, norm_one, mul_one] at h4
  refine h4.trans (le_of_eq ?_)
  rw [d_eq_size, div_inv_eq_mul, neg_mul]
  ring

/-! ### (iii) -/

include hc hcond hU hSb h𝓛 hw in
/-- **`lem:threshold-differences`(iii)**: the activities without potentials. -/
theorem actH_free (hV0 : ∀ Y, Meets Λ Y → ∀ l ∈ 𝓛, ∀ B ∈ SmallFd G (S₀ S n Sb Y) t, d.V Y l B = 0) (hE₀ : 0 ≤ E₀)
    {Z : Finset (scaleGrid S (n + 1)).Idx} (hZ : (scaleGrid S (n + 1)).Conn Z) (hadm : ∀ l ∈ 𝓛, A.AdmT Z CA U (w l))
    (hsmall : 2 ^ 12 * ((S.L : ℝ) * (S.L : ℝ) ^ S.mM) ^ (4 : ℕ) * Real.exp (377 * κ + 32) *
      Real.exp (-(1 / 2) * gam2 cA ((S.L : ℝ) ^ S.mM) * (1 / 2 * t) ^ (2 : ℕ)) < 1) {l : Pr} (hl : l ∈ 𝓛) :
    ‖A.actH d ∅ Z (pt hG U (w l)) l‖ ≤ 2 ^ 14 * ((S.L : ℝ) * (S.L : ℝ) ^ S.mM) ^ (4 : ℕ) * Real.exp (377 * κ + 32) *
      Real.exp (-(1 / 2) * gam2 cA ((S.L : ℝ) ^ S.mM) * (1 / 2 * t) ^ (2 : ℕ)) *
        Real.exp (-(5 / 4 * κ * (scaleGrid S (n + 1)).d Z ∅)) := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (S.L : ℝ) ^ S.mM := ⟨_, rfl⟩
  obtain ⟨ω, hω⟩ : ∃ ω, ω = Real.exp (-(1 / 2) * gam2 cA M * (1 / 2 * t) ^ (2 : ℕ)) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(5 / 4 * κ * (scaleGrid S (n + 1)).d Z ∅)) := ⟨_, rfl⟩
  rw [← hM, ← hω] at hsmall ⊢
  rw [← hE]
  have hlim : Tendsto (fun ε => epsH cA E₀ ε κ S.L M ω) (𝓝[>] 0) (𝓝 (epsH cA E₀ 0 κ S.L M ω)) := by
    refine Tendsto.mono_left (Continuous.tendsto ?_ 0) nhdsWithin_le_nhds
    unfold epsH; fun_prop
  have e0 : epsH cA E₀ 0 κ S.L M ω = 8 * ((S.L : ℝ) * M) ^ (4 : ℕ) * Real.exp (377 * κ + 32) * ω := by
    unfold epsH; ring
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖A.actH d ∅ Z (pt hG U (w l)) l‖ ≤ 2 ^ 11 * epsH cA E₀ ε κ S.L M ω * E := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 2 ^ 9 * epsH cA E₀ ε κ S.L M ω < 1 := by
      refine (hlim.const_mul (2 ^ 9)).eventually_lt_const ?_
      rw [e0]; linarith only [hsmall]
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ εV := nhdsWithin_le_nhds (Iic_mem_nhds hcond.εV0)
    filter_upwards [h1, h2, self_mem_nhdsWithin] with ε h1 h2 h3
    have h3' : 0 < ε := h3
    have hpot : IsPot G Λ Sb 𝓛 κ E₀ ε t d.V := ⟨d.V_meas, d.V_holo, fun Y hY l hl B hB => ⟨fun _ _ => 0, 0, by
      rw [hV0 Y hY l hl B hB]; simp, fun _ _ => by
        have h0 : 0 ≤ ε * Real.exp (-2 * κ * (dn Y + Y.card)) := by positivity
        exact le_of_eq_of_le ContinuousLinearMap.opNorm_zero h0, by rw [norm_zero]; positivity⟩⟩
    have hcε : ActCond F S cA CA κ ε t := ⟨hcond.L49, hcond.κ10, hcond.κM, hcond.exp, h3', hcond.t0, by
      refine le_trans ?_ hcond.εA
      exact mul_le_mul_of_nonneg_right (by linarith only [h2]) (by positivity)⟩
    have h4 := (actH_le A (d.withV analyticOnNhd_id (mapsTo_id 𝓛) hpot) hc hcε hU hSb h𝓛 hZ hw hadm (by
      unfold epsH0; rw [← hM, ← hω]; exact h1.le)).2 l hl
    unfold epsH0 at h4
    rw [← hM, ← hω, ← hE] at h4
    have e1 : A.actH d ∅ Z (pt hG U (w l)) l =
        A.actH (d.withV analyticOnNhd_id (mapsTo_id 𝓛) hpot) ∅ Z (pt hG U (w l)) l :=
      actHc_congr_data A d _ (Y0_empty d _) Z _ _ l fun D P => rfl
    rw [e1]; exact h4
  have h := ge_of_tendsto ((hlim.const_mul (2 ^ 11)).mul_const E) hev
  rw [e0] at h
  refine h.trans (le_of_eq ?_)
  ring

end WalkFamilies

end CoreLean

end
