module

public import CoreLean.WilsonLoop.Core.StepSet

@[expose] public section

/-!
# The sets of the splittings of a step

Core, `lem:component-weight`(iv) and the proof of `thm:step-density`: the potentials of the change of the weights are read at the outer fields `φ + sδ`, where `δ` is the
change of the outer variable by the boundary field, for all `|s| < ρ`. The change is small, so these fields stay below the threshold near a representative.

* `RepArgs.norm_deltaAt_le`, `RepArgs.norm_lif_deltaFd_le`: the change `δ` is at most `B · 5g⁻¹δ₀`, for a boundary field of the size `δ₀` and `‖Ad_r‖ ≤ B`.
* `RepArgs.eventually_line`: the data with the fields `φ + sδ` stay in the set of a potential near a representative.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField Contracted Contracted.Grid GridMaps WalkFamilies WalkFamilies.ActStep

section Bond

variable {N n j : ℕ} [NeZero N] [NeZero n] {G : GaugeGroup N} {hG : G.LieInput} {β : Type*} {g ϑ : ℝ} {Sc Tc : Set β} {b : β} {i : Fin j} {F : ScaleForms N n} {e : Fin 4 × Site n}
  {x : RepArgs N n j}

omit [NeZero n] in
/-- **The size of the change of the outer variable** at a bond. -/
theorem RepArgs.norm_deltaAt_le (hg : 0 < g) (h : x.SmallAt hG g i F e) {B : ℝ} (hB : 0 ≤ B) (hr : AdBound (x.r e.2) B) :
    ‖x.deltaAt hG g ϑ Sc Tc i F b e‖ ≤ B * (5 * (g⁻¹ * ‖x.field i e‖)) := by
  have h1 := norm_complexChange_sub_le (ϑ := ϑ) (Sc := Sc) (Tc := Tc) (b := b) hg h.X_le h.h_le.le
  rw [val_lieOf hG h.F_mem] at h1
  have e1 : x.deltaAt hG g ϑ Sc Tc i F b e = Ad (x.r e.2) (complexChange g ϑ Sc Tc b (lieOf hG (F (i + 1) e.1 e.2)) (x.field i e) - F (i + 1) e.1 e.2) := (Ad_sub _ _ _).symm
  rw [e1]
  exact ((hr _).1).trans (mul_le_mul_of_nonneg_left h1 hB)

end Bond

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {N j : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] {A : ActStep hG rM F hj hmw hC ΩD γ CD} {Sb : Set (Bd S n)} {g ϑ : ℝ} {Sc Tc Bo : Set (Bd S n)} {i : Fin j}
  {f : ScaleForms N (SequenceAverages.N0 (TT))} {x : RepArgs N (SequenceAverages.N0 (TT)) j}

/-- **The size of the change of the outer field** on the bonds of the layers. -/
theorem RepArgs.norm_lif_deltaFd_le (hg : 0 < g) {δ : ℝ} (hδ : 0 ≤ δ) (hsm : ∀ b ∈ Bo, x.SmallAt hG g i f (fineRec hmw hC b)) {B : ℝ} (hB : 0 ≤ B)
    (hr : ∀ b ∈ Bo, AdBound (x.r (fineRec hmw hC b).2) B) (hh : ∀ b ∈ Bo, ‖x.field i (fineRec hmw hC b)‖ ≤ δ) (c : LBond (TT)) :
    ‖A.lif (x.deltaFd hG hmw hC g ϑ Sc Tc Bo i f) c‖ ≤ B * (5 * (g⁻¹ * δ)) := by
  have hg' := inv_nonneg.2 hg.le
  have h0 : 0 ≤ B * (5 * (g⁻¹ * δ)) := by positivity
  rcases lif_cases (N := N) A c with ⟨b, -, h1⟩ | h1
  · rw [h1]
    change ‖if b ∈ Bo then x.deltaAt hG g ϑ Sc Tc i f b (fineRec hmw hC b) else 0‖ ≤ _
    split_ifs with hb
    · exact (RepArgs.norm_deltaAt_le hg (hsm b hb) hB (hr b hb)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hh b hb) hg') (by norm_num)) hB)
    · rw [norm_zero]; exact h0
  · rw [h1, norm_zero]; exact h0

/-- **The data with the fields `φ + sδ`, `|s| < ρ`, stay in the set of a potential** near a representative: a condition `Q` on the pair holds near it, the fields lie on the outer
bonds, and `‖φ‖ + ρ‖δ‖ < t` at the representative on the bonds of `Y`. -/
theorem RepArgs.eventually_line (hg : 0 < g) (hl : x.LieForms G) (hh : ∀ i μ y, x.h i μ y ∈ G.lieC) (hsm : ∀ b ∈ Bo, x.SmallAt hG g i f (fineRec hmw hC b))
    (hBo : ∀ b ∈ Bo, ∀ c : LBond (TT), key S n b = c.1 → c ∈ A.outerSet Sb) {Q : SplitArgs N (TT) → Prop} (hQ : ∀ y s, Q y → Q (y.line s))
    (hQx : ∀ᶠ z in 𝓝 (x.coords hG), Q ((x.ofCoords z).splitArgs A g ϑ Sc Tc Bo i f)) {R : Set (LBond (TT))} {ρ t : ℝ}
    (ht : ∀ c ∈ R, ‖A.lif (x.outerFd hG hmw hC g ϑ Sc Tc Bo i f) c‖ + ρ * ‖A.lif (x.deltaFd hG hmw hC g ϑ Sc Tc Bo i f) c‖ < t) :
    ∀ᶠ z in 𝓝 (x.coords hG), ∀ s : ℂ, ‖s‖ < ρ → Q (((x.ofCoords z).splitArgs A g ϑ Sc Tc Bo i f).line s) ∧
      (∀ c ∉ A.outerSet Sb, (((x.ofCoords z).splitArgs A g ϑ Sc Tc Bo i f).line s).φ c = 0) ∧ ∀ c ∈ R, ‖(((x.ofCoords z).splitArgs A g ϑ Sc Tc Bo i f).line s).φ c‖ ≤ t := by
  have hx₀ : x.ofCoords (x.coords hG) = x := RepArgs.ofCoords_coords hl.1 hl.2 hh
  have hsm' : ∀ b ∈ Bo, (x.ofCoords (x.coords hG)).SmallAt hG g i f (fineRec hmw hC b) := by rw [hx₀]; exact hsm
  have hδan : AnalyticAt ℂ (fun z => A.lif ((x.ofCoords z).deltaFd hG hmw hC g ϑ Sc Tc Bo i f)) (x.coords hG) := analyticAt_lif A fun b => by
    by_cases hbo : b ∈ Bo
    · exact (RepArgs.analyticAt_deltaAt hg (hsm' b hbo)).congr (Filter.Eventually.of_forall fun _ => (ite_eq_left hbo).symm)
    · exact (analyticAt_const (v := (0 : Matrix (Fin N) (Fin N) ℂ))).congr (Filter.Eventually.of_forall fun _ => (ite_eq_right hbo).symm)
  have E : ∀ᶠ z in 𝓝 (x.coords hG), ∀ c ∈ R, ‖A.lif ((x.ofCoords z).outerFd hG hmw hC g ϑ Sc Tc Bo i f) c‖ +
      ρ * ‖A.lif ((x.ofCoords z).deltaFd hG hmw hC g ϑ Sc Tc Bo i f) c‖ < t := by
    refine Filter.eventually_all.2 fun c => Filter.eventually_imp_distrib_left.2 fun hc => ?_
    have h1 : ContinuousAt (fun z => ‖A.lif ((x.ofCoords z).outerFd hG hmw hC g ϑ Sc Tc Bo i f) c‖) (x.coords hG) :=
      (analyticAt_pi_iff.1 (RepArgs.analyticAt_lif_outerFd A hg hsm') c).continuousAt.norm
    have h2 : ContinuousAt (fun z => ‖A.lif ((x.ofCoords z).deltaFd hG hmw hC g ϑ Sc Tc Bo i f) c‖) (x.coords hG) := (analyticAt_pi_iff.1 hδan c).continuousAt.norm
    have h3 : ContinuousAt (fun z => ‖A.lif ((x.ofCoords z).outerFd hG hmw hC g ϑ Sc Tc Bo i f) c‖ + ρ * ‖A.lif ((x.ofCoords z).deltaFd hG hmw hC g ϑ Sc Tc Bo i f) c‖)
        (x.coords hG) := h1.add (continuousAt_const.mul h2)
    exact h3.tendsto.eventually_lt_const (by rw [hx₀]; exact ht c hc)
  filter_upwards [hQx, E] with z h1 h2 s hs
  refine ⟨hQ _ s h1, fun c hc => ?_, fun c hc => ?_⟩
  · change A.lif ((x.ofCoords z).outerFd hG hmw hC g ϑ Sc Tc Bo i f) c + s • A.lif ((x.ofCoords z).deltaFd hG hmw hC g ϑ Sc Tc Bo i f) c = 0
    rcases lif_cases (N := N) A c with ⟨b, hbc, h0⟩ | h0
    · have hbo : b ∉ Bo := fun hbo => hc (hBo b hbo c hbc)
      rw [h0, h0, show (x.ofCoords z).outerFd hG hmw hC g ϑ Sc Tc Bo i f b.1 b.2 = 0 from ite_eq_right hbo,
        show (x.ofCoords z).deltaFd hG hmw hC g ϑ Sc Tc Bo i f b.1 b.2 = 0 from ite_eq_right hbo, smul_zero, add_zero]
    · rw [h0, h0, smul_zero, add_zero]
  · change ‖A.lif ((x.ofCoords z).outerFd hG hmw hC g ϑ Sc Tc Bo i f) c + s • A.lif ((x.ofCoords z).deltaFd hG hmw hC g ϑ Sc Tc Bo i f) c‖ ≤ t
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    have h3 := mul_le_mul_of_nonneg_right hs.le (norm_nonneg (A.lif ((x.ofCoords z).deltaFd hG hmw hC g ϑ Sc Tc Bo i f) c))
    linarith only [h2 c hc, h3]

end CoreLean.WilsonLoop

end
