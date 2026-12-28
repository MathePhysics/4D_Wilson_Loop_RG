module

public import CoreLean.LAKBounds
public import CoreLean.BGA5

@[expose] public section

/-! # The terms treated directly do not read the second entry at the bonds which are not interior

BALABAN_CORE.tex, proof of `prop:localised-action`(vi): the second entry of a pair in the layers is given by its forms at the
interior bonds of `Y` only, and a term `X ⊂ Y` may meet the boundary of `Y`. The terms do not depend on the second entry at the
bonds of `X` which are not interior (`OldFamily.interior_local`), so the function `𝖪_𝔠` of the first kind is the same at
the pair with the second entry `0` at these bonds.
* `cutSecond`, `PairSpaceRep.cutSecond` : the pair with the second entry cut off, and its representatives.
* `cutSecond_coords_differentiableAt`.
* `DirectTermsCut`, `DirectTermsCut.mono`, `directTermsCut` : `𝖪_𝔠(q; 𝓗) = 𝖪_𝔠(cut q; 𝓗)`. -/

open scoped Classical Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The pair on `X` with the second entry `0` at the bonds which are not interior. -/
def cutSecond (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) (q : PairOn (N := N) S X) : PairOn (N := N) S X :=
  (q.1, fun b => if IsInteriorBond S (fineSet S X) b.val.1 b.val.2 then q.2 b else 0)

/-- The value of the second entry cut off at an interior bond. -/
theorem formValue_cutSecond (S : SeqDom) {X : Set (Tor (ellT S.L S.mT))} (q : PairOn (N := N) S X) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (h : IsInteriorBond S (fineSet S X) μ x) :
    formValue S X (cutSecond S X q).2 μ x = formValue S X q.2 μ x := by
  have e1 : formValue S X (cutSecond S X q).2 μ x = (cutSecond S X q).2 ⟨(μ, x), h.1⟩ := dite_eq_left h.1
  have e2 : formValue S X q.2 μ x = q.2 ⟨(μ, x), h.1⟩ := dite_eq_left h.1
  exact e1.trans ((ite_eq_left h).trans e2.symm)

/-- **The representatives of a pair are representatives of the pair cut off.** -/
theorem PairSpaceRep.cutSecond {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {j : ℕ}
    {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ γ₀ : ℝ} {q : PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N}
    {A' : XBonds S X → Mat} (h : PairSpaceRep Q j X α₀ α₁ γ₀ q U A') :
    PairSpaceRep Q j X α₀ α₁ γ₀ (RetainedSmallField.cutSecond S X q) U A' where
  second_mem b := by
    show (if IsInteriorBond S (fineSet S X) b.val.1 b.val.2 then q.2 b else 0) ∈ G.lieC
    split_ifs
    · exact h.second_mem b
    · exact CoreLean.RetainedSmallField.SignedPerm.lieC_zero hG
  rep := h.rep
  real_mem := h.real_mem
  real_plaq := h.real_plaq
  real_boxes := h.real_boxes
  form_mem := h.form_mem
  form_sup := h.form_sup
  form_grad := h.form_grad
  plaq_bound := h.plaq_bound
  second_size := by
    obtain ⟨h0, K, ψ, p, hD⟩ := h.second_size
    exact ⟨h0, K, ψ, p, hD.K_mem, hD.ψ_mem, hD.p_mem, fun μ x hx => (formValue_cutSecond S q hx).trans (hD.eq μ x hx),
      hD.K_sup, hD.K_holder, hD.ψ_sup, hD.ψ_holder, hD.p_sup, hD.K_skew⟩
  derived := h.derived

/-- The arguments stay arguments if the second entry is cut off. -/
theorem TermDomain.ArgRep.cutSecond {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {j : ℕ}
    {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ : ℝ} {𝔡 : TermDomain Q j α₀ α₁} {q : PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N}
    {A' : XBonds S X → Mat} (h : 𝔡.ArgRep X q U A') : 𝔡.ArgRep X (RetainedSmallField.cutSecond S X q) U A' :=
  ⟨h.rep.cutSecond, 𝔡.arg_interior X q U h.arg _ rfl fun _ hb => ite_eq_left hb⟩

omit [NeZero N] in
/-- The coordinates of the pairs cut off are differentiable where the configurations and the second entries at the interior
bonds are. -/
theorem cutSecond_coords_differentiableAt (S : SeqDom) {X : Set (Tor (ellT S.L S.mT))} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (qf : E → PairOn (N := N) S X) {t : E}
    (h1 : ∀ b, DifferentiableAt ℂ (fun e => (((qf e).1 b : Matˣ) : Mat)) t)
    (h2 : ∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 → DifferentiableAt ℂ (fun e => (qf e).2 b) t) :
    DifferentiableAt ℂ (fun e => pairCoords S (cutSecond S X (qf e))) t := by
  refine DifferentiableAt.prodMk (differentiableAt_pi.2 h1) (differentiableAt_pi.2 fun b => ?_)
  by_cases hb : IsInteriorBond S (fineSet S X) b.val.1 b.val.2
  · exact (h2 b hb).congr_of_eventuallyEq (Eventually.of_forall fun _ => ite_eq_left hb)
  · exact (differentiableAt_const (0 : Mat)).congr_of_eventuallyEq (Eventually.of_forall fun _ => ite_eq_right hb)

/-- **`𝖪_𝔠` of the first kind at a representative is its value at the pair cut off**, with the constants `a₆`, `c₁₅`. -/
def DirectTermsCut (G : GaugeGroup N) (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (a₆ c₁₅ : ℝ) : Prop :=
  ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, j ≤ S.k → ∀ {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ {E₀ κ : ℝ} (T : OldFamily Q j α₀ α₁ E₀ κ) {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
    ∀ {z : Tor (ellT S.L S.mT)}, z ∈ S.TL j ∩ X → ∀ {h c : ℝ}, 0 < h → 0 ≤ c → h ≤ c₁₅ * min α₀ α₁ / 3 →
    ∀ {n : ℕ} (i : GIdx S n), ZetaBounds S X j c (zetaSite i) → 2 * (S.L ^ j + 2) < SequenceAverages.N0 S →
    ∀ {q : PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat},
      T.dom.ArgRep X q U A' →
    ∀ {H : Form1 N (SequenceAverages.N0 S)}, (∀ μ x, H μ x ∈ G.lieC) →
      FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd h H →
      KDirect (n := n) hG T.E z i q H = KDirect (n := n) hG T.E z i (cutSecond S X q) H

theorem DirectTermsCut.mono {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L}
    {a₆ c₁₅ a₆' c₁₅' : ℝ} (h : DirectTermsCut G hG R₀ P₀ a₆ c₁₅) (ha : a₆' ≤ a₆) (hc : c₁₅' ≤ c₁₅) :
    DirectTermsCut G hG R₀ P₀ a₆' c₁₅' :=
  fun S Q hSL hSame hϱ hM _ hjk _ _ hα₀ hα₁ hα₀a hα₁a _ _ T _ hX _ hz _ _ hh hc0 hhα =>
    h S Q hSL hSame hϱ hM hjk hα₀ hα₁ (hα₀a.trans ha) (hα₁a.trans ha) T hX hz hh hc0
      (hhα.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (le_min hα₀ hα₁)) (by norm_num)))

/-- **The terms treated directly do not read the second entry at the bonds which are not interior** (see the module
documentation). -/
theorem directTermsCut (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ DirectTermsCut G hG R₀ P₀ a₆ c₁₅ := by
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, hST⟩ := shifted_term G hG hGc hconn R₀ P₀ hP₀
  refine ⟨a₆, c₁₅, ha₆, hc₁₅, ?_⟩
  intro S Q hSL hSame hϱ hM j hjk α₀ α₁ hα₀ hα₁ hα₀a hα₁a E₀ κ T X hX z hz h c hh hc hhα n i hζ hN q U A' hq H hH hF
  obtain ⟨hB, -⟩ := hST S Q hSL hSame hϱ hM hjk hα₀ hα₁ hα₀a hα₁a T hX hz
  have hH'l : ∀ μ x, restrictH X H μ x ∈ G.lieC := restrictH_lie hG hH
  have hF' : FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd h (restrictH X H) :=
    hF.congr hN fun μ x hx => (restrictH_eq H hx).symm
  unfold KDirect
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  have ht' : ‖((t : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2
  obtain ⟨hr, hmem⟩ := direct_line_mem hjk (PP := (· ∈ T.dom.set X)) (fun p hp => (hB p ⟨U, hp⟩).1) hq hH'l hh hc hhα hF' hζ ht'
  obtain ⟨-, hmem'⟩ := direct_line_mem hjk (PP := (· ∈ T.dom.set X)) (fun p hp => (hB p ⟨U, hp⟩).1) hq.cutSecond hH'l hh hc hhα hF' hζ ht'
  have hEq : (fun τ : ℂ => T.E X (movedPair S hG q
      ((t : ℂ) • restrictH X H + τ • zetaField S (zetaSite i) (restrictH X H)) 0) z) =ᶠ[𝓝 0]
      fun τ : ℂ => T.E X (movedPair S hG (cutSecond S X q)
        ((t : ℂ) • restrictH X H + τ • zetaField S (zetaSite i) (restrictH X H)) 0) z := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by linarith only [hr] :
      0 < 2 * (c₁₅ * min α₀ α₁ / (3 * (1 + 3 * c) * h)))] with τ hτ
    rw [Metric.mem_ball, dist_zero_right] at hτ
    refine T.interior_local X hX z hz _ (hmem τ hτ) _ (hmem' τ hτ) rfl fun b hb => ?_
    show movedSecond S hG (pairConfig S q) (formValue S X q.2) _ 0 b.val.1 b.val.2 =
      movedSecond S hG (pairConfig S q) (formValue S X (cutSecond S X q).2) _ 0 b.val.1 b.val.2
    unfold movedSecond
    rw [formValue_cutSecond S q hb]
  unfold directTerm
  exact hEq.deriv_eq

end RetainedSmallField
end CoreLean

end
