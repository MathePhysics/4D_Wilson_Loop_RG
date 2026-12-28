module

public import CoreLean.BoxDivision3
public import CoreLean.DA4
public import CoreLean.DT6
public import CoreLean.FieldBoundsCongr
public import CoreLean.LAConstituents

@[expose] public section

/-! # The constituents of the first two kinds: bounds, vanishing, invariance

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the first two kinds": "By
Corollary `cor:direct-terms`(i), `𝖪_𝔠` is holomorphic in the pair and in `𝓗`, invariant under the gauge
transformations of the sites of `X` with values in `G` which act on both, and `|𝖪_𝔠| ≤ (C/𝗆)E₀η₀ω_M^{…}e^{−κd_j(X)}`
(`eq:constituent-direct`)"; for the action terms, Lemma `lem:direct-action` gives the same with
`eq:constituent-action`; "In both cases `𝖪_𝔠` vanishes at `𝓗 = 0`."

The bounds are those of the integrands, pointwise in `t ∈ [0, 1]` (`‖t‖ ≤ 1`): with `h` the bound of the field and
`c` that of `ζ_□`, `|𝖪_𝔠| ≤ 3(1 + 3c)(h/(c₁₅𝗆))E₀e^{−κd_j(X)}` for the first kind (`KDirect_bound`, from
`DirectTermsI`) and `|𝖪_𝔠| ≤ |β_j|C_da(2 + c)(α + (2 + c)h)h` for the second (`KAction_bound`, from
`direct_action`); the core's forms follow with `h = 2η₀ω_M^{max{0,n−i_X−1}}` and `h' = L²η₀ω_M^{…}`. The vanishing at
`𝓗 = 0` (`KDirect_zero`, `KAction_zero`): the moved pair does not depend on `τ` when `𝓗 = 0`, and `𝖣^a = 0` at
`𝓗 = 0` since the configuration does not move. The invariance (`KDirect_gauge`, `KAction_gauge`) is that of the
integrands.
* `KDirect_bound`, `KAction_bound`, `KDirect_zero`, `KAction_zero`, `KDirect_gauge`, `KAction_gauge`. -/

open Set
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete StepCubes
  RetainedVariational MovedPlaquette

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {n : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

/-- An integral over `[0, 1]` of a function of `t` bounded by `B` at `‖t‖ ≤ 1` is bounded by `B`. -/
lemma norm_integral01_le {f : ℂ → ℂ} {B : ℝ} (hf : ∀ t : ℂ, ‖t‖ ≤ 1 → ‖f t‖ ≤ B) :
    ‖∫ t in (0 : ℝ)..1, f t‖ ≤ B := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := B)
    (f := fun t : ℝ => f t) (fun t ht => by
      rw [Set.uIoc_of_le zero_le_one] at ht
      refine hf t ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      exact ht.2)
  simpa using h

omit [NeZero N] in
theorem restrictH_lie (hG : G.LieInput) {X : Set (Tor (ellT S.L S.mT))} {H : Form1 N (SequenceAverages.N0 S)}
    (hH : ∀ μ x, H μ x ∈ G.lieC) : ∀ μ x, restrictH X H μ x ∈ G.lieC := fun μ x => by
  unfold restrictH formValue
  split_ifs
  · exact hH _ _
  · exact (GaugeGroup.mem_lieCSubmodule hG).1 (zero_mem _)

omit [NeZero N] in
theorem restrictH_zero (X : Set (Tor (ellT S.L S.mT))) :
    restrictH X (0 : Form1 N (SequenceAverages.N0 S)) = 0 := by
  funext μ x
  unfold restrictH formValue
  split_ifs <;> rfl

omit [NeZero N] in
theorem restrictH_AdF1 (X : Set (Tor (ellT S.L S.mT))) (u : Site (SequenceAverages.N0 S) → Matˣ)
    (H : Form1 N (SequenceAverages.N0 S)) : restrictH X (AdF1 u H) = AdF1 u (restrictH X H) := by
  funext μ x
  simp only [restrictH, formValue, AdF1, restrictForm]
  split_ifs
  · rfl
  · simp [Ad]

/-- **`eq:constituent-direct`** in the form of the integrand bound of `cor:direct-terms`(i). -/
theorem KDirect_bound {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {a₆ c₁₅ : ℝ}
    (hDT : DirectTermsI G hG R₀ P₀ a₆ c₁₅) (Q : PairSetting hG S) (hSL : S.L = R₀.L)
    (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    {j : ℕ} (hj : j ≤ S.k) {α₀ α₁ : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hα₀a : α₀ ≤ a₆) (hα₁a : α₁ ≤ a₆)
    {E₀ κ : ℝ} (T : OldFamily Q j α₀ α₁ E₀ κ) {X : Set (Tor (ellT S.L S.mT))} (hX : IsLocDomain S j X)
    {z : Tor (ellT S.L S.mT)} (hz : z ∈ S.TL j ∩ X) {h c : ℝ} (hh : 0 < h) (hc : 0 ≤ c)
    (hhα : h ≤ c₁₅ * min α₀ α₁ / 3) (i : GIdx S n) (hζ : ZetaBounds S X j c (zetaSite i))
    {q : PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat}
    (hq : T.dom.ArgRep X q U A') {H : Form1 N (SequenceAverages.N0 S)}
    (hH : ∀ μ x, H μ x ∈ G.lieC) (hF : FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd h H)
    (hN : 2 * (S.L ^ j + 2) < SequenceAverages.N0 S) :
    ‖KDirect (n := n) hG T.E z i q H‖ ≤
      3 * (1 + 3 * c) * (h / (c₁₅ * min α₀ α₁)) * (E₀ * Real.exp (-κ * linearSize S j X)) := by
  obtain ⟨hpart, -⟩ := hDT S Q hSL hSame hϱ hM hj hα₀ hα₁ hα₀a hα₁a T hX hz hh hc hhα hζ
  exact norm_integral01_le fun t ht => (hpart hq (restrictH_lie hG hH)
    (hF.congr hN fun μ x hx => (restrictH_eq H hx).symm) ht).1

/-- **`𝖪_𝔠` of the first kind is invariant** under the gauge transformations with values in `G`. -/
theorem KDirect_gauge {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {a₆ c₁₅ : ℝ}
    (hDT : DirectTermsI G hG R₀ P₀ a₆ c₁₅) (Q : PairSetting hG S) (hSL : S.L = R₀.L)
    (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    {j : ℕ} (hj : j ≤ S.k) {α₀ α₁ : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hα₀a : α₀ ≤ a₆) (hα₁a : α₁ ≤ a₆)
    {E₀ κ : ℝ} (T : OldFamily Q j α₀ α₁ E₀ κ) {X : Set (Tor (ellT S.L S.mT))} (hX : IsLocDomain S j X)
    {z : Tor (ellT S.L S.mT)} (hz : z ∈ S.TL j ∩ X) {h c : ℝ} (hh : 0 < h) (hc : 0 ≤ c)
    (hhα : h ≤ c₁₅ * min α₀ α₁ / 3) (i : GIdx S n) (hζ : ZetaBounds S X j c (zetaSite i))
    {q : PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat}
    (hq : T.dom.ArgRep X q U A') {H : Form1 N (SequenceAverages.N0 S)}
    (hH : ∀ μ x, H μ x ∈ G.lieC) (hF : FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd h H)
    (hinv : T.IsInvariant) (u : Site (SequenceAverages.N0 S) → Matˣ) (hu : ∀ x, u x ∈ G.carrier)
    (hN : 2 * (S.L ^ j + 2) < SequenceAverages.N0 S) :
    KDirect (n := n) hG T.E z i (gaugePair S u q) (AdF1 u H) = KDirect (n := n) hG T.E z i q H := by
  obtain ⟨hpart, -⟩ := hDT S Q hSL hSame hϱ hM hj hα₀ hα₁ hα₀a hα₁a T hX hz hh hc hhα hζ
  unfold KDirect
  rw [restrictH_AdF1]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  have ht' : ‖((t : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2
  exact (hpart hq (restrictH_lie hG hH) (hF.congr hN fun μ x hx => (restrictH_eq H hx).symm) ht').2.2 hinv u hu

/-- **`𝖪_𝔠` of the first kind vanishes at `𝓗 = 0`**: the moved pair of `t·0 + τζ0` does not depend on `τ`. -/
theorem KDirect_zero (E : TermFamily (N := N) S) {X : Set (Tor (ellT S.L S.mT))} (z : Tor (ellT S.L S.mT))
    (i : GIdx S n) (q : PairOn (N := N) S X) : KDirect (n := n) hG E z i q 0 = 0 := by
  unfold KDirect
  rw [restrictH_zero]
  unfold directTerm
  have e : ∀ t : ℝ, (fun τ : ℂ => E X (movedPair S hG q ((t : ℂ) • (0 : Form1 N (SequenceAverages.N0 S)) +
      τ • zetaField S (zetaSite i) 0) 0) z) = fun _ => E X (movedPair S hG q 0 0) z := fun t => by
    funext τ
    congr 3
    funext μ x
    simp [zetaField]
  simp only [e, deriv_const, intervalIntegral.integral_zero]

/-- **The bound of `𝖪_𝔠` of the second kind** (`eq:constituent-action` before the bound of `β_j`), from
`lem:direct-action` with the weight `w = φ_j`. -/
theorem KAction_bound (hN : 1 ≤ N) (β : ℝ) {φ : Site (SequenceAverages.N0 S) → ℝ} {j : ℕ}
    (z : Site (SequenceAverages.N0 S)) (hφ : ∀ y ∈ DirectAction.cubeX S.L j z, 0 ≤ φ y ∧ φ y ≤ 1) (i : GIdx S n)
    (U : Config N (SequenceAverages.N0 S)) (H : Form1 N (SequenceAverages.N0 S)) {h c α : ℝ} (hh : 0 ≤ h)
    (hc : 0 ≤ c) (hα : 0 ≤ α) (hsm : Real.sqrt N * α ≤ 1 / 512) (hρ : (2 + c) * h ≤ 1 / 512)
    (hAd : ∀ μ y, y ∈ DirectAction.cubeX S.L j z → y + unit _ μ ∈ DirectAction.cubeX S.L j z →
      ∀ Z : Mat, ‖Ad (U μ y) Z‖ ≤ 2 * ‖Z‖)
    (hP : ∀ μ ν y, μ ≠ ν → PlaqIn (DirectAction.cubeX S.L j z) μ ν y →
      hs (((plaq U μ ν y : Matˣ) : Mat) - 1) ≤ α * (a0 S / ((S.L : ℝ) ^ j * a0 S)) ^ 2)
    (hH : ∀ μ y, y ∈ DirectAction.cubeX S.L j z → y + unit _ μ ∈ DirectAction.cubeX S.L j z →
      (S.L : ℝ) ^ j * a0 S * ‖H μ y‖ ≤ h)
    (hD : ∀ μ ν y, PlaqIn (DirectAction.cubeX S.L j z) μ ν y →
      ((S.L : ℝ) ^ j * a0 S) ^ 2 * ‖Dcov U H (a0 S) μ ν y‖ ≤ h)
    (hζ : ∀ y ∈ DirectAction.cubeX S.L j z, 0 ≤ zetaSite i y ∧ zetaSite i y ≤ 1)
    (hdζ : ∀ μ y, y ∈ DirectAction.cubeX S.L j z → y + unit _ μ ∈ DirectAction.cubeX S.L j z →
      |zetaSite i (y + unit _ μ) - zetaSite i y| ≤ c * a0 S / ((S.L : ℝ) ^ j * a0 S)) :
    ‖KAction β φ j z i U H‖ ≤ |β| * (28800 * Real.sqrt N * (2 + c) * (α + (2 + c) * h) * h) := by
  have hL : 0 < S.L := S.Lpos
  have h0 : 0 < a0 S := a0_pos S
  obtain ⟨hb, -, -, -⟩ := DirectAction.direct_action hN hL z φ hφ U H (zetaSite i) h0 hh hc hα hsm hρ hAd hP hH
    hD hζ hdζ
  unfold KAction
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_integral01_le hb) (abs_nonneg _)

/-- **`𝖪_𝔠` of the second kind is invariant** under every gauge transformation which acts on the configuration and on
`𝓗` (`lem:direct-action`). -/
theorem KAction_gauge (β : ℝ) (φ : Site (SequenceAverages.N0 S) → ℝ) (j : ℕ) (z : Site (SequenceAverages.N0 S))
    (i : GIdx S n) (U : Config N (SequenceAverages.N0 S)) (H : Form1 N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → Matˣ) :
    KAction β φ j z i (U.gauge u) (AdF1 u H) = KAction β φ j z i U H := by
  have h : ∀ t : ℝ, DirectAction.Da (a0 S) (fun x => φ x * hBase S.L j z x) (U.gauge u) (AdF1 u H) (zetaSite i) t =
      DirectAction.Da (a0 S) (fun x => φ x * hBase S.L j z x) U H (zetaSite i) t := fun t =>
    DirectAction.Da_gauge _ _ U H _ _ u
  simp only [KAction, h]

omit [NeZero N] in
/-- **`𝖪_𝔠` of the second kind vanishes at `𝓗 = 0`**: `(t + τζ)·0 = 0`, so the moved configuration does not depend
on `τ`. -/
theorem KAction_zero (β : ℝ) (φ : Site (SequenceAverages.N0 S) → ℝ) (j : ℕ) (z : Site (SequenceAverages.N0 S))
    (i : GIdx S n) (U : Config N (SequenceAverages.N0 S)) : KAction β φ j z i U 0 = 0 := by
  have hz : ∀ t τ : ℂ, DirectAction.zform t τ (zetaSite i) (0 : Form1 N (SequenceAverages.N0 S)) = 0 := by
    intro t τ
    funext μ y
    simp [DirectAction.zform]
  simp only [KAction, DirectAction.Da, hz, deriv_const, intervalIntegral.integral_zero, mul_zero]

end RetainedSmallField
end CoreLean
