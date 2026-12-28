module

public import CoreLean.LADirectHolo
public import CoreLean.LAFieldNear
public import CoreLean.LAFieldConfig
public import CoreLean.LAIVReal
public import CoreLean.LAScaleSmall
public import CoreLean.ParameterContinuity
public import CoreLean.LABoxTermBg
public import CoreLean.LALocality

@[expose] public section

/-! # The constituents composed with the projection onto the `𝔤^c`-valued forms

The functions of the constituents are used in the form `𝓗 ↦ 𝖪_𝔠(P𝓗)`, `P` the projection onto the `𝔤^c`-valued forms
(`formProj`), which does not change their values at the `𝔤^c`-valued fields. `P` commutes with the restriction to a
set (`formProj_formP`), so the locality of `𝖪_𝔠` (`KCube_congr`, `KDirect_congr`) passes to `𝖪_𝔠 ∘ P` for every set
containing the images of the sites of `□^{∼4}` (resp. `X`) (`KCubeP_formP`, `KDirectP_formP`; for the second kind,
`KAction_formP_sites`). For the first kind, `KDirectP_analyticAt` gives the holomorphy at a `𝔤^c`-valued
field with the bounds `eq:direct-field` of a size `η < h` with respect to a `G`-valued configuration agreeing with the
real part of the representative on the bonds of `X`: the fields with `K_j‖P𝓗 − 𝓗₀‖ < (h − η)/2` form an open set on
which `P𝓗` has the bounds of the size `(h + η)/2 = h/c` with `c = 2h/(h + η) > 1` (`FieldBounds.of_near`,
`FieldBounds.congr_config`), and `KDirect_analyticAt` applies.
* `formProj_formP`, `KCubeP_formP`, `KDirectP_formP`, `KAction_formP_sites`, `KDirectP_analyticAt`, `KCube_eq_zero`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The projection commutes with the restriction to a set.** -/
theorem formProj_formP (hG : G.LieInput) {S : SeqDom} (C : Set (Tor (ellT S.L S.mT)))
    (H : Form1 N (SequenceAverages.N0 S)) :
    formProj hG (WalkFamilies.formP C H) = WalkFamilies.formP C (formProj hG H) := by
  classical
  funext μ x
  rw [formProj_apply]
  show _ = if S.ef x ∈ C then formProj hG H μ x else 0
  by_cases hx : S.ef x ∈ C
  · rw [if_pos hx, formProj_apply]
    show ((lieCProj hG (if S.ef x ∈ C then H μ x else 0) : G.lieCSubmodule hG) : Matrix (Fin N) (Fin N) ℂ) = _
    rw [if_pos hx]
  · rw [if_neg hx]
    show ((lieCProj hG (if S.ef x ∈ C then H μ x else 0) : G.lieCSubmodule hG) : Matrix (Fin N) (Fin N) ℂ) = 0
    rw [if_neg hx, map_zero]
    rfl

/-- **`𝖪_□ ∘ P` reads the field on a set containing `□^{∼4}`.** -/
theorem KCubeP_formP {S : SeqDom} {n : ℕ} (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅)
    (hL : 15 ≤ S.L) {hG : G.LieInput} (Q : PairSetting hG S) (D : OldTermData S n) (E : ℕ → TermFamily (N := N) S)
    (β : ℕ → ℝ) (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k})
    (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
    (h : Form1 N (SequenceAverages.N0 S)) (Θ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    {C : Set (Tor (ellT S.L S.mT))} (hC : ∀ x, S.ef x ∈ cube4 S m k.1 → S.ef x ∈ C)
    (H : Form1 N (SequenceAverages.N0 S)) :
    KCube Q D E β m k cZ h Θ (formProj hG (WalkFamilies.formP C H)) = KCube Q D E β m k cZ h Θ (formProj hG H) := by
  classical
  rw [formProj_formP]
  refine KCube_congr hn hR hΩ hL Q D E β m k cZ h Θ fun μ x hx => ?_
  show (if S.ef x ∈ C then formProj hG H μ x else 0) = formProj hG H μ x
  rw [if_pos (hC x hx)]

/-- **`𝖪_𝔠 ∘ P` of the first kind reads the field on a set containing `X`.** -/
theorem KDirectP_formP {S : SeqDom} {n : ℕ} (hG : G.LieInput) (E : TermFamily (N := N) S)
    {X : Set (Tor (ellT S.L S.mT))} (z : Tor (ellT S.L S.mT)) (i : GIdx S n) (q : PairOn (N := N) S X)
    {C : Set (Tor (ellT S.L S.mT))} (hC : ∀ x, S.ef x ∈ X → S.ef x ∈ C) (H : Form1 N (SequenceAverages.N0 S)) :
    KDirect (n := n) hG E z i q (formProj hG (WalkFamilies.formP C H)) = KDirect (n := n) hG E z i q (formProj hG H) := by
  classical
  rw [formProj_formP]
  refine KDirect_congr hG E z i q fun μ x hx => ?_
  show (if S.ef x ∈ C then formProj hG H μ x else 0) = formProj hG H μ x
  rw [if_pos (hC x hx.1)]

/-- **`𝖪_𝔠` of the second kind reads the field on a set containing the images of the sites of `X'`.** -/
theorem KAction_formP_sites {S : SeqDom} {n : ℕ} (β : ℝ) (φ : Site (SequenceAverages.N0 S) → ℝ) (j : ℕ)
    (z : Site (SequenceAverages.N0 S)) (i : GIdx S n) (U : Config N (SequenceAverages.N0 S))
    {C : Set (Tor (ellT S.L S.mT))} (hC : ∀ y ∈ DirectAction.cubeX S.L j z, S.ef y ∈ C)
    (H : Form1 N (SequenceAverages.N0 S)) :
    KAction β φ j z i U (WalkFamilies.formP C H) = KAction β φ j z i U H := by
  classical
  refine KAction_congr β φ j z i U fun μ y hy => ?_
  show (if S.ef y ∈ C then H μ y else 0) = H μ y
  rw [if_pos (hC y hy)]

/-- **The holomorphy of `𝖪_𝔠 ∘ P` of the first kind at a field with bounds of a size `η < h`** (see the module
documentation). -/
theorem KDirectP_analyticAt {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {a₆ c₁₅ : ℝ}
    (hDT : DirectTermsI G hG R₀ P₀ a₆ c₁₅) {S : SeqDom} (Q : PairSetting hG S) (hSL : S.L = R₀.L)
    (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    {j : ℕ} (hj : j ≤ S.k) {α₀ α₁ : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hα₀a : α₀ ≤ a₆) (hα₁a : α₁ ≤ a₆)
    {E₀ κ : ℝ} (T : OldFamily Q j α₀ α₁ E₀ κ) {X : Set (Tor (ellT S.L S.mT))} (hX : IsLocDomain S j X)
    {z : Tor (ellT S.L S.mT)} (hz : z ∈ S.TL j ∩ X) {h c : ℝ} (hh : 0 < h) (hc : 0 ≤ c)
    (hhα : h ≤ c₁₅ * min α₀ α₁ / 3) {n : ℕ} (i : GIdx S n) (hζ : ZetaBounds S X j c (zetaSite i))
    {q : PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Matrix (Fin N) (Fin N) ℂ}
    (hq : T.dom.ArgRep X q U A') (hN : 2 * (S.L ^ j + 2) < SequenceAverages.N0 S)
    (hN4 : 4 * (S.L ^ j + 2) < SequenceAverages.N0 S) (hβd : 0 ≤ Q.βd)
    {Ub : Config N (SequenceAverages.N0 S)} (hUbG : ∀ μ x, Ub μ x ∈ G.carrier)
    (hUU : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → Ub μ x = supportedConfigValue S (fineSet S X) U μ x)
    {η : ℝ} (hη0 : 0 ≤ η) (hηh : η < h) {H₀ : Form1 N (SequenceAverages.N0 S)} (hH₀l : ∀ μ x, H₀ μ x ∈ G.lieC)
    (hF : FieldBounds S X j Ub Q.βd η H₀) :
    AnalyticAt ℂ (fun H => KDirect (n := n) hG T.E z i q (formProj hG H)) H₀ := by
  set K := fbConst S j Q.βd with hKdef
  set δ := (h - η) / 2 with hδ
  set cs := 2 * h / (h + η) with hcsd
  have hhη : 0 < h + η := by linarith
  have hcs : 1 < cs := by rw [hcsd, lt_div_iff₀ hhη]; linarith
  have hhcs : h / cs = η + δ := by rw [hcsd, hδ]; field_simp; ring
  have hP0 : formProj hG H₀ = H₀ := formProj_of_mem hG hH₀l
  have hcont : Continuous fun H : Form1 N (SequenceAverages.N0 S) => K * ‖formProj hG H - H₀‖ :=
    continuous_const.mul (continuous_norm.comp
      (((formProj hG).continuous.sub continuous_const : Continuous fun H : Form1 N (SequenceAverages.N0 S) =>
        formProj hG H - H₀)))
  have hW := isOpen_lt hcont (continuous_const (y := δ))
  have hmem : H₀ ∈ {H : Form1 N (SequenceAverages.N0 S) | K * ‖formProj hG H - H₀‖ < δ} := by
    show K * ‖formProj hG H₀ - H₀‖ < δ
    rw [hP0, sub_self, norm_zero, mul_zero, hδ]; linarith
  refine KDirect_analyticAt hDT Q hSL hSame hϱ hM hj hα₀ hα₁ hα₀a hα₁a T hX hz hh hc hhα i hζ hq hN hcs hW
    (fun H hH => ?_) hmem
  have h1 := FieldBounds.of_near (H' := formProj hG H) hUbG hβd hF
  have h2 : η + K * ‖formProj hG H - H₀‖ ≤ h / cs := by
    rw [hhcs]; have : K * ‖formProj hG H - H₀‖ < δ := hH; linarith
  exact FieldBounds.congr_config hN4 hUU ⟨h1.sup.trans h2, h1.grad.trans h2, h1.holder.trans h2⟩

/-- **`𝖪_□ = 0` for a cube of `𝒢₁` and for a cube whose function vanishes**: no term treated by its box has a site of its
box at which `ζ_□ ≠ 0` (`zeta_zero_box`). -/
theorem KCube_eq_zero {S : SeqDom} {n : ℕ} (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅)
    (hL : 15 ≤ S.L) {hG : G.LieInput} (Q : PairSetting hG S) (D : OldTermData S n) (E : ℕ → TermFamily (N := N) S)
    (β : ℕ → ℝ) (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k})
    (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
    (h : Form1 N (SequenceAverages.N0 S)) (Θ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hz : (m : ℕ) = 0 ∨ ∀ y, zetaSite (S := S) (n := n) (some ⟨m, k⟩) y = 0) (H : Form1 N (SequenceAverages.N0 S)) :
    KCube Q D E β m k cZ h Θ H = 0 := by
  classical
  unfold KCube
  refine (finsum_congr fun τ => ?_).trans finsum_zero
  rw [dif_neg]
  rintro ⟨hτ, hbox, -, x, hx, hζ⟩
  rcases hz with hz | hz
  · exact hζ (zeta_zero_box hn hR hΩ hL D hτ hbox m hz k x hx)
  · exact hζ (hz x)

end RetainedSmallField
end CoreLean
