module

public import CoreLean.BoxTerms3
public import CoreLean.BoxTermsAct1
public import CoreLean.CubeTerms1
public import CoreLean.CubeTerms2

@[expose] public section

/-! # `lem:cube-terms`(i): the bound `eq:cube-box-term`

See `CubeTerms2` for the statement of the core and the form. `cube_box_term` for the terms `𝖥 = 𝐄(X, ·, z)`,
`cube_box_term_action` for the action terms `𝖥 = A(h^{(j)}_z, ·)` (the set `X' = actSet S j z`, `S_𝖥 = 1600(c₁₅𝗆)²`).
The box `Z ⊂ □^{∼4}` is a union of cubes of `π_m`, `j ⩽ m ⩽ n`, with the set of `𝖥` at the depth `½Ma_m` in `Z`.
* `cube_box_term`, `cube_box_term_action`. -/

open Set
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes
  WalkLocal SequenceIndex RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`lem:cube-terms`(i), `eq:cube-box-term`, for a term** (see the module documentation). -/
theorem cube_box_term (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a Cct : ℝ, 0 < a ∧ 0 < Cct ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb → 6 ≤ S.L ^ S.mM →
    ∀ {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {cζ : ℝ}
      (ζ : Site (SequenceAverages.N0 S) → ℝ), CubeZetaHyp S n k cζ ζ → ∀ {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ n) {m : ℕ}
      (hjm : j ≤ m) (hmn : m ≤ n) {Z : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) m) Z → Z ⊆ cube4 S n k →
    ∀ (c : ZoneChart S Q Z j (hjn.trans (Nat.le_of_succ_le hn))) {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
      (∀ z ∈ X, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) m / 2 ≤ dist z w) →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : OldFamily (S := S) Q j α₀ α₁ E₀ κ), ∀ z ∈ S.TL j ∩ X,
    ∀ (Θ : Site (SequenceAverages.N0 S) → Matˣ), (∀ x ∈ fineSet S (cube0 S n k), Θ x ∈ G.complexified) →
      (∀ x ∈ fineSet S (cube0 S n k), ∀ Z : Mat, ‖Ad (Θ x) Z‖ ≤ 3 * ‖Z‖) →
    ∀ (h H : Form1 N (SequenceAverages.N0 S)), (∀ μ x, h μ x ∈ G.lieC) → (∀ μ x, H μ x ∈ G.lieC) →
    ∀ {η γ₀ : ℝ}, 0 < η → 0 ≤ γ₀ →
      sp S.L S.k (n + 1) * sup1On S (cube4 S n k) h ≤ γ₀ → sp S.L S.k n * sup1On S (cube4 S n k) H ≤ η →
      Cct * (η + γ₀) ≤ 1 → Cct * (sp S.L S.k j / sp S.L S.k n) * (η + γ₀) ≤ min α₀ α₁ →
    ∀ d : ℝ, (∀ x, ζ x ≠ 0 → ∀ y ∈ X, d ≤ dist (S.ef x) y) →
      ‖boxInt Q Z (hjn.trans (Nat.le_of_succ_le hn)) (nearTerm c T.E X z) h (cubeAp S n k Θ H)
          (cubeFieldA S Θ ζ H)‖ ≤
        Cct / min α₀ α₁ * (E₀ * Real.exp (-κ * linearSize S j X)) * (sp S.L S.k j / sp S.L S.k n) * η *
          Real.exp (-(P₀.δ / 2) * max 0 (d / sp S.L S.k j - 3 / 2)) := by
  classical
  obtain ⟨aT, c₀, K₀, c₂₀, C₂₀, haT, hc₀, hK₀, hc₂₀, hC₂₀, hBT⟩ := box_terms_ii G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨aF, c₂₀F, C₂₀F, cF, rF, haF, hc₂₀F, -, -, -, hBF⟩ := box_function_term G hG hGc hconn R₀ P₀ hP₀
  set a := min aT aF with hadef
  have ha : 0 < a := lt_min haT haF
  refine ⟨a, max (max (3 / c₀) (3 * K₀ / c₂₀)) (3 * C₂₀ * K₀) + 1, ha, by positivity, ?_⟩
  intro S Q hSL hSame hϱ hM hβd hM6 n hn k cζ ζ hζ j hj1 hjn m hjm hmn Z hZm hZ4 c X hXl hfarX α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a
    T z hz Θ hΘC hΘK h H hhl hHl η γ₀ hη hγ₀ hhs hHs hC1 hC2 d hd
  set Cct := max (max (3 / c₀) (3 * K₀ / c₂₀)) (3 * C₂₀ * K₀) + 1 with hCctdef
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hmk : m ≤ S.k := hmn.trans hnk
  set hr := sp S.L S.k j / sp S.L S.k n with hrdef
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hspn1 := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have hr0 : 0 < hr := div_pos hspj hspn
  have hr1 : hr ≤ 1 := (div_le_one hspn).2 (Lattices.SeqDom.sp_mono S hjn)
  have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have hCct1 : 1 ≤ Cct := by
    have : 0 ≤ max (max (3 / c₀) (3 * K₀ / c₂₀)) (3 * C₂₀ * K₀) :=
      le_trans (by positivity) (le_max_left _ _)
    linarith only [this]
  obtain ⟨hAl, hδl, -, hAb, hδb, -⟩ := cube_fields hG hnk k hζ hΘC hΘK hHl hHs hM6 hjn
  have hZj : IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z := isCubeUnion_lower S hmk (by omega) hZm
  -- the gauge form in the unit `a_j`
  have hhb : ∀ μ x, x ∈ bondsOf (fineSet S Z) μ → sp S.L S.k j * ‖h μ x‖ ≤ hr * γ₀ := fun μ x hx => by
    have h1 : ‖h μ x‖ ≤ sup1On S (cube4 S n k) h :=
      le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S (cube4 S n k)) q.1)
        (f := fun q => ‖h q.1 q.2‖) (a := (μ, x)) ⟨hZ4 hx.1, hZ4 hx.2⟩
    have h2 : sp S.L S.k n * ‖h μ x‖ ≤ γ₀ := by
      have := mul_le_mul_of_nonneg_left h1 hspn.le
      have h3 : sp S.L S.k n * sup1On S (cube4 S n k) h ≤ sp S.L S.k (n + 1) * sup1On S (cube4 S n k) h :=
        mul_le_mul_of_nonneg_right (Lattices.SeqDom.sp_mono S (Nat.le_succ n)) (supOn_nonneg fun _ => norm_nonneg _)
      linarith only [this, h3, hhs]
    rw [hrdef, div_mul_eq_mul_div, le_div_iff₀ hspn]
    nlinarith only [h2, hspj]
  have hα : 0 < 3 * hr * η := by positivity
  have hsum : 3 * hr * η + hr * γ₀ ≤ 3 * (hr * (η + γ₀)) := by nlinarith only [hr0, hγ₀]
  have hαγ : 3 * hr * η + hr * γ₀ ≤ c₀ := by
    have m1 := le_max_left (3 / c₀) (3 * K₀ / c₂₀)
    have m2 := le_max_left (max (3 / c₀) (3 * K₀ / c₂₀)) (3 * C₂₀ * K₀)
    have h1 : 3 / c₀ ≤ Cct := by rw [hCctdef]; linarith only [m1, m2]
    have h2 : hr * (η + γ₀) ≤ η + γ₀ := mul_le_of_le_one_left (by positivity) hr1
    have h3 : 3 / c₀ * (η + γ₀) ≤ 1 := (mul_le_mul_of_nonneg_right h1 (by positivity)).trans hC1
    rw [div_mul_eq_mul_div, div_le_one hc₀] at h3
    linarith only [hsum, h2, h3]
  have hrad : K₀ * (3 * hr * η + hr * γ₀) ≤ c₂₀ * min α₀ α₁ := by
    have m1 := le_max_right (3 / c₀) (3 * K₀ / c₂₀)
    have m2 := le_max_left (max (3 / c₀) (3 * K₀ / c₂₀)) (3 * C₂₀ * K₀)
    have h1 : 3 * K₀ / c₂₀ ≤ Cct := by rw [hCctdef]; linarith only [m1, m2]
    have h2 : 3 * K₀ / c₂₀ * (hr * (η + γ₀)) ≤ min α₀ α₁ := by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ hr * (η + γ₀))
      nlinarith only [this, hC2]
    rw [div_mul_eq_mul_div, div_le_iff₀ hc₂₀] at h2
    have := mul_le_mul_of_nonneg_left hsum hK₀
    nlinarith only [this, h2]
  -- the integrand
  have hpt : ∀ t ∈ Ι (0 : ℝ) 1, ‖fderiv ℂ (nearTerm c T.E X z)
      (projL hG (boxB Q Z j (hjn.trans hnk) h ((t : ℂ) • cubeAp S n k Θ H)))
      (projL hG (fderiv ℂ (boxB Q Z j (hjn.trans hnk) h) ((t : ℂ) • cubeAp S n k Θ H)
        (cubeFieldA S Θ ζ H)))‖ ≤
      C₂₀ / min α₀ α₁ * (E₀ * Real.exp (-κ * linearSize S j X)) * (K₀ * (3 * hr * η)) *
        Real.exp (-(P₀.δ / 2) * max 0 (d / sp S.L S.k j - 3 / 2)) := fun t ht => by
    rw [uIoc_of_le zero_le_one] at ht
    have ht1 : ‖(t : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2
    refine hBT S Q hSL hSame hϱ hM hβd hmk hj1 hjm hZj c hXl hfarX hα₀ hα₁ (hα₀a.trans (min_le_left _ _))
      (hα₁a.trans (min_le_left _ _)) T z hz h
      ((t : ℂ) • cubeAp S n k Θ H) (cubeFieldA S Θ ζ H)
      (fun μ x => (G.lieCSubmodule hG).smul_mem _ (hAl μ x)) hδl hhl (by positivity) hα le_rfl hαγ hrad
      (fun μ x _ => ?_) (fun μ x hx => hδb μ x ⟨hZ4 hx.1, hZ4 hx.2⟩) hhb d (fun μ x ⟨y, hy, hxy⟩ => ?_)
    · show sp S.L S.k j * ‖(t : ℂ) • cubeAp S n k Θ H μ x‖ ≤ _
      rw [norm_smul]
      have h1 := hAb μ x
      have h0 := norm_nonneg (cubeAp S n k Θ H μ x)
      have h2 := mul_le_mul_of_nonneg_right ht1 (mul_nonneg hspj.le h0)
      have e : sp S.L S.k j * (‖(t : ℂ)‖ * ‖cubeAp S n k Θ H μ x‖) =
          ‖(t : ℂ)‖ * (sp S.L S.k j * ‖cubeAp S n k Θ H μ x‖) := by ring
      rw [e]
      linarith only [h1, h2]
    · have hz0 : ζ x = 0 := by
        by_contra hne
        have := hd x hne y hy
        linarith only [this, hxy]
      show Ad (Θ x) (zetaField S ζ H μ x) = 0
      simp only [zetaField, hz0, Complex.ofReal_zero, zero_smul]
      simp [Ad]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [sub_zero, abs_one, mul_one] at hint
  refine hint.trans ?_
  -- the constants
  obtain ⟨hhol, -⟩ := hBF S Q hSL hSame hϱ hM hβd hmk hj1 hjm hZj c hXl hfarX hα₀ hα₁
    (hα₀a.trans (min_le_right _ _)) (hα₁a.trans (min_le_right _ _)) T z hz
  have hE : 0 ≤ E₀ * Real.exp (-κ * linearSize S j X) :=
    (norm_nonneg _).trans (hhol 0 (by rw [norm_zero]; positivity)).2
  have m3 := le_max_right (max (3 / c₀) (3 * K₀ / c₂₀)) (3 * C₂₀ * K₀)
  have hC3 : 3 * C₂₀ * K₀ ≤ Cct := by rw [hCctdef]; linarith only [m3]
  have hex := Real.exp_pos (-(P₀.δ / 2) * max 0 (d / sp S.L S.k j - 3 / 2))
  have hX0 : 0 ≤ E₀ * Real.exp (-κ * linearSize S j X) * hr * η *
      Real.exp (-(P₀.δ / 2) * max 0 (d / sp S.L S.k j - 3 / 2)) / min α₀ α₁ := by positivity
  have e1 : C₂₀ / min α₀ α₁ * (E₀ * Real.exp (-κ * linearSize S j X)) * (K₀ * (3 * hr * η)) *
      Real.exp (-(P₀.δ / 2) * max 0 (d / sp S.L S.k j - 3 / 2)) =
      (3 * C₂₀ * K₀) * (E₀ * Real.exp (-κ * linearSize S j X) * hr * η *
        Real.exp (-(P₀.δ / 2) * max 0 (d / sp S.L S.k j - 3 / 2)) / min α₀ α₁) := by ring
  have e2 : Cct / min α₀ α₁ * (E₀ * Real.exp (-κ * linearSize S j X)) * hr * η *
      Real.exp (-(P₀.δ / 2) * max 0 (d / sp S.L S.k j - 3 / 2)) =
      Cct * (E₀ * Real.exp (-κ * linearSize S j X) * hr * η *
        Real.exp (-(P₀.δ / 2) * max 0 (d / sp S.L S.k j - 3 / 2)) / min α₀ α₁) := by ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right hC3 hX0

/-- **`lem:cube-terms`(i), `eq:cube-box-term`, for an action term** (see the module documentation). -/
theorem cube_box_term_action (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a c₁₅ Cct : ℝ, 0 < a ∧ 0 < c₁₅ ∧ 0 < Cct ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb → 6 ≤ S.L ^ S.mM →
    ∀ {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {cζ : ℝ}
      (ζ : Site (SequenceAverages.N0 S) → ℝ), CubeZetaHyp S n k cζ ζ → ∀ {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ n) {m : ℕ}
      (hjm : j ≤ m) (hmn : m ≤ n) {Z : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) m) Z → Z ⊆ cube4 S n k →
    ∀ (c : ZoneChart S Q Z j (hjn.trans (Nat.le_of_succ_le hn))) (z : Site (SequenceAverages.N0 S)),
      (∀ p ∈ actSet S j z, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) m / 2 ≤ dist p w) →
    ∀ {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (Θ : Site (SequenceAverages.N0 S) → Matˣ), (∀ x ∈ fineSet S (cube0 S n k), Θ x ∈ G.complexified) →
      (∀ x ∈ fineSet S (cube0 S n k), ∀ Z : Mat, ‖Ad (Θ x) Z‖ ≤ 3 * ‖Z‖) →
    ∀ (h H : Form1 N (SequenceAverages.N0 S)), (∀ μ x, h μ x ∈ G.lieC) → (∀ μ x, H μ x ∈ G.lieC) →
    ∀ {η γ₀ : ℝ}, 0 < η → 0 ≤ γ₀ →
      sp S.L S.k (n + 1) * sup1On S (cube4 S n k) h ≤ γ₀ → sp S.L S.k n * sup1On S (cube4 S n k) H ≤ η →
      Cct * (η + γ₀) ≤ 1 → Cct * (sp S.L S.k j / sp S.L S.k n) * (η + γ₀) ≤ min α₀ α₁ →
    ∀ d : ℝ, (∀ x, ζ x ≠ 0 → ∀ y ∈ actSet S j z, d ≤ dist (S.ef x) y) →
      ‖boxInt Q Z (hjn.trans (Nat.le_of_succ_le hn)) (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B))) h (cubeAp S n k Θ H)
          (cubeFieldA S Θ ζ H)‖ ≤
        Cct / min α₀ α₁ * (1600 * (c₁₅ * min α₀ α₁) ^ 2) * (sp S.L S.k j / sp S.L S.k n) * η *
          Real.exp (-(P₀.δ / 2) * max 0 (d / sp S.L S.k j - 3 / 2)) := by
  classical
  obtain ⟨aT, c₀, K₀, c₁₅, c₂₀, C₂₀, haT, hc₀, hK₀, hc₁₅, hc₂₀, hC₂₀, hBT⟩ :=
    box_terms_ii_action G hG hGc hconn R₀ P₀ hP₀
  set a := min aT aT with hadef
  have ha : 0 < a := lt_min haT haT
  refine ⟨a, c₁₅, max (max (3 / c₀) (3 * K₀ / c₂₀)) (3 * C₂₀ * K₀) + 1, ha, hc₁₅, by positivity, ?_⟩
  intro S Q hSL hSame hϱ hM hβd hM6 n hn k cζ ζ hζ j hj1 hjn m hjm hmn Z hZm hZ4 c z hfarX α₀ α₁ hα₀ hα₁ hα₀a hα₁a
    Θ hΘC hΘK h H hhl hHl η γ₀ hη hγ₀ hhs hHs hC1 hC2 d hd
  set Cct := max (max (3 / c₀) (3 * K₀ / c₂₀)) (3 * C₂₀ * K₀) + 1 with hCctdef
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hmk : m ≤ S.k := hmn.trans hnk
  set hr := sp S.L S.k j / sp S.L S.k n with hrdef
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hspn1 := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have hr0 : 0 < hr := div_pos hspj hspn
  have hr1 : hr ≤ 1 := (div_le_one hspn).2 (Lattices.SeqDom.sp_mono S hjn)
  have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have hCct1 : 1 ≤ Cct := by
    have : 0 ≤ max (max (3 / c₀) (3 * K₀ / c₂₀)) (3 * C₂₀ * K₀) :=
      le_trans (by positivity) (le_max_left _ _)
    linarith only [this]
  obtain ⟨hAl, hδl, -, hAb, hδb, -⟩ := cube_fields hG hnk k hζ hΘC hΘK hHl hHs hM6 hjn
  have hZj : IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z := isCubeUnion_lower S hmk (by omega) hZm
  -- the gauge form in the unit `a_j`
  have hhb : ∀ μ x, x ∈ bondsOf (fineSet S Z) μ → sp S.L S.k j * ‖h μ x‖ ≤ hr * γ₀ := fun μ x hx => by
    have h1 : ‖h μ x‖ ≤ sup1On S (cube4 S n k) h :=
      le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S (cube4 S n k)) q.1)
        (f := fun q => ‖h q.1 q.2‖) (a := (μ, x)) ⟨hZ4 hx.1, hZ4 hx.2⟩
    have h2 : sp S.L S.k n * ‖h μ x‖ ≤ γ₀ := by
      have := mul_le_mul_of_nonneg_left h1 hspn.le
      have h3 : sp S.L S.k n * sup1On S (cube4 S n k) h ≤ sp S.L S.k (n + 1) * sup1On S (cube4 S n k) h :=
        mul_le_mul_of_nonneg_right (Lattices.SeqDom.sp_mono S (Nat.le_succ n)) (supOn_nonneg fun _ => norm_nonneg _)
      linarith only [this, h3, hhs]
    rw [hrdef, div_mul_eq_mul_div, le_div_iff₀ hspn]
    nlinarith only [h2, hspj]
  have hα : 0 < 3 * hr * η := by positivity
  have hsum : 3 * hr * η + hr * γ₀ ≤ 3 * (hr * (η + γ₀)) := by nlinarith only [hr0, hγ₀]
  have hαγ : 3 * hr * η + hr * γ₀ ≤ c₀ := by
    have m1 := le_max_left (3 / c₀) (3 * K₀ / c₂₀)
    have m2 := le_max_left (max (3 / c₀) (3 * K₀ / c₂₀)) (3 * C₂₀ * K₀)
    have h1 : 3 / c₀ ≤ Cct := by rw [hCctdef]; linarith only [m1, m2]
    have h2 : hr * (η + γ₀) ≤ η + γ₀ := mul_le_of_le_one_left (by positivity) hr1
    have h3 : 3 / c₀ * (η + γ₀) ≤ 1 := (mul_le_mul_of_nonneg_right h1 (by positivity)).trans hC1
    rw [div_mul_eq_mul_div, div_le_one hc₀] at h3
    linarith only [hsum, h2, h3]
  have hrad : K₀ * (3 * hr * η + hr * γ₀) ≤ c₂₀ * min α₀ α₁ := by
    have m1 := le_max_right (3 / c₀) (3 * K₀ / c₂₀)
    have m2 := le_max_left (max (3 / c₀) (3 * K₀ / c₂₀)) (3 * C₂₀ * K₀)
    have h1 : 3 * K₀ / c₂₀ ≤ Cct := by rw [hCctdef]; linarith only [m1, m2]
    have h2 : 3 * K₀ / c₂₀ * (hr * (η + γ₀)) ≤ min α₀ α₁ := by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ hr * (η + γ₀))
      nlinarith only [this, hC2]
    rw [div_mul_eq_mul_div, div_le_iff₀ hc₂₀] at h2
    have := mul_le_mul_of_nonneg_left hsum hK₀
    nlinarith only [this, h2]
  -- the integrand
  have hpt : ∀ t ∈ Ι (0 : ℝ) 1, ‖fderiv ℂ (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B)))
      (projL hG (boxB Q Z j (hjn.trans hnk) h ((t : ℂ) • cubeAp S n k Θ H)))
      (projL hG (fderiv ℂ (boxB Q Z j (hjn.trans hnk) h) ((t : ℂ) • cubeAp S n k Θ H)
        (cubeFieldA S Θ ζ H)))‖ ≤
      C₂₀ / min α₀ α₁ * (1600 * (c₁₅ * min α₀ α₁) ^ 2) * (K₀ * (3 * hr * η)) *
        Real.exp (-(P₀.δ / 2) * max 0 (d / sp S.L S.k j - 3 / 2)) := fun t ht => by
    rw [uIoc_of_le zero_le_one] at ht
    have ht1 : ‖(t : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2
    refine hBT S Q hSL hSame hϱ hM hβd hmk hj1 hjm hZj c z hfarX hα₀ hα₁ (hα₀a.trans (min_le_left _ _))
      (hα₁a.trans (min_le_left _ _)) h
      ((t : ℂ) • cubeAp S n k Θ H) (cubeFieldA S Θ ζ H)
      (fun μ x => (G.lieCSubmodule hG).smul_mem _ (hAl μ x)) hδl hhl (by positivity) hα le_rfl hαγ hrad
      (fun μ x _ => ?_) (fun μ x hx => hδb μ x ⟨hZ4 hx.1, hZ4 hx.2⟩) hhb d (fun μ x ⟨y, hy, hxy⟩ => ?_)
    · show sp S.L S.k j * ‖(t : ℂ) • cubeAp S n k Θ H μ x‖ ≤ _
      rw [norm_smul]
      have h1 := hAb μ x
      have h0 := norm_nonneg (cubeAp S n k Θ H μ x)
      have h2 := mul_le_mul_of_nonneg_right ht1 (mul_nonneg hspj.le h0)
      have e : sp S.L S.k j * (‖(t : ℂ)‖ * ‖cubeAp S n k Θ H μ x‖) =
          ‖(t : ℂ)‖ * (sp S.L S.k j * ‖cubeAp S n k Θ H μ x‖) := by ring
      rw [e]
      linarith only [h1, h2]
    · have hz0 : ζ x = 0 := by
        by_contra hne
        have := hd x hne y hy
        linarith only [this, hxy]
      show Ad (Θ x) (zetaField S ζ H μ x) = 0
      simp only [zetaField, hz0, Complex.ofReal_zero, zero_smul]
      simp [Ad]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [sub_zero, abs_one, mul_one] at hint
  refine hint.trans ?_
  -- the constants
  have hE : 0 ≤ (1600 * (c₁₅ * min α₀ α₁) ^ 2) := by positivity
  have m3 := le_max_right (max (3 / c₀) (3 * K₀ / c₂₀)) (3 * C₂₀ * K₀)
  have hC3 : 3 * C₂₀ * K₀ ≤ Cct := by rw [hCctdef]; linarith only [m3]
  have hex := Real.exp_pos (-(P₀.δ / 2) * max 0 (d / sp S.L S.k j - 3 / 2))
  have hX0 : 0 ≤ 1600 * (c₁₅ * min α₀ α₁) ^ 2 * hr * η *
      Real.exp (-(P₀.δ / 2) * max 0 (d / sp S.L S.k j - 3 / 2)) / min α₀ α₁ := by positivity
  have e1 : C₂₀ / min α₀ α₁ * (1600 * (c₁₅ * min α₀ α₁) ^ 2) * (K₀ * (3 * hr * η)) *
      Real.exp (-(P₀.δ / 2) * max 0 (d / sp S.L S.k j - 3 / 2)) =
      (3 * C₂₀ * K₀) * (1600 * (c₁₅ * min α₀ α₁) ^ 2 * hr * η *
        Real.exp (-(P₀.δ / 2) * max 0 (d / sp S.L S.k j - 3 / 2)) / min α₀ α₁) := by ring
  have e2 : Cct / min α₀ α₁ * (1600 * (c₁₅ * min α₀ α₁) ^ 2) * hr * η *
      Real.exp (-(P₀.δ / 2) * max 0 (d / sp S.L S.k j - 3 / 2)) =
      Cct * (1600 * (c₁₅ * min α₀ α₁) ^ 2 * hr * η *
        Real.exp (-(P₀.δ / 2) * max 0 (d / sp S.L S.k j - 3 / 2)) / min α₀ α₁) := by ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right hC3 hX0

end RetainedSmallField
end CoreLean

end
