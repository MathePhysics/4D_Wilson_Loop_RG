module

public import CoreLean.CubeTerms5
public import CoreLean.CubeReal2

@[expose] public section

/-! # `lem:cube-terms`(ii): the term of a box at real data

BALABAN_CORE.tex (`959793639893`), `lem:cube-terms`(ii): "`𝖼^Z_𝖥 = ∫₀¹ ∂/∂τ F^Z(e^{ia₀(t + τζ_□)𝓗}𝐔|_Z)|_{τ=0} dt`"
(`eq:cube-box-real`), with the proof: "`F^Z` at it is `𝖥̃^Z(B^Z(𝐀'_t + τδ𝐀))` (Lemma `lem:box-function`). The derivative
with respect to `τ` at `τ = 0` is the integrand of `𝖼^Z_𝖥`, by the chain rule."

`cube_box_real` (for a term), `cube_box_real_action` (for an action term): in the setting of `cube_box_term` with real
data as in `cube_real_small`, and with a radius `r_Z` of `F^Z` with `C_cth(η + γ₀) < r_Z ⩽ r_B, c'𝗆` (the radii of
`lem:box-function`(i)), the number `boxInt` is the integral over `t ∈ [0, 1]` of the derivative at `r = 0` of
`r ↦ F^Z(e^{ia₀(t + rζ_□)𝓗}𝐔)`, in the form of `box_division`. For `|r| < 1` the configuration is small in the gauge
`Θ` with the data `B^Z(t𝐀' + rδ𝐀)` (`cube_real_small`), so that `F^Z` at it is `𝖥(B^Z(t𝐀' + rδ𝐀))`; this is
complex differentiable in the field at `t𝐀'` (`boxB_joint_analytic`, `lem:box-function`(i)), and the chain rule gives
the derivative.
* `deriv_boxF_eq`, `cube_box_real`, `cube_box_real_action`. -/

open Set Filter Topology
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes
  WalkLocal SequenceIndex RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The derivative along the line** `r ↦ 𝖥(B(A + rδA))`, `r` real, where `𝖥 ∘ P` and `B` are complex differentiable,
and a function which agrees with it near `0`. -/
theorem deriv_boxF_eq {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] (Bf : E → V) (P : V →L[ℂ] W) (F : W → ℂ) (A δA : E)
    (hB : DifferentiableAt ℂ Bf A) (hF : DifferentiableAt ℂ F (P (Bf A))) (f : ℝ → ℂ)
    (hf : f =ᶠ[𝓝 0] fun r : ℝ => F (P (Bf (A + (r : ℂ) • δA)))) :
    deriv f 0 = fderiv ℂ F (P (Bf A)) (P (fderiv ℂ Bf A δA)) := by
  rw [hf.deriv_eq]
  have hℓ : HasDerivAt (fun r : ℝ => A + (r : ℂ) • δA) δA 0 := by
    have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) • δA) ((1 : ℂ) • δA) 0 :=
      (Complex.ofRealCLM.hasDerivAt (x := 0)).smul_const δA
    rw [one_smul] at h1
    exact h1.const_add A
  have hΦ : HasFDerivAt (fun X => F (P (Bf X))) ((fderiv ℂ F (P (Bf A))).comp (P.comp (fderiv ℂ Bf A))) A :=
    hF.hasFDerivAt.comp A (P.hasFDerivAt.comp A hB.hasFDerivAt)
  have hΦ0 : HasFDerivAt (fun X => F (P (Bf X))) ((fderiv ℂ F (P (Bf A))).comp (P.comp (fderiv ℂ Bf A)))
      (A + ((0 : ℝ) : ℂ) • δA) := by
    rw [Complex.ofReal_zero, zero_smul, add_zero]; exact hΦ
  have := (hΦ0.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) hℓ
  exact this.deriv

/-- **`lem:cube-terms`(ii), `eq:cube-box-real`, for a term** (see the module documentation). -/
theorem cube_box_real (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a Cct rB c' : ℝ, 0 < a ∧ 0 < Cct ∧ 0 < rB ∧ 0 < c' ∧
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
    ∀ (Θ : Site (SequenceAverages.N0 S) → Matˣ), (∀ x, Θ x ∈ G.carrier) →
      (∀ x ∈ fineSet S (cube0 S n k), Θ x ∈ G.complexified) →
      (∀ x ∈ fineSet S (cube0 S n k), ∀ Z : Mat, ‖Ad (Θ x) Z‖ ≤ 3 * ‖Z‖) →
    ∀ (h H : Form1 N (SequenceAverages.N0 S)), (∀ μ x, h μ x ∈ G.lie) → (∀ μ x, H μ x ∈ G.lie) →
    ∀ (U : Config N (SequenceAverages.N0 S)),
      (∀ μ x, x ∈ bondsOf (fineSet S (cube4 S n k)) μ → U.gauge Θ μ x = expU ((Complex.I * aC S) • h μ x)) →
    ∀ {η γ₀ : ℝ}, 0 < η → 0 ≤ γ₀ →
      sp S.L S.k (n + 1) * sup1On S (cube4 S n k) h ≤ γ₀ → sp S.L S.k n * sup1On S (cube4 S n k) H ≤ η →
      Cct * (η + γ₀) ≤ 1 → Cct * (sp S.L S.k j / sp S.L S.k n) * (η + γ₀) ≤ min α₀ α₁ →
    ∀ rZ : ℝ, Cct * (sp S.L S.k j / sp S.L S.k n) * (η + γ₀) < rZ → rZ ≤ rB → rZ ≤ c' * min α₀ α₁ →
      boxInt Q Z (hjn.trans (Nat.le_of_succ_le hn)) (nearTerm c T.E X z) h (cubeAp S n k Θ H)
          (cubeFieldA S Θ ζ H) =
        ∫ t in (0 : ℝ)..1, deriv (fun r : ℝ => boxF Q Z j (hjn.trans (Nat.le_of_succ_le hn)) rZ (nearTerm c T.E X z)
          (expMul (aC S) (fun ν y => ((t + r * ζ y : ℝ) : ℂ) • H ν y) U)) 0 := by
  classical
  obtain ⟨aF, c₂₀F, C₂₀F, cF, rF, haF, hc₂₀F, -, hcF, hrF, hBF⟩ := box_function_term G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c₀, K₀, hc₀, hK₀, hBS⟩ := boxB_sizes G hG hGc R₀ P₀ hP₀
  obtain ⟨c₁, hc₁, hJA⟩ := boxB_joint_analytic G hG hGc R₀ P₀ hP₀
  obtain ⟨Cr, hCr, hRS⟩ := cube_real_small G hG hGc R₀ P₀ hP₀
  refine ⟨aF, max (max (3 / c₁) (3 / c₀)) (max (3 * K₀ / c₂₀F) Cr) + 1, rF, cF, haF, by positivity, hrF, hcF, ?_⟩
  intro S Q hSL hSame hϱ hM hβd hM6 n hn k cζ ζ hζ j hj1 hjn m hjm hmn Z hZm hZ4 c X hXl hfarX α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a
    T z hz Θ hΘG hΘC hΘK h H hhl hHl U hU η γ₀ hη hγ₀ hhs hHs hC1 hC2 rZ hrZ hrB hrc
  set Cct := max (max (3 / c₁) (3 / c₀)) (max (3 * K₀ / c₂₀F) Cr) + 1 with hCctdef
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hmk : m ≤ S.k := hmn.trans hnk
  have hj : j ≤ S.k := hjn.trans hnk
  set hr := sp S.L S.k j / sp S.L S.k n with hrdef
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hr0 : 0 < hr := div_pos hspj hspn
  have hr1 : hr ≤ 1 := (div_le_one hspn).2 (Lattices.SeqDom.sp_mono S hjn)
  have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have hηγ : 0 < η + γ₀ := by positivity
  have hHlC : ∀ μ x, H μ x ∈ G.lieC := fun μ x => G.lie_subset_lieC (hHl μ x)
  have hhlC : ∀ μ x, h μ x ∈ G.lieC := fun μ x => G.lie_subset_lieC (hhl μ x)
  obtain ⟨hAl, -, -, hAb, -, -⟩ := cube_fields hG hnk k hζ hΘC hΘK hHlC hHs hM6 hjn
  have hZj : IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z := isCubeUnion_lower S hmk (by omega) hZm
  have hm1 := le_max_left (max (3 / c₁) (3 / c₀)) (max (3 * K₀ / c₂₀F) Cr)
  have hm2 := le_max_right (max (3 / c₁) (3 / c₀)) (max (3 * K₀ / c₂₀F) Cr)
  have hm3 := le_max_left (3 / c₁) (3 / c₀)
  have hm4 := le_max_right (3 / c₁) (3 / c₀)
  have hm5 := le_max_left (3 * K₀ / c₂₀F) Cr
  have hm6 := le_max_right (3 * K₀ / c₂₀F) Cr
  have hCrC : Cr ≤ Cct := by rw [hCctdef]; linarith only [hm2, hm6]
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
  have h2' : hr * (η + γ₀) ≤ η + γ₀ := mul_le_of_le_one_left (by positivity) hr1
  have hsmall : ∀ {c'' : ℝ}, 0 < c'' → 3 / c'' ≤ Cct → 3 * hr * η + hr * γ₀ ≤ c'' := fun {c''} hc' h1 => by
    have h3 : 3 / c'' * (η + γ₀) ≤ 1 := (mul_le_mul_of_nonneg_right h1 (by positivity)).trans hC1
    rw [div_mul_eq_mul_div, div_le_one hc'] at h3
    linarith only [hsum, h2', h3]
  have hαγ1 : 3 * hr * η + hr * γ₀ ≤ c₁ := hsmall hc₁ (by rw [hCctdef]; linarith only [hm1, hm3])
  have hαγ0 : 3 * hr * η + hr * γ₀ ≤ c₀ := hsmall hc₀ (by rw [hCctdef]; linarith only [hm1, hm4])
  have hrad : K₀ * (3 * hr * η + hr * γ₀) ≤ c₂₀F * min α₀ α₁ := by
    have h1 : 3 * K₀ / c₂₀F ≤ Cct := by rw [hCctdef]; linarith only [hm2, hm5]
    have h2 : 3 * K₀ / c₂₀F * (hr * (η + γ₀)) ≤ min α₀ α₁ := by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ hr * (η + γ₀))
      nlinarith only [this, hC2]
    rw [div_mul_eq_mul_div, div_le_iff₀ hc₂₀F] at h2
    have := mul_le_mul_of_nonneg_left hsum hK₀
    nlinarith only [this, h2]
  obtain ⟨hhol, hgauge, -⟩ := hBF S Q hSL hSame hϱ hM hβd hmk hj1 hjm hZj c hXl hfarX hα₀ hα₁ hα₀a hα₁a T z hz
  have hCr1 : Cr * (η + γ₀) ≤ 1 := (mul_le_mul_of_nonneg_right hCrC hηγ.le).trans hC1
  have hCrr : Cr * hr * (η + γ₀) < rZ := by
    have := mul_le_mul_of_nonneg_right hCrC (by positivity : (0 : ℝ) ≤ hr * (η + γ₀))
    linarith only [this, hrZ]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  -- the field `t𝐀'`
  have ht1 : ‖(t : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
  have hl : ∀ μ x, ((t : ℂ) • cubeAp S n k Θ H) μ x ∈ G.lieC := fun μ x => (G.lieCSubmodule hG).smul_mem _ (hAl μ x)
  have hb : ∀ μ x, x ∈ bondsOf (fineSet S Z) μ →
      sp S.L S.k j * ‖((t : ℂ) • cubeAp S n k Θ H) μ x‖ ≤ 3 * hr * η := fun μ x _ => by
    show sp S.L S.k j * ‖(t : ℂ) • cubeAp S n k Θ H μ x‖ ≤ _
    rw [norm_smul]
    have h1 := hAb μ x
    have h0 := norm_nonneg (cubeAp S n k Θ H μ x)
    have h2 := mul_le_mul_of_nonneg_right ht1 (mul_nonneg hspj.le h0)
    have e : sp S.L S.k j * (‖(t : ℂ)‖ * ‖cubeAp S n k Θ H μ x‖) =
        ‖(t : ℂ)‖ * (sp S.L S.k j * ‖cubeAp S n k Θ H μ x‖) := by ring
    rw [e]
    linarith only [h1, h2]
  have hBd : DifferentiableAt ℂ (boxB Q Z j hj h) ((t : ℂ) • cubeAp S n k Θ H) :=
    (AnalyticAt.comp (g := fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
        boxB Q Z j hj p.1 p.2) (f := fun A => (h, A))
      (hJA S Q hSL hSame hϱ hM hj1 hj hZj h _ hl hhlC hα (by positivity) hαγ1 hb hhb)
      (analyticAt_const.prod analyticAt_id)).differentiableAt
  obtain ⟨-, hBl, hBn, -, -⟩ := hBS S Q hSL hSame hϱ hM hj1 hj hZj h _ _ hl hl hhlC (by positivity) hα le_rfl
    hαγ0 hb hb hhb
  have hFa : DifferentiableAt ℂ (nearTerm c T.E X z) (projL hG (boxB Q Z j hj h ((t : ℂ) • cubeAp S n k Θ H))) := by
    refine (hhol _ ?_).1.differentiableAt
    rw [norm_projL_of_mem hG hBl]
    have := hBn.trans hrad
    have h2 : c₂₀F * min α₀ α₁ < 2 * c₂₀F * min α₀ α₁ := by nlinarith only [hc₂₀F, hmn0]
    linarith only [this, h2]
  symm
  refine deriv_boxF_eq (boxB Q Z j hj h) (projL hG) (nearTerm c T.E X z) ((t : ℂ) • cubeAp S n k Θ H)
    (cubeFieldA S Θ ζ H) hBd hFa _ ?_
  -- near `r = 0` the function is `𝖥(B^Z(t𝐀' + rδ𝐀))`
  filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with r hr'
  have hs := hRS S Q hSL hSame hϱ hM hM6 hn k ζ hζ hj1 hjn hjm hmn hZm hZ4 Θ hΘG hΘC hΘK h H hhl hHl U hU hη hγ₀ hhs hHs
    hCr1 rZ hCrr t ht r (abs_le.2 ⟨hr'.1.le, hr'.2.le⟩)
  rw [(hgauge rZ hrB hrc _ _ _ hs).1, liftLie_eq_projL]

/-- **`lem:cube-terms`(ii), `eq:cube-box-real`, for an action term** (see the module documentation). -/
theorem cube_box_real_action (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a Cct rB : ℝ, 0 < a ∧ 0 < Cct ∧ 0 < rB ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb → 6 ≤ S.L ^ S.mM →
    ∀ {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {cζ : ℝ}
      (ζ : Site (SequenceAverages.N0 S) → ℝ), CubeZetaHyp S n k cζ ζ → ∀ {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ n) {m : ℕ}
      (hjm : j ≤ m) (hmn : m ≤ n) {Z : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) m) Z → Z ⊆ cube4 S n k →
    ∀ (c : ZoneChart S Q Z j (hjn.trans (Nat.le_of_succ_le hn))) (z : Site (SequenceAverages.N0 S)),
      (∀ p ∈ actSet S j z, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) m / 2 ≤ dist p w) →
    ∀ {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (Θ : Site (SequenceAverages.N0 S) → Matˣ), (∀ x, Θ x ∈ G.carrier) →
      (∀ x ∈ fineSet S (cube0 S n k), Θ x ∈ G.complexified) →
      (∀ x ∈ fineSet S (cube0 S n k), ∀ Z : Mat, ‖Ad (Θ x) Z‖ ≤ 3 * ‖Z‖) →
    ∀ (h H : Form1 N (SequenceAverages.N0 S)), (∀ μ x, h μ x ∈ G.lie) → (∀ μ x, H μ x ∈ G.lie) →
    ∀ (U : Config N (SequenceAverages.N0 S)),
      (∀ μ x, x ∈ bondsOf (fineSet S (cube4 S n k)) μ → U.gauge Θ μ x = expU ((Complex.I * aC S) • h μ x)) →
    ∀ {η γ₀ : ℝ}, 0 < η → 0 ≤ γ₀ →
      sp S.L S.k (n + 1) * sup1On S (cube4 S n k) h ≤ γ₀ → sp S.L S.k n * sup1On S (cube4 S n k) H ≤ η →
      Cct * (η + γ₀) ≤ 1 → Cct * (sp S.L S.k j / sp S.L S.k n) * (η + γ₀) ≤ min α₀ α₁ →
    ∀ rZ : ℝ, Cct * (sp S.L S.k j / sp S.L S.k n) * (η + γ₀) < rZ → rZ ≤ rB →
      boxInt Q Z (hjn.trans (Nat.le_of_succ_le hn)) (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B))) h (cubeAp S n k Θ H)
          (cubeFieldA S Θ ζ H) =
        ∫ t in (0 : ℝ)..1, deriv (fun r : ℝ => boxF Q Z j (hjn.trans (Nat.le_of_succ_le hn)) rZ
          (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B)))
          (expMul (aC S) (fun ν y => ((t + r * ζ y : ℝ) : ℂ) • H ν y) U)) 0 := by
  classical
  obtain ⟨aF, c₁₅F, c₂₀F, C₂₀F, rF, haF, -, hc₂₀F, -, hrF, hBF⟩ := box_function_action G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c₀, K₀, hc₀, hK₀, hBS⟩ := boxB_sizes G hG hGc R₀ P₀ hP₀
  obtain ⟨c₁, hc₁, hJA⟩ := boxB_joint_analytic G hG hGc R₀ P₀ hP₀
  obtain ⟨Cr, hCr, hRS⟩ := cube_real_small G hG hGc R₀ P₀ hP₀
  refine ⟨aF, max (max (3 / c₁) (3 / c₀)) (max (3 * K₀ / c₂₀F) Cr) + 1, rF, haF, by positivity, hrF, ?_⟩
  intro S Q hSL hSame hϱ hM hβd hM6 n hn k cζ ζ hζ j hj1 hjn m hjm hmn Z hZm hZ4 c z hfarX α₀ α₁ hα₀ hα₁ hα₀a hα₁a
    Θ hΘG hΘC hΘK h H hhl hHl U hU η γ₀ hη hγ₀ hhs hHs hC1 hC2 rZ hrZ hrB
  set Cct := max (max (3 / c₁) (3 / c₀)) (max (3 * K₀ / c₂₀F) Cr) + 1 with hCctdef
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hmk : m ≤ S.k := hmn.trans hnk
  have hj : j ≤ S.k := hjn.trans hnk
  set hr := sp S.L S.k j / sp S.L S.k n with hrdef
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hr0 : 0 < hr := div_pos hspj hspn
  have hr1 : hr ≤ 1 := (div_le_one hspn).2 (Lattices.SeqDom.sp_mono S hjn)
  have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have hηγ : 0 < η + γ₀ := by positivity
  have hHlC : ∀ μ x, H μ x ∈ G.lieC := fun μ x => G.lie_subset_lieC (hHl μ x)
  have hhlC : ∀ μ x, h μ x ∈ G.lieC := fun μ x => G.lie_subset_lieC (hhl μ x)
  obtain ⟨hAl, -, -, hAb, -, -⟩ := cube_fields hG hnk k hζ hΘC hΘK hHlC hHs hM6 hjn
  have hZj : IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z := isCubeUnion_lower S hmk (by omega) hZm
  have hm1 := le_max_left (max (3 / c₁) (3 / c₀)) (max (3 * K₀ / c₂₀F) Cr)
  have hm2 := le_max_right (max (3 / c₁) (3 / c₀)) (max (3 * K₀ / c₂₀F) Cr)
  have hm3 := le_max_left (3 / c₁) (3 / c₀)
  have hm4 := le_max_right (3 / c₁) (3 / c₀)
  have hm5 := le_max_left (3 * K₀ / c₂₀F) Cr
  have hm6 := le_max_right (3 * K₀ / c₂₀F) Cr
  have hCrC : Cr ≤ Cct := by rw [hCctdef]; linarith only [hm2, hm6]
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
  have h2' : hr * (η + γ₀) ≤ η + γ₀ := mul_le_of_le_one_left (by positivity) hr1
  have hsmall : ∀ {c'' : ℝ}, 0 < c'' → 3 / c'' ≤ Cct → 3 * hr * η + hr * γ₀ ≤ c'' := fun {c''} hc' h1 => by
    have h3 : 3 / c'' * (η + γ₀) ≤ 1 := (mul_le_mul_of_nonneg_right h1 (by positivity)).trans hC1
    rw [div_mul_eq_mul_div, div_le_one hc'] at h3
    linarith only [hsum, h2', h3]
  have hαγ1 : 3 * hr * η + hr * γ₀ ≤ c₁ := hsmall hc₁ (by rw [hCctdef]; linarith only [hm1, hm3])
  have hαγ0 : 3 * hr * η + hr * γ₀ ≤ c₀ := hsmall hc₀ (by rw [hCctdef]; linarith only [hm1, hm4])
  have hrad : K₀ * (3 * hr * η + hr * γ₀) ≤ c₂₀F * min α₀ α₁ := by
    have h1 : 3 * K₀ / c₂₀F ≤ Cct := by rw [hCctdef]; linarith only [hm2, hm5]
    have h2 : 3 * K₀ / c₂₀F * (hr * (η + γ₀)) ≤ min α₀ α₁ := by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ hr * (η + γ₀))
      nlinarith only [this, hC2]
    rw [div_mul_eq_mul_div, div_le_iff₀ hc₂₀F] at h2
    have := mul_le_mul_of_nonneg_left hsum hK₀
    nlinarith only [this, h2]
  obtain ⟨hhol, hgauge, -⟩ := hBF S Q hSL hSame hϱ hM hβd hmk hj1 hjm hZj c z hfarX hα₀ hα₁ hα₀a hα₁a
  have hCr1 : Cr * (η + γ₀) ≤ 1 := (mul_le_mul_of_nonneg_right hCrC hηγ.le).trans hC1
  have hCrr : Cr * hr * (η + γ₀) < rZ := by
    have := mul_le_mul_of_nonneg_right hCrC (by positivity : (0 : ℝ) ≤ hr * (η + γ₀))
    linarith only [this, hrZ]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  -- the field `t𝐀'`
  have ht1 : ‖(t : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
  have hl : ∀ μ x, ((t : ℂ) • cubeAp S n k Θ H) μ x ∈ G.lieC := fun μ x => (G.lieCSubmodule hG).smul_mem _ (hAl μ x)
  have hb : ∀ μ x, x ∈ bondsOf (fineSet S Z) μ →
      sp S.L S.k j * ‖((t : ℂ) • cubeAp S n k Θ H) μ x‖ ≤ 3 * hr * η := fun μ x _ => by
    show sp S.L S.k j * ‖(t : ℂ) • cubeAp S n k Θ H μ x‖ ≤ _
    rw [norm_smul]
    have h1 := hAb μ x
    have h0 := norm_nonneg (cubeAp S n k Θ H μ x)
    have h2 := mul_le_mul_of_nonneg_right ht1 (mul_nonneg hspj.le h0)
    have e : sp S.L S.k j * (‖(t : ℂ)‖ * ‖cubeAp S n k Θ H μ x‖) =
        ‖(t : ℂ)‖ * (sp S.L S.k j * ‖cubeAp S n k Θ H μ x‖) := by ring
    rw [e]
    linarith only [h1, h2]
  have hBd : DifferentiableAt ℂ (boxB Q Z j hj h) ((t : ℂ) • cubeAp S n k Θ H) :=
    (AnalyticAt.comp (g := fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
        boxB Q Z j hj p.1 p.2) (f := fun A => (h, A))
      (hJA S Q hSL hSame hϱ hM hj1 hj hZj h _ hl hhlC hα (by positivity) hαγ1 hb hhb)
      (analyticAt_const.prod analyticAt_id)).differentiableAt
  obtain ⟨-, hBl, hBn, -, -⟩ := hBS S Q hSL hSame hϱ hM hj1 hj hZj h _ _ hl hl hhlC (by positivity) hα le_rfl
    hαγ0 hb hb hhb
  have hFa : DifferentiableAt ℂ (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B))) (projL hG (boxB Q Z j hj h ((t : ℂ) • cubeAp S n k Θ H))) := by
    refine (hhol _ ?_).1.differentiableAt
    rw [norm_projL_of_mem hG hBl]
    have := hBn.trans hrad
    have h2 : c₂₀F * min α₀ α₁ < 2 * c₂₀F * min α₀ α₁ := by nlinarith only [hc₂₀F, hmn0]
    linarith only [this, h2]
  symm
  refine deriv_boxF_eq (boxB Q Z j hj h) (projL hG) (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B))) ((t : ℂ) • cubeAp S n k Θ H)
    (cubeFieldA S Θ ζ H) hBd hFa _ ?_
  -- near `r = 0` the function is `𝖥(B^Z(t𝐀' + rδ𝐀))`
  filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with r hr'
  have hs := hRS S Q hSL hSame hϱ hM hM6 hn k ζ hζ hj1 hjn hjm hmn hZm hZ4 Θ hΘG hΘC hΘK h H hhl hHl U hU hη hγ₀ hhs hHs
    hCr1 rZ hCrr t ht r (abs_le.2 ⟨hr'.1.le, hr'.2.le⟩)
  rw [(hgauge rZ hrB _ _ _ hs).1, liftLie_eq_projL]

end RetainedSmallField
end CoreLean

end
