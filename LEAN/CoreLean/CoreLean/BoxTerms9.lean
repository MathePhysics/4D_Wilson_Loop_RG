module

public import CoreLean.BoxTerms6
public import CoreLean.BoxTerms8

@[expose] public section

/-! # `lem:box-terms`(iii)

BALABAN_CORE.tex (`959793639893`), `lem:box-terms`(iii): "Let moreover `Z ⊂ □^{∼3}`, let `𝐀` and `δ𝐀` be given on the
bonds of `□₀` with the same bounds, let `C_btα_* ⩽ 1`, and let `B ≔ B(𝐀)` be the data of Definition
`def:near-data`(i) on `𝐁_j(□₀)` and `δB` its derivative in the direction `δ𝐀`. Then `𝖥̃^{□₀}` is holomorphic on a
neighbourhood of `B`, and `|𝖳^Z − D𝖥̃^{□₀}(B)[δB]| ⩽ C_bt(1 + C₂₀/𝗆)²S_𝖥α'₂e^{−δ₆Ma_m/(4a_j)}`."

The statement here, for a term `𝖥 = 𝐄(X, ·, z)`:
* the box `Z ⊂ □^{∼3}` is a union of cubes of `π_m`, `j ⩽ m ⩽ n`, with `X` at the depth `½Ma_m` (`lem:box-function`);
* on the bonds of `□^{∼4}` the hypotheses of `lem:box-data` in the unit `a_j` (`a_j‖𝐀‖ ⩽ α`, `a_j‖δ𝐀‖ ⩽ α'`,
  `a_j‖𝔥‖ ⩽ γ`, the core's `hα₂`, `hα'₂`, `hC₁₇Mα'₀`); on `□₀` the data `B(𝐀) = boxB(□₀)` is differentiable at `𝐀` with
  `‖B(𝐀)‖_∞ ⩽ ρ` and `‖DB(𝐀)[δ𝐀]‖_∞ ⩽ ρ'` (`lem:box-data`(iii), `nearB_sizes`: `ρ ∼ α_*`, `ρ' ∼ α'₂`);
* the core's `C_bthα_* ⩽ 𝗆` and `C_btα_* ⩽ 1` are `C_h(α + γ + (a_j/a_n)ρ) ⩽ 𝗆` and `ρ ⩽ c₀`, and `¼δM ⩾ 1` is the
  condition of `def:block-size` which the core's proof uses;
* the bound is `C_b(1 + C₂₀/𝗆)²S_𝖥e^{−(δ/2)Ma_m/(8a_j)}(α' + (a_j/a_n)ρ' + (α + γ + (a_j/a_n)ρ)ρ')`, with the rate of
  `box_supportDist_far` (the core's `δ₆Ma_m/(4a_j)` is `δ₆Ma_m/(8a_j)` here); in the core's setting the last factor is
  `O(α'₂)`.

The proof is `box_compare` with `Z' = □₀`, `B₁ = B^Z(𝐀)`, `δB₁ = DB^Z(𝐀)[δ𝐀]`: the top layer agrees (`boxB_agree`), and
`σ(B) ⩽ ‖P‖K₀(α + γ) + (a_j/a_n)‖P‖ρ`, `σ(δB) ⩽ ‖P‖K₀α' + (a_j/a_n)‖P‖ρ'` (`sigma_cube0_le`, the data of `□^{∼4}` bounded by
`boxB_sizes`).
* `box_terms_iii`. -/

open Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`lem:box-terms`(iii)** (see the module documentation). -/
theorem box_terms_iii (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a c₀ CM C₂₀ Ch Cb : ℝ, 0 < a ∧ 0 < c₀ ∧ 0 < CM ∧ 0 < C₂₀ ∧ 0 < Ch ∧ 0 ≤ Cb ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ n) {m : ℕ}
      (_ : j ≤ m) (_ : m ≤ n) {Z : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) m) Z → Z ⊆ cube3 S n k →
    ∀ (c : ZoneChart S Q Z j (hjn.trans (Nat.le_of_succ_le hn)))
      (c' : ZoneChart S Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)))
      {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
      (∀ z ∈ X, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) m / 2 ≤ dist z w) →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : OldFamily (S := S) Q j α₀ α₁ E₀ κ), ∀ z ∈ S.TL j ∩ X,
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ →
      1 ≤ P₀.δ / 4 * (S.L : ℝ) ^ S.mM →
    ∀ (h A δA : Form1 N (SequenceAverages.N0 S)), (∀ μ x, A μ x ∈ G.lieC) → (∀ μ x, δA μ x ∈ G.lieC) →
      (∀ μ x, h μ x ∈ G.lieC) →
    ∀ {α γ α' ρ ρ' : ℝ}, 0 ≤ γ → 0 < α' → α' ≤ α → α + γ ≤ c₀ → 0 ≤ ρ → ρ ≤ c₀ →
      (∀ μ x, x ∈ bondsOf (fineSet S (cube4 S n k)) μ → sp S.L S.k j * ‖A μ x‖ ≤ α) →
      (∀ μ x, x ∈ bondsOf (fineSet S (cube4 S n k)) μ → sp S.L S.k j * ‖δA μ x‖ ≤ α') →
      (∀ μ x, x ∈ bondsOf (fineSet S (cube4 S n k)) μ → sp S.L S.k j * ‖h μ x‖ ≤ γ) →
      DifferentiableAt ℂ (boxB Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)) h) A →
      ‖boxB Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)) h A‖ ≤ ρ →
      ‖fderiv ℂ (boxB Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)) h) A δA‖ ≤ ρ' →
      Ch * (α + γ + sp S.L S.k j / sp S.L S.k n * ρ) ≤ min α₀ α₁ →
      AnalyticAt ℂ (nearTerm c' T.E X z) (projL hG (boxB Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)) h A)) ∧
      ‖fderiv ℂ (nearTerm c T.E X z) (projL hG (boxB Q Z j (hjn.trans (Nat.le_of_succ_le hn)) h A))
          (projL hG (fderiv ℂ (boxB Q Z j (hjn.trans (Nat.le_of_succ_le hn)) h) A δA)) -
        fderiv ℂ (nearTerm c' T.E X z) (projL hG (boxB Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)) h A))
          (projL hG (fderiv ℂ (boxB Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)) h) A δA))‖ ≤
        Cb * (1 + C₂₀ / min α₀ α₁) ^ 2 * (E₀ * Real.exp (-κ * linearSize S j X)) *
          Real.exp (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) m / (8 * sp S.L S.k j))) *
          (α' + sp S.L S.k j / sp S.L S.k n * ρ' + (α + γ + sp S.L S.k j / sp S.L S.k n * ρ) * ρ') := by
  classical
  obtain ⟨aC, c₂₀, C₂₀, CM, r₀, s₀, C₁, haC, hc₂₀, hC₂₀, hCM, hr₀, hs₀, hC₁, hBC⟩ :=
    box_compare G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c₀B, K₀, hc₀B, hK₀, hBS⟩ := boxB_sizes G hG hGc R₀ P₀ hP₀
  obtain ⟨aBF, c₂₀', C₂₀', cBF, rBF, haBF, hc₂₀', -, -, -, hBF⟩ := box_function_term G hG hGc hconn R₀ P₀ hP₀
  set Pn := ‖lieCProj hG‖ with hPndef
  have hPn : 0 ≤ Pn := norm_nonneg _
  set Ch := max (2 * (K₀ + 1) / c₂₀) ((Pn + 1) * (K₀ + 1) / s₀) + 1 with hChdef
  have hCh : 0 < Ch := by positivity
  set Ka := K₀ + C₁ * Pn * (K₀ + 1) with hKadef
  set Kb := K₀ + C₁ * Pn * (K₀ + 1) + C₁ * Pn * Pn * (K₀ + 1) with hKbdef
  have hKa : 0 ≤ Ka := by positivity
  have hKb : 0 ≤ Kb := by positivity
  refine ⟨min aC aBF, min c₀B (r₀ / (Pn + 1)), CM, C₂₀, Ch, Ka * C₂₀ * K₀ / Ch + Kb, lt_min haC haBF,
    lt_min hc₀B (by positivity), hCM, hC₂₀, hCh, by positivity, ?_⟩
  intro S Q hSL hSame hϱ hM hβd n hn k j hj1 hjn m hjm hmn Z hZm hZ3 c c' X hXl hfarX α₀ α₁ E₀ κ hα₀ hα₁ hα₀a
    hα₁a T z hz hMc hδM h A δA hA hδA hh α γ α' ρ ρ' hγ hα' hα'α hαγ hρ hρc hAb hδb hhb hd0 hn0 hδn0 hCh'
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hj : j ≤ S.k := hjn.trans hnk
  have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  set hr := sp S.L S.k j / sp S.L S.k n with hrdef
  have hr0 : 0 ≤ hr := by positivity
  set u := α + γ + hr * ρ with hudef
  have hα0 : 0 < α := hα'.trans_le hα'α
  have hu0 : 0 ≤ u := by positivity
  -- the geometry of `Z ⊂ □^{∼3}`
  set s := gridSide S (S.L ^ S.mM) n with hsdef
  have hs := gridSide_pos S S.mM n
  have hn1 : 1 ≤ n := hj1.trans hjn
  obtain ⟨h60, -, -⟩ := gridSide_facts S Q hM hn1
  have hspjn : sp S.L S.k j ≤ sp S.L S.k n := Lattices.SeqDom.sp_mono S hjn
  have h60' : 60 * sp S.L S.k n ≤ s := by
    rw [hsdef, show gridSide S (S.L ^ S.mM) n = ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n from rfl]; push_cast
    exact mul_le_mul_of_nonneg_right h60 hspn.le
  have hZ4 : Z ⊆ cube4 S n k := fun x hx =>
    near_ball_cube4 S hn k (hZ3 hx) (p := x) (r := 0) (by rw [dist_self]; linarith only [hs]) x
      (by rw [dist_self])
  have hZ0 : Z ⊆ cube0 S n k := fun x hx => cube4_sub_cube0 S hnk k (hZ4 hx)
  have hfarZ : ∀ z ∈ Z, ∀ w ∉ cube0 S n k, gridSide S (S.L ^ S.mM) n / 2 + 2 * sp S.L S.k j ≤ dist z w :=
    fun z' hz' w hw => by
      have hball := near_ball_cube4 S hn k (hZ3 hz') (p := z') (r := s / 2 + 2 * sp S.L S.k j)
        (by rw [dist_self]; linarith only [hspjn, h60', hspn])
      by_contra hlt
      push Not at hlt
      exact hw (cube4_sub_cube0 S hnk k (hball w (by rw [dist_comm]; exact hlt.le)))
  have hbZ : ∀ μ x, x ∈ bondsOf (fineSet S Z) μ → x ∈ bondsOf (fineSet S (cube4 S n k)) μ :=
    fun μ x hx => ⟨hZ4 hx.1, hZ4 hx.2⟩
  have hZj : IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z :=
    isCubeUnion_lower S (n := m) (hmn.trans hnk) (by omega) hZm
  have h0j := cube0_isCubeUnion_lower S hn k hj1 (by omega)
  have h4j := cube4_isCubeUnion_lower S hn k hj1 (by omega)
  obtain ⟨hcolZ, hRMZ, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hZj
  obtain ⟨hcol0, hRM0, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj h0j
  obtain ⟨hcol4, hRM4, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj h4j
  -- the data of `Z` and of `□^{∼4}`
  have hαγ' : α + γ ≤ c₀B := hαγ.trans (min_le_left _ _)
  obtain ⟨hdZ, hlZ, hnZ, hδlZ, hδnZ⟩ := hBS S Q hSL hSame hϱ hM hj1 hj hZj h A δA hA hδA hh hγ hα' hα'α hαγ'
    (fun μ x hx => hAb μ x (hbZ μ x hx)) (fun μ x hx => hδb μ x (hbZ μ x hx)) (fun μ x hx => hhb μ x (hbZ μ x hx))
  obtain ⟨hd4, -, hn4, -, hδn4⟩ := hBS S Q hSL hSame hϱ hM hj1 hj h4j h A δA hA hδA hh hγ hα' hα'α hαγ' hAb hδb hhb
  -- `σ(B)` and `σ(δB)`
  have hσB := sigma_cube0_le Q hM hn k hj1 hjn hZ3 hδM (boxB Q (cube0 S n k) j hj h A) (boxB Q (cube4 S n k) j hj h A)
    (fun cb hq hr₀ hr₄ => (boxB_agree Q (cube0 S n k) (cube4 S n k) hj h A δA hcol0 hRM0 hcol4 hRM4 hd0 hd4 cb.val
      cb.2 hq hr₀ hr₄).1)
  have hσδB := sigma_cube0_le Q hM hn k hj1 hjn hZ3 hδM (fderiv ℂ (boxB Q (cube0 S n k) j hj h) A δA)
    (fderiv ℂ (boxB Q (cube4 S n k) j hj h) A δA)
    (fun cb hq hr₀ hr₄ => (boxB_agree Q (cube0 S n k) (cube4 S n k) hj h A δA hcol0 hRM0 hcol4 hRM4 hd0 hd4 cb.val
      cb.2 hq hr₀ hr₄).2)
  set B := projL hG (boxB Q (cube0 S n k) j hj h A) with hBdef
  set δB := projL hG (fderiv ℂ (boxB Q (cube0 S n k) j hj h) A δA) with hδBdef
  set B₁ := projL hG (boxB Q Z j hj h A) with hB₁def
  set δB₁ := projL hG (fderiv ℂ (boxB Q Z j hj h) A δA) with hδB₁def
  set σ := nearSigma Q (cube0 S n k) hj Z n P₀.δ with hσdef
  have hσB' : σ B ≤ Pn * (K₀ + 1) * u := by
    have h1 : Pn * ‖boxB Q (cube4 S n k) j hj h A‖ ≤ Pn * (K₀ * (α + γ)) := mul_le_mul_of_nonneg_left hn4 hPn
    have h2 : hr * (Pn * ‖boxB Q (cube0 S n k) j hj h A‖) ≤ hr * (Pn * ρ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn0 hPn) hr0
    have h3 : Pn * (K₀ * (α + γ)) + hr * (Pn * ρ) ≤ Pn * (K₀ + 1) * u := by
      rw [hudef]
      have := mul_nonneg hPn (mul_nonneg hK₀ (by positivity : (0 : ℝ) ≤ hr * ρ))
      have := mul_nonneg hPn (by positivity : (0 : ℝ) ≤ α + γ)
      nlinarith only [this, mul_nonneg hPn (mul_nonneg hK₀ (by positivity : (0 : ℝ) ≤ hr * ρ)),
        mul_nonneg hPn (by positivity : (0 : ℝ) ≤ α + γ)]
    exact hσB.trans (by linarith only [h1, h2, h3])
  have hσδB' : σ δB ≤ Pn * K₀ * α' + hr * (Pn * ρ') := by
    have h1 : Pn * ‖fderiv ℂ (boxB Q (cube4 S n k) j hj h) A δA‖ ≤ Pn * (K₀ * α') := mul_le_mul_of_nonneg_left hδn4 hPn
    have h2 : hr * (Pn * ‖fderiv ℂ (boxB Q (cube0 S n k) j hj h) A δA‖) ≤ hr * (Pn * ρ') :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδn0 hPn) hr0
    exact hσδB.trans (by linarith only [h1, h2])
  -- the hypotheses of `box_compare`
  have huCh : u ≤ min α₀ α₁ / Ch := by rw [le_div_iff₀ hCh]; linarith only [hCh']
  have hCh1 : 2 * (K₀ + 1) / c₂₀ ≤ Ch := by
    rw [hChdef]; linarith only [le_max_left (2 * (K₀ + 1) / c₂₀) ((Pn + 1) * (K₀ + 1) / s₀)]
  have hCh2 : (Pn + 1) * (K₀ + 1) / s₀ ≤ Ch := by
    rw [hChdef]; linarith only [le_max_right (2 * (K₀ + 1) / c₂₀) ((Pn + 1) * (K₀ + 1) / s₀)]
  have hBr : ‖B‖ ≤ r₀ := by
    have h1 := norm_projL_le hG (boxB Q (cube0 S n k) j hj h A)
    have h2 : ρ ≤ r₀ / (Pn + 1) := hρc.trans (min_le_right _ _)
    have h3 : Pn * ρ ≤ r₀ := by
      rw [le_div_iff₀ (by positivity)] at h2; nlinarith only [h2, hPn, hρ]
    calc ‖B‖ ≤ Pn * ‖boxB Q (cube0 S n k) j hj h A‖ := h1
      _ ≤ Pn * ρ := mul_le_mul_of_nonneg_left hn0 hPn
      _ ≤ r₀ := h3
  have hσBs : σ B ≤ s₀ * min α₀ α₁ := by
    have h1 : Pn * (K₀ + 1) * u ≤ Pn * (K₀ + 1) * (min α₀ α₁ / Ch) :=
      mul_le_mul_of_nonneg_left huCh (by positivity)
    have h2 : Pn * (K₀ + 1) * (min α₀ α₁ / Ch) ≤ s₀ * min α₀ α₁ := by
      rw [mul_div_assoc', div_le_iff₀ hCh]
      have h3 : (Pn + 1) * (K₀ + 1) ≤ s₀ * Ch := by rw [div_le_iff₀ hs₀] at hCh2; linarith only [hCh2]
      have h4 : Pn * (K₀ + 1) ≤ (Pn + 1) * (K₀ + 1) := by nlinarith only [hK₀]
      nlinarith only [h3, h4, hmn0]
    linarith only [hσB', h1, h2]
  have hB₁n : ‖B₁‖ ≤ K₀ * (α + γ) := by rw [hB₁def, norm_projL_of_mem hG hlZ]; exact hnZ
  have hB₁s : ‖B₁‖ ≤ c₂₀ * min α₀ α₁ / 2 := by
    have h1 : K₀ * (α + γ) ≤ (K₀ + 1) * u := by
      have a1 : 0 ≤ K₀ * (hr * ρ) := mul_nonneg hK₀ (mul_nonneg hr0 hρ)
      have a2 : 0 ≤ α + γ + hr * ρ := by positivity
      have e : (K₀ + 1) * u = K₀ * (α + γ) + K₀ * (hr * ρ) + (α + γ + hr * ρ) := by rw [hudef]; ring
      linarith only [a1, a2, e]
    have h2 : (K₀ + 1) * u ≤ (K₀ + 1) * (min α₀ α₁ / Ch) := mul_le_mul_of_nonneg_left huCh (by positivity)
    have h3 : (K₀ + 1) * (min α₀ α₁ / Ch) ≤ c₂₀ * min α₀ α₁ / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hCh]
      have h4 : 2 * (K₀ + 1) ≤ c₂₀ * Ch := by rw [div_le_iff₀ hc₂₀] at hCh1; linarith only [hCh1]
      nlinarith only [h4, hmn0]
    linarith only [hB₁n, h1, h2, h3]
  have htop : ∀ (cb : LBond (zoneT S Q Z j hj)) (hsc : cb.scale = j),
      cb ∈ retainedLayerBonds (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef '' ((zoneT S Q Z j hj).ef ⁻¹' Z)) →
      B₁ cb = B (topBond Q hZ0 hj cb hsc) ∧ δB₁ cb = δB (topBond Q hZ0 hj cb hsc) := fun cb hsc hcb => by
    have hag := boxB_agree Q Z (cube0 S n k) hj h A δA hcolZ hRMZ hcol0 hRM0 hdZ hd0 cb.val cb.2
      (topBond_isLayer Q hZ0 hj cb hsc) hcb (topBond_retained Q hZ0 hj cb hsc hcb)
    refine ⟨?_, ?_⟩
    · show lieCProj hG (boxB Q Z j hj h A cb) = lieCProj hG (boxB Q (cube0 S n k) j hj h A (topBond Q hZ0 hj cb hsc))
      rw [show boxB Q Z j hj h A cb = boxB Q Z j hj h A ⟨cb.val, cb.2⟩ from rfl, hag.1]; rfl
    · show lieCProj hG (fderiv ℂ (boxB Q Z j hj h) A δA cb) =
        lieCProj hG (fderiv ℂ (boxB Q (cube0 S n k) j hj h) A δA (topBond Q hZ0 hj cb hsc))
      rw [show fderiv ℂ (boxB Q Z j hj h) A δA cb = fderiv ℂ (boxB Q Z j hj h) A δA ⟨cb.val, cb.2⟩ from rfl, hag.2]
      rfl
  obtain ⟨hAn, hbd⟩ := hBC S Q hSL hSame hϱ hM hβd hnk hj1 hjn hjm hmn hZj h0j hfarZ hZ0 c c' hXl hfarX hα₀ hα₁
    (hα₀a.trans (min_le_left _ _)) (hα₁a.trans (min_le_left _ _)) T z hz hMc B δB B₁ δB₁ hBr hσBs hB₁s htop
  refine ⟨hAn, ?_⟩
  -- the arithmetic
  obtain ⟨hhol, -⟩ := hBF S Q hSL hSame hϱ hM hβd (hmn.trans hnk) hj1 hjm hZj c hXl hfarX hα₀ hα₁
    (hα₀a.trans (min_le_right _ _)) (hα₁a.trans (min_le_right _ _)) T z hz
  set SF := E₀ * Real.exp (-κ * linearSize S j X) with hSFdef
  have hSF : 0 ≤ SF := (norm_nonneg _).trans (hhol 0 (by rw [norm_zero]; positivity)).2
  set e := Real.exp (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) m / (8 * sp S.L S.k j))) with hedef
  have he : 0 ≤ e := (Real.exp_pos _).le
  set Cq := C₂₀ / min α₀ α₁ with hCqdef
  have hCq : 0 ≤ Cq := by positivity
  have hCq2 : Cq ≤ (1 + Cq) ^ 2 := by nlinarith only [hCq]
  have hδB₁n : ‖δB₁‖ ≤ K₀ * α' := by rw [hδB₁def, norm_projL_of_mem hG hδlZ]; exact hδnZ
  have hδBn : ‖δB‖ ≤ Pn * ρ' := (norm_projL_le hG _).trans (mul_le_mul_of_nonneg_left hδn0 hPn)
  have hσ0 : ∀ B', 0 ≤ σ B' := fun B' => by rw [hσdef]; unfold nearSigma; positivity
  -- the first part
  have hP1 : ‖B₁‖ + C₁ * σ B ≤ Ka * u := by
    have h1 : C₁ * σ B ≤ C₁ * (Pn * (K₀ + 1) * u) := mul_le_mul_of_nonneg_left hσB' hC₁
    have h2 : K₀ * (α + γ) ≤ K₀ * u := mul_le_mul_of_nonneg_left (by rw [hudef]; nlinarith only [hr0, hρ]) hK₀
    rw [hKadef]; nlinarith only [hB₁n, h1, h2]
  have hT1 : Cq ^ 2 * SF * e * ((‖B₁‖ + C₁ * σ B) * ‖δB₁‖) ≤
      Ka * C₂₀ * K₀ / Ch * (1 + Cq) ^ 2 * SF * e * α' := by
    have h1 : (‖B₁‖ + C₁ * σ B) * ‖δB₁‖ ≤ Ka * u * (K₀ * α') :=
      mul_le_mul hP1 hδB₁n (norm_nonneg _) (by positivity)
    have h2 : Cq ^ 2 * (Ka * u) ≤ Ka * C₂₀ / Ch * Cq := by
      have h3 : Ka * u ≤ Ka * (min α₀ α₁ / Ch) := mul_le_mul_of_nonneg_left huCh hKa
      have h4 : Cq ^ 2 * (Ka * (min α₀ α₁ / Ch)) = Ka * C₂₀ / Ch * Cq := by
        rw [hCqdef]; field_simp
      calc Cq ^ 2 * (Ka * u) ≤ Cq ^ 2 * (Ka * (min α₀ α₁ / Ch)) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := h4
    have h5 : Ka * C₂₀ / Ch * Cq ≤ Ka * C₂₀ / Ch * (1 + Cq) ^ 2 := mul_le_mul_of_nonneg_left hCq2 (by positivity)
    have hSe : 0 ≤ SF * e := mul_nonneg hSF he
    calc Cq ^ 2 * SF * e * ((‖B₁‖ + C₁ * σ B) * ‖δB₁‖)
        ≤ Cq ^ 2 * SF * e * (Ka * u * (K₀ * α')) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (Cq ^ 2 * (Ka * u)) * (SF * e) * (K₀ * α') := by ring
      _ ≤ (Ka * C₂₀ / Ch * (1 + Cq) ^ 2) * (SF * e) * (K₀ * α') :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h2.trans h5) hSe) (by positivity)
      _ = _ := by ring
  -- the second part
  have hP2 : ‖δB₁‖ + C₁ * (σ δB + σ B * ‖δB‖) ≤ Kb * (α' + hr * ρ' + u * ρ') := by
    have h1 : C₁ * σ δB ≤ C₁ * (Pn * K₀ * α' + hr * (Pn * ρ')) := mul_le_mul_of_nonneg_left hσδB' hC₁
    have h2 : σ B * ‖δB‖ ≤ Pn * (K₀ + 1) * u * (Pn * ρ') :=
      mul_le_mul hσB' hδBn (norm_nonneg _) (by positivity)
    have h3 : C₁ * (σ B * ‖δB‖) ≤ C₁ * (Pn * (K₀ + 1) * u * (Pn * ρ')) := mul_le_mul_of_nonneg_left h2 hC₁
    have hρ' : 0 ≤ ρ' := (norm_nonneg _).trans hδn0
    have e1 : C₁ * (Pn * K₀ * α' + hr * (Pn * ρ')) + C₁ * (Pn * (K₀ + 1) * u * (Pn * ρ')) + K₀ * α' ≤
        Kb * (α' + hr * ρ' + u * ρ') := by
      rw [hKbdef]
      have a1 : 0 ≤ C₁ * Pn * α' := by positivity
      have a2 : 0 ≤ C₁ * Pn * K₀ * (hr * ρ') := by positivity
      have a3 : 0 ≤ K₀ * (hr * ρ' + u * ρ') := by positivity
      have a4 : 0 ≤ C₁ * Pn * (K₀ + 1) * (u * ρ') := by positivity
      have a5 : 0 ≤ C₁ * Pn * Pn * (K₀ + 1) * (α' + hr * ρ') := by positivity
      nlinarith only [a1, a2, a3, a4, a5]
    nlinarith only [hδB₁n, h1, h3, e1]
  have hT2 : Cq * SF * e * (‖δB₁‖ + C₁ * (σ δB + σ B * ‖δB‖)) ≤ Kb * (1 + Cq) ^ 2 * SF * e * (α' + hr * ρ' + u * ρ') := by
    have hρ' : 0 ≤ ρ' := (norm_nonneg _).trans hδn0
    have hw : 0 ≤ α' + hr * ρ' + u * ρ' := by positivity
    have hSe : 0 ≤ SF * e := mul_nonneg hSF he
    calc Cq * SF * e * (‖δB₁‖ + C₁ * (σ δB + σ B * ‖δB‖))
        ≤ Cq * SF * e * (Kb * (α' + hr * ρ' + u * ρ')) := mul_le_mul_of_nonneg_left hP2 (by positivity)
      _ = Cq * (SF * e) * (Kb * (α' + hr * ρ' + u * ρ')) := by ring
      _ ≤ (1 + Cq) ^ 2 * (SF * e) * (Kb * (α' + hr * ρ' + u * ρ')) := by gcongr
      _ = _ := by ring
  have hfin : Ka * C₂₀ * K₀ / Ch * (1 + Cq) ^ 2 * SF * e * α' + Kb * (1 + Cq) ^ 2 * SF * e * (α' + hr * ρ' + u * ρ') ≤
      (Ka * C₂₀ * K₀ / Ch + Kb) * (1 + Cq) ^ 2 * SF * e * (α' + hr * ρ' + u * ρ') := by
    have hρ' : 0 ≤ ρ' := (norm_nonneg _).trans hδn0
    have h1 : 0 ≤ Ka * C₂₀ * K₀ / Ch * (1 + Cq) ^ 2 * SF * e := by positivity
    have h2 : α' ≤ α' + hr * ρ' + u * ρ' := by nlinarith only [hr0, hρ', hu0]
    have := mul_le_mul_of_nonneg_left h2 h1
    nlinarith only [this]
  calc _ ≤ Cq ^ 2 * SF * e * ((‖B₁‖ + C₁ * σ B) * ‖δB₁‖) + Cq * SF * e * (‖δB₁‖ + C₁ * (σ δB + σ B * ‖δB‖)) :=
        hbd
    _ ≤ _ := add_le_add hT1 hT2
    _ ≤ _ := hfin

end RetainedSmallField
end CoreLean

end
