module

public import CoreLean.BoxFunction5
public import CoreLean.BoxFunction6
public import CoreLean.BoxDivision1
public import CoreLean.BoxData2
public import CoreLean.CubeTerms1
public import CoreLean.CubeTerms4

@[expose] public section

/-! # `lem:cube-terms`(i): the analyticity of the data and of the functions of a box

`boxB_joint_analytic`: `B^Z(𝔥, 𝐀)` is analytic jointly in `(𝔥, 𝐀)` where `a_j‖𝐀‖ ⩽ α`, `a_j‖𝔥‖ ⩽ γ` on the bonds
of `Z`, `0 < α`, `α + γ ⩽ c₁` (`lem:box-data`(i): `boxB_bound` gives the definition of the deviation,
`boxB_pair_analyticAt` the analyticity).

`cube_box_holo`, `cube_box_holo_action`: in the setting of `cube_box_term`, `cube_box_term_action`, the term
`𝖼^Z_𝖥` is holomorphic in `(𝔥, 𝐀', δ𝐀)` at `(𝔥, Ad_Θ𝓗, Ad_Θ(ζ_□𝓗))` (`boxInt_differentiableAt`, with the
analyticity of `B^Z` at `(𝔥, t𝐀')` and of `𝖥` at `B^Z(t𝐀')` from `lem:box-function`(i), the norm of the data
being at most `K(α + γ) ⩽ c₂₀𝗆 < 2c₂₀𝗆` by `boxB_sizes`).
* `boxB_joint_analytic`, `cube_box_holo`, `cube_box_holo_action`. -/

open Set
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes
  WalkLocal SequenceIndex RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`B^Z` is analytic jointly in `(𝔥, 𝐀)`** (see the module documentation). -/
theorem boxB_joint_analytic (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k),
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z →
    ∀ (h A : Form1 N (SequenceAverages.N0 S)), (∀ μ x, A μ x ∈ G.lieC) → (∀ μ x, h μ x ∈ G.lieC) →
    ∀ {α γ : ℝ}, 0 < α → 0 ≤ γ → α + γ ≤ c₁ →
      (∀ μ x, x ∈ bondsOf (fineSet S Z) μ → sp S.L S.k j * ‖A μ x‖ ≤ α) →
      (∀ μ x, x ∈ bondsOf (fineSet S Z) μ → sp S.L S.k j * ‖h μ x‖ ≤ γ) →
      AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
        boxB Q Z j hj p.1 p.2) (h, A) := by
  obtain ⟨c_an, hc_an, hAn⟩ := boxB_pair_analyticAt G hG hGc R₀ P₀ hP₀
  obtain ⟨c_b, K_b, hc_b, hK_b, hB⟩ := boxB_bound G hG hGc R₀ P₀ hP₀
  set L : ℝ := (R₀.L : ℝ) with hLdef
  have hL : 0 < L := by rw [hLdef]; exact_mod_cast R₀.Lpos
  have hlog := Real.log_pos one_lt_two
  set c₁ : ℝ := min (1 / 288) (min (c_an / (9 * L)) (min (c_b / (9 * L)) (Real.log 2 / (18 * L * (K_b + 1)))))
    with hc₁
  have hc₁0 : 0 < c₁ := lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨c₁, hc₁0, ?_⟩
  intro S Q hSL hSame hϱ hM Z j hj1 hj hZ h A hAl hhl α γ hα hγ hαγ hAb hhb
  have hSL' : (S.L : ℝ) = L := by rw [hLdef, hSL]
  have hc1 : c₁ ≤ 1 / 288 := min_le_left _ _
  have hc2 : c₁ ≤ c_an / (9 * L) := (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : c₁ ≤ c_b / (9 * L) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc4 : c₁ ≤ Real.log 2 / (18 * L * (K_b + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have h9 : 9 * α + γ ≤ 9 * c₁ := by linarith only [hαγ, hγ]
  have h32 : 32 * (9 * α + γ) ≤ 1 := by linarith only [h9, hc1]
  have hLc : (S.L : ℝ) * (9 * α + γ) ≤ c_an := by
    rw [hSL']
    calc L * (9 * α + γ) ≤ L * (9 * (c_an / (9 * L))) :=
          mul_le_mul_of_nonneg_left (h9.trans (by linarith only [hc2])) hL.le
      _ = c_an := by field_simp
  have hLb : (S.L : ℝ) * (9 * α + γ) ≤ c_b := by
    rw [hSL']
    calc L * (9 * α + γ) ≤ L * (9 * (c_b / (9 * L))) :=
          mul_le_mul_of_nonneg_left (h9.trans (by linarith only [hc3])) hL.le
      _ = c_b := by field_simp
  have hKb : K_b * ((S.L : ℝ) * (9 * α + γ)) < Real.log 2 := by
    rw [hSL']
    have e1 : L * (9 * α + γ) ≤ Real.log 2 / (2 * (K_b + 1)) := by
      calc L * (9 * α + γ) ≤ L * (9 * (Real.log 2 / (18 * L * (K_b + 1)))) :=
            mul_le_mul_of_nonneg_left (h9.trans (by linarith only [hc4])) hL.le
        _ = Real.log 2 / (2 * (K_b + 1)) := by field_simp; ring
    have e2 : K_b * (Real.log 2 / (2 * (K_b + 1))) < Real.log 2 := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith only [hlog, hK_b]
    calc K_b * (L * (9 * α + γ)) ≤ K_b * (Real.log 2 / (2 * (K_b + 1))) :=
          mul_le_mul_of_nonneg_left e1 hK_b
      _ < Real.log 2 := e2
  obtain ⟨hdef, -, -⟩ := hB S Q hSL hSame hϱ hM hj1 hj hZ h A α γ hγ hα h32 hLb hKb hAl hhl hAb hhb
  exact hAn S Q hSL hSame hϱ hM hj1 hj hZ h A γ α hγ hα h32 hLc hAl hhl hhb hAb hdef

/-- **`lem:cube-terms`(i): `𝖼^Z_𝖥` is holomorphic in the fields, for a term** (see the module documentation). -/
theorem cube_box_holo (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a Cct : ℝ, 0 < a ∧ 0 < Cct ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb → 6 ≤ S.L ^ S.mM →
    ∀ {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ n) {m : ℕ}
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
    (∀ δA : Form1 N (SequenceAverages.N0 S),
      DifferentiableAt ℂ (fun w : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) ×
          Form1 N (SequenceAverages.N0 S) =>
        boxInt Q Z (hjn.trans (Nat.le_of_succ_le hn)) (nearTerm c T.E X z) w.1 w.2.1 w.2.2)
        (h, cubeAp S n k Θ H, δA)) ∧
    -- the data along the segment lie in a polydisc on which the box functions of all terms are holomorphic
    ∃ r : ℝ, 0 < r ∧
      (∀ T' : OldFamily (S := S) Q j α₀ α₁ E₀ κ, ∀ B, ‖B‖ < r → AnalyticAt ℂ (nearTerm c T'.E X z) B ∧
        ‖nearTerm c T'.E X z B‖ ≤ E₀ * Real.exp (-κ * linearSize S j X)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
          boxB Q Z j (hjn.trans (Nat.le_of_succ_le hn)) p.1 p.2) (h, (t : ℂ) • cubeAp S n k Θ H) ∧
        ‖projL hG (boxB Q Z j (hjn.trans (Nat.le_of_succ_le hn)) h ((t : ℂ) • cubeAp S n k Θ H))‖ < r := by
  classical
  obtain ⟨aF, c₂₀F, C₂₀F, cF, rF, haF, hc₂₀F, -, -, -, hBF⟩ := box_function_term G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c₀, K₀, hc₀, hK₀, hBS⟩ := boxB_sizes G hG hGc R₀ P₀ hP₀
  obtain ⟨c₁, hc₁, hJA⟩ := boxB_joint_analytic G hG hGc R₀ P₀ hP₀
  refine ⟨aF, max (max (3 / c₁) (3 / c₀)) (3 * K₀ / c₂₀F) + 1, haF, by positivity, ?_⟩
  intro S Q hSL hSame hϱ hM hβd hM6 n hn k j hj1 hjn m hjm hmn Z hZm hZ4 c X hXl hfarX α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a
    T z hz Θ hΘC hΘK h H hhl hHl η γ₀ hη hγ₀ hhs hHs hC1 hC2
  set Cct := max (max (3 / c₁) (3 / c₀)) (3 * K₀ / c₂₀F) + 1 with hCctdef
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hmk : m ≤ S.k := hmn.trans hnk
  have hj : j ≤ S.k := hjn.trans hnk
  set hr := sp S.L S.k j / sp S.L S.k n with hrdef
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hr0 : 0 < hr := div_pos hspj hspn
  have hr1 : hr ≤ 1 := (div_le_one hspn).2 (Lattices.SeqDom.sp_mono S hjn)
  have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  obtain ⟨cζ0, -, hZ0⟩ := stepZeta_cubeZetaHyp
  obtain ⟨hAl, -, -, hAb, -, -⟩ := cube_fields hG hnk k (hZ0 S hnk hM6 k) hΘC hΘK hHl hHs hM6 hjn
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
  have h2' : hr * (η + γ₀) ≤ η + γ₀ := mul_le_of_le_one_left (by positivity) hr1
  have hm1 := le_max_left (max (3 / c₁) (3 / c₀)) (3 * K₀ / c₂₀F)
  have hm2 := le_max_right (max (3 / c₁) (3 / c₀)) (3 * K₀ / c₂₀F)
  have hm3 := le_max_left (3 / c₁) (3 / c₀)
  have hm4 := le_max_right (3 / c₁) (3 / c₀)
  have hsmall : ∀ {c' : ℝ}, 0 < c' → 3 / c' ≤ Cct → 3 * hr * η + hr * γ₀ ≤ c' := fun {c'} hc' h1 => by
    have h3 : 3 / c' * (η + γ₀) ≤ 1 := (mul_le_mul_of_nonneg_right h1 (by positivity)).trans hC1
    rw [div_mul_eq_mul_div, div_le_one hc'] at h3
    linarith only [hsum, h2', h3]
  have hαγ1 : 3 * hr * η + hr * γ₀ ≤ c₁ := hsmall hc₁ (by rw [hCctdef]; linarith only [hm1, hm3])
  have hαγ0 : 3 * hr * η + hr * γ₀ ≤ c₀ := hsmall hc₀ (by rw [hCctdef]; linarith only [hm1, hm4])
  have hrad : K₀ * (3 * hr * η + hr * γ₀) ≤ c₂₀F * min α₀ α₁ := by
    have h1 : 3 * K₀ / c₂₀F ≤ Cct := by rw [hCctdef]; linarith only [hm2]
    have h2 : 3 * K₀ / c₂₀F * (hr * (η + γ₀)) ≤ min α₀ α₁ := by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ hr * (η + γ₀))
      nlinarith only [this, hC2]
    rw [div_mul_eq_mul_div, div_le_iff₀ hc₂₀F] at h2
    have := mul_le_mul_of_nonneg_left hsum hK₀
    nlinarith only [this, h2]
  obtain ⟨hhol, -⟩ := hBF S Q hSL hSame hϱ hM hβd hmk hj1 hjm hZj c hXl hfarX hα₀ hα₁ hα₀a hα₁a T z hz
  -- the field `t𝐀'` for `t ∈ [0, 1]`
  have hline : ∀ t ∈ Icc (0 : ℝ) 1, (∀ μ x, ((t : ℂ) • cubeAp S n k Θ H) μ x ∈ G.lieC) ∧
      ∀ μ x, x ∈ bondsOf (fineSet S Z) μ → sp S.L S.k j * ‖((t : ℂ) • cubeAp S n k Θ H) μ x‖ ≤ 3 * hr * η :=
    fun t ht => by
    have ht1 : ‖(t : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
    refine ⟨fun μ x => (G.lieCSubmodule hG).smul_mem _ (hAl μ x), fun μ x _ => ?_⟩
    show sp S.L S.k j * ‖(t : ℂ) • cubeAp S n k Θ H μ x‖ ≤ _
    rw [norm_smul]
    have h1 := hAb μ x
    have h0 := norm_nonneg (cubeAp S n k Θ H μ x)
    have h2 := mul_le_mul_of_nonneg_right ht1 (mul_nonneg hspj.le h0)
    have e : sp S.L S.k j * (‖(t : ℂ)‖ * ‖cubeAp S n k Θ H μ x‖) =
        ‖(t : ℂ)‖ * (sp S.L S.k j * ‖cubeAp S n k Θ H μ x‖) := by ring
    rw [e]
    linarith only [h1, h2]
  have hpath : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S) => boxB Q Z j hj p.1 p.2) (h, (t : ℂ) • cubeAp S n k Θ H) ∧
      ‖projL hG (boxB Q Z j hj h ((t : ℂ) • cubeAp S n k Θ H))‖ < 2 * c₂₀F * min α₀ α₁ := fun t ht => by
    obtain ⟨hl, hb⟩ := hline t ht
    refine ⟨hJA S Q hSL hSame hϱ hM hj1 hj hZj h _ hl hhl hα (by positivity) hαγ1 hb hhb, ?_⟩
    obtain ⟨-, hBl, hBn, -, -⟩ := hBS S Q hSL hSame hϱ hM hj1 hj hZj h _ _ hl hl hhl (by positivity) hα le_rfl
      hαγ0 hb hb hhb
    rw [norm_projL_of_mem hG hBl]
    have := hBn.trans hrad
    have h2 : c₂₀F * min α₀ α₁ < 2 * c₂₀F * min α₀ α₁ := by nlinarith only [hc₂₀F, hmn0]
    linarith only [this, h2]
  refine ⟨fun δA => boxInt_differentiableAt Q Z hj _ h (cubeAp S n k Θ H) δA (fun t ht => (hpath t ht).1)
    (fun t ht => (hhol _ (hpath t ht).2).1), 2 * c₂₀F * min α₀ α₁, by positivity, fun T' =>
    (hBF S Q hSL hSame hϱ hM hβd hmk hj1 hjm hZj c hXl hfarX hα₀ hα₁ hα₀a hα₁a T' z hz).1, hpath⟩

/-- **`lem:cube-terms`(i): `𝖼^Z_𝖥` is holomorphic in the fields, for an action term** (see the module documentation). -/
theorem cube_box_holo_action (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a Cct : ℝ, 0 < a ∧ 0 < Cct ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb → 6 ≤ S.L ^ S.mM →
    ∀ {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ n) {m : ℕ}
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
    (∀ δA : Form1 N (SequenceAverages.N0 S),
      DifferentiableAt ℂ (fun w : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) ×
          Form1 N (SequenceAverages.N0 S) =>
        boxInt Q Z (hjn.trans (Nat.le_of_succ_le hn)) (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B))) w.1 w.2.1 w.2.2)
        (h, cubeAp S n k Θ H, δA)) ∧
    -- the data along the segment lie in a polydisc on which the box function is holomorphic
    ∃ r : ℝ, 0 < r ∧
      (∀ B, ‖B‖ < r → AnalyticAt ℂ (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B))) B) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
          boxB Q Z j (hjn.trans (Nat.le_of_succ_le hn)) p.1 p.2) (h, (t : ℂ) • cubeAp S n k Θ H) ∧
        ‖projL hG (boxB Q Z j (hjn.trans (Nat.le_of_succ_le hn)) h ((t : ℂ) • cubeAp S n k Θ H))‖ < r := by
  classical
  obtain ⟨aF, c₁₅F, c₂₀F, C₂₀F, rF, haF, -, hc₂₀F, -, -, hBF⟩ := box_function_action G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c₀, K₀, hc₀, hK₀, hBS⟩ := boxB_sizes G hG hGc R₀ P₀ hP₀
  obtain ⟨c₁, hc₁, hJA⟩ := boxB_joint_analytic G hG hGc R₀ P₀ hP₀
  refine ⟨aF, max (max (3 / c₁) (3 / c₀)) (3 * K₀ / c₂₀F) + 1, haF, by positivity, ?_⟩
  intro S Q hSL hSame hϱ hM hβd hM6 n hn k j hj1 hjn m hjm hmn Z hZm hZ4 c z hfarX α₀ α₁ hα₀ hα₁ hα₀a hα₁a
    Θ hΘC hΘK h H hhl hHl η γ₀ hη hγ₀ hhs hHs hC1 hC2
  set Cct := max (max (3 / c₁) (3 / c₀)) (3 * K₀ / c₂₀F) + 1 with hCctdef
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hmk : m ≤ S.k := hmn.trans hnk
  have hj : j ≤ S.k := hjn.trans hnk
  set hr := sp S.L S.k j / sp S.L S.k n with hrdef
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hr0 : 0 < hr := div_pos hspj hspn
  have hr1 : hr ≤ 1 := (div_le_one hspn).2 (Lattices.SeqDom.sp_mono S hjn)
  have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  obtain ⟨cζ0, -, hZ0⟩ := stepZeta_cubeZetaHyp
  obtain ⟨hAl, -, -, hAb, -, -⟩ := cube_fields hG hnk k (hZ0 S hnk hM6 k) hΘC hΘK hHl hHs hM6 hjn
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
  have h2' : hr * (η + γ₀) ≤ η + γ₀ := mul_le_of_le_one_left (by positivity) hr1
  have hm1 := le_max_left (max (3 / c₁) (3 / c₀)) (3 * K₀ / c₂₀F)
  have hm2 := le_max_right (max (3 / c₁) (3 / c₀)) (3 * K₀ / c₂₀F)
  have hm3 := le_max_left (3 / c₁) (3 / c₀)
  have hm4 := le_max_right (3 / c₁) (3 / c₀)
  have hsmall : ∀ {c' : ℝ}, 0 < c' → 3 / c' ≤ Cct → 3 * hr * η + hr * γ₀ ≤ c' := fun {c'} hc' h1 => by
    have h3 : 3 / c' * (η + γ₀) ≤ 1 := (mul_le_mul_of_nonneg_right h1 (by positivity)).trans hC1
    rw [div_mul_eq_mul_div, div_le_one hc'] at h3
    linarith only [hsum, h2', h3]
  have hαγ1 : 3 * hr * η + hr * γ₀ ≤ c₁ := hsmall hc₁ (by rw [hCctdef]; linarith only [hm1, hm3])
  have hαγ0 : 3 * hr * η + hr * γ₀ ≤ c₀ := hsmall hc₀ (by rw [hCctdef]; linarith only [hm1, hm4])
  have hrad : K₀ * (3 * hr * η + hr * γ₀) ≤ c₂₀F * min α₀ α₁ := by
    have h1 : 3 * K₀ / c₂₀F ≤ Cct := by rw [hCctdef]; linarith only [hm2]
    have h2 : 3 * K₀ / c₂₀F * (hr * (η + γ₀)) ≤ min α₀ α₁ := by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ hr * (η + γ₀))
      nlinarith only [this, hC2]
    rw [div_mul_eq_mul_div, div_le_iff₀ hc₂₀F] at h2
    have := mul_le_mul_of_nonneg_left hsum hK₀
    nlinarith only [this, h2]
  obtain ⟨hhol, -⟩ := hBF S Q hSL hSame hϱ hM hβd hmk hj1 hjm hZj c z hfarX hα₀ hα₁ hα₀a hα₁a
  -- the field `t𝐀'` for `t ∈ [0, 1]`
  have hline : ∀ t ∈ Icc (0 : ℝ) 1, (∀ μ x, ((t : ℂ) • cubeAp S n k Θ H) μ x ∈ G.lieC) ∧
      ∀ μ x, x ∈ bondsOf (fineSet S Z) μ → sp S.L S.k j * ‖((t : ℂ) • cubeAp S n k Θ H) μ x‖ ≤ 3 * hr * η :=
    fun t ht => by
    have ht1 : ‖(t : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
    refine ⟨fun μ x => (G.lieCSubmodule hG).smul_mem _ (hAl μ x), fun μ x _ => ?_⟩
    show sp S.L S.k j * ‖(t : ℂ) • cubeAp S n k Θ H μ x‖ ≤ _
    rw [norm_smul]
    have h1 := hAb μ x
    have h0 := norm_nonneg (cubeAp S n k Θ H μ x)
    have h2 := mul_le_mul_of_nonneg_right ht1 (mul_nonneg hspj.le h0)
    have e : sp S.L S.k j * (‖(t : ℂ)‖ * ‖cubeAp S n k Θ H μ x‖) =
        ‖(t : ℂ)‖ * (sp S.L S.k j * ‖cubeAp S n k Θ H μ x‖) := by ring
    rw [e]
    linarith only [h1, h2]
  have hpath : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S) => boxB Q Z j hj p.1 p.2) (h, (t : ℂ) • cubeAp S n k Θ H) ∧
      ‖projL hG (boxB Q Z j hj h ((t : ℂ) • cubeAp S n k Θ H))‖ < 2 * c₂₀F * min α₀ α₁ := fun t ht => by
    obtain ⟨hl, hb⟩ := hline t ht
    refine ⟨hJA S Q hSL hSame hϱ hM hj1 hj hZj h _ hl hhl hα (by positivity) hαγ1 hb hhb, ?_⟩
    obtain ⟨-, hBl, hBn, -, -⟩ := hBS S Q hSL hSame hϱ hM hj1 hj hZj h _ _ hl hl hhl (by positivity) hα le_rfl
      hαγ0 hb hb hhb
    rw [norm_projL_of_mem hG hBl]
    have := hBn.trans hrad
    have h2 : c₂₀F * min α₀ α₁ < 2 * c₂₀F * min α₀ α₁ := by nlinarith only [hc₂₀F, hmn0]
    linarith only [this, h2]
  refine ⟨fun δA => boxInt_differentiableAt Q Z hj _ h (cubeAp S n k Θ H) δA (fun t ht => (hpath t ht).1)
    (fun t ht => (hhol _ (hpath t ht).2).1), 2 * c₂₀F * min α₀ α₁, by positivity, fun B hB => (hhol B hB).1,
    hpath⟩

end RetainedSmallField
end CoreLean

end
