module

public import CoreLean.CubeTerms4
public import CoreLean.CubeNear1
public import CoreLean.NearPartPrep

@[expose] public section

/-! # `lem:cube-terms`(iii): the term of the near function

BALABAN_CORE.tex (`959793639893`), `lem:cube-terms`(iii): "`𝗇_𝖥` is defined and holomorphic in `𝓗` and `A'`,
`|𝗇_𝖥| ⩽ (C_ct/𝗆)S_𝖥ηe^{−δ₆max{0, d₀/a_j − 3}}` … and the first bound holds for every `X` and `𝖥` as in Lemma
`lem:box-function` for the box `□₀` with `X ⊂ □^{∼3}`."

`𝗇_𝖥 = ∫₀¹ D𝖥̃^{□₀}(B(t𝐀₁))[DB(t𝐀₁)[δ𝐀]] dt` is `boxInt` for the box `□₀` (`B = B^{□₀}`, `nearB_eq_boxB`).
`nearB_joint_analytic`: `B(𝔥, 𝐀)` is analytic jointly in `(𝔥, 𝐀)` where `a_n‖𝐀‖_{∞,□₀} ⩽ α`, `‖𝔥‖_{∞,*} ⩽ γ`,
`α + γ ⩽ c₁` (`nearB_bound`, `nearB_pair_analyticAt`). `cube_near_term` (for a term), `cube_near_term_action` (for an
action term): for `X ⊂ □^{∼3}` and fields `𝐀₁`, `δ𝐀` with the bounds `eq:near-field` on `□₀` with the number `α`,
`𝗇_𝖥` is holomorphic in `(𝔥, 𝐀₁, δ𝐀)` and `|𝗇_𝖥| ⩽ (C_n/𝗆)S_𝖥αe^{−(δ/2)max{0, d₀/a_j − 3/2}}`, from
`near_term_point` along `t𝐀₁` (`scaled_field`) and `boxInt_differentiableAt`. With `α = C_cuη` (`lem:cube-field`) this is
the first bound of `eq:cube-near-term`.
* `nearB_joint_analytic`, `cube_near_term`, `cube_near_term_action`. -/

open Set Metric
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes
  WalkLocal SequenceIndex RetainedGauge BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`B(𝔥, 𝐀)` is analytic jointly in `(𝔥, 𝐀)`** (see the module documentation). -/
theorem nearB_joint_analytic (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → 2 ≤ Q.P.R₂ →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.P.ϱ ≤ Q.layer.ϱb → 2 ≤ S.mT →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) (hj : j ≤ S.k), j ≤ n →
    ∀ (h A : Form1 N (SequenceAverages.N0 S)), (∀ μ x, A μ x ∈ G.lieC) → (∀ μ x, h μ x ∈ G.lieC) →
    ∀ {α γ : ℝ}, 0 < α → 0 ≤ γ → α + γ ≤ c₁ →
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
        (fun _ => 1) h ≤ γ →
      sp S.L S.k n * sup1On S (cube0 S n k) A ≤ α →
      AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
        boxB Q (cube0 S n k) j hj p.1 p.2) (h, A) := by
  have hh₀ : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨c_an, hc_an, hAn⟩ := nearB_pair_analyticAt G hG hGc (hS R₀) hh₀
  obtain ⟨c_b, K_b, hc_b, hK_b, hB⟩ := nearB_bound G hG hGc (hS R₀) hh₀
  set L : ℝ := (R₀.L : ℝ) with hLdef
  have hL : 0 < L := by rw [hLdef]; exact_mod_cast R₀.Lpos
  have hlog := Real.log_pos one_lt_two
  set c₁ : ℝ := min (1 / 288) (min (c_an / (9 * L)) (min (c_b / (9 * L)) (Real.log 2 / (18 * L * (K_b + 1)))))
    with hc₁
  have hc₁0 : 0 < c₁ := lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨c₁, hc₁0, ?_⟩
  intro S Q hSL hR₂2 hM hϱ hmT n hn k j hj hjn h A hAl hhl α γ hα hγ hαγ hland hAs
  have hSh : hS S = hS R₀ := by change (S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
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
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hAb : ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ → sp S.L S.k n * ‖A μ x‖ ≤ α := fun μ x hx => by
    have h1 : ‖A μ x‖ ≤ sup1On S (cube0 S n k) A :=
      le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S (cube0 S n k)) q.1)
        (f := fun q => ‖A q.1 q.2‖) (a := (μ, x)) hx
    exact (mul_le_mul_of_nonneg_left h1 hspn.le).trans hAs
  obtain ⟨hdef, -, -⟩ := hB S Q hSh hR₂2 hM hϱ hmT n hn k j hj hjn h A γ α hγ hα h32 hLb hKb hAl hhl hland hAs
  exact hAn S Q hSh hR₂2 hM hϱ hmT n hn k j hj hjn h A γ α hγ hα h32 hLc hAl hhl hland hAb hdef

/-- **`lem:cube-terms`(iii): `𝗇_𝖥`, holomorphy and the first bound, for a term** (see the module documentation). -/
theorem cube_near_term (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (β : ℝ) :
    ∃ a Cn CM : ℝ, 0 < a ∧ 0 < Cn ∧ 0 < CM ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ n)
      (c' : ZoneChart S Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)))
      {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X → X ⊆ cube3 S n k →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : OldFamily (S := S) Q j α₀ α₁ E₀ κ), ∀ z ∈ S.TL j ∩ X,
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ →
      1 ≤ P₀.δ / 4 * (S.L : ℝ) ^ S.mM →
    ∀ (h A₁ δA : Form1 N (SequenceAverages.N0 S)), (∀ μ x, A₁ μ x ∈ G.lieC) → (∀ μ x, δA μ x ∈ G.lieC) →
      (∀ μ x, h μ x ∈ G.lieC) →
    ∀ {α γ₀ : ℝ}, 0 < α → 0 ≤ γ₀ →
      sp S.L S.k n * sup1On S (cube0 S n k) A₁ ≤ α →
      sp S.L S.k n ^ 2 * supGradOn S (cube0 S n k) (fun _ _ => 1) A₁ ≤ α →
      sp S.L S.k n ^ 2 * holderGradOn S (cube0 S n k) n (fun _ _ => 1) β A₁ ≤ α →
      sp S.L S.k n * sup1On S (cube0 S n k) δA ≤ α →
      sp S.L S.k n ^ 2 * supGradOn S (cube0 S n k) (fun _ _ => 1) δA ≤ α →
      sp S.L S.k n ^ 2 * holderGradOn S (cube0 S n k) n (fun _ _ => 1) β δA ≤ α →
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
        (fun _ => 1) h ≤ γ₀ →
      sp S.L S.k (n + 1) * sup1On S (cube4 S n k) h ≤ γ₀ →
      Cn * (α + γ₀) ≤ 1 → Cn * (sp S.L S.k j / sp S.L S.k n) * (α + γ₀) ≤ min α₀ α₁ →
    ∀ d₀ : ℝ, (∀ μ x, (∃ y ∈ X, dist (S.ef x) y < d₀) → δA μ x = 0) →
      DifferentiableAt ℂ (fun w : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) ×
          Form1 N (SequenceAverages.N0 S) =>
        boxInt Q (cube0 S n k) (hjn.trans (Nat.le_of_succ_le hn)) (nearTerm c' T.E X z) w.1 w.2.1 w.2.2)
        (h, A₁, δA) ∧
      ‖boxInt Q (cube0 S n k) (hjn.trans (Nat.le_of_succ_le hn)) (nearTerm c' T.E X z) h A₁ δA‖ ≤
        Cn / min α₀ α₁ * (E₀ * Real.exp (-κ * linearSize S j X)) * α *
          Real.exp (-(P₀.δ / 2) * max 0 (d₀ / sp S.L S.k j - 3 / 2)) := by
  classical
  obtain ⟨aP, CnP, CM, haP, hCnP, hCM, hNP⟩ := near_term_point G hG hGc hconn R₀ P₀ hP₀ β
  obtain ⟨c₁, hc₁, hJA⟩ := nearB_joint_analytic G hG hGc R₀
  obtain ⟨aF, c₂₀F, C₂₀F, cF, rF, haF, hc₂₀F, -, -, -, hBF⟩ := box_function_term G hG hGc hconn R₀ P₀ hP₀
  refine ⟨min aP aF, max CnP (1 / c₁) + 1, CM, lt_min haP haF, by positivity, hCM, ?_⟩
  intro S Q hSL hSame hϱ hM hβd n hn k j hj1 hjn c' X hXl hX3 α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T z hz hMc hδM
    h A₁ δA hA hδA hh α γ₀ hα hγ₀ hA1 hA2 hA3 hd1 hd2 hd3 hland hhs hC1 hC2 d₀ hd₀
  set Cn := max CnP (1 / c₁) + 1 with hCndef
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hj : j ≤ S.k := hjn.trans hnk
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hαγ : 0 < α + γ₀ := by positivity
  have hm1 := le_max_left CnP (1 / c₁)
  have hm2 := le_max_right CnP (1 / c₁)
  have hCP : CnP ≤ Cn := by rw [hCndef]; linarith only [hm1]
  have hCP1 : CnP * (α + γ₀) ≤ 1 := (mul_le_mul_of_nonneg_right hCP hαγ.le).trans hC1
  have hCP2 : CnP * (sp S.L S.k j / sp S.L S.k n) * (α + γ₀) ≤ min α₀ α₁ := by
    have := mul_le_mul_of_nonneg_right hCP (by positivity : (0 : ℝ) ≤ sp S.L S.k j / sp S.L S.k n * (α + γ₀))
    nlinarith only [this, hC2]
  have hc1 : α + γ₀ ≤ c₁ := by
    have h1 : 1 / c₁ ≤ Cn := by rw [hCndef]; linarith only [hm2]
    have h3 : 1 / c₁ * (α + γ₀) ≤ 1 := (mul_le_mul_of_nonneg_right h1 hαγ.le).trans hC1
    rw [one_div_mul_eq_div, div_le_one hc₁] at h3
    exact h3
  -- the setting of `nearB_joint_analytic`
  have e_R₂ : Q.P.R₂ = P₀.R₂ := hSame.2.2.1
  have hP₀' := hP₀
  obtain ⟨-, -, hR₂, -, -, -, -⟩ := hP₀'
  have hR₂2 : 2 ≤ Q.P.R₂ := by
    rw [e_R₂]; exact le_trans (by norm_num) (le_trans (Nat.le_add_left 6 _) hR₂)
  obtain ⟨-, -, -, -, -, hmT, -⟩ := near_setting_facts R₀ P₀ hP₀ S Q hSL hSame hϱ hM hn k hj
  -- the integrand along `t𝐀₁`
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
        boxB Q (cube0 S n k) j hj p.1 p.2) (h, (t : ℂ) • A₁) ∧
      AnalyticAt ℂ (nearTerm c' T.E X z) (projL hG (boxB Q (cube0 S n k) j hj h ((t : ℂ) • A₁))) ∧
      ‖fderiv ℂ (nearTerm c' T.E X z) (projL hG (boxB Q (cube0 S n k) j hj h ((t : ℂ) • A₁)))
          (projL hG (fderiv ℂ (boxB Q (cube0 S n k) j hj h) ((t : ℂ) • A₁) δA))‖ ≤
        CnP / min α₀ α₁ * (E₀ * Real.exp (-κ * linearSize S j X)) * α *
          Real.exp (-(P₀.δ / 2) * max 0 (d₀ / sp S.L S.k j - 3 / 2)) := fun t ht => by
    obtain ⟨f1, f2, f3, fl⟩ := scaled_field S hG (cube0 S n k) n β A₁ hα.le hA1 hA2 hA3 hA ht.1 ht.2
    obtain ⟨hAn, hbd⟩ := hNP S Q hSL hSame hϱ hM hβd hn k hj1 hjn c' hXl hX3 hα₀ hα₁ (hα₀a.trans (min_le_left _ _))
      (hα₁a.trans (min_le_left _ _)) T z hz hMc hδM h
      ((t : ℂ) • A₁) δA fl hδA hh hα hγ₀ f1 f2 f3 hd1 hd2 hd3 hland hhs hCP1 hCP2 d₀ hd₀
    exact ⟨hJA S Q hSL hR₂2 hM hϱ hmT n hn k j hj hjn h _ fl hh hα hγ₀ hc1 hland f1, hAn, hbd⟩
  refine ⟨boxInt_differentiableAt Q (cube0 S n k) hj _ h A₁ δA (fun t ht => (hpt t ht).1)
    (fun t ht => (hpt t ht).2.1), ?_⟩
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun t : ℝ => fderiv ℂ (nearTerm c' T.E X z) (projL hG (boxB Q (cube0 S n k) j hj h ((t : ℂ) • A₁)))
      (projL hG (fderiv ℂ (boxB Q (cube0 S n k) j hj h) ((t : ℂ) • A₁) δA)))
    (C := CnP / min α₀ α₁ * (E₀ * Real.exp (-κ * linearSize S j X)) * α *
      Real.exp (-(P₀.δ / 2) * max 0 (d₀ / sp S.L S.k j - 3 / 2))) fun t ht => by
    rw [uIoc_of_le zero_le_one] at ht
    exact (hpt t ⟨ht.1.le, ht.2⟩).2.2
  rw [sub_zero, abs_one, mul_one] at hint
  refine hint.trans ?_
  have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  -- `S_𝖥 ⩾ 0`
  have hsub := cube4_sub_cube0 S hnk k
  have hs := gridSide_pos S S.mM n
  have hfar0 : ∀ z' ∈ X, ∀ w ∉ cube0 S n k, gridSide S (S.L ^ S.mM) n / 2 ≤ dist z' w := fun z' hz' w hw => by
    have hball := near_ball_cube4 S hn k (hX3 hz') (p := z') (r := gridSide S (S.L ^ S.mM) n / 2)
      (by rw [dist_self]; linarith only [hs])
    by_contra hlt
    push Not at hlt
    exact hw (hsub (hball w (by rw [dist_comm]; exact hlt.le)))
  have h0j := cube0_isCubeUnion_lower S hn k hj1 (by omega)
  obtain ⟨hhol, -⟩ := hBF S Q hSL hSame hϱ hM hβd hnk hj1 hjn h0j c' hXl hfar0 hα₀ hα₁
    (hα₀a.trans (min_le_right _ _)) (hα₁a.trans (min_le_right _ _)) T z hz
  have hE : 0 ≤ E₀ * Real.exp (-κ * linearSize S j X) :=
    (norm_nonneg _).trans (hhol 0 (by rw [norm_zero]; positivity)).2
  have hX0 : 0 ≤ E₀ * Real.exp (-κ * linearSize S j X) * α *
      Real.exp (-(P₀.δ / 2) * max 0 (d₀ / sp S.L S.k j - 3 / 2)) / min α₀ α₁ := by positivity
  have e1 : CnP / min α₀ α₁ * (E₀ * Real.exp (-κ * linearSize S j X)) * α *
      Real.exp (-(P₀.δ / 2) * max 0 (d₀ / sp S.L S.k j - 3 / 2)) =
      CnP * (E₀ * Real.exp (-κ * linearSize S j X) * α *
        Real.exp (-(P₀.δ / 2) * max 0 (d₀ / sp S.L S.k j - 3 / 2)) / min α₀ α₁) := by ring
  have e2 : Cn / min α₀ α₁ * (E₀ * Real.exp (-κ * linearSize S j X)) * α *
      Real.exp (-(P₀.δ / 2) * max 0 (d₀ / sp S.L S.k j - 3 / 2)) =
      Cn * (E₀ * Real.exp (-κ * linearSize S j X) * α *
        Real.exp (-(P₀.δ / 2) * max 0 (d₀ / sp S.L S.k j - 3 / 2)) / min α₀ α₁) := by ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right hCP hX0

/-- **`lem:cube-terms`(iii): `𝗇_𝖥`, holomorphy and the first bound, for an action term** (see the module documentation). -/
theorem cube_near_term_action (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (β : ℝ) :
    ∃ a c₁₅ Cn CM : ℝ, 0 < a ∧ 0 < c₁₅ ∧ 0 < Cn ∧ 0 < CM ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ n)
      (c' : ZoneChart S Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)))
      (z : Site (SequenceAverages.N0 S)), actSet S j z ⊆ cube3 S n k →
    ∀ {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ →
      1 ≤ P₀.δ / 4 * (S.L : ℝ) ^ S.mM →
    ∀ (h A₁ δA : Form1 N (SequenceAverages.N0 S)), (∀ μ x, A₁ μ x ∈ G.lieC) → (∀ μ x, δA μ x ∈ G.lieC) →
      (∀ μ x, h μ x ∈ G.lieC) →
    ∀ {α γ₀ : ℝ}, 0 < α → 0 ≤ γ₀ →
      sp S.L S.k n * sup1On S (cube0 S n k) A₁ ≤ α →
      sp S.L S.k n ^ 2 * supGradOn S (cube0 S n k) (fun _ _ => 1) A₁ ≤ α →
      sp S.L S.k n ^ 2 * holderGradOn S (cube0 S n k) n (fun _ _ => 1) β A₁ ≤ α →
      sp S.L S.k n * sup1On S (cube0 S n k) δA ≤ α →
      sp S.L S.k n ^ 2 * supGradOn S (cube0 S n k) (fun _ _ => 1) δA ≤ α →
      sp S.L S.k n ^ 2 * holderGradOn S (cube0 S n k) n (fun _ _ => 1) β δA ≤ α →
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
        (fun _ => 1) h ≤ γ₀ →
      sp S.L S.k (n + 1) * sup1On S (cube4 S n k) h ≤ γ₀ →
      Cn * (α + γ₀) ≤ 1 → Cn * (sp S.L S.k j / sp S.L S.k n) * (α + γ₀) ≤ min α₀ α₁ →
    ∀ d₀ : ℝ, (∀ μ x, (∃ y ∈ actSet S j z, dist (S.ef x) y < d₀) → δA μ x = 0) →
      DifferentiableAt ℂ (fun w : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) ×
          Form1 N (SequenceAverages.N0 S) =>
        boxInt Q (cube0 S n k) (hjn.trans (Nat.le_of_succ_le hn)) (fun B => actionW (hBase S.L j z) (zoneE c' (dataL hG _ B)))
          w.1 w.2.1 w.2.2)
        (h, A₁, δA) ∧
      ‖boxInt Q (cube0 S n k) (hjn.trans (Nat.le_of_succ_le hn)) (fun B => actionW (hBase S.L j z) (zoneE c' (dataL hG _ B))) h A₁ δA‖ ≤
        Cn / min α₀ α₁ * (1600 * (c₁₅ * min α₀ α₁) ^ 2) * α *
          Real.exp (-(P₀.δ / 2) * max 0 (d₀ / sp S.L S.k j - 3 / 2)) := by
  classical
  obtain ⟨aP, c₁₅, CnP, CM, haP, hc₁₅, hCnP, hCM, hNP⟩ := near_term_point_action G hG hGc hconn R₀ P₀ hP₀ β
  obtain ⟨c₁, hc₁, hJA⟩ := nearB_joint_analytic G hG hGc R₀
  refine ⟨aP, c₁₅, max CnP (1 / c₁) + 1, CM, haP, hc₁₅, by positivity, hCM, ?_⟩
  intro S Q hSL hSame hϱ hM hβd n hn k j hj1 hjn c' z hX3 α₀ α₁ hα₀ hα₁ hα₀a hα₁a hMc hδM
    h A₁ δA hA hδA hh α γ₀ hα hγ₀ hA1 hA2 hA3 hd1 hd2 hd3 hland hhs hC1 hC2 d₀ hd₀
  set Cn := max CnP (1 / c₁) + 1 with hCndef
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hj : j ≤ S.k := hjn.trans hnk
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hαγ : 0 < α + γ₀ := by positivity
  have hm1 := le_max_left CnP (1 / c₁)
  have hm2 := le_max_right CnP (1 / c₁)
  have hCP : CnP ≤ Cn := by rw [hCndef]; linarith only [hm1]
  have hCP1 : CnP * (α + γ₀) ≤ 1 := (mul_le_mul_of_nonneg_right hCP hαγ.le).trans hC1
  have hCP2 : CnP * (sp S.L S.k j / sp S.L S.k n) * (α + γ₀) ≤ min α₀ α₁ := by
    have := mul_le_mul_of_nonneg_right hCP (by positivity : (0 : ℝ) ≤ sp S.L S.k j / sp S.L S.k n * (α + γ₀))
    nlinarith only [this, hC2]
  have hc1 : α + γ₀ ≤ c₁ := by
    have h1 : 1 / c₁ ≤ Cn := by rw [hCndef]; linarith only [hm2]
    have h3 : 1 / c₁ * (α + γ₀) ≤ 1 := (mul_le_mul_of_nonneg_right h1 hαγ.le).trans hC1
    rw [one_div_mul_eq_div, div_le_one hc₁] at h3
    exact h3
  -- the setting of `nearB_joint_analytic`
  have e_R₂ : Q.P.R₂ = P₀.R₂ := hSame.2.2.1
  have hP₀' := hP₀
  obtain ⟨-, -, hR₂, -, -, -, -⟩ := hP₀'
  have hR₂2 : 2 ≤ Q.P.R₂ := by
    rw [e_R₂]; exact le_trans (by norm_num) (le_trans (Nat.le_add_left 6 _) hR₂)
  obtain ⟨-, -, -, -, -, hmT, -⟩ := near_setting_facts R₀ P₀ hP₀ S Q hSL hSame hϱ hM hn k hj
  -- the integrand along `t𝐀₁`
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
        boxB Q (cube0 S n k) j hj p.1 p.2) (h, (t : ℂ) • A₁) ∧
      AnalyticAt ℂ (fun B => actionW (hBase S.L j z) (zoneE c' (dataL hG _ B))) (projL hG (boxB Q (cube0 S n k) j hj h ((t : ℂ) • A₁))) ∧
      ‖fderiv ℂ (fun B => actionW (hBase S.L j z) (zoneE c' (dataL hG _ B))) (projL hG (boxB Q (cube0 S n k) j hj h ((t : ℂ) • A₁)))
          (projL hG (fderiv ℂ (boxB Q (cube0 S n k) j hj h) ((t : ℂ) • A₁) δA))‖ ≤
        CnP / min α₀ α₁ * (1600 * (c₁₅ * min α₀ α₁) ^ 2) * α *
          Real.exp (-(P₀.δ / 2) * max 0 (d₀ / sp S.L S.k j - 3 / 2)) := fun t ht => by
    obtain ⟨f1, f2, f3, fl⟩ := scaled_field S hG (cube0 S n k) n β A₁ hα.le hA1 hA2 hA3 hA ht.1 ht.2
    obtain ⟨hAn, hbd⟩ := hNP S Q hSL hSame hϱ hM hβd hn k hj1 hjn c' z hX3 hα₀ hα₁ hα₀a hα₁a hMc hδM h
      ((t : ℂ) • A₁) δA fl hδA hh hα hγ₀ f1 f2 f3 hd1 hd2 hd3 hland hhs hCP1 hCP2 d₀ hd₀
    exact ⟨hJA S Q hSL hR₂2 hM hϱ hmT n hn k j hj hjn h _ fl hh hα hγ₀ hc1 hland f1, hAn, hbd⟩
  refine ⟨boxInt_differentiableAt Q (cube0 S n k) hj _ h A₁ δA (fun t ht => (hpt t ht).1)
    (fun t ht => (hpt t ht).2.1), ?_⟩
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun t : ℝ => fderiv ℂ (fun B => actionW (hBase S.L j z) (zoneE c' (dataL hG _ B))) (projL hG (boxB Q (cube0 S n k) j hj h ((t : ℂ) • A₁)))
      (projL hG (fderiv ℂ (boxB Q (cube0 S n k) j hj h) ((t : ℂ) • A₁) δA)))
    (C := CnP / min α₀ α₁ * (1600 * (c₁₅ * min α₀ α₁) ^ 2) * α *
      Real.exp (-(P₀.δ / 2) * max 0 (d₀ / sp S.L S.k j - 3 / 2))) fun t ht => by
    rw [uIoc_of_le zero_le_one] at ht
    exact (hpt t ⟨ht.1.le, ht.2⟩).2.2
  rw [sub_zero, abs_one, mul_one] at hint
  refine hint.trans ?_
  have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have hE : 0 ≤ (1600 * (c₁₅ * min α₀ α₁) ^ 2) := by positivity
  have hX0 : 0 ≤ 1600 * (c₁₅ * min α₀ α₁) ^ 2 * α *
      Real.exp (-(P₀.δ / 2) * max 0 (d₀ / sp S.L S.k j - 3 / 2)) / min α₀ α₁ := by positivity
  have e1 : CnP / min α₀ α₁ * (1600 * (c₁₅ * min α₀ α₁) ^ 2) * α *
      Real.exp (-(P₀.δ / 2) * max 0 (d₀ / sp S.L S.k j - 3 / 2)) =
      CnP * (1600 * (c₁₅ * min α₀ α₁) ^ 2 * α *
        Real.exp (-(P₀.δ / 2) * max 0 (d₀ / sp S.L S.k j - 3 / 2)) / min α₀ α₁) := by ring
  have e2 : Cn / min α₀ α₁ * (1600 * (c₁₅ * min α₀ α₁) ^ 2) * α *
      Real.exp (-(P₀.δ / 2) * max 0 (d₀ / sp S.L S.k j - 3 / 2)) =
      Cn * (1600 * (c₁₅ * min α₀ α₁) ^ 2 * α *
        Real.exp (-(P₀.δ / 2) * max 0 (d₀ / sp S.L S.k j - 3 / 2)) / min α₀ α₁) := by ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right hCP hX0

end RetainedSmallField
end CoreLean

end
