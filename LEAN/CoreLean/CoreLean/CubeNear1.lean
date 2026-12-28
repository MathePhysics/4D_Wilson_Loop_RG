module

public import CoreLean.BoxFunction5
public import CoreLean.BoxFunction6
public import CoreLean.BoxTerms8

@[expose] public section

/-! # `lem:cube-terms`(iii): the integrand of the term of the near function

BALABAN_CORE.tex (`959793639893`), proof of `lem:cube-terms`(iii): "For the first bound let `X` and `𝖥` be as in Lemma
`lem:box-function` for the box `□₀` with `X ⊂ □^{∼3}`, and `B ≔ B(𝐀_t)`, `δB ≔ DB(𝐀_t)[δ𝐀]`. By Lemma
`lem:box-data`(iii), `‖B‖_∞ ⩽ 4LC'₃C₁₇(α₂ + Mα'₀) ⩽ r_o` and `‖δB‖_∞ ⩽ 2Lα₂/ρ_d`. A bond of a layer with an end within
the `ℓ^∞`-distance `½Ma_n` of the set `X'` … in `□^{∼4}`, where `B` is the function of Lemma `lem:box-data`(i) for the
set `□^{∼4}`, of a norm of at most `4C'₃C₁₇h(α₂ + Mα'₀) ⩽ c₂₀𝗆`. So Lemma `lem:box-function`(iii), in the form with
the two radii, applies with `q = 1` and gives `|D𝖥̃^{□₀}(B)[δB]| ⩽ (C₂₀/𝗆)S_𝖥e^{−δ₆dist(X, supp δB)/a_j}·2Lα₂/ρ_d`.
… as in the proof of Lemma `lem:box-terms`(ii) the ends of such a bond are at an `ℓ¹`-distance of at least `d₀ − 3a_j`
from `X`."

`near_term_point` (for a term): for `X ⊂ □^{∼3}`, fields `𝐀`, `δ𝐀` with the bounds `eq:near-field` on `□₀` with the
number `α` (in the unit `a_n`), `‖𝔥‖_{∞,*} ⩽ γ₀` and `a_{n+1}‖𝔥‖_{∞,□^{∼4}} ⩽ γ₀`, and `δ𝐀 = 0` at the bonds whose
first end is within `d₀` of `X`, under `C_n(α + γ₀) ⩽ 1`, `C_nh(α + γ₀) ⩽ 𝗆` and the condition on `M` of
`lem:box-function`(iii): `𝖥̃^{□₀}` is analytic at `B = B(𝐀)` and
`|D𝖥̃^{□₀}(B)[δB]| ⩽ (C_n/𝗆)S_𝖥αe^{−(δ/2)max{0, d₀/a_j − 3/2}}`. The norm `‖B‖` and `‖δB‖` are bounded by
`nearB_sizes`; the norm of `B` near `X` is that of the data of `□^{∼4}` up to the term `h‖B‖` (`sigma_cube0_le`,
`boxB_agree`, with `X ⊂ X⁺`), bounded by `boxB_sizes`; the distance of the support is that of `boxB_deriv_far`. The
distance is the `ℓ^∞`-distance from the first ends, with `3/2` in place of `3`, as in `box_terms_ii`.
* `near_term_point`. -/

open Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes
  WalkLocal SequenceIndex RetainedGauge BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The integrand of `𝗇_𝖥`, for a term** (see the module documentation). -/
theorem near_term_point (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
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
    ∀ (h A δA : Form1 N (SequenceAverages.N0 S)), (∀ μ x, A μ x ∈ G.lieC) → (∀ μ x, δA μ x ∈ G.lieC) →
      (∀ μ x, h μ x ∈ G.lieC) →
    ∀ {α γ₀ : ℝ}, 0 < α → 0 ≤ γ₀ →
      sp S.L S.k n * sup1On S (cube0 S n k) A ≤ α →
      sp S.L S.k n ^ 2 * supGradOn S (cube0 S n k) (fun _ _ => 1) A ≤ α →
      sp S.L S.k n ^ 2 * holderGradOn S (cube0 S n k) n (fun _ _ => 1) β A ≤ α →
      sp S.L S.k n * sup1On S (cube0 S n k) δA ≤ α →
      sp S.L S.k n ^ 2 * supGradOn S (cube0 S n k) (fun _ _ => 1) δA ≤ α →
      sp S.L S.k n ^ 2 * holderGradOn S (cube0 S n k) n (fun _ _ => 1) β δA ≤ α →
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
        (fun _ => 1) h ≤ γ₀ →
      sp S.L S.k (n + 1) * sup1On S (cube4 S n k) h ≤ γ₀ →
      Cn * (α + γ₀) ≤ 1 → Cn * (sp S.L S.k j / sp S.L S.k n) * (α + γ₀) ≤ min α₀ α₁ →
    ∀ d₀ : ℝ, (∀ μ x, (∃ y ∈ X, dist (S.ef x) y < d₀) → δA μ x = 0) →
      AnalyticAt ℂ (nearTerm c' T.E X z) (projL hG (boxB Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)) h A)) ∧
      ‖fderiv ℂ (nearTerm c' T.E X z) (projL hG (boxB Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)) h A))
          (projL hG (fderiv ℂ (boxB Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)) h) A δA))‖ ≤
        Cn / min α₀ α₁ * (E₀ * Real.exp (-κ * linearSize S j X)) * α *
          Real.exp (-(P₀.δ / 2) * max 0 (d₀ / sp S.L S.k j - 3 / 2)) := by
  classical
  have hh₀ : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨aF, c₂₀, C₂₀, cF, rF, haF, hc₂₀, hC₂₀, -, -, hBF⟩ := box_function_term G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c₀N, K₀N, hc₀N, hK₀N, hSZ⟩ := nearB_sizes G hG hGc (hS R₀) hh₀ β
  obtain ⟨c₀B, K₀B, hc₀B, hK₀B, hBS⟩ := boxB_sizes G hG hGc R₀ P₀ hP₀
  set Pn := ‖lieCProj hG‖ with hPndef
  have hPn : 0 ≤ Pn := norm_nonneg _
  obtain ⟨Cdε, hCdεd⟩ : ∃ x : ℝ, x = P₀.C_d * (P₀.aV1' / P₀.C_d') := ⟨_, rfl⟩
  have hCdε : 0 < Cdε := by
    rw [hCdεd]; exact mul_pos (zero_lt_one.trans_le P₀.one_le_C_d) (div_pos P₀.aV1'_pos P₀.C_d'_pos)
  set Cn := max (max (1 / c₀N) (1 / c₀B)) (max (K₀N / (Cdε / 4))
    (max (Pn * (K₀B + K₀N) / c₂₀) (C₂₀ * K₀N))) + 1 with hCndef
  have hCn : 0 < Cn := by
    rw [hCndef]
    have : 0 ≤ max (max (1 / c₀N) (1 / c₀B)) (max (K₀N / (Cdε / 4))
        (max (Pn * (K₀B + K₀N) / c₂₀) (C₂₀ * K₀N))) := le_trans (by positivity) (le_max_left _ _)
    linarith only [this]
  refine ⟨aF, Cn, C₂₀, haF, hCn, hC₂₀, ?_⟩
  intro S Q hSL hSame hϱ hM hβd n hn k j hj1 hjn c' X hXl hX3 α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T z hz hMc hδM
    h A δA hA hδA hh α γ₀ hα hγ₀ hA1 hA2 hA3 hd1 hd2 hd3 hland hhs hC1 hC2 d₀ hd₀
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hj : j ≤ S.k := hjn.trans hnk
  have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  set hr := sp S.L S.k j / sp S.L S.k n with hrdef
  have hr0 : 0 < hr := div_pos hspj hspn
  have hr1 : hr ≤ 1 := (div_le_one hspn).2 (Lattices.SeqDom.sp_mono S hjn)
  have hδP := P₀.δ_pos
  -- the constants
  have hm0 := le_max_left (max (1 / c₀N) (1 / c₀B)) (max (K₀N / (Cdε / 4))
    (max (Pn * (K₀B + K₀N) / c₂₀) (C₂₀ * K₀N)))
  have hm0' := le_max_right (max (1 / c₀N) (1 / c₀B)) (max (K₀N / (Cdε / 4))
    (max (Pn * (K₀B + K₀N) / c₂₀) (C₂₀ * K₀N)))
  have hm1 := le_max_left (1 / c₀N) (1 / c₀B)
  have hm2 := le_max_right (1 / c₀N) (1 / c₀B)
  have hm3 := le_max_left (K₀N / (Cdε / 4)) (max (Pn * (K₀B + K₀N) / c₂₀) (C₂₀ * K₀N))
  have hm4 := le_max_right (K₀N / (Cdε / 4)) (max (Pn * (K₀B + K₀N) / c₂₀) (C₂₀ * K₀N))
  have hm5 := le_max_left (Pn * (K₀B + K₀N) / c₂₀) (C₂₀ * K₀N)
  have hm6 := le_max_right (Pn * (K₀B + K₀N) / c₂₀) (C₂₀ * K₀N)
  have hαγ : 0 < α + γ₀ := by positivity
  have hsmall : ∀ {c'' : ℝ}, 0 < c'' → 1 / c'' ≤ Cn → α + γ₀ ≤ c'' := fun {c''} hc h1 => by
    have h3 : 1 / c'' * (α + γ₀) ≤ 1 := (mul_le_mul_of_nonneg_right h1 hαγ.le).trans hC1
    rw [one_div_mul_eq_div, div_le_one hc] at h3
    exact h3
  have hcN : α + γ₀ ≤ c₀N := hsmall hc₀N (by rw [hCndef]; linarith only [hm0, hm1])
  have hcB : α + γ₀ ≤ c₀B := hsmall hc₀B (by rw [hCndef]; linarith only [hm0, hm2])
  -- the setting
  have hSh : hS S = hS R₀ := by change (S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
  have e_R₂ : Q.P.R₂ = P₀.R₂ := hSame.2.2.1
  have e_Cd : Q.P.C_d = P₀.C_d := hSame.2.2.2.2.2.2.1
  have e_Cd' : Q.P.C_d' = P₀.C_d' := hSame.2.2.2.2.2.2.2.1
  have e_aV1' : Q.P.aV1' = P₀.aV1' := hSame.2.2.2.2.2.2.2.2.2.1
  have hP₀' := hP₀
  obtain ⟨-, -, hR₂, -, -, -, -⟩ := hP₀'
  have hR₂2 : 2 ≤ Q.P.R₂ := by
    rw [e_R₂]; exact le_trans (by norm_num) (le_trans (Nat.le_add_left 6 _) hR₂)
  obtain ⟨-, -, -, -, -, hmT, -⟩ := near_setting_facts R₀ P₀ hP₀ S Q hSL hSame hϱ hM hn k hj
  have hCdQ : Q.P.C_d * cubeEps S Q = Cdε := by rw [hCdεd]; unfold cubeEps; rw [e_Cd, e_aV1', e_Cd']
  have h0j := cube0_isCubeUnion_lower S hn k hj1 (by omega)
  have h4j := cube4_isCubeUnion_lower S hn k hj1 (by omega)
  obtain ⟨hcol0, hRM0, -, -, -, hmT0, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj h0j
  obtain ⟨hcol4, hRM4, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj h4j
  -- the data of `□₀`
  obtain ⟨hd0, hBl, hBn, hδl, hδn⟩ := hSZ S Q hSh hR₂2 hM hϱ hmT n hn k j hj hjn h A δA hA hδA hh hγ₀ hα le_rfl
    hcN hA1 hA2 hA3 hd1 hd2 hd3 hland
  -- the data of `□^{∼4}`
  have hsub := cube4_sub_cube0 S hnk k
  have hb04 : ∀ (F : Form1 N (SequenceAverages.N0 S)), sp S.L S.k n * sup1On S (cube0 S n k) F ≤ α →
      ∀ μ x, x ∈ bondsOf (fineSet S (cube4 S n k)) μ → sp S.L S.k j * ‖F μ x‖ ≤ hr * α := fun F hF μ x hx => by
    have h1 : ‖F μ x‖ ≤ sup1On S (cube0 S n k) F :=
      le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S (cube0 S n k)) q.1)
        (f := fun q => ‖F q.1 q.2‖) (a := (μ, x)) ⟨hsub hx.1, hsub hx.2⟩
    have h2 : sp S.L S.k n * ‖F μ x‖ ≤ α := (mul_le_mul_of_nonneg_left h1 hspn.le).trans hF
    rw [hrdef, div_mul_eq_mul_div, le_div_iff₀ hspn]
    nlinarith only [h2, hspj]
  have hhb : ∀ μ x, x ∈ bondsOf (fineSet S (cube4 S n k)) μ → sp S.L S.k j * ‖h μ x‖ ≤ hr * γ₀ := fun μ x hx => by
    have h1 : ‖h μ x‖ ≤ sup1On S (cube4 S n k) h :=
      le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S (cube4 S n k)) q.1)
        (f := fun q => ‖h q.1 q.2‖) (a := (μ, x)) hx
    have h2 : sp S.L S.k n * ‖h μ x‖ ≤ γ₀ := by
      have := mul_le_mul_of_nonneg_left h1 hspn.le
      have h3 : sp S.L S.k n * sup1On S (cube4 S n k) h ≤ sp S.L S.k (n + 1) * sup1On S (cube4 S n k) h :=
        mul_le_mul_of_nonneg_right (Lattices.SeqDom.sp_mono S (Nat.le_succ n)) (supOn_nonneg fun _ => norm_nonneg _)
      linarith only [this, h3, hhs]
    rw [hrdef, div_mul_eq_mul_div, le_div_iff₀ hspn]
    nlinarith only [h2, hspj]
  have hcB' : hr * α + hr * γ₀ ≤ c₀B := by nlinarith only [hcB, hr0, hr1, hαγ]
  obtain ⟨hd4, -, hn4, -, -⟩ := hBS S Q hSL hSame hϱ hM hj1 hj h4j h A δA hA hδA hh (by positivity)
    (by positivity : 0 < hr * α) le_rfl hcB' (hb04 A hA1) (hb04 δA hd1) hhb
  -- the norm of `B` near `X`
  have hσB := sigma_cube0_le Q hM hn k hj1 hjn hX3 hδM (boxB Q (cube0 S n k) j hj h A) (boxB Q (cube4 S n k) j hj h A)
    (fun cb hq hr₀ hr₄ => (boxB_agree Q (cube0 S n k) (cube4 S n k) hj h A δA hcol0 hRM0 hcol4 hRM4 hd0 hd4 cb.val
      cb.2 hq hr₀ hr₄).1)
  set B := projL hG (boxB Q (cube0 S n k) j hj h A) with hBdef
  set δB := projL hG (fderiv ℂ (boxB Q (cube0 S n k) j hj h) A δA) with hδBdef
  have hXp : X ⊆ zPlus S X j := fun x hx => ⟨x, hx, by rw [dist_self]; positivity⟩
  have hres : ‖restrictBonds (nearBonds (zoneT S Q (cube0 S n k) j hj) X (gridSide S (S.L ^ S.mM) n / 2)) B‖ ≤
      c₂₀ * min α₀ α₁ := by
    have h1 := norm_restrictBonds_mono B (nearBonds_mono (zoneT S Q (cube0 S n k) j hj) hXp
      (gridSide S (S.L ^ S.mM) n / 2))
    have h2 : ‖restrictBonds (nearBonds (zoneT S Q (cube0 S n k) j hj) (zPlus S X j)
        (gridSide S (S.L ^ S.mM) n / 2)) B‖ ≤ nearSigma Q (cube0 S n k) hj X n P₀.δ B := by
      unfold nearSigma
      have := mul_nonneg (Real.exp_pos (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) n / 2 / sp S.L S.k j))).le
        (norm_nonneg B)
      linarith only [this]
    have h3 : Pn * ‖boxB Q (cube4 S n k) j hj h A‖ + hr * (Pn * ‖boxB Q (cube0 S n k) j hj h A‖) ≤
        hr * (Pn * (K₀B + K₀N)) * (α + γ₀) := by
      have a1 : Pn * ‖boxB Q (cube4 S n k) j hj h A‖ ≤ Pn * (K₀B * (hr * α + hr * γ₀)) :=
        mul_le_mul_of_nonneg_left hn4 hPn
      have a2 : hr * (Pn * ‖boxB Q (cube0 S n k) j hj h A‖) ≤ hr * (Pn * (K₀N * (α + γ₀))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBn hPn) hr0.le
      have e : Pn * (K₀B * (hr * α + hr * γ₀)) + hr * (Pn * (K₀N * (α + γ₀))) =
          hr * (Pn * (K₀B + K₀N)) * (α + γ₀) := by ring
      linarith only [a1, a2, e]
    have h4 : hr * (Pn * (K₀B + K₀N)) * (α + γ₀) ≤ c₂₀ * min α₀ α₁ := by
      have b1 : Pn * (K₀B + K₀N) / c₂₀ ≤ Cn := by rw [hCndef]; linarith only [hm0', hm4, hm5]
      have b2 : Pn * (K₀B + K₀N) / c₂₀ * (hr * (α + γ₀)) ≤ min α₀ α₁ := by
        have := mul_le_mul_of_nonneg_right b1 (by positivity : (0 : ℝ) ≤ hr * (α + γ₀))
        nlinarith only [this, hC2]
      rw [div_mul_eq_mul_div, div_le_iff₀ hc₂₀] at b2
      nlinarith only [b2]
    linarith only [h1, h2, hσB, h3, h4]
  have hBr : ‖B‖ ≤ Q.P.C_d * cubeEps S Q / 4 := by
    rw [hCdQ]
    have e : ‖B‖ = ‖boxB Q (cube0 S n k) j hj h A‖ := norm_projL_of_mem hG hBl
    rw [e]
    have b1 : K₀N / (Cdε / 4) ≤ Cn := by rw [hCndef]; linarith only [hm0', hm3]
    have b2 : K₀N / (Cdε / 4) * (α + γ₀) ≤ 1 := (mul_le_mul_of_nonneg_right b1 hαγ.le).trans hC1
    rw [div_mul_eq_mul_div, div_le_one (by positivity)] at b2
    exact hBn.trans (by linarith only [b2])
  -- `X` lies at the depth `½Ma_n` in `□₀`
  have hs := gridSide_pos S S.mM n
  have hfar0 : ∀ z' ∈ X, ∀ w ∉ cube0 S n k, gridSide S (S.L ^ S.mM) n / 2 ≤ dist z' w := fun z' hz' w hw => by
    have hball := near_ball_cube4 S hn k (hX3 hz') (p := z') (r := gridSide S (S.L ^ S.mM) n / 2)
      (by rw [dist_self]; linarith only [hs])
    by_contra hlt
    push Not at hlt
    exact hw (hsub (hball w (by rw [dist_comm]; exact hlt.le)))
  obtain ⟨hhol, -, -, -, hlast⟩ := hBF S Q hSL hSame hϱ hM hβd hnk hj1 hjn h0j c' hXl hfar0 hα₀ hα₁ hα₀a hα₁a T z hz
  obtain ⟨hhol2, hder⟩ := hlast hMc
  have hCdQ0 : 0 < Q.P.C_d * cubeEps S Q := by rw [hCdQ]; exact hCdε
  refine ⟨(hhol2 B (by nlinarith only [hres, hc₂₀, hmn0]) (by linarith only [hBr, hCdQ0])).1, ?_⟩
  have hE : 0 ≤ E₀ * Real.exp (-κ * linearSize S j X) :=
    (norm_nonneg _).trans (hhol 0 (by rw [norm_zero]; positivity)).2
  -- the derivative of the order `1`
  have h1 := hder 1 le_rfl (by norm_num) B hres hBr (fun _ => δB) 0
  rw [iteratedFDeriv_one_apply, pow_one, Fin.prod_univ_one] at h1
  have hδr : ‖δB‖ ≤ K₀N * α := by
    have e : ‖δB‖ = ‖fderiv ℂ (boxB Q (cube0 S n k) j hj h) A δA‖ := norm_projL_of_mem hG hδl
    rw [e]; exact hδn
  have hCK : C₂₀ * K₀N ≤ Cn := by rw [hCndef]; linarith only [hm0', hm4, hm6]
  have hfin : ∀ D : ℝ, 0 ≤ D → C₂₀ / min α₀ α₁ * (E₀ * Real.exp (-κ * linearSize S j X)) * D * (K₀N * α) ≤
      Cn / min α₀ α₁ * (E₀ * Real.exp (-κ * linearSize S j X)) * α * D := fun D hD => by
    have hX0 : 0 ≤ E₀ * Real.exp (-κ * linearSize S j X) * α * D / min α₀ α₁ := by positivity
    have e1 : C₂₀ / min α₀ α₁ * (E₀ * Real.exp (-κ * linearSize S j X)) * D * (K₀N * α) =
        (C₂₀ * K₀N) * (E₀ * Real.exp (-κ * linearSize S j X) * α * D / min α₀ α₁) := by ring
    have e2 : Cn / min α₀ α₁ * (E₀ * Real.exp (-κ * linearSize S j X)) * α * D =
        Cn * (E₀ * Real.exp (-κ * linearSize S j X) * α * D / min α₀ α₁) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hCK hX0
  by_cases hδ0 : δB = 0
  · rw [hδ0, map_zero, norm_zero]
    have := Real.exp_pos (-(P₀.δ / 2) * max 0 (d₀ / sp S.L S.k j - 3 / 2))
    positivity
  -- the distance of the support
  have hsp : sp S.L S.k j = (S.L : ℝ) ^ j * eta S.L S.k := rfl
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (by exact_mod_cast S.Lpos) j
  have hD : max 0 (d₀ / sp S.L S.k j - 3 / 2) ≤ supportDist (zoneT S Q (cube0 S n k) j hj) X j δB := by
    refine max_le (supportDist_nonneg _ _ _ _) ?_
    obtain ⟨cb₀, hcb₀⟩ : ∃ cb, δB cb ≠ 0 := by
      by_contra hc; push Not at hc; exact hδ0 (funext hc)
    have hz0 : z ∈ (zoneT S Q (cube0 S n k) j hj).TL 0 :=
      SFBounds.T_zero_of_mem (zoneT S Q (cube0 S n k) j hj) hz.1
    refine le_csInf ⟨_, ⟨(crd (zoneT S Q (cube0 S n k) j hj) 0 z, cb₀), ⟨?_, hcb₀⟩, rfl⟩⟩ ?_
    · show (zoneT S Q (cube0 S n k) j hj).ef (crd (zoneT S Q (cube0 S n k) j hj) 0 z) ∈ X
      rw [LayerBump.ef_crd0 (zoneT S Q (cube0 S n k) j hj) hz0]; exact hz.2
    rintro _ ⟨⟨x, cb⟩, ⟨hx, hcb⟩, rfl⟩
    have hne : fderiv ℂ (boxB Q (cube0 S n k) j hj h) A δA cb ≠ 0 := fun h0 => hcb (by
      rw [hδBdef]; show lieCProj hG (fderiv ℂ (boxB Q (cube0 S n k) j hj h) A δA cb) = 0; rw [h0, map_zero])
    have hfar := boxB_deriv_far Q (cube0 S n k) hj hmT0 h A δA hd₀ cb hne _ hx
    have hdist := WalkFamilies.dist_ef_le_dinf (S := zoneT S Q (cube0 S n k) j hj) x (LayerBump.initialFine _ cb)
    rw [LayerBump.ef_initialFine, dist_comm] at hdist
    have hd' : d₀ - 3 / 2 * sp S.L S.k j ≤ (Blocks.dinf x (LayerBump.initialFine _ cb) : ℝ) * eta S.L S.k :=
      hfar.trans_eq hdist
    show d₀ / sp S.L S.k j - 3 / 2 ≤ (Blocks.dinf x (LayerBump.initialFine _ cb) : ℝ) / (S.L : ℝ) ^ j
    rw [show d₀ / sp S.L S.k j - 3 / 2 = (d₀ - 3 / 2 * sp S.L S.k j) / sp S.L S.k j by field_simp,
      div_le_div_iff₀ hspj hLj]
    have h2 := mul_le_mul_of_nonneg_right hd' hLj.le
    have e : (Blocks.dinf x (LayerBump.initialFine _ cb) : ℝ) * eta S.L S.k * (S.L : ℝ) ^ j =
        (Blocks.dinf x (LayerBump.initialFine _ cb) : ℝ) * sp S.L S.k j := by rw [hsp]; ring
    linarith only [h2, e]
  have hexp : Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q (cube0 S n k) j hj) X j δB) ≤
      Real.exp (-(P₀.δ / 2) * max 0 (d₀ / sp S.L S.k j - 3 / 2)) :=
    Real.exp_le_exp.2 (by nlinarith only [hD, hδP])
  calc ‖fderiv ℂ (nearTerm c' T.E X z) B δB‖
      ≤ C₂₀ / min α₀ α₁ * (E₀ * Real.exp (-κ * linearSize S j X)) *
          Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q (cube0 S n k) j hj) X j δB) * ‖δB‖ := h1
    _ ≤ C₂₀ / min α₀ α₁ * (E₀ * Real.exp (-κ * linearSize S j X)) *
          Real.exp (-(P₀.δ / 2) * max 0 (d₀ / sp S.L S.k j - 3 / 2)) * (K₀N * α) := by
        gcongr
    _ ≤ _ := hfin _ (Real.exp_pos _).le

/-- **The integrand of `𝗇_𝖥`, for an action term** (see the module documentation). -/
theorem near_term_point_action (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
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
    ∀ (h A δA : Form1 N (SequenceAverages.N0 S)), (∀ μ x, A μ x ∈ G.lieC) → (∀ μ x, δA μ x ∈ G.lieC) →
      (∀ μ x, h μ x ∈ G.lieC) →
    ∀ {α γ₀ : ℝ}, 0 < α → 0 ≤ γ₀ →
      sp S.L S.k n * sup1On S (cube0 S n k) A ≤ α →
      sp S.L S.k n ^ 2 * supGradOn S (cube0 S n k) (fun _ _ => 1) A ≤ α →
      sp S.L S.k n ^ 2 * holderGradOn S (cube0 S n k) n (fun _ _ => 1) β A ≤ α →
      sp S.L S.k n * sup1On S (cube0 S n k) δA ≤ α →
      sp S.L S.k n ^ 2 * supGradOn S (cube0 S n k) (fun _ _ => 1) δA ≤ α →
      sp S.L S.k n ^ 2 * holderGradOn S (cube0 S n k) n (fun _ _ => 1) β δA ≤ α →
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
        (fun _ => 1) h ≤ γ₀ →
      sp S.L S.k (n + 1) * sup1On S (cube4 S n k) h ≤ γ₀ →
      Cn * (α + γ₀) ≤ 1 → Cn * (sp S.L S.k j / sp S.L S.k n) * (α + γ₀) ≤ min α₀ α₁ →
    ∀ d₀ : ℝ, (∀ μ x, (∃ y ∈ actSet S j z, dist (S.ef x) y < d₀) → δA μ x = 0) →
      AnalyticAt ℂ (fun B => actionW (hBase S.L j z) (zoneE c' (dataL hG _ B))) (projL hG (boxB Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)) h A)) ∧
      ‖fderiv ℂ (fun B => actionW (hBase S.L j z) (zoneE c' (dataL hG _ B)))
          (projL hG (boxB Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)) h A))
          (projL hG (fderiv ℂ (boxB Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)) h) A δA))‖ ≤
        Cn / min α₀ α₁ * (1600 * (c₁₅ * min α₀ α₁) ^ 2) * α *
          Real.exp (-(P₀.δ / 2) * max 0 (d₀ / sp S.L S.k j - 3 / 2)) := by
  classical
  have hh₀ : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨aF, c₁₅, c₂₀, C₂₀, rF, haF, hc₁₅, hc₂₀, hC₂₀, -, hBF⟩ := box_function_action G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c₀N, K₀N, hc₀N, hK₀N, hSZ⟩ := nearB_sizes G hG hGc (hS R₀) hh₀ β
  obtain ⟨c₀B, K₀B, hc₀B, hK₀B, hBS⟩ := boxB_sizes G hG hGc R₀ P₀ hP₀
  set Pn := ‖lieCProj hG‖ with hPndef
  have hPn : 0 ≤ Pn := norm_nonneg _
  obtain ⟨Cdε, hCdεd⟩ : ∃ x : ℝ, x = P₀.C_d * (P₀.aV1' / P₀.C_d') := ⟨_, rfl⟩
  have hCdε : 0 < Cdε := by
    rw [hCdεd]; exact mul_pos (zero_lt_one.trans_le P₀.one_le_C_d) (div_pos P₀.aV1'_pos P₀.C_d'_pos)
  set Cn := max (max (1 / c₀N) (1 / c₀B)) (max (K₀N / (Cdε / 4))
    (max (Pn * (K₀B + K₀N) / c₂₀) (C₂₀ * K₀N))) + 1 with hCndef
  have hCn : 0 < Cn := by
    rw [hCndef]
    have : 0 ≤ max (max (1 / c₀N) (1 / c₀B)) (max (K₀N / (Cdε / 4))
        (max (Pn * (K₀B + K₀N) / c₂₀) (C₂₀ * K₀N))) := le_trans (by positivity) (le_max_left _ _)
    linarith only [this]
  refine ⟨aF, c₁₅, Cn, C₂₀, haF, hc₁₅, hCn, hC₂₀, ?_⟩
  intro S Q hSL hSame hϱ hM hβd n hn k j hj1 hjn c' z hX3 α₀ α₁ hα₀ hα₁ hα₀a hα₁a hMc hδM
    h A δA hA hδA hh α γ₀ hα hγ₀ hA1 hA2 hA3 hd1 hd2 hd3 hland hhs hC1 hC2 d₀ hd₀
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hj : j ≤ S.k := hjn.trans hnk
  have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  set hr := sp S.L S.k j / sp S.L S.k n with hrdef
  have hr0 : 0 < hr := div_pos hspj hspn
  have hr1 : hr ≤ 1 := (div_le_one hspn).2 (Lattices.SeqDom.sp_mono S hjn)
  have hδP := P₀.δ_pos
  -- the constants
  have hm0 := le_max_left (max (1 / c₀N) (1 / c₀B)) (max (K₀N / (Cdε / 4))
    (max (Pn * (K₀B + K₀N) / c₂₀) (C₂₀ * K₀N)))
  have hm0' := le_max_right (max (1 / c₀N) (1 / c₀B)) (max (K₀N / (Cdε / 4))
    (max (Pn * (K₀B + K₀N) / c₂₀) (C₂₀ * K₀N)))
  have hm1 := le_max_left (1 / c₀N) (1 / c₀B)
  have hm2 := le_max_right (1 / c₀N) (1 / c₀B)
  have hm3 := le_max_left (K₀N / (Cdε / 4)) (max (Pn * (K₀B + K₀N) / c₂₀) (C₂₀ * K₀N))
  have hm4 := le_max_right (K₀N / (Cdε / 4)) (max (Pn * (K₀B + K₀N) / c₂₀) (C₂₀ * K₀N))
  have hm5 := le_max_left (Pn * (K₀B + K₀N) / c₂₀) (C₂₀ * K₀N)
  have hm6 := le_max_right (Pn * (K₀B + K₀N) / c₂₀) (C₂₀ * K₀N)
  have hαγ : 0 < α + γ₀ := by positivity
  have hsmall : ∀ {c'' : ℝ}, 0 < c'' → 1 / c'' ≤ Cn → α + γ₀ ≤ c'' := fun {c''} hc h1 => by
    have h3 : 1 / c'' * (α + γ₀) ≤ 1 := (mul_le_mul_of_nonneg_right h1 hαγ.le).trans hC1
    rw [one_div_mul_eq_div, div_le_one hc] at h3
    exact h3
  have hcN : α + γ₀ ≤ c₀N := hsmall hc₀N (by rw [hCndef]; linarith only [hm0, hm1])
  have hcB : α + γ₀ ≤ c₀B := hsmall hc₀B (by rw [hCndef]; linarith only [hm0, hm2])
  -- the setting
  have hSh : hS S = hS R₀ := by change (S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
  have e_R₂ : Q.P.R₂ = P₀.R₂ := hSame.2.2.1
  have e_Cd : Q.P.C_d = P₀.C_d := hSame.2.2.2.2.2.2.1
  have e_Cd' : Q.P.C_d' = P₀.C_d' := hSame.2.2.2.2.2.2.2.1
  have e_aV1' : Q.P.aV1' = P₀.aV1' := hSame.2.2.2.2.2.2.2.2.2.1
  have hP₀' := hP₀
  obtain ⟨-, -, hR₂, -, -, -, -⟩ := hP₀'
  have hR₂2 : 2 ≤ Q.P.R₂ := by
    rw [e_R₂]; exact le_trans (by norm_num) (le_trans (Nat.le_add_left 6 _) hR₂)
  obtain ⟨-, -, -, -, -, hmT, -⟩ := near_setting_facts R₀ P₀ hP₀ S Q hSL hSame hϱ hM hn k hj
  have hCdQ : Q.P.C_d * cubeEps S Q = Cdε := by rw [hCdεd]; unfold cubeEps; rw [e_Cd, e_aV1', e_Cd']
  have h0j := cube0_isCubeUnion_lower S hn k hj1 (by omega)
  have h4j := cube4_isCubeUnion_lower S hn k hj1 (by omega)
  obtain ⟨hcol0, hRM0, -, -, -, hmT0, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj h0j
  obtain ⟨hcol4, hRM4, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj h4j
  -- the data of `□₀`
  obtain ⟨hd0, hBl, hBn, hδl, hδn⟩ := hSZ S Q hSh hR₂2 hM hϱ hmT n hn k j hj hjn h A δA hA hδA hh hγ₀ hα le_rfl
    hcN hA1 hA2 hA3 hd1 hd2 hd3 hland
  -- the data of `□^{∼4}`
  have hsub := cube4_sub_cube0 S hnk k
  have hb04 : ∀ (F : Form1 N (SequenceAverages.N0 S)), sp S.L S.k n * sup1On S (cube0 S n k) F ≤ α →
      ∀ μ x, x ∈ bondsOf (fineSet S (cube4 S n k)) μ → sp S.L S.k j * ‖F μ x‖ ≤ hr * α := fun F hF μ x hx => by
    have h1 : ‖F μ x‖ ≤ sup1On S (cube0 S n k) F :=
      le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S (cube0 S n k)) q.1)
        (f := fun q => ‖F q.1 q.2‖) (a := (μ, x)) ⟨hsub hx.1, hsub hx.2⟩
    have h2 : sp S.L S.k n * ‖F μ x‖ ≤ α := (mul_le_mul_of_nonneg_left h1 hspn.le).trans hF
    rw [hrdef, div_mul_eq_mul_div, le_div_iff₀ hspn]
    nlinarith only [h2, hspj]
  have hhb : ∀ μ x, x ∈ bondsOf (fineSet S (cube4 S n k)) μ → sp S.L S.k j * ‖h μ x‖ ≤ hr * γ₀ := fun μ x hx => by
    have h1 : ‖h μ x‖ ≤ sup1On S (cube4 S n k) h :=
      le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S (cube4 S n k)) q.1)
        (f := fun q => ‖h q.1 q.2‖) (a := (μ, x)) hx
    have h2 : sp S.L S.k n * ‖h μ x‖ ≤ γ₀ := by
      have := mul_le_mul_of_nonneg_left h1 hspn.le
      have h3 : sp S.L S.k n * sup1On S (cube4 S n k) h ≤ sp S.L S.k (n + 1) * sup1On S (cube4 S n k) h :=
        mul_le_mul_of_nonneg_right (Lattices.SeqDom.sp_mono S (Nat.le_succ n)) (supOn_nonneg fun _ => norm_nonneg _)
      linarith only [this, h3, hhs]
    rw [hrdef, div_mul_eq_mul_div, le_div_iff₀ hspn]
    nlinarith only [h2, hspj]
  have hcB' : hr * α + hr * γ₀ ≤ c₀B := by nlinarith only [hcB, hr0, hr1, hαγ]
  obtain ⟨hd4, -, hn4, -, -⟩ := hBS S Q hSL hSame hϱ hM hj1 hj h4j h A δA hA hδA hh (by positivity)
    (by positivity : 0 < hr * α) le_rfl hcB' (hb04 A hA1) (hb04 δA hd1) hhb
  -- the norm of `B` near `X`
  have hσB := sigma_cube0_le Q hM hn k hj1 hjn hX3 hδM (boxB Q (cube0 S n k) j hj h A) (boxB Q (cube4 S n k) j hj h A)
    (fun cb hq hr₀ hr₄ => (boxB_agree Q (cube0 S n k) (cube4 S n k) hj h A δA hcol0 hRM0 hcol4 hRM4 hd0 hd4 cb.val
      cb.2 hq hr₀ hr₄).1)
  set B := projL hG (boxB Q (cube0 S n k) j hj h A) with hBdef
  set δB := projL hG (fderiv ℂ (boxB Q (cube0 S n k) j hj h) A δA) with hδBdef
  have hXp : actSet S j z ⊆ zPlus S (actSet S j z) j := fun x hx => ⟨x, hx, by rw [dist_self]; positivity⟩
  have hres : ‖restrictBonds (nearBonds (zoneT S Q (cube0 S n k) j hj) (actSet S j z)
      (gridSide S (S.L ^ S.mM) n / 2)) B‖ ≤
      c₂₀ * min α₀ α₁ := by
    have h1 := norm_restrictBonds_mono B (nearBonds_mono (zoneT S Q (cube0 S n k) j hj) hXp
      (gridSide S (S.L ^ S.mM) n / 2))
    have h2 : ‖restrictBonds (nearBonds (zoneT S Q (cube0 S n k) j hj) (zPlus S (actSet S j z) j)
        (gridSide S (S.L ^ S.mM) n / 2)) B‖ ≤ nearSigma Q (cube0 S n k) hj (actSet S j z) n P₀.δ B := by
      unfold nearSigma
      have := mul_nonneg (Real.exp_pos (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) n / 2 / sp S.L S.k j))).le
        (norm_nonneg B)
      linarith only [this]
    have h3 : Pn * ‖boxB Q (cube4 S n k) j hj h A‖ + hr * (Pn * ‖boxB Q (cube0 S n k) j hj h A‖) ≤
        hr * (Pn * (K₀B + K₀N)) * (α + γ₀) := by
      have a1 : Pn * ‖boxB Q (cube4 S n k) j hj h A‖ ≤ Pn * (K₀B * (hr * α + hr * γ₀)) :=
        mul_le_mul_of_nonneg_left hn4 hPn
      have a2 : hr * (Pn * ‖boxB Q (cube0 S n k) j hj h A‖) ≤ hr * (Pn * (K₀N * (α + γ₀))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBn hPn) hr0.le
      have e : Pn * (K₀B * (hr * α + hr * γ₀)) + hr * (Pn * (K₀N * (α + γ₀))) =
          hr * (Pn * (K₀B + K₀N)) * (α + γ₀) := by ring
      linarith only [a1, a2, e]
    have h4 : hr * (Pn * (K₀B + K₀N)) * (α + γ₀) ≤ c₂₀ * min α₀ α₁ := by
      have b1 : Pn * (K₀B + K₀N) / c₂₀ ≤ Cn := by rw [hCndef]; linarith only [hm0', hm4, hm5]
      have b2 : Pn * (K₀B + K₀N) / c₂₀ * (hr * (α + γ₀)) ≤ min α₀ α₁ := by
        have := mul_le_mul_of_nonneg_right b1 (by positivity : (0 : ℝ) ≤ hr * (α + γ₀))
        nlinarith only [this, hC2]
      rw [div_mul_eq_mul_div, div_le_iff₀ hc₂₀] at b2
      nlinarith only [b2]
    linarith only [h1, h2, hσB, h3, h4]
  have hBr : ‖B‖ ≤ Q.P.C_d * cubeEps S Q / 4 := by
    rw [hCdQ]
    have e : ‖B‖ = ‖boxB Q (cube0 S n k) j hj h A‖ := norm_projL_of_mem hG hBl
    rw [e]
    have b1 : K₀N / (Cdε / 4) ≤ Cn := by rw [hCndef]; linarith only [hm0', hm3]
    have b2 : K₀N / (Cdε / 4) * (α + γ₀) ≤ 1 := (mul_le_mul_of_nonneg_right b1 hαγ.le).trans hC1
    rw [div_mul_eq_mul_div, div_le_one (by positivity)] at b2
    exact hBn.trans (by linarith only [b2])
  -- `X` lies at the depth `½Ma_n` in `□₀`
  have hs := gridSide_pos S S.mM n
  have hfar0 : ∀ z' ∈ actSet S j z, ∀ w ∉ cube0 S n k, gridSide S (S.L ^ S.mM) n / 2 ≤ dist z' w := fun z' hz' w hw => by
    have hball := near_ball_cube4 S hn k (hX3 hz') (p := z') (r := gridSide S (S.L ^ S.mM) n / 2)
      (by rw [dist_self]; linarith only [hs])
    by_contra hlt
    push Not at hlt
    exact hw (hsub (hball w (by rw [dist_comm]; exact hlt.le)))
  obtain ⟨hhol, -, -, -, hlast⟩ := hBF S Q hSL hSame hϱ hM hβd hnk hj1 hjn h0j c' z hfar0 hα₀ hα₁ hα₀a hα₁a
  obtain ⟨hhol2, hder⟩ := hlast hMc
  have hCdQ0 : 0 < Q.P.C_d * cubeEps S Q := by rw [hCdQ]; exact hCdε
  refine ⟨(hhol2 B (by nlinarith only [hres, hc₂₀, hmn0]) (by linarith only [hBr, hCdQ0])).1, ?_⟩
  have hE : 0 ≤ (1600 * (c₁₅ * min α₀ α₁) ^ 2) := by positivity
  -- the derivative of the order `1`
  have h1 := hder 1 le_rfl (by norm_num) B hres hBr (fun _ => δB) 0
  rw [iteratedFDeriv_one_apply, pow_one, Fin.prod_univ_one] at h1
  have hδr : ‖δB‖ ≤ K₀N * α := by
    have e : ‖δB‖ = ‖fderiv ℂ (boxB Q (cube0 S n k) j hj h) A δA‖ := norm_projL_of_mem hG hδl
    rw [e]; exact hδn
  have hCK : C₂₀ * K₀N ≤ Cn := by rw [hCndef]; linarith only [hm0', hm4, hm6]
  have hfin : ∀ D : ℝ, 0 ≤ D → C₂₀ / min α₀ α₁ * (1600 * (c₁₅ * min α₀ α₁) ^ 2) * D * (K₀N * α) ≤
      Cn / min α₀ α₁ * (1600 * (c₁₅ * min α₀ α₁) ^ 2) * α * D := fun D hD => by
    have hX0 : 0 ≤ 1600 * (c₁₅ * min α₀ α₁) ^ 2 * α * D / min α₀ α₁ := by positivity
    have e1 : C₂₀ / min α₀ α₁ * (1600 * (c₁₅ * min α₀ α₁) ^ 2) * D * (K₀N * α) =
        (C₂₀ * K₀N) * (1600 * (c₁₅ * min α₀ α₁) ^ 2 * α * D / min α₀ α₁) := by ring
    have e2 : Cn / min α₀ α₁ * (1600 * (c₁₅ * min α₀ α₁) ^ 2) * α * D =
        Cn * (1600 * (c₁₅ * min α₀ α₁) ^ 2 * α * D / min α₀ α₁) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hCK hX0
  by_cases hδ0 : δB = 0
  · rw [hδ0, map_zero, norm_zero]
    have := Real.exp_pos (-(P₀.δ / 2) * max 0 (d₀ / sp S.L S.k j - 3 / 2))
    positivity
  -- the distance of the support
  have hsp : sp S.L S.k j = (S.L : ℝ) ^ j * eta S.L S.k := rfl
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (by exact_mod_cast S.Lpos) j
  have hD : max 0 (d₀ / sp S.L S.k j - 3 / 2) ≤ supportDist (zoneT S Q (cube0 S n k) j hj) (actSet S j z) j δB := by
    refine max_le (supportDist_nonneg _ _ _ _) ?_
    obtain ⟨cb₀, hcb₀⟩ : ∃ cb, δB cb ≠ 0 := by
      by_contra hc; push Not at hc; exact hδ0 (funext hc)
    have hz0 : S.ef z ∈ (zoneT S Q (cube0 S n k) j hj).TL 0 := Lattices.SeqDom.ef_mem_TL0 S z
    refine le_csInf ⟨_, ⟨(crd (zoneT S Q (cube0 S n k) j hj) 0 (S.ef z), cb₀), ⟨?_, hcb₀⟩, rfl⟩⟩ ?_
    · show (zoneT S Q (cube0 S n k) j hj).ef (crd (zoneT S Q (cube0 S n k) j hj) 0 (S.ef z)) ∈ actSet S j z
      rw [LayerBump.ef_crd0 (zoneT S Q (cube0 S n k) j hj) hz0]
      intro μ
      rw [sub_self, Pi.zero_apply, norm_zero]
      have := a0_pos S
      have : (0 : ℝ) ≤ (S.L : ℝ) ^ j := by positivity
      positivity
    rintro _ ⟨⟨x, cb⟩, ⟨hx, hcb⟩, rfl⟩
    have hne : fderiv ℂ (boxB Q (cube0 S n k) j hj h) A δA cb ≠ 0 := fun h0 => hcb (by
      rw [hδBdef]; show lieCProj hG (fderiv ℂ (boxB Q (cube0 S n k) j hj h) A δA cb) = 0; rw [h0, map_zero])
    have hfar := boxB_deriv_far Q (cube0 S n k) hj hmT0 h A δA hd₀ cb hne _ hx
    have hdist := WalkFamilies.dist_ef_le_dinf (S := zoneT S Q (cube0 S n k) j hj) x (LayerBump.initialFine _ cb)
    rw [LayerBump.ef_initialFine, dist_comm] at hdist
    have hd' : d₀ - 3 / 2 * sp S.L S.k j ≤ (Blocks.dinf x (LayerBump.initialFine _ cb) : ℝ) * eta S.L S.k :=
      hfar.trans_eq hdist
    show d₀ / sp S.L S.k j - 3 / 2 ≤ (Blocks.dinf x (LayerBump.initialFine _ cb) : ℝ) / (S.L : ℝ) ^ j
    rw [show d₀ / sp S.L S.k j - 3 / 2 = (d₀ - 3 / 2 * sp S.L S.k j) / sp S.L S.k j by field_simp,
      div_le_div_iff₀ hspj hLj]
    have h2 := mul_le_mul_of_nonneg_right hd' hLj.le
    have e : (Blocks.dinf x (LayerBump.initialFine _ cb) : ℝ) * eta S.L S.k * (S.L : ℝ) ^ j =
        (Blocks.dinf x (LayerBump.initialFine _ cb) : ℝ) * sp S.L S.k j := by rw [hsp]; ring
    linarith only [h2, e]
  have hexp : Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q (cube0 S n k) j hj) (actSet S j z) j δB) ≤
      Real.exp (-(P₀.δ / 2) * max 0 (d₀ / sp S.L S.k j - 3 / 2)) :=
    Real.exp_le_exp.2 (by nlinarith only [hD, hδP])
  calc ‖fderiv ℂ (fun B => actionW (hBase S.L j z) (zoneE c' (dataL hG _ B))) B δB‖
      ≤ C₂₀ / min α₀ α₁ * (1600 * (c₁₅ * min α₀ α₁) ^ 2) *
          Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q (cube0 S n k) j hj) (actSet S j z) j δB) * ‖δB‖ := h1
    _ ≤ C₂₀ / min α₀ α₁ * (1600 * (c₁₅ * min α₀ α₁) ^ 2) *
          Real.exp (-(P₀.δ / 2) * max 0 (d₀ / sp S.L S.k j - 3 / 2)) * (K₀N * α) := by
        gcongr
    _ ≤ _ := hfin _ (Real.exp_pos _).le

end RetainedSmallField
end CoreLean

end
