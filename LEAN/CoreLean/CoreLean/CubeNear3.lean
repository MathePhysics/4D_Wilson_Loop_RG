module

public import CoreLean.BoxTerms9
public import CoreLean.BoxTermsAct3
public import CoreLean.CubeTerms5
public import CoreLean.CubeNear2

@[expose] public section

/-! # `lem:cube-terms`(iii): the difference of the term of a box and the term of the near function

BALABAN_CORE.tex (`959793639893`), `lem:cube-terms`(iii): "`|𝖼^Z_𝖥 − 𝗇_𝖥| ⩽ C_ct(1 + C₂₀/𝗆)²S_𝖥ηe^{−δ₆Ma_m/(4a_j)}`",
with the proof: "On `□^{∼3}` the function `ζ̃_□` equals `1` (Lemma `lem:cube-field`), so that `𝐀'_t = 𝐀_t` on the bonds
of `Z` and `B^Z(𝐀'_t) = B^Z(𝐀_t)`. Lemma `lem:box-terms`(iii), with `𝐀 = 𝐀_t` and `δ𝐀` on the bonds of `□₀` and
`α'₂ = α₂`, gives the second bound of `eq:cube-near-term` and the holomorphy of `𝖥̃^{□₀}` near `B(𝐀_t)`."

* `boxInt_intervalIntegrable`: the integrand of `boxInt` is integrable on `[0, 1]` where `boxInt_differentiableAt`
  applies (it is continuous, `integrand_analyticAt`).
* `boxInt_congr_field`: `boxInt` depends on `𝐀'` at the bonds of `Z` only (`boxB_congr_bonds`, and
  `fderiv_comp_add_right` for the derivative).
* `cubeAp_eq_outer`: `𝐀' = Ad_Θ(ζ̃_□𝓗)` at the bonds of `□^{∼3}` (`outerZeta_one`).
* `cube_near_diff` (for a term), `cube_near_diff_action` (for an action term): the second bound, from
  `box_terms_iii`, `box_terms_iii_action` along `t𝐀₁`, in the form `C_d(1 + C₂₀/𝗆)²S_𝖥αe^{−(δ/2)Ma_m/(8a_j)}` with the
  number `α` of the bounds `eq:near-field` (`α = C_cuη` in the assembly) and the rate of `box_terms_iii`. -/

open Set Metric Filter Topology
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes
  WalkLocal SequenceIndex RetainedGauge BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The integrand of `boxInt` is integrable** where `B^Z` and `𝖥` are analytic along the segment. -/
theorem boxInt_intervalIntegrable {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S)
    (Z : Set (Tor (ellT S.L S.mT))) {j : ℕ} (hj : j ≤ S.k)
    (F : (LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG) → ℂ) (h₀ A₀ δA₀ : Form1 N (SequenceAverages.N0 S))
    (hΦ : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
      boxB Q Z j hj p.1 p.2) (h₀, (t : ℂ) • A₀))
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ F (projL hG (boxB Q Z j hj h₀ ((t : ℂ) • A₀)))) :
    IntervalIntegrable (fun t : ℝ => fderiv ℂ F (projL hG (boxB Q Z j hj h₀ ((t : ℂ) • A₀)))
      (projL hG (fderiv ℂ (boxB Q Z j hj h₀) ((t : ℂ) • A₀) δA₀))) MeasureTheory.volume 0 1 := by
  refine ContinuousOn.intervalIntegrable fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  have hA := integrand_analyticAt (fun p => boxB Q Z j hj p.1 p.2) (projL hG) F h₀ A₀ δA₀ (t : ℂ) (hΦ t ht) (hF t ht)
  have hc : ContinuousAt (fun s : ℝ => ((s : ℂ), (h₀, A₀, δA₀))) t :=
    (Complex.continuous_ofReal.prodMk continuous_const).continuousAt
  exact (ContinuousAt.comp (x := t) (f := fun s : ℝ => ((s : ℂ), (h₀, A₀, δA₀))) hA.continuousAt hc).continuousWithinAt

/-- **`boxInt` depends on `𝐀'` at the bonds of `Z` only.** -/
theorem boxInt_congr_field {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT)))
    {j : ℕ} (hj : j ≤ S.k) (F : (LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG) → ℂ)
    (h Ap Ap' δA : Form1 N (SequenceAverages.N0 S))
    (hAA : ∀ μ x, x ∈ bondsOf (fineSet S Z) μ → Ap μ x = Ap' μ x) :
    boxInt Q Z hj F h Ap δA = boxInt Q Z hj F h Ap' δA := by
  unfold boxInt
  refine intervalIntegral.integral_congr fun t _ => ?_
  set D : Form1 N (SequenceAverages.N0 S) := (t : ℂ) • Ap' - (t : ℂ) • Ap with hD
  have hD0 : ∀ μ x, x ∈ bondsOf (fineSet S Z) μ → D μ x = 0 := fun μ x hx => by
    show (t : ℂ) • Ap' μ x - (t : ℂ) • Ap μ x = 0
    rw [hAA μ x hx, sub_self]
  have hshift : (fun A => boxB Q Z j hj h (A + D)) = boxB Q Z j hj h := by
    funext A
    refine boxB_congr_bonds Q Z hj h _ _ fun μ x hx => ?_
    show A μ x + D μ x = A μ x
    rw [hD0 μ x hx, add_zero]
  have hsum : (t : ℂ) • Ap + D = (t : ℂ) • Ap' := by rw [hD]; abel
  have hB : boxB Q Z j hj h ((t : ℂ) • Ap) = boxB Q Z j hj h ((t : ℂ) • Ap') := by
    rw [← hsum]; exact (congrFun hshift _).symm
  have hdB : fderiv ℂ (boxB Q Z j hj h) ((t : ℂ) • Ap) = fderiv ℂ (boxB Q Z j hj h) ((t : ℂ) • Ap') := by
    rw [← hsum, ← fderiv_comp_add_right, hshift]
  rw [hB, hdB]

omit [NeZero N] in
/-- **`𝐀' = Ad_Θ(ζ̃_□𝓗)` at the bonds of `□^{∼3}`.** -/
theorem cubeAp_eq_outer (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n))
    (Θ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (H : Form1 N (SequenceAverages.N0 S))
    (h34 : cube3 S n k ⊆ cube4 S n k) :
    ∀ μ x, x ∈ bondsOf (fineSet S (cube3 S n k)) μ → cubeAp S n k Θ H μ x = cubeFieldA S Θ (outerZeta S n k) H μ x := by
  classical
  intro μ x hx
  have hx4 : x ∈ bondsOf (fineSet S (cube4 S n k)) μ := ⟨h34 hx.1, h34 hx.2⟩
  show (if x ∈ bondsOf (fineSet S (cube4 S n k)) μ then Ad (Θ x) (H μ x) else 0) =
    Ad (Θ x) (((outerZeta S n k x : ℝ) : ℂ) • H μ x)
  simp only [hx4, ↓reduceIte]
  rw [outerZeta_one S hn k hx.1, Complex.ofReal_one, one_smul]

/-- **`lem:cube-terms`(iii): the second bound of `eq:cube-near-term`, for a term** (see the module documentation). -/
theorem cube_near_diff (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (β : ℝ) :
    ∃ a Cd CM C₂₀ : ℝ, 0 < a ∧ 0 < Cd ∧ 0 < CM ∧ 0 < C₂₀ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ n) {m : ℕ}
      (hjm : j ≤ m) (hmn : m ≤ n) {Z : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) m) Z → Z ⊆ cube3 S n k →
    ∀ (c : ZoneChart S Q Z j (hjn.trans (Nat.le_of_succ_le hn)))
      (c' : ZoneChart S Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)))
      {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
      (∀ z ∈ X, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) m / 2 ≤ dist z w) →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : OldFamily (S := S) Q j α₀ α₁ E₀ κ), ∀ z ∈ S.TL j ∩ X,
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ →
      1 ≤ P₀.δ / 4 * (S.L : ℝ) ^ S.mM →
    ∀ (h Ap A₁ δA : Form1 N (SequenceAverages.N0 S)), (∀ μ x, x ∈ bondsOf (fineSet S Z) μ → Ap μ x = A₁ μ x) →
      (∀ μ x, A₁ μ x ∈ G.lieC) → (∀ μ x, δA μ x ∈ G.lieC) → (∀ μ x, h μ x ∈ G.lieC) →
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
      Cd * (α + γ₀) ≤ 1 → Cd * (sp S.L S.k j / sp S.L S.k n) * (α + γ₀) ≤ min α₀ α₁ →
      ‖boxInt Q Z (hjn.trans (Nat.le_of_succ_le hn)) (nearTerm c T.E X z) h Ap δA -
          boxInt Q (cube0 S n k) (hjn.trans (Nat.le_of_succ_le hn)) (nearTerm c' T.E X z) h A₁ δA‖ ≤
        Cd * (1 + C₂₀ / min α₀ α₁) ^ 2 * (E₀ * Real.exp (-κ * linearSize S j X)) *
          Real.exp (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) m / (8 * sp S.L S.k j))) * α := by
  classical
  have hh₀ : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨aT, c₀T, CM, C₂₀, Ch, Cb, haT, hc₀T, hCM, hC₂₀, hCh, hCb, hBT⟩ := box_terms_iii G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c₀N, K₀N, hc₀N, hK₀N, hSZ⟩ := nearB_sizes G hG hGc (hS R₀) hh₀ β
  obtain ⟨c₀B, K₀B, hc₀B, hK₀B, hBS⟩ := boxB_sizes G hG hGc R₀ P₀ hP₀
  obtain ⟨c₁, hc₁, hJA⟩ := boxB_joint_analytic G hG hGc R₀ P₀ hP₀
  obtain ⟨c₁N, hc₁N, hJN⟩ := nearB_joint_analytic G hG hGc R₀
  obtain ⟨aF, c₂₀F, C₂₀F, cF, rF, haF, hc₂₀F, -, -, -, hBF⟩ := box_function_term G hG hGc hconn R₀ P₀ hP₀
  set Cd := 1 / c₀T + K₀N / c₀T + Ch * (1 + K₀N) + 1 / c₀N + 1 / c₀B + K₀B / c₂₀F + 1 / c₁ + 1 / c₁N + 1 +
    Cb * (1 + K₀N) ^ 2 with hCddef
  have t1 : 0 ≤ 1 / c₀T := by positivity
  have t2 : 0 ≤ K₀N / c₀T := by positivity
  have t3 : 0 ≤ Ch * (1 + K₀N) := by positivity
  have t4 : 0 ≤ 1 / c₀N := by positivity
  have t5 : 0 ≤ 1 / c₀B := by positivity
  have t6 : 0 ≤ K₀B / c₂₀F := by positivity
  have t7 : 0 ≤ 1 / c₁ := by positivity
  have t8 : 0 ≤ 1 / c₁N := by positivity
  have t10 : 0 ≤ Cb * (1 + K₀N) ^ 2 := by positivity
  have hCd1 : 1 ≤ Cd := by rw [hCddef]; linarith only [t1, t2, t3, t4, t5, t6, t7, t8, t10]
  refine ⟨min aT aF, Cd, CM, C₂₀, lt_min haT haF, by linarith only [hCd1], hCM, hC₂₀, ?_⟩
  intro S Q hSL hSame hϱ hM hβd n hn k j hj1 hjn m hjm hmn Z hZm hZ3 c c' X hXl hfarX α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a
    T z hz hMc hδM h Ap A₁ δA hAA hA hδA hh α γ₀ hα hγ₀ hA1 hA2 hA3 hd1 hd2 hd3 hland hhs hC1 hC2
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hmk : m ≤ S.k := hmn.trans hnk
  have hj : j ≤ S.k := hjn.trans hnk
  have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  set hr := sp S.L S.k j / sp S.L S.k n with hrdef
  have hr0 : 0 < hr := div_pos hspj hspn
  have hr1 : hr ≤ 1 := (div_le_one hspn).2 (Lattices.SeqDom.sp_mono S hjn)
  have hαγ : 0 < α + γ₀ := by positivity
  -- the conditions on `α + γ₀`
  have hsmall : ∀ {x : ℝ}, 0 ≤ x → x ≤ Cd → x * (α + γ₀) ≤ 1 := fun {x} hx h1 =>
    (mul_le_mul_of_nonneg_right h1 hαγ.le).trans hC1
  have hsmallh : ∀ {x : ℝ}, 0 ≤ x → x ≤ Cd → x * (hr * (α + γ₀)) ≤ min α₀ α₁ := fun {x} hx h1 => by
    have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ hr * (α + γ₀))
    nlinarith only [this, hC2]
  have hdivle : ∀ {c'' : ℝ}, 0 < c'' → 1 / c'' ≤ Cd → α + γ₀ ≤ c'' := fun {c''} hc h1 => by
    have h3 := hsmall (by positivity) h1
    rw [one_div_mul_eq_div, div_le_one hc] at h3
    exact h3
  have hu1 : α + γ₀ ≤ 1 := by have := hsmall zero_le_one hCd1; linarith only [this]
  have hcT : α + γ₀ ≤ c₀T := hdivle hc₀T (by rw [hCddef]; linarith only [t2, t3, t4, t5, t6, t7, t8, t10])
  have hcN : α + γ₀ ≤ c₀N := hdivle hc₀N (by rw [hCddef]; linarith only [t1, t2, t3, t5, t6, t7, t8, t10])
  have hcB : α + γ₀ ≤ c₀B := hdivle hc₀B (by rw [hCddef]; linarith only [t1, t2, t3, t4, t6, t7, t8, t10])
  have hc1 : α + γ₀ ≤ c₁ := hdivle hc₁ (by rw [hCddef]; linarith only [t1, t2, t3, t4, t5, t6, t8, t10])
  have hc1N : α + γ₀ ≤ c₁N := hdivle hc₁N (by rw [hCddef]; linarith only [t1, t2, t3, t4, t5, t6, t7, t10])
  have hρc : K₀N * (α + γ₀) ≤ c₀T := by
    have h3 := hsmall t2 (by rw [hCddef]; linarith only [t1, t3, t4, t5, t6, t7, t8, t10])
    rw [div_mul_eq_mul_div, div_le_one hc₀T] at h3
    exact h3
  have hChc : Ch * (hr * α + hr * γ₀ + hr * (K₀N * (α + γ₀))) ≤ min α₀ α₁ := by
    have h3 := hsmallh t3 (by rw [hCddef]; linarith only [t1, t2, t4, t5, t6, t7, t8, t10])
    have e : Ch * (hr * α + hr * γ₀ + hr * (K₀N * (α + γ₀))) = Ch * (1 + K₀N) * (hr * (α + γ₀)) := by ring
    rw [e]; exact h3
  have hKBc : K₀B * (hr * α + hr * γ₀) ≤ c₂₀F * min α₀ α₁ := by
    have h3 := hsmallh t6 (by rw [hCddef]; linarith only [t1, t2, t3, t4, t5, t7, t8, t10])
    rw [div_mul_eq_mul_div, div_le_iff₀ hc₂₀F] at h3
    have e : K₀B * (hr * α + hr * γ₀) = K₀B * (hr * (α + γ₀)) := by ring
    rw [e]; linarith only [h3]
  have hCbc : Cb * (1 + K₀N) ^ 2 ≤ Cd := by rw [hCddef]; linarith only [t1, t2, t3, t4, t5, t6, t7, t8]
  -- the setting
  have hSh : hS S = hS R₀ := by change (S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
  have e_R₂ : Q.P.R₂ = P₀.R₂ := hSame.2.2.1
  have hP₀' := hP₀
  obtain ⟨-, -, hR₂, -, -, -, -⟩ := hP₀'
  have hR₂2 : 2 ≤ Q.P.R₂ := by
    rw [e_R₂]; exact le_trans (by norm_num) (le_trans (Nat.le_add_left 6 _) hR₂)
  obtain ⟨-, -, -, -, -, hmT, -⟩ := near_setting_facts R₀ P₀ hP₀ S Q hSL hSame hϱ hM hn k hj
  have hZj : IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z :=
    isCubeUnion_lower S (n := m) hmk (by omega) hZm
  have hs := gridSide_pos S S.mM n
  have hZ4 : Z ⊆ cube4 S n k := fun x hx =>
    near_ball_cube4 S hn k (hZ3 hx) (p := x) (r := 0) (by rw [dist_self]; linarith only [hs]) x
      (by rw [dist_self])
  have hsub := cube4_sub_cube0 S hnk k
  obtain ⟨hhol, -⟩ := hBF S Q hSL hSame hϱ hM hβd hmk hj1 hjm hZj c hXl hfarX hα₀ hα₁
    (hα₀a.trans (min_le_right _ _)) (hα₁a.trans (min_le_right _ _)) T z hz
  have hE : 0 ≤ E₀ * Real.exp (-κ * linearSize S j X) :=
    (norm_nonneg _).trans (hhol 0 (by rw [norm_zero]; positivity)).2
  -- bounds at the bonds of `□^{∼4}` in the unit `a_j`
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
  have hZb : ∀ μ x, x ∈ bondsOf (fineSet S Z) μ → x ∈ bondsOf (fineSet S (cube4 S n k)) μ :=
    fun μ x hx => ⟨hZ4 hx.1, hZ4 hx.2⟩
  have hcB' : hr * α + hr * γ₀ ≤ c₀B := by nlinarith only [hcB, hr0, hr1, hαγ]
  have hc1' : hr * α + hr * γ₀ ≤ c₁ := by nlinarith only [hc1, hr0, hr1, hαγ]
  have hcT' : hr * α + hr * γ₀ ≤ c₀T := by nlinarith only [hcT, hr0, hr1, hαγ]
  -- the integrands along `t𝐀₁`
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
        boxB Q Z j hj p.1 p.2) (h, (t : ℂ) • A₁) ∧
      AnalyticAt ℂ (nearTerm c T.E X z) (projL hG (boxB Q Z j hj h ((t : ℂ) • A₁))) ∧
      AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
        boxB Q (cube0 S n k) j hj p.1 p.2) (h, (t : ℂ) • A₁) ∧
      AnalyticAt ℂ (nearTerm c' T.E X z) (projL hG (boxB Q (cube0 S n k) j hj h ((t : ℂ) • A₁))) ∧
      ‖fderiv ℂ (nearTerm c T.E X z) (projL hG (boxB Q Z j hj h ((t : ℂ) • A₁)))
          (projL hG (fderiv ℂ (boxB Q Z j hj h) ((t : ℂ) • A₁) δA)) -
        fderiv ℂ (nearTerm c' T.E X z) (projL hG (boxB Q (cube0 S n k) j hj h ((t : ℂ) • A₁)))
          (projL hG (fderiv ℂ (boxB Q (cube0 S n k) j hj h) ((t : ℂ) • A₁) δA))‖ ≤
        Cb * (1 + C₂₀ / min α₀ α₁) ^ 2 * (E₀ * Real.exp (-κ * linearSize S j X)) *
          Real.exp (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) m / (8 * sp S.L S.k j))) *
          (hr * α + hr * (K₀N * α) + (hr * α + hr * γ₀ + hr * (K₀N * (α + γ₀))) * (K₀N * α)) := fun t ht => by
    obtain ⟨f1, f2, f3, fl⟩ := scaled_field S hG (cube0 S n k) n β A₁ hα.le hA1 hA2 hA3 hA ht.1 ht.2
    have hA4 := hb04 _ f1
    have hδ4 := hb04 _ hd1
    obtain ⟨hd0, -, hn0, -, hδn0⟩ := hSZ S Q hSh hR₂2 hM hϱ hmT n hn k j hj hjn h ((t : ℂ) • A₁) δA fl hδA hh hγ₀
      hα le_rfl hcN f1 f2 f3 hd1 hd2 hd3 hland
    obtain ⟨hAn0, hdiff⟩ := hBT S Q hSL hSame hϱ hM hβd hn k hj1 hjn hjm hmn hZm hZ3 c c' hXl hfarX hα₀ hα₁
      (hα₀a.trans (min_le_left _ _)) (hα₁a.trans (min_le_left _ _)) T z hz hMc hδM h ((t : ℂ) • A₁) δA fl hδA hh
      (by positivity : (0 : ℝ) ≤ hr * γ₀) (by positivity : (0 : ℝ) < hr * α) le_rfl hcT'
      (by positivity : (0 : ℝ) ≤ K₀N * (α + γ₀)) hρc hA4 hδ4 hhb hd0 hn0 hδn0 hChc
    obtain ⟨-, hlZ, hnZ, -, -⟩ := hBS S Q hSL hSame hϱ hM hj1 hj hZj h ((t : ℂ) • A₁) δA fl hδA hh
      (by positivity) (by positivity : (0 : ℝ) < hr * α) le_rfl hcB' (fun μ x hx => hA4 μ x (hZb μ x hx))
      (fun μ x hx => hδ4 μ x (hZb μ x hx)) (fun μ x hx => hhb μ x (hZb μ x hx))
    refine ⟨hJA S Q hSL hSame hϱ hM hj1 hj hZj h _ fl hh (by positivity : (0 : ℝ) < hr * α) (by positivity) hc1'
      (fun μ x hx => hA4 μ x (hZb μ x hx)) (fun μ x hx => hhb μ x (hZb μ x hx)), (hhol _ ?_).1,
      hJN S Q hSL hR₂2 hM hϱ hmT n hn k j hj hjn h _ fl hh hα hγ₀ hc1N hland f1, hAn0, hdiff⟩
    rw [norm_projL_of_mem hG hlZ]
    have := hnZ.trans hKBc
    have h2 : c₂₀F * min α₀ α₁ < 2 * c₂₀F * min α₀ α₁ := by nlinarith only [hc₂₀F, hmn0]
    linarith only [this, h2]
  -- the integrals
  rw [boxInt_congr_field Q Z hj _ h Ap A₁ δA hAA]
  have i1 := boxInt_intervalIntegrable Q Z hj (nearTerm c T.E X z) h A₁ δA (fun t ht => (hpt t ht).1)
    (fun t ht => (hpt t ht).2.1)
  have i2 := boxInt_intervalIntegrable Q (cube0 S n k) hj (nearTerm c' T.E X z) h A₁ δA
    (fun t ht => (hpt t ht).2.2.1) (fun t ht => (hpt t ht).2.2.2.1)
  unfold boxInt
  rw [← intervalIntegral.integral_sub i1 i2]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := Cb * (1 + C₂₀ / min α₀ α₁) ^ 2 * (E₀ * Real.exp (-κ * linearSize S j X)) *
      Real.exp (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) m / (8 * sp S.L S.k j))) *
      (hr * α + hr * (K₀N * α) + (hr * α + hr * γ₀ + hr * (K₀N * (α + γ₀))) * (K₀N * α))) fun t ht => by
    rw [uIoc_of_le zero_le_one] at ht
    exact (hpt t ⟨ht.1.le, ht.2⟩).2.2.2.2
  rw [sub_zero, abs_one, mul_one] at hint
  refine hint.trans ?_
  -- the constants
  have hbr : hr * α + hr * (K₀N * α) + (hr * α + hr * γ₀ + hr * (K₀N * (α + γ₀))) * (K₀N * α) ≤
      (1 + K₀N) ^ 2 * α := by
    have b1 : hr * α ≤ α := mul_le_of_le_one_left hα.le hr1
    have b2 : hr * (K₀N * α) ≤ K₀N * α := mul_le_of_le_one_left (by positivity) hr1
    have b3 : hr * α + hr * γ₀ + hr * (K₀N * (α + γ₀)) ≤ 1 + K₀N := by
      have e : hr * α + hr * γ₀ + hr * (K₀N * (α + γ₀)) = hr * ((1 + K₀N) * (α + γ₀)) := by ring
      rw [e]
      have : (1 + K₀N) * (α + γ₀) ≤ 1 + K₀N := mul_le_of_le_one_right (by positivity) hu1
      nlinarith only [this, hr0, hr1, hK₀N, hαγ]
    have b4 := mul_le_mul_of_nonneg_right b3 (by positivity : (0 : ℝ) ≤ K₀N * α)
    nlinarith only [b1, b2, b4]
  have hP0 : 0 ≤ (1 + C₂₀ / min α₀ α₁) ^ 2 * (E₀ * Real.exp (-κ * linearSize S j X)) *
      Real.exp (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) m / (8 * sp S.L S.k j))) := by positivity
  calc Cb * (1 + C₂₀ / min α₀ α₁) ^ 2 * (E₀ * Real.exp (-κ * linearSize S j X)) *
        Real.exp (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) m / (8 * sp S.L S.k j))) *
        (hr * α + hr * (K₀N * α) + (hr * α + hr * γ₀ + hr * (K₀N * (α + γ₀))) * (K₀N * α))
      ≤ Cb * (1 + C₂₀ / min α₀ α₁) ^ 2 * (E₀ * Real.exp (-κ * linearSize S j X)) *
        Real.exp (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) m / (8 * sp S.L S.k j))) * ((1 + K₀N) ^ 2 * α) :=
        mul_le_mul_of_nonneg_left hbr (by positivity)
    _ = (Cb * (1 + K₀N) ^ 2) * ((1 + C₂₀ / min α₀ α₁) ^ 2 * (E₀ * Real.exp (-κ * linearSize S j X)) *
        Real.exp (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) m / (8 * sp S.L S.k j)))) * α := by ring
    _ ≤ Cd * ((1 + C₂₀ / min α₀ α₁) ^ 2 * (E₀ * Real.exp (-κ * linearSize S j X)) *
        Real.exp (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) m / (8 * sp S.L S.k j)))) * α := by gcongr
    _ = _ := by ring

/-- **`lem:cube-terms`(iii): the second bound of `eq:cube-near-term`, for an action term** (see the module documentation). -/
theorem cube_near_diff_action (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (β : ℝ) :
    ∃ a c₁₅ Cd CM C₂₀ : ℝ, 0 < a ∧ 0 < c₁₅ ∧ 0 < Cd ∧ 0 < CM ∧ 0 < C₂₀ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ n) {m : ℕ}
      (hjm : j ≤ m) (hmn : m ≤ n) {Z : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) m) Z → Z ⊆ cube3 S n k →
    ∀ (c : ZoneChart S Q Z j (hjn.trans (Nat.le_of_succ_le hn)))
      (c' : ZoneChart S Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)))
      (z : Site (SequenceAverages.N0 S)), (∀ p ∈ actSet S j z, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) m / 2 ≤ dist p w) →
    ∀ {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ →
      1 ≤ P₀.δ / 4 * (S.L : ℝ) ^ S.mM →
    ∀ (h Ap A₁ δA : Form1 N (SequenceAverages.N0 S)), (∀ μ x, x ∈ bondsOf (fineSet S Z) μ → Ap μ x = A₁ μ x) →
      (∀ μ x, A₁ μ x ∈ G.lieC) → (∀ μ x, δA μ x ∈ G.lieC) → (∀ μ x, h μ x ∈ G.lieC) →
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
      Cd * (α + γ₀) ≤ 1 → Cd * (sp S.L S.k j / sp S.L S.k n) * (α + γ₀) ≤ min α₀ α₁ →
      ‖boxInt Q Z (hjn.trans (Nat.le_of_succ_le hn)) (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B))) h Ap δA -
          boxInt Q (cube0 S n k) (hjn.trans (Nat.le_of_succ_le hn)) (fun B => actionW (hBase S.L j z) (zoneE c' (dataL hG _ B))) h A₁ δA‖ ≤
        Cd * (1 + C₂₀ / min α₀ α₁) ^ 2 * (1600 * (c₁₅ * min α₀ α₁) ^ 2) *
          Real.exp (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) m / (8 * sp S.L S.k j))) * α := by
  classical
  have hh₀ : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨aT, c₀T, CM, c₁₅, C₂₀, Ch, Cb, haT, hc₀T, hCM, hc₁₅, hC₂₀, hCh, hCb, hBT⟩ :=
    box_terms_iii_action G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c₀N, K₀N, hc₀N, hK₀N, hSZ⟩ := nearB_sizes G hG hGc (hS R₀) hh₀ β
  obtain ⟨c₀B, K₀B, hc₀B, hK₀B, hBS⟩ := boxB_sizes G hG hGc R₀ P₀ hP₀
  obtain ⟨c₁, hc₁, hJA⟩ := boxB_joint_analytic G hG hGc R₀ P₀ hP₀
  obtain ⟨c₁N, hc₁N, hJN⟩ := nearB_joint_analytic G hG hGc R₀
  obtain ⟨aF, c₁₅F, c₂₀F, C₂₀F, rF, haF, -, hc₂₀F, -, -, hBF⟩ := box_function_action G hG hGc hconn R₀ P₀ hP₀
  set Cd := 1 / c₀T + K₀N / c₀T + Ch * (1 + K₀N) + 1 / c₀N + 1 / c₀B + K₀B / c₂₀F + 1 / c₁ + 1 / c₁N + 1 +
    Cb * (1 + K₀N) ^ 2 with hCddef
  have t1 : 0 ≤ 1 / c₀T := by positivity
  have t2 : 0 ≤ K₀N / c₀T := by positivity
  have t3 : 0 ≤ Ch * (1 + K₀N) := by positivity
  have t4 : 0 ≤ 1 / c₀N := by positivity
  have t5 : 0 ≤ 1 / c₀B := by positivity
  have t6 : 0 ≤ K₀B / c₂₀F := by positivity
  have t7 : 0 ≤ 1 / c₁ := by positivity
  have t8 : 0 ≤ 1 / c₁N := by positivity
  have t10 : 0 ≤ Cb * (1 + K₀N) ^ 2 := by positivity
  have hCd1 : 1 ≤ Cd := by rw [hCddef]; linarith only [t1, t2, t3, t4, t5, t6, t7, t8, t10]
  refine ⟨min aT aF, c₁₅, Cd, CM, C₂₀, lt_min haT haF, hc₁₅, by linarith only [hCd1], hCM, hC₂₀, ?_⟩
  intro S Q hSL hSame hϱ hM hβd n hn k j hj1 hjn m hjm hmn Z hZm hZ3 c c' z hfarX α₀ α₁ hα₀ hα₁ hα₀a hα₁a
    hMc hδM h Ap A₁ δA hAA hA hδA hh α γ₀ hα hγ₀ hA1 hA2 hA3 hd1 hd2 hd3 hland hhs hC1 hC2
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hmk : m ≤ S.k := hmn.trans hnk
  have hj : j ≤ S.k := hjn.trans hnk
  have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  set hr := sp S.L S.k j / sp S.L S.k n with hrdef
  have hr0 : 0 < hr := div_pos hspj hspn
  have hr1 : hr ≤ 1 := (div_le_one hspn).2 (Lattices.SeqDom.sp_mono S hjn)
  have hαγ : 0 < α + γ₀ := by positivity
  -- the conditions on `α + γ₀`
  have hsmall : ∀ {x : ℝ}, 0 ≤ x → x ≤ Cd → x * (α + γ₀) ≤ 1 := fun {x} hx h1 =>
    (mul_le_mul_of_nonneg_right h1 hαγ.le).trans hC1
  have hsmallh : ∀ {x : ℝ}, 0 ≤ x → x ≤ Cd → x * (hr * (α + γ₀)) ≤ min α₀ α₁ := fun {x} hx h1 => by
    have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ hr * (α + γ₀))
    nlinarith only [this, hC2]
  have hdivle : ∀ {c'' : ℝ}, 0 < c'' → 1 / c'' ≤ Cd → α + γ₀ ≤ c'' := fun {c''} hc h1 => by
    have h3 := hsmall (by positivity) h1
    rw [one_div_mul_eq_div, div_le_one hc] at h3
    exact h3
  have hu1 : α + γ₀ ≤ 1 := by have := hsmall zero_le_one hCd1; linarith only [this]
  have hcT : α + γ₀ ≤ c₀T := hdivle hc₀T (by rw [hCddef]; linarith only [t2, t3, t4, t5, t6, t7, t8, t10])
  have hcN : α + γ₀ ≤ c₀N := hdivle hc₀N (by rw [hCddef]; linarith only [t1, t2, t3, t5, t6, t7, t8, t10])
  have hcB : α + γ₀ ≤ c₀B := hdivle hc₀B (by rw [hCddef]; linarith only [t1, t2, t3, t4, t6, t7, t8, t10])
  have hc1 : α + γ₀ ≤ c₁ := hdivle hc₁ (by rw [hCddef]; linarith only [t1, t2, t3, t4, t5, t6, t8, t10])
  have hc1N : α + γ₀ ≤ c₁N := hdivle hc₁N (by rw [hCddef]; linarith only [t1, t2, t3, t4, t5, t6, t7, t10])
  have hρc : K₀N * (α + γ₀) ≤ c₀T := by
    have h3 := hsmall t2 (by rw [hCddef]; linarith only [t1, t3, t4, t5, t6, t7, t8, t10])
    rw [div_mul_eq_mul_div, div_le_one hc₀T] at h3
    exact h3
  have hChc : Ch * (hr * α + hr * γ₀ + hr * (K₀N * (α + γ₀))) ≤ min α₀ α₁ := by
    have h3 := hsmallh t3 (by rw [hCddef]; linarith only [t1, t2, t4, t5, t6, t7, t8, t10])
    have e : Ch * (hr * α + hr * γ₀ + hr * (K₀N * (α + γ₀))) = Ch * (1 + K₀N) * (hr * (α + γ₀)) := by ring
    rw [e]; exact h3
  have hKBc : K₀B * (hr * α + hr * γ₀) ≤ c₂₀F * min α₀ α₁ := by
    have h3 := hsmallh t6 (by rw [hCddef]; linarith only [t1, t2, t3, t4, t5, t7, t8, t10])
    rw [div_mul_eq_mul_div, div_le_iff₀ hc₂₀F] at h3
    have e : K₀B * (hr * α + hr * γ₀) = K₀B * (hr * (α + γ₀)) := by ring
    rw [e]; linarith only [h3]
  have hCbc : Cb * (1 + K₀N) ^ 2 ≤ Cd := by rw [hCddef]; linarith only [t1, t2, t3, t4, t5, t6, t7, t8]
  -- the setting
  have hSh : hS S = hS R₀ := by change (S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
  have e_R₂ : Q.P.R₂ = P₀.R₂ := hSame.2.2.1
  have hP₀' := hP₀
  obtain ⟨-, -, hR₂, -, -, -, -⟩ := hP₀'
  have hR₂2 : 2 ≤ Q.P.R₂ := by
    rw [e_R₂]; exact le_trans (by norm_num) (le_trans (Nat.le_add_left 6 _) hR₂)
  obtain ⟨-, -, -, -, -, hmT, -⟩ := near_setting_facts R₀ P₀ hP₀ S Q hSL hSame hϱ hM hn k hj
  have hZj : IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z :=
    isCubeUnion_lower S (n := m) hmk (by omega) hZm
  have hs := gridSide_pos S S.mM n
  have hZ4 : Z ⊆ cube4 S n k := fun x hx =>
    near_ball_cube4 S hn k (hZ3 hx) (p := x) (r := 0) (by rw [dist_self]; linarith only [hs]) x
      (by rw [dist_self])
  have hsub := cube4_sub_cube0 S hnk k
  obtain ⟨hhol, -⟩ := hBF S Q hSL hSame hϱ hM hβd hmk hj1 hjm hZj c z hfarX hα₀ hα₁
    (hα₀a.trans (min_le_right _ _)) (hα₁a.trans (min_le_right _ _))
  have hE : 0 ≤ (1600 * (c₁₅ * min α₀ α₁) ^ 2) := by positivity
  -- bounds at the bonds of `□^{∼4}` in the unit `a_j`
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
  have hZb : ∀ μ x, x ∈ bondsOf (fineSet S Z) μ → x ∈ bondsOf (fineSet S (cube4 S n k)) μ :=
    fun μ x hx => ⟨hZ4 hx.1, hZ4 hx.2⟩
  have hcB' : hr * α + hr * γ₀ ≤ c₀B := by nlinarith only [hcB, hr0, hr1, hαγ]
  have hc1' : hr * α + hr * γ₀ ≤ c₁ := by nlinarith only [hc1, hr0, hr1, hαγ]
  have hcT' : hr * α + hr * γ₀ ≤ c₀T := by nlinarith only [hcT, hr0, hr1, hαγ]
  -- the integrands along `t𝐀₁`
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
        boxB Q Z j hj p.1 p.2) (h, (t : ℂ) • A₁) ∧
      AnalyticAt ℂ (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B))) (projL hG (boxB Q Z j hj h ((t : ℂ) • A₁))) ∧
      AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
        boxB Q (cube0 S n k) j hj p.1 p.2) (h, (t : ℂ) • A₁) ∧
      AnalyticAt ℂ (fun B => actionW (hBase S.L j z) (zoneE c' (dataL hG _ B))) (projL hG (boxB Q (cube0 S n k) j hj h ((t : ℂ) • A₁))) ∧
      ‖fderiv ℂ (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B))) (projL hG (boxB Q Z j hj h ((t : ℂ) • A₁)))
          (projL hG (fderiv ℂ (boxB Q Z j hj h) ((t : ℂ) • A₁) δA)) -
        fderiv ℂ (fun B => actionW (hBase S.L j z) (zoneE c' (dataL hG _ B))) (projL hG (boxB Q (cube0 S n k) j hj h ((t : ℂ) • A₁)))
          (projL hG (fderiv ℂ (boxB Q (cube0 S n k) j hj h) ((t : ℂ) • A₁) δA))‖ ≤
        Cb * (1 + C₂₀ / min α₀ α₁) ^ 2 * (1600 * (c₁₅ * min α₀ α₁) ^ 2) *
          Real.exp (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) m / (8 * sp S.L S.k j))) *
          (hr * α + hr * (K₀N * α) + (hr * α + hr * γ₀ + hr * (K₀N * (α + γ₀))) * (K₀N * α)) := fun t ht => by
    obtain ⟨f1, f2, f3, fl⟩ := scaled_field S hG (cube0 S n k) n β A₁ hα.le hA1 hA2 hA3 hA ht.1 ht.2
    have hA4 := hb04 _ f1
    have hδ4 := hb04 _ hd1
    obtain ⟨hd0, -, hn0, -, hδn0⟩ := hSZ S Q hSh hR₂2 hM hϱ hmT n hn k j hj hjn h ((t : ℂ) • A₁) δA fl hδA hh hγ₀
      hα le_rfl hcN f1 f2 f3 hd1 hd2 hd3 hland
    obtain ⟨hAn0, hdiff⟩ := hBT S Q hSL hSame hϱ hM hβd hn k hj1 hjn hjm hmn hZm hZ3 c c' z hfarX hα₀ hα₁
      (hα₀a.trans (min_le_left _ _)) (hα₁a.trans (min_le_left _ _)) hMc hδM h ((t : ℂ) • A₁) δA fl hδA hh
      (by positivity : (0 : ℝ) ≤ hr * γ₀) (by positivity : (0 : ℝ) < hr * α) le_rfl hcT'
      (by positivity : (0 : ℝ) ≤ K₀N * (α + γ₀)) hρc hA4 hδ4 hhb hd0 hn0 hδn0 hChc
    obtain ⟨-, hlZ, hnZ, -, -⟩ := hBS S Q hSL hSame hϱ hM hj1 hj hZj h ((t : ℂ) • A₁) δA fl hδA hh
      (by positivity) (by positivity : (0 : ℝ) < hr * α) le_rfl hcB' (fun μ x hx => hA4 μ x (hZb μ x hx))
      (fun μ x hx => hδ4 μ x (hZb μ x hx)) (fun μ x hx => hhb μ x (hZb μ x hx))
    refine ⟨hJA S Q hSL hSame hϱ hM hj1 hj hZj h _ fl hh (by positivity : (0 : ℝ) < hr * α) (by positivity) hc1'
      (fun μ x hx => hA4 μ x (hZb μ x hx)) (fun μ x hx => hhb μ x (hZb μ x hx)), (hhol _ ?_).1,
      hJN S Q hSL hR₂2 hM hϱ hmT n hn k j hj hjn h _ fl hh hα hγ₀ hc1N hland f1, hAn0, hdiff⟩
    rw [norm_projL_of_mem hG hlZ]
    have := hnZ.trans hKBc
    have h2 : c₂₀F * min α₀ α₁ < 2 * c₂₀F * min α₀ α₁ := by nlinarith only [hc₂₀F, hmn0]
    linarith only [this, h2]
  -- the integrals
  rw [boxInt_congr_field Q Z hj _ h Ap A₁ δA hAA]
  have i1 := boxInt_intervalIntegrable Q Z hj (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B))) h A₁ δA (fun t ht => (hpt t ht).1)
    (fun t ht => (hpt t ht).2.1)
  have i2 := boxInt_intervalIntegrable Q (cube0 S n k) hj (fun B => actionW (hBase S.L j z) (zoneE c' (dataL hG _ B))) h A₁ δA
    (fun t ht => (hpt t ht).2.2.1) (fun t ht => (hpt t ht).2.2.2.1)
  unfold boxInt
  rw [← intervalIntegral.integral_sub i1 i2]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := Cb * (1 + C₂₀ / min α₀ α₁) ^ 2 * (1600 * (c₁₅ * min α₀ α₁) ^ 2) *
      Real.exp (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) m / (8 * sp S.L S.k j))) *
      (hr * α + hr * (K₀N * α) + (hr * α + hr * γ₀ + hr * (K₀N * (α + γ₀))) * (K₀N * α))) fun t ht => by
    rw [uIoc_of_le zero_le_one] at ht
    exact (hpt t ⟨ht.1.le, ht.2⟩).2.2.2.2
  rw [sub_zero, abs_one, mul_one] at hint
  refine hint.trans ?_
  -- the constants
  have hbr : hr * α + hr * (K₀N * α) + (hr * α + hr * γ₀ + hr * (K₀N * (α + γ₀))) * (K₀N * α) ≤
      (1 + K₀N) ^ 2 * α := by
    have b1 : hr * α ≤ α := mul_le_of_le_one_left hα.le hr1
    have b2 : hr * (K₀N * α) ≤ K₀N * α := mul_le_of_le_one_left (by positivity) hr1
    have b3 : hr * α + hr * γ₀ + hr * (K₀N * (α + γ₀)) ≤ 1 + K₀N := by
      have e : hr * α + hr * γ₀ + hr * (K₀N * (α + γ₀)) = hr * ((1 + K₀N) * (α + γ₀)) := by ring
      rw [e]
      have : (1 + K₀N) * (α + γ₀) ≤ 1 + K₀N := mul_le_of_le_one_right (by positivity) hu1
      nlinarith only [this, hr0, hr1, hK₀N, hαγ]
    have b4 := mul_le_mul_of_nonneg_right b3 (by positivity : (0 : ℝ) ≤ K₀N * α)
    nlinarith only [b1, b2, b4]
  have hP0 : 0 ≤ (1 + C₂₀ / min α₀ α₁) ^ 2 * (1600 * (c₁₅ * min α₀ α₁) ^ 2) *
      Real.exp (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) m / (8 * sp S.L S.k j))) := by positivity
  calc Cb * (1 + C₂₀ / min α₀ α₁) ^ 2 * (1600 * (c₁₅ * min α₀ α₁) ^ 2) *
        Real.exp (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) m / (8 * sp S.L S.k j))) *
        (hr * α + hr * (K₀N * α) + (hr * α + hr * γ₀ + hr * (K₀N * (α + γ₀))) * (K₀N * α))
      ≤ Cb * (1 + C₂₀ / min α₀ α₁) ^ 2 * (1600 * (c₁₅ * min α₀ α₁) ^ 2) *
        Real.exp (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) m / (8 * sp S.L S.k j))) * ((1 + K₀N) ^ 2 * α) :=
        mul_le_mul_of_nonneg_left hbr (by positivity)
    _ = (Cb * (1 + K₀N) ^ 2) * ((1 + C₂₀ / min α₀ α₁) ^ 2 * (1600 * (c₁₅ * min α₀ α₁) ^ 2) *
        Real.exp (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) m / (8 * sp S.L S.k j)))) * α := by ring
    _ ≤ Cd * ((1 + C₂₀ / min α₀ α₁) ^ 2 * (1600 * (c₁₅ * min α₀ α₁) ^ 2) *
        Real.exp (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) m / (8 * sp S.L S.k j)))) * α := by gcongr
    _ = _ := by ring

end RetainedSmallField
end CoreLean

end
