module

public import CoreLean.NearDataGeom
public import CoreLean.CovGaugeProof
public import CoreLean.CubeField4
public import CoreLean.CubeField6
public import CoreLean.CubeField7

@[expose] public section

/-! # `lem:cube-field`: A Field in the Gauge of a Cube

BALABAN_CORE.tex (`959793639893`), `lem:cube-field`: "Let `c_cu ≔ min{c₁₁, c''₄, (16C₁₇)^{−1}}` … There is a number
`C_cu`, which depends on `L` and `G` only, with the following property. Let `n ⩾ 1`, let `□` be a cube of the step, let
`M(α'₀ + α'₁) ⩽ c_cu`, and let `(𝐔, 𝐉)` be a representative of `𝔘^c_{n+1}(□₀; α'₀, α'₁)`, with the gauge `(w, 𝔥)` of
Proposition `prop:cube-gauge` and the transformation `Θ` of Definition `def:covariant-gauge`, such that `𝐔^Θ = e^{ia₀𝔥}`
on the bonds of `□₀`. Let `𝓗` be a `1`-form on the bonds of `□^{∼4}` with values in `𝔤^c` and `η ⩾ 0` a number such that
`eq:cube-field` [`a_n‖𝓗‖_∞, a_n²‖∇_𝐔𝓗‖_∞, a_n²‖∇_𝐔𝓗‖^{(n)}_{β_d} ⩽ η` on `□^{∼4}`, the Hölder norm formed with the
transports of `𝐔`]. Let `ζ` be a function on the sites of `□₀` with values in `[0, 1]` which vanishes at the sites at an
`ℓ^∞`-distance of at most `2a_n` from the complement of `□^{∼4}` and satisfies the last three bounds of `eq:direct-field`
with `a_n` in the place of `a_j` and a number `c_ζ`. Then the `1`-form `𝐀 ≔ Ad_Θ(ζ𝓗)` on the bonds of `□₀` … satisfies
`eq:near-field` with `α₂ ≔ C_cu(1 + c_ζ)η`. This applies to the functions `ζ_□` of `eq:cube-partition`, with `c_ζ = 25`,
and to `ζ̃_□` (`eq:outer-cutoff`), which equals `1` on `□^{∼3}`, also with `c_ζ = 25`."

Lean form (`cube_field`):
* the gauge `(w, 𝔥)` of Proposition `prop:cube-gauge` is a `g : CubeGauge` with the factorisation `w = w_rw_c` and the
  first two bounds of `eq:cube-gauge` at the representative, with the number `C₁₇` (as in `CovariantGaugeStatement`);
  `Θ = cubeTheta g`; the core's condition `M(α'₀ + α'₁) ⩽ (16C₁₇)^{−1}` is `16C₁₇M(α'₀ + α'₁) ⩽ 1`, and
  `c_cu = min{c, ¼}` with the number `c` of `lem:covariant-gauge` (which contains `c₁₁` and `c''₄`);
* `eq:cube-field` and `eq:near-field` are `FieldBounds` on `□^{∼4}` (with `𝐔`) and on `□₀` (with the trivial gauge
  field) at scale `n` with the exponent `β_d`; the vanishing of `ζ` is stated as: where `ζ ≠ 0` on `□₀`, the points within
  `2a_n` lie in `□^{∼4}`; `ζ` is real valued with the bounds `ZetaBounds` on `□₀`;
* `C_cu = 60`; the number `c_ζ` of `ζ_□` and `ζ̃_□` is that of `fwp_zeta_bounds` (the core's `25` is impossible,
  FINDINGS `def:step-cubes`); the setting has `M ⩾ 6` (`⅓Ma_n ⩾ 2a_n` of the proof) and `10M < L^{m_T}`
  (`q ⩾ 12`, from `lem:covariant-gauge`);
* the first step of the proof, `‖Ad_{Θ(x)}^{±1}Z‖ ⩽ 3‖Z‖` at the sites of `□₀`, is a conclusion (used by
  `lem:cube-terms`). -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes
  WalkLocal SequenceIndex RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`lem:cube-field`** (see the module documentation). -/
theorem cube_field (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ ccu Ccu cζ : ℝ, 0 < ccu ∧ 0 < Ccu ∧ 0 < cζ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT → 6 ≤ S.L ^ S.mM →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k), 1 ≤ n →
      -- the two functions
      (∀ (k : Fin 4 → Fin (stepQ S n)),
        ZetaBounds S (cube0 S n k) n cζ (stepZeta S n k) ∧
        (∀ x ∈ fineSet S (cube0 S n k), stepZeta S n k x ≠ 0 →
          ∀ p, dist p (S.ef x) ≤ 2 * sp S.L S.k n → p ∈ cube4 S n k) ∧
        ZetaBounds S (cube0 S n k) n cζ (outerZeta S n k) ∧
        (∀ x ∈ fineSet S (cube0 S n k), outerZeta S n k x ≠ 0 →
          ∀ p, dist p (S.ef x) ≤ 2 * sp S.L S.k n → p ∈ cube4 S n k) ∧
        ∀ x, S.ef x ∈ cube3 S n k → outerZeta S n k x = 1) ∧
    ∀ {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ ccu →
    ∀ (k : Fin 4 → Fin (stepQ S n)) (C₁₇ : ℝ) (g : CubeGauge Q n hn k α₀ α₁ (baseSite S n k)),
      0 ≤ C₁₇ → 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀ + α₁))) ≤ 1 →
      (∀ q U A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' →
        ∃ wr wc : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, wr x ∈ G.carrier) ∧
          ∀ x ∈ fineSet S (cube0 S n k), g.w q U A' x = wr x * wc x ∧
            ‖((wc x : Matˣ) : Mat) - 1‖ ≤ C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀ + α₁))) →
    ∀ q U A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' →
      sp S.L S.k (n + 1) * sup1On S (cube4 S n k) (g.h q U A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀ →
      sp S.L S.k (n + 1) ^ 2 * supGradOn S (cube4 S n k) (fun _ _ => 1) (g.h q U A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀ →
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
        (pairConfig S q).gauge (cubeTheta g q U A') μ x = expU ((Complex.I * aC S) • g.h q U A' μ x)) →
    ∀ (H : Form1 N (SequenceAverages.N0 S)) (η : ℝ), FieldBounds S (cube4 S n k) n (pairConfig S q) Q.βd η H →
    ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) (c : ℝ), 0 ≤ c → ZetaBounds S (cube0 S n k) n c ζ →
      (∀ x ∈ fineSet S (cube0 S n k), ζ x ≠ 0 → ∀ p, dist p (S.ef x) ≤ 2 * sp S.L S.k n → p ∈ cube4 S n k) →
      (∀ x ∈ fineSet S (cube0 S n k), ∀ Z : Mat,
        ‖Ad (cubeTheta g q U A' x) Z‖ ≤ 3 * ‖Z‖ ∧ ‖Ad (cubeTheta g q U A' x)⁻¹ Z‖ ≤ 3 * ‖Z‖) ∧
      FieldBounds S (cube0 S n k) n (fun _ _ => 1) Q.βd (Ccu * (1 + c) * η)
        (cubeFieldA S (cubeTheta g q U A') ζ H) := by
  classical
  obtain ⟨c16, hc16, h16⟩ := covariant_gauge_statement G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨cz1, hcz1, hZ1⟩ := stepZeta_bounds
  obtain ⟨cz2, hcz2, hZ2⟩ := outerZeta_bounds
  refine ⟨min c16 (1 / 4), 60, max cz1 cz2, lt_min hc16 (by norm_num), by norm_num, lt_max_of_lt_left hcz1, ?_⟩
  intro S Q hSL hSame hϱ hM hT hM6 n hn hn1
  have hnk : n ≤ S.k := by omega
  -- `q ⩾ 12`
  have hq12 : 12 ≤ stepQ S n := by
    have hmT : S.mM + 1 ≤ S.mT := by
      by_contra h0
      have : S.L ^ S.mT ≤ S.L ^ S.mM := Nat.pow_le_pow_right S.Lpos (by omega)
      omega
    have hL3 := S.three_le_L
    have h2 : 2 ≤ S.mT + S.k - S.mM - n := by omega
    have : S.L ^ 2 ≤ S.L ^ (S.mT + S.k - S.mM - n) := Nat.pow_le_pow_right S.Lpos h2
    unfold stepQ
    nlinarith only [this, hL3]
  have hZmono : ∀ {c' c'' : ℝ} {f : Site (SequenceAverages.N0 S) → ℝ} {X : Set (Tor (ellT S.L S.mT))},
      0 ≤ c' → c' ≤ c'' → ZetaBounds S X n c' f → ZetaBounds S X n c'' f := fun {c' c''} {f} {X} h0 hle h => by
    have hsp := Lattices.sp_pos (k := S.k) S.Lpos n
    refine ⟨h.range, fun x hx x' hx' => (h.lip x hx x' hx').trans ?_, fun μ x x' h1 h2 h3 h4 =>
      (h.dlip μ x x' h1 h2 h3 h4).trans ?_, fun μ x h1 h2 => (h.dsup μ x h1 h2).trans ?_⟩
    · exact mul_le_mul_of_nonneg_right hle (by positivity)
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) hsp.le
    · exact div_le_div_of_nonneg_right hle hsp.le
  refine ⟨fun k => ⟨hZmono hcz1.le (le_max_left _ _) (hZ1 S hnk hM6 k (cube0 S n k)),
    fun x _ hz p hp => stepZeta_deep S hnk k hz p hp,
    hZmono hcz2.le (le_max_right _ _) (hZ2 S hnk hM6 hq12 k (cube0 S n k)),
    fun x _ hz p hp => outerZeta_deep S hnk hM6 k hz p hp,
    fun x hx => outerZeta_one S hnk k hx⟩, ?_⟩
  intro α₀ α₁ hα₀ hα₁ hsmall k C₁₇ g hC17 hC16 hfac q U A' hrep hhs hhg hgauge H η hH ζ c hc hζ hζ0
  set Θ := cubeTheta g q U A' with hΘ
  set h := g.h q U A' with hhdef
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hspn1 := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have hnn1 : sp S.L S.k n ≤ sp S.L S.k (n + 1) := Lattices.SeqDom.sp_mono S (Nat.le_succ n)
  have hM1 : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hsum : (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ 1 / 4 := hsmall.trans (min_le_right _ _)
  have hC : C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀ + α₁)) ≤ 1 / 16 := by linarith only [hC16]
  -- `‖Ad_Θ^{±1}‖ ⩽ 3`
  have hAd := (h16 S Q hSL hSame hϱ hM hT n hn hα₀ hα₁ (hsmall.trans (min_le_left _ _)) k C₁₇ g hC17
    (by linarith only [hC]) hfac).2.2.1 q U A' hrep
  have hK3 : 2 * Real.exp (3 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀ + α₁)))) ≤ 3 := by
    refine le_trans ?_ two_exp_le_three
    have := Real.exp_le_exp.2 (show 3 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀ + α₁))) ≤ 3 / 16 by linarith only [hC])
    linarith only [this]
  have hadK : ∀ x ∈ fineSet S (cube0 S n k), ∀ Z : Mat, ‖Ad (Θ x) Z‖ ≤ 3 * ‖Z‖ ∧ ‖Ad (Θ x)⁻¹ Z‖ ≤ 3 * ‖Z‖ :=
    fun x hx Z => by
      obtain ⟨k1, k2⟩ := hAd x hx Z
      have hZ := norm_nonneg Z
      exact ⟨k1.trans (mul_le_mul_of_nonneg_right hK3 hZ), k2.trans (mul_le_mul_of_nonneg_right hK3 hZ)⟩
  refine ⟨hadK, ?_⟩
  -- the bounds of `𝔥` at scale `n`
  have hCα : C₁₇ * (S.L : ℝ) ^ S.mM * α₀ ≤ 1 / 16 := by
    have : C₁₇ * (S.L : ℝ) ^ S.mM * α₀ ≤ C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀ + α₁)) := by
      have := mul_le_mul_of_nonneg_left (show (S.L : ℝ) ^ S.mM * α₀ ≤ (S.L : ℝ) ^ S.mM * (α₀ + α₁) by
        nlinarith only [hα₁, hM1]) hC17
      linarith only [this]
    linarith only [this, hC]
  have hsh0 : 0 ≤ sup1On S (cube4 S n k) h := supOn_nonneg fun _ => norm_nonneg _
  have hgh0 : 0 ≤ supGradOn S (cube4 S n k) (fun _ _ => 1) h := supOn_nonneg fun _ => norm_nonneg _
  have hsup16 : sp S.L S.k n * sup1On S (cube4 S n k) h ≤ 1 / 16 :=
    (mul_le_mul_of_nonneg_right hnn1 hsh0).trans (hhs.trans hCα)
  have hgrad16 : sp S.L S.k n ^ 2 * supGradOn S (cube4 S n k) (fun _ _ => 1) h ≤ 1 / 16 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hspn.le hnn1 2) hgh0).trans (hhg.trans hCα)
  have ha0 : 3 * a0 S ≤ sp S.L S.k n := by
    have e : sp S.L S.k n = (S.L : ℝ) ^ n * a0 S := WalkFamilies.sp_eq_a0 n
    have hL3 : (3 : ℝ) ≤ (S.L : ℝ) ^ n := by
      have : (S.L : ℝ) ≤ (S.L : ℝ) ^ n := by
        calc (S.L : ℝ) = (S.L : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (S.L : ℝ) ^ n := pow_le_pow_right₀ (by exact_mod_cast S.Lpos) hn1
      have h3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
      linarith only [this, h3]
    rw [e]; nlinarith only [hL3, a0_pos S]
  have hsub := cube4_sub_cube0 S hnk k
  have hcf : CubeFieldHyp S n (cube4 S n k) (cube0 S n k) (pairConfig S q) Θ h ζ :=
    ⟨hsub, hadK, hgauge, hsup16, hgrad16, ha0, fun x hx => hζ.range x hx, hζ0⟩
  -- the field `ζ𝓗` with the transports of `𝐔`
  have hA14 : ∀ b, sp S.L S.k n * ‖A' b‖ ≤ 1 / 4 := fun b => by
    have h1 : ‖A' b‖ ≤ sup1On S (cube0 S n k) (formValue S (cube0 S n k) A') := by
      have := le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S (cube0 S n k)) q.1)
        (f := fun q => ‖formValue S (cube0 S n k) A' q.1 q.2‖) (a := (b.val.1, b.val.2)) b.2
      have e : formValue S (cube0 S n k) A' b.val.1 b.val.2 = A' b := by
        unfold formValue; exact dite_eq_left b.2
      simp only at this
      rw [e] at this
      exact this
    have h2 := hrep.form_sup
    have h3 : sp S.L S.k n * ‖A' b‖ ≤ sp S.L S.k (n + 1) * sup1On S (cube0 S n k) (formValue S (cube0 S n k) A') :=
      mul_le_mul hnn1 h1 (norm_nonneg _) hspn1.le
    have h4 : α₁ ≤ 1 / 4 := by nlinarith only [hsum, hα₀, hα₁, hM1]
    linarith only [h3, h2, h4]
  have hT : ∀ (x : Site (SequenceAverages.N0 S)) (γ : List (Bond (SequenceAverages.N0 S))), Transports.IsPath x γ →
      (∀ b ∈ γ, b.site ∈ fineSet S (cube4 S n k) ∧ b.plus ∈ fineSet S (cube4 S n k)) → γ.length ≤ S.L ^ n →
      ∀ Z : Mat, ‖Ad ((pairConfig S q).hol γ) Z‖ ≤ 2 * ‖Z‖ := fun x γ hγ hb hlen Z =>
    pair_transport_two q U A' hrep.real_mem hrep.rep hA14 x γ hγ (fun b hb' => ⟨hsub (hb b hb').1, hsub (hb b hb').2⟩)
      hlen Z
  obtain ⟨z1, z2, z3⟩ := zeta_field_bounds_K hnk (K := 2) (by norm_num) hT Q.βd_lt_one.le hc hH (hζ.mono hsub)
  -- the field `𝐀`
  have hS1 : 0 ≤ sup1On S (cube4 S n k) H := supOn_nonneg fun _ => norm_nonneg _
  have hη : 0 ≤ η := (mul_nonneg hspn.le hS1).trans hH.sup
  have hG0 : 0 ≤ supGradOn S (cube0 S n k) (fun _ _ => 1) (cubeFieldA S Θ ζ H) := supOn_nonneg fun _ => norm_nonneg _
  have hsupA := hcf.sup_A H
  have hgradA := hcf.grad_A H
  have hholA := hcf.holder_A hnk H Q.βd_lt_one.le
  have hsn := hH.sup
  -- `a_n‖𝐀‖ ⩽ 3η`
  have kS : sp S.L S.k n * sup1On S (cube0 S n k) (cubeFieldA S Θ ζ H) ≤ 3 * η := by
    have := mul_le_mul_of_nonneg_left hsupA hspn.le
    linarith only [this, hsn]
  -- `a_n²‖∇_{id}𝐀‖ ⩽ 3(1 + c)η + (9/8)η`
  have kG : sp S.L S.k n ^ 2 * supGradOn S (cube0 S n k) (fun _ _ => 1) (cubeFieldA S Θ ζ H) ≤
      3 * ((1 + c) * η) + 18 / 16 * η := by
    have k1 := mul_le_mul_of_nonneg_left hgradA (sq_nonneg (sp S.L S.k n))
    have k2 : sp S.L S.k n ^ 2 * (sup1On S (cube4 S n k) h * sup1On S (cube4 S n k) H) ≤ 1 / 16 * η := by
      have e : sp S.L S.k n ^ 2 * (sup1On S (cube4 S n k) h * sup1On S (cube4 S n k) H) =
          (sp S.L S.k n * sup1On S (cube4 S n k) h) * (sp S.L S.k n * sup1On S (cube4 S n k) H) := by ring
      rw [e]
      exact mul_le_mul hsup16 hsn (by positivity) (by norm_num)
    have e2 : sp S.L S.k n ^ 2 * (3 * supGradOn S (cube4 S n k) (pairConfig S q) (zetaField S ζ H) +
        18 * (sup1On S (cube4 S n k) h * sup1On S (cube4 S n k) H)) =
        3 * (sp S.L S.k n ^ 2 * supGradOn S (cube4 S n k) (pairConfig S q) (zetaField S ζ H)) +
          18 * (sp S.L S.k n ^ 2 * (sup1On S (cube4 S n k) h * sup1On S (cube4 S n k) H)) := by ring
    linarith only [k1, k2, e2, z2]
  -- the Hölder number
  have kH : sp S.L S.k n ^ 2 * holderGradOn S (cube0 S n k) n (fun _ _ => 1) Q.βd (cubeFieldA S Θ ζ H) ≤
      6 * ((1 + (2 + 2 ^ 2) * c) * η) + 3 * ((1 + c) * η) + 18 / 16 * (3 * ((1 + c) * η) + 18 / 16 * η) +
        24 / 16 * η := by
    have k1 := mul_le_mul_of_nonneg_left hholA (sq_nonneg (sp S.L S.k n))
    have k3 : sp S.L S.k n ^ 2 * (sp S.L S.k n * sup1On S (cube4 S n k) h *
        supGradOn S (cube0 S n k) (fun _ _ => 1) (cubeFieldA S Θ ζ H)) ≤
        1 / 16 * (3 * ((1 + c) * η) + 18 / 16 * η) := by
      have e : sp S.L S.k n ^ 2 * (sp S.L S.k n * sup1On S (cube4 S n k) h *
          supGradOn S (cube0 S n k) (fun _ _ => 1) (cubeFieldA S Θ ζ H)) =
          (sp S.L S.k n * sup1On S (cube4 S n k) h) *
            (sp S.L S.k n ^ 2 * supGradOn S (cube0 S n k) (fun _ _ => 1) (cubeFieldA S Θ ζ H)) := by ring
      rw [e]
      exact mul_le_mul hsup16 kG (by positivity) (by norm_num)
    have k4 : sp S.L S.k n ^ 2 * (sp S.L S.k n * supGradOn S (cube4 S n k) (fun _ _ => 1) h *
        sup1On S (cube4 S n k) H) ≤ 1 / 16 * η := by
      have e : sp S.L S.k n ^ 2 * (sp S.L S.k n * supGradOn S (cube4 S n k) (fun _ _ => 1) h *
          sup1On S (cube4 S n k) H) =
          (sp S.L S.k n ^ 2 * supGradOn S (cube4 S n k) (fun _ _ => 1) h) * (sp S.L S.k n * sup1On S (cube4 S n k) H) := by
        ring
      rw [e]
      exact mul_le_mul hgrad16 hsn (by positivity) (by norm_num)
    have e2 : sp S.L S.k n ^ 2 * (6 * holderGradOn S (cube4 S n k) n (pairConfig S q) Q.βd (zetaField S ζ H) +
        3 * supGradOn S (cube4 S n k) (pairConfig S q) (zetaField S ζ H) +
        18 * (sp S.L S.k n * sup1On S (cube4 S n k) h *
          supGradOn S (cube0 S n k) (fun _ _ => 1) (cubeFieldA S Θ ζ H)) +
        24 * (sp S.L S.k n * supGradOn S (cube4 S n k) (fun _ _ => 1) h * sup1On S (cube4 S n k) H)) =
        6 * (sp S.L S.k n ^ 2 * holderGradOn S (cube4 S n k) n (pairConfig S q) Q.βd (zetaField S ζ H)) +
        3 * (sp S.L S.k n ^ 2 * supGradOn S (cube4 S n k) (pairConfig S q) (zetaField S ζ H)) +
        18 * (sp S.L S.k n ^ 2 * (sp S.L S.k n * sup1On S (cube4 S n k) h *
          supGradOn S (cube0 S n k) (fun _ _ => 1) (cubeFieldA S Θ ζ H))) +
        24 * (sp S.L S.k n ^ 2 * (sp S.L S.k n * supGradOn S (cube4 S n k) (fun _ _ => 1) h *
          sup1On S (cube4 S n k) H)) := by ring
    linarith only [k1, k3, k4, e2, z2, z3]
  -- `C_cu = 60`
  have hc0 := hc
  refine ⟨kS.trans ?_, kG.trans ?_, kH.trans ?_⟩
  · nlinarith only [hη, hc0]
  · nlinarith only [hη, hc0]
  · nlinarith only [hη, hc0]

end RetainedSmallField
end CoreLean

end
