module

public import CoreLean.BoxDivision1
public import CoreLean.BoxTerms1
public import CoreLean.CubeTerms1

@[expose] public section

/-! # The configurations of the division of a box are small in the gauge of a cube

BALABAN_CORE.tex, proof of `lem:box-division`: "Let `C(t, 𝗍) ≔ e^{ia₀(t + Σ_□t_□ζ_□)𝓗_n}U_{n+1}` for real
`𝗍 = (t_□)` […]. Fix `t₀ ∈ [0, 1]` and a gauge `v` in which `C(t₀, 0)|_Z` is small. […] their logarithms `iB_v(t, 𝗍)(c)`
are real analytic with values in `i𝔤` and norms below `2r` near `(t₀, 0)`", and the remark after the lemma: "The
hypothesis of the lemma is verified […] in the gauge of a cube whose enlargement contains the box. There the
configuration is the product of the exponentials of the field and of the form of the cube".

`box_division_term` takes the family of the parameters as its hypothesis (`SmallFamily`). We verify it in the gauge `Θ` of
a cube `□` with `Z ⊂ □^{∼4}`: for a real function `φ` with `|φ| ⩽ 2` the configuration `e^{ia₀φ𝓗}𝐔` is small on `Z`
in the gauge `Θ` with the data `B^Z(𝐀_φ)`, `𝐀_φ = Ad_Θ(φ𝓗)` on the bonds of `□^{∼4}` (`cube_real_small_phi`, the proof of
`cube_real_small` with `t + τζ_□` replaced by `φ`), and `B^Z` is holomorphic at `(𝔥, 𝐀_φ)` (`boxB_pair_analyticAt`).
For `x` near `t·1`, `φ_x = Σ_i x_iζ_i` satisfies `|φ_x − t| ⩽ ‖x − t·1‖_∞` since `ζ_i ⩾ 0` and `Σ_iζ_i = 1`; so the
data `x ↦ B^Z(𝐀_{φ_x})`, holomorphic in the real-linear `x ↦ 𝐀_{φ_x}`, give `SmallFamily` (`smallFamily_cube`).
* `cube_real_bond_phi`, `cube_real_small_phi`, `smallFamily_cube`. -/

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes
  WalkLocal SequenceIndex RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The configuration at a bond of `□^{∼4}`, for a real coefficient `φ`** (`cube_real_bond` with `t + τζ` replaced
by `φ`). -/
theorem cube_real_bond_phi (S : SeqDom) (n : ℕ) (k : Fin 4 → Fin (stepQ S n))
    (Θ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (φ : Site (SequenceAverages.N0 S) → ℝ)
    (U : Config N (SequenceAverages.N0 S)) (h H A : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S))
    (hA : A μ x = Ad (Θ x) (((φ x : ℝ) : ℂ) • H μ x))
    (hU : U.gauge Θ μ x = expU ((Complex.I * aC S) • h μ x))
    (hsm : ‖aC S • A μ x‖ + ‖aC S • h μ x‖ < Real.log 2) :
    (expMul (aC S) (fun ν y => ((φ y : ℝ) : ℂ) • H ν y) U).gauge Θ μ x =
      AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A) μ x := by
  classical
  -- the left side
  have hL : (expMul (aC S) (fun ν y => ((φ y : ℝ) : ℂ) • H ν y) U).gauge Θ μ x =
      expU ((Complex.I * aC S) • A μ x) * expU ((Complex.I * aC S) • h μ x) := by
    rw [← hU, hA]
    have e : Ad (Θ x) ((Complex.I * aC S) • (((φ x : ℝ) : ℂ) • H μ x)) =
        (Complex.I * aC S) • Ad (Θ x) (((φ x : ℝ) : ℂ) • H μ x) := by
      simp only [Ad, Matrix.mul_smul, Matrix.smul_mul]
    rw [← e, ← expU_conj]
    show Θ x * (expU ((Complex.I * aC S) • (((φ x : ℝ) : ℂ) • H μ x)) * U μ x) *
        (Θ (x + unit (SequenceAverages.N0 S) μ))⁻¹ =
      Θ x * expU ((Complex.I * aC S) • (((φ x : ℝ) : ℂ) • H μ x)) * (Θ x)⁻¹ *
        (Θ x * U μ x * (Θ (x + unit (SequenceAverages.N0 S) μ))⁻¹)
    group
  -- the right side
  rw [hL]
  ext1
  show NormedSpace.exp ((Complex.I * aC S) • A μ x) * NormedSpace.exp ((Complex.I * aC S) • h μ x) =
    ((expU (Complex.I • (aC S • nearA h A μ x)) * (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)
  have hne : aC S ≠ 0 := aC_ne S
  rw [mul_one, expU_val, nearA_eq_psi, smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hne, mul_one,
    exp_I_psi hsm, smul_smul, smul_smul]

/-- **The configuration `e^{ia₀φ𝓗}𝐔` is small on the box in the gauge `Θ`, and its data are holomorphic** (see the
module documentation). -/
theorem cube_real_small_phi (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ Cr : ℝ, 0 < Cr ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ n) {m : ℕ}
      (_ : j ≤ m) (_ : m ≤ n) {Z : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) m) Z → Z ⊆ cube4 S n k →
    ∀ (Θ : Site (SequenceAverages.N0 S) → Matˣ), (∀ x, Θ x ∈ G.carrier) →
      (∀ x ∈ fineSet S (cube0 S n k), ∀ Z : Mat, ‖Ad (Θ x) Z‖ ≤ 3 * ‖Z‖) →
    ∀ (h H : Form1 N (SequenceAverages.N0 S)), (∀ μ x, h μ x ∈ G.lie) → (∀ μ x, H μ x ∈ G.lie) →
    ∀ (U : Config N (SequenceAverages.N0 S)),
      (∀ μ x, x ∈ bondsOf (fineSet S (cube4 S n k)) μ → U.gauge Θ μ x = expU ((Complex.I * aC S) • h μ x)) →
    ∀ {η γ₀ : ℝ}, 0 < η → 0 ≤ γ₀ →
      sp S.L S.k (n + 1) * sup1On S (cube4 S n k) h ≤ γ₀ → sp S.L S.k n * sup1On S (cube4 S n k) H ≤ η →
      Cr * (η + γ₀) ≤ 1 →
    ∀ rZ : ℝ, Cr * (sp S.L S.k j / sp S.L S.k n) * (η + γ₀) < rZ →
    ∀ φ : Site (SequenceAverages.N0 S) → ℝ, (∀ y, |φ y| ≤ 2) →
      SmallInGauge Q Z j (hjn.trans (Nat.le_of_succ_le hn)) rZ
        (expMul (aC S) (fun ν y => ((φ y : ℝ) : ℂ) • H ν y) U) Θ
        (boxB Q Z j (hjn.trans (Nat.le_of_succ_le hn)) h
          (cubeAp S n k Θ (fun ν y => ((φ y : ℝ) : ℂ) • H ν y))) ∧
      AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
        boxB Q Z j (hjn.trans (Nat.le_of_succ_le hn)) p.1 p.2)
        (h, cubeAp S n k Θ (fun ν y => ((φ y : ℝ) : ℂ) • H ν y)) := by
  classical
  obtain ⟨cI, KI, hcI, hKI, hBI⟩ := box_terms_i G hG hGc R₀ P₀ hP₀
  obtain ⟨cB, KB, hcB, hKB, hBB⟩ := boxB_bound G hG hGc R₀ P₀ hP₀
  obtain ⟨cA, hcA, hAn⟩ := boxB_pair_analyticAt G hG hGc R₀ P₀ hP₀
  set L : ℝ := (R₀.L : ℝ) with hLdef
  have hL : 0 < L := by rw [hLdef]; exact_mod_cast R₀.Lpos
  set cs : ℝ := min (min cI cA) (min cB (1 / 32)) with hcsdef
  have hcs : 0 < cs := lt_min (lt_min hcI hcA) (lt_min hcB (by norm_num))
  refine ⟨max (max 12 (54 * L / cs)) (max (54 * KI * L) (108 * KB * L)) + 1, by positivity, ?_⟩
  intro S Q hSL hSame hϱ hM n hn k j hj1 hjn m hjm hmn Z hZm hZ4 Θ hΘG hΘK h H hhl hHl U hU η γ₀ hη hγ₀
    hhs hHs hC1 rZ hrZ φ hφ
  set Cr := max (max 12 (54 * L / cs)) (max (54 * KI * L) (108 * KB * L)) + 1 with hCrdef
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hmk : m ≤ S.k := hmn.trans hnk
  have hj : j ≤ S.k := hjn.trans hnk
  have hSL' : (S.L : ℝ) = L := by rw [hLdef, hSL]
  set hr := sp S.L S.k j / sp S.L S.k n with hrdef
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hr0 : 0 < hr := div_pos hspj hspn
  have hr1 : hr ≤ 1 := (div_le_one hspn).2 (Lattices.SeqDom.sp_mono S hjn)
  have hηγ : 0 < η + γ₀ := by positivity
  have hm1 := le_max_left (max 12 (54 * L / cs)) (max (54 * KI * L) (108 * KB * L))
  have hm2 := le_max_right (max 12 (54 * L / cs)) (max (54 * KI * L) (108 * KB * L))
  have hm3 := le_max_left 12 (54 * L / cs)
  have hm4 := le_max_right 12 (54 * L / cs)
  have hm5 := le_max_left (54 * KI * L) (108 * KB * L)
  have hm6 := le_max_right (54 * KI * L) (108 * KB * L)
  have hC12 : 12 ≤ Cr := by rw [hCrdef]; linarith only [hm1, hm3]
  have hCL : 54 * L / cs ≤ Cr := by rw [hCrdef]; linarith only [hm1, hm4]
  have hCK : 54 * KI * L ≤ Cr := by rw [hCrdef]; linarith only [hm2, hm5]
  have hCKB : 108 * KB * L ≤ Cr := by rw [hCrdef]; linarith only [hm2, hm6]
  have hlC : (η + γ₀) ≤ 1 / 12 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 12)]
    nlinarith only [hC12, hC1, hηγ]
  have hZj : IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z := isCubeUnion_lower S hmk (by omega) hZm
  obtain ⟨hcol, hRM, -, -, -, -, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hZj
  set A := cubeAp S n k Θ (fun ν y => ((φ y : ℝ) : ℂ) • H ν y) with hAdef
  have hsub04 := cube4_sub_cube0 S hnk k
  -- the field in the unit `a_j`
  have hAZ : ∀ μ x, x ∈ bondsOf (fineSet S Z) μ → sp S.L S.k j * ‖A μ x‖ ≤ 6 * hr * η := fun μ x hx => by
    have hx4 : x ∈ bondsOf (fineSet S (cube4 S n k)) μ := ⟨hZ4 hx.1, hZ4 hx.2⟩
    have e1 : A μ x = Ad (Θ x) (((φ x : ℝ) : ℂ) • H μ x) := by
      show cubeAp S n k Θ (fun ν y => ((φ y : ℝ) : ℂ) • H ν y) μ x = _
      unfold cubeAp; rw [if_pos hx4]
    have h1 : ‖H μ x‖ ≤ sup1On S (cube4 S n k) H :=
      le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S (cube4 S n k)) q.1)
        (f := fun q => ‖H q.1 q.2‖) (a := (μ, x)) hx4
    have h2 : ‖A μ x‖ ≤ 6 * ‖H μ x‖ := by
      rw [e1]
      refine (hΘK x (hsub04 hx4.1) _).trans ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have := hφ x
      nlinarith only [this, norm_nonneg (H μ x)]
    have h3 : sp S.L S.k n * ‖H μ x‖ ≤ η := (mul_le_mul_of_nonneg_left h1 hspn.le).trans hHs
    have h4 : sp S.L S.k j * ‖H μ x‖ ≤ hr * η := by
      rw [hrdef, div_mul_eq_mul_div, le_div_iff₀ hspn]
      nlinarith only [h3, hspj]
    nlinarith only [mul_le_mul_of_nonneg_left h2 hspj.le, h4]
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
  -- the field is real
  have hAlie : ∀ μ x, A μ x ∈ G.lie := fun μ x => by
    show cubeAp S n k Θ (fun ν y => ((φ y : ℝ) : ℂ) • H ν y) μ x ∈ G.lie
    unfold cubeAp
    split_ifs
    · exact GaugeGroup.Ad_mem_lie (G := G) (hΘG x) (G.smul_mem_lie (hHl μ x) (φ x))
    · exact G.zero_mem_lie
  -- the sizes
  have hα : 0 < 6 * hr * η := by positivity
  have hsum' : 9 * (6 * hr * η) + hr * γ₀ ≤ 54 * (hr * (η + γ₀)) := by nlinarith only [hr0, hη, hγ₀]
  have hsum1 : 9 * (6 * hr * η) + hr * γ₀ ≤ 54 * (η + γ₀) := by nlinarith only [hr0, hr1, hη, hγ₀]
  have hLs : (S.L : ℝ) * (9 * (6 * hr * η) + hr * γ₀) ≤ cs := by
    rw [hSL']
    have h1 : 54 * L / cs * (η + γ₀) ≤ 1 := (mul_le_mul_of_nonneg_right hCL hηγ.le).trans hC1
    rw [div_mul_eq_mul_div, div_le_one hcs] at h1
    nlinarith only [h1, hsum1, hL]
  have hcI' : (S.L : ℝ) * (9 * (6 * hr * η) + hr * γ₀) ≤ cI :=
    hLs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcA' : (S.L : ℝ) * (9 * (6 * hr * η) + hr * γ₀) ≤ cA :=
    hLs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcB' : (S.L : ℝ) * (9 * (6 * hr * η) + hr * γ₀) ≤ cB :=
    hLs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast (show 1 ≤ S.L by have := S.three_le_L; omega)
  have h32 : 32 * (9 * (6 * hr * η) + hr * γ₀) ≤ 1 := by
    have h1 := hLs.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : 9 * (6 * hr * η) + hr * γ₀ ≤ (S.L : ℝ) * (9 * (6 * hr * η) + hr * γ₀) :=
      le_mul_of_one_le_left (by positivity) hL1
    linarith only [h1, h2]
  have hlogB : KB * ((S.L : ℝ) * (9 * (6 * hr * η) + hr * γ₀)) < Real.log 2 := by
    rw [hSL']
    have h1 : KB * (L * (9 * (6 * hr * η) + hr * γ₀)) ≤ 54 * KB * L * (η + γ₀) := by
      have := mul_le_mul_of_nonneg_left hsum1 (mul_nonneg hKB hL.le)
      nlinarith only [this]
    have h2 : 108 * KB * L * (η + γ₀) ≤ 1 := (mul_le_mul_of_nonneg_right hCKB hηγ.le).trans hC1
    have h3 : 0 ≤ 54 * KB * L * (η + γ₀) := by positivity
    have h4 := Real.log_two_gt_d9
    linarith only [h1, h2, h3, h4]
  have hAC : ∀ μ x, A μ x ∈ G.lieC := fun μ x => G.lie_subset_lieC (hAlie μ x)
  have hhC : ∀ μ x, h μ x ∈ G.lieC := fun μ x => G.lie_subset_lieC (hhl μ x)
  obtain ⟨hdef, -, -⟩ := hBB S Q hSL hSame hϱ hM hj1 hj hZj h A (6 * hr * η) (hr * γ₀) (by positivity) hα h32 hcB' hlogB
    hAC hhC hAZ hhb
  have hanal := hAn S Q hSL hSame hϱ hM hj1 hj hZj h A (hr * γ₀) (6 * hr * η) (by positivity) hα h32 hcA' hAC hhC
    hhb hAZ hdef
  obtain ⟨-, hsmall⟩ := hBI S Q hSL hSame hϱ hM hj1 hj hZj h A (6 * hr * η) (hr * γ₀) (by positivity) hα hcI'
    hAlie hhl hAZ hhb
  have hKr : KI * ((S.L : ℝ) * (9 * (6 * hr * η) + hr * γ₀)) < rZ := by
    rw [hSL']
    have h1 : KI * (L * (9 * (6 * hr * η) + hr * γ₀)) ≤ 54 * KI * L * (hr * (η + γ₀)) := by
      have := mul_le_mul_of_nonneg_left hsum' (mul_nonneg hKI hL.le)
      nlinarith only [this]
    have h2 : 54 * KI * L * (hr * (η + γ₀)) ≤ Cr * hr * (η + γ₀) := by
      have := mul_le_mul_of_nonneg_right hCK (by positivity : (0 : ℝ) ≤ hr * (η + γ₀))
      linarith only [this]
    linarith only [h1, h2, hrZ]
  have hs0 := hsmall rZ hKr
  refine ⟨⟨hΘG, hs0.2.1, hs0.2.2.1, fun cb hcb => ?_⟩, hanal⟩
  -- the transfer to the gauge `Θ`
  have hl := hs0.2.2.2 cb hcb
  have ha0 : a0 S = sp S.L S.k 0 := by
    show eta S.L S.k = (S.L : ℝ) ^ 0 * eta S.L S.k
    rw [pow_zero, one_mul]
  have ha0j : a0 S ≤ sp S.L S.k j := ha0 ▸ Lattices.SeqDom.sp_mono S (Nat.zero_le j)
  have hlog := Real.log_two_gt_d9
  rw [← hl]
  refine support_layerData_local (zoneT S Q Z j hj) hcol hRM _ _ (fun i x hx => ?_) cb hcb
  have hxZ : x ∈ bondsOf (fineSet S Z) i := hx
  have hx4 : x ∈ bondsOf (fineSet S (cube4 S n k)) i := ⟨hZ4 hxZ.1, hZ4 hxZ.2⟩
  have hsm : ‖aC S • A i x‖ + ‖aC S • h i x‖ < Real.log 2 := by
    have hn : ‖aC S‖ = a0 S := by
      show ‖((a0 S : ℝ) : ℂ)‖ = a0 S
      rw [Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le]
    rw [norm_smul, norm_smul, hn]
    have h1 := hAZ i x hxZ
    have h2 := hhb i x hxZ
    have h3 : a0 S * ‖A i x‖ ≤ sp S.L S.k j * ‖A i x‖ := mul_le_mul_of_nonneg_right ha0j (norm_nonneg _)
    have h4 : a0 S * ‖h i x‖ ≤ sp S.L S.k j * ‖h i x‖ := mul_le_mul_of_nonneg_right ha0j (norm_nonneg _)
    have h5 : 6 * hr * η + hr * γ₀ ≤ 6 * (η + γ₀) := by nlinarith only [hr0, hr1, hη, hγ₀]
    linarith only [h1, h2, h3, h4, h5, hlC, hlog]
  have hAx : A i x = Ad (Θ x) (((φ x : ℝ) : ℂ) • H i x) := by
    show cubeAp S n k Θ (fun ν y => ((φ y : ℝ) : ℂ) • H ν y) i x = _
    unfold cubeAp; exact if_pos hx4
  have e1 := cube_real_bond_phi S n k Θ φ U h H A i x hAx (hU i x hx4) hsm
  show (expMul (aC S) (fun ν y => ((φ y : ℝ) : ℂ) • H ν y) U).gauge Θ i x =
    (1 : Matˣ) * AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A) i x * (1 : Matˣ)⁻¹
  rw [e1, one_mul, inv_one, mul_one]

/-- **The family of the parameters of the partition is small on the box in the gauge of a cube** (see the module
documentation). -/
theorem smallFamily_cube (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ Cr : ℝ, 0 < Cr ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ n) {m : ℕ}
      (_ : j ≤ m) (_ : m ≤ n) {Z : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) m) Z → Z ⊆ cube4 S n k →
    ∀ (Θ : Site (SequenceAverages.N0 S) → Matˣ), (∀ x, Θ x ∈ G.carrier) →
      (∀ x ∈ fineSet S (cube0 S n k), ∀ Z : Mat, ‖Ad (Θ x) Z‖ ≤ 3 * ‖Z‖) →
    ∀ (h H : Form1 N (SequenceAverages.N0 S)), (∀ μ x, h μ x ∈ G.lie) → (∀ μ x, H μ x ∈ G.lie) →
    ∀ (U : Config N (SequenceAverages.N0 S)),
      (∀ μ x, x ∈ bondsOf (fineSet S (cube4 S n k)) μ → U.gauge Θ μ x = expU ((Complex.I * aC S) • h μ x)) →
    ∀ {η γ₀ : ℝ}, 0 < η → 0 ≤ γ₀ →
      sp S.L S.k (n + 1) * sup1On S (cube4 S n k) h ≤ γ₀ → sp S.L S.k n * sup1On S (cube4 S n k) H ≤ η →
      Cr * (η + γ₀) ≤ 1 →
    ∀ rZ : ℝ, Cr * (sp S.L S.k j / sp S.L S.k n) * (η + γ₀) < rZ →
    ∀ {ι : Type} [Fintype ι] (ζ : ι → Site (SequenceAverages.N0 S) → ℝ), (∀ i y, 0 ≤ ζ i y) →
      (∀ y, ∑ i, ζ i y = 1) →
      SmallFamily Q Z j (hjn.trans (Nat.le_of_succ_le hn)) rZ (fun x => expMul (aC S) (fldL S ζ H x) U) := by
  classical
  obtain ⟨Cr, hCr, hCS⟩ := cube_real_small_phi G hG hGc R₀ P₀ hP₀
  refine ⟨Cr, hCr, ?_⟩
  intro S Q hSL hSame hϱ hM n hn k j hj1 hjn m hjm hmn Z hZm hZ4 Θ hΘG hΘK h H hhl hHl U hU η γ₀ hη hγ₀
    hhs hHs hC1 rZ hrZ ι _ ζ hζ0 hζ1 t ht
  -- the coefficient `φ_x = Σ_i x_iζ_i` and the form `𝐀_{φ_x}`
  set Aℓ : (ι → ℝ) → Form1 N (SequenceAverages.N0 S) :=
    fun x => cubeAp S n k Θ (fun ν y => ((∑ i, x i * ζ i y : ℝ) : ℂ) • H ν y) with hAℓ
  have hfl : ∀ x : ι → ℝ, fldL S ζ H x = fun ν y => ((∑ i, x i * ζ i y : ℝ) : ℂ) • H ν y :=
    fun x => funext fun μ => funext fun y => fldL_apply S ζ H x μ y
  -- `|φ_x| ⩽ 2` near `t·1`
  have hφ : ∀ x : ι → ℝ, dist x (t • (1 : ι → ℝ)) < 1 → ∀ y, |∑ i, x i * ζ i y| ≤ 2 := fun x hx y => by
    have hxi : ∀ i, |x i - t| ≤ 1 := fun i => by
      have h1 := (dist_le_pi_dist x (t • (1 : ι → ℝ)) i).trans hx.le
      rw [Real.dist_eq] at h1
      simpa using h1
    have e : ∑ i, x i * ζ i y = t + ∑ i, (x i - t) * ζ i y := by
      have e1 : ∑ i, (x i - t) * ζ i y = ∑ i, x i * ζ i y - t * ∑ i, ζ i y := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e1, hζ1 y]; ring
    have hs : |∑ i, (x i - t) * ζ i y| ≤ 1 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i, |(x i - t) * ζ i y| ≤ ∑ i, ζ i y := Finset.sum_le_sum fun i _ => by
            rw [abs_mul, abs_of_nonneg (hζ0 i y)]
            exact mul_le_of_le_one_left (hζ0 i y) (hxi i)
        _ = 1 := hζ1 y
    rw [e]
    have ht' : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
    exact (abs_add_le _ _).trans (by linarith only [ht', hs])
  -- the data are of class `C¹`
  have hAc : ContDiff ℝ 1 Aℓ := by
    refine contDiff_pi.2 fun μ => contDiff_pi.2 fun y => ?_
    show ContDiff ℝ 1 (fun x : ι → ℝ => cubeAp S n k Θ (fun ν y' => ((∑ i, x i * ζ i y' : ℝ) : ℂ) • H ν y') μ y)
    unfold cubeAp
    split_ifs
    · have h1 : ContDiff ℝ 1 (fun x : ι → ℝ => ∑ i, x i * ζ i y) :=
        ContDiff.sum fun i _ => (contDiff_apply ℝ (fun _ : ι => ℝ) i).mul contDiff_const
      have h2 : ContDiff ℝ 1 (fun x : ι → ℝ => (((∑ i, x i * ζ i y : ℝ) : ℂ) • H μ y)) :=
        (Complex.ofRealCLM.contDiff.comp h1).smul contDiff_const
      unfold Ad
      exact (contDiff_const.mul h2).mul contDiff_const
    · exact contDiff_const
  obtain ⟨-, hanal⟩ := hCS S Q hSL hSame hϱ hM hn k hj1 hjn hjm hmn hZm hZ4 Θ hΘG hΘK h H hhl hHl U hU hη hγ₀ hhs hHs
    hC1 rZ hrZ (fun y => ∑ i, (t • (1 : ι → ℝ)) i * ζ i y) (hφ _ (by rw [dist_self]; exact one_pos))
  have hB : AnalyticAt ℂ (fun A => boxB Q Z j (hjn.trans (Nat.le_of_succ_le hn)) h A) (Aℓ (t • (1 : ι → ℝ))) :=
    hanal.comp (analyticAt_const.prod analyticAt_id)
  refine ⟨Θ, fun x => boxB Q Z j (hjn.trans (Nat.le_of_succ_le hn)) h (Aℓ x),
    ((hB.contDiffAt (n := 1)).restrict_scalars ℝ).comp _ hAc.contDiffAt, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (t • (1 : ι → ℝ)) one_pos] with x hx
  rw [hfl x]
  exact (hCS S Q hSL hSame hϱ hM hn k hj1 hjn hjm hmn hZm hZ4 Θ hΘG hΘK h H hhl hHl U hU hη hγ₀ hhs hHs
    hC1 rZ hrZ (fun y => ∑ i, x i * ζ i y) (hφ x hx)).1

end RetainedSmallField
end CoreLean
