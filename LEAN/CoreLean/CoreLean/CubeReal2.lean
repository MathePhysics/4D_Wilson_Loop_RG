module

public import CoreLean.BoxTerms1
public import CoreLean.CubeReal1

@[expose] public section

/-! # `lem:cube-terms`(ii): the configurations are small on the box

BALABAN_CORE.tex (`959793639893`), `lem:cube-terms`(ii): "If `𝐔` is a gauge field and `𝓗` has its values in `𝔤`,
then for `t ∈ [0, 1]` and real `τ` with `|τ| ⩽ 1` the gauge field `e^{ia₀(t + τζ_□)𝓗}𝐔` on the bonds of `Z` is small on
`Z` in the gauge `Θ`", with the proof: "`a_n‖𝐀'_t + τδ𝐀‖_∞ ⩽ 6η ⩽ α₂`. By Lemma `lem:box-terms`(i) the gauge field on
the right is small on `Z` in the trivial gauge, with the function `B^Z(𝐀'_t + τδ𝐀)`; so the gauge field
`e^{ia₀(t + τζ_□)𝓗}𝐔` is small on `Z` in the gauge `Θ`, with this function."

`cube_real_small`: with `Θ` with values in `G`, `𝔥` and `𝓗` with values in `𝔤`, `𝐔^Θ = e^{ia₀𝔥}` on the bonds of
`□^{∼4}`, the bounds of `cube_box_term`, `C_r(η + γ₀) ⩽ 1`, and a radius `r_Z > C_rh(η + γ₀)`: the configuration
`e^{ia₀(t + τζ_□)𝓗}𝐔` is small on `Z` with the radius `r_Z` in the gauge `Θ`, with the data `B^Z(t𝐀' + τδ𝐀)`. The
transform by `Θ` agrees with the moved configuration `e^{ia₀A(t𝐀' + τδ𝐀)}` of `box_terms_i` at the bonds of `Z`
(`cube_real_bond`), and the layer data read the bonds of `Z` only (`support_layerData_local`).
* `cube_real_small`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes
  WalkLocal SequenceIndex RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The configuration `e^{ia₀(t + τζ_□)𝓗}𝐔` is small on the box in the gauge `Θ`** (see the module
documentation). -/
theorem cube_real_small (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ Cr : ℝ, 0 < Cr ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → 6 ≤ S.L ^ S.mM →
    ∀ {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {cζ : ℝ}
      (ζ : Site (SequenceAverages.N0 S) → ℝ), CubeZetaHyp S n k cζ ζ → ∀ {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ n) {m : ℕ}
      (hjm : j ≤ m) (hmn : m ≤ n) {Z : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) m) Z → Z ⊆ cube4 S n k →
    ∀ (Θ : Site (SequenceAverages.N0 S) → Matˣ), (∀ x, Θ x ∈ G.carrier) →
      (∀ x ∈ fineSet S (cube0 S n k), Θ x ∈ G.complexified) →
      (∀ x ∈ fineSet S (cube0 S n k), ∀ Z : Mat, ‖Ad (Θ x) Z‖ ≤ 3 * ‖Z‖) →
    ∀ (h H : Form1 N (SequenceAverages.N0 S)), (∀ μ x, h μ x ∈ G.lie) → (∀ μ x, H μ x ∈ G.lie) →
    ∀ (U : Config N (SequenceAverages.N0 S)),
      (∀ μ x, x ∈ bondsOf (fineSet S (cube4 S n k)) μ → U.gauge Θ μ x = expU ((Complex.I * aC S) • h μ x)) →
    ∀ {η γ₀ : ℝ}, 0 < η → 0 ≤ γ₀ →
      sp S.L S.k (n + 1) * sup1On S (cube4 S n k) h ≤ γ₀ → sp S.L S.k n * sup1On S (cube4 S n k) H ≤ η →
      Cr * (η + γ₀) ≤ 1 →
    ∀ rZ : ℝ, Cr * (sp S.L S.k j / sp S.L S.k n) * (η + γ₀) < rZ →
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ τ : ℝ, |τ| ≤ 1 →
      SmallInGauge Q Z j (hjn.trans (Nat.le_of_succ_le hn)) rZ
        (expMul (aC S) (fun ν y => ((t + τ * ζ y : ℝ) : ℂ) • H ν y) U) Θ
        (boxB Q Z j (hjn.trans (Nat.le_of_succ_le hn)) h
          ((t : ℂ) • cubeAp S n k Θ H + (τ : ℂ) • cubeFieldA S Θ ζ H)) := by
  classical
  obtain ⟨cI, KI, hcI, hKI, hBI⟩ := box_terms_i G hG hGc R₀ P₀ hP₀
  set L : ℝ := (R₀.L : ℝ) with hLdef
  have hL : 0 < L := by rw [hLdef]; exact_mod_cast R₀.Lpos
  refine ⟨max (max 12 (54 * L / cI)) (54 * KI * L) + 1, by positivity, ?_⟩
  intro S Q hSL hSame hϱ hM hM6 n hn k cζ ζ hζ j hj1 hjn m hjm hmn Z hZm hZ4 Θ hΘG hΘC hΘK h H hhl hHl U hU η γ₀ hη hγ₀
    hhs hHs hC1 rZ hrZ t ht τ hτ
  set Cr := max (max 12 (54 * L / cI)) (54 * KI * L) + 1 with hCrdef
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
  have hm1 := le_max_left (max 12 (54 * L / cI)) (54 * KI * L)
  have hm2 := le_max_right (max 12 (54 * L / cI)) (54 * KI * L)
  have hm3 := le_max_left 12 (54 * L / cI)
  have hm4 := le_max_right 12 (54 * L / cI)
  have hC12 : 12 ≤ Cr := by rw [hCrdef]; linarith only [hm1, hm3]
  have hCL : 54 * L / cI ≤ Cr := by rw [hCrdef]; linarith only [hm1, hm4]
  have hCK : 54 * KI * L ≤ Cr := by rw [hCrdef]; linarith only [hm2]
  have hlC : (η + γ₀) ≤ 1 / 12 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 12)]
    nlinarith only [hC12, hC1, hηγ]
  obtain ⟨hAl, hδl, -, hAb, hδb, -⟩ := cube_fields hG hnk k hζ hΘC hΘK
    (fun μ x => G.lie_subset_lieC (hHl μ x)) hHs hM6 hjn
  have hZj : IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z := isCubeUnion_lower S hmk (by omega) hZm
  obtain ⟨hcol, hRM, -, -, -, -, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hZj
  set A := (t : ℂ) • cubeAp S n k Θ H + (τ : ℂ) • cubeFieldA S Θ ζ H with hAdef
  -- the field and the gauge form in the unit `a_j`
  have hht : ‖(t : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
  have hττ : ‖(τ : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hτ
  have hAZ : ∀ μ x, x ∈ bondsOf (fineSet S Z) μ → sp S.L S.k j * ‖A μ x‖ ≤ 6 * hr * η := fun μ x hx => by
    have hx4 : x ∈ bondsOf (fineSet S (cube4 S n k)) μ := ⟨hZ4 hx.1, hZ4 hx.2⟩
    have h1 := hAb μ x
    have h2 := hδb μ x hx4
    have h3 : ‖A μ x‖ ≤ ‖cubeAp S n k Θ H μ x‖ + ‖cubeFieldA S Θ ζ H μ x‖ := by
      show ‖(t : ℂ) • cubeAp S n k Θ H μ x + (τ : ℂ) • cubeFieldA S Θ ζ H μ x‖ ≤ _
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) hht
      · rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) hττ
    have h4 := mul_le_mul_of_nonneg_left h3 hspj.le
    rw [← hrdef] at h1 h2
    nlinarith only [h1, h2, h4]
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
    have e1 : cubeAp S n k Θ H μ x ∈ G.lie := by
      unfold cubeAp
      split_ifs
      · exact GaugeGroup.Ad_mem_lie (G := G) (hΘG x) (hHl μ x)
      · exact G.zero_mem_lie
    have e2 : cubeFieldA S Θ ζ H μ x ∈ G.lie :=
      GaugeGroup.Ad_mem_lie (G := G) (hΘG x) (G.smul_mem_lie (hHl μ x) (ζ x))
    show (t : ℂ) • cubeAp S n k Θ H μ x + (τ : ℂ) • cubeFieldA S Θ ζ H μ x ∈ G.lie
    exact hG.add_mem _ (G.smul_mem_lie e1 t) _ (G.smul_mem_lie e2 τ)
  -- `lem:box-terms`(i)
  have hα : 0 < 6 * hr * η := by positivity
  have hsum : 9 * (6 * hr * η) + hr * γ₀ ≤ 54 * (η + γ₀) := by nlinarith only [hr0, hr1, hη, hγ₀]
  have hsum' : 9 * (6 * hr * η) + hr * γ₀ ≤ 54 * (hr * (η + γ₀)) := by nlinarith only [hr0, hη, hγ₀]
  have hcond : (S.L : ℝ) * (9 * (6 * hr * η) + hr * γ₀) ≤ cI := by
    rw [hSL']
    have h1 : 54 * L / cI * (η + γ₀) ≤ 1 := (mul_le_mul_of_nonneg_right hCL hηγ.le).trans hC1
    rw [div_mul_eq_mul_div, div_le_one hcI] at h1
    nlinarith only [h1, hsum, hL]
  obtain ⟨-, hsmall⟩ := hBI S Q hSL hSame hϱ hM hj1 hj hZj h A (6 * hr * η) (hr * γ₀) (by positivity) hα hcond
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
  -- the transfer to the gauge `Θ`
  refine ⟨hΘG, hs0.2.1, hs0.2.2.1, fun cb hcb => ?_⟩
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
  have e1 := cube_real_bond S n k Θ ζ U h H t τ i x hx4 (hU i x hx4) hsm
  show (expMul (aC S) (fun ν y => ((t + τ * ζ y : ℝ) : ℂ) • H ν y) U).gauge Θ i x =
    (1 : Matˣ) * AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A) i x * (1 : Matˣ)⁻¹
  rw [e1, one_mul, inv_one, mul_one]

end RetainedSmallField
end CoreLean

end
