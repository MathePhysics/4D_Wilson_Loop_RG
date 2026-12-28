module

public import CoreLean.BoxTerms8
public import CoreLean.CubeInv5

@[expose] public section

/-! # `lem:cube-terms`(v): the data of `□₀` on the set with two radii

BALABAN_CORE.tex (`959793639893`), proof of `lem:cube-terms`(iii): "By Lemma `lem:box-data`(iii), `‖B‖_∞ ⩽
4LC'₃C₁₇(α₂ + Mα'₀) ⩽ r_o` … A bond of a layer with an end within the `ℓ^∞`-distance `½Ma_n` of the set `X'` … in
`□^{∼4}`, where `B` is the function of Lemma `lem:box-data`(i) for the set `□^{∼4}`, of a norm of at most
`4C'₃C₁₇h(α₂ + Mα'₀) ⩽ c₂₀𝗆`"; and the proof of (v): "where by the proofs of (i) and (iii) the norms which define `𝒫`
are at most half the radii".

`near_data_two`: for `X ⊂ □^{∼3}` and fields `𝐀`, `δ𝐀` with the bounds `eq:near-field` on `□₀` with the number `α`,
`‖𝔥‖_{∞,*} ⩽ γ` and `a_{n+1}‖𝔥‖_{∞,□^{∼4}} ⩽ γ`, `α + γ ⩽ c₀`: the data `B = B^{□₀}(𝐀)` are differentiable in `𝐀`,
have their values and those of `DB[δ𝐀]` in `𝔤^c`, and `‖B‖ ⩽ K(α + γ)`, `‖B‖_{N} ⩽ Kh(α + γ)` on the bonds `N` within
`½Ma_n` of `X` (`nearB_sizes`; `boxB_sizes` for `□^{∼4}`, `boxB_agree` and `sigma_cube0_le`, as in `near_term_point`).
* `near_data_two`. -/

open Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes
  WalkLocal SequenceIndex RetainedGauge BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The data of `□₀` on the set with two radii** (see the module documentation). -/
theorem near_data_two (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (β : ℝ) :
    ∃ c₀ K : ℝ, 0 < c₀ ∧ 0 ≤ K ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ n)
      {X : Set (Tor (ellT S.L S.mT))}, X ⊆ cube3 S n k → 1 ≤ P₀.δ / 4 * (S.L : ℝ) ^ S.mM →
    ∀ (h A δA : Form1 N (SequenceAverages.N0 S)), (∀ μ x, A μ x ∈ G.lieC) → (∀ μ x, δA μ x ∈ G.lieC) →
      (∀ μ x, h μ x ∈ G.lieC) →
    ∀ {α γ : ℝ}, 0 < α → 0 ≤ γ → α + γ ≤ c₀ →
      sp S.L S.k n * sup1On S (cube0 S n k) A ≤ α →
      sp S.L S.k n ^ 2 * supGradOn S (cube0 S n k) (fun _ _ => 1) A ≤ α →
      sp S.L S.k n ^ 2 * holderGradOn S (cube0 S n k) n (fun _ _ => 1) β A ≤ α →
      sp S.L S.k n * sup1On S (cube0 S n k) δA ≤ α →
      sp S.L S.k n ^ 2 * supGradOn S (cube0 S n k) (fun _ _ => 1) δA ≤ α →
      sp S.L S.k n ^ 2 * holderGradOn S (cube0 S n k) n (fun _ _ => 1) β δA ≤ α →
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
        (fun _ => 1) h ≤ γ →
      sp S.L S.k (n + 1) * sup1On S (cube4 S n k) h ≤ γ →
      DifferentiableAt ℂ (boxB Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)) h) A ∧
      (∀ cb, boxB Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)) h A cb ∈ G.lieC) ∧
      (∀ cb, fderiv ℂ (boxB Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)) h) A δA cb ∈ G.lieC) ∧
      ‖boxB Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)) h A‖ ≤ K * (α + γ) ∧
      ‖restrictBonds (nearBonds (zoneT S Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn))) X
          (gridSide S (S.L ^ S.mM) n / 2)) (boxB Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)) h A)‖ ≤
        K * (sp S.L S.k j / sp S.L S.k n) * (α + γ) := by
  classical
  have hh₀ : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨c₀N, K₀N, hc₀N, hK₀N, hSZ⟩ := nearB_sizes G hG hGc (hS R₀) hh₀ β
  obtain ⟨c₀B, K₀B, hc₀B, hK₀B, hBS⟩ := boxB_sizes G hG hGc R₀ P₀ hP₀
  set Pn := ‖lieCProj hG‖ with hPndef
  have hPn : 0 ≤ Pn := norm_nonneg _
  refine ⟨min c₀N c₀B, (Pn + 1) * (K₀B + K₀N), lt_min hc₀N hc₀B, by positivity, ?_⟩
  intro S Q hSL hSame hϱ hM n hn k j hj1 hjn X hX3 hδM h A δA hA hδA hh α γ hα hγ hαγ hA1 hA2 hA3 hd1 hd2 hd3 hland
    hhs
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hj : j ≤ S.k := hjn.trans hnk
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  set hr := sp S.L S.k j / sp S.L S.k n with hrdef
  have hr0 : 0 < hr := div_pos hspj hspn
  have hr1 : hr ≤ 1 := (div_le_one hspn).2 (Lattices.SeqDom.sp_mono S hjn)
  -- the setting
  have hSh : hS S = hS R₀ := by change (S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
  have e_R₂ : Q.P.R₂ = P₀.R₂ := hSame.2.2.1
  have hP₀' := hP₀
  obtain ⟨-, -, hR₂, -, -, -, -⟩ := hP₀'
  have hR₂2 : 2 ≤ Q.P.R₂ := by
    rw [e_R₂]; exact le_trans (by norm_num) (le_trans (Nat.le_add_left 6 _) hR₂)
  obtain ⟨-, -, -, -, -, hmT, -⟩ := near_setting_facts R₀ P₀ hP₀ S Q hSL hSame hϱ hM hn k hj
  have h0j := cube0_isCubeUnion_lower S hn k hj1 (by omega)
  have h4j := cube4_isCubeUnion_lower S hn k hj1 (by omega)
  obtain ⟨hcol0, hRM0, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj h0j
  obtain ⟨hcol4, hRM4, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj h4j
  -- the data of `□₀`
  obtain ⟨hd0, hBl, hBn, hδl, -⟩ := hSZ S Q hSh hR₂2 hM hϱ hmT n hn k j hj hjn h A δA hA hδA hh hγ hα le_rfl
    (hαγ.trans (min_le_left _ _)) hA1 hA2 hA3 hd1 hd2 hd3 hland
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
  have hhb : ∀ μ x, x ∈ bondsOf (fineSet S (cube4 S n k)) μ → sp S.L S.k j * ‖h μ x‖ ≤ hr * γ := fun μ x hx => by
    have h1 : ‖h μ x‖ ≤ sup1On S (cube4 S n k) h :=
      le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S (cube4 S n k)) q.1)
        (f := fun q => ‖h q.1 q.2‖) (a := (μ, x)) hx
    have h2 : sp S.L S.k n * ‖h μ x‖ ≤ γ := by
      have := mul_le_mul_of_nonneg_left h1 hspn.le
      have h3 : sp S.L S.k n * sup1On S (cube4 S n k) h ≤ sp S.L S.k (n + 1) * sup1On S (cube4 S n k) h :=
        mul_le_mul_of_nonneg_right (Lattices.SeqDom.sp_mono S (Nat.le_succ n)) (supOn_nonneg fun _ => norm_nonneg _)
      linarith only [this, h3, hhs]
    rw [hrdef, div_mul_eq_mul_div, le_div_iff₀ hspn]
    nlinarith only [h2, hspj]
  have hcB' : hr * α + hr * γ ≤ c₀B := by
    have := hαγ.trans (min_le_right _ _)
    nlinarith only [this, hr0, hr1, hα, hγ]
  obtain ⟨hd4, -, hn4, -, -⟩ := hBS S Q hSL hSame hϱ hM hj1 hj h4j h A δA hA hδA hh (by positivity)
    (by positivity : 0 < hr * α) le_rfl hcB' (hb04 A hA1) (hb04 δA hd1) hhb
  -- the norm near `X`
  have hσB := sigma_cube0_le Q hM hn k hj1 hjn hX3 hδM (boxB Q (cube0 S n k) j hj h A) (boxB Q (cube4 S n k) j hj h A)
    (fun cb hq hr₀ hr₄ => (boxB_agree Q (cube0 S n k) (cube4 S n k) hj h A δA hcol0 hRM0 hcol4 hRM4 hd0 hd4 cb.val
      cb.2 hq hr₀ hr₄).1)
  have hXp : X ⊆ zPlus S X j := fun x hx => ⟨x, hx, by rw [dist_self]; positivity⟩
  have hres : ‖restrictBonds (nearBonds (zoneT S Q (cube0 S n k) j hj) X (gridSide S (S.L ^ S.mM) n / 2))
      (boxB Q (cube0 S n k) j hj h A)‖ ≤ (Pn + 1) * (K₀B + K₀N) * hr * (α + γ) := by
    -- the restriction of `𝔤^c`-valued data has the norm of the restriction of its projection
    have hrl : ∀ (Nb : Set (LBond (zoneT S Q (cube0 S n k) j hj))),
        ‖restrictBonds Nb (boxB Q (cube0 S n k) j hj h A)‖ =
          ‖restrictBonds Nb (projL hG (boxB Q (cube0 S n k) j hj h A))‖ := fun Nb => by
      rw [restrictBonds_projL]
      refine (norm_projL_of_mem hG fun cb => ?_).symm
      unfold restrictBonds
      split_ifs
      · exact hBl cb
      · exact (G.lieCSubmodule hG).zero_mem
    have h1 := norm_restrictBonds_mono (projL hG (boxB Q (cube0 S n k) j hj h A))
      (nearBonds_mono (zoneT S Q (cube0 S n k) j hj) hXp (gridSide S (S.L ^ S.mM) n / 2))
    have h2 : ‖restrictBonds (nearBonds (zoneT S Q (cube0 S n k) j hj) (zPlus S X j)
        (gridSide S (S.L ^ S.mM) n / 2)) (projL hG (boxB Q (cube0 S n k) j hj h A))‖ ≤
        nearSigma Q (cube0 S n k) hj X n P₀.δ (projL hG (boxB Q (cube0 S n k) j hj h A)) := by
      unfold nearSigma
      have := mul_nonneg (Real.exp_pos (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) n / 2 / sp S.L S.k j))).le
        (norm_nonneg (projL hG (boxB Q (cube0 S n k) j hj h A)))
      linarith only [this]
    have h3 : Pn * ‖boxB Q (cube4 S n k) j hj h A‖ + hr * (Pn * ‖boxB Q (cube0 S n k) j hj h A‖) ≤
        (Pn + 1) * (K₀B + K₀N) * hr * (α + γ) := by
      have a1 : Pn * ‖boxB Q (cube4 S n k) j hj h A‖ ≤ Pn * (K₀B * (hr * α + hr * γ)) :=
        mul_le_mul_of_nonneg_left hn4 hPn
      have a2 : hr * (Pn * ‖boxB Q (cube0 S n k) j hj h A‖) ≤ hr * (Pn * (K₀N * (α + γ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBn hPn) hr0.le
      have a3 : 0 ≤ (K₀B + K₀N) * hr * (α + γ) := by positivity
      have e : Pn * (K₀B * (hr * α + hr * γ)) + hr * (Pn * (K₀N * (α + γ))) + (K₀B + K₀N) * hr * (α + γ) =
          (Pn + 1) * (K₀B + K₀N) * hr * (α + γ) := by ring
      linarith only [a1, a2, a3, e]
    rw [hrl]
    linarith only [h1, h2, hσB, h3]
  refine ⟨hd0, hBl, hδl, ?_, ?_⟩
  · refine hBn.trans ?_
    have : K₀N * (α + γ) ≤ (Pn + 1) * (K₀B + K₀N) * (α + γ) := by
      have hαγ0 : 0 ≤ α + γ := by positivity
      have e : (Pn + 1) * (K₀B + K₀N) * (α + γ) = K₀N * (α + γ) + (Pn * K₀N + (Pn + 1) * K₀B) * (α + γ) := by ring
      have h0 : 0 ≤ (Pn * K₀N + (Pn + 1) * K₀B) * (α + γ) := by positivity
      linarith only [e, h0]
    exact this
  · refine hres.trans (le_of_eq ?_)
    ring

end RetainedSmallField
end CoreLean

end
