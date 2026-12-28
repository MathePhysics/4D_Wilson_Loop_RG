module

public import CoreLean.BoxFunction6
public import CoreLean.BoxDivision1
public import CoreLean.BoxData2
public import CoreLean.BoxTerms2

@[expose] public section

/-! # `lem:box-terms`(ii) for the action terms

BALABAN_CORE.tex (`959793639893`), `lem:box-terms`(ii) (quoted in `BoxTerms3`) for the function `𝖥 = A(h^{(j)}_z, ·)` of
`lem:box-function` (`box_function_action`): `𝖥̃(B) = A(h^{(j)}_z, W^Z_j(B))`, the set `X' = actSet S j z` on which it
depends, `S_𝖥 = 1600(c₁₅𝗆)²`. The proof is that of `box_terms_ii` with `box_function_action`(iii) in the place of
`box_function_term`(iii); the distance is from `X'`.
* `box_terms_ii_action`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`lem:box-terms`(ii) for the action terms** (see the module documentation). -/
theorem box_terms_ii_action (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a c₀ K₀ c₁₅ c₂₀ C₂₀ : ℝ, 0 < a ∧ 0 < c₀ ∧ 0 ≤ K₀ ∧ 0 < c₁₅ ∧ 0 < c₂₀ ∧ 0 < C₂₀ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n j : ℕ} (hnk : n ≤ S.k) (_ : 1 ≤ j) (hjn : j ≤ n) {Z : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z →
    ∀ (c : ZoneChart S Q Z j (hjn.trans hnk)) (z : Site (SequenceAverages.N0 S)),
      (∀ p ∈ actSet S j z, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) n / 2 ≤ dist p w) →
    ∀ {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (h A δA : Form1 N (SequenceAverages.N0 S)), (∀ μ x, A μ x ∈ G.lieC) → (∀ μ x, δA μ x ∈ G.lieC) →
      (∀ μ x, h μ x ∈ G.lieC) →
    ∀ {α γ α' : ℝ}, 0 ≤ γ → 0 < α' → α' ≤ α → α + γ ≤ c₀ → K₀ * (α + γ) ≤ c₂₀ * min α₀ α₁ →
      (∀ μ x, x ∈ bondsOf (fineSet S Z) μ → sp S.L S.k j * ‖A μ x‖ ≤ α) →
      (∀ μ x, x ∈ bondsOf (fineSet S Z) μ → sp S.L S.k j * ‖δA μ x‖ ≤ α') →
      (∀ μ x, x ∈ bondsOf (fineSet S Z) μ → sp S.L S.k j * ‖h μ x‖ ≤ γ) →
    ∀ d : ℝ, (∀ μ x, (∃ y ∈ actSet S j z, dist (S.ef x) y < d) → δA μ x = 0) →
      ‖fderiv ℂ (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B))) (projL hG (boxB Q Z j (hjn.trans hnk) h A))
          (projL hG (fderiv ℂ (boxB Q Z j (hjn.trans hnk) h) A δA))‖ ≤
        C₂₀ / min α₀ α₁ * (1600 * (c₁₅ * min α₀ α₁) ^ 2) * (K₀ * α') *
          Real.exp (-(P₀.δ / 2) * max 0 (d / sp S.L S.k j - 3 / 2)) := by
  classical
  obtain ⟨a, c₁₅, c₂₀, C₂₀, rB, ha, hc₁₅, hc₂₀, hC₂₀, -, hBF⟩ := box_function_action G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c₀, K₀, hc₀, hK₀, hBS⟩ := boxB_sizes G hG hGc R₀ P₀ hP₀
  refine ⟨a, c₀, K₀, c₁₅, c₂₀, C₂₀, ha, hc₀, hK₀, hc₁₅, hc₂₀, hC₂₀, ?_⟩
  intro S Q hSL hSame hϱ hM hβd n j hnk hj1 hjn Z hZ c z hfarX α₀ α₁ hα₀ hα₁ hα₀a hα₁a h A δA hAC
    hδC hhC α γ α' hγ hα' hα'α hαγ hrad hAb hδb hhb d hδA
  have hj : j ≤ S.k := hjn.trans hnk
  obtain ⟨hhol, -, -, hiii, -⟩ := hBF S Q hSL hSame hϱ hM hβd hnk hj1 hjn hZ c z hfarX hα₀ hα₁ hα₀a hα₁a
  obtain ⟨-, hBl, hBn, hδl, hδn⟩ := hBS S Q hSL hSame hϱ hM hj1 hj hZ h A δA hAC hδC hhC hγ hα' hα'α hαγ hAb hδb hhb
  obtain ⟨-, -, -, -, -, hmT, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hZ
  set B := projL hG (boxB Q Z j hj h A) with hBdef
  set δB := projL hG (fderiv ℂ (boxB Q Z j hj h) A δA) with hδBdef
  have hBr : ‖B‖ ≤ c₂₀ * min α₀ α₁ := by rw [hBdef, norm_projL_of_mem hG hBl]; exact hBn.trans hrad
  have hδr : ‖δB‖ ≤ K₀ * α' := by rw [hδBdef, norm_projL_of_mem hG hδl]; exact hδn
  have hδP := P₀.δ_pos
  have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have hE : 0 ≤ 1600 * (c₁₅ * min α₀ α₁) ^ 2 := by positivity
  have hS0 : 0 ≤ C₂₀ / min α₀ α₁ * (1600 * (c₁₅ * min α₀ α₁) ^ 2) := by positivity
  -- the derivative is that of the order `1`
  have h1 := hiii 1 le_rfl (by norm_num) B hBr (fun _ => δB) 0
  rw [iteratedFDeriv_one_apply, pow_one, Fin.prod_univ_one] at h1
  -- the distance of the support
  by_cases hδ0 : δB = 0
  · rw [hδ0, map_zero, norm_zero]
    have := hK₀; positivity
  have hsp : sp S.L S.k j = (S.L : ℝ) ^ j * eta S.L S.k := rfl
  have he := eta_pos (k := S.k) S.Lpos
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (by exact_mod_cast S.Lpos) j
  have hspj : 0 < sp S.L S.k j := Lattices.sp_pos (k := S.k) S.Lpos j
  have hD : max 0 (d / sp S.L S.k j - 3 / 2) ≤ supportDist (zoneT S Q Z j hj) (actSet S j z) j δB := by
    refine max_le (supportDist_nonneg _ _ _ _) ?_
    obtain ⟨cb₀, hcb₀⟩ : ∃ cb, δB cb ≠ 0 := by
      by_contra hc; push Not at hc; exact hδ0 (funext hc)
    have hz0 : S.ef z ∈ (zoneT S Q Z j hj).TL 0 := Lattices.SeqDom.ef_mem_TL0 S z
    refine le_csInf ⟨_, ⟨(crd (zoneT S Q Z j hj) 0 (S.ef z), cb₀), ⟨?_, hcb₀⟩, rfl⟩⟩ ?_
    · show (zoneT S Q Z j hj).ef (crd (zoneT S Q Z j hj) 0 (S.ef z)) ∈ actSet S j z
      rw [LayerBump.ef_crd0 (zoneT S Q Z j hj) hz0]
      intro μ
      rw [sub_self, Pi.zero_apply, norm_zero]
      have := a0_pos S
      have : (0 : ℝ) ≤ (S.L : ℝ) ^ j := by positivity
      positivity
    rintro _ ⟨⟨x, cb⟩, ⟨hx, hcb⟩, rfl⟩
    have hne : fderiv ℂ (boxB Q Z j hj h) A δA cb ≠ 0 := fun h0 => hcb (by
      rw [hδBdef]; show lieCProj hG (fderiv ℂ (boxB Q Z j hj h) A δA cb) = 0; rw [h0, map_zero])
    have hfar := boxB_deriv_far Q Z hj hmT h A δA hδA cb hne _ hx
    have hdist := WalkFamilies.dist_ef_le_dinf (S := zoneT S Q Z j hj) x (LayerBump.initialFine _ cb)
    rw [LayerBump.ef_initialFine, dist_comm] at hdist
    have hd' : d - 3 / 2 * sp S.L S.k j ≤ (Blocks.dinf x (LayerBump.initialFine _ cb) : ℝ) * eta S.L S.k :=
      hfar.trans_eq hdist
    show d / sp S.L S.k j - 3 / 2 ≤ (Blocks.dinf x (LayerBump.initialFine _ cb) : ℝ) / (S.L : ℝ) ^ j
    rw [show d / sp S.L S.k j - 3 / 2 = (d - 3 / 2 * sp S.L S.k j) / sp S.L S.k j by field_simp,
      div_le_div_iff₀ hspj hLj]
    have h2 := mul_le_mul_of_nonneg_right hd' hLj.le
    have e : (Blocks.dinf x (LayerBump.initialFine _ cb) : ℝ) * eta S.L S.k * (S.L : ℝ) ^ j =
        (Blocks.dinf x (LayerBump.initialFine _ cb) : ℝ) * sp S.L S.k j := by rw [hsp]; ring
    linarith only [h2, e]
  have hexp : Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q Z j hj) (actSet S j z) j δB) ≤
      Real.exp (-(P₀.δ / 2) * max 0 (d / sp S.L S.k j - 3 / 2)) :=
    Real.exp_le_exp.2 (by nlinarith only [hD, hδP])
  calc ‖fderiv ℂ (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B))) B δB‖
      ≤ C₂₀ / min α₀ α₁ * (1600 * (c₁₅ * min α₀ α₁) ^ 2) *
          Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q Z j hj) (actSet S j z) j δB) * ‖δB‖ := h1
    _ ≤ C₂₀ / min α₀ α₁ * (1600 * (c₁₅ * min α₀ α₁) ^ 2) *
          Real.exp (-(P₀.δ / 2) * max 0 (d / sp S.L S.k j - 3 / 2)) * (K₀ * α') := by
        gcongr
    _ = _ := by ring

end RetainedSmallField
end CoreLean

end
