module

public import CoreLean.BoxFunction5
public import CoreLean.BoxDivision1
public import CoreLean.BoxData2
public import CoreLean.BoxTerms2

@[expose] public section

/-! # `lem:box-terms`(ii): the bound of the term of a box

BALABAN_CORE.tex (`959793639893`), `lem:box-terms`(ii): "Let `d` be the `ℓ¹`-distance from `X` to the set of the ends
of the bonds of `Z` at which `δ𝐀` does not vanish. Then `|𝖳^Z| ⩽ (2C₂₀/(ρ_d𝗆))S_𝖥hα'₂e^{−δ₆max{0, d/a_j − 3}}`", with
the proof: "By Lemma `lem:box-function`(iii) with `q = 1` at `B'' = B^Z`, whose norm is at most `r`,
`|𝖳^Z| ⩽ (C₂₀/𝗆)S_𝖥e^{−δ₆dist(X, supp δB^Z)/a_j}‖δB^Z‖_∞`. If `δB^Z(c) ≠ 0` for a bond `c` of a layer `i`, then `δ𝐀`
does not vanish at a bond of `𝖡_c` …; so the ends of `c` are at an `ℓ¹`-distance of at least `d − 3a_j` from `X`."

Here `𝖳^Z = D𝖥̃^Z(B^Z)[δB^Z]` for a term `𝖥 = 𝐄(X, ·, z)`, with `B^Z = boxB(𝐀)` and `δB^Z = DB^Z(𝐀)[δ𝐀]` as
`𝔤^c`-valued data (`projL`). The hypotheses of `lem:box-data` are in the unit `a_j` on the bonds of `Z` (`a_j‖𝐀‖ ⩽ α`,
`a_j‖δ𝐀‖ ⩽ α'`, `a_j‖𝔥‖ ⩽ γ`; the core's `hα₂`, `hα'₂`, and `hC₁₇Mα'₀`), and the core's `C_bthα_* ⩽ 𝗆` is here
`K₀(α + γ) ⩽ c₂₀𝗆`, which places `B^Z` in the polydisc of `eq:box-derivatives` (`boxB_sizes`). The distance is that of
`eq:near-derivatives`, `ℓ^∞` from the first ends in the unit `a_j` (`supportDist`): `δ𝐀` vanishes at the bonds whose
first end is at a distance of less than `d` from `X`, and then `δB^Z(c) ≠ 0` only if the first end of `c` is at a
distance of at least `d − (3/2)a_j` from `X` (`boxB_deriv_far`), so that `supportDist ⩾ max{0, d/a_j − 3/2}`; the bound
is that of the core with `‖δB^Z‖_∞ ⩽ K₀α'` and `3/2` in place of `3`.
* `box_terms_ii`. -/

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
/-- **`lem:box-terms`(ii)** (see the module documentation). -/
theorem box_terms_ii (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a c₀ K₀ c₂₀ C₂₀ : ℝ, 0 < a ∧ 0 < c₀ ∧ 0 ≤ K₀ ∧ 0 < c₂₀ ∧ 0 < C₂₀ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n j : ℕ} (hnk : n ≤ S.k) (_ : 1 ≤ j) (hjn : j ≤ n) {Z : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z →
    ∀ (c : ZoneChart S Q Z j (hjn.trans hnk)) {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
      (∀ z ∈ X, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) n / 2 ≤ dist z w) →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : OldFamily (S := S) Q j α₀ α₁ E₀ κ), ∀ z ∈ S.TL j ∩ X,
    ∀ (h A δA : Form1 N (SequenceAverages.N0 S)), (∀ μ x, A μ x ∈ G.lieC) → (∀ μ x, δA μ x ∈ G.lieC) →
      (∀ μ x, h μ x ∈ G.lieC) →
    ∀ {α γ α' : ℝ}, 0 ≤ γ → 0 < α' → α' ≤ α → α + γ ≤ c₀ → K₀ * (α + γ) ≤ c₂₀ * min α₀ α₁ →
      (∀ μ x, x ∈ bondsOf (fineSet S Z) μ → sp S.L S.k j * ‖A μ x‖ ≤ α) →
      (∀ μ x, x ∈ bondsOf (fineSet S Z) μ → sp S.L S.k j * ‖δA μ x‖ ≤ α') →
      (∀ μ x, x ∈ bondsOf (fineSet S Z) μ → sp S.L S.k j * ‖h μ x‖ ≤ γ) →
    ∀ d : ℝ, (∀ μ x, (∃ y ∈ X, dist (S.ef x) y < d) → δA μ x = 0) →
      ‖fderiv ℂ (nearTerm c T.E X z) (projL hG (boxB Q Z j (hjn.trans hnk) h A))
          (projL hG (fderiv ℂ (boxB Q Z j (hjn.trans hnk) h) A δA))‖ ≤
        C₂₀ / min α₀ α₁ * (E₀ * Real.exp (-κ * linearSize S j X)) * (K₀ * α') *
          Real.exp (-(P₀.δ / 2) * max 0 (d / sp S.L S.k j - 3 / 2)) := by
  classical
  obtain ⟨a, c₂₀, C₂₀, c', rB, ha, hc₂₀, hC₂₀, -, -, hBF⟩ := box_function_term G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c₀, K₀, hc₀, hK₀, hBS⟩ := boxB_sizes G hG hGc R₀ P₀ hP₀
  refine ⟨a, c₀, K₀, c₂₀, C₂₀, ha, hc₀, hK₀, hc₂₀, hC₂₀, ?_⟩
  intro S Q hSL hSame hϱ hM hβd n j hnk hj1 hjn Z hZ c X hXl hfarX α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T z hz h A δA hAC
    hδC hhC α γ α' hγ hα' hα'α hαγ hrad hAb hδb hhb d hδA
  have hj : j ≤ S.k := hjn.trans hnk
  obtain ⟨hhol, -, -, hiii, -⟩ := hBF S Q hSL hSame hϱ hM hβd hnk hj1 hjn hZ c hXl hfarX hα₀ hα₁ hα₀a hα₁a T z hz
  obtain ⟨-, hBl, hBn, hδl, hδn⟩ := hBS S Q hSL hSame hϱ hM hj1 hj hZ h A δA hAC hδC hhC hγ hα' hα'α hαγ hAb hδb hhb
  obtain ⟨-, -, -, -, -, hmT, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hZ
  set B := projL hG (boxB Q Z j hj h A) with hBdef
  set δB := projL hG (fderiv ℂ (boxB Q Z j hj h) A δA) with hδBdef
  have hBr : ‖B‖ ≤ c₂₀ * min α₀ α₁ := by rw [hBdef, norm_projL_of_mem hG hBl]; exact hBn.trans hrad
  have hδr : ‖δB‖ ≤ K₀ * α' := by rw [hδBdef, norm_projL_of_mem hG hδl]; exact hδn
  have hδP := P₀.δ_pos
  have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have hE : 0 ≤ E₀ * Real.exp (-κ * linearSize S j X) :=
    (norm_nonneg _).trans (hhol 0 (by rw [norm_zero]; positivity)).2
  have hS0 : 0 ≤ C₂₀ / min α₀ α₁ * (E₀ * Real.exp (-κ * linearSize S j X)) := by positivity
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
  have hD : max 0 (d / sp S.L S.k j - 3 / 2) ≤ supportDist (zoneT S Q Z j hj) X j δB := by
    refine max_le (supportDist_nonneg _ _ _ _) ?_
    obtain ⟨cb₀, hcb₀⟩ : ∃ cb, δB cb ≠ 0 := by
      by_contra hc; push Not at hc; exact hδ0 (funext hc)
    have hz0 : z ∈ (zoneT S Q Z j hj).TL 0 := SFBounds.T_zero_of_mem (zoneT S Q Z j hj) hz.1
    refine le_csInf ⟨_, ⟨(crd (zoneT S Q Z j hj) 0 z, cb₀), ⟨?_, hcb₀⟩, rfl⟩⟩ ?_
    · show (zoneT S Q Z j hj).ef (crd (zoneT S Q Z j hj) 0 z) ∈ X
      rw [LayerBump.ef_crd0 (zoneT S Q Z j hj) hz0]; exact hz.2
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
  have hexp : Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q Z j hj) X j δB) ≤
      Real.exp (-(P₀.δ / 2) * max 0 (d / sp S.L S.k j - 3 / 2)) :=
    Real.exp_le_exp.2 (by nlinarith only [hD, hδP])
  calc ‖fderiv ℂ (nearTerm c T.E X z) B δB‖
      ≤ C₂₀ / min α₀ α₁ * (E₀ * Real.exp (-κ * linearSize S j X)) *
          Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q Z j hj) X j δB) * ‖δB‖ := h1
    _ ≤ C₂₀ / min α₀ α₁ * (E₀ * Real.exp (-κ * linearSize S j X)) *
          Real.exp (-(P₀.δ / 2) * max 0 (d / sp S.L S.k j - 3 / 2)) * (K₀ * α') := by
        gcongr
    _ = _ := by ring

end RetainedSmallField
end CoreLean

end
