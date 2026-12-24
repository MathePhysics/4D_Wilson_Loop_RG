module

public import CoreLean.RegMem4

@[expose] public section

/-! # `lem:regular-membership`(i): the gauges on the boxes

BALABAN_CORE.tex (`959793639893`), proof of `lem:regular-membership`, the condition (i): "Let `□` be a box of the
condition … with the longest side `s`. … `□` is a union of cubes of `π^{M₁}_j` and `M' ≔ s/a_j ⩽ 20LM` is a multiple
of `M₁`. The set `□^e` … has its image in `X^e`, and by `eq:regular-membership-units` the lift of `U` has plaquettes of
at most `L³t(a₀/a_j)²` and a current of at most `L³t a_j^{−3}` on it … Proposition `prop:landau-variants` applies to the
box `□` at scale `j` with `L³t` in the place of `α₀`, because `M'L³t ⩽ 20L⁴Mt ⩽ c'₅`. It gives a gauge transformation
`u` … with `U^{u^{−1}} = e^{ia₀A}` … and, on `□`, `a_j‖A‖_∞, a_j²‖∇_{id}A‖_∞ ⩽ B'₂M'L³t` … So `v ≔ u^{−1}` … is a
gauge transformation as in `eq:pair-space-real`."

Here `prop:landau-variants` is the box theorem `RetainedBoxGaugeTheorem hG L m₁ R₁` (the block size `M₁ = L^{m₁}`
and the margin `R₁M₁a_j`), applied to the box `subBox K B` of cells of width `M₁a_j`, `K = M/M₁`, which has the fine
sites of `B` (`subBox_fineSites`); its enlarged fine sites lie in `X^e ⊂ Ω_{j−1}` (`subBox_ext_mem`,
`extSet_subset_Omega`), where the field bounds of the hypothesis (a) give those of the theorem at the unit `a_j`
(`retained_base_cover_field_bounds`). The number `M'` of the theorem is `s/a_j` (`boxSide`).
* `regular_box_gauge`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal WalkFamilies

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The gauges of `def:pair-space`(i) on the boxes of `X` for a field regular on `X^e`** (see the module
documentation). -/
theorem regular_box_gauge {G : GaugeGroup N} (hG : G.LieInput) {L m₁ R₁ : ℕ} (hL3 : 3 ≤ L) (hOdd : Odd L)
    (hSize : 2 ≤ R₁ * L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG L m₁ R₁) :
    ∃ c₅ B₂ : ℝ, 0 < c₅ ∧ 0 ≤ B₂ ∧
    ∀ (S : SeqDom), S.L = L → m₁ ≤ S.mM → S.L * (R₁ * S.L ^ m₁) ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, j ≤ S.k → ∀ {X : Set (Tor (ellT S.L S.mT))}, X ⊆ S.Ω j →
    ∀ (Ue : Config N (SequenceAverages.N0 S)) {t : ℝ}, 0 ≤ t →
      (∀ μ x, x ∈ fineSet S (extSet S X ((R₁ * S.L ^ m₁ : ℕ) * sp S.L S.k j)) →
        x + unit _ μ ∈ fineSet S (extSet S X ((R₁ * S.L ^ m₁ : ℕ) * sp S.L S.k j)) → Ue μ x ∈ G.carrier) →
      RetainedBaseFieldBounds (S := S) hG (fineSet S (extSet S X ((R₁ * S.L ^ m₁ : ℕ) * sp S.L S.k j))) Ue t →
    ∀ B : CoverGridBox, PairBox S X j B → boxSide S j B / sp S.L S.k j * ((S.L : ℝ) ^ 3 * t) ≤ c₅ →
      BoxGauge (G := G) S Ue j B (B₂ * (boxSide S j B / sp S.L S.k j) * ((S.L : ℝ) ^ 3 * t)) := by
  obtain ⟨c₅, B₂, hc₅, hB₂, hG'⟩ := hBox hL3 hOdd hSize
  refine ⟨c₅, B₂, hc₅, hB₂, ?_⟩
  intro S hSL hm₁ hRM j hjk X hXj Ue t ht hUG hField B hB hbudget
  subst hSL
  set Xe := extSet S X ((R₁ * S.L ^ m₁ : ℕ) * sp S.L S.k j) with hXe
  -- the widths
  set w := S.L ^ (m₁ + j) with hwdef
  set K := S.L ^ (S.mM - m₁) with hKdef
  have hwo : Odd w := S.L_odd.pow
  have hKo : Odd K := S.L_odd.pow
  have hwK : w * K = boxWidth S j := by
    simp only [hwdef, hKdef, boxWidth, ← pow_add]
    congr 1; omega
  set B' := subBox K hKo.pos B with hB'def
  have hfine : B'.fineSites w 0 = B.fineSites (boxWidth S j) 0 := by
    rw [hB'def, subBox_fineSites hwo hKo, hwK]
  -- the number `M'`
  obtain ⟨μ₀, -, hμ₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty B.cells
  set M' := K * Finset.univ.sup B.cells * S.L ^ m₁ with hM'def
  have hle : ∀ μ, B'.cells μ * S.L ^ m₁ ≤ M' := fun μ => by
    show K * B.cells μ * S.L ^ m₁ ≤ M'
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Finset.le_sup (Finset.mem_univ μ)))
  have hex : ∃ μ, B'.cells μ * S.L ^ m₁ = M' := ⟨μ₀, by show K * B.cells μ₀ * S.L ^ m₁ = M'; rw [hM'def, hμ₀]⟩
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hM'side : (M' : ℝ) = boxSide S j B / sp S.L S.k j := by
    have e1 : (M' : ℝ) = ((Finset.univ.sup B.cells : ℕ) : ℝ) * ((K * S.L ^ m₁ : ℕ) : ℝ) := by
      rw [hM'def]; push_cast; ring
    have e2 : K * S.L ^ m₁ = S.L ^ S.mM := by
      rw [hKdef, ← pow_add]; congr 1; omega
    rw [e1, e2, boxSide, gridSide, mul_div_assoc, mul_div_cancel_right₀ _ hspj.ne']
  -- the enlarged box lies in `X^e ∩ Ω_{j−1}`
  have hP : ∀ x ∈ B'.fineSites w (R₁ * w),
      reduceCover (SequenceAverages.N0 S) x ∈ fineSet S Xe ∩ S.toDomSeq.Ω (j - 1) := fun x hx => by
    have h1 := subBox_ext_mem S hB hwo hKo hwK (R := R₁) hx
    have e : ((R₁ * w : ℕ) : ℝ) * eta S.L S.k = ((R₁ * S.L ^ m₁ : ℕ) : ℝ) * sp S.L S.k j := by
      simp only [hwdef, sp]; push_cast; ring
    rw [e] at h1
    refine ⟨h1, S.mem_toDomSeq_Ω.mpr ?_⟩
    refine extSet_subset_Omega S hjk hXj ?_ h1
    by_cases hj0 : j = 0
    · subst hj0
      have hR : ((R₁ * S.L ^ m₁ : ℕ) : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by
        exact_mod_cast (Nat.le_mul_of_pos_left _ S.Lpos).trans hRM
      exact mul_le_mul_of_nonneg_right hR (Lattices.sp_pos (k := S.k) S.Lpos 0).le
    · have hspL : sp S.L S.k j = S.L * sp S.L S.k (j - 1) := by
        simp only [sp]
        rw [show j = j - 1 + 1 by omega, pow_succ, Nat.add_sub_cancel]
        ring
      rw [hspL, ← mul_assoc]
      have hR : ((R₁ * S.L ^ m₁ : ℕ) : ℝ) * (S.L : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by
        rw [mul_comm]; exact_mod_cast hRM
      exact mul_le_mul_of_nonneg_right hR (Lattices.sp_pos (k := S.k) S.Lpos (j - 1)).le
  have hLocal := retained_base_cover_field_bounds (S := S) hG ht hField hjk hP
  have hβ : 0 ≤ (S.L : ℝ) ^ 3 * t := by positivity
  have hbud : (M' : ℝ) * ((S.L : ℝ) ^ 3 * t) ≤ c₅ := by rw [hM'side]; exact hbudget
  obtain ⟨v, A, hv, -, hEq, hBounds⟩ := hG' S.k j hjk B' M' hle hex
    (fun i x => Ue i (reduceCover (SequenceAverages.N0 S) x)) ((S.L : ℝ) ^ 3 * t) hβ hbud
    (fun i x hx hx' => hUG i _ (hP x hx).1 (by rw [← reduceCover_step]; exact (hP _ hx').1)) hLocal.1
    (fun i x hx hx' hSix => hLocal.2 i x hx hx' (fun ν hν => ⟨(hSix ν hν).1.swap, (hSix ν hν).2.swap⟩))
  have hPE : B'.fineSites w 0 ⊆ B'.fineSites w (R₁ * w) := B'.fineSites_mono_margin _ (Nat.zero_le _)
  rw [← hM'side]
  refine ⟨fun x => (v x)⁻¹, A, fun x hx => ?_, fun μ x hx hx' => ?_, fun μ x hx _ => ?_,
    fun μ ν x hx hxμ _ _ => ?_⟩
  · rw [← hfine] at hx; exact G.carrier.inv_mem (hv x (hPE hx))
  · rw [← hfine] at hx hx'
    simpa only [_root_.inv_inv] using hEq μ x (hPE hx) (hPE hx')
  · rw [← hfine] at hx
    have := (hBounds μ x hx).1
    linarith only [this]
  · rw [← hfine] at hx
    have h := (hBounds ν x hx).2.1 μ
    have e : Dfw ((a0 S : ℝ) : ℂ) (RelativeAverage.oneC : Config N 8) μ (coverStencil A x ν) 0 =
        ((a0 S : ℂ))⁻¹ • (A ν (x + coverUnit μ) - A ν x) := by
      simp only [Dfw, RelativeAverage.oneC, Ad_one, zero_add, coverStencil_unit, coverStencil_zero]
    rw [e] at h
    linarith only [h]

end RetainedSmallField
end CoreLean

end
