module

public import CoreLean.LR1
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.WilsonLoop.Core.RetainedSupportUniv
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:restriction`, LR4: the gauges of the condition (i) on the restriction

Proof of `lem:restriction`: "If `j' = j` it [a box `□` of the condition (i) for `X`] is one of the boxes of the condition
for `Y`, its image lying in `X ⊂ Y`. [...] the condition (i) for `Y` gives a gauge transformation on `□'` in which
`U = e^{ia₀A}` with `a_{j'}‖A‖_∞` and `a_{j'}²‖∇_{id}A‖_∞` at most `(s_{□'}/a_{j'})B_rα₀`. Since `s_□ ≥ Ma_j`, we have
`s_{□'} ≤ s_□ + 2Ma_{j'} ≤ 3λ⁻¹s_□`, and therefore [...] the condition (i) with `3λα₀` on `□`." A gauge of a box `□'`
whose fine sites contain those of `□` is, on `□`, a gauge of `□` for any field which agrees with the given one on the
bonds of `□` (`boxGauge_of_sub`); the bonds of a box of the condition (i) for `X` are bonds of `X`
(`box_bond_mem`); the bounds of `□'` give those of `□` by `RestrictionArith` (`box_gauge_finer`).
* `box_site_mem`, `box_bond_mem`, `boxGauge_of_sub`, `parentBox_fineSites`, `box_gauge_same`, `box_gauge_finer`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

variable (S : SeqDom)

/-- The fine sites of a box of the condition (i) for `X` lie in `X`. -/
theorem box_site_mem {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} {B : CoverGridBox} (hB : PairBox S X j B)
    {x : CoverSite} (hx : x ∈ B.fineSites (boxWidth S j) 0) :
    reduceCover (SequenceAverages.N0 S) x ∈ fineSet S X := by
  show S.ef (reduceCover (SequenceAverages.N0 S) x) ∈ X
  rw [minimalOrbit_coverProjection_reduce]
  exact hB.2 _ (minimalOrbit_coverBox_mem_of_fine S B hx)

/-- The bonds of a box of the condition (i) for `X` are bonds of `X`. -/
theorem box_bond_mem {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} {B : CoverGridBox} (hB : PairBox S X j B)
    {μ : Fin 4} {x : CoverSite} (hx : x ∈ B.fineSites (boxWidth S j) 0)
    (hx' : x + coverUnit μ ∈ B.fineSites (boxWidth S j) 0) :
    reduceCover (SequenceAverages.N0 S) x ∈ bondsOf (fineSet S X) μ := by
  refine ⟨box_site_mem S hB hx, ?_⟩
  have := box_site_mem S hB hx'
  rwa [reduceCover_add, reduceCover_unit] at this

/-- **A gauge of a larger box is a gauge of a smaller one**, for a field which agrees on its bonds, with the bounds
converted by `hK₁`, `hK₂`. -/
theorem boxGauge_of_sub {U U' : Config N (SequenceAverages.N0 S)} {j j' : ℕ} {B B' : CoverGridBox} {K K' : ℝ}
    (hsub : B.fineSites (boxWidth S j) 0 ⊆ B'.fineSites (boxWidth S j') 0)
    (hU : ∀ μ x, x ∈ B.fineSites (boxWidth S j) 0 → x + coverUnit μ ∈ B.fineSites (boxWidth S j) 0 →
      U' μ (reduceCover (SequenceAverages.N0 S) x) = U μ (reduceCover (SequenceAverages.N0 S) x))
    (hK₁ : ∀ t : ℝ, sp S.L S.k j' * t ≤ K' → sp S.L S.k j * t ≤ K)
    (hK₂ : ∀ t : ℝ, sp S.L S.k j' ^ 2 * t ≤ K' → sp S.L S.k j ^ 2 * t ≤ K)
    (h : BoxGauge (G := G) S U j' B' K') : BoxGauge (G := G) S U' j B K := by
  obtain ⟨v, A, hv, hrel, hA, hDA⟩ := h
  refine ⟨v, A, fun x hx => hv x (hsub hx), fun μ x hx hx' => ?_, fun μ x hx hx' => hK₁ _ (hA μ x (hsub hx)
    (hsub hx')), fun μ ν x h1 h2 h3 h4 => hK₂ _ (hDA μ ν x (hsub h1) (hsub h2) (hsub h3) (hsub h4))⟩
  rw [hU μ x hx hx']
  exact hrel μ x (hsub hx) (hsub hx')

/-- The fine sites of `□` are fine sites of `□'`. -/
theorem parentBox_fineSites {j j' h : ℕ} (hjj : j ≤ j') (hΛ : S.L ^ (j' - j) = 2 * h + 1) (B : CoverGridBox) :
    B.fineSites (boxWidth S j) 0 ⊆ (parentBox h B).fineSites (boxWidth S j') 0 := by
  intro x hx
  rw [← minimiser_coverBox_iff_fineSites S _ _ _ (boxWidth_odd S j')]
  rw [← minimiser_coverBox_iff_fineSites S _ _ _ (boxWidth_odd S j)] at hx
  rw [boxWidth_parent S hjj hΛ]
  exact parentBox_contains (a0 S) (a0_pos S) h _ B hx

/-- **The gauges of (i) at the same scale.** -/
theorem box_gauge_same {X Y : Set (Tor (ellT S.L S.mT))} (hXY : X ⊆ Y) {j : ℕ} {Br α₀ : ℝ}
    {U U' : Config N (SequenceAverages.N0 S)} (hU : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → U' μ x = U μ x)
    (h : ∀ B, PairBox S Y j B → BoxGauge (G := G) S U j B (boxSide S j B / sp S.L S.k j * Br * α₀)) :
    ∀ B, PairBox S X j B → BoxGauge (G := G) S U' j B (boxSide S j B / sp S.L S.k j * Br * α₀) := by
  intro B hB
  refine boxGauge_of_sub S subset_rfl (fun μ x hx hx' => hU μ _ (box_bond_mem S hB hx hx'))
    (fun _ ht => ht) (fun _ ht => ht) (h B ⟨hB.1, fun z hz => hXY (hB.2 z hz)⟩)

/-- **The gauges of (i) at a finer scale**, with the constant `3λα₀`. -/
theorem box_gauge_finer {X Y : Set (Tor (ellT S.L S.mT))} (hXY : X ⊆ Y) {j j' : ℕ} (hjj : j < j')
    (hj'k : j' ≤ S.k) (hY : IsCubeUnion S (gridSide S (S.L ^ S.mM) j') Y) {Br α₀ : ℝ} (hBr : 0 ≤ Br * α₀)
    {U U' : Config N (SequenceAverages.N0 S)} (hU : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → U' μ x = U μ x)
    (h : ∀ B, PairBox S Y j' B → BoxGauge (G := G) S U j' B (boxSide S j' B / sp S.L S.k j' * Br * α₀)) :
    ∀ B, PairBox S X j B → BoxGauge (G := G) S U' j B
      (boxSide S j B / sp S.L S.k j * Br * (3 * (sp S.L S.k j / sp S.L S.k j') * α₀)) := by
  intro B hB
  obtain ⟨hh, hΛ⟩ : ∃ hh : ℕ, S.L ^ (j' - j) = 2 * hh + 1 := S.L_odd.pow
  have hj'k' : S.mM + j' ≤ S.mT + S.k := by have := S.mM_le; omega
  obtain ⟨hB', hside⟩ := parentBox_pairBox S hjj hΛ hj'k' hXY hY hB
  obtain ⟨hs1, hs20⟩ := boxSide_bounds S hB
  have haj := Lattices.sp_pos (k := S.k) S.Lpos j
  have haj' := Lattices.sp_pos (k := S.k) S.Lpos j'
  have hM : (0 : ℝ) < ((S.L ^ S.mM : ℕ) : ℝ) := by have := S.Lpos; positivity
  have hgj : gridSide S (S.L ^ S.mM) j = ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k j := rfl
  have hgj' : gridSide S (S.L ^ S.mM) j' = ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k j' := rfl
  have hlam : (S.L : ℝ) * sp S.L S.k j ≤ sp S.L S.k j' := by
    have e : sp S.L S.k (j + 1) = (S.L : ℝ) * sp S.L S.k j := by simp only [Lattices.sp, pow_succ]; ring
    rw [← e]
    unfold sp; gcongr
    all_goals first | omega | exact (eta_pos S.Lpos).le | exact_mod_cast S.Lpos
  have hL2 : (2 : ℝ) ≤ S.L := by have := S.three_le_L; exact_mod_cast (by omega : 2 ≤ S.L)
  have hs' := (Restriction.box_sides (M := ((S.L ^ S.mM : ℕ) : ℝ)) hL2 hM haj hlam
    hs1 (hs20.trans_eq (by rw [hgj]; ring)) (hside.trans_eq (by rw [hgj']; ring))).1
  have hs0 : 0 ≤ boxSide S j B := le_trans (by rw [hgj]; positivity) hs1
  have hlam1 : sp S.L S.k j / sp S.L S.k j' ≤ 1 := by rw [div_le_one haj']; nlinarith
  have hlam0 : 0 ≤ sp S.L S.k j / sp S.L S.k j' := (div_pos haj haj').le
  have hs'0 : 0 ≤ boxSide S j' (parentBox hh B) := by
    have := (boxSide_bounds S hB').1; rw [hgj'] at this; nlinarith
  refine boxGauge_of_sub S (parentBox_fineSites S hjj.le hΛ B) (fun μ x hx hx' => hU μ _ (box_bond_mem S hB hx hx'))
    (fun t ht => ?_) (fun t ht => ?_) (h _ hB')
  · have r := (Restriction.restriction_gauge (nDA := 0) haj haj' hBr hs' (ht.trans_eq (by ring))
      (by simp only [mul_zero]; positivity)).1
    calc sp S.L S.k j * t ≤ 3 * (sp S.L S.k j / sp S.L S.k j') * (boxSide S j B / sp S.L S.k j) * (Br * α₀) := r
      _ = _ := by ring
  · have r := (Restriction.restriction_gauge (nA := 0) haj haj' hBr hs'
      (by simp only [mul_zero]; positivity) (ht.trans_eq (by ring))).2
    have hq : 0 ≤ boxSide S j B / sp S.L S.k j * (Br * α₀) := mul_nonneg (div_nonneg hs0 haj.le) hBr
    calc sp S.L S.k j ^ 2 * t ≤ 3 * (sp S.L S.k j / sp S.L S.k j') ^ 2 * (boxSide S j B / sp S.L S.k j) * (Br * α₀) := r
      _ ≤ 3 * (sp S.L S.k j / sp S.L S.k j') * (boxSide S j B / sp S.L S.k j) * (Br * α₀) := by
        have : (sp S.L S.k j / sp S.L S.k j') ^ 2 ≤ sp S.L S.k j / sp S.L S.k j' := by nlinarith
        nlinarith
      _ = _ := by ring

end RetainedSmallField
end CoreLean

end
