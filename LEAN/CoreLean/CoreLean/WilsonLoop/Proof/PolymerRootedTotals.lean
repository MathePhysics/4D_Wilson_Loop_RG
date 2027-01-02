module

public import CoreLean.WilsonLoop.Proof.CountWeights
import CoreLean.WilsonLoop.Proof.MemberlessQuadruples
public import CoreLean.WilsonLoop.Proof.PolymerRootReduction
public import CoreLean.WilsonLoop.Proof.PolymerVertexSum
import CoreLean.WilsonLoop.Proof.PolymerWeightMajorant
public import CoreLean.WilsonLoop.Proof.StepRootedTotals
import CoreLean.WilsonLoop.Proof.TouchedPolymerSum

/-!
# The rooted totals of the size bound — [WL] `eq:rooted-totals`

The proof of [WL] `thm:size-bound` sums the vertex weights at a cube over the polymer vertices
(the free total `E_α + E_β`) and over the member and occurrence vertices (the dependent total
`E_o`). This file supplies both totals for one choice of the weights.

## Main statements

* `DressedLoopForm.IsDressed.rootedSumLE_polymer_majorant`: at a polymer cube, the majorants of
  all occurring polymer vertices sum to at most `(2 α + 3 ϖ K_box E) L⁴ exp(-κ')`.
* `DressedLoopForm.IsDressed.exists_rootedTotals_of_polymer_le`: the rooted totals of
  `thm:size-bound` for any activities `R` bounded as in `eq:polymer-activity`.

## Implementation notes

The activities `R` before the cluster factors and the cluster majorant `B` are arguments, so the
result applies to every family of evaluations for which these bounds hold. With `α = c_a ρ_k`,
`ϖ = ϖ_k` and `E` a bound of `𝖤_k`, the free total is `E_α + E_β`. A vertex without members has
the amplitude `α` and one with members has the amplitude `ϖ`. The root is moved once, for both
kinds together.

## References

[WL] `eq:polymer-activity`, `eq:count-conditions`, `prop:rooted-sums`(ii)–(v),
`eq:root-reduction`, `thm:size-bound`, `eq:rooted-totals`.
-/

public section

open Finset SimpleGraph
open scoped ENNReal

namespace CoreLean.WilsonLoop.DressedLoopForm.IsDressed

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] [Fintype κ]
  {γ : κ → List (Bond C.size)} {k : ℕ} (hk : k + 1 ≤ C.k)
  {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  (F : DressedLoopForm t γ (d := d)) (P : Finset (Finset (C.pi (k + 1) hk).Idx))
  {Λ : ℝ} (c : DressedLoopConstants Λ) {π : ∀ i, UnitaryRep G (d i)}
  {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
  (B : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℝ) (α ϖ r u κ' E : ℝ)

open Classical in
/-- **[WL] `prop:rooted-sums`(iv) and (v) at a polymer cube**, after `eq:root-reduction`: the
majorants of the occurring polymer vertices whose polymer contains a given cube sum to at most
`(2 α + 3 ϖ K_box E) L⁴ exp(-κ')`. The vertices without members give the first term, those with
members the second. -/
theorem rootedSumLE_polymer_majorant_of_oldSumLE (hF : F.IsDressed π c b a hG)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hΛ : 2 ≤ Λ) (hν : c.ν ≤ 1 / (1.2 * 10 ^ 6 * Λ))
    (hL : 6 * 10 ^ 6 * Λ * unitConstant Λ ≤ C.L) (hr : 10 ≤ r)
    (hκ : (C.L : ℝ) ^ 4 * Real.exp (-κ') ≤ c.ν / (160000 * unitConstant Λ))
    (hu : (6 * Real.exp 1 + 1) * u + 1 / 800 ≤ 1)
    (hB : ∀ M, Cubes.WeightedClusterBound M B (u * #M))
    (hα : 0 ≤ α) (hϖ : 0 ≤ ϖ) (hE : 0 ≤ E)
    {y : TermGroup C γ t.label.ord_le → ℝ≥0∞} (hold : F.OldSumLE c y (ENNReal.ofReal E))
    (hsmall : Real.exp (1 / 50) * boxCount c.ν Λ (unitConstant Λ) C.L C.M * E ≤ 1 / 2) :
    RootedSumLE (fun v : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
      (TermGroup C γ t.label.ord_le) ↦ v.polymer)
      (fun v ↦ .inr v ∈ StepGroup.occurringVertices hk F P)
      (fun v ↦ Cubes.polymerMajorant B 0 c.ν (if v.touched = ∅ then α else ϖ) r u κ'
        v.polymer (v.components.sup id) v.clusters ∅ *
        ∏ W ∈ v.touched, (y W).toReal *
          Real.exp (1 / 60 + c.ν / 64 + 3 / 64 * c.ν * W.2.size))
      ((2 * α + 3 * ϖ * (boxCount c.ν Λ (unitConstant Λ) C.L C.M * E)) *
        ((C.L : ℝ) ^ 4 * Real.exp (-κ'))) := by
  have hΛ₁ : 1 ≤ Λ := by linarith only [hΛ]
  have hfree := MarkedConstituent.rootedSumLE_memberless_majorant hΛ₁ hν hr hα
    (pow_four_mul_exp_neg_le_one hΛ₁ hν hκ) hu hB
    (U := {v | .inr v ∈ StepGroup.occurringVertices hk F P ∧ v.touched = ∅})
    fun v hv ↦ StepGroup.isMemberlessQuadruple_of_mem_occurringVertices hv.1 hv.2
  have htouched :=
    rootedSumLE_touched_majorant_of_oldSumLE hk F P c B r u κ' ϖ E hF hγ hΛ hν hL hr hκ hu
    hB hϖ hE hold hsmall
  rw [add_mul, ← mul_assoc (2 * α)]
  refine RootedSumLE.add_of_and (d := fun v ↦ v.touched.Nonempty) ?_ ?_
  · refine hfree.mono (fun v hv ↦ ⟨hv.1, not_nonempty_iff_eq_empty.mp hv.2⟩) fun v hv ↦ ?_
    simp [not_nonempty_iff_eq_empty.mp hv.2]
  · exact htouched.mono (fun _ hv ↦ hv) fun v hv ↦ by rw [ite_eq_right hv.2.ne_empty]

open Classical in
/-- [WL] `prop:rooted-sums`(iv),(v) with the step norms as member weights. -/
theorem rootedSumLE_polymer_majorant (hF : F.IsDressed π c b a hG)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hΛ : 2 ≤ Λ) (hν : c.ν ≤ 1 / (1.2 * 10 ^ 6 * Λ))
    (hL : 6 * 10 ^ 6 * Λ * unitConstant Λ ≤ C.L) (hr : 10 ≤ r)
    (hκ : (C.L : ℝ) ^ 4 * Real.exp (-κ') ≤ c.ν / (160000 * unitConstant Λ))
    (hu : (6 * Real.exp 1 + 1) * u + 1 / 800 ≤ 1)
    (hB : ∀ M, Cubes.WeightedClusterBound M B (u * #M))
    (hα : 0 ≤ α) (hϖ : 0 ≤ ϖ) (hE : 0 ≤ E) (hold : F.oldSum c ≤ ENNReal.ofReal E)
    (hsmall : Real.exp (1 / 50) * boxCount c.ν Λ (unitConstant Λ) C.L C.M * E ≤ 1 / 2) :
    RootedSumLE (fun v : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
      (TermGroup C γ t.label.ord_le) ↦ v.polymer)
      (fun v ↦ .inr v ∈ StepGroup.occurringVertices hk F P)
      (fun v ↦ Cubes.polymerMajorant B 0 c.ν (if v.touched = ∅ then α else ϖ) r u κ'
        v.polymer (v.components.sup id) v.clusters ∅ *
        ∏ W ∈ v.touched, (F.stepNorm W).toReal *
          Real.exp (1 / 60 + c.ν / 64 + 3 / 64 * c.ν * W.2.size))
      ((2 * α + 3 * ϖ * (boxCount c.ν Λ (unitConstant Λ) C.L C.M * E)) *
        ((C.L : ℝ) ^ 4 * Real.exp (-κ'))) :=
  rootedSumLE_polymer_majorant_of_oldSumLE hk F P c B α ϖ r u κ' E hF hγ hΛ hν hL hr hκ hu
    hB hα hϖ hE (F.oldSumLE_stepNorm_iff.mpr hold) hsmall

open Classical in
/-- [WL] `eq:rooted-totals` with the weights of `prop:torus-consistency`(iii).
The marked activity estimate before the cluster charges is assumed here (expected from
`prop:marked-size` and `eq:vacuum-factor-pair` for pairs), as is the cluster estimate
(expected from Core `lem:fluctuation-kp`(iv)). Only occurring vertices are counted. -/
theorem exists_vertexTotals_of_polymer_le
    {y : TermGroup C γ t.label.ord_le → ℝ≥0∞} {z : Multiset (TermGroup C γ t.label.ord_le) → ℝ}
    {w : TermGroup C γ t.label.ord_le → ℝ} {Q : ℝ} (hW : F.CountWeights c y z w E Q)
    (R : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
      (TermGroup C γ t.label.ord_le) → ℝ≥0∞)
    (hF : F.IsDressed π c b a hG) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hZ : t.label.NoLargeFields) (hΛ : 2 ≤ Λ) (hν : c.ν ≤ 1 / (1.2 * 10 ^ 6 * Λ))
    (hL : 6 * 10 ^ 6 * Λ * unitConstant Λ ≤ C.L) (hr : 10 ≤ r)
    (hκ : (C.L : ℝ) ^ 4 * Real.exp (-κ') ≤ c.ν / (160000 * unitConstant Λ))
    (hu : (6 * Real.exp 1 + 1) * u + 1 / 800 ≤ 1)
    (hB : ∀ M, Cubes.WeightedClusterBound M B (u * #M))
    (hα : 0 ≤ α) (hϖ : 0 ≤ ϖ) (hE : 0 ≤ E)
    (hsmall : Real.exp (1 / 50) * boxCount c.ν Λ (unitConstant Λ) C.L C.M * E ≤ 1 / 2)
    (hb : 0 ≤ Q)
    (hρ : 5184 * unitConstant Λ * Real.exp (1 / 60) * Q ≤ c.ν)
    (hR : ∀ v, .inr v ∈ StepGroup.occurringVertices hk F P →
      R v ≤ ENNReal.ofReal ((if v.touched = ∅ then α else ϖ) * Real.exp (-(r - u) * #v.polymer) *
        Real.exp (-κ' * #(v.components.sup id)) * ∏ W ∈ v.touched, (y W).toReal)) :
    ∃ q, StepGroup.VertexTotals hk F P c
      (StepGroup.constituentActivity y z fun M ↦
        R M * ∏ Γ ∈ M.clusters, StepGroup.clusterCharge B Γ)
      q (polymerRootCount (polymerRootRate c.ν Λ (unitConstant Λ) C.L) *
        ((2 * α + 3 * ϖ * (boxCount c.ν Λ (unitConstant Λ) C.L C.M * E)) *
          ((C.L : ℝ) ^ 4 * Real.exp (-κ'))))
      (Real.exp (1 / 60) * (boxCount c.ν Λ (unitConstant Λ) C.L C.M * E) +
        3 * (boxCount c.ν Λ (unitConstant Λ) C.L C.M * Q)) := by
  have hold : F.OldSumLE c y (ENNReal.ofReal E) := hW.old_le
  obtain ⟨p, hp⟩ := exists_polymerWeight_majorant_of_weight_le hk F P c B α ϖ r u κ' R
    hF hP hγ hΛ hν hL hα hϖ (hB ∅).nonneg y hR
  have hL' : 81 * Λ ≤ C.L := by
    nlinarith only [hL, hΛ, one_le_unitConstant (by linarith only [hΛ] : 1 ≤ Λ)]
  have hcube := (rootedSumLE_polymer_majorant_of_oldSumLE hk F P c B α ϖ r u κ' E hF hγ
    hΛ hν hL hr hκ hu hB hα hϖ hE hold hsmall).mono (fun _ hv ↦ hv) fun v hv ↦ (hp v hv).2.2
  have hfree := hF.rootedSumLE_polymerWeight hP hγ hΛ hL'
    (fun _ hv ↦ StepGroup.mem_occurringVertices.mp hv) (fun v hv ↦ (hp v hv).1) hcube
  let q : TermConstituent γ t.label.ord_le hk → ℝ
    | .inl (.inl W) =>
      Real.exp (4 * c.ν * W.cubeSize (C.pi (k + 1) hk) (C.L ^ (k + 1)) Λ) * (y W).toReal
    | .inl (.inr o) =>
      Real.exp (4 * c.ν * TermGroup.clusterCubeSize o.1 (C.pi (k + 1) hk) (C.L ^ (k + 1)) Λ) *
        (z o.1 ^ o.2 / o.2.factorial)
    | .inr M => p M
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · rintro ((W | o) | M) hv
    · exact mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
    · exact mul_nonneg (Real.exp_pos _).le
        (div_nonneg (pow_nonneg (hW.cluster_nonneg _) _) (Nat.cast_nonneg _))
    · exact (hp M hv).1
  · rintro ((W | o) | M) hv
    · have hfin := hold.ne_top ENNReal.ofReal_ne_top
        (StepGroup.mem_groups_of_inl_inl_mem_occurringVertices hv)
      simp only [q, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal hfin]
      exact le_rfl
    · simp only [q, ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact le_rfl
    · exact (hp M hv).2.1
  · rw [← zero_add (polymerRootCount _ * _)]
    exact .of_inl_inr (.of_forall_not fun _ ho ↦ ho.2 rfl)
      (hfree.mono (fun _ hM ↦ hM.1) fun _ _ ↦ le_rfl)
  · rw [← add_zero (Real.exp (1 / 60) * _ + _)]
    refine .of_inl_inr (.of_inl_inr ?_ ?_) (.of_forall_not fun _ hM ↦ Bool.false_ne_true hM.2)
    · exact (hW.rootedSumLE_member (hk := hk) hF hγ hν hL hE).mono
        (fun _ hv ↦ StepGroup.mem_groups_of_inl_inl_mem_occurringVertices hv.1) fun _ _ ↦ le_rfl
    · exact (hW.rootedSumLE_occurrence (hk := hk) hF hZ hγ hν hL hb hρ).mono
        (fun _ hv ↦ StepGroup.isReferenceCluster_of_inl_inr_mem_occurringVertices hv.1)
        fun _ _ ↦ le_rfl

open Classical in
/-- **The rooted totals of [WL] `thm:size-bound`** (`eq:rooted-totals`) on a term without
large-field regions. Let the activities `R` of the occurring polymer vertices, before their cluster
factors, be bounded as in `eq:polymer-activity`, with the amplitude `α` for a vertex without
members and `ϖ` otherwise, and let `E` bound the old sum `𝖤_k`. Then one family of real weights
majorises the vertices of all kinds, with the free total
`C_root (2 α + 3 ϖ K_box E) L⁴ exp(-κ')`, which is `E_α + E_β`, and the dependent total
`E_o = e^{1/60} K_box E + 3 K_box · 2 C_{S'} ρ_k`, where `b.productionBound = 2 C_{S'} ρ_k`. -/
theorem exists_rootedTotals_of_polymer_le
    (R : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
      (TermGroup C γ t.label.ord_le) → ℝ≥0∞)
    (hF : F.IsDressed π c b a hG) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hZ : t.label.NoLargeFields) (hΛ : 2 ≤ Λ) (hν : c.ν ≤ 1 / (1.2 * 10 ^ 6 * Λ))
    (hL : 6 * 10 ^ 6 * Λ * unitConstant Λ ≤ C.L) (hr : 10 ≤ r)
    (hκ : (C.L : ℝ) ^ 4 * Real.exp (-κ') ≤ c.ν / (160000 * unitConstant Λ))
    (hu : (6 * Real.exp 1 + 1) * u + 1 / 800 ≤ 1)
    (hB : ∀ M, Cubes.WeightedClusterBound M B (u * #M))
    (hα : 0 ≤ α) (hϖ : 0 ≤ ϖ) (hE : 0 ≤ E) (hold : F.oldSum c ≤ ENNReal.ofReal E)
    (hsmall : Real.exp (1 / 50) * boxCount c.ν Λ (unitConstant Λ) C.L C.M * E ≤ 1 / 2)
    (hb : 0 ≤ b.productionBound)
    (hρ : 5184 * unitConstant Λ * Real.exp (1 / 60) * b.productionBound ≤ c.ν)
    (hR : ∀ v, .inr v ∈ StepGroup.occurringVertices hk F P →
      R v ≤ ENNReal.ofReal ((if v.touched = ∅ then α else ϖ) * Real.exp (-(r - u) * #v.polymer) *
        Real.exp (-κ' * #(v.components.sup id)) * ∏ W ∈ v.touched, (F.stepNorm W).toReal)) :
    ∃ w, StepGroup.RootedTotals hk F P c B R w
      (polymerRootCount (polymerRootRate c.ν Λ (unitConstant Λ) C.L) *
        ((2 * α + 3 * ϖ * (boxCount c.ν Λ (unitConstant Λ) C.L C.M * E)) *
          ((C.L : ℝ) ^ 4 * Real.exp (-κ'))))
      (Real.exp (1 / 60) * (boxCount c.ν Λ (unitConstant Λ) C.L C.M * E) +
        3 * (boxCount c.ν Λ (unitConstant Λ) C.L C.M * b.productionBound)) := by
  obtain ⟨q, hq⟩ := exists_vertexTotals_of_polymer_le hk F P c B α ϖ r u κ' E
    (hF.countWeights hZ hold) R hF hP hγ hZ hΛ hν hL hr hκ hu hB hα hϖ hE hsmall hb hρ hR
  refine ⟨q, ?_⟩
  rw [StepGroup.rootedTotals_iff, StepGroup.vertexActivity_eq_constituentActivity]
  exact hq

end CoreLean.WilsonLoop.DressedLoopForm.IsDressed
