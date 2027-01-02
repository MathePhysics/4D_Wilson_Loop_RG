module

import CoreLean.CubeField7
public import CoreLean.WilsonLoop.Proof.ComponentMemberEncoding
import CoreLean.WilsonLoop.Proof.MarkedRootedSum
import CoreLean.WilsonLoop.Proof.PolymerNeighbourSums
public import CoreLean.WilsonLoop.Proof.TouchedPolymerFiber

/-!
# Rooted sums of marked polymers touching old members

## Main statements

* `DressedLoopForm.IsDressed.rootedSumLE_touched_pairs` bounds the sum over pairs
  of a polymer and its nonempty set of touched members at a fixed polymer cube `Δ₀`.
* `DressedLoopForm.IsDressed.rootedSumLE_touched_majorant` includes the fine components
  and retained clusters of occurring polymer vertices, with the factor `3 ϖ K_box E`
  multiplying the component bound `L⁴ exp(-κ')`.

## Implementation notes

In the bipartite graph the neighbours of a connected set of cubes are the members
whose dependence sets meet it. Mark every member. The tree bound controls the pairs
after encoding them as connected vertex sets. Several vertices may have the same pair,
so `SimpleGraph.RootedSumLE.comap_of_sum_le` sums the decorations within each fibre.

## References

[WL] `lem:tree-bound`(ii), `eq:old-sum`, `eq:count-conditions`, `prop:rooted-sums`(i),(v),
the calculation at a polymer cube after `eq:root-reduction`.
-/

public section

open Finset SimpleGraph
open Real (exp exp_pos exp_add exp_le_exp)
open scoped ENNReal

/-- Pull a rooted bound back along a map whose fibres have bounded total weight.
In [WL] `prop:rooted-sums`(v), the map forgets the decorations of a marked polymer.
The factor `A` is common to all fibres. -/
theorem SimpleGraph.RootedSumLE.comap_of_sum_le {V W X : Type*}
    {K : V → Finset X} {K' : W → Finset X} {p : V → Prop} {p' : W → Prop}
    {f : V → ℝ} {f' : W → ℝ} {A E : ℝ} (h : RootedSumLE K p f E)
    (φ : W → V) (hA : 0 ≤ A) (hK : ∀ w, p' w → K' w ⊆ K (φ w))
    (hp : ∀ w, p' w → p (φ w))
    (hf : ∀ v, p v → ∀ s : Finset W, (∀ w ∈ s, p' w ∧ φ w = v) →
      ∑ w ∈ s, f' w ≤ A * f v) :
    RootedSumLE K' p' f' (A * E) := by
  classical
  intro x s hs
  have him : ∀ v ∈ s.image φ, x ∈ K v ∧ p v := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    obtain ⟨hx, hw'⟩ := hs w hw
    exact ⟨hK w hw' hx, hp w hw'⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h x _ him) hA)
  rw [← sum_fiberwise_of_maps_to (g := φ) (t := s.image φ)
    (fun w hw ↦ mem_image_of_mem φ hw), mul_sum]
  refine sum_le_sum fun v hv ↦ hf v (him v hv).2 _ fun w hw ↦ ?_
  obtain ⟨hws, he⟩ := mem_filter.mp hw
  exact ⟨(hs w hws).2, he⟩

/-- The first and the last condition of [WL] `eq:count-conditions` bound the component factor
`L⁴ exp(-κ')` of `prop:rooted-sums`(iv),(v) by one. -/
theorem CoreLean.WilsonLoop.pow_four_mul_exp_neg_le_one {ν Λ κ' : ℝ} {L : ℕ} (hΛ : 1 ≤ Λ)
    (hν : ν ≤ 1 / (1.2 * 10 ^ 6 * Λ))
    (hκ : (L : ℝ) ^ 4 * exp (-κ') ≤ ν / (160000 * unitConstant Λ)) :
    (L : ℝ) ^ 4 * exp (-κ') ≤ 1 := by
  have hu := one_le_unitConstant hΛ
  have hν' : ν ≤ 1 := hν.trans ((div_le_one (by positivity)).mpr (by linarith only [hΛ]))
  exact hκ.trans ((div_le_one (by positivity)).mpr (by linarith only [hν', hu]))

namespace CoreLean.WilsonLoop.DressedLoopForm.IsDressed

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] [Fintype κ]
  {γ : κ → List (Bond C.size)} {k : ℕ} (hk : k + 1 ≤ C.k)
  {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  (F : DressedLoopForm t γ (d := d)) (P : Finset (Finset (C.pi (k + 1) hk).Idx))
  {Λ : ℝ} (c : DressedLoopConstants Λ) {π : ∀ i, UnitaryRep G (d i)}
  {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}

/-- The sum at `Δ₀` over pairs `(M, T)` of a marked polymer and its touched members
in [WL] `prop:rooted-sums`(v). A witness of marking and contact suffices here.
The charge of a component is its cardinality and that of a member is `ν (σ(W) + 1) / 128`. -/
theorem rootedSumLE_touched_pairs_of_oldSumLE (r κ' E : ℝ) (hF : F.IsDressed π c b a hG)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hν : c.ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) (hL : 6 * 10 ^ 6 * Λ * unitConstant Λ ≤ C.L)
    (hr : 10 ≤ r) (hκ : (C.L : ℝ) ^ 4 * exp (-κ') ≤ c.ν / (160000 * unitConstant Λ))
    (hE : 0 ≤ E)
    {y : TermGroup C γ t.label.ord_le → ℝ≥0∞} (hold : F.OldSumLE c y (ENNReal.ofReal E))
    (hsmall : exp (1 / 50) * boxCount c.ν Λ (unitConstant Λ) C.L C.M * E ≤ 1 / 2) :
    RootedSumLE
      (fun z : Finset (C.pi (k + 1) hk).Idx × Finset (TermGroup C γ t.label.ord_le) ↦ z.1)
      (fun z ↦ z.2.Nonempty ∧ ↑z.2 ⊆ F.groups ∧
        ∃ v : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
          (TermGroup C γ t.label.ord_le),
          v.polymer = z.1 ∧ v.touched = z.2 ∧ v.IsMarked (fun W ↦ W.body) ∧
          ∀ W ∈ v.touched, v.TouchesSites W.body)
      (fun z ↦ (∏ Q ∈ Cubes.components z.1,
        (C.L : ℝ) ^ 4 * exp (-κ') * exp (-(r - 3) * #Q)) *
        ∏ W ∈ z.2, (y W).toReal * exp (1 / 60 + c.ν / 64 + 3 / 64 * c.ν * W.2.size))
      (2 * (exp (1 / 50) * boxCount c.ν Λ (unitConstant Λ) C.L C.M * E) *
        ((C.L : ℝ) ^ 4 * exp (-κ'))) := by
  classical
  let ω (Q : Finset (C.pi (k + 1) hk).Idx) :=
    (C.L : ℝ) ^ 4 * exp (-κ') * exp (-(r - 3) * #Q)
  let w (W : TermGroup C γ t.label.ord_le) :=
    (y W).toReal * exp (1 / 60 + c.ν / 64 + 3 / 64 * c.ν * W.2.size)
  have hΛ : 0 ≤ Λ := by linarith only [one_div_pos.mp (c.ν_pos.trans_le hν)]
  have hK := boxCount_nonneg c.ν hΛ (unitConstant Λ) C.L C.M
  obtain ⟨hcomp, hmem⟩ :=
    polymer_neighbour_sums_of_oldSumLE hk F c r κ' E hF hγ hν hL hr hκ hE hold
  have hroot := Cubes.rootedSumLE_component (m := (C.pi (k + 1) hk).num)
    (L := C.L) (κ' := κ') hr
  refine MarkedConstituent.rootedSumLE_polymer_touched (fun W ↦ W.body) F.groups ω w _
    (C.pi_side_dvd_pi_of_le (Nat.le_succ k) hk) ?_
  refine RootedSumLE.marked_bipartite
    (P := {Q : Finset (C.pi (k + 1) hk).Idx // Cubes.IsConn Q}) (W := ↥F.groups)
    (K := Subtype.val) (u := fun Q ↦ ω Q.val) (a := fun Q ↦ #Q.val)
    (v := fun W ↦ w W.val) (b := fun W ↦ c.ν / 128 * (W.val.2.size + 1))
    (ε := 2 * (exp (1 / 50) * boxCount c.ν Λ (unitConstant Λ) C.L C.M * E))
    inf_le_right (fun _ ↦ by unfold ω; positivity) (fun _ ↦
      mul_nonneg ENNReal.toReal_nonneg (exp_pos _).le)
    (by positivity) (by linarith only [hsmall]) ?_ ?_ (fun _ ↦ Nat.cast_nonneg _) hroot
  · -- At a component every neighbour is marked.
    intro Q s hs
    have h := hmem Q.val (s.image Subtype.val) (by
      intro W hW
      obtain ⟨V, hV, rfl⟩ := mem_image.mp hW
      exact ⟨V.property, not_disjoint_iff.mpr (pointGraph_adj.mp (hs V hV).1.symm).2⟩)
    rw [sum_image Subtype.val_injective.injOn] at h
    exact h.trans_eq (by ring)
  · -- At a member count components through all cubes meeting its dependence set.
    intro W s hs
    have h := hcomp W.val W.property (s.image Subtype.val) (by
      intro Q hQ
      obtain ⟨R, hR, rfl⟩ := mem_image.mp hQ
      exact ⟨R.property, not_disjoint_iff.mpr (pointGraph_adj.mp (hs R hR).1).2⟩)
    rw [sum_image Subtype.val_injective.injOn] at h
    exact h

/-- The polymer and member pairs of [WL] `prop:rooted-sums`(v) with the step norms. -/
theorem rootedSumLE_touched_pairs (r κ' E : ℝ) (hF : F.IsDressed π c b a hG)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hν : c.ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) (hL : 6 * 10 ^ 6 * Λ * unitConstant Λ ≤ C.L)
    (hr : 10 ≤ r) (hκ : (C.L : ℝ) ^ 4 * exp (-κ') ≤ c.ν / (160000 * unitConstant Λ))
    (hE : 0 ≤ E) (hold : F.oldSum c ≤ ENNReal.ofReal E)
    (hsmall : exp (1 / 50) * boxCount c.ν Λ (unitConstant Λ) C.L C.M * E ≤ 1 / 2) :
    RootedSumLE
      (fun z : Finset (C.pi (k + 1) hk).Idx × Finset (TermGroup C γ t.label.ord_le) ↦ z.1)
      (fun z ↦ z.2.Nonempty ∧ ↑z.2 ⊆ F.groups ∧
        ∃ v : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
          (TermGroup C γ t.label.ord_le),
          v.polymer = z.1 ∧ v.touched = z.2 ∧ v.IsMarked (fun W ↦ W.body) ∧
          ∀ W ∈ v.touched, v.TouchesSites W.body)
      (fun z ↦ (∏ Q ∈ Cubes.components z.1,
        (C.L : ℝ) ^ 4 * exp (-κ') * exp (-(r - 3) * #Q)) *
        ∏ W ∈ z.2, (F.stepNorm W).toReal * exp (1 / 60 + c.ν / 64 + 3 / 64 * c.ν * W.2.size))
      (2 * (exp (1 / 50) * boxCount c.ν Λ (unitConstant Λ) C.L C.M * E) *
        ((C.L : ℝ) ^ 4 * exp (-κ'))) :=
  rootedSumLE_touched_pairs_of_oldSumLE hk F c r κ' E hF hγ hν hL hr hκ hE
    (F.oldSumLE_stepNorm_iff.mpr hold) hsmall

/-- **[WL] `prop:rooted-sums`(v) at a polymer cube** after `eq:root-reduction`.
For any nonnegative bound `E` on `eq:old-sum` satisfying the smallness condition,
sum the majorants over occurring vertices touching at least one old member.
The two exponential losses together cost at most a factor `3/2`. -/
theorem rootedSumLE_touched_majorant_of_oldSumLE
    (B : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℝ) (r u κ' ϖ E : ℝ)
    (hF : F.IsDressed π c b a hG)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hΛ : 2 ≤ Λ) (hν : c.ν ≤ 1 / (1.2 * 10 ^ 6 * Λ))
    (hL : 6 * 10 ^ 6 * Λ * unitConstant Λ ≤ C.L) (hr : 10 ≤ r)
    (hκ : (C.L : ℝ) ^ 4 * exp (-κ') ≤ c.ν / (160000 * unitConstant Λ))
    (hu : (6 * exp 1 + 1) * u + 1 / 800 ≤ 1)
    (hB : ∀ M, Cubes.WeightedClusterBound M B (u * #M))
    (hϖ : 0 ≤ ϖ) (hE : 0 ≤ E)
    {y : TermGroup C γ t.label.ord_le → ℝ≥0∞} (hold : F.OldSumLE c y (ENNReal.ofReal E))
    (hsmall : exp (1 / 50) * boxCount c.ν Λ (unitConstant Λ) C.L C.M * E ≤ 1 / 2) :
    RootedSumLE (fun v : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
      (TermGroup C γ t.label.ord_le) ↦ v.polymer)
      (fun v ↦ .inr v ∈ StepGroup.occurringVertices hk F P ∧ v.touched.Nonempty)
      (fun v ↦ Cubes.polymerMajorant B 0 c.ν ϖ r u κ'
        v.polymer (v.components.sup id) v.clusters ∅ *
        ∏ W ∈ v.touched, (y W).toReal *
          exp (1 / 60 + c.ν / 64 + 3 / 64 * c.ν * W.2.size))
      (3 * ϖ * (boxCount c.ν Λ (unitConstant Λ) C.L C.M * E) *
        ((C.L : ℝ) ^ 4 * exp (-κ'))) := by
  have hΛ₁ : 1 ≤ Λ := by linarith only [hΛ]
  have hν' : c.ν ≤ 1 / (1.2 * 10 ^ 6) := hν.trans
    (one_div_le_one_div_of_le (by norm_num) (le_mul_of_one_le_right (by norm_num) hΛ₁))
  have hA := pow_four_mul_exp_neg_le_one hΛ₁ hν hκ
  have hexp : 2 * exp (198 * c.ν + 1 / 50) ≤ 3 := by
    refine le_trans ?_ RetainedSmallField.two_exp_le_three
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hν'])) (by norm_num)
  have hpair :=
    rootedSumLE_touched_pairs_of_oldSumLE hk F c r κ' E hF hγ hν hL hr hκ hE hold hsmall
  intro Δ s hs
  refine le_trans (hpair.comap_of_sum_le (fun v ↦ (v.polymer, v.touched))
    (mul_nonneg (exp_pos (198 * c.ν)).le hϖ) (fun _ _ ↦ Subset.rfl) ?_ ?_ Δ s hs) ?_
  · intro v hv
    obtain ⟨hocc, hne⟩ := hv
    have hmark := StepGroup.isMarked_of_mem_occurringVertices hocc
    obtain ⟨A, hA⟩ := StepGroup.mem_occurringVertices.mp hocc
    obtain ⟨M, hM, rfl⟩ := A.exists_forgetLinks_eq_of_mem_vertexSet hA
    exact ⟨hne, fun _ hW ↦ A.mem_groups_of_mem_touched hM hW,
      M.forgetLinks, rfl, rfl, hmark, A.isTerm.touchingValid.touchesSites_of_mem_touched M hM⟩
  · rintro ⟨M, T⟩ _ S hS
    refine StepGroup.sum_polymerMajorant_mul_weight_le_of_touched_eq hk F P B c.ν r u κ' ϖ
      M T S hϖ hA hu hB y fun v hv ↦ ?_
    exact ⟨(hS v hv).1.1, Prod.mk.inj (hS v hv).2⟩
  · have hK := boxCount_nonneg c.ν (zero_le_one.trans hΛ₁) (unitConstant Λ) C.L C.M
    rw [exp_add] at hexp
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp hϖ)
        (mul_nonneg hK hE)) (by positivity))
    ring

/-- The majorant for touched polymers in [WL] `prop:rooted-sums`(v) with the step norms. -/
theorem rootedSumLE_touched_majorant
    (B : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℝ) (r u κ' ϖ E : ℝ)
    (hF : F.IsDressed π c b a hG)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hΛ : 2 ≤ Λ) (hν : c.ν ≤ 1 / (1.2 * 10 ^ 6 * Λ))
    (hL : 6 * 10 ^ 6 * Λ * unitConstant Λ ≤ C.L) (hr : 10 ≤ r)
    (hκ : (C.L : ℝ) ^ 4 * exp (-κ') ≤ c.ν / (160000 * unitConstant Λ))
    (hu : (6 * exp 1 + 1) * u + 1 / 800 ≤ 1)
    (hB : ∀ M, Cubes.WeightedClusterBound M B (u * #M))
    (hϖ : 0 ≤ ϖ) (hE : 0 ≤ E) (hold : F.oldSum c ≤ ENNReal.ofReal E)
    (hsmall : exp (1 / 50) * boxCount c.ν Λ (unitConstant Λ) C.L C.M * E ≤ 1 / 2) :
    RootedSumLE (fun v : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
      (TermGroup C γ t.label.ord_le) ↦ v.polymer)
      (fun v ↦ .inr v ∈ StepGroup.occurringVertices hk F P ∧ v.touched.Nonempty)
      (fun v ↦ Cubes.polymerMajorant B 0 c.ν ϖ r u κ'
        v.polymer (v.components.sup id) v.clusters ∅ *
        ∏ W ∈ v.touched, (F.stepNorm W).toReal *
          exp (1 / 60 + c.ν / 64 + 3 / 64 * c.ν * W.2.size))
      (3 * ϖ * (boxCount c.ν Λ (unitConstant Λ) C.L C.M * E) *
        ((C.L : ℝ) ^ 4 * exp (-κ'))) :=
  rootedSumLE_touched_majorant_of_oldSumLE hk F P c B r u κ' ϖ E hF hγ hΛ hν hL hr hκ hu hB
    hϖ hE (F.oldSumLE_stepNorm_iff.mpr hold) hsmall

end CoreLean.WilsonLoop.DressedLoopForm.IsDressed
