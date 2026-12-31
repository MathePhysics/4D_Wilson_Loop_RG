module

public import CoreLean.WilsonLoop.Proof.GroupWeight
public import CoreLean.WilsonLoop.Proof.ProductionBound
public import CoreLean.WilsonLoop.Proof.ProductionConstant

/-!
# The cube estimate from rooted vertex sums — [WL] `thm:size-bound`

## Main definitions

`StepGroup.occurringVertices` consists of the vertices occurring in groups of the step.
The dependent vertices are the left summands, members and old occurrences.
`StepGroup.RootedTotals` packages the majorant and the two bounds on rooted sums.

## Main statements

* `StepGroup.vertexSet_mem_connectedFinsetsMeeting` places each new group in the count.
* `StepGroup.sizeBound_of_rootedSumLE` supplies the cube estimate for
  `StepGroup.tsum_production_le`, given the rooted totals and group products.
* `StepGroup.exists_sizeBound_of_rootedSumLE` constructs nonnegative real products
  from the finite cube sums.

## Implementation notes

We extend the vertex weights by zero outside the image. The two polymer kinds
are both free, so the tree estimate saves the last term of `eq:size-bound-new`.
The fibre sums are in `ℝ≥0∞` throughout. Only the summable majorant is real.

## References

[WL] `eq:vertex-weights`, `lem:group-weight`, `prop:rooted-sums`, `thm:size-bound`,
`eq:size-bound-new`, `prop:collar-count`.
-/

@[expose] public section

open Finset SimpleGraph
open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

namespace StepGroup

open TermConstituent

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k + 1 ≤ C.k} {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k}
  {d : κ → ℕ} {F : DressedLoopForm t γ (d := d)}
  {P : Finset (Finset (C.pi (k + 1) hk).Idx)} (A : StepGroup hk F P)

variable (hk F P) in
/-- The vertex universe of the count in [WL] `thm:size-bound`. In particular a
polymer occurs with its set of clusters after forgetting the link choices. -/
def occurringVertices : Set (TermConstituent γ t.label.ord_le hk) :=
  {v | ∃ A : StepGroup hk F P, v ∈ A.vertexSet}

variable (hk F P) in
/-- Free roots in [WL] `prop:rooted-sums` are the occurring polymer vertices. -/
abbrev freeVertices (v : TermConstituent γ t.label.ord_le hk) : Prop :=
  v ∈ occurringVertices hk F P ∧ ¬v.isLeft

variable (hk F P) in
/-- Dependent roots are the occurring members and old occurrences. -/
abbrev dependentVertices (v : TermConstituent γ t.label.ord_le hk) : Prop :=
  v ∈ occurringVertices hk F P ∧ v.isLeft

@[simp]
theorem mem_occurringVertices {v : TermConstituent γ t.label.ord_le hk} :
    v ∈ occurringVertices hk F P ↔ ∃ A : StepGroup hk F P, v ∈ A.vertexSet :=
  Iff.rfl

/-- Every group contributes only vertices in the count of [WL] `thm:size-bound`. -/
theorem vertexSet_subset_occurringVertices :
    (A.vertexSet : Set _) ⊆ occurringVertices hk F P :=
  fun _ hv ↦ mem_occurringVertices.2 ⟨A, hv⟩

/-- A singleton on the dependent side comes from a single old member
([WL] `thm:size-bound`). An occurrence must be tied to a member. -/
theorem exists_single_member_of_vertexSet_eq_singleton
    {v : TermConstituent γ t.label.ord_le hk} (hv : v.isLeft) (he : A.vertexSet = {v}) :
    ∃ W, A.constituents = {.inl (.inl W)} := by
  classical
  have hconst : A.constituents = {v} := by
    refine eq_singleton_iff_nonempty_unique_mem.2 ⟨A.isMergeConnected.1, ?_⟩
    intro u hu
    have e := (eq_singleton_iff_unique_mem.1 he).2 _ (mem_image_of_mem A.vertexOf hu)
    exact (A.vertexOf_eq_self_of_isLeft (e.symm ▸ hv)).symm.trans e
  rcases v with ((W | o) | M)
  · exact ⟨W, hconst⟩
  · have ho : .inl (.inr o) ∈ A.constituents := hconst.symm ▸ mem_singleton_self _
    obtain ⟨_, _, W, hW, _⟩ := A.isTerm.carriersValid.exists_incompatible o ho
    simp [hconst] at hW
  · contradiction

variable [Fintype κ] {Λ : ℝ}

/-- The weight used in the production estimate equals the summand of
[WL] `eq:group-weight` at the product including transport. -/
theorem weightedSize_groupProduct (c : DressedLoopConstants Λ) (τ : ℝ) (p : ℝ≥0∞) :
    A.weightedSize 0 (5 / 2 * c.ν) (extentRate c.ν Λ) (A.groupProduct τ p) =
      A.groupWeight c τ p := by
  rw [weightedSize, zero_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_natCast, mul_right_comm, groupWeight]

/-- Pointwise finiteness of the contributing weights gives real products for
[WL] `eq:group-product`, even when the individual factors are defined by suprema. -/
theorem exists_ofReal_eq_groupProduct {c : DressedLoopConstants Λ} {τ : ℝ}
    {p : StepGroup hk F P → ℝ≥0∞}
    (hfin : ∀ (A : StepGroup hk F P) Δ, A.IsMadeAt (.inr Δ) → A.groupWeight c τ (p A) ≠ ⊤) :
    ∃ B : StepGroup hk F P → ℝ, (∀ A, 0 ≤ B A) ∧ ∀ A Δ, A.IsMadeAt (.inr Δ) →
      ENNReal.ofReal (B A) = A.groupProduct τ (p A) := by
  classical
  have hex (A : StepGroup hk F P) : ∃ b : ℝ, 0 ≤ b ∧
      ∀ Δ, A.IsMadeAt (.inr Δ) → ENNReal.ofReal b = A.groupProduct τ (p A) := by
    by_cases h : ∃ Δ, A.IsMadeAt (.inr Δ)
    · obtain ⟨Δ, hΔ⟩ := h
      have hprod := A.groupProduct_ne_top_of_groupWeight_ne_top (hfin A Δ hΔ)
      exact ⟨_, ENNReal.toReal_nonneg, fun _ _ ↦ ENNReal.ofReal_toReal hprod⟩
    exact ⟨0, le_rfl, fun Δ hΔ ↦ (h ⟨Δ, hΔ⟩).elim⟩
  choose B hB hprod using hex
  exact ⟨B, hB, hprod⟩

variable {π : ∀ i, UnitaryRep G (d i)}
  {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {r : ℕ}
  (hF : F.IsDressed π c b a hG) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
  (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ r)

include hF hP hγ in
/-- Each new group at a cube contributes a connected set meeting that cube
([WL] `thm:size-bound`). A lone polymer is allowed even if it touches members. -/
theorem vertexSet_mem_connectedFinsetsMeeting {Δ} (h : A.IsMadeAt (.inr Δ)) :
    A.vertexSet ∈ connectedFinsetsMeeting (vertexCubes Λ) (fun v ↦ v.isLeft) Δ := by
  classical
  refine ⟨A.connected_vertexSet hF hP hγ, ?_, fun _ hv he ↦
    h.1 (A.exists_single_member_of_vertexSet_eq_singleton hv he)⟩
  obtain ⟨u, hu, hx⟩ := mem_biUnion.1 (A.domain_subset hF hγ h.2)
  exact ⟨_, mem_image_of_mem _ hu, A.cubeSet_subset_vertexCubes_vertexOf Λ u hx⟩

variable {τ : ℝ} (hΛ : 2 ≤ Λ) (hτ : τ ≤ c.ν / C.M)
  {X : Type*} {D : Set X}
  {φ : X → Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ}
  {φ₀ : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ}
  {φb : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℝ}
  {H : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
    (TermGroup C γ t.label.ord_le) → X → ℝ≥0∞}
  {R : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
    (TermGroup C γ t.label.ord_le) → ℝ≥0∞}
  {w : TermConstituent γ t.label.ord_le hk → ℝ}
  (hb : ClusterBounds P D φ φ₀ φb)
  (hH : ∀ M, .inr M ∈ occurringVertices hk F P → ∀ x ∈ D, H M x ≤ R M)
  {Ef Eo : ℝ}

variable (hk F P c φb R w) in
/-- Bounds on the rooted sums of [WL] `prop:rooted-sums` over the occurring vertices
by arbitrary totals `Ef` (polymer roots) and `Eo` (member and occurrence roots), with
a majorant `w` of the vertex weights. In [WL] the totals are those of `eq:rooted-totals`. -/
structure RootedTotals (Ef Eo : ℝ) : Prop where
  nonneg : ∀ v ∈ occurringVertices hk F P, 0 ≤ w v
  majorant : ∀ v ∈ occurringVertices hk F P,
    ENNReal.ofReal (Real.exp (4 * c.ν * vertexSize Λ v)) *
      vertexActivity F (fun M ↦ R M * ∏ Γ ∈ M.clusters, clusterCharge φb Γ) v ≤
        ENNReal.ofReal (w v)
  free : RootedSumLE (vertexCubes Λ) (freeVertices hk F P)
    (rootedWeight (vertexCubes Λ) c.ν w) Ef
  dependent : RootedSumLE (vertexCubes Λ) (dependentVertices hk F P)
    (rootedWeight (vertexCubes Λ) c.ν w) Eo

include hF hP hγ hΛ hτ hb hH in
/-- [WL] `thm:size-bound` for the actual product of factors on any evaluation set.
The free total `Ef` counts all polymer roots, and `Eo` counts member and occurrence
roots. Both rooted sums run only over vertices realised by groups. -/
theorem tsum_groupWeight_le_of_rootedSumLE
    (hR : RootedTotals hk F P c φb R w Ef Eo) (hE : Ef + Eo ≤ c.ν / 2)
    (Δ : (C.pi (k + 1) hk).Idx) :
    ∑' A : StepGroup hk F P, {A | A.IsMadeAt (.inr Δ)}.indicator
        (fun A ↦ A.groupWeight c τ (A.factorProduct D φ φ₀ H)) A ≤
      ENNReal.ofReal (Real.exp (2 * c.ν) / c.ν * (Ef + 2 * (Ef + Eo) / c.ν * Eo)) := by
  refine tsum_indicator_le_of_rootedSumLE _ vertexSet _ Δ
    (Set.indicator_nonneg hR.nonneg) c.ν_pos hE hR.free.indicator_mul hR.dependent.indicator_mul
    (fun A ha ↦ A.vertexSet_mem_connectedFinsetsMeeting hF hP hγ ha) ?_
  intro A _
  have hM := fun M h ↦ hH M (A.vertexSet_subset_occurringVertices (mem_toRight.1 h))
  refine (tsum_weight_vertexSet_le hF hP hγ hΛ hτ D φ φ₀ φb A.vertexSet H R hb hM).trans ?_
  refine mul_le_mul' le_rfl (prod_le_prod fun v hv ↦ ?_)
  have hv' := A.vertexSet_subset_occurringVertices hv
  rw [Set.indicator_of_mem hv']
  exact hR.majorant v hv'

variable {Eα Eβ : ℝ} (hR : RootedTotals hk F P c φb R w (Eα + Eβ) Eo)
  (hα : 0 ≤ Eα) (hβ : 0 ≤ Eβ) (hE : Eα + Eβ + Eo ≤ c.ν / 2)

include hF hP hγ hΛ hτ hb hH hR hα hβ hE

/-- The cube inequality of [WL] `eq:size-bound-new`, in the form used by
`tsum_production_le`. Any partition supplying the two totals suffices. The real product
`B` need agree with `eq:group-product` only on contributing groups.

Replacing `Eα` by `Eα + E'α` gives the bracket of `eq:collar-count` for `StepGroup`.
The full `prop:collar-count` still needs the collar occurrences `ξ'`, exterior tensors
and suprema over outer fields and the collar space. -/
theorem sizeBound_of_rootedSumLE
    {B : StepGroup hk F P → ℝ}
    (hB : ∀ A Δ, A.IsMadeAt (.inr Δ) →
      ENNReal.ofReal (B A) = A.groupProduct τ (A.factorProduct D φ φ₀ H)) :
    SizeBound c.ν (extentRate c.ν Λ) (sizeBoundTotal c.ν Eα Eβ Eo) B := by
  intro Δ
  have h := tsum_groupWeight_le_of_rootedSumLE hF hP hγ hΛ hτ hb hH hR hE Δ
  refine le_trans (le_of_eq (tsum_congr ?_)) (h.trans ?_)
  · intro A
    by_cases ha : A.IsMadeAt (.inr Δ)
    · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha, hB A Δ ha,
        A.weightedSize_groupProduct]
    rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem ha]
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (le_sizeBoundTotal c.ν_pos.le hα (add_nonneg hβ (hR.dependent.nonneg Δ)))
      (div_nonneg (Real.exp_pos _).le c.ν_pos.le))

/-- [WL] `thm:size-bound` with a choice of nonnegative real products. The
rooted estimates themselves ensure finiteness wherever the production estimate
needs the product. The substitution `Eα ↦ Eα + E'α` gives only the bracket of
`eq:collar-count` for `StepGroup`. Groups with collar occurrences or exterior tensors
and the suprema over outer fields and the collar space remain outside this result. -/
theorem exists_sizeBound_of_rootedSumLE :
    ∃ B : StepGroup hk F P → ℝ, (∀ A, 0 ≤ B A) ∧
      (∀ A Δ, A.IsMadeAt (.inr Δ) →
        ENNReal.ofReal (B A) = A.groupProduct τ (A.factorProduct D φ φ₀ H)) ∧
      SizeBound c.ν (extentRate c.ν Λ) (sizeBoundTotal c.ν Eα Eβ Eo) B := by
  have h := tsum_groupWeight_le_of_rootedSumLE hF hP hγ hΛ hτ hb hH hR hE
  have hfin (A : StepGroup hk F P) (Δ) (hΔ : A.IsMadeAt (.inr Δ)) :
      A.groupWeight c τ (A.factorProduct D φ φ₀ H) ≠ ⊤ := by
    have hle := (le_tsum _ A).trans (h Δ)
    rw [Set.indicator_of_mem hΔ] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  obtain ⟨B, hB, hprod⟩ := exists_ofReal_eq_groupProduct hfin
  exact ⟨B, hB, hprod,
    sizeBound_of_rootedSumLE hF hP hγ hΛ hτ hb hH hR hα hβ hE hprod⟩

end StepGroup

end CoreLean.WilsonLoop
