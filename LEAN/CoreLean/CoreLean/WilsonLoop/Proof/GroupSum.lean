module

public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.Real
public import CoreLean.WilsonLoop.Proof.CrossTotal
public import CoreLean.WilsonLoop.Proof.FamilySum

/-!
# The sum over the groups of a dressed loop — [WL] `lem:term-bound`, the term `ℓ₀`

[WL] (the proof of `lem:term-bound`) bounds the exponent `Σ_W e^{θ(W)} ‖Y_W‖` of `eq:family-sum`:
"every group contains a traversal, so that the sum over the groups which are neither attached nor
of the cross species is at most `Σ_𝔫 ν^{(K')}_𝔫`, the sum over the `P_{K'}(𝒞)` traversals of the
step `K'`, and the groups of the cross species contribute at most `A^×(𝒞)`"; on the term `ℓ₀`
without large-field regions there are no attached groups, and the exponent of the term is its
constant, so that `eq:family-sum` gives both assertions of the lemma on `ℓ₀`.

This file proves these steps from `DressedLoopForm.IsDressedCore` by summing the
right sides `insertionBound` of `eq:insertion-bound` at the
traversals of the step, and the bounds `A^×_j` of `eq:cross-bound`.

## Main definitions

* `loopTraversals`: the traversals of a step of a family of loops, a finite set.
* `DressedLoopForm.regularWeight`: the weights `e^{θ(W)} ‖Y_W‖` of the regular groups (those which
  are not attached), and `0` off them.

## Main statements

* `DressedLoopForm.IsDressedCore.summable_and_tsum_regular_le_add_of_not_isCross_le`: a bound of the
  regular groups which are not cross groups gives one of all the regular groups, adding the cross
  species.
* `DressedLoopForm.IsDressedCore.summable_and_tsum_regular_le`: on every term of the class, the
  regular groups satisfy `Σ_W e^{θ(W)} ‖Y_W‖ ≤ Σ_𝔫 (eq:insertion-bound at 𝔫) +
  Σ_{j ≤ k} 2^{k-j+1} A^×_j`, the sum converging (the factors `2^{k-j+1}` are the growth factors
  `DressedLoopBounds.crossGrowth` of the class).
* `DressedLoopForm.IsDressedCore.summable_and_tsum_groups_le_of_noLargeFields`: on the term without
  large-field regions all the groups do, without the factors `2^{k-j+1}`.
* `DressedLoopForm.IsDressedCore.norm_familySum_le_of_noLargeFields`: the class-level form of
  **[WL] `lem:term-bound` on `ℓ₀`** (before `eq:insertion-total`), for a dressed loop of the
  class: `|Σ_{𝔅 ≠ ∅} Q_k(𝔅) w_k(𝔅)| ≤ e^I - 1`, with
  `I = Σ_𝔫 (eq:insertion-bound at 𝔫) + Σ_{j ≤ k} A^×_j`.

## Implementation notes

* [WL] bounds `I` further by `I_*(𝒞)` (`eq:insertion-total`), with `eq:deviation-scaling` at the
  background of the stopping step, the sum `S_wr` of the wrapping terms and `lem:cross-total`
  (`DressedLoopForm.IsDressed.tsum_cross_le_crossTotal_runBounds`); that step is not in this file.
* The bound of the normalised loop on `ℓ₀`, `|Ŵ_{ℓ₀}| ≤ e^{B + I}`, follows from the bound of the
  sum over the nonempty families, the constant and the leading words
  (`StoppingTerms.TrivialTermBound.norm_dressedLoop_le`); the bound of the dressed loop of the
  class on every term is `DressedLoopForm.IsDressedCore.norm_value_le_of_tsum_regularWeight_le`
  (`Proof/LargeFieldTermBound.lean`).

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `def:dressed-loop`(ii),
  (iv), `eq:insertion-bound`, `eq:cross-bound`, `eq:family-sum`, `lem:term-bound`.
-/

@[expose] public section

open Finset PiTensorProduct

open scoped Matrix.Norms.L2Operator TensorProduct

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The traversals of a step -/

section Traversals

variable {n : ℕ} {κ : Type*} [DecidableEq κ] [Fintype κ]

/-- **The traversals of a step of the loops** `γ` ([WL] `def:dressed-loop`(ii), "the traversals of
the step"): the pairs `(c, ⌊p / s⌋)` of the positions `p` of the loops `γ_c`, for traversals of `s`
fine bonds.  These are the traversals `𝔫` with a site (`traversalSites γ s 𝔫`). -/
def loopTraversals (γ : κ → List (Bond n)) (s : ℕ) : Finset (κ × ℕ) :=
  (univ : Finset (Σ c, Fin (γ c).length)).image fun p ↦ (p.1, p.2 / s)

theorem mem_loopTraversals {γ : κ → List (Bond n)} {s : ℕ} {𝔫 : κ × ℕ} :
    𝔫 ∈ loopTraversals γ s ↔ ∃ p : Fin (γ 𝔫.1).length, p.1 / s = 𝔫.2 := by
  obtain ⟨c, m⟩ := 𝔫
  simp only [loopTraversals, mem_image, mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨c', p⟩, rfl, h⟩
    exact ⟨p, h⟩
  · rintro ⟨p, h⟩
    exact ⟨⟨c, p⟩, rfl, h⟩

/-- A traversal of the step of the loops has a site. -/
theorem traversalSites_nonempty_of_mem_loopTraversals {γ : κ → List (Bond n)} {s : ℕ}
    {𝔫 : κ × ℕ} (h : 𝔫 ∈ loopTraversals γ s) : (traversalSites γ s 𝔫).Nonempty := by
  obtain ⟨p, hp⟩ := mem_loopTraversals.1 h
  have := traversalSites_nonempty (γ := γ) (s := s) p
  rwa [hp] at this

/-- **The number of the traversals of a step** is at most `Σ_c ⌈|γ_c| / s⌉` ([WL]'s
`P_k(𝒞)`, the perimeter in the units of the step, for loops of whole traversals). -/
theorem card_loopTraversals_le (γ : κ → List (Bond n)) {s : ℕ} (hs : 0 < s) :
    (loopTraversals γ s).card ≤ ∑ c, ((γ c).length + s - 1) / s := by
  have hsub : loopTraversals γ s ⊆ (univ : Finset κ).biUnion fun c ↦
      (range (((γ c).length + s - 1) / s)).image (Prod.mk c) := by
    intro 𝔫 h𝔫
    obtain ⟨p, hp⟩ := mem_loopTraversals.1 h𝔫
    refine mem_biUnion.2 ⟨𝔫.1, mem_univ _, mem_image.2 ⟨𝔫.2, mem_range.2 ?_, rfl⟩⟩
    rw [← hp, Nat.div_lt_iff_lt_mul hs]
    have := Nat.lt_div_mul_add (a := (γ 𝔫.1).length + s - 1) hs
    have := p.2
    omega
  refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun c _ ↦ ?_))
  exact card_image_le.trans (card_range _).le

variable {g : CubeGrid n} {γ : κ → List (Bond n)}

/-- The traversals of a step which meet a group are traversals of the loops. -/
theorem InsertionGroup.traversalsAt_subset_loopTraversals (W : InsertionGroup g γ) (s : ℕ) :
    W.traversalsAt s ⊆ loopTraversals γ s :=
  image_subset_image (subset_univ _)

omit [Fintype κ] in
/-- **Every group contains a traversal** ([WL], the proof of `lem:term-bound`): a group has an
interval, and an interval a position. -/
theorem InsertionGroup.traversalsAt_nonempty (W : InsertionGroup g γ) (s : ℕ) :
    (W.traversalsAt s).Nonempty :=
  W.places_nonempty.image _

end Traversals

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {Λ : ℝ}

variable {k : ℕ} {t : CoreTerm C G k} {κ : Type*} [DecidableEq κ] [Fintype κ] {d : κ → ℕ}
  {π : ∀ c, UnitaryRep G (d c)} {γ : κ → List (Bond C.size)}

namespace DressedLoopForm

variable {F : DressedLoopForm t γ (d := d)} {c : DressedLoopConstants Λ} {b : DressedLoopBounds}
  {a : ℂ} {hG : G.LieInput}

omit [Fintype κ] in
variable (F a hG) in
/-- **The weights of the regular groups** `e^{θ(W)} ‖Y_W‖` at the field `x`, on the groups of the
term which are not attached (`regularGroups`), and `0` off them. -/
def regularWeight (x : t.Field) (W : TermGroup C γ t.label.ord_le) : ℝ :=
  F.regularGroups.indicator (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖) W

omit [Fintype κ] in
theorem regularWeight_nonneg (x : t.Field) (W : TermGroup C γ t.label.ord_le) :
    0 ≤ F.regularWeight a hG x W :=
  Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) W

omit [Fintype κ] in
/-- **Without attached groups every group is regular**. -/
theorem regularWeight_of_attached_eq_empty (h : F.attached = ∅) (x : t.Field) :
    F.regularWeight a hG x =
      F.groups.indicator fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖ := by
  ext W
  simp [regularWeight, regularGroups, h]

/-! ### The regular groups -/

/-- **The regular groups which are not cross groups** ([WL], the proof of `lem:term-bound`: "every
group contains a traversal, so that the sum over the groups which are neither attached nor of the
cross species is at most `Σ_𝔫 ν^{(k)}_𝔫`, the sum over the traversals of the step").
Assume summability at each traversal in `eq:insertion-bound` at the given field. The sum of
`e^{θ(W)} ‖Y_W‖` over these groups converges and is at most the sum of the weighted insertions
`ν^{(k)}_𝔫` at the traversals of the step. -/
theorem SummableInsertionWeight.summable_and_tsum_not_isCross_le {y : t.Field}
    (h : F.SummableInsertionWeight a hG y) :
    Summable ({W | W ∈ F.groups ∧ W ∉ F.attached ∧ ¬W.2.IsCross}.indicator fun W ↦
        Real.exp (F.θ W) * ‖F.insertionAt a hG y W‖) ∧
      ∑' W, {W | W ∈ F.groups ∧ W ∉ F.attached ∧ ¬W.2.IsCross}.indicator
        (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG y W‖) W ≤
          ∑ 𝔫 ∈ loopTraversals γ (C.L ^ k), F.insertionWeight a hG y 𝔫 := by
  refine summable_and_tsum_indicator_le_sum_indicator (u := F.boundGroups)
    (fun _ _ _ _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (fun W hW ↦ ?_)
    fun 𝔫 _ ↦ h 𝔫
  obtain ⟨𝔫, h𝔫⟩ := W.2.traversalsAt_nonempty (C.L ^ k)
  exact ⟨𝔫, W.2.traversalsAt_subset_loopTraversals _ h𝔫, hW.1, .inl hW.2, h𝔫⟩

omit [Fintype κ] in
/-- The regular groups in [WL] `lem:term-bound`. Assume summability in `eq:cross-bound`
at the given field. If the sum of `e^{θ(W)} ‖Y_W‖` over regular non-cross groups converges
to at most `R`, then the sum over all regular groups converges and is at most `R` plus the
sum over the cross species. -/
theorem SummableCrossWeight.summable_and_tsum_regular_le_add_of_not_isCross_le {y : t.Field}
    (h : F.SummableCrossWeight c a hG y) {R : ℝ}
    (hs : Summable ({W | W ∈ F.groups ∧ W ∉ F.attached ∧ ¬W.2.IsCross}.indicator fun W ↦
        Real.exp (F.θ W) * ‖F.insertionAt a hG y W‖))
    (hR : ∑' W, {W | W ∈ F.groups ∧ W ∉ F.attached ∧ ¬W.2.IsCross}.indicator
        (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG y W‖) W ≤ R) :
    Summable (F.regularWeight a hG y) ∧
      ∑' W, F.regularWeight a hG y W ≤
          R + ∑' W, {W | F.IsCrossSpecies W}.indicator
              (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG y W‖) W := by
  have h₂ := (h.summable_and_tsum_cross_le_sum
    (B := fun j ↦ ∑' W, (F.crossGroups j).indicator (F.crossWeight c a hG y) W)
    (fun _ _ ↦ le_rfl)).1
  have := summable_and_tsum_indicator_le_sum_indicator (s := (univ : Finset Bool))
    (A := F.regularGroups)
    (f := fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG y W‖)
    (u := fun i ↦ bif i then {W | W ∈ F.groups ∧ W ∉ F.attached ∧ ¬W.2.IsCross}
      else {W | F.IsCrossSpecies W})
    (fun _ _ _ _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    (fun W hW ↦ by
      by_cases hc : W.2.IsCross
      · exact ⟨false, mem_univ _, hW.1, hW.2, hc⟩
      · exact ⟨true, mem_univ _, hW.1, hW.2, hc⟩)
    (fun i _ ↦ by cases i; exacts [h₂, hs])
  refine ⟨this.1, this.2.trans ?_⟩
  rw [Fintype.sum_bool]
  exact add_le_add_left hR _

/-- **The regular groups** ([WL], the proof of `lem:term-bound`). Assume summability in
`eq:insertion-bound` and `eq:cross-bound` at the given field. The sum of `e^{θ(W)} ‖Y_W‖`
over the regular groups converges and is at most the sum of the weighted insertions
`ν^{(k)}_𝔫` at the traversals of the step plus the sum over the cross species. -/
theorem SummableInsertionWeight.summable_and_tsum_regular_le_add {y : t.Field}
    (h : F.SummableInsertionWeight a hG y) (hc : F.SummableCrossWeight c a hG y) :
    Summable (F.regularWeight a hG y) ∧
      ∑' W, F.regularWeight a hG y W ≤
          ∑ 𝔫 ∈ loopTraversals γ (C.L ^ k), F.insertionWeight a hG y 𝔫 +
            ∑' W, {W | F.IsCrossSpecies W}.indicator
              (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG y W‖) W :=
  have h₁ := h.summable_and_tsum_not_isCross_le
  hc.summable_and_tsum_regular_le_add_of_not_isCross_le h₁.1 h₁.2

namespace HasProductionBounds

/-- On the support, traversal sums bound the non-cross regular groups ([WL] `lem:term-bound`). -/
theorem summable_and_tsum_not_isCross_le (h : F.HasProductionBounds c b a hG) {y : t.Field}
    (hy : t.integrand y ≠ 0) :
    Summable ({W | W ∈ F.groups ∧ W ∉ F.attached ∧ ¬W.2.IsCross}.indicator fun W ↦
        Real.exp (F.θ W) * ‖F.insertionAt a hG y W‖) ∧
      ∑' W, {W | W ∈ F.groups ∧ W ∉ F.attached ∧ ¬W.2.IsCross}.indicator
        (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG y W‖) W ≤
          ∑ 𝔫 ∈ loopTraversals γ (C.L ^ k), F.insertionWeight a hG y 𝔫 :=
  (h.summable_insertionWeight y hy).summable_and_tsum_not_isCross_le

omit [Fintype κ] in
/-- On the support, add the cross sum to a given non-cross bound ([WL] `lem:term-bound`). -/
theorem summable_and_tsum_regular_le_add_of_not_isCross_le (h : F.HasProductionBounds c b a hG)
    {y : t.Field} (hy : t.integrand y ≠ 0) {R : ℝ}
    (hs : Summable ({W | W ∈ F.groups ∧ W ∉ F.attached ∧ ¬W.2.IsCross}.indicator fun W ↦
        Real.exp (F.θ W) * ‖F.insertionAt a hG y W‖))
    (hR : ∑' W, {W | W ∈ F.groups ∧ W ∉ F.attached ∧ ¬W.2.IsCross}.indicator
        (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG y W‖) W ≤ R) :
    Summable (F.regularWeight a hG y) ∧
      ∑' W, F.regularWeight a hG y W ≤
          R + ∑' W, {W | F.IsCrossSpecies W}.indicator
              (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG y W‖) W :=
  (h.summable_crossWeight y hy).summable_and_tsum_regular_le_add_of_not_isCross_le hs hR

/-- On the support, traversal and cross sums bound all regular groups ([WL] `lem:term-bound`). -/
theorem summable_and_tsum_regular_le_add (h : F.HasProductionBounds c b a hG) {y : t.Field}
    (hy : t.integrand y ≠ 0) :
    Summable (F.regularWeight a hG y) ∧
      ∑' W, F.regularWeight a hG y W ≤
          ∑ 𝔫 ∈ loopTraversals γ (C.L ^ k), F.insertionWeight a hG y 𝔫 +
            ∑' W, {W | F.IsCrossSpecies W}.indicator
              (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG y W‖) W :=
  (h.summable_insertionWeight y hy).summable_and_tsum_regular_le_add
    (h.summable_crossWeight y hy)

end HasProductionBounds

namespace IsDressedCore

/-- Non-cross regular groups of a dressed loop ([WL] `lem:term-bound`). -/
theorem summable_and_tsum_not_isCross_le (h : F.IsDressedCore π c b a hG) {y : t.Field}
    (hy : t.integrand y ≠ 0) :
    Summable ({W | W ∈ F.groups ∧ W ∉ F.attached ∧ ¬W.2.IsCross}.indicator fun W ↦
        Real.exp (F.θ W) * ‖F.insertionAt a hG y W‖) ∧
      ∑' W, {W | W ∈ F.groups ∧ W ∉ F.attached ∧ ¬W.2.IsCross}.indicator
        (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG y W‖) W ≤
          ∑ 𝔫 ∈ loopTraversals γ (C.L ^ k), F.insertionWeight a hG y 𝔫 :=
  h.toHasProductionBounds.summable_and_tsum_not_isCross_le hy

/-- Adding the cross species in a dressed loop ([WL] `lem:term-bound`). -/
theorem summable_and_tsum_regular_le_add_of_not_isCross_le (h : F.IsDressedCore π c b a hG)
    {y : t.Field} (hy : t.integrand y ≠ 0) {R : ℝ}
    (hs : Summable ({W | W ∈ F.groups ∧ W ∉ F.attached ∧ ¬W.2.IsCross}.indicator fun W ↦
        Real.exp (F.θ W) * ‖F.insertionAt a hG y W‖))
    (hR : ∑' W, {W | W ∈ F.groups ∧ W ∉ F.attached ∧ ¬W.2.IsCross}.indicator
        (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG y W‖) W ≤ R) :
    Summable (F.regularWeight a hG y) ∧
      ∑' W, F.regularWeight a hG y W ≤
          R + ∑' W, {W | F.IsCrossSpecies W}.indicator
              (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG y W‖) W :=
  h.toHasProductionBounds.summable_and_tsum_regular_le_add_of_not_isCross_le hy hs hR

/-- Sum over regular groups of a dressed loop ([WL] `lem:term-bound`). -/
theorem summable_and_tsum_regular_le_add (h : F.IsDressedCore π c b a hG) {y : t.Field}
    (hy : t.integrand y ≠ 0) :
    Summable (F.regularWeight a hG y) ∧
      ∑' W, F.regularWeight a hG y W ≤
          ∑ 𝔫 ∈ loopTraversals γ (C.L ^ k), F.insertionWeight a hG y 𝔫 +
            ∑' W, {W | F.IsCrossSpecies W}.indicator
              (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG y W‖) W :=
  h.toHasProductionBounds.summable_and_tsum_regular_le_add hy

/-- **The regular groups** ([WL], the proof of `lem:term-bound`, with `eq:insertion-bound` and
`eq:cross-bound`): on every term of the class, at a field of its support, the sum of
`e^{θ(W)} ‖Y_W‖` over the groups which are not attached converges and is at most the sum of the
right sides of `eq:insertion-bound` at the traversals of the step, at the background of the term,
plus `Σ_{1 ≤ j ≤ k} 2^{k-j+1} A^×_j`, with the growth factors `b.crossGrowth j` of the class for
`2^{k-j+1}`. -/
theorem summable_and_tsum_regular_le (h : F.IsDressedCore π c b a hG) {y : t.Field}
    (hy : t.integrand y ≠ 0) :
    Summable (F.regularWeight a hG y) ∧
      ∑' W, F.regularWeight a hG y W ≤
          ∑ 𝔫 ∈ loopTraversals γ (C.L ^ k),
              insertionBound c b t.label γ (t.backgroundField y) 𝔫 +
            ∑ j ∈ Icc 1 k, b.crossGrowth j * b.crossBound j :=
  ⟨(h.summable_and_tsum_regular_le_add hy).1, (h.summable_and_tsum_regular_le_add hy).2.trans
    (add_le_add (sum_le_sum fun 𝔫 _ ↦ h.insertionWeight_le y hy 𝔫)
      (h.summable_and_tsum_cross_le hy).2)⟩

/-! ### The term without large-field regions -/

/-- **The groups of the term without large-field regions** ([WL], the proof of `lem:term-bound`,
"The term `ℓ₀`": "there are no attached groups"): at a field of the support, the sum of
`e^{θ(W)} ‖Y_W‖` over the groups of the term converges and is at most the sum of the right sides
of `eq:insertion-bound` at the traversals of the step plus `Σ_{1 ≤ j ≤ k} A^×_j`. -/
theorem summable_and_tsum_groups_le_of_noLargeFields (h : F.IsDressedCore π c b a hG)
    (hZ : t.label.NoLargeFields) {y : t.Field} (hy : t.integrand y ≠ 0) :
    Summable (F.groups.indicator fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG y W‖) ∧
      ∑' W, F.groups.indicator (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG y W‖) W ≤
        ∑ 𝔫 ∈ loopTraversals γ (C.L ^ k),
            insertionBound c b t.label γ (t.backgroundField y) 𝔫 +
          ∑ j ∈ Icc 1 k, b.crossBound j := by
  have h₁ := h.summable_and_tsum_regular_le_add hy
  rw [regularWeight_of_attached_eq_empty (h.attached_eq_empty hZ)] at h₁
  exact ⟨h₁.1, h₁.2.trans (add_le_add (sum_le_sum fun 𝔫 _ ↦ h.insertionWeight_le y hy 𝔫)
    (h.summable_and_tsum_cross_le_of_noLargeFields hZ hy).2)⟩

/-- **The class-level form of [WL] `lem:term-bound`, the sum over the families on `ℓ₀`** (before
`eq:insertion-total`), for a dressed loop of the class
on the term without large-field regions: at a field of the support,
`|Σ_{𝔅 ≠ ∅} Q_k(𝔅) w_k(𝔅)| ≤ e^I - 1`, with `I` the sum of the right sides of
`eq:insertion-bound` at the traversals of the step plus `Σ_{1 ≤ j ≤ k} A^×_j`. -/
theorem norm_familySum_le_of_noLargeFields (h : F.IsDressedCore π c b a hG)
    (hZ : t.label.NoLargeFields) {y : t.Field} (hy : t.integrand y ≠ 0) :
    ‖F.familySum π a hG y‖ ≤ Real.exp (∑ 𝔫 ∈ loopTraversals γ (C.L ^ k),
        insertionBound c b t.label γ (t.backgroundField y) 𝔫 +
      ∑ j ∈ Icc 1 k, b.crossBound j) - 1 :=
  have hs := h.summable_and_tsum_groups_le_of_noLargeFields hZ hy
  (h.norm_familySum_le hs.1).trans (sub_le_sub_right (Real.exp_le_exp.2 hs.2) 1)

end IsDressedCore

/-! ### The bounds for the full class of [WL] `def:dressed-loop` -/

namespace IsDressed

variable (h : F.IsDressed π c b a hG)
include h

/-- [WL] `lem:term-bound` for non-cross regular groups of the full class. -/
theorem summable_and_tsum_not_isCross_le :
    type_of% (@h.toIsDressedCore.summable_and_tsum_not_isCross_le) :=
  h.toIsDressedCore.summable_and_tsum_not_isCross_le

/-- [WL] `lem:term-bound` for the full class, adding the cross groups. -/
theorem summable_and_tsum_regular_le_add_of_not_isCross_le :
    type_of% (@h.toIsDressedCore.summable_and_tsum_regular_le_add_of_not_isCross_le) :=
  h.toIsDressedCore.summable_and_tsum_regular_le_add_of_not_isCross_le

/-- [WL] `lem:term-bound` for the full class, summing regular groups. -/
theorem summable_and_tsum_regular_le_add :
    type_of% (@h.toIsDressedCore.summable_and_tsum_regular_le_add) :=
  h.toIsDressedCore.summable_and_tsum_regular_le_add

/-- [WL] `lem:term-bound` with `eq:insertion-bound` and `eq:cross-bound` for the full class. -/
theorem summable_and_tsum_regular_le :
    type_of% (@h.toIsDressedCore.summable_and_tsum_regular_le) :=
  h.toIsDressedCore.summable_and_tsum_regular_le

/-- [WL] `lem:term-bound` for all groups of the full class without large fields. -/
theorem summable_and_tsum_groups_le_of_noLargeFields :
    type_of% (@h.toIsDressedCore.summable_and_tsum_groups_le_of_noLargeFields) :=
  h.toIsDressedCore.summable_and_tsum_groups_le_of_noLargeFields

/-- [WL] `eq:family-sum` for the full class without large fields, omitting the leading word. -/
theorem norm_familySum_le_of_noLargeFields :
    type_of% (@h.toIsDressedCore.norm_familySum_le_of_noLargeFields) :=
  h.toIsDressedCore.norm_familySum_le_of_noLargeFields

end IsDressed

end DressedLoopForm

end CoreLean.WilsonLoop
