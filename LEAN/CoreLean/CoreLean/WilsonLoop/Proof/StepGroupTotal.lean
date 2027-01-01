module

public import CoreLean.WilsonLoop.Proof.GroupSum
public import CoreLean.WilsonLoop.Proof.ProductionBound
public import CoreLean.WilsonLoop.Proof.RootedSums

/-!
# The sum over all the groups of the step

The convergence in [WL] `thm:size-bound` rests on the sum of the products `P(𝒢)` over all the
groups of the step `k + 1`. A group which consists of a single old member contributes its norm
`‖Y_W‖_{(k)}`, and these norms are summed with `eq:old-sum` over the finitely many traversals. Every
other group has a cube in its domain, and is summed with `eq:size-bound-new` over the finitely many
cubes.

## Main statements

* `DressedLoopForm.IsDressed.tsum_groups_stepNorm_le`: the norms of the old groups sum to at most
  the number of traversals times the old sum.
* `StepGroup.tsum_singles_le`: the same bound for the groups of the step with a single old member
  (`StepGroup.singles`).
* `StepGroup.tsum_made_le`: the other groups, from the cube estimate `StepGroup.SizeBound`.
* `StepGroup.tsum_le_of_sizeBound`, `StepGroup.tsum_ne_top_of_sizeBound`: the sum over all the
  groups, and its finiteness when the old sum is finite.

## Implementation notes

The weight `p` of a group is arbitrary: only its comparisons with the old norm on the single old
members and with the majorant `B` on the other groups are used. The product given by
`StepGroup.exists_sizeBound_of_rootedSumLE` is prescribed only on the latter, and a carried member
has no factor of a transport.

## References

[WL] `eq:old-sum`, `thm:size-bound`, `eq:size-bound-new`, `cor:production-bound`.
-/

@[expose] public section

open Finset
open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {k : ℕ}
  {hk : k + 1 ≤ C.k} {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {Λ : ℝ}

/-! ### The old groups -/

namespace DressedLoopForm.IsDressed

variable [Fintype κ] {c : DressedLoopConstants Λ} {π : ∀ i, UnitaryRep G (d i)}
  {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}

/-- The weights in the summand of [WL] `eq:old-sum` are at least one, as `θ(W) ≥ 0`. -/
theorem stepNorm_le_supWeight (h : F.IsDressed π c b a hG) {W : TermGroup C γ t.label.ord_le}
    (hW : W ∈ F.groups) : F.stepNorm W ≤ F.supWeight c W := by
  have hθ := h.θ_nonneg W hW
  have hσ : 0 ≤ supSizeRate * c.ν * W.2.size :=
    mul_nonneg (mul_nonneg (by norm_num [supSizeRate]) c.ν_pos.le)
      (zero_le_one.trans W.2.one_le_size)
  have hext : 0 ≤ extentRate c.ν Λ * W.extent :=
    mul_nonneg c.extentRate_pos.le (W.2.extent_nonneg _ _)
  exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (Real.one_le_exp (by positivity)))

/-- [WL] `thm:size-bound`, the convergence: the sum of `‖Y_W‖_{(k)}` over the groups of the term
is at most the number of the traversals of the step `k` times the old sum of `eq:old-sum`. -/
theorem tsum_groups_stepNorm_le (h : F.IsDressed π c b a hG) :
    ∑' W, F.groups.indicator F.stepNorm W ≤ #(loopTraversals γ (C.L ^ k)) * F.oldSum c := by
  calc
    _ ≤ ∑ 𝔫 ∈ loopTraversals γ (C.L ^ k), ∑' W, (F.groupsAt 𝔫).indicator (F.supWeight c) W := by
      refine ENNReal.tsum_indicator_le_sum_tsum_indicator fun W hW ↦ ?_
      obtain ⟨𝔫, h𝔫⟩ := W.2.traversalsAt_nonempty (C.L ^ k)
      exact ⟨𝔫, W.2.traversalsAt_subset_loopTraversals _ h𝔫, ⟨hW, h𝔫⟩, h.stepNorm_le_supWeight hW⟩
    _ ≤ ∑ _𝔫 ∈ loopTraversals γ (C.L ^ k), F.oldSum c :=
      sum_le_sum fun 𝔫 _ ↦ F.tsum_supWeight_le_oldSum c 𝔫
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end DressedLoopForm.IsDressed

/-! ### The groups of the step -/

namespace StepGroup

variable {P : Finset (Finset (C.pi (k + 1) hk).Idx)}

variable (hk F P) in
/-- The groups of [WL] `def:groups-of-step` which consist of a single old member and nothing else,
the groups excluded from `eq:size-bound-new`. -/
def singles : Set (StepGroup hk F P) :=
  {A | A.IsSingleMember}

/-- The groups excluded from [WL] `eq:size-bound-new` consist of a single old member. -/
@[simp] theorem mem_singles
    {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
    {k N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k}
    {d : κ → ℕ} {hk : k + 1 ≤ C.k} {F : DressedLoopForm t γ (d := d)}
    {P : Finset (Finset (C.pi (k + 1) hk).Idx)} (A : StepGroup hk F P) :
    A ∈ singles hk F P ↔ A.IsSingleMember :=
  Iff.rfl

/-- A sum over the groups with a single old member is at most the sum over the old groups
([WL] `thm:size-bound`, the convergence): the member determines the group. -/
theorem tsum_singles_le_tsum_groups {p : StepGroup hk F P → ℝ≥0∞}
    {q : TermGroup C γ t.label.ord_le → ℝ≥0∞}
    (hp : ∀ (A : StepGroup hk F P) W, A.constituents = {.inl (.inl W)} → p A ≤ q W) :
    ∑' A, (singles hk F P).indicator p A ≤ ∑' W, F.groups.indicator q W := by
  rw [← _root_.tsum_subtype]
  choose W hW using fun A : singles hk F P ↦ A.1.isSingleMember_iff.mp A.2
  have hinj : Function.Injective W := fun A A' h ↦
    Subtype.ext (StepGroup.ext ((hW A).trans (h ▸ (hW A').symm)))
  refine (tsum_le_tsum fun A ↦ ?_).trans
    (tsum_comp_le_tsum_of_injective hinj (F.groups.indicator q))
  have hmem : W A ∈ F.groups := A.1.mem_groups _ (hW A ▸ mem_singleton_self _)
  rw [Set.indicator_of_mem hmem]
  exact hp A.1 _ (hW A)

section Made

variable [Finite κ]

/-- The weight of the size, the extent and the number of cubes in [WL] `eq:size-bound-new` is at
least one. -/
theorem le_weightedSize (A : StepGroup hk F P) {θ r νe : ℝ} (hθ : 0 ≤ θ) (hr : 0 ≤ r)
    (hνe : 0 ≤ νe) (S : ℝ≥0∞) : S ≤ A.weightedSize θ r νe S := by
  have hσ := mul_nonneg hr (zero_le_one.trans (A.toInsertionGroup.one_le_size C.M))
  have hext := mul_nonneg hνe (A.toInsertionGroup.extent_nonneg C.M (boxConstant * C.M))
  have hcard : (1 : ℝ) ≤ #A.toInsertionGroup.domain := by
    exact_mod_cast A.toInsertionGroup.domain_nonempty.card_pos
  exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2
    (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) hcard))

/-- The groups other than the single old members, weighted by at most the majorant `B` of
[WL] `eq:size-bound-new`, sum to at most its right side times the number of the cubes of the torus
(`thm:size-bound`, the convergence). -/
theorem tsum_made_le {ν νe R : ℝ} (hν : 0 ≤ ν) (hνe : 0 ≤ νe) {B : StepGroup hk F P → ℝ}
    (hB : SizeBound ν νe R B) {p : StepGroup hk F P → ℝ≥0∞}
    (hp : ∀ (A : StepGroup hk F P) Δ, A.IsMadeAt (.inr Δ) → p A ≤ ENNReal.ofReal (B A)) :
    ∑' A, (singles hk F P)ᶜ.indicator p A ≤
      Fintype.card (C.pi (k + 1) hk).Idx * ENNReal.ofReal (Real.exp (2 * ν) / ν * R) := by
  calc
    _ ≤ ∑ Δ : (C.pi (k + 1) hk).Idx, ∑' A : StepGroup hk F P, {A | A.IsMadeAt (.inr Δ)}.indicator
        (fun A ↦ A.weightedSize 0 (5 / 2 * ν) νe (ENNReal.ofReal (B A))) A := by
      refine ENNReal.tsum_indicator_le_sum_tsum_indicator fun A hA ↦ ?_
      obtain ⟨Δ, hΔ⟩ := A.toInsertionGroup.domain_nonempty
      have hmade : A.IsMadeAt (.inr Δ) := ⟨hA, hΔ⟩
      exact ⟨Δ, mem_univ _, hmade,
        (hp A Δ hmade).trans (A.le_weightedSize le_rfl (by positivity) hνe _)⟩
    _ ≤ ∑ _Δ : (C.pi (k + 1) hk).Idx, ENNReal.ofReal (Real.exp (2 * ν) / ν * R) :=
      sum_le_sum fun Δ _ ↦ hB Δ
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ]

end Made

variable [Fintype κ]

/-- The groups with a single old member, weighted by at most its norm, sum to at most the number of
traversals times the old sum ([WL] `thm:size-bound`, the convergence). -/
theorem tsum_singles_le {c : DressedLoopConstants Λ} {π : ∀ i, UnitaryRep G (d i)}
    {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput} (hF : F.IsDressed π c b a hG)
    {p : StepGroup hk F P → ℝ≥0∞}
    (hp : ∀ (A : StepGroup hk F P) W, A.constituents = {.inl (.inl W)} → p A ≤ F.stepNorm W) :
    ∑' A, (singles hk F P).indicator p A ≤ #(loopTraversals γ (C.L ^ k)) * F.oldSum c :=
  (tsum_singles_le_tsum_groups hp).trans hF.tsum_groups_stepNorm_le

variable {c : DressedLoopConstants Λ} {π : ∀ i, UnitaryRep G (d i)} {b : DressedLoopBounds}
  {a : ℂ} {hG : G.LieInput} {R : ℝ} {B : StepGroup hk F P → ℝ} {p : StepGroup hk F P → ℝ≥0∞}

/-- [WL] `thm:size-bound`, the convergence: the sum over all the groups of the step `k + 1`. The
single old members contribute at most the number of the traversals of the step `k` times the old sum
of `eq:old-sum`, the other groups at most the right side of `eq:size-bound-new` times the number of
the cubes of the torus. -/
theorem tsum_le_of_sizeBound (hF : F.IsDressed π c b a hG)
    (hB : SizeBound c.ν (extentRate c.ν Λ) R B)
    (hsingle : ∀ (A : StepGroup hk F P) W,
      A.constituents = {.inl (.inl W)} → p A ≤ F.stepNorm W)
    (hmade : ∀ (A : StepGroup hk F P) Δ, A.IsMadeAt (.inr Δ) → p A ≤ ENNReal.ofReal (B A)) :
    ∑' A, p A ≤ #(loopTraversals γ (C.L ^ k)) * F.oldSum c +
      Fintype.card (C.pi (k + 1) hk).Idx * ENNReal.ofReal (Real.exp (2 * c.ν) / c.ν * R) := by
  calc
    _ = ∑' A, (singles hk F P).indicator p A + ∑' A, (singles hk F P)ᶜ.indicator p A := by
      rw [← tsum_add]
      exact tsum_congr fun A ↦ (Set.indicator_self_add_compl_apply _ p A).symm
    _ ≤ _ := add_le_add (tsum_singles_le hF hsingle)
      (tsum_made_le c.ν_pos.le c.extentRate_pos.le hB hmade)

/-- [WL] `thm:size-bound`, the convergence: when the old sum of `eq:old-sum` is finite, the sum over
all the groups of the step `k + 1` is finite. -/
theorem tsum_ne_top_of_sizeBound (hF : F.IsDressed π c b a hG)
    (hB : SizeBound c.ν (extentRate c.ν Λ) R B)
    (hsingle : ∀ (A : StepGroup hk F P) W,
      A.constituents = {.inl (.inl W)} → p A ≤ F.stepNorm W)
    (hmade : ∀ (A : StepGroup hk F P) Δ, A.IsMadeAt (.inr Δ) → p A ≤ ENNReal.ofReal (B A))
    (hE : F.oldSum c ≠ ⊤) : ∑' A, p A ≠ ⊤ :=
  ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hE,
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top⟩)
    (tsum_le_of_sizeBound hF hB hsingle hmade)

end StepGroup

end CoreLean.WilsonLoop
