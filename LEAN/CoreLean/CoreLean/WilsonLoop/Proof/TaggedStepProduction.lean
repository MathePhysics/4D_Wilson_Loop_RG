module

public import CoreLean.WilsonLoop.Proof.ProductionBound
import CoreLean.WilsonLoop.Proof.StepGroupCovering

/-!
# The production sum of a form whose new groups come from the groups of a step

The estimates of [WL] `thm:size-bound` and `cor:production-bound` concern the groups of the step
(`StepGroup`). A form `H` of the next term has tagged groups (`TermGroup`). Here the production
sum `eq:size-bound` of `H` is bounded by the sum over the groups of the step, when every group of
`H` in the sum is the tagged group of one of them.

## Main statements

* `StepGroup.isTouchConn_domain_and_card_le_toTaggedGroup` shows that a tagged step group
  has a connected domain with at most `σ` cubes.
* `DressedLoopForm.weightedSize_toTaggedGroup` and `DressedLoopForm.tsum_taggedProduction_le`:
  the weight identity and sum comparison for a choice of size factor.
* `DressedLoopForm.tsum_taggedProduction_le_of_surjOn`: the comparison restricted to any
  set of witnesses covering the selected tags.
* `DressedLoopForm.tsum_taggedProduction_le_of_witness`: the sum with a size assigned to
  each tag, using one witness per selected tag for both bounds.
* `DressedLoopForm.productionWeight_toTaggedGroup`: the production weight of a tagged group of the
  step is its `StepGroup.weightedSize`.
* `DressedLoopForm.tsum_productionWeight_stepGroups_le`: the production sum at a cube or a
  traversal, with the further factor `e^{r ν σ}` for `r ≤ 7/16`.
* `DressedLoopForm.enhancedProduction_of_stepGroups`: the sum with the factor `e^{7/16 ν σ}` is at
  most `3/2 b`, and the domains of its groups are connected with at most `σ` cubes.

## Implementation notes

The set `E` removes groups from the sum, for instance those made by the `𝐑`-operation; it is empty
at an ordinary step. Only the class of the old form is used. Of the form `H` the theorems assume
that each group in the sum has a witness satisfying the bounds on `θ` and the production size.
When several groups of the step have the same tagged group, one such witness suffices.

## References

[WL] `def:groups-of-step`, `lem:group-covering`, `thm:size-bound`, `cor:production-bound`,
`eq:size-bound`, `lem:cross-wrapping`.
-/

@[expose] public section

open Finset
open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k N : ℕ} {Λ : ℝ} {G : GaugeGroup N} {t : CoreTerm C G k} {u : CoreTerm C G (k + 1)}
  {d : κ → ℕ} {hk : k + 1 ≤ C.k} {F : DressedLoopForm t γ (d := d)}
  {P : Finset (Finset (C.pi (k + 1) hk).Idx)}

/-- [WL] `lem:group-covering`(iv) and `lem:cross-wrapping`(i). A tagged ordinary
step group has a connected domain with at most `σ` cubes. -/
theorem StepGroup.isTouchConn_domain_and_card_le_toTaggedGroup [Fintype κ]
    (A : StepGroup hk F P) {i : ℕ} {W : TermGroup C γ hk} {π : ∀ j, UnitaryRep G (d j)}
    {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
    {m : ℕ} [NeZero m] {h : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {q : ℕ}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m h ℓ Λ q) (hF : F.IsDressed π c b a hG)
    (hP : ∀ Z ∈ P, Cubes.IsConn Z)
    (hW : W = ⟨Fin.last k, A.toInsertionGroup.toTaggedGroup i C.M⟩) :
    Cubes.IsTouchConn W.2.domain ∧ (#W.2.domain : ℝ) ≤ W.2.size := by
  rw [hW]
  exact ⟨A.isTouchConn_domain hF hP hγ, A.toInsertionGroup.card_domain_le_size C.M⟩

@[deprecated (since := "2027-01-01")]
alias StepGroup.isTouchConn_domain_and_card_le_of_pack :=
  StepGroup.isTouchConn_domain_and_card_le_toTaggedGroup

namespace DressedLoopForm

variable (H : DressedLoopForm u γ (d := d)) (c : DressedLoopConstants Λ)

/-- [WL] `eq:size-bound`, including the extra exponential, with an arbitrary size factor
`S`. The same identity applies to a supremum on the current space and to the size recorded
at production (`eq:production-space`). -/
theorem weightedSize_toTaggedGroup [Finite κ] (r : ℝ) (A : StepGroup hk F P) {i : ℕ}
    {W : TermGroup C γ hk} (S : ℝ≥0∞)
    (hW : W = ⟨Fin.last k, A.toInsertionGroup.toTaggedGroup i C.M⟩) :
    ENNReal.ofReal (Real.exp (r * c.ν * W.2.size)) *
        (ENNReal.ofReal (Real.exp (H.θ W + W.sizeWeight c.ν Λ) * #W.2.domain) * S) =
      A.weightedSize (H.θ W) ((1 + r) * c.ν) (extentRate c.ν Λ) S := by
  have hsize : W.2.size = A.toInsertionGroup.size C.M := by subst hW; rfl
  have hextent : W.extent = A.toInsertionGroup.extent C.M (boxConstant * C.M) := by subst hW; rfl
  have hcard : #W.2.domain = #A.toInsertionGroup.domain := by subst hW; rfl
  rw [StepGroup.weightedSize, TermGroup.sizeWeight, hsize, hextent, hcard,
    ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
  ring_nf

/-- The production weight of a tagged group of the step with the further factor
`e^{r ν σ}` ([WL] `eq:size-bound`). This specialises `weightedSize_toTaggedGroup` to
the production size `H.productionSize W` of the tagged group. -/
theorem productionWeight_toTaggedGroup [Finite κ] (r : ℝ) (A : StepGroup hk F P) {i : ℕ}
    {W : TermGroup C γ hk}
    (hW : W = ⟨Fin.last k, A.toInsertionGroup.toTaggedGroup i C.M⟩) :
    ENNReal.ofReal (Real.exp (r * c.ν * W.2.size)) * H.productionWeight c W =
      A.weightedSize (H.θ W) ((1 + r) * c.ν) (extentRate c.ν Λ) (H.productionSize W) :=
  weightedSize_toTaggedGroup H c r A (H.productionSize W) hW

variable {H c} {p : (κ × ℕ) ⊕ (C.pi (k + 1) hk).Idx} {E : Set (TermGroup C γ hk)}
  {m : ℕ} [NeZero m] {h : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {q : ℕ}
  {pack : StepGroup hk F P → TermGroup C γ hk} {tag : StepGroup hk F P → ℕ}

/-- [WL] `cor:production-bound` on tags covered by a chosen set `T` of step groups.
Assume coverage (`def:groups-of-step`) and the cube estimate (`thm:size-bound`). The
bounds on `θ`, size and weight (`cor:production-bound`) are assumed only on groups of
`T` made at `p`. One witness per tag suffices, even when `pack` is many-to-one. -/
theorem tsum_taggedProduction_le_of_surjOn [Finite κ] {B θ : StepGroup hk F P → ℝ} {R r : ℝ}
    {S : StepGroup hk F P → ℝ≥0∞} {s : Set (TermGroup C γ hk)} {w : TermGroup C γ hk → ℝ≥0∞}
    {T : Set (StepGroup hk F P)}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m h ℓ Λ q) (hr : r ≤ 7 / 16)
    (hcov : Set.SurjOn pack {A | A.IsMadeAt p ∧ A ∈ T} s)
    (hB : StepGroup.SizeBound c.ν (extentRate c.ν Λ) R B)
    (hθ : ∀ A, A.IsMadeAt p → A ∈ T → θ A ≤ c.ν * A.toInsertionGroup.size C.M / 16)
    (hS : ∀ A, A.IsMadeAt p → A ∈ T → S A ≤
      ENNReal.ofReal (3 * Real.exp (c.ν * A.toInsertionGroup.size C.M) * B A))
    (hw : ∀ A, A.IsMadeAt p → A ∈ T → w (pack A) ≤
      A.weightedSize (θ A) ((1 + r) * c.ν) (extentRate c.ν Λ) (S A)) :
    ∑' W, s.indicator w W ≤ ENNReal.ofReal (6 * Real.exp (2 * c.ν) / c.ν * R) := by
  refine le_trans ?_ (StepGroup.tsum_production_le hγ hB c.ν_pos.le hr p
    (θ := T.indicator θ) (S := T.indicator S) ?_ ?_)
  · rw [← _root_.tsum_subtype]
    refine (tsum_mono_subtype w hcov).trans ((tsum_image_le_tsum_comp w pack _).trans ?_)
    refine (tsum_le_tsum fun A ↦ ?_).trans (tsum_comp_le_tsum_of_injective Subtype.val_injective _)
    obtain ⟨A, hA, hT⟩ := A
    rw [Set.indicator_of_mem (show A ∈ {A : StepGroup hk F P | A.IsMadeAt p} from hA),
      Set.indicator_of_mem hT, Set.indicator_of_mem hT]
    exact hw A hA hT
  · intro A hA
    refine Set.indicator_apply_le' (hθ A hA) fun _ ↦ ?_
    exact div_nonneg (mul_nonneg c.ν_pos.le
      (zero_le_one.trans (A.toInsertionGroup.one_le_size C.M))) (by norm_num)
  · exact fun A hA ↦ Set.indicator_apply_le' (hS A hA) fun _ ↦ zero_le

/-- [WL] `cor:production-bound` for a selected set of tags. Assume coverage by groups
made at `p` (`def:groups-of-step`) and the cube estimate (`thm:size-bound`). The bounds
on `θ`, size and weight (`cor:production-bound`) are assumed here only for groups made
at `p` whose tags belong to `s`. -/
theorem tsum_taggedProduction_le [Finite κ] {B θ : StepGroup hk F P → ℝ} {R r : ℝ}
    {S : StepGroup hk F P → ℝ≥0∞} {s : Set (TermGroup C γ hk)} {w : TermGroup C γ hk → ℝ≥0∞}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m h ℓ Λ q) (hr : r ≤ 7 / 16)
    (hcov : ∀ W ∈ s, ∃ A, A.IsMadeAt p ∧ pack A = W)
    (hB : StepGroup.SizeBound c.ν (extentRate c.ν Λ) R B)
    (hθ : ∀ A, A.IsMadeAt p → pack A ∈ s → θ A ≤ c.ν * A.toInsertionGroup.size C.M / 16)
    (hS : ∀ A, A.IsMadeAt p → pack A ∈ s → S A ≤
      ENNReal.ofReal (3 * Real.exp (c.ν * A.toInsertionGroup.size C.M) * B A))
    (hw : ∀ A, A.IsMadeAt p → pack A ∈ s → w (pack A) ≤
      A.weightedSize (θ A) ((1 + r) * c.ν) (extentRate c.ν Λ) (S A)) :
    ∑' W, s.indicator w W ≤ ENNReal.ofReal (6 * Real.exp (2 * c.ν) / c.ν * R) := by
  refine tsum_taggedProduction_le_of_surjOn (T := pack ⁻¹' s) hγ hr ?_ hB hθ hS hw
  intro W hW
  obtain ⟨A, hA, rfl⟩ := hcov W hW
  exact ⟨A, ⟨hA, hW⟩, rfl⟩

/-- [WL] `cor:production-bound` with an arbitrary size factor `S` on a set of tags `s`.
The sum includes the further factor `e^{r ν σ}` for `r ≤ 7/16`. Taking `r = 7/16` gives
the enhanced sum of `cor:production-bound`.
Assume the cube estimate of `thm:size-bound` and coverage by ordinary groups made at `p`
(`def:groups-of-step`). For each tag, assume the bounds on `θ` and `S` of
`cor:production-bound` for one such witness, with no condition on other preimages. -/
theorem tsum_taggedProduction_le_of_witness [Finite κ] {B : StepGroup hk F P → ℝ} {R r : ℝ}
    (H : DressedLoopForm u γ (d := d)) (S : TermGroup C γ hk → ℝ≥0∞)
    {s : Set (TermGroup C γ hk)}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m h ℓ Λ q) (hr : r ≤ 7 / 16)
    (hpack : ∀ A, pack A = ⟨Fin.last k, A.toInsertionGroup.toTaggedGroup (tag A) C.M⟩)
    (hcov : ∀ W ∈ s, ∃ A, A.IsMadeAt p ∧ pack A = W ∧ H.θ W ≤ c.ν * W.2.size / 16 ∧
      S W ≤ ENNReal.ofReal (3 * Real.exp (c.ν * W.2.size) * B A))
    (hB : StepGroup.SizeBound c.ν (extentRate c.ν Λ) R B) :
    ∑' W, s.indicator (fun W ↦ ENNReal.ofReal (Real.exp (r * c.ν * W.2.size)) *
      (ENNReal.ofReal (Real.exp (H.θ W + W.sizeWeight c.ν Λ) * #W.2.domain) * S W)) W ≤
        ENNReal.ofReal (6 * Real.exp (2 * c.ν) / c.ν * R) := by
  -- Retain just the witnesses satisfying both bounds, even if other groups share the tag.
  let T := {A : StepGroup hk F P |
    H.θ (pack A) ≤ c.ν * A.toInsertionGroup.size C.M / 16 ∧
    S (pack A) ≤
      ENNReal.ofReal (3 * Real.exp (c.ν * A.toInsertionGroup.size C.M) * B A)}
  refine tsum_taggedProduction_le_of_surjOn (p := p) (pack := pack) (T := T)
    (θ := fun A ↦ H.θ (pack A)) (S := fun A ↦ S (pack A)) hγ hr ?_ hB
    (fun _ _ hA ↦ hA.1) (fun _ _ hA ↦ hA.2)
    (fun A _ _ ↦ (weightedSize_toTaggedGroup H c r A _ (hpack A)).le)
  intro W hW
  obtain ⟨A, hA, rfl, hbounds⟩ := hcov W hW
  have hsize : (pack A).2.size = A.toInsertionGroup.size C.M := by rw [hpack A]; rfl
  rw [hsize] at hbounds
  exact ⟨A, ⟨hA, hbounds⟩, rfl⟩

/-- **The production sum of the next form** ([WL] `cor:production-bound`, `eq:size-bound`), over
its groups made at the cube or traversal `p` and outside `E`. Take `r = 0` for the production
clause and `r = 7/16` for the cross and wrapping species. For each group in the sum, `hcov`
assumes a group of the step at `p` with that tagged group (expected from `def:groups-of-step`).
It requires the upper bound on `θ` of `cor:production-bound` and assumes the production size
bound for this witness (expected from the same corollary). The cube estimate `hB` is assumed
here (expected from `thm:size-bound`). -/
theorem tsum_productionWeight_stepGroups_le [Finite κ] {B : StepGroup hk F P → ℝ} {R r : ℝ}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m h ℓ Λ q) (hr : r ≤ 7 / 16)
    (hpack : ∀ A, pack A = ⟨Fin.last k, A.toInsertionGroup.toTaggedGroup (tag A) C.M⟩)
    (hcov : ∀ W ∈ H.groups, W.IsMadeAt p → W ∉ E → ∃ A, A.IsMadeAt p ∧ pack A = W ∧
      H.θ W ≤ c.ν * W.2.size / 16 ∧
      H.productionSize W ≤ ENNReal.ofReal (3 * Real.exp (c.ν * W.2.size) * B A))
    (hB : StepGroup.SizeBound c.ν (extentRate c.ν Λ) R B) :
    ∑' W, {W | W ∈ H.groups ∧ W.IsMadeAt p ∧ W ∉ E}.indicator
      (fun W ↦ ENNReal.ofReal (Real.exp (r * c.ν * W.2.size)) * H.productionWeight c W) W ≤
        ENNReal.ofReal (6 * Real.exp (2 * c.ν) / c.ν * R) :=
  tsum_taggedProduction_le_of_witness H H.productionSize
    (s := {W | W ∈ H.groups ∧ W.IsMadeAt p ∧ W ∉ E}) hγ hr hpack
    (fun W hW ↦ hcov W hW.1 hW.2.1 hW.2.2) hB

/-- **The production sum with the further factor, and the domains of its groups** ([WL]
`lem:group-covering`(iv), `cor:production-bound`, as used in the proof of `lem:cross-wrapping`(i)),
for the groups of the form `H` of the next term made at the cube or traversal `p` and outside `E`.
Their domains are connected with at most `σ(W)` cubes, and their production weights with the
factor `e^{7/16 ν σ(W)}` sum to at most `3/2 b`; for `b = C_{S'} ρ_{k+1}` this is the last
statement of `cor:production-bound`. For `E = ∅` the conclusion is
`DressedLoopForm.HasEnhancedProduction H c p (3 / 2 * b)`.

We assume the same witnesses, bounds on `θ` and production sizes, and cube estimate as in
`tsum_productionWeight_stepGroups_le`. The budget `hR` is assumed here (expected from
`cor:production-bound` for small coupling). -/
theorem enhancedProduction_of_stepGroups [Fintype κ] {π : ∀ i, UnitaryRep G (d i)}
    {d₀ : DressedLoopBounds} {a : ℂ} {hG : G.LieInput} {B : StepGroup hk F P → ℝ} {R b : ℝ}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m h ℓ Λ q) (hF : F.IsDressed π c d₀ a hG)
    (hP : ∀ Z ∈ P, Cubes.IsConn Z)
    (hpack : ∀ A, pack A = ⟨Fin.last k, A.toInsertionGroup.toTaggedGroup (tag A) C.M⟩)
    (hcov : ∀ W ∈ H.groups, W.IsMadeAt p → W ∉ E → ∃ A, A.IsMadeAt p ∧ pack A = W ∧
      H.θ W ≤ c.ν * W.2.size / 16 ∧
      H.productionSize W ≤ ENNReal.ofReal (3 * Real.exp (c.ν * W.2.size) * B A))
    (hB : StepGroup.SizeBound c.ν (extentRate c.ν Λ) R B)
    (hR : 6 * Real.exp (2 * c.ν) / c.ν * R ≤ 3 / 2 * b) :
    (∀ W ∈ H.groups, W.IsMadeAt p → W ∉ E →
      Cubes.IsTouchConn W.2.domain ∧ (#W.2.domain : ℝ) ≤ W.2.size) ∧
    ∑' W, {W | W ∈ H.groups ∧ W.IsMadeAt p ∧ W ∉ E}.indicator
      (fun W ↦ ENNReal.ofReal (Real.exp (7 / 16 * c.ν * W.2.size)) * H.productionWeight c W) W ≤
        ENNReal.ofReal (3 / 2 * b) := by
  refine ⟨fun W hW hp hE ↦ ?_, (tsum_productionWeight_stepGroups_le hγ le_rfl hpack hcov hB).trans
    (ENNReal.ofReal_le_ofReal hR)⟩
  obtain ⟨A, -, rfl, -⟩ := hcov W hW hp hE
  exact A.isTouchConn_domain_and_card_le_toTaggedGroup hγ hF hP (hpack A)

end DressedLoopForm

end CoreLean.WilsonLoop
