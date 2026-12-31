module

public import CoreLean.WilsonLoop.Proof.OccurrenceVertices
public import CoreLean.WilsonLoop.Proof.StepGroupSize

/-!
# The rooted totals of the dependent vertices — [WL] `thm:size-bound`

The count of [WL] `sec:count` describes a group of the step `k + 1` by vertices of three kinds:
member vertices, occurrence vertices and polymer vertices, with the weights
`w(v) = act(v) e^{4 ν s(v)}` of `eq:vertex-weights`.  The proof of `thm:size-bound` takes the
rooted sums of these weights from `prop:rooted-sums`: (ii) for the members, (iii) for the
occurrences and (iv), (v) for the polymers.  This file assembles them into the rooted totals
`StepGroup.RootedTotals` which `StepGroup.exists_sizeBound_of_rootedSumLE` consumes: the dependent
total `E_o = e^{1/60} K_box 𝖤_k + 6 K_box C_{S'} ρ_k` of `eq:rooted-totals` is proved here, while
the polymer total and the polymer weights are taken as hypotheses (`prop:rooted-sums`(iv), (v)).

## Main definitions

* `DressedLoopForm.vertexWeight`: the real weight `w(v)` of `eq:vertex-weights` of a vertex, with
  a given real weight on the polymer vertices.

## Main statements

* `StepGroup.mem_groups_of_inl_inl_mem_occurringVertices`,
  `StepGroup.isReferenceCluster_of_inl_inr_mem_occurringVertices`: the occurring member and
  occurrence vertices are groups of the form and clusters of the reference gas.
* `DressedLoopForm.IsDressed.rootedSumLE_memberWeight`: [WL] `prop:rooted-sums`(ii) as a bound of
  rooted sums (`SimpleGraph.RootedSumLE`).
* `DressedLoopForm.IsDressed.rootedSumLE_dependent_vertexWeight`: the rooted sums of the member and
  occurrence vertices are at most `E_o` (`eq:rooted-totals`).
* `DressedLoopForm.IsDressed.rootedTotals_vertexWeight`,
  `DressedLoopForm.IsDressed.exists_rootedTotals`: the rooted totals of `thm:size-bound`, for any
  real polymer weights which majorise the polymer activities and have rooted sums at most `E_f`.

## Implementation notes

The old sum `𝖤_k` is an extended real; the statements take a real bound `E` of it, as the class
provides one (`DressedLoopForm.IsDressed.oldSum_le`).  The occurrence bound
`DressedLoopForm.IsDressed.rootedSumLE_occurrenceWeight` assumes that the term has no large-field
regions, so the totals are those of the flat step.

## References

[WL] `eq:vertex-weights`, `eq:old-sum`, `prop:rooted-sums`(ii)–(iii), `thm:size-bound`,
`eq:rooted-totals`.
-/

@[expose] public section

open Finset SimpleGraph
open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

namespace DressedLoopForm

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {k : ℕ}
  {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  (F : DressedLoopForm t γ (d := d)) {Λ : ℝ}

open TermConstituent in
/-- **The real weight of a vertex** `w(v) = act(v) e^{4 ν s(v)}` ([WL] `eq:vertex-weights`):
`DressedLoopForm.memberWeight` at a member vertex, `DressedLoopForm.occurrenceWeight` at an
occurrence vertex, and the given real weight `u` at a polymer vertex. -/
def vertexWeight (c : DressedLoopConstants Λ) (hk' : k + 1 ≤ C.k)
    (u : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk')
      (TermGroup C γ t.label.ord_le) → ℝ) :
    TermConstituent γ t.label.ord_le hk' → ℝ
  | .inl (.inl W) => (F.memberWeight c hk' W).toReal
  | .inl (.inr o) => (F.occurrenceWeight c hk' o.1 o.2).toReal
  | .inr M => u M

section vertexWeight

variable (c : DressedLoopConstants Λ) (hk' : k + 1 ≤ C.k)
  (u : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk')
    (TermGroup C γ t.label.ord_le) → ℝ)

@[simp] theorem vertexWeight_member (W : TermGroup C γ t.label.ord_le) :
    F.vertexWeight c hk' u (.inl (.inl W)) = (F.memberWeight c hk' W).toReal := rfl

@[simp] theorem vertexWeight_occurrence (o : Multiset (TermGroup C γ t.label.ord_le) × ℕ) :
    F.vertexWeight c hk' u (.inl (.inr o)) = (F.occurrenceWeight c hk' o.1 o.2).toReal := rfl

@[simp] theorem vertexWeight_polymer
    (M : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk')
      (TermGroup C γ t.label.ord_le)) :
    F.vertexWeight c hk' u (.inr M) = u M := rfl

end vertexWeight

end DressedLoopForm

namespace StepGroup

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {k : ℕ}
  {hk' : k + 1 ≤ C.k} {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk').Idx)}

/-- The members of the occurring vertices are groups of the form ([WL] `thm:size-bound`). -/
theorem mem_groups_of_inl_inl_mem_occurringVertices {W : TermGroup C γ t.label.ord_le}
    (hW : .inl (.inl W) ∈ occurringVertices hk' F P) : W ∈ F.groups := by
  obtain ⟨A, hA⟩ := hW
  exact A.mem_groups W (A.mem_of_inl_mem_vertexSet hA)

/-- The occurring occurrence vertices are clusters of the reference gas with a positive
multiplicity ([WL] `thm:size-bound`). -/
theorem isReferenceCluster_of_inl_inr_mem_occurringVertices
    {o : Multiset (TermGroup C γ t.label.ord_le) × ℕ}
    (ho : .inl (.inr o) ∈ occurringVertices hk' F P) :
    F.IsReferenceCluster o.1 ∧ 1 ≤ o.2 := by
  obtain ⟨A, hA⟩ := ho
  obtain ⟨hn, hΓ⟩ := A.isTerm.isValidConstituent_inl_inr (A.mem_of_inl_mem_vertexSet hA)
  exact ⟨hΓ, Nat.one_le_iff_ne_zero.2 hn⟩

end StepGroup

namespace DressedLoopForm

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {k : ℕ}
  {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {Λ : ℝ}

namespace IsDressed

variable [Fintype κ] {π : ∀ i, UnitaryRep G (d i)} {c : DressedLoopConstants Λ}
  {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}

/-- **[WL] `prop:rooted-sums`(ii) as a bound of rooted sums**: under the first two conditions of
`eq:count-conditions`, and for a real bound `E ≥ 0` of the old sum `𝖤_k`, the rooted sums at the
cubes of `π_{k+1}` of the member vertices, with their cube sets `K(W)` and their real weights
`w(W) e^{2 b(W)}`, are at most `e^{1/60} K_box E` (`SimpleGraph.RootedSumLE`), read from
`tsum_memberWeight_cubeSet_le`. -/
theorem rootedSumLE_memberWeight (h : F.IsDressed π c b a hG) (hk' : k + 1 ≤ C.k)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hν : c.ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) (hL : 6 * 10 ^ 6 * Λ * unitConstant Λ ≤ C.L)
    {E : ℝ} (hE : 0 ≤ E) (hold : F.oldSum c ≤ ENNReal.ofReal E) :
    RootedSumLE (fun W : TermGroup C γ t.label.ord_le ↦ W.cubeSet (C.pi (k + 1) hk') Λ)
      (· ∈ F.groups)
      (fun W ↦ (F.memberWeight c hk' W).toReal *
        Real.exp (2 * (c.ν * #(W.cubeSet (C.pi (k + 1) hk') Λ))))
      (Real.exp (1 / 60) * (boxCount c.ν Λ (unitConstant Λ) C.L C.M * E)) := by
  have hΛ : 0 ≤ Λ := by linarith [one_div_pos.1 (c.ν_pos.trans_le hν)]
  have hK := boxCount_nonneg c.ν hΛ (unitConstant Λ) C.L C.M
  have hfin : F.oldSum c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hold
  refine RootedSumLE.of_tsum_indicator_ofReal_le (fun _ _ ↦ by positivity) (by positivity)
    fun Δ ↦ ?_
  calc _ ≤ ∑' W, {W | W ∈ F.groups ∧ Δ ∈ W.cubeSet (C.pi (k + 1) hk') Λ}.indicator
        (fun W ↦ F.memberWeight c hk' W *
          ENNReal.ofReal (Real.exp (2 * (c.ν * #(W.cubeSet (C.pi (k + 1) hk') Λ))))) W := by
        refine tsum_le_tsum fun W ↦ ?_
        by_cases hW : W ∈ F.groups ∧ Δ ∈ W.cubeSet (C.pi (k + 1) hk') Λ
        · rw [Set.indicator_of_mem
              (s := {W | Δ ∈ W.cubeSet (C.pi (k + 1) hk') Λ ∧ W ∈ F.groups}) hW.symm,
            Set.indicator_of_mem
              (s := {W | W ∈ F.groups ∧ Δ ∈ W.cubeSet (C.pi (k + 1) hk') Λ}) hW,
            ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (F.memberWeight_ne_top hk' hfin hW.1)]
        · rw [Set.indicator_of_notMem
            (s := {W | Δ ∈ W.cubeSet (C.pi (k + 1) hk') Λ ∧ W ∈ F.groups}) fun h ↦ hW h.symm]
          exact zero_le
    _ ≤ _ := h.tsum_memberWeight_cubeSet_le hk' hγ hν hL Δ
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul hK]
        gcongr

variable (hk' : k + 1 ≤ C.k) (P : Finset (Finset (C.pi (k + 1) hk').Idx))
  {u : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk')
    (TermGroup C γ t.label.ord_le) → ℝ}

open TermConstituent

/-- **The rooted sums of the dependent vertices** ([WL] `thm:size-bound`, `eq:rooted-totals`): on
the term without large-field regions, under the hypotheses of `prop:rooted-sums`(ii)–(iii) and for
a real bound `E ≥ 0` of the old sum `𝖤_k`, the rooted sums of the occurring member and occurrence
vertices are at most `E_o = e^{1/60} K_box E + 3 K_box · 2 C_{S'} ρ_k`, with
`b.productionBound = 2 C_{S'} ρ_k`. -/
theorem rootedSumLE_dependent_vertexWeight (h : F.IsDressed π c b a hG)
    (hZ : t.label.NoLargeFields)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hν : c.ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) (hL : 6 * 10 ^ 6 * Λ * unitConstant Λ ≤ C.L)
    (hρ : 5184 * unitConstant Λ * Real.exp (1 / 60) * b.productionBound ≤ c.ν)
    (hb : 0 ≤ b.productionBound) {E : ℝ} (hE : 0 ≤ E) (hold : F.oldSum c ≤ ENNReal.ofReal E) :
    RootedSumLE (vertexCubes Λ) (StepGroup.dependentVertices hk' F P)
      (rootedWeight (vertexCubes Λ) c.ν (F.vertexWeight c hk' u))
      (Real.exp (1 / 60) * (boxCount c.ν Λ (unitConstant Λ) C.L C.M * E) +
        3 * (boxCount c.ν Λ (unitConstant Λ) C.L C.M * b.productionBound)) := by
  rw [← add_zero (Real.exp (1 / 60) * _ + _)]
  refine .of_inl_inr (.of_inl_inr ?_ ?_) (.of_forall_not fun M hM ↦ Bool.false_ne_true hM.2)
  · exact (h.rootedSumLE_memberWeight hk' hγ hν hL hE hold).mono
      (fun _ hW ↦ StepGroup.mem_groups_of_inl_inl_mem_occurringVertices hW.1)
      fun _ _ ↦ le_rfl
  · exact (h.rootedSumLE_occurrenceWeight hZ hk' hγ hν hL hρ hb).mono
      (fun _ ho ↦ StepGroup.isReferenceCluster_of_inl_inr_mem_occurringVertices ho.1)
      fun _ _ ↦ le_rfl

/-- **The rooted totals of [WL] `thm:size-bound`** (`eq:rooted-totals`), with the real weights
`w(v)` of `eq:vertex-weights` (`DressedLoopForm.vertexWeight`): on the term without large-field
regions, under the hypotheses of `prop:rooted-sums`(ii)–(iii) and for a real bound `E ≥ 0` of the
old sum `𝖤_k`, the dependent total is `E_o = e^{1/60} K_box E + 3 K_box · 2 C_{S'} ρ_k`.
The polymer part is an input: real weights `u` which majorise `act(v) e^{4 ν s(v)}` at the
occurring polymer vertices, with the activities `R` before the cluster charges, and whose rooted
sums are at most `E_f` (`prop:rooted-sums`(iv), (v), with `E_f = E_α + E_β`). -/
theorem rootedTotals_vertexWeight (h : F.IsDressed π c b a hG) (hZ : t.label.NoLargeFields)
    (B : Multiset (Finset (C.pi (k + 1) hk').Idx) → ℝ)
    (R : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk')
      (TermGroup C γ t.label.ord_le) → ℝ≥0∞)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hν : c.ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) (hL : 6 * 10 ^ 6 * Λ * unitConstant Λ ≤ C.L)
    (hρ : 5184 * unitConstant Λ * Real.exp (1 / 60) * b.productionBound ≤ c.ν)
    (hb : 0 ≤ b.productionBound) {E : ℝ} (hE : 0 ≤ E) (hold : F.oldSum c ≤ ENNReal.ofReal E)
    (hu : ∀ v, .inr v ∈ StepGroup.occurringVertices hk' F P → 0 ≤ u v ∧
      ENNReal.ofReal (Real.exp (4 * c.ν * v.polymerCubeSize Λ)) *
        (R v * ∏ Γ ∈ v.clusters, StepGroup.clusterCharge B Γ) ≤ ENNReal.ofReal (u v))
    {Ef : ℝ}
    (hfree : RootedSumLE (fun v ↦ v.vertexCubes Λ)
      (fun v ↦ .inr v ∈ StepGroup.occurringVertices hk' F P)
      (fun v ↦ u v * Real.exp (2 * (c.ν * #(v.vertexCubes Λ)))) Ef) :
    StepGroup.RootedTotals hk' F P c B R (F.vertexWeight c hk' u) Ef
      (Real.exp (1 / 60) * (boxCount c.ν Λ (unitConstant Λ) C.L C.M * E) +
        3 * (boxCount c.ν Λ (unitConstant Λ) C.L C.M * b.productionBound)) where
  nonneg
    | .inl (.inl _), _ => ENNReal.toReal_nonneg
    | .inl (.inr _), _ => ENNReal.toReal_nonneg
    | .inr M, hM => (hu M hM).1
  majorant
    | .inl (.inl W), hW => (ENNReal.ofReal_toReal (F.memberWeight_ne_top hk'
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hold)
        (StepGroup.mem_groups_of_inl_inl_mem_occurringVertices hW))).ge
    | .inl (.inr o), _ => (ENNReal.ofReal_toReal (F.occurrenceWeight_ne_top c hk' o.1 o.2)).ge
    | .inr M, hM => (hu M hM).2
  free := by
    rw [← zero_add Ef]
    exact .of_inl_inr (.of_forall_not fun _ ho ↦ ho.2 rfl)
      (hfree.mono (fun _ hM ↦ hM.1) fun _ _ ↦ le_rfl)
  dependent := h.rootedSumLE_dependent_vertexWeight hk' P hZ hγ hν hL hρ hb hE hold

/-- **[WL] `thm:size-bound`, the rooted totals**: under the hypotheses of
`rootedTotals_vertexWeight`, some majorant of the vertex weights has the rooted totals `E_f` and
`E_o = e^{1/60} K_box E + 3 K_box · 2 C_{S'} ρ_k` of `eq:rooted-totals`, as
`StepGroup.exists_sizeBound_of_rootedSumLE` asks. -/
theorem exists_rootedTotals (h : F.IsDressed π c b a hG) (hZ : t.label.NoLargeFields)
    (B : Multiset (Finset (C.pi (k + 1) hk').Idx) → ℝ)
    (R : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk')
      (TermGroup C γ t.label.ord_le) → ℝ≥0∞)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hν : c.ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) (hL : 6 * 10 ^ 6 * Λ * unitConstant Λ ≤ C.L)
    (hρ : 5184 * unitConstant Λ * Real.exp (1 / 60) * b.productionBound ≤ c.ν)
    (hb : 0 ≤ b.productionBound) {E : ℝ} (hE : 0 ≤ E) (hold : F.oldSum c ≤ ENNReal.ofReal E)
    (hu : ∀ v, .inr v ∈ StepGroup.occurringVertices hk' F P → 0 ≤ u v ∧
      ENNReal.ofReal (Real.exp (4 * c.ν * v.polymerCubeSize Λ)) *
        (R v * ∏ Γ ∈ v.clusters, StepGroup.clusterCharge B Γ) ≤ ENNReal.ofReal (u v))
    {Ef : ℝ}
    (hfree : RootedSumLE (fun v ↦ v.vertexCubes Λ)
      (fun v ↦ .inr v ∈ StepGroup.occurringVertices hk' F P)
      (fun v ↦ u v * Real.exp (2 * (c.ν * #(v.vertexCubes Λ)))) Ef) :
    ∃ w, StepGroup.RootedTotals hk' F P c B R w Ef
      (Real.exp (1 / 60) * (boxCount c.ν Λ (unitConstant Λ) C.L C.M * E) +
        3 * (boxCount c.ν Λ (unitConstant Λ) C.L C.M * b.productionBound)) :=
  ⟨_, h.rootedTotals_vertexWeight hk' P hZ B R hγ hν hL hρ hb hE hold hu hfree⟩

end IsDressed

end DressedLoopForm

end CoreLean.WilsonLoop
