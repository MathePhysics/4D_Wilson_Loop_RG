module

public import CoreLean.RAF8
public import CoreLean.WilsonLoop.Core.StepLocalisationRows

/-!
# The real constraint rows of moved data on an old sequence

On the old sequence of a step, `Ω_j = ∅` for `j > n`, data which agree with the averages of a
configuration `U` below the layer `n` and are moved by `e^{iB'}` on the layer `n` have the
principal constraint field `a_n⁻¹B'` on the bonds of the layer `n` and `0` elsewhere (upstream's
`RetainedUnit.principalConstraintField_moved`).  Where the move vanishes off the rows of a
selection `E` (`LBond.IsLevelRow`: the first end in `Ω_n` and the bond in `E`), this field is the
constraint field of the chart, `Lattices.SeqDom.localisationRows`.

The old sequence need not be full: a bond of the layer `n` may have its first end outside `Ω_n`.
The rows of the chart vanish there, so the move has to vanish there too; in the Core the moves
`B'` live on `𝖻(𝒪)`, whose first ends lie in `Ω_n` (`DomainSeq.centre_mem_Ω_of_mem_bondsMeeting`).

## Main statements

* `Lattices.SeqDom.constraints_of_move`: the constraint is defined and its field is the rows of the
  chart, on any sequence with `Ω_j = ∅` for `j > n`.

## References

* Core `prop:action-fluctuation` (the remark after it), `eq:constraint-field`,
  `lem:remainder-local`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.Lattices.SeqDom

open SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational

variable {N l n : ℕ} [NeZero N] [NeZero l] {G : GaugeGroup N} {T : SeqDom}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- A sequence with no domain above the order `n` is its own old sequence of the order `n`. -/
theorem oldSeq_eq_self (hΩ : ∀ j, n < j → T.Ω j = ∅) : oldSeq T n = T := by
  have h : T.Ω = fun j ↦ if j ≤ n then T.Ω j else ∅ := by
    funext j
    split_ifs with hj
    · rfl
    · exact hΩ j (by omega)
  cases T
  unfold oldSeq
  congr 1
  exact h.symm

/-- **The constraint rows of data moved on the layer `n` of an old sequence** (Core
`prop:action-fluctuation` and the remark after it: "On the bonds of `𝒪` the constraint field is
`a_n⁻¹B'`"): on a sequence with `Ω_j = ∅` for `j > n`, let the data `V` agree with the averages
of `U` below the layer `n`, and at a bond `c` of the layer `n` be `e^{iB'(b)}` times them, `b` the
bond of `T^{(n)}` of `c`.  Let the form `B'` have values in `𝔤`, `‖B'‖_∞ < log 2`, and vanish at
the bonds of the layer `n` which are not rows of the selection `E` (`LBond.IsLevelRow`).  Then the
nearby constraint of `V` relative to the averages of `U` is defined, and its principal field is
the rows `a_n⁻¹B'` of the chart (`localisationRows`).  Upstream's `principalConstraintField_moved`
computes the field on the old sequence. -/
theorem constraints_of_move (hΩ : ∀ j, n < j → T.Ω j = ∅) (hn : n ≤ T.k) (hG : G.LieInput)
    (hl : nn (hS T) T.mT T.k n = l) (E : Finset (Fin 4 × Site l)) {B : Form1 N l}
    (hB : ∀ μ x, B μ x ∈ G.lie) (hb : ‖B‖ < Real.log 2)
    (hE : ∀ c : LBond T, c.scale = n → ¬c.IsLevelRow hl E →
      B (c.levelBond hl).1 (c.levelBond hl).2 = 0)
    {U : Config N (SequenceAverages.N0 T)} {V : LBond T → GLN}
    (hlt : ∀ c : LBond T, c.scale < n → V c = layerData T U c)
    (heq : ∀ c : LBond T, c.scale = n →
      V c = expU (Complex.I • B (c.levelBond hl).1 (c.levelBond hl).2) * layerData T U c) :
    RetainedNearbyConstraintDefined T V (layerData T U) ∧
      principalConstraintField T V (layerData T U) = T.localisationRows hG hl E B := by
  have ht : ∃ Q : SeqDom, T = oldSeq Q n := ⟨T, (oldSeq_eq_self hΩ).symm⟩
  obtain ⟨Q, rfl⟩ := ht
  let A : Form1 N (nn (hS Q) Q.mT Q.k n) := fun μ x ↦ B μ (x.cast hl)
  have ha : ∀ μ x, ‖A μ x‖ < Real.log 2 := fun μ x ↦
    ((norm_le_pi_norm (B μ) (x.cast hl)).trans (norm_le_pi_norm B μ)).trans_lt hb
  have he : V = oldData Q n (layerData Q U) (AverageHolo.moveC (averaged Q U n) A) := by
    funext c
    by_cases hc : c.scale < n
    · rw [hlt c hc, layerData_oldSeq Q n U, oldData_scale_lt Q n _ _ c hc,
        oldData_scale_lt Q n _ _ c hc]
    · have hcn : c.scale = n := le_antisymm (scale_oldSeq_le Q c) (not_lt.1 hc)
      rw [heq c hcn, layerData_oldSeq Q n U, oldData_scale_n Q n _ _ c hc,
        oldData_scale_n Q n _ _ c hc]
      rfl
  rw [he]
  refine ⟨constraintDefined_moved Q U A ha, funext fun c ↦ ?_⟩
  rw [principalConstraintField_moved Q hn U A ha, localisationRows_apply]
  by_cases hr : c.IsLevelRow hl E
  · rw [ite_eq_left hr.1, ite_eq_left hr,
      RelativeAverage.piProj_self hG (G.lie_subset_lieC (hB _ _))]
    rfl
  · rw [ite_eq_right hr]
    split_ifs with hs
    · change _ • B (c.levelBond hl).1 (c.levelBond hl).2 = 0
      rw [hE c hs hr, smul_zero]
    · rfl

end CoreLean.Lattices.SeqDom
