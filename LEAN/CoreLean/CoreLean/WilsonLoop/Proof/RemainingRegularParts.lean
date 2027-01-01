module

public import CoreLean.WilsonLoop.Core.TermsInSet
public import CoreLean.WilsonLoop.Proof.LayerComponentCost
public import CoreLean.WilsonLoop.Proof.TrivialTermLowerBound
import CoreLean.WilsonLoop.Core.EffectiveActionBound
import CoreLean.WilsonLoop.Core.LabelTerms

/-!
# The second family and the uncollected terms on the whole torus

For [WL] `prop:large-field-weight`, `thm:densities`(ii)–(iii), separate the two sums of
Core `cor:totals` that remain after the first family.

## Main statements

* `TermAction.rPartIn_univ` and `TermAction.secondRegularPart_eq_secondPartIn_univ_sub`
  identify the sums of Core `def:lower-cells`, `def:left-behind` on the whole torus.
* `Label.NoLargeFields.norm_sum_cutoffAction_le` bounds the counterterm with arbitrary
  real coefficients by the sum of their absolute values times a common action bound.
* `CoreTerm.norm_remainingRegularParts_le` reduces the remaining estimate at a tested
  background without large fields to those two sums and the sum of the absolute values
  of the second coefficients.
* `CoreTerm.hasRemainingRegularBound_of_layer_sums` evaluates both layer sums on the
  last layer to give a bound for a single term, conditional on the two estimates.

## Implementation notes

For the counterterm in Core `sec:regular-values` we use the plaquette estimate separately
at every scale. This needs no cancellation and no admissibility of the density cutoffs
as test functions for Core `eq:theorem-two`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop

variable {N n : ℕ} {C : CubeSystem} {G : GaugeGroup N}

namespace TermAction

variable {P : Type*} (T : TermAction N C P) (D : DensityCouplings N C) (ℓ : Label C n)
  (a : ℂ) (hG : G.LieInput) (U : Config N C.size)

/-- Every uncollected domain counts in the whole torus, with the same subtraction
at the trivial pair (Core `def:left-behind`, `def:density`(iii)). -/
theorem rPartIn_univ : T.rPartIn ℓ a hG univ U = T.rPart ℓ a hG U := by
  exact sum_congr rfl fun j _ ↦ sum_congr (filter_true_of_mem fun X hX ↦
    Label.mem_domainsIn.2 ⟨(mem_rDomains.1 hX).1, subset_univ _⟩) fun _ _ ↦ rfl

/-- The second family of [WL] `eq:regular-part` is the second-family sum of
Core `def:lower-cells`, `def:left-behind` on the torus minus the full counterterm.
The base points still range over the inner region at each scale. -/
theorem secondRegularPart_eq_secondPartIn_univ_sub :
    T.secondRegularPart D ℓ a hG U =
      secondPartIn D ℓ a hG univ U -
        ∑ j : Fin n, (D.βc (j + 1) : ℂ) * weightedAction (T.cutoff (j + 1)) U := by
  rw [secondRegularPart, sum_sub_distrib, secondPartIn]
  refine congrArg (· - _) (sum_congr rfl fun j _ ↦ sum_congr rfl fun z _ ↦ ?_)
  rw [filter_true_of_mem fun X hX ↦
    (Label.mem_domainsIn_of_mem_baseDomains hX).2 (subset_univ _), sum_sub_distrib]
  rfl

end TermAction

variable [NeZero N] {ℓ : Label C n} {V : GField G C.size} {g : ℝ}

namespace Label.NoLargeFields

/-- A sum of cutoff actions with arbitrary real coefficients, as in the counterterm
of Core `sec:regular-values`. We bound each scale separately using only `0 ≤ φ_j ≤ 1`. -/
theorem norm_sum_cutoffAction_le (h : ℓ.NoLargeFields)
    (hp : ℓ.LayerPlaquettesLE V (fun _ ↦ g / 2)) {φ : ℕ → Site C.size → ℝ}
    (hφ : ℓ.AreCutoffs φ) (b : ℕ → ℝ) :
    ‖∑ j : Fin n, (b (j + 1) : ℂ) * weightedAction (φ (j + 1)) V.toConfig‖ ≤
      (∑ j : Fin n, |b (j + 1)|) * (3 / 4 * g ^ 2 * (C.cellNum n : ℝ) ^ 4) := by
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hj := hφ _ (ℓ.succ_le_k j) (Nat.succ_pos _) j.isLt
  exact h.norm_weightedAction_le_of_abs_le hp fun x ↦ by
    rw [abs_of_nonneg (hj.nonneg x)]
    exact hj.le_one x

end Label.NoLargeFields

/-- The two remaining sums in [WL] `prop:large-field-weight` at any field with
scaled plaquettes bounded by `g / 2`. The estimate for the second counterterm uses
no cancellation or cutoff admissibility in Core `eq:theorem-two`. -/
theorem TermAction.norm_remainingRegularParts_le_of_layerPlaquettesLE {P : Type*}
    (T : TermAction N C P) (D : DensityCouplings N C) (a : ℂ) (hG : G.LieInput)
    (h : ℓ.NoLargeFields) (hφ : ℓ.AreCutoffs T.cutoff)
    (hp : ℓ.LayerPlaquettesLE V (fun _ ↦ g / 2)) :
    ‖T.secondRegularPart D ℓ a hG V.toConfig + T.rPart ℓ a hG V.toConfig‖ ≤
      ‖TermAction.secondPartIn D ℓ a hG univ V.toConfig‖ + ‖T.rPartIn ℓ a hG univ V.toConfig‖ +
        (∑ j : Fin n, |D.βc (j + 1)|) * (3 / 4 * g ^ 2 * (C.cellNum n : ℝ) ^ 4) := by
  rw [T.secondRegularPart_eq_secondPartIn_univ_sub, ← T.rPartIn_univ,
    sub_add_eq_add_sub]
  exact (norm_sub_le _ _).trans
    (add_le_add (norm_add_le _ _) (h.norm_sum_cutoffAction_le hp hφ D.βc))

/-- On the tested history of a density term without large fields, the left side of
`HasRemainingRegularBound` is controlled by the two sums before the counterterm and
the absolute values of the second coefficients ([WL] `prop:large-field-weight`,
Core `cor:totals`).
At positive order minimality puts the background in the regular fields at radius
`a₀v` (Core `def:minimal`), so one can use `g = 2 a₀v` throughout the history.
This parameter need not be the running coupling of [WL] `eq:trivial-term-action`. -/
theorem CoreTerm.norm_remainingRegularParts_le [CompactSpace G.carrier]
    {t : CoreTerm C G n} {c : DensityConstants C G} {D : DensityCouplings N C}
    {S : DensitySpaces N C} (ht : t.IsDensityTerm c D S) (h : t.label.NoLargeFields)
    {x : t.Field} (hx : x ∈ t.history) (hχ : t.testFunction c x ≠ 0) :
    ‖t.action.secondRegularPart D t.label (C.spacing 0) c.hG (t.backgroundConfig x) +
      t.action.rPart t.label (C.spacing 0) c.hG (t.backgroundConfig x)‖ ≤
      ‖TermAction.secondPartIn D t.label (C.spacing 0) c.hG univ (t.backgroundConfig x)‖ +
        ‖t.action.rPartIn t.label (C.spacing 0) c.hG univ (t.backgroundConfig x)‖ +
        (∑ j : Fin n, |D.βc (j + 1)|) * (3 * c.a₀v ^ 2 * (C.cellNum n : ℝ) ^ 4) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [TermAction.secondRegularPart, TermAction.rPart, TermAction.secondPartIn,
      TermAction.rPartIn]
  have ha : 0 < c.a₀v := c.minimiser.a₀v_pos
  have hU := (ht.background_isMinimal (Nat.one_le_iff_ne_zero.mpr hn) x hx hχ).1.1
  have hp : t.label.LayerPlaquettesLE (t.backgroundField x) (fun _ ↦ 2 * c.a₀v / 2) := by
    rw [backgroundField_eq, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
    exact Label.layerPlaquettesLE_extend_of_mem_regularFields ha.le hU _
  rw [backgroundConfig_eq, show 3 * c.a₀v ^ 2 = 3 / 4 * (2 * c.a₀v) ^ 2 by ring]
  exact t.action.norm_remainingRegularParts_le_of_layerPlaquettesLE D _ _ h ht.cutoff hp

namespace CoreTerm

variable {t : CoreTerm C G n}

omit [NeZero N] in
/-- The sums over layers in the bounds of Core `cor:totals` on a term without large
fields. On the whole torus both counts (cells meeting the set and centres in the set)
count the entire layer. Only the last layer contributes. -/
theorem sum_mul_layerCount_univ_of_noLargeFields (h : t.label.NoLargeFields) (w : Fin n → ℝ) :
    (∑ i : Fin n, (∑ j : Fin n with j ≤ i, w j) *
      (t.layerCount (i + 1) (t.label.succ_le_k i) univ : ℝ)) =
        (∑ j : Fin n, w j) * (C.cellNum n : ℝ) ^ 4 := by
  cases n with
  | zero => simp
  | succ n =>
    have hcount (i : Fin (n + 1)) :
        t.layerCount (i + 1) (t.label.succ_le_k i) univ =
          if (i : ℕ) + 1 = n + 1 then C.cellNum (n + 1) ^ 4 else 0 := by
      rw [t.layerCount_eq_layerCellCount,
        DomainSeq.layerCellCount_eq_layerCount _ _ CubeGrid.isUnion_univ]
      exact h.layerCount_univ i.isLt
    rw [sum_eq_single_of_mem (Fin.last n) (mem_univ _)]
    · rw [hcount, Fin.val_last, ite_eq_left rfl, Nat.cast_pow,
        filter_true_of_mem fun j _ ↦ Fin.le_last j]
    · intro i _ hi
      have hne : (i : ℕ) + 1 ≠ n + 1 := fun e ↦ hi (Fin.ext (Nat.succ.inj e))
      rw [hcount, ite_eq_right hne, Nat.cast_zero, mul_zero]

/-- The conclusion needed in [WL] `prop:large-field-weight` from the two layer
estimates of Core `sec:regular-values` before the counterterm. The estimates are
assumed here for every tested background on the torus, in the form expected from
`StepFrame.exists_norm_secondPartIn_le` and `StepFrame.exists_norm_rPartIn_le`
at `Y = univ`. The resulting constant can depend on the scale and the term. -/
theorem hasRemainingRegularBound_of_layer_sums [CompactSpace G.carrier]
    {c : DensityConstants C G} {D : DensityCouplings N C} {S : DensitySpaces N C}
    (ht : t.IsDensityTerm c D S) (h : t.label.NoLargeFields) {s r : Fin n → ℝ}
    (hs : ∀ x ∈ t.history, t.testFunction c x ≠ 0 →
      ‖TermAction.secondPartIn D t.label (C.spacing 0) c.hG univ (t.backgroundConfig x)‖ ≤
        ∑ i : Fin n, (∑ j : Fin n with j ≤ i, s j) *
          (t.layerCount (i + 1) (t.label.succ_le_k i) univ : ℝ))
    (hr : ∀ x ∈ t.history, t.testFunction c x ≠ 0 →
      ‖t.action.rPartIn t.label (C.spacing 0) c.hG univ (t.backgroundConfig x)‖ ≤
        ∑ i : Fin n, (∑ j : Fin n with j ≤ i, r j) *
          (t.layerCount (i + 1) (t.label.succ_le_k i) univ : ℝ)) :
    t.HasRemainingRegularBound c D
      ((∑ j, s j) + (∑ j, r j) + (∑ j : Fin n, |D.βc (j + 1)|) * (3 * c.a₀v ^ 2)) := by
  intro x hx hχ
  have hs' := hs x hx hχ
  have hr' := hr x hx hχ
  rw [sum_mul_layerCount_univ_of_noLargeFields h] at hs' hr'
  rw [add_mul, add_mul, mul_assoc (∑ j : Fin n, |D.βc (j + 1)|)]
  exact (norm_remainingRegularParts_le ht h hx hχ).trans
    (add_le_add (add_le_add hs' hr') le_rfl)

end CoreTerm

end CoreLean.WilsonLoop
