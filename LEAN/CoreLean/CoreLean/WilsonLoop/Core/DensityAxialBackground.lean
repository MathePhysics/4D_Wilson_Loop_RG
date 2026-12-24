module

public import CoreLean.WilsonLoop.Core.Density
public import CoreLean.WilsonLoop.Core.LabelBackground

@[expose] public section

/-!
# The background of a term of a density is the axial minimiser of its data

`def:density`(i) of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) takes for the background
`U_n` of a term the minimal configuration on `W⁺` for the data of the label at the field of the
term.  The predicate `CoreLean.WilsonLoop.IsDensityTerm` asks only that the background be minimal
(`IsDensityTerm.background_isMinimal`): the representative of the minimal orbit of `𝒢_𝐁` is part of
the data of a term.  The construction takes the representative in the axial gauge
(`lem:axial-representative`): the background of the label at the data, `Label.background`.  This
file records that choice as a property of a term and derives from it the clause (i) of the
predicate.

## Main definitions

* `CoreLean.WilsonLoop.CoreTerm.HasAxialBackground`: at the orders `n ≥ 1`, at every field, the
  background of the term is the background of its label at the data of that field
  (`Label.background`, the measurable axial minimiser).

## Main statements

* `CoreLean.WilsonLoop.CoreTerm.HasAxialBackground.background_eq`,
  `CoreLean.WilsonLoop.CoreTerm.HasAxialBackground.backgroundField_eq`: for a term of a density,
  at every order, the background of the term is the background of its label at its data.
* `CoreLean.WilsonLoop.CoreTerm.HasAxialBackground.background_eq_axialMinimiser`: under
  `MinimalOrbit` on `W⁺`, at the orders `n ≥ 1`, it is the axial minimiser.
* `CoreLean.WilsonLoop.CoreTerm.HasAxialBackground.background_isMinimal`: the clause (i)
  `IsDensityTerm.background_isMinimal`, for a term whose data are regular on `W⁺` with the constant
  `a^v_1` at the fields of the history set where the test function does not vanish.

## Implementation notes

* **The hypotheses.**  Of the hypotheses of `CoreLean.WilsonLoop.isMinimal_axialMinimiser` on `W⁺`,
  the bonds with an end in `Ω₁` (`Label.containsΩOneBonds_supportPlus`), `2L ≤ RM` and the numbers
  are discharged here.  That `MinimalOrbit` holds on `W⁺` and that `W⁺` contains the blocks of its
  layer bonds follow from `W⁺` being a support of the sequence of the label (`def:label`,
  `thm:support`), and the regularity of the data at the fields of the term is
  `prop:history-regular`; these are left to the construction.  `HasAxialBackground` asks nothing at
  the order `0`, where the background of a term of a density is the datum `V₀`
  (`IsDensityTerm.background_eq_data`), as is the background of the label.
* **Measurability.**  The background of every term is a measurable function of its fields, as a
  component of its state (`CoreTerm.measurable_background`, from the field
  `CoreTerm.measurable_state`).  `HasAxialBackground` asks for `Label.background`, built on
  `CoreLean.WilsonLoop.measurableAxialMinimiser`: it is measurable with no hypothesis
  (`Label.measurable_background`), and the axial minimiser under `MinimalOrbit` and the bounds on
  the numbers (`Label.background_eq_axialMinimiser`).  So the measurability of the background
  component of the constructed states rests on no sorried theorem.  The same holds for the
  boundary fields, `Label.Formation.boundaryFields` of the background
  (`IsDensityTerm.boundaryField_eq`): they are formed with `DomainSeq.localisedMinimiser`, the
  measurable axial minimiser of the localised sequence, and are measurable with no hypothesis
  (`Label.Formation.measurable_boundaryFields`).
* **The group.**  The statements do not assume the group connected; the Core's group is compact and
  connected (`sec:group`).  Where `thm:minimiser` enters, it is the hypothesis `MinimalOrbit`, which
  `exists_isMinimalOrbit` proves for a connected group.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ} [CompactSpace G.carrier] [NeZero N]

namespace CoreTerm

variable (t : CoreTerm C G n) (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales)

/-- **The background of the term is the background of its label at its data** (Core,
`def:density`(i) with `lem:axial-representative` and `thm:minimiser`): at the orders `n ≥ 1`, at
every field `x`, the background `U_n(x)` on `W⁺` is `Label.background` of the data at `x`: the
minimal field in the axial gauge for the rule `𝔱`, with the numbers `a^v_0`, `a^v_1` of the tests
`c.cubeTest`, in its measurable form.  This agrees with "the background is the axial minimiser of
the data" under `MinimalOrbit` on `W⁺` and the bounds on the numbers
(`HasAxialBackground.background_eq_axialMinimiser`), and is measurable in the data with no
hypothesis (`Label.measurable_background`).  At the order `0` the background of a term of a density
is the datum `V₀` (`IsDensityTerm.background_eq_data`), which is also the background of the label
(`HasAxialBackground.background_eq`), and nothing is asked here. -/
def HasAxialBackground : Prop :=
  1 ≤ n → ∀ x, t.background x = t.label.background c.cubeTest 𝔱 (t.data x)

variable {t c 𝔱}

/-- **The background of a term with an axial background, at every order**: for a term of a
density it is the background of its label at its data, by `HasAxialBackground` at the orders
`n ≥ 1` and by `IsDensityTerm.background_eq_data` at the order `0`. -/
theorem HasAxialBackground.background_eq (h : t.HasAxialBackground c 𝔱) {D : DensityCouplings N C}
    {S : DensitySpaces N C} (ht : t.IsDensityTerm c D S) (x : t.Field) :
    t.background x = t.label.background c.cubeTest 𝔱 (t.data x) := by
  rcases eq_or_ne n 0 with hn | hn
  · rw [ht.background_eq_data hn x, Label.background_of_ord_eq_zero _ _ hn]
  · exact h (Nat.one_le_iff_ne_zero.2 hn) x

/-- **The background of a term with an axial background on the torus** is the background of its
label on the torus at its data (`Label.backgroundField`). -/
theorem HasAxialBackground.backgroundField_eq (h : t.HasAxialBackground c 𝔱)
    {D : DensityCouplings N C} {S : DensitySpaces N C} (ht : t.IsDensityTerm c D S)
    (x : t.Field) :
    t.backgroundField x = t.label.backgroundField c.cubeTest 𝔱 (t.data x) := by
  rw [CoreTerm.backgroundField_eq, h.background_eq ht x, Label.backgroundField_eq]

/-- **An axial background is the axial minimiser** (Core, `def:density`(i),
`lem:axial-representative`, `thm:minimiser`): at the orders `n ≥ 1`, if `W⁺` contains the blocks of
the bonds of the layers it reads (`def:support`) and the minimal orbit theorem holds on `W⁺`
(`thm:minimiser`, `thm:support`), the background of the term is the axial minimiser of its data. -/
theorem HasAxialBackground.background_eq_axialMinimiser (h : t.HasAxialBackground c 𝔱)
    (hWL : t.label.toDomainSeq.ContainsLayerBlocks t.label.supportPlus) {B₃ : ℝ}
    (H : MinimalOrbit c.hr t.label.toDomainSeq t.label.supportPlus c.hG c.a₀v c.a₁v B₃)
    (hn : 1 ≤ n) (x : t.Field) :
    t.background x = axialMinimiser c.hr t.label.toDomainSeq t.label.supportPlus c.hG 𝔱 c.a₀v
      c.a₁v (t.data x) := by
  rw [h hn x, Label.background_eq_axialMinimiser (Nat.one_le_iff_ne_zero.1 hn) hWL H
    c.minimiser.a₁v_pos.le c.minimiser.a₀v_pos.le c.minimiser.a₀v_le_regAvgSmallConst]
  rfl

/-- **The clause (i) of `IsDensityTerm` for an axial background**: if the background of the term is
the background of its label at its data, `W⁺` contains the blocks of the bonds of the layers it
reads (`def:support`), the minimal orbit theorem holds on `W⁺` (`thm:minimiser`, `thm:support`),
and the data are regular on `W⁺` with the constant `a^v_1` at the fields of the history set where
the test function does not vanish (`prop:history-regular`), then the background is minimal there. -/
theorem HasAxialBackground.background_isMinimal (h : t.HasAxialBackground c 𝔱)
    (hWL : t.label.toDomainSeq.ContainsLayerBlocks t.label.supportPlus) {B₃ : ℝ}
    (H : MinimalOrbit c.hr t.label.toDomainSeq t.label.supportPlus c.hG c.a₀v c.a₁v B₃)
    (hreg : ∀ x ∈ t.history, t.testFunction c x ≠ 0 →
      IsRegularData c.hr t.label.toDomainSeq t.label.supportPlus (t.data x) c.a₁v) :
    1 ≤ n → ∀ x ∈ t.history, t.testFunction c x ≠ 0 →
      IsMinimal c.hr t.label.toDomainSeq t.label.supportPlus c.hG c.a₀v (t.data x)
        (t.background x) := fun hn x hx hx0 ↦ by
  rw [h.background_eq_axialMinimiser hWL H hn x]
  exact isMinimal_axialMinimiser C.two_mul_L_le_mul_pow_eM hWL
    t.label.containsΩOneBonds_supportPlus H c.minimiser.a₁v_pos.le (hreg x hx hx0)

end CoreTerm

end WilsonLoop

end CoreLean
