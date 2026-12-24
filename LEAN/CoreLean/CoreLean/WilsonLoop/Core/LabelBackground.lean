module

public import CoreLean.WilsonLoop.Core.AxialMinimiser
public import CoreLean.WilsonLoop.Core.Label

@[expose] public section

/-!
# The background of a label at data

A term of a density of the order `n` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:density`(i)) carries the background `U_n`: the minimal configuration on `W⁺` of the sequence
of its label for the data at its field, unique up to the gauge transformations `𝒢_𝐁`
(`thm:minimiser`(ii)); the constructions take the representative in the axial gauge
(`lem:axial-representative`).  This file defines that background as a function of the data, for a
label and the numbers of the tests, measurably and with no hypothesis, and identifies it with the
axial minimiser under the hypotheses of `thm:minimiser`.

## Main definitions

* `CoreLean.WilsonLoop.Label.background`: the background on `W⁺` of a label at data: the measurable
  axial minimiser of its sequence (`measurableAxialMinimiser`) at the orders `n ≥ 1`, the datum
  `V₀` at the order `0`.
* `CoreLean.WilsonLoop.Label.backgroundField`: the same continued off `W⁺` by the datum `V₀`, a
  gauge field of the torus.

## Main statements

* `Label.measurable_background`, `Label.measurable_backgroundField`: both are measurable functions
  of the data, with no hypothesis.
* `Label.background_of_ord_eq_zero`, `Label.background_of_ord_ne_zero`, and the same for
  `backgroundField`: the two cases.
* `Label.background_eq_axialMinimiser`: at the orders `n ≥ 1`, under `MinimalOrbit` on `W⁺`, the
  containment of the layer blocks and the bounds on the numbers, the background is the axial
  minimiser (`axialMinimiser`), the minimal configuration of the Core in the axial gauge.
* `CubeSystem.two_mul_L_le_mul_pow_eM`, `Label.containsΩOneBonds_supportPlus`: two of the
  hypotheses of the minimiser theorems, discharged for the sequences of the labels.

## Implementation notes

* **The order `0`.**  The Core's condition (i) asks at the order `0` for the minimal configuration
  with the data `V₀`, which the proof of `thm:inductive` takes to be `V₀` itself; the background
  of the terms of `ϱ₀` is the datum (`CoreTerm.IsDensityTerm.background_eq_data`, ledger #100), and
  so is the background of a label of the order `0` here.
* **Measurability.**  The background is built on `measurableAxialMinimiser`, which is measurable
  with no hypothesis and is the axial minimiser under the hypotheses of `thm:minimiser`
  (`measurableAxialMinimiser_eq_of_le`).  So functions of the background (the exponent of a term at
  the background of the field `eq:step-field`, inside the inner integral of a step) are measurable
  without `MinimalOrbit`.
* The numbers are a `CubeTestParams` (those of the tests, which the step carries) and a transport
  rule `𝔱`.

## References

* Core, `def:density`(i), `thm:minimiser`, `lem:axial-representative`, `thm:support`.
-/

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- `2L ≤ 27 M` for the block size `M = L^{eM}` of the sequences of domains of the labels: the
condition `2L ≤ RM` of the minimiser theorems for these sequences (`L² M₂ ≤ M`,
`def:parameters`). -/
theorem CubeSystem.two_mul_L_le_mul_pow_eM (C : CubeSystem) : 2 * C.L ≤ 27 * C.L ^ C.eM :=
  C.mul_L_le_mul_pow (by norm_num) (by have := C.eM₂_add_two_le; omega)

/-- **`W⁺` contains the bonds with an end in `Ω₁`**: at the order `n ≥ 1`, `W⁺ = Ω₁^{∼2}` contains
the cubes of `π₁` which touch a cube of `Ω₁`, hence both ends of a bond with an end in `Ω₁`; at the
order `0`, `W⁺ = 𝕋`. -/
theorem Label.containsΩOneBonds_supportPlus {ord : ℕ} (ℓ : Label C ord) :
    ℓ.toDomainSeq.ContainsΩOneBonds ℓ.supportPlus := by
  rcases Nat.eq_zero_or_pos ord with h0 | h1
  · rintro b -
    rw [ℓ.supportPlus_of_ord_eq_zero h0]
    exact mem_bondsIn.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  set g := C.pi 1 (Nat.succ_le_of_lt h1 |>.trans ℓ.ord_le)
  -- a site within the distance `1` of `Ω₁` lies in `W⁺`
  have key : ∀ y z : Site C.size, y ∈ ℓ.Ω 1 → Blocks.dinf z y ≤ 1 → z ∈ ℓ.supportPlus := by
    intro y z hy hzy
    have hc : g.cubeOf y ∈ g.inner (ℓ.Ω 1) := by
      rw [← (ℓ.isUnion_Ω 1 h1).unionSites_inner, CubeGrid.mem_unionSites] at hy
      exact hy
    rw [ℓ.supportPlus_of_one_le h1, CubeGrid.mem_unionSites, Cubes.mem_enlargeIter]
    exact ⟨_, hc, (g.near_cubeOf_of_dinf_le hzy).symm.mono (by norm_num)⟩
  rintro ⟨μ, x⟩ (h | h) <;> refine mem_bondsIn.2 ⟨?_, ?_⟩
  · exact key x x h (by simp)
  · exact key x _ h (dinf_add_unit x μ)
  · exact key _ x h (by rw [Blocks.dinf_comm]; exact dinf_add_unit x μ)
  · exact key _ _ h (by simp)

namespace Label

variable {n : ℕ} (ℓ : Label C n) (P : CubeTestParams C G) (𝔱 : TransportRule G C.toScales)

/-- **The background of a label at data** (Core, `def:density`(i), `lem:axial-representative`):
the minimal configuration on `W⁺` of the sequence of the label for the data `V`, in the axial
gauge of the rule `𝔱`, with the numbers `P` of `thm:minimiser`, in its measurable form
(`measurableAxialMinimiser`), at the orders `n ≥ 1`; the datum `V₀` on `W⁺` at the order `0` (the
background of the terms of `ϱ₀`, ledger #100).  It is a measurable function of the data with no
hypothesis (`measurable_background`), and the axial minimiser under the hypotheses of
`thm:minimiser` (`background_eq_axialMinimiser`). -/
def background (V : Data G C.toScales) : SupportField G ℓ.supportPlus :=
  if n = 0 then SupportField.restrict _ V.background
  else measurableAxialMinimiser P.hr ℓ.toDomainSeq ℓ.supportPlus P.hG 𝔱 P.a₀v P.a₁v V

/-- **The background of a label at data on the torus**: `background`, continued off `W⁺` by the
datum `V₀` (as `CoreTerm.backgroundField`). -/
def backgroundField (V : Data G C.toScales) : GField G C.size :=
  (ℓ.background P 𝔱 V).extend V.background

theorem backgroundField_eq (V : Data G C.toScales) :
    ℓ.backgroundField P 𝔱 V = (ℓ.background P 𝔱 V).extend V.background :=
  rfl

variable {ℓ}

/-- At the order `0` the background of a label is the datum `V₀` on `W⁺`. -/
theorem background_of_ord_eq_zero (hn : n = 0) (V : Data G C.toScales) :
    ℓ.background P 𝔱 V = SupportField.restrict _ V.background := by
  simp only [background, hn, ↓reduceIte]

/-- At the orders `n ≥ 1` the background of a label is the measurable axial minimiser. -/
theorem background_of_ord_ne_zero (hn : n ≠ 0) (V : Data G C.toScales) :
    ℓ.background P 𝔱 V =
      measurableAxialMinimiser P.hr ℓ.toDomainSeq ℓ.supportPlus P.hG 𝔱 P.a₀v P.a₁v V := by
  simp only [background, hn, ↓reduceIte]

/-- At the order `0` the background of a label on the torus is the datum `V₀`. -/
theorem backgroundField_of_ord_eq_zero (hn : n = 0) (V : Data G C.toScales) :
    ℓ.backgroundField P 𝔱 V = V.background := by
  rw [backgroundField, background_of_ord_eq_zero P 𝔱 hn, SupportField.extend_restrict]

variable (ℓ)

/-- The background of a label is a measurable function of the data. -/
@[fun_prop]
theorem measurable_background : Measurable (ℓ.background P 𝔱) := by
  unfold background
  split_ifs
  · exact SupportField.continuous_restrict.measurable.comp Data.continuous_background.measurable
  · fun_prop

/-- The background of a label on the torus is a measurable function of the data. -/
@[fun_prop]
theorem measurable_backgroundField : Measurable (ℓ.backgroundField P 𝔱) :=
  (GField.measurable_glue _).comp
    ((ℓ.measurable_background P 𝔱).prodMk Data.continuous_background.measurable)

variable {ℓ P 𝔱}

/-- **The background of a label is the axial minimiser** (Core, `def:density`(i),
`lem:axial-representative`, `thm:minimiser`): at the orders `n ≥ 1`, if `W⁺` contains the blocks of
the bonds of the layers it reads (`def:support`), the minimal orbit theorem holds on `W⁺`
(`thm:minimiser`, `thm:support`) and the numbers satisfy `0 ≤ a^v_1`, `0 ≤ a^v_0 ≤ c₂`
(`regAvgSmallConst`), the background is the minimal field in the axial gauge
(`measurableAxialMinimiser_eq_of_le`). -/
theorem background_eq_axialMinimiser [NeZero N] (hn : n ≠ 0)
    (hWL : ℓ.toDomainSeq.ContainsLayerBlocks ℓ.supportPlus) {B₃ : ℝ}
    (H : MinimalOrbit P.hr ℓ.toDomainSeq ℓ.supportPlus P.hG P.a₀v P.a₁v B₃) (ha₁ : 0 ≤ P.a₁v)
    (ha₀ : 0 ≤ P.a₀v) (hc : P.a₀v ≤ regAvgSmallConst G P.r C.L) (V : Data G C.toScales) :
    ℓ.background P 𝔱 V = axialMinimiser P.hr ℓ.toDomainSeq ℓ.supportPlus P.hG 𝔱 P.a₀v P.a₁v V := by
  rw [background_of_ord_ne_zero P 𝔱 hn V, measurableAxialMinimiser_eq_of_le
    C.two_mul_L_le_mul_pow_eM hWL ℓ.containsΩOneBonds_supportPlus H ha₁ ha₀ hc]

end Label

end WilsonLoop

end CoreLean
