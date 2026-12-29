module

public import CoreLean.WilsonLoop.Core.StepTestsPass

/-!
# Region weights and regularity in the identity of the step — `thm:step-identity`

## Main definitions

The weights of `V_n` which the steps pass through:

* `CoreLean.WilsonLoop.HistoryTests.stepPairWeight`: the factors inserted for a pair `(𝖯, 𝖰)`: the
  decomposition by the plaquette tests, the gauge fixing on `𝖯¹` and the decomposition by the
  deviation tests;
* `HistoryTests.stepRegionWeight`: the factors of a region `Ω_{n+1}` after the grouping,
  `χ_{n+1}(Ω_{n+1}) χ'_n(Ω_{n+1})`, the gauge fixing on `Γ_{n+1}` and `ζ(Ω^c_{n+1})`;
* `HistoryTests.stepReducedWeight`: what remains of `χ_n(Ω_n)` times the weight of the region when
  the old tests are removed.

## Main statements

* `stepTestsPass_of_stepRegionWeight_ne_zero` extracts the tests of `def:step-regions`.
* `exists_forall_abs_stepReducedWeight_le` and `measurable_stepReducedWeight` give the bound
  and measurability used in the change of variables.
* `StepLabelRegular.stepRegionRegular` gives the regional hypothesis from the Core's hypothesis.

## Implementation notes

The regularity condition refers to the weight before removing the old tests. This lets a term
at order zero supply regularity only where the tests of its region pass.

## References

Core, `thm:step-identity`, `eq:step-identity`, `def:step-weights`, `lem:old-tests`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)
  {n : ℕ} (ℓ : Label C n)

/-! ### The weights of the steps -/

variable {hk : n < C.k}

/-- **The factors of a region after the grouping** (Core, the proof of `thm:step-identity`, "The
grouping by the new region"), for a set `Ω` of cubes of `𝗋_{n+1}`, at a gauge field `V_n`:

`χ_{n+1}(Ω) χ'_n(Ω) · z_n^{-(L⁴-1)#Γ} χ_Ax(Γ, V_n) e^{-g_n^{-2} 𝐆(Γ, V_n)} · ζ(Ω^c)`,

with `χ_{n+1}` at `M(V_n)`, `ζ` at `(V_n, M(V_n))` and `Γ = Ω^{(n+1)}` the points of `T^{(n+1)}`
in `Ω`. -/
def stepRegionWeight (Ω : Finset (C.r (n + 1) hk).Idx) (g : ℝ) (Vn : GField G (C.cellNum n)) : ℝ :=
  H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
      (stepAverage C.toScales H.cubeTest.hr n hk Vn) *
    H.deviationTestProduct n hk ((C.r (n + 1) hk).unionSites Ω) Vn *
    H.𝔱.gaugeFixingWeight n hk g (H.ε n).toReal
      ((C.cells (n + 1) hk).pointsIn ((C.r (n + 1) hk).unionSites Ω)) Vn *
    H.stepZeta ℓ hk g Ω Vn (stepAverage C.toScales H.cubeTest.hr n hk Vn)

variable {H ℓ} in
/-- **The tests of the step pass where the weight of the region does not vanish**: the tests
`χ_{n+1}(Ω)` and `χ'_n(Ω)` and the factor `ζ(Ω^c)`, which has the tests of the cubes off `Ω`, are
factors of the weight (`stepTestsPass_of_deviationTestProduct_ne_zero`). -/
theorem stepTestsPass_of_stepRegionWeight_ne_zero {σ : ℓ.StepChoice hk} {g : ℝ}
    {Vn : GField G (C.cellNum n)} (h : H.stepRegionWeight ℓ σ.region g Vn ≠ 0) :
    H.StepTestsPass ℓ σ Vn := by
  rw [stepRegionWeight, mul_ne_zero_iff, mul_ne_zero_iff, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨hχ, hχ'⟩, -⟩, hζ⟩ := h
  exact stepTestsPass_of_deviationTestProduct_ne_zero (mul_ne_zero hχ hζ) hχ'

end HistoryTests

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k}

namespace StepIdentitySetting

variable (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)

/-! ### Regularity of the label data -/

section

variable {E : Type*} [Zero E] [SMul ℝ E]

end

section

variable {T} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : GField G (C.cellNum n) → E}

end

end StepIdentitySetting

end HistoryTests

end WilsonLoop

end CoreLean
