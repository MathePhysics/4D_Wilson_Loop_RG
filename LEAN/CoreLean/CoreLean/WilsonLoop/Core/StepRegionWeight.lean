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

/-- **The factors inserted for a pair `(𝖯, 𝖰)`** (Core, the proof of `thm:step-identity`), at a
gauge field `V_n` of `T^{(n)}`:

`χ(D₁ \ 𝖯; f, ε_{n+1}) χ^c(𝖯; f, ε_{n+1}) ·
  z_n^{-(L⁴-1)#𝖯¹} χ_Ax(𝖯¹, V_n) e^{-g_n^{-2} 𝐆(𝖯¹, V_n)} ·
  χ(D₃ \ 𝖰; f', 2ϑ_n) χ^c(𝖰; f', 2ϑ_n)`,

with the plaquette tests `f` at the average `M(V_n)`, the deviation tests `f'` at `V_n`,
`𝖯¹ = D₂(𝖯)^{(n+1)}` (`Label.gaugePoints`), `D₃ = D₃(𝖯)` and `z_n = z(g_n, ε_n)`. -/
def stepPairWeight (hk : n < C.k) (g : ℝ) (P Q : Finset (C.s (n + 1) hk).Idx)
    (Vn : GField G (C.cellNum n)) : ℝ :=
  softTerm H.κs (H.ε (n + 1))
      (fun c ↦ H.cubeTest.test (n + 1) hk c (stepAverage C.toScales H.cubeTest.hr n hk Vn))
      (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk)) P *
    H.𝔱.gaugeFixingWeight n hk g (H.ε n).toReal (ℓ.gaugePoints hk P) Vn *
    softTerm H.κs (2 * H.ϑ n) (fun c ↦ H.deviation n hk c Vn)
      (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P)) Q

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

/-- The weight of a region is nonnegative. -/
theorem stepRegionWeight_nonneg (Ω : Finset (C.r (n + 1) hk).Idx) (g : ℝ)
    (Vn : GField G (C.cellNum n)) : 0 ≤ H.stepRegionWeight ℓ Ω g Vn :=
  mul_nonneg (mul_nonneg (mul_nonneg (H.regionTest_mem_Icc ..).1
    (H.deviationTestProduct_mem_Icc ..).1) (H.𝔱.gaugeFixingWeight_nonneg ..))
    (H.stepZeta_nonneg ..)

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

/-- **The factors of a region when the old tests are removed** (Core, the proof of
`thm:step-identity`, "The old test functions"), for a set `Ω` of cubes of `𝗋_{n+1}`, at a gauge
field `V_n`:

`χ_{n+1}(Ω) χ'_n(Ω) · z_n^{-(L⁴-1)#Γ} · ζ(Ω^c) χ_n(Ω_n \ Ω^∼) e^{-g_n^{-2} 𝐆(Γ, V_n)}`,

the last three factors being `stepFieldWeight`, at `(V_n, M(V_n))`. -/
def stepReducedWeight (Ω : Finset (C.r (n + 1) hk).Idx) (g : ℝ) (Vn : GField G (C.cellNum n)) :
    ℝ :=
  H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
      (stepAverage C.toScales H.cubeTest.hr n hk Vn) *
    H.deviationTestProduct n hk ((C.r (n + 1) hk).unionSites Ω) Vn *
    (gaugeNormalisation G g (H.ε n).toReal ^
      ((C.L ^ 4 - 1) * #((C.cells (n + 1) hk).pointsIn ((C.r (n + 1) hk).unionSites Ω))))⁻¹ *
    H.stepFieldWeight ℓ Ω g Vn (stepAverage C.toScales H.cubeTest.hr n hk Vn)

/-- The reduced weight of a region is nonnegative. -/
theorem stepReducedWeight_nonneg (Ω : Finset (C.r (n + 1) hk).Idx) (g : ℝ)
    (Vn : GField G (C.cellNum n)) : 0 ≤ H.stepReducedWeight ℓ Ω g Vn :=
  mul_nonneg (mul_nonneg (mul_nonneg (H.regionTest_mem_Icc ..).1
    (H.deviationTestProduct_mem_Icc ..).1)
    (inv_nonneg.2 (pow_nonneg (gaugeNormalisation_nonneg G g _) _)))
    (stepFieldWeight_nonneg ..)

/-- **The reduced weight of a region is a bounded function of the field**: its tests lie in
`[0, 1]`, and `ζ(Ω^c)` is bounded (`stepFieldWeight_le_stepZeta`, `stepZeta_le`). -/
theorem exists_forall_abs_stepReducedWeight_le (Ω : Finset (C.r (n + 1) hk).Idx) (g : ℝ) :
    ∃ c, ∀ Vn, |H.stepReducedWeight ℓ Ω g Vn| ≤ c := by
  set z := (gaugeNormalisation G g (H.ε n).toReal ^
    ((C.L ^ 4 - 1) * #((C.cells (n + 1) hk).pointsIn ((C.r (n + 1) hk).unionSites Ω))))⁻¹
  have hz : 0 ≤ z := inv_nonneg.2 (pow_nonneg (gaugeNormalisation_nonneg G g _) _)
  obtain ⟨c, hc⟩ : ∃ c, ∀ V W, H.stepZeta ℓ hk g Ω V W ≤ c := ⟨_, fun V W ↦ H.stepZeta_le ..⟩
  refine ⟨z * c, fun Vn ↦ ?_⟩
  rw [abs_of_nonneg (H.stepReducedWeight_nonneg ..), stepReducedWeight]
  have ht := unitInterval.mul_mem
    (H.regionTest_mem_Icc (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
      (stepAverage C.toScales H.cubeTest.hr n hk Vn))
    (H.deviationTestProduct_mem_Icc n hk ((C.r (n + 1) hk).unionSites Ω) Vn)
  exact mul_le_mul (mul_le_of_le_one_left hz ht.2)
    ((H.stepFieldWeight_le_stepZeta ..).trans (hc ..)) (stepFieldWeight_nonneg ..) hz

/-- The reduced weight of a region is a Borel function of the field, in the setting of
`thm:minimiser`. -/
theorem measurable_stepReducedWeight [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} (hS : H.MinimiserSetting K hr hG eMc)
    (Ω : Finset (C.r (n + 1) hk).Idx) (g : ℝ) : Measurable (H.stepReducedWeight ℓ Ω g) := by
  have hM := measurable_stepAverage (G := G) C.toScales H.cubeTest.hr n hk
  exact (((H.measurable_regionTest (n + 1) hk _).comp hM).mul
    (hS.measurable_deviationTestProduct hk _)).mul_const _ |>.mul
      ((H.measurable_stepFieldWeight ℓ hS Ω g).comp (measurable_id'.prodMk hM) :)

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

/-- **The regularity hypothesis of the Core's `thm:step-identity`**. Wherever `χ_n(Ω_n) Φ`
does not vanish, the data satisfy the regularity clause of `lem:old-tests` on the support
of every choice of the step. -/
def StepLabelRegular (Φ : GField G (C.cellNum n) → E) : Prop :=
  ∀ (σ : ℓ.StepChoice hk) (Vj : ℓ.haarBonds → G.carrier),
    H.labelTest ℓ (GField.glue ℓ.haarBonds Vj T.F) • Φ (GField.glue ℓ.haarBonds Vj T.F) ≠ 0 →
      IsRegularData H.cubeTest.hr ℓ.toDomainSeq (T.support σ).sites
        (Function.update T.V n (GField.glue ℓ.haarBonds Vj T.F)) (H.newDataConstant T.ε)

/-- **Regularity where a region contributes** to `eq:step-identity`. The change of variables
only reads the data on the support of a region when both `χ_n(Ω_n) Φ` and the region weight
are nonzero. At order zero the tests in this weight give the required regularity. -/
def StepRegionRegular (Φ : GField G (C.cellNum n) → E) : Prop :=
  ∀ (σ : ℓ.StepChoice hk) (Vj : ℓ.haarBonds → G.carrier),
    H.labelTest ℓ (GField.glue ℓ.haarBonds Vj T.F) • Φ (GField.glue ℓ.haarBonds Vj T.F) ≠ 0 →
      H.stepRegionWeight ℓ σ.region T.g (GField.glue ℓ.haarBonds Vj T.F) ≠ 0 →
      IsRegularData H.cubeTest.hr ℓ.toDomainSeq (T.support σ).sites
        (Function.update T.V n (GField.glue ℓ.haarBonds Vj T.F)) (H.newDataConstant T.ε)

variable {T} in
/-- The hypothesis in `thm:step-identity` implies the one used in its proof. -/
theorem StepLabelRegular.stepRegionRegular {Φ : GField G (C.cellNum n) → E}
    (h : T.StepLabelRegular Φ) : T.StepRegionRegular Φ :=
  fun σ Vj hne _ ↦ h σ Vj hne

end

section

variable {T} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : GField G (C.cellNum n) → E}

/-- Taking the norm of `Φ` preserves the regularity needed for `eq:step-identity`. -/
theorem StepRegionRegular.norm (h : T.StepRegionRegular Φ) :
    T.StepRegionRegular (fun V ↦ ‖Φ V‖) :=
  fun σ Vj hne ↦ h σ Vj (smul_ne_zero (left_ne_zero_of_smul hne)
    (norm_ne_zero_iff.1 (right_ne_zero_of_smul hne)))

end

end StepIdentitySetting

end HistoryTests

end WilsonLoop

end CoreLean
