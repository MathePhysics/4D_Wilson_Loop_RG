module

public import CoreLean.WilsonLoop.Core.StepChangeOfVariables
public import CoreLean.WilsonLoop.Core.StepGaugeFixing
public import CoreLean.WilsonLoop.Core.StepGroupingFactors
public import CoreLean.WilsonLoop.Core.StepRegionWeight
public import CoreLean.WilsonLoop.Lattice.GlueIntegral

/-!
# The proof of the identity of the step — `thm:step-identity`, `eq:step-identity`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) proves `thm:step-identity` in five steps, which
this file states as theorems on the objects of the setting (`StepIdentitySetting`,
`Core/StepIdentity.lean`); the identity is derived from them.

The three weights and the regularity hypotheses are defined in `Core/StepRegionWeight.lean`.

## Main statements

1. `HistoryTests.StepIdentitySetting.integral_eq_integral_sum_stepPairWeight_smul` ("The
   plaquettes of the new field", "The gauge fixing", "The deviation from the reference field"): the
   integral of an invariant function `Ψ` is that of `Σ_𝖯 Σ_𝖰 (weight of (𝖯, 𝖰)) Ψ`.
2. `HistoryTests.sum_stepPairWeight_eq_sum_stepRegionWeight` ("The grouping by the new region"):
   the sum over the pairs is the sum over the regions, at every field, from the splitting of the
   factors of a pair (`HistoryTests.stepPairWeight_eq_mul_zetaTerm`).
3. `OldTestsConstants.Holds.labelTest_mul_stepRegionWeight` ("The old test functions",
   `lem:old-tests`(i)): `χ_n(Ω_n)` times the weight of a region is its reduced weight, at every
   field.
4. `HistoryTests.StepIdentitySetting.integral_stepReducedWeight_smul_eq` ("The change of
   variables", `lem:old-tests`(ii), `thm:fluctuation-coordinates`(iii)): the integral over the
   values on `𝖻(Ω_{n+1})` at a fixed region and a fixed field `V^{out}_n` is the integral over
   `W ∈ 𝒲` and over the fluctuations `A` (from `Core/StepChangeOfVariables.lean`).
5. `OldTestsConstants.Holds.sum_stepFluctWeight_eq_deviationTestProduct`,
   `HistoryTests.StepIdentitySetting.regionTest_smul_sum_fluctIntegrand` ("The fluctuation",
   `lem:old-tests`(iii)): `Σ_𝖱 χ^{(n)}(Ω^{∼-1} \ 𝖱) χ^{(n)c}(𝖱) χ'_n(S_{n+1}) = χ'_n(Ω_{n+1})` where
   the integrand does not vanish.

* `HistoryTests.integral_labelTest_eq_sum_step`: **`thm:step-identity`**, the chain of the steps,
  with Fubini `dV_n = dV^{out}_n dV_n|_{𝖻(Ω_{n+1})}` (`GField.integral_glue_eq_integral_sdiff`)
  between the steps 3 and 4.

## Implementation notes

* **The order of the insertions.**  The step 1 inserts the plaquette tests and the gauge fixing
  under the integral of an invariant function, and the deviation tests after the gauge fixing,
  because they are not invariant; its right side is therefore an identity of integrals, not of
  integrands.
* **Identities at every field.**  The steps 2 and 3 have no exceptional fields.  In the step 3
  the cutoff `χ_Ax(Γ_{n+1})` is a factor of the left side only: where the other factors do not
  vanish it is one, by `lem:old-tests`(i).
* **Where the regularity of the data is used.**  Only the step 4 takes the hypothesis on the
  regularity.  Where its integrand does not vanish, `χ_n(Ω_n) Φ` and the weight of the region
  `Ω_{n+1}` (`stepRegionWeight`) do not either, by the step 3.  So the theorem asks the regularity
  on the support of a region only at the fields where the weight of this region does not vanish,
  while the Core asks it at every field with `χ_n(Ω_n) Φ ≠ 0`, before the tests of the step are
  inserted. See `StepIdentitySetting.StepLabelRegular.stepRegionRegular`.
  For the density of the order `0`, where
  `χ_0(Ω_0) = 1` and `Φ` vanishes nowhere, the Core's would ask that every field be regular, which
  fails.  The step 5 takes the regularity of the new data from `W ∈ 𝒲`
  (`StepIdentitySetting.oldTestsNewRegular_stepField`), as the Core says in the proof of
  `lem:step-term`.
* **Integrability.**  Every integrand is a bounded Borel function on a space of finite measure, so
  the finite sums pass through the integrals
  (`StepIdentitySetting.integrable_stepReducedWeight_smul`,
  `StepIdentitySetting.integrableOn_integrand`).

## References

* Core, `thm:step-identity` and its proof, `def:step-weights`, `def:step-regions`, `eq:new-omega`,
  `def:soft-test`, `lem:gauge-fixing`, `lem:average`(iii), `lem:old-tests`,
  `thm:fluctuation-coordinates`(iii).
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

variable {hk : n < C.k}

/-! ### The grouping by the new region -/

/-- **The factors of a pair `(𝖯, 𝖰)` at a region `Ω`** (Core, the proof of `thm:step-identity`, "The
grouping by the new region"), for a set `Ω ⊆ D₃` of cubes of `𝗋_{n+1}` whose cubes of `𝗌_{n+1}` are
not in `𝖰`: the factors of the cubes and of the points in `Ω`, which do not depend on the pair,
times the term `zetaTerm` of the pair in `ζ(Ω^c)`, at every field `V_n`. -/
theorem stepPairWeight_eq_mul_zetaTerm (g : ℝ) {P Q : Finset (C.s (n + 1) hk).Idx}
    {Ω : Finset (C.r (n + 1) hk).Idx} (hΩ : Ω ⊆ ℓ.D₃ hk P)
    (hQ : Disjoint (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Ω) Q) (Vn : GField G (C.cellNum n)) :
    H.stepPairWeight ℓ hk g P Q Vn =
      H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
          (stepAverage C.toScales H.cubeTest.hr n hk Vn) *
        H.deviationTestProduct n hk ((C.r (n + 1) hk).unionSites Ω) Vn *
        H.𝔱.gaugeFixingWeight n hk g (H.ε n).toReal
          ((C.cells (n + 1) hk).pointsIn ((C.r (n + 1) hk).unionSites Ω)) Vn *
        H.zetaTerm ℓ hk g Ω P Q Vn (stepAverage C.toScales H.cubeTest.hr n hk Vn) := by
  have hΩ₂ := hΩ.trans (ℓ.D₃_subset_D₂ hk)
  have hP : Disjoint (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Ω) P :=
    disjoint_left.2 fun c hc ↦ Label.notMem_of_parent_mem_D₂ (hΩ₂ (mem_refine.1 hc))
  rw [stepPairWeight,
    softTerm_eq_softProduct_mul_softTerm_sdiff _ _ _
      (refine_mono (hΩ₂.trans (ℓ.D₂_subset_D₁ hk))) hP,
    softTerm_eq_softProduct_mul_softTerm_sdiff _ _ _ (refine_mono hΩ) hQ,
    ℓ.gaugePoints_eq_union hk hΩ₂,
    H.𝔱.gaugeFixingWeight_union _ _ (ℓ.disjoint_pointsIn_gaugePointsOff hk),
    regionTest_succ_unionSites, deviationTestProduct_unionSites, zetaTerm_eq]
  ring

/-- **The grouping by the new region** (Core, the proof of `thm:step-identity`, "The grouping by
the new region", `eq:new-omega`, `def:step-weights`(i)): at every field `V_n`, the sum over the
pairs `(𝖯, 𝖰)`, `𝖯` a union of cubes of `𝗌_{n+1}` in `D₁` and `𝖰` one in `D₃(𝖯)`, of the inserted
factors is the sum over the regions `Ω_{n+1}` of the step of the factors of the region
(`stepRegionWeight`).

The pair determines the region `Ω(𝖯, 𝖰)`.  The cubes of `𝗌_{n+1}` in `Ω(𝖯, 𝖰)` lie in `D₃ ⊆ D₁` and
in neither `𝖯` nor `𝖰`, and `Γ_{n+1} ⊆ 𝖯¹`, so that the factors of the cubes and of the points in
`Ω(𝖯, 𝖰)` are those of `χ_{n+1}(Ω_{n+1}) χ'_n(Ω_{n+1})` and of the gauge fixing on `Γ_{n+1}`; the
others form the term `zetaTerm` of the pair in `ζ(Ω^c_{n+1})`. -/
theorem sum_stepPairWeight_eq_sum_stepRegionWeight (hk : n < C.k) (g : ℝ)
    (Vn : GField G (C.cellNum n)) :
    ∑ P ∈ (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk)).powerset,
        ∑ Q ∈ (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P)).powerset,
          H.stepPairWeight ℓ hk g P Q Vn =
      ∑ Ω : ℓ.newRegions hk, H.stepRegionWeight ℓ Ω g Vn := by
  rw [sum_coe_sort (ℓ.newRegions hk) (H.stepRegionWeight ℓ · g Vn)]
  simp only [stepRegionWeight, stepZeta, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun P hP ↦ ?_
  -- The pairs with a given `𝖯`, grouped by their regions.
  rw [← sum_fiberwise_of_maps_to fun Q hQ ↦
    ℓ.newΩ_mem_newRegions hk (mem_powerset.1 hP) (mem_powerset.1 hQ)]
  refine sum_congr rfl fun Ω _ ↦ sum_congr rfl fun Q hQ ↦ ?_
  obtain rfl := (mem_filter.1 hQ).2
  -- The cubes of `𝗌_{n+1}` in `Ω(𝖯, 𝖰)` are in `D₃`, and not in `𝖰`.
  exact H.stepPairWeight_eq_mul_zetaTerm ℓ g (ℓ.newΩ_subset_D₃ hk) (disjoint_left.2 fun c hc ↦
    Label.notMem_of_parent_mem_enlargeIter_two_newΩ
      (subset_enlargeIter 2 _ (mem_refine.1 hc))) Vn

end HistoryTests

/-! ### The old test functions and the tests of the fluctuation -/

namespace OldTestsConstants.Holds

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {O : OldTestsConstants} {eM₁ R₂ : ℕ} {B₃ : ℝ} {n : ℕ} {hk : n < C.k} {ℓ : Label C n}

/-- **`lem:old-tests`(i): `χ_Ax(Γ_{n+1}, V_n) = 1`** where the tests of the step pass (Core, the
proof of `thm:step-identity`, "The old test functions": "`‖V_n(y, x) - id‖ < ε_n` for
`y ∈ Γ_{n+1}` and `x ∈ B¹(y)`, so that `χ_Ax(Γ_{n+1}, V_n) = 1`"). -/
theorem axialCutoff_pointsIn_eq_one (h : O.Holds H eM₁ R₂ B₃) (hnum : H.OldTestsNumbers O n)
    {σ : ℓ.StepChoice hk} {Vn : GField G (C.cellNum n)} (hT : H.StepTestsPass ℓ σ Vn) :
    H.𝔱.axialCutoff n hk (H.ε n).toReal
      ((C.cells (n + 1) hk).pointsIn ((C.r (n + 1) hk).unionSites σ.region)) Vn = 1 := by
  refine H.𝔱.axialCutoff_eq_one _ _ fun z hz ↦ ?_
  have hz' := mem_pointsIn.1 (Scales.mem_offCentrePoints.1 hz).1
  have := h.transport_lt n hk ℓ σ Vn hnum hT z (unionSites_mono (subset_enlarge _) hz')
  rw [← ENNReal.coe_toNNReal hnum.ε_ne_top, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe] at this
  exact this

/-- **The removal of the old test functions** (Core, the proof of `thm:step-identity`, "The old
test functions", `lem:old-tests`(i)): for a region `Ω_{n+1}` of the step, at every field `V_n`,

`χ_n(Ω_n)` times the factors of the region (`stepRegionWeight`) is the reduced weight
(`stepReducedWeight`): `χ_n(Ω_n)` is replaced by `χ_n(Ω_n \ Ω^∼_{n+1})`, and `χ_Ax(Γ_{n+1}, V_n)` is
omitted.

Where `χ_{n+1}(Ω) χ'_n(Ω) ζ(Ω^c)` does not vanish the tests of the step pass
(`HistoryTests.stepTestsPass_of_deviationTestProduct_ne_zero`), and `lem:old-tests`(i) gives
`χ_n(Ω^∼_{n+1}) = 1` (`labelTest_eq_regionTest_sdiff`) and `χ_Ax(Γ_{n+1}, V_n) = 1`
(`axialCutoff_pointsIn_eq_one`); elsewhere both sides vanish. -/
theorem labelTest_mul_stepRegionWeight (h : O.Holds H eM₁ R₂ B₃) (hnum : H.OldTestsNumbers O n)
    (Ω : ℓ.newRegions hk) (g : ℝ) (Vn : GField G (C.cellNum n)) :
    H.labelTest ℓ Vn * H.stepRegionWeight ℓ Ω g Vn = H.stepReducedWeight ℓ Ω g Vn := by
  rw [HistoryTests.stepRegionWeight, HistoryTests.stepReducedWeight, HistoryTests.stepFieldWeight,
    TransportRule.gaugeFixingWeight]
  by_cases h0 : (H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
        (stepAverage C.toScales H.cubeTest.hr n hk Vn) *
      H.stepZeta ℓ hk g Ω Vn (stepAverage C.toScales H.cubeTest.hr n hk Vn)) *
      H.deviationTestProduct n hk ((C.r (n + 1) hk).unionSites Ω) Vn = 0
  · rcases mul_eq_zero.1 h0 with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2 <;> simp [h2]
    · simp [h1]
  · obtain ⟨hζ, hχ⟩ := mul_ne_zero_iff.1 h0
    have hT := HistoryTests.stepTestsPass_of_deviationTestProduct_ne_zero
      (σ := ⟨Ω, ∅, empty_subset _, ∅⟩) hζ hχ
    rw [h.labelTest_eq_regionTest_sdiff hnum hT, h.axialCutoff_pointsIn_eq_one hnum hT]
    ring

/-- **The insertion of the tests of the fluctuation** (Core, the proof of `thm:step-identity`, "The
fluctuation", `lem:old-tests`(iii)), at a field `V_n` and magnitudes `a`:

`Σ_{𝖱 ⊆ Ω^{∼-1}} χ^{(n)}(Ω^{∼-1}_{n+1} \ 𝖱) χ^{(n)c}(𝖱) χ'_n(S_{n+1}) = χ'_n(Ω_{n+1})`,

the sum over the sets `𝖱` of cubes of `𝗌_{n+1}` in `Ω^{∼-1}_{n+1}`, under the hypotheses of
`lem:old-tests`(iii): the numbers, the plaquette tests of `Ω^{∼2}_{n+1}`, the regularity of the new
data, and magnitudes which bound the deviation of `V_n` from `V^{(n)}` on the bonds `(□'^{∼2})^*` of
the cubes `□'` of `Ω^{∼-1}_{n+1}`.  Where `χ^{(n)}(Ω^{∼-1} \ 𝖱)` does not vanish
`χ'_n(S_{n+1}) = χ'_n(Ω_{n+1})` (`deviationTestProduct_newS_eq`), and the sum of
`χ^{(n)}(Ω^{∼-1} \ 𝖱) χ^{(n)c}(𝖱)` is one
(`sum_powerset_fluctPassProduct_mul_fluctFailProduct`). -/
theorem sum_stepFluctWeight_eq_deviationTestProduct (h : O.Holds H eM₁ R₂ B₃)
    (hnum : H.OldTestsNumbers O n) {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)}
    {Vn : GField G (C.cellNum n)} {V : Data G C.toScales} {heM₁ : eM₁ ≤ C.mT + C.k}
    {W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂} {ε : ℝ}
    (hreg : H.OldTestsNewRegular O ℓ σ hLR Vn V W ε)
    (hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ.region) Vn ≠ 0)
    {a : Fin 4 × Site (C.cellNum n) → ℝ≥0∞}
    (ha : ∀ c ∈ C.innerCubes hk σ.region, ∀ b ∈ deviationBonds n hk c,
      bondDeviation Vn (H.stepEvaluationField ℓ σ hLR W.sites V Vn) b ≤ a b) :
    ∑ R ∈ (C.innerCubes hk σ.region).powerset, H.stepFluctWeight σ.region R a Vn =
      H.deviationTestProduct n hk ((C.r (n + 1) hk).unionSites σ.region) Vn := by
  trans ∑ R ∈ (C.innerCubes hk σ.region).powerset,
    fluctPassProduct hk (H.ϑ n) a (C.innerCubes hk σ.region \ R) *
      fluctFailProduct hk (H.ϑ n) a R *
        H.deviationTestProduct n hk ((C.r (n + 1) hk).unionSites σ.region) Vn
  swap
  · rw [← sum_mul, sum_powerset_fluctPassProduct_mul_fluctFailProduct, one_mul]
  refine sum_congr rfl fun R hR ↦ ?_
  rw [mem_powerset] at hR
  by_cases hp : fluctPassProduct hk (H.ϑ n) a (C.innerCubes hk σ.region \ R) = 0
  · rw [hp, zero_mul, zero_mul]
    exact mul_eq_zero_of_left (mul_eq_zero_of_left hp _) _
  rw [← h.deviationTestProduct_newS_eq hnum hreg hP hR hp fun c hc ↦ ha c (mem_sdiff.1 hc).1]
  rfl

end OldTestsConstants.Holds

/-! ### The invariance of the integrand -/

namespace Label

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k}

/-- **`f(M(V_n)) χ_n(Ω_n) Φ(V_n)` has the invariance of `Φ`** (Core, the proof of
`thm:step-identity`, "The gauge fixing"): `f(M(V_n))` is invariant under the gauge transformations
which are `id` at the points of `T^{(n+1)}` (`isGaugeInvariantOn_comp_stepAverage`,
`lem:average`(iii)), and `χ_n(Ω_n)` under all gauge transformations (`labelTest_gauge`). -/
theorem IsStepGaugeInvariant.mul_labelTest_smul {E : Type*} [SMul ℝ E]
    {F : GField G (C.cellNum n)} {Φ : GField G (C.cellNum n) → E}
    (hΦu : ℓ.IsStepGaugeInvariant hk F Φ) (f : GField G (C.cellNum (n + 1)) → ℝ) :
    ℓ.IsStepGaugeInvariant hk F fun Vn ↦
      (f (stepAverage C.toScales H.cubeTest.hr n hk Vn) * H.labelTest ℓ Vn) • Φ Vn :=
  ((of_isGaugeInvariantOn
    (isGaugeInvariantOn_comp_stepAverage H.cubeTest.hr C.toScales hk f _ _)).comp₂
      (.of_forall fun u V ↦ H.labelTest_gauge ℓ V u) (· * ·)).comp₂ hΦu (· • ·)

end Label

/-! ### The deviation tests of a pair -/

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)
  {n : ℕ} (ℓ : Label C n) {hk : n < C.k}

/-- **The sum over `𝖰` of the factors inserted for `(𝖯, 𝖰)` is the product of the term `𝖯` of the
decomposition by the plaquette tests and of the gauge fixing on `𝖯¹`** (Core, the proof of
`thm:step-identity`, "The deviation from the reference field"): the factors of the deviation tests
sum to one (`def:soft-test`, `sum_powerset_softTerm`). -/
theorem sum_powerset_stepPairWeight (g : ℝ) (P : Finset (C.s (n + 1) hk).Idx)
    (Vn : GField G (C.cellNum n)) :
    ∑ Q ∈ (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P)).powerset,
        H.stepPairWeight ℓ hk g P Q Vn =
      softTerm H.κs (H.ε (n + 1))
          (fun c ↦ H.cubeTest.test (n + 1) hk c (stepAverage C.toScales H.cubeTest.hr n hk Vn))
          (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk)) P *
        H.𝔱.gaugeFixingWeight n hk g (H.ε n).toReal (ℓ.gaugePoints hk P) Vn := by
  simp only [stepPairWeight, ← mul_sum, sum_powerset_softTerm, mul_one]

end HistoryTests

/-! ### The steps in the setting -/

/-- The product `a b Φ` of two bounded real functions and a bounded function is bounded. -/
theorem exists_forall_norm_mul_smul_le {α E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : α → ℝ} {Φ : α → E} (ha : ∃ c, ∀ x, |a x| ≤ c) (hb : ∃ c, ∀ x, |b x| ≤ c)
    (hΦ : ∃ c, ∀ x, ‖Φ x‖ ≤ c) : ∃ c, ∀ x, ‖(a x * b x) • Φ x‖ ≤ c := by
  obtain ⟨⟨ca, hca⟩, ⟨cb, hcb⟩, ⟨cΦ, hcΦ⟩⟩ := And.intro ha (And.intro hb hΦ)
  refine ⟨|ca| * |cb| * |cΦ|, fun x ↦ ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (mul_le_mul ((hca x).trans (le_abs_self _)) ((hcb x).trans (le_abs_self _))
    (abs_nonneg _) (abs_nonneg _)) ((hcΦ x).trans (le_abs_self _)) (norm_nonneg _) (by positivity)

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k}

namespace StepIdentitySetting

variable (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : GField G (C.cellNum n) → E}

/-! ### The decompositions of unity and the gauge fixing -/

/-- **The insertion of the decompositions of unity and of the gauge fixing** (Core, the proof of
`thm:step-identity`, "The plaquettes of the new field", "The gauge fixing" and "The deviation from
the reference field"; `def:soft-test`, `lem:gauge-fixing`, `lem:average`(iii)): for a bounded Borel
function `Ψ` of the gauge fields of `T^{(n)}` with the invariance of `thm:step-identity`
(`Label.IsStepGaugeInvariant`),

`∫ Ψ(V_n) dV_n = ∫ (Σ_𝖯 Σ_𝖰 (weight of (𝖯, 𝖰))(V_n)) Ψ(V_n) dV_n`,

the integrals over the Haar distributed bonds of the label at the fixed field `F`, the sums over the
unions `𝖯` of cubes of `𝗌_{n+1}` in `D₁` and `𝖰` in `D₃(𝖯)`, with the weights `stepPairWeight`.

The Core applies it to `Ψ = f(M(V_n)) χ_n(Ω_n) Φ(V_n)`.  The order of its proof matters: the sum
over `𝖯` of the factors of the plaquette tests is one, and they are invariant, as functions of
`M(V_n)`; for each `𝖯` the gauge fixing on `𝖯¹` is inserted under the integral of the invariant
function (`TransportRule.integral_eq_integral_gaugeFixingWeight_smul_of_pos`); and then the sum
over `𝖰` of the factors of the deviation tests, which are not invariant, is one. -/
theorem integral_eq_integral_sum_stepPairWeight_smul {Ψ : GField G (C.cellNum n) → E}
    (hΨ : StronglyMeasurable Ψ) (hΨb : ∃ c, ∀ V', ‖Ψ V'‖ ≤ c)
    (hΨu : ℓ.IsStepGaugeInvariant hk T.F Ψ) :
    ∫ Vj : ℓ.haarBonds → G.carrier, Ψ (GField.glue ℓ.haarBonds Vj T.F)
        ∂(Measure.pi fun _ ↦ haar G) =
      ∫ Vj : ℓ.haarBonds → G.carrier,
        (∑ P ∈ (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk)).powerset,
          ∑ Q ∈ (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P)).powerset,
            H.stepPairWeight ℓ hk T.g P Q (GField.glue ℓ.haarBonds Vj T.F)) •
          Ψ (GField.glue ℓ.haarBonds Vj T.F)
        ∂(Measure.pi fun _ ↦ haar G) := by
  have hε : 0 < (H.ε n).toReal :=
    ENNReal.toReal_pos T.hyp.numbers.ε_pos.ne' T.hyp.numbers.ε_ne_top
  set D := refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk)
  -- The term `𝖯` of the decomposition by the plaquette tests, a function of `M(V_n)`.
  set s : Finset (C.s (n + 1) hk).Idx → GField G (C.cellNum (n + 1)) → ℝ := fun P W ↦
    softTerm H.κs (H.ε (n + 1)) (fun c ↦ H.cubeTest.test (n + 1) hk c W) D P with hs
  set M := stepAverage (G := G) C.toScales H.cubeTest.hr n hk
  have hglue := GField.measurable_glue_left (G := G) (B := ℓ.haarBonds) T.F
  have hsm (P) : Measurable fun V ↦ s P (M V) :=
    (measurable_softTerm (fun c ↦ H.cubeTest.measurable_test (n + 1) hk c) _ _).comp
      (measurable_stepAverage C.toScales H.cubeTest.hr n hk)
  have hint : Integrable (fun Vj : ℓ.haarBonds → G.carrier ↦ Ψ (GField.glue ℓ.haarBonds Vj T.F))
      (Measure.pi fun _ ↦ haar G) :=
    .of_bound (hΨ.comp_measurable hglue).aestronglyMeasurable hΨb.choose
      (.of_forall fun _ ↦ hΨb.choose_spec _)
  have hints (P) : Integrable (fun Vj : ℓ.haarBonds → G.carrier ↦
      s P (M (GField.glue ℓ.haarBonds Vj T.F)) • Ψ (GField.glue ℓ.haarBonds Vj T.F))
      (Measure.pi fun _ ↦ haar G) :=
    hint.smul_of_mem_Icc ((hsm P).comp hglue).aestronglyMeasurable
      (.of_forall fun _ ↦ softTerm_mem_Icc ..)
  -- The gauge fixing on the points `𝖯¹` of a fixed `𝖯`.
  have hfix (P) := H.𝔱.integral_eq_integral_gaugeFixingWeight_smul_of_pos T.g hε
    (ℓ.gaugePoints hk P) (ℓ.containsBondsAt_haarBonds_offCentrePoints P) T.F
    (Φ := fun V ↦ s P (M V) • Ψ V) (Label.IsStepGaugeInvariant.comp₂
      (.of_isGaugeInvariantOn (isGaugeInvariantOn_comp_stepAverage H.cubeTest.hr C.toScales hk
        (s P) _ _)) hΨu (· • ·) P) (hints P)
  have hintw (P) : Integrable (fun Vj : ℓ.haarBonds → G.carrier ↦
      H.𝔱.gaugeFixingWeight n hk T.g (H.ε n).toReal (ℓ.gaugePoints hk P)
        (GField.glue ℓ.haarBonds Vj T.F) •
          s P (M (GField.glue ℓ.haarBonds Vj T.F)) • Ψ (GField.glue ℓ.haarBonds Vj T.F))
      (Measure.pi fun _ ↦ haar G) :=
    (hints P).smul_of_mem_Icc
      ((H.𝔱.measurable_gaugeFixingWeight T.g _ _).comp hglue).aestronglyMeasurable
      (.of_forall fun _ ↦ ⟨H.𝔱.gaugeFixingWeight_nonneg .., H.𝔱.gaugeFixingWeight_le ..⟩)
  calc
    _ = ∫ Vj : ℓ.haarBonds → G.carrier, ∑ P ∈ D.powerset,
          s P (M (GField.glue ℓ.haarBonds Vj T.F)) • Ψ (GField.glue ℓ.haarBonds Vj T.F)
          ∂(Measure.pi fun _ ↦ haar G) := by
      simp only [hs, ← sum_smul, sum_powerset_softTerm, one_smul]
    _ = _ := by
      rw [integral_finsetSum _ fun P _ ↦ hints P, sum_congr rfl fun P _ ↦ hfix P,
        ← integral_finsetSum _ fun P _ ↦ hintw P]
      refine integral_congr_ae (.of_forall fun Vj ↦ ?_)
      simp only [sum_powerset_stepPairWeight, sum_smul]
      exact sum_congr rfl fun P _ ↦ by rw [smul_smul, mul_comm]

/-! ### The change of variables -/

/-- **The integrand with the reduced weight of a region is integrable**: a bounded Borel function
on a space of finite measure, for bounded Borel functions `Φ` and `f`. -/
theorem integrable_stepReducedWeight_smul (hΦ : StronglyMeasurable Φ)
    (hΦb : ∃ c, ∀ V', ‖Φ V'‖ ≤ c) {f : GField G (C.cellNum (n + 1)) → ℝ} (hf : Measurable f)
    (hfb : ∃ c, ∀ V', |f V'| ≤ c) (Ω : ℓ.newRegions hk) (B : Finset (Fin 4 × Site (C.cellNum n)))
    (F : GField G (C.cellNum n)) :
    Integrable (fun v : B → G.carrier ↦
      (f (stepAverage C.toScales H.cubeTest.hr n hk (GField.glue B v F)) *
        H.stepReducedWeight ℓ Ω T.g (GField.glue B v F)) • Φ (GField.glue B v F))
      (Measure.pi fun _ ↦ haar G) := by
  obtain ⟨c, hc⟩ := exists_forall_norm_mul_smul_le
    (hfb.imp fun _ h V ↦ h (stepAverage C.toScales H.cubeTest.hr n hk V))
    (H.exists_forall_abs_stepReducedWeight_le ℓ (hk := hk) Ω T.g) hΦb
  exact .of_bound (((hf.comp (measurable_stepAverage C.toScales H.cubeTest.hr n hk)).mul
    (H.measurable_stepReducedWeight ℓ T.minimiserSetting Ω T.g)).stronglyMeasurable.smul
      hΦ |>.comp_measurable (GField.measurable_glue_left (B := B) F)).aestronglyMeasurable c
    (.of_forall fun _ ↦ hc _)

/-- **Where the integrand does not vanish the field is near the reference field** (Core, the proof
of `thm:step-identity`, "The change of variables": "Where the integrand does not vanish, the
hypotheses of Lemma `lem:old-tests` hold"), at a field `V_n` which is `V^{out}_n` off `𝖻(Ω_{n+1})`:
if the reduced weight of `Ω_{n+1}` and `Φ` do not vanish at `V_n`, neither do `χ_n(Ω_n)` and the
weight of `Ω_{n+1}` (`OldTestsConstants.Holds.labelTest_mul_stepRegionWeight`), so that the
hypothesis of `integral_labelTest_eq_sum_step` on the regularity of the data applies, and the tests
of the step pass; then `lem:old-tests`(ii) applies (`StepIdentitySetting.isNearReference`). -/
theorem isNearReference_of_stepReducedWeight_smul_ne_zero
    (hreg : T.StepRegionRegular Φ)
    {Ω : ℓ.newRegions hk} {Vout : ℓ.stepOutBonds Ω → G.carrier} {Vn : GField G (C.cellNum n)}
    (hVn : Vn ∈ GField.extensions (C.stepBonds hk Ω) (T.outField Ω Vout))
    (hne : H.stepReducedWeight ℓ Ω T.g Vn • Φ Vn ≠ 0) : T.IsNearReference Ω Vout Vn := by
  let σ : ℓ.StepChoice hk := ⟨Ω, ∅, empty_subset _, ∅⟩
  obtain ⟨hw, hΦ0⟩ := smul_ne_zero_iff.1 hne
  rw [← T.holds.labelTest_mul_stepRegionWeight T.hyp.numbers Ω T.g Vn] at hw
  obtain ⟨hl, hw⟩ := mul_ne_zero_iff.1 hw
  have hF : Vn ∈ GField.extensions ℓ.haarBonds T.F := fun b hb ↦
    (hVn b fun h ↦ hb (ℓ.stepBonds_subset_haarBonds Ω h)).trans
      (GField.glue_mem_extensions _ Vout T.F b fun h ↦ hb (ℓ.mem_stepOutBonds.1 h).1)
  have hreg' := hreg σ (GField.restrict ℓ.haarBonds Vn)
  rw [GField.glue_restrict_of_mem_extensions hF] at hreg'
  exact T.isNearReference σ hVn (stepTestsPass_of_stepRegionWeight_ne_zero hw)
    (hreg' (smul_ne_zero hl hΦ0) hw)

/-- **The constants of the change of variables, on the factors of the integrand** (Core, the proof
of `thm:step-identity`, "The change of variables"): at a field `V^{out}_n`, a field `W ∈ 𝒲` and a
fluctuation `A` of the domain, with `V_n` the field `eq:step-field`,

`χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)} χ'_n(Ω_{n+1}) ·
    ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1}) e^{-g_n^{-2} 𝐆(Γ_{n+1}, V_n)} (𝒥 / 𝒥|_{A=0}) Φ(V_n) =
  g_n^{dim 𝔤 #𝖻^*(Ω_{n+1})} 𝒥(W, g_n A) (reduced weight of Ω_{n+1})(V_n) Φ(V_n)`,

for every function `Φ`: the average of `V_n` is `(W, M(V^{out}_n))` (`stepAverage_stepField`), and
`exp_stepConstant_mul_centralFactor_mul_stepJacobianRatio`. -/
theorem stepOuterWeight_smul_deviationTestProduct_smul_fluctFactor (Φ : GField G (C.cellNum n) → E)
    (Ω : ℓ.newRegions hk) {Vout : ℓ.stepOutBonds Ω → G.carrier}
    {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} (hw : w ∈ T.regularSet Ω Vout)
    {A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) :
    H.stepOuterWeight ℓ T.hLR Ω (T.W Ω).sites T.V T.g w (T.outField Ω Vout) •
        H.deviationTestProduct n hk ((C.r (n + 1) hk).unionSites Ω)
            (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) •
          T.fluctFactor Ω Φ A w (T.outField Ω Vout) =
      (T.g ^ (#(C.stepStarBonds n hk ((C.r (n + 1) hk).unionSites Ω)) *
            Module.finrank ℝ (LieSpace H.cubeTest.hG)) *
          fluctJacobian H.cubeTest.hG H.cubeTest.r C.L (ℓ.stepCoordinateSets T.hLR Ω)
            (H.stepReference ℓ T.hLR Ω (T.W Ω).sites T.V w (T.outField Ω Vout)).toConfig
              (H.stepScaledFluct ℓ T.hLR Ω T.g A)) •
        H.stepReducedWeight ℓ Ω T.g
            (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) •
          Φ (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) := by
  have hp := T.isStepCoordinatePoint_stepRadius hw
  have hM := H.stepAverage_stepField hp (T.norm_lieForm_stepScaledFluct_le Ω hA)
  have hc := H.exp_stepConstant_mul_centralFactor_mul_stepJacobianRatio hp T.hyp.g_pos
    (ENNReal.toReal_pos T.hyp.numbers.ε_pos.ne' T.hyp.numbers.ε_ne_top) A
  simp only [stepReducedWeight, stepFluctFactor, stepOuterWeight, smul_smul, hM]
  set Vn := H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)
  set Vn' := H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)
  congr 1
  linear_combination (H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) Vn' *
    H.deviationTestProduct n hk ((C.r (n + 1) hk).unionSites Ω) Vn *
    H.stepFieldWeight ℓ Ω T.g Vn Vn') * hc

/-- **The change of variables on `𝖻(Ω_{n+1})`** (Core, the proof of `thm:step-identity`, "The
change of variables"; `thm:fluctuation-coordinates`(ii), (iii), `lem:old-tests`(ii),
`eq:step-constant`), at a fixed region `Ω_{n+1}` and a fixed field `V^{out}_n`: for bounded Borel
functions `Φ` and `f` and under the hypothesis of `integral_labelTest_eq_sum_step` on the
regularity of the data,

`∫ f(M(V_n)) (reduced weight of Ω_{n+1})(V_n) Φ(V_n) dV_n|_{𝖻(Ω_{n+1})} =
  ∫_𝒲 f χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)} ∫ χ'_n(Ω_{n+1}) ·
    ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1}) e^{-g_n^{-2} 𝐆(Γ_{n+1}, V_n)} (𝒥 / 𝒥|_{A=0}) Φ(V_n) dA dW`,

on the left `V_n` being `V^{out}_n` off `𝖻(Ω_{n+1})`, on the right the field `eq:step-field`
(`stepField`), with `W ∈ 𝒲` and `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n`.

The proof (Core).  Where the integrand on the left does not vanish, `χ_n(Ω_n)` and the weight of
`Ω_{n+1}` do not either (`OldTestsConstants.Holds.labelTest_mul_stepRegionWeight`), so that the
hypothesis on the regularity applies, the tests of the step pass, and `lem:old-tests`(ii) puts
`M(V_n)` in `𝒲` and `V_n V^{(n)⁻¹}` within `C₁₂ ε_n ≤ r_G` of `1` on `𝖻(Ω_{n+1})`
(`isNearReference_of_stepReducedWeight_smul_ne_zero`): the integrand vanishes outside the image of
the coordinates (`StepIdentitySetting.IsNearReference.exists_fluctCoord_eq`).  The change of
variables with `B̃ = g_n A` gives the Jacobian `𝒥(W, g_n A) g_n^{dim 𝔤 #𝖻^*(Ω_{n+1})}`, and the
integrand vanishes unless `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n` (`StepIdentitySetting.integral_stepBonds_eq`,
for functions with values in `E`); and `𝒥|_{A=0} = σ₀^{#𝖻^*(Ω_{n+1})} z^{(n)}` with the factor
`z_n^{-(L⁴-1)#Γ_{n+1}}` of the reduced weight gives `e^{E₀} z^{(n)} 𝒥 / 𝒥|_{A=0}`
(`stepOuterWeight_smul_deviationTestProduct_smul_fluctFactor`). -/
theorem integral_stepReducedWeight_smul_eq (hΦ : StronglyMeasurable Φ)
    (hΦb : ∃ c, ∀ V', ‖Φ V'‖ ≤ c)
    (hreg : T.StepRegionRegular Φ)
    {f : GField G (C.cellNum (n + 1)) → ℝ} (hf : Measurable f) (hfb : ∃ c, ∀ V', |f V'| ≤ c)
    (Ω : ℓ.newRegions hk) (Vout : ℓ.stepOutBonds Ω → G.carrier) :
    ∫ v : C.stepBonds hk Ω → G.carrier,
        (f (stepAverage C.toScales H.cubeTest.hr n hk
            (GField.glue (C.stepBonds hk Ω) v (T.outField Ω Vout))) *
          H.stepReducedWeight ℓ Ω T.g (GField.glue (C.stepBonds hk Ω) v (T.outField Ω Vout))) •
          Φ (GField.glue (C.stepBonds hk Ω) v (T.outField Ω Vout))
        ∂(Measure.pi fun _ ↦ haar G) =
      ∫ w in T.regularSet Ω Vout, T.outerFactor Ω f w Vout •
        (∫ A in fluctDomain H.cubeTest.hG T.g (H.stepRadius O n),
          H.deviationTestProduct n hk ((C.r (n + 1) hk).unionSites Ω)
              (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) •
            T.fluctFactor Ω Φ A w (T.outField Ω Vout))
        ∂(Measure.pi fun _ ↦ haar G) := by
  -- the change of variables, for the integrand of the left side
  rw [T.integral_stepBonds_eq Ω Vout
    (Ψ := fun Vn ↦ (f (stepAverage C.toScales H.cubeTest.hr n hk Vn) *
      H.stepReducedWeight ℓ Ω T.g Vn) • Φ Vn)
    (T.integrable_stepReducedWeight_smul hΦ hΦb hf hfb Ω _ _) fun Vn hVn hne ↦ ?_]
  · -- the constants
    refine setIntegral_congr_fun (T.isStepReferenceFamily Ω Vout).measurableSet fun w hw ↦
      Eq.trans ?_ (integral_smul _ _)
    refine setIntegral_congr_fun (measurableSet_fluctDomain _ _) fun A hA ↦ ?_
    have hM := H.stepAverage_stepField (T.isStepCoordinatePoint_stepRadius hw)
      (T.norm_lieForm_stepScaledFluct_le Ω hA)
    simp only [hM, stepOuterFactor, mul_smul]
    rw [T.stepOuterWeight_smul_deviationTestProduct_smul_fluctFactor Φ Ω hw hA]
    module
  · -- where the integrand does not vanish the field is near the reference field
    rw [mul_smul] at hne
    exact T.isNearReference_of_stepReducedWeight_smul_ne_zero hreg hVn (right_ne_zero_of_smul hne)

/-! ### The tests of the fluctuation -/

/-- **The insertion of the tests of the fluctuation at the field `eq:step-field`** (Core, the proof
of `thm:step-identity`, "The fluctuation"), at a field `V^{out}_n`, a field `W ∈ 𝒲` and a
fluctuation `A` of the domain: times `χ_{n+1}(Ω_{n+1})`, the sum over the sets `𝖱` of cubes of
`Ω^{∼-1}_{n+1}` of the integrands over `A` of the terms of `(Ω_{n+1}, 𝖱)` is `χ'_n(Ω_{n+1})` times
the other factors (`fluctFactor`).  Where the other factors and `χ_{n+1}(Ω_{n+1})` do not vanish the
plaquette tests of `Ω^{∼2}_{n+1}` pass (`regionTest_mul_stepZeta_eq_zero`), and the regularity of
the new data is `W ∈ 𝒲` (`oldTestsNewRegular_stepField`), so that
`OldTestsConstants.Holds.sum_stepFluctWeight_eq_deviationTestProduct` applies with the magnitudes
`g_n ‖A‖` (`bondDeviation_stepField_le`).  The hypothesis of `thm:step-identity` on the regularity
is not used. -/
theorem regionTest_smul_sum_fluctIntegrand (Φ : GField G (C.cellNum n) → E) (Ω : ℓ.newRegions hk)
    {Vout : ℓ.stepOutBonds Ω → G.carrier} {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
    (hw : w ∈ T.regularSet Ω Vout) {A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) :
    H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
        (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) •
        ∑ R ∈ (ℓ.regionInnerCubes Ω).powerset, T.fluctIntegrand Ω R Φ A w (T.outField Ω Vout) =
      H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
          (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) •
        H.deviationTestProduct n hk ((C.r (n + 1) hk).unionSites Ω)
            (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) •
          T.fluctFactor Ω Φ A w (T.outField Ω Vout) := by
  set Vn := H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)
  have hsum : ∑ R ∈ (ℓ.regionInnerCubes Ω).powerset,
      T.fluctIntegrand Ω R Φ A w (T.outField Ω Vout) =
        (∑ R ∈ (ℓ.regionInnerCubes Ω).powerset,
          H.stepFluctWeight Ω R (fluctMagnitude T.g (ℓ.regionFluct Ω A)) Vn) •
          T.fluctFactor Ω Φ A w (T.outField Ω Vout) := (sum_smul ..).symm
  rw [hsum]
  obtain hχ | hχ := eq_or_ne (H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
    (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout))) 0
  · rw [hχ, zero_smul, zero_smul]
  obtain hF | hF := eq_or_ne (T.fluctFactor Ω Φ A w (T.outField Ω Vout)) 0
  · simp only [hF, smul_zero]
  -- the step of a choice with the region
  let σ : ℓ.StepChoice hk := ⟨Ω, ∅, empty_subset _, ∅⟩
  have hM : stepAverage C.toScales H.cubeTest.hr n hk Vn =
      H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout) :=
    H.stepAverage_stepField (T.isStepCoordinatePoint_stepRadius hw)
      (T.norm_lieForm_stepScaledFluct_le Ω hA)
  have hζ := stepZeta_ne_zero_of_stepFieldWeight_ne_zero
    (left_ne_zero_of_mul (left_ne_zero_of_smul hF))
  have hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion Ω) Vn ≠ 0 :=
    mt (H.regionTest_mul_stepZeta_eq_zero ℓ Ω T.g) (by rw [hM]; exact mul_ne_zero hχ hζ)
  refine congrArg (fun x : ℝ ↦ H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
    (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) • x •
      T.fluctFactor Ω Φ A w (T.outField Ω Vout)) ?_
  refine T.holds.sum_stepFluctWeight_eq_deviationTestProduct T.hyp.numbers (σ := σ)
    (T.oldTestsNewRegular_stepField σ hw hA) hP fun c hc b ↦ T.bondDeviation_stepField_le σ hw hA hc

/-- **The integral of the changed variables of a region is the sum of its terms** (Core, the proof
of `thm:step-identity`, "The fluctuation"), for bounded Borel functions `Φ` and `f`: the integral
over `V^{out}_n`, `W ∈ 𝒲` and `A` with the factor `χ'_n(Ω_{n+1})` is `Σ_𝖱 term(Ω_{n+1}, 𝖱)`, the sum
over the sets `𝖱` of cubes of `𝗌_{n+1}` in `Ω^{∼-1}_{n+1}`: `regionTest_smul_sum_fluctIntegrand`
under the integral over `A` (`integrableOn_fluctIntegrand`), and Fubini on `T₂`
(`integral_setIntegral_eq_sum`, `integrableOn_integrand`). -/
theorem integral_outerFactor_smul_eq_sum_term (hΦ : StronglyMeasurable Φ)
    (hΦb : ∃ c, ∀ V', ‖Φ V'‖ ≤ c) {f : GField G (C.cellNum (n + 1)) → ℝ} (hf : Measurable f)
    (hfb : ∃ c, ∀ V', |f V'| ≤ c) (Ω : ℓ.newRegions hk) :
    ∫ Vout : ℓ.stepOutBonds Ω → G.carrier, ∫ w in T.regularSet Ω Vout, T.outerFactor Ω f w Vout •
        (∫ A in fluctDomain H.cubeTest.hG T.g (H.stepRadius O n),
          H.deviationTestProduct n hk ((C.r (n + 1) hk).unionSites Ω)
              (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) •
            T.fluctFactor Ω Φ A w (T.outField Ω Vout))
        ∂(Measure.pi fun _ ↦ haar G) ∂(Measure.pi fun _ ↦ haar G) =
      ∑ R ∈ (ℓ.regionInnerCubes Ω).powerset, T.term Ω R f Φ := by
  refine integral_setIntegral_eq_sum (ℓ.regionInnerCubes Ω).powerset
    (T.measurableSet_outerDomain Ω)
    (f := fun R p ↦ T.integrand Ω R f Φ p.2 (T.outField Ω p.1))
    ?_ fun R _ ↦ T.integrableOn_integrand hΦ hΦb hf hfb Ω R
  intro Vout w hw
  simp only [integrand_outField]
  rw [← Finset.smul_sum, ← integral_finsetSum _ fun R _ ↦
    T.integrableOn_fluctIntegrand hΦ hΦb Ω R Vout hw]
  obtain hO | hO := eq_or_ne (T.outerFactor Ω f w Vout) 0
  · rw [hO, zero_smul, zero_smul]
  have hχ := regionTest_ne_zero_of_stepOuterWeight_ne_zero (right_ne_zero_of_mul hO)
  refine congrArg _ (setIntegral_congr_fun (measurableSet_fluctDomain _ _) fun A hA ↦ ?_)
  exact ((smul_right_injective E hχ) (T.regionTest_smul_sum_fluctIntegrand Φ Ω hw hA)).symm

end StepIdentitySetting

end HistoryTests

/-! ### The theorem -/

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ} {L : ℕ}

/-- **The identity of the step** (Core, `thm:step-identity`, `eq:step-identity`).  In the setting
of the theorem (`StepIdentitySetting`: the setting of `thm:minimiser`, the numbers of
`lem:old-tests`, the hypotheses on the parameters, the supports of the new sequences, the data of
the label, the fixed field `F`, and the case of a step of `thm:fluctuation-coordinates`), let `Φ`
be a bounded Borel function of the gauge fields of `T^{(n)}`, with values in a real normed space,
invariant under the gauge transformations of `Label.IsStepGaugeInvariant` on the extensions of `F`
into the Haar distributed bonds, such that for every choice of the step, at every field `V_n` at
which `χ_n(Ω_n) Φ(V_n) ≠ 0` and the weight of the region `Ω_{n+1}` of the choice does not vanish
(`stepRegionWeight`: the tests of the step, the gauge fixing and `ζ(Ω^c_{n+1})`; the Core asks this
without the second condition), the data of the label with `V_n` satisfy the hypothesis of
`lem:old-tests` on their regularity (they are regular with the constant `ε' = 2 L² (1 + κ_s) ε̂` on
the support of the region; with the hypotheses on the parameters of the setting, this is
`OldTestsRegular`, `StepIdentitySetting.oldTestsRegular`), and `f` a bounded Borel function of the
gauge fields of `T^{(n+1)}`.  Then

`∫ f(M(V_n)) χ_n(Ω_n) Φ(V_n) dV_n = Σ_{Ω_{n+1}} Σ_𝖱 stepTerm`,

with `χ_n(Ω_n)` and the factor `χ_n(Ω_n \ Ω^∼_{n+1})` below both with the convention of
`def:density` (`Label.densityTestRegion`: the cubes of `𝗌_n` in the sets `Y^{∼-6}` of the relic
regions `(Y, n)` are omitted),

the sums over the regions `Label.newRegions` and over the sets `𝖱` of cubes of `𝗌_{n+1}` in
`Ω^{∼-1}_{n+1}`, the term (`StepIdentitySetting.term`) being the integral over `V^{out}_n`,
`W ∈ 𝒲` and the fluctuations `A` on `𝖻^*(Ω_{n+1})` with `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n` of

`f χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)} · χ^{(n)}(Ω^{∼-1}_{n+1} \ 𝖱) χ^{(n)c}(𝖱) χ'_n(S_{n+1}) ·
  ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1}) e^{-g_n^{-2} 𝐆(Γ_{n+1}, V_n)} · (𝒥 / 𝒥|_{A=0}) Φ(V_n)`

at the field `V_n` of `eq:step-field` (`stepField`).

The proof (Core) inserts the decompositions of unity of the plaquette tests, the gauge fixing and
the decomposition of the deviation tests, groups the terms by the region, removes the old test
functions by `lem:old-tests`(i), changes the variables on `𝖻(Ω_{n+1})`
(`integral_smul_eq_integral_fluctCoord`), and inserts the decomposition of the tests of the
fluctuation with `lem:old-tests`(iii).  The Lean proof assembles the five steps listed at the top of
this file. The field `StepIdentitySetting.isOldTestsConstants` is the conclusion of
`lem:old-tests`. The existence of such numbers (`IsMinimalOrbit.exists_isOldTestsConstants`)
is still open. -/
theorem integral_labelTest_eq_sum_step [NeZero N] {O : OldTestsConstants}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    {ℓ : Label C n} {hk : n < C.k} (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)
    {Φ : GField G (C.cellNum n) → E} (hΦ : StronglyMeasurable Φ) (hΦb : ∃ c, ∀ V', ‖Φ V'‖ ≤ c)
    (hΦu : ℓ.IsStepGaugeInvariant hk T.F Φ)
    (hreg : T.StepRegionRegular Φ)
    {f : GField G (C.cellNum (n + 1)) → ℝ} (hf : Measurable f) (hfb : ∃ c, ∀ V', |f V'| ≤ c) :
    ∫ Vj : ℓ.haarBonds → G.carrier,
        (f (stepAverage C.toScales H.cubeTest.hr n hk (GField.glue ℓ.haarBonds Vj T.F)) *
          H.labelTest ℓ (GField.glue ℓ.haarBonds Vj T.F)) • Φ (GField.glue ℓ.haarBonds Vj T.F)
        ∂(Measure.pi fun _ ↦ haar G) =
      ∑ Ω : ℓ.newRegions hk,
        ∑ R ∈ (ℓ.regionInnerCubes Ω).powerset,
          T.term Ω R f Φ := by
  set M := stepAverage (G := G) C.toScales H.cubeTest.hr n hk
  have hint := T.integrable_stepReducedWeight_smul hΦ hΦb hf hfb
  -- the decompositions of unity and the gauge fixing
  refine (T.integral_eq_integral_sum_stepPairWeight_smul
    (Ψ := fun Vn ↦ (f (M Vn) * H.labelTest ℓ Vn) • Φ Vn) ?_ ?_ (hΦu.mul_labelTest_smul f)).trans ?_
  · exact ((hf.comp (measurable_stepAverage C.toScales H.cubeTest.hr n hk)).mul
      (H.measurable_labelTest ℓ)).stronglyMeasurable.smul hΦ
  · refine exists_forall_norm_mul_smul_le (hfb.imp fun _ h V ↦ h (M V)) ⟨1, fun Vn ↦ ?_⟩ hΦb
    exact abs_le.2 ⟨by linarith [(H.labelTest_mem_Icc ℓ Vn).1], (H.labelTest_mem_Icc ℓ Vn).2⟩
  -- the grouping by the new region and the old tests, at every field
  have hpt : ∀ Vn : GField G (C.cellNum n),
      (∑ P ∈ (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk)).powerset,
        ∑ Q ∈ (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P)).powerset,
          H.stepPairWeight ℓ hk T.g P Q Vn) • (f (M Vn) * H.labelTest ℓ Vn) • Φ Vn =
      ∑ Ω : ℓ.newRegions hk, (f (M Vn) * H.stepReducedWeight ℓ Ω T.g Vn) • Φ Vn := fun Vn ↦ by
    rw [H.sum_stepPairWeight_eq_sum_stepRegionWeight ℓ hk T.g Vn, smul_smul, sum_mul, sum_smul]
    refine sum_congr rfl fun Ω _ ↦ ?_
    rw [← T.holds.labelTest_mul_stepRegionWeight T.hyp.numbers Ω T.g Vn]
    congr 1
    ring
  simp only [hpt]
  rw [integral_finsetSum _ fun Ω _ ↦ hint Ω ℓ.haarBonds T.F]
  -- Fubini, the change of variables on `𝖻(Ω_{n+1})` and the tests of the fluctuation
  refine sum_congr rfl fun Ω _ ↦ ?_
  rw [GField.integral_glue_eq_integral_sdiff (fun _ ↦ haar G) (ℓ.stepBonds_subset_haarBonds Ω) T.F
    (Φ := fun Vn ↦ (f (M Vn) * H.stepReducedWeight ℓ Ω T.g Vn) • Φ Vn) (hint Ω ℓ.haarBonds T.F),
    ← T.integral_outerFactor_smul_eq_sum_term hΦ hΦb hf hfb Ω]
  exact integral_congr_ae (.of_forall fun Vout ↦
    T.integral_stepReducedWeight_smul_eq hΦ hΦb hreg hf hfb Ω Vout)

end HistoryTests

end WilsonLoop

end CoreLean
