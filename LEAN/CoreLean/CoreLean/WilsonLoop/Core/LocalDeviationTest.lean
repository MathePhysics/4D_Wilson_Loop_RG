module

public import CoreLean.WilsonLoop.Core.DeviationTest
public import CoreLean.WilsonLoop.GaugeGroup.LieSpace
public import CoreLean.WilsonLoop.Proof.PlaquetteTest

/-!
# The local test of the deviation — `def:boundary-field`(v), `eq:local-deviation-test`

After the change of variables `Ψ_{n+1}` near the boundary of the new region
(`def:boundary-field`(iv), `Core/BoundaryChange.lean`), the Core (`Continuum Limit
Drafts/BALABAN_CORE.tex`) replaces the test `f'_{□'}` of the deviation of `V_n`
(`eq:deviation-test`, `CubeTestParams.deviationTest`) for the cubes `□'` of `𝗌_{n+1}` in
`S_{n+1}` by its local version, read on the field `e^{i g_n A'} V^{(n)}_𝖸`
(`def:boundary-field`(v)):

`f'^{loc}_{□'}(A') = sup_{b ∈ (□'^{∼2})^*} ‖e^{i g_n A'(b)} V^{(n)}_𝖸(b) V^{(n)}_{□'}(b)⁻¹ - 1‖`,
`χ'^{loc}_n(S_{n+1}) = χ(S_{n+1}; f'^{loc}, 2ϑ_n)`.

## Main definitions

* `CoreLean.WilsonLoop.fluctuatedField`: the field `e^{i g A} V`, the exponential chart
  `GaugeGroup.LieSpace.expChartAt` centred at `V`.
* `CoreLean.WilsonLoop.localDeviationTest`: `f'^{loc}_{□'}`, the largest deviation
  `cubeDeviation` of `e^{i g A'} V^{(n)}_𝖸` from the reference field of the cube.
* `CoreLean.WilsonLoop.localDeviationProduct`: `χ'^{loc}_n(X) = χ(X; f'^{loc}, 2ϑ_n)`.

## Main statements

* `CoreLean.WilsonLoop.continuous_fluctuatedField`: `e^{i g A} V` is continuous in `(A, V)`.
* `CoreLean.WilsonLoop.bondDeviation_eq_ofReal`, `bondDeviation_le_ofReal_iff`: the deviation at
  a bond as the real number `‖V(b) W(b)⁻¹ - 1‖`.
* `CoreLean.WilsonLoop.bondDeviation_le_of_apply_eq_expChart_mul`: the deviation of a field
  `V(b) = e^{i g X} W(b)` from `W` at a bond is at most `|g| ‖X‖`.
* `CoreLean.WilsonLoop.bondDeviation_fluctuatedField_le`: the deviation of `e^{i g A} V` from
  `V` at a bond is at most `|g| ‖A(b)‖`, by `‖e^{iX} - 1‖ ≤ ‖X‖`
  (`GaugeGroup.LieSpace.norm_expChart_sub_one_le`).
* `CoreLean.WilsonLoop.localDeviationTest_congr`, `localDeviationProduct_congr`: the local
  tests read the fluctuation at the bonds of their cubes only.
* `CoreLean.WilsonLoop.measurable_localDeviationTest`,
  `CoreLean.WilsonLoop.measurable_localDeviationProduct`: the local test and its characteristic
  function are Borel functions of the fluctuation, the field `V^{(n)}_𝖸` and the reference fields.

## Implementation notes

`f'^{loc}` reads the field `V^{(n)}_𝖸` and the reference fields `V^{(n)}_{□'}` of the cubes as
arguments (for the step, `DomainSeq.localisedField` and `CubeTestParams.cubeReferenceField`), as
`CubeTestParams.deviationTest` reads `V_n`; both are `cubeDeviation`.  `χ'^{loc}` is the soft
product `softProduct` with the softness `κ_s`, as `χ'_n` in `HistoryTests.zetaTerm`.

## References

* Core, `def:boundary-field`(v), `eq:local-deviation-test`, `eq:deviation-test`,
  `def:soft-test`, `prop:boundary-change`(iii).
-/

@[expose] public section

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

variable {G : GaugeGroup N} {hG : G.LieInput}

/-- **The field `e^{i g A} V`** of a field `V` of `T^{(m)}` and a fluctuation `A` on its bonds
(Core, `eq:step-field`, `eq:local-deviation-test`): `e^{i g A(b)} V(b)` at each positive bond, the
exponential chart `LieSpace.expChartAt` centred at `V` at the point `g A`, on the bonds
`Fin 4 × Site m`. -/
def fluctuatedField {m : ℕ} (g : ℝ) (A : Fin 4 × Site m → LieSpace hG) (V : GField G m) :
    GField G m :=
  Function.curry (expChartAt (Function.uncurry V) (g • A))

@[simp]
theorem fluctuatedField_apply {m : ℕ} (g : ℝ) (A : Fin 4 × Site m → LieSpace hG) (V : GField G m)
    (μ : Fin 4) (x : Site m) : fluctuatedField g A V μ x = expChart (g • A (μ, x)) * V μ x :=
  rfl

/-- `e^{i g A} V` is the chart `expChartAt` centred at `V`, on the bonds `Fin 4 × Site m`. -/
theorem uncurry_fluctuatedField {m : ℕ} (g : ℝ) (A : Fin 4 × Site m → LieSpace hG)
    (V : GField G m) :
    Function.uncurry (fluctuatedField g A V) = expChartAt (Function.uncurry V) (g • A) :=
  Function.uncurry_curry _

@[simp]
theorem fluctuatedField_zero {m : ℕ} (g : ℝ) (V : GField G m) :
    fluctuatedField g (0 : Fin 4 × Site m → LieSpace hG) V = V := by
  simp [fluctuatedField]

/-- `e^{i g A} V` is continuous in `(A, V)`, as the chart `expChartAt` is
(`continuous_expChartAt₂`). -/
theorem continuous_fluctuatedField {m : ℕ} (g : ℝ) :
    Continuous fun p : (Fin 4 × Site m → LieSpace hG) × GField G m ↦ fluctuatedField g p.1 p.2 := by
  have hV : Continuous fun p : (Fin 4 × Site m → LieSpace hG) × GField G m ↦ Function.uncurry p.2 :=
    continuous_pi fun q ↦ (continuous_apply_apply q.1 q.2).comp continuous_snd
  have h := continuous_expChartAt₂.comp (hV.prodMk (continuous_fst.const_smul g))
  exact continuous_pi fun μ ↦ continuous_pi fun x ↦ (continuous_apply (μ, x)).comp h

section BondDeviation

open scoped Matrix.Norms.L2Operator

variable {m : ℕ} {V W : GField G m} {b : Fin 4 × Site m}

/-- The deviation at a bond is the real number `‖V(b) W(b)⁻¹ - 1‖`. -/
theorem bondDeviation_eq_ofReal (V W : GField G m) (b : Fin 4 × Site m) :
    bondDeviation V W b = ENNReal.ofReal
      ‖(((V b.1 b.2 * (W b.1 b.2)⁻¹ : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ) - 1‖ := by
  rw [bondDeviation, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]

/-- **The deviation at a bond is at most `t ≥ 0`** iff the real number `‖V(b) W(b)⁻¹ - 1‖` is
(`bondDeviation_eq_ofReal`). -/
theorem bondDeviation_le_ofReal_iff {t : ℝ} (ht : 0 ≤ t) :
    bondDeviation V W b ≤ ENNReal.ofReal t ↔
      ‖(((V b.1 b.2 * (W b.1 b.2)⁻¹ : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ t := by
  rw [bondDeviation_eq_ofReal, ENNReal.ofReal_le_ofReal_iff ht]

end BondDeviation

open scoped Matrix.Norms.L2Operator in
/-- **The deviation of `e^{i g X} W(b)` from `W(b)`** at a bond: if `V(b) = e^{i g X} W(b)`, then
`‖V(b) W(b)⁻¹ - 1‖ = ‖e^{i g X} - 1‖ ≤ |g| ‖X‖`. -/
theorem bondDeviation_le_of_apply_eq_expChart_mul {m : ℕ} {V W : GField G m}
    {b : Fin 4 × Site m} {g : ℝ} {X : LieSpace hG} (h : V b.1 b.2 = expChart (g • X) * W b.1 b.2) :
    bondDeviation V W b ≤ ENNReal.ofReal (|g| * ‖val X‖) := by
  have e : V b.1 b.2 * (W b.1 b.2)⁻¹ = expChart (g • X) := by rw [h, mul_inv_cancel_right]
  rw [bondDeviation_eq_ofReal, e]
  refine ENNReal.ofReal_le_ofReal ((LieSpace.norm_expChart_sub_one_le _).trans_eq ?_)
  rw [map_smul, norm_smul, Real.norm_eq_abs]

open scoped Matrix.Norms.L2Operator in
/-- **The deviation of `e^{i g A} V` from `V`** at a bond is `‖e^{i g A(b)} - 1‖ ≤ |g| ‖A(b)‖`
(`bondDeviation_le_of_apply_eq_expChart_mul`). -/
theorem bondDeviation_fluctuatedField_le {m : ℕ} (g : ℝ) (A : Fin 4 × Site m → LieSpace hG)
    (V : GField G m) (b : Fin 4 × Site m) :
    bondDeviation (fluctuatedField g A V) V b ≤ ENNReal.ofReal (|g| * ‖val (A b)‖) :=
  bondDeviation_le_of_apply_eq_expChart_mul (fluctuatedField_apply ..)

variable {C : CubeSystem} {n : ℕ}

variable (hk : n < C.k) in
/-- **The local test of the deviation `f'^{loc}_{□'}`** (Core, `def:boundary-field`(v),
`eq:local-deviation-test`): for a cube `□'` of `𝗌_{n+1}`,
`sup_{b ∈ (□'^{∼2})^*} ‖e^{i g A'(b)} V^{(n)}_𝖸(b) V^{(n)}_{□'}(b)⁻¹ - 1‖`, the largest deviation
(`cubeDeviation`) of the field `e^{i g A'} V^{(n)}_𝖸` (`fluctuatedField`) from the reference field
`Vref □' = V^{(n)}_{□'}` of the cube; for the step, `V^{(n)}_𝖸` is `DomainSeq.localisedField` and
`Vref` is `CubeTestParams.cubeReferenceField`. -/
def localDeviationTest (g : ℝ) (A : Fin 4 × Site (C.cellNum n) → LieSpace hG)
    (VY : GField G (C.cellNum n)) (Vref : (C.s (n + 1) hk).Idx → GField G (C.cellNum n))
    (c : (C.s (n + 1) hk).Idx) : ℝ≥0∞ :=
  cubeDeviation n hk c (fluctuatedField g A VY) (Vref c)

/-- The local test `f'^{loc}_{□'}` is the largest deviation of `e^{i g A} V^{(n)}_𝖸` from the
reference field on the bonds `(□'^{∼2})^*`. -/
theorem localDeviationTest_eq_sup {hk : n < C.k} (g : ℝ)
    (A : Fin 4 × Site (C.cellNum n) → LieSpace hG) (VY : GField G (C.cellNum n))
    (Vref : (C.s (n + 1) hk).Idx → GField G (C.cellNum n)) (c : (C.s (n + 1) hk).Idx) :
    localDeviationTest hk g A VY Vref c =
      (deviationBonds n hk c).sup (bondDeviation (fluctuatedField g A VY) (Vref c)) :=
  rfl

variable (hk : n < C.k) in
/-- **`χ'^{loc}_n(X) = χ(X; f'^{loc}, 2ϑ_n)`** (Core, `def:boundary-field`(v)): the product of the
soft test functions `χ̄(f'^{loc}_{□'}/(2ϑ))` of the cubes `□'` of `X` (`softProduct`, with the
softness `κ = κ_s`), as `χ'_n` in `HistoryTests.zetaTerm`; the Core takes `X = S_{n+1}`. -/
def localDeviationProduct (κ : ℝ) (ϑ : ℝ≥0∞) (g : ℝ) (A : Fin 4 × Site (C.cellNum n) → LieSpace hG)
    (VY : GField G (C.cellNum n)) (Vref : (C.s (n + 1) hk).Idx → GField G (C.cellNum n))
    (X : Finset (C.s (n + 1) hk).Idx) : ℝ :=
  softProduct κ (2 * ϑ) (localDeviationTest hk g A VY Vref) X

section Congr

variable {hk : n < C.k} {g : ℝ} {A A' : Fin 4 × Site (C.cellNum n) → LieSpace hG}
  {VY : GField G (C.cellNum n)} {Vref : (C.s (n + 1) hk).Idx → GField G (C.cellNum n)}
  {c : (C.s (n + 1) hk).Idx}

/-- **The local test `f'^{loc}_{□'}` reads the fluctuation at the bonds of `(□'^{∼2})^*` only.** -/
theorem localDeviationTest_congr (h : ∀ b ∈ deviationBonds n hk c, A b = A' b) :
    localDeviationTest hk g A VY Vref c = localDeviationTest hk g A' VY Vref c := by
  rw [localDeviationTest_eq_sup, localDeviationTest_eq_sup]
  exact Finset.sup_congr rfl fun b hb ↦ by simp only [bondDeviation, fluctuatedField_apply, h b hb]

/-- **`χ'^{loc}_n(X)` reads the fluctuation at the bonds of the tests of the cubes of `X` only.** -/
theorem localDeviationProduct_congr {κ : ℝ} {ϑ : ℝ≥0∞} {X : Finset (C.s (n + 1) hk).Idx}
    (h : ∀ c ∈ X, ∀ b ∈ deviationBonds n hk c, A b = A' b) :
    localDeviationProduct hk κ ϑ g A VY Vref X = localDeviationProduct hk κ ϑ g A' VY Vref X :=
  Finset.prod_congr rfl fun c hc ↦ by rw [localDeviationTest_congr (h c hc)]

end Congr

variable {hk : n < C.k} {α : Type*} [MeasurableSpace α]
  {A : α → Fin 4 × Site (C.cellNum n) → LieSpace hG} {VY : α → GField G (C.cellNum n)}
  {Vref : α → (C.s (n + 1) hk).Idx → GField G (C.cellNum n)}

/-- **`f'^{loc}_{□'}` is a Borel function** of the fluctuation, the field `V^{(n)}_𝖸` and the
reference fields, where these are. -/
theorem measurable_localDeviationTest (g : ℝ) (hA : ∀ b, Measurable fun x ↦ A x b)
    (hVY : Measurable VY) (hVref : Measurable Vref) (c : (C.s (n + 1) hk).Idx) :
    Measurable fun x ↦ localDeviationTest hk g (A x) (VY x) (Vref x) c := by
  have hF := (continuous_fluctuatedField (hG := hG) (m := C.cellNum n) g).measurable.comp
    ((measurable_pi_iff.2 hA).prodMk hVY)
  exact measurable_cubeDeviation hF ((measurable_pi_apply c).comp hVref) c

/-- **`χ'^{loc}_n(X)` is a Borel function** of the fluctuation, the field `V^{(n)}_𝖸` and the
reference fields, where these are. -/
theorem measurable_localDeviationProduct {κ : ℝ} (ϑ : ℝ≥0∞) (g : ℝ)
    (hA : ∀ b, Measurable fun x ↦ A x b) (hVY : Measurable VY) (hVref : Measurable Vref)
    (X : Finset (C.s (n + 1) hk).Idx) :
    Measurable fun x ↦ localDeviationProduct hk κ ϑ g (A x) (VY x) (Vref x) X := by
  exact measurable_softProduct (κ := κ) (t := 2 * ϑ)
    (f := fun c x ↦ localDeviationTest hk g (A x) (VY x) (Vref x) c)
    (fun c ↦ measurable_localDeviationTest g hA hVY hVref c) X

end WilsonLoop

end CoreLean
