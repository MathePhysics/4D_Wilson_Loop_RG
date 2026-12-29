module

public import CoreLean.WilsonLoop.Core.StepBackground
public import CoreLean.WilsonLoop.Core.StepSetting
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Order.Lattice

/-!
# The deviation test of a step

This file defines the function `f'_{□'}(V_n)` of the test (iii) of the step `n + 1`, Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) `def:step-regions`(iii), `eq:deviation-test`:
the largest deviation of the field `V_n` of `T^{(n)}` from the reference field
`V^{(n)}_{□'}` of a cube `□'` of `𝗌_{n+1}`, on the bonds `(□'^{∼2})^*`.

## The definition of the Core

For a cube `□'` of `𝗌_{n+1}` with `f_{□'}(V_{n+1}) < ∞`, `V_{n+1} = M(V_n)`, let
`V^{(n)}_{□'} = M^n(U_{n+1,□'}(V_{n+1}))`, with `U_{n+1,□'}(V_{n+1})` the minimal configuration
of the cube, on the support `□'^{∼4}` and in the axial gauge (`def:cube-minimiser`(ii)), and

`f'_{□'}(V_n) = sup_{b ∈ (□'^{∼2})^*} ‖V_n(b) V^{(n)}_{□'}(b)^{-1} - 1‖`;

`f'_{□'} = ∞` if `f_{□'}(V_{n+1}) = ∞`.

## Main definitions

* `CoreLean.WilsonLoop.CubeTestParams.cubeReferenceField`:
  `V^{(n)}_{□'} = M^n(U_{n+1,□'}(V_{n+1}))`, the field `evaluationField` of the problem of the
  cube.
* `CoreLean.WilsonLoop.bondDeviation`: `‖V(b) W(b)⁻¹ - 1‖`; `CoreLean.WilsonLoop.bondLog`:
  `(1/i) log(V(b) W(b)⁻¹)`.
* `CoreLean.WilsonLoop.bondsDeviation`: `sup_{b ∈ B} ‖V(b) W(b)⁻¹ - 1‖`, the largest deviation of
  a field from another on a set `B` of bonds.
* `CoreLean.WilsonLoop.deviationBonds`: the bonds `(□'^{∼2})^* = 𝖻^*(□'^{∼2})` of `T^{(n)}`.
* `CoreLean.WilsonLoop.cubeDeviation`: `sup_{b ∈ (□'^{∼2})^*} ‖V(b) W(b)⁻¹ - 1‖`, the largest
  deviation of a field from another on these bonds, which the test `f'_{□'}` and its local
  version `f'^{loc}_{□'}` (`Core/LocalDeviationTest.lean`) take.
* `CoreLean.WilsonLoop.CubeTestParams.deviationTest`: `f'_{□'}(V_n)` in `[0, ∞]`.

## Main statements

* `CoreLean.WilsonLoop.image_fineBond_deviationBonds`: the records of the bonds `(□'^{∼2})^*`
  are `Scales.starBonds (n + 1)` of `□'^{∼2}`.
* `CoreLean.WilsonLoop.CubeTestParams.le_of_deviationTest_le`: a finite bound on the test bounds
  the deviation on every bond of `(□'^{∼2})^*`.
* `CoreLean.WilsonLoop.bondDeviation_le_add`, `CoreLean.WilsonLoop.bondsDeviation_le_add`,
  `CoreLean.WilsonLoop.cubeDeviation_le_add`,
  `CoreLean.WilsonLoop.CubeTestParams.deviationTest_le_add`: the triangle inequality for the
  deviation at a bond and on `(□'^{∼2})^*`, and the bound of the test through an intermediate
  field.
* `CoreLean.WilsonLoop.bondDeviation_gauge`, `CoreLean.WilsonLoop.norm_bondLog_gauge`: the
  deviation of two fields at a bond, and the norm of its logarithm, are gauge invariant;
  `bondDeviation_congr`, `bondsDeviation_congr`, `bondLog_congr`: they read the two fields at the
  bond only.
* `CoreLean.WilsonLoop.continuous_bondDeviation`, `CoreLean.WilsonLoop.measurable_bondsDeviation`,
  `CoreLean.WilsonLoop.CubeTestParams.measurable_deviationTest`: the deviation is continuous in the
  two fields, and the test is a Borel function of `V_n` where the minimiser of the cube is
  (`measurable_axialMinimiser`).

## Implementation notes

* **The minimiser.**  `U_{n+1,□'}` is `axialMinimiser` for the minimal sequence `cubeSeq` of
  `□'^{∼4}` (`cubeSupport … 4`) and the data `cubeData` of `V_{n+1}` (the averages of the
  straight extension), the problem of the plaquette test `cubeTest`.  The axial gauge is that of
  a transport rule `𝔱` (`TransportRule`, ledger #117); off regular data the minimiser is its junk
  value `1` (where `f_{□'} = ∞`, so that `f'` does not read it).  The reference field is the
  field `evaluationField` of a step (`Core/StepBackground.lean`) for this problem: `M^n` of the
  continuation of the minimiser by the datum `V₀` of the data; the averages on the bonds of
  `(□'^{∼2})^*` read the minimiser only.
* **The bonds.**  `(□'^{∼2})^*` is `𝖻^*(□'^{∼2})` (`Scales.stepStarBonds`, `def:step-setting`(i),
  (ii)), with `□'^{∼2}` the enlargement formed in the grid `𝗆_{n+1}` (`cubeSupport … 2`); it is a
  finite set of bonds of `T^{(n)}` and the supremum is a `Finset.sup`.  Its records are
  `Scales.starBonds (n + 1)` of `□'^{∼2}` (`image_fineBond_deviationBonds`).
* **The norm** is the operator norm of matrices (`Matrix.Norms.L2Operator`), the norm of the
  Core's estimates on group elements (`eq:anchor-rotation`, `AnchorBound`).
-/

@[expose] public section

open scoped ENNReal Matrix.Norms.L2Operator

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

noncomputable section

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-- The deviation `‖V(b) W(b)⁻¹ - 1‖` of a gauge field `V` from a gauge field `W` at a bond `b`,
in the operator norm (Core, `eq:deviation-test`). -/
def bondDeviation {m : ℕ} (V W : GField G m) (b : Fin 4 × Site m) : ℝ≥0∞ :=
  ‖(((V b.1 b.2 * (W b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖₊

omit [CompactSpace G.carrier] in
/-- A field does not deviate from itself. -/
@[simp]
theorem bondDeviation_self {m : ℕ} (V : GField G m) (b : Fin 4 × Site m) :
    bondDeviation V V b = 0 := by
  simp [bondDeviation]

omit [CompactSpace G.carrier] in
/-- The deviation at a bond is a continuous function of the two fields. -/
theorem continuous_bondDeviation {m : ℕ} (b : Fin 4 × Site m) :
    Continuous fun p : GField G m × GField G m ↦ bondDeviation p.1 p.2 b := by
  have h : Continuous fun p : GField G m × GField G m ↦ p.1 b.1 b.2 * (p.2 b.1 b.2)⁻¹ := by
    fun_prop
  exact ENNReal.continuous_coe.comp (continuous_nnNorm.comp
    ((Units.continuous_val.comp (continuous_subtype_val.comp h)).sub continuous_const))

omit [CompactSpace G.carrier] in
/-- **The deviation at a bond of two Borel families of fields is a Borel function**
(`continuous_bondDeviation`). -/
@[fun_prop]
theorem _root_.Measurable.bondDeviation {α : Type*} [MeasurableSpace α] {m : ℕ} [NeZero m]
    {V W : α → GField G m} (hV : Measurable V) (hW : Measurable W) (b : Fin 4 × Site m) :
    Measurable fun a ↦ bondDeviation (V a) (W a) b := by
  -- elaborated without the expected type: unifying the composition with it unfolds the norm
  have h := (continuous_bondDeviation (G := G) b).measurable.comp (hV.prodMk hW)
  exact h

omit [CompactSpace G.carrier] in
/-- **The triangle inequality for the deviation**: `‖U(b) W(b)⁻¹ - 1‖ ≤ ‖U(b) V(b)⁻¹ - 1‖ +
‖V(b) W(b)⁻¹ - 1‖`, since `U W⁻¹ = (U V⁻¹)(V W⁻¹)` and the operator norm of the unitary
`U(b) V(b)⁻¹` is one. -/
theorem bondDeviation_le_add {m : ℕ} (U V W : GField G m) (b : Fin 4 × Site m) :
    bondDeviation U W b ≤ bondDeviation U V b + bondDeviation V W b := by
  unfold bondDeviation
  rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_add, coe_nnNorm,
    coe_nnNorm, coe_nnNorm]
  have e : U b.1 b.2 * (W b.1 b.2)⁻¹ =
      U b.1 b.2 * (V b.1 b.2)⁻¹ * (V b.1 b.2 * (W b.1 b.2)⁻¹) := by group
  rw [e, Subgroup.coe_mul]
  exact LatticePaths.norm_mul_sub_one_le (G.unitary _ (Subtype.prop _))

/-- **The largest deviation of a field `V` from a field `W` on a set `B` of bonds**:
`sup_{b ∈ B} ‖V(b) W(b)⁻¹ - 1‖` (Core, `eq:deviation-test`, `eq:local-deviation-test`). -/
def bondsDeviation {m : ℕ} (B : Finset (Fin 4 × Site m)) (V W : GField G m) : ℝ≥0∞ :=
  B.sup (bondDeviation V W)

section BondsDeviation

omit [CompactSpace G.carrier]

variable {m : ℕ} {B B' : Finset (Fin 4 × Site m)} {U V W : GField G m}

/-- The deviation at a bond of `B` is at most the largest deviation on `B`. -/
theorem bondDeviation_le_bondsDeviation {b : Fin 4 × Site m} (hb : b ∈ B) :
    bondDeviation V W b ≤ bondsDeviation B V W :=
  Finset.le_sup hb

/-- The largest deviation on `B` is at most `t` iff the deviation at every bond of `B` is. -/
theorem bondsDeviation_le_iff {t : ℝ≥0∞} :
    bondsDeviation B V W ≤ t ↔ ∀ b ∈ B, bondDeviation V W b ≤ t :=
  Finset.sup_le_iff

/-- The largest deviation is monotone in the set of bonds. -/
theorem bondsDeviation_mono (h : B ⊆ B') : bondsDeviation B V W ≤ bondsDeviation B' V W :=
  Finset.sup_mono h

@[simp]
theorem bondsDeviation_self : bondsDeviation B V V = 0 := by
  simp [bondsDeviation]

variable (B U V W) in
/-- **The triangle inequality for the largest deviation** on a set of bonds:
`sup ‖U W⁻¹ - 1‖ ≤ sup ‖U V⁻¹ - 1‖ + sup ‖V W⁻¹ - 1‖` (`bondDeviation_le_add`). -/
theorem bondsDeviation_le_add :
    bondsDeviation B U W ≤ bondsDeviation B U V + bondsDeviation B V W :=
  bondsDeviation_le_iff.2 fun _ hb ↦ (bondDeviation_le_add U V W _).trans
    (add_le_add (bondDeviation_le_bondsDeviation hb) (bondDeviation_le_bondsDeviation hb))

/-- **The largest deviation is a Borel function of the two fields.** -/
theorem measurable_bondsDeviation {α : Type*} [MeasurableSpace α] [NeZero m]
    {V W : α → GField G m} (hV : Measurable V) (hW : Measurable W) (B : Finset (Fin 4 × Site m)) :
    Measurable fun x ↦ bondsDeviation B (V x) (W x) :=
  Finset.measurable_sup_apply fun b _ ↦ hV.bondDeviation hW b

end BondsDeviation

/-- **The logarithm of the deviation** `(1/i) log(V(b) W(b)⁻¹)` of a gauge field `V` from a gauge
field `W` at a bond `b` (Core, `def:preparatory-tests`(v): `g_j B_j(b)`; the boundary field of
`def:boundary-field` with trivial transports, `boundaryValue_one_one`), with the logarithm of the
Core, the series `CoreLean.LogM`. -/
def bondLog {m : ℕ} (V W : GField G m) (b : Fin 4 × Site m) : Mat :=
  (-Complex.I) • Average.logU (((V b.1 b.2 * (W b.1 b.2)⁻¹ : G.carrier) : GLN))

omit [CompactSpace G.carrier] in
@[simp]
theorem bondLog_self {m : ℕ} (V : GField G m) (b : Fin 4 × Site m) : bondLog V V b = 0 := by
  simp [bondLog]

omit [CompactSpace G.carrier] in
/-- The logarithm of the deviation at a bond is a Borel function of the two fields
(`Average.measurable_logU`). -/
theorem measurable_bondLog {m : ℕ} [NeZero m] (b : Fin 4 × Site m) :
    Measurable fun p : GField G m × GField G m ↦ bondLog p.1 p.2 b := by
  have h : Continuous fun p : GField G m × GField G m ↦
      (((p.1 b.1 b.2 * (p.2 b.1 b.2)⁻¹ : G.carrier) : GLN)) := by
    fun_prop
  exact (Average.measurable_logU.comp h.measurable).const_smul (-Complex.I)

omit [CompactSpace G.carrier] in
/-- **The logarithm of the deviation at a bond of two Borel families of fields is a Borel
function** (`measurable_bondLog`). -/
@[fun_prop]
theorem _root_.Measurable.bondLog {α : Type*} [MeasurableSpace α] {m : ℕ} [NeZero m]
    {V W : α → GField G m} (hV : Measurable V) (hW : Measurable W) (b : Fin 4 × Site m) :
    Measurable fun a ↦ bondLog (V a) (W a) b := by
  -- elaborated without the expected type: unifying the composition with it unfolds `bondLog`
  have h := (measurable_bondLog (G := G) b).comp (hV.prodMk hW)
  exact h

omit [CompactSpace G.carrier] in
/-- **The deviation of two gauge fields at a bond is gauge invariant**: a gauge transformation of
both conjugates `V(b) W(b)⁻¹` by the unitary `u(b₋)` (`GField.gauge_apply_mul_inv_gauge_apply`),
which preserves the operator norm. -/
theorem bondDeviation_gauge {m : ℕ} (V W : GField G m) (u : Site m → G.carrier)
    (b : Fin 4 × Site m) : bondDeviation (V.gauge u) (W.gauge u) b = bondDeviation V W b := by
  unfold bondDeviation
  rw [GField.gauge_apply_mul_inv_gauge_apply]
  have h : ((((u b.2 * (V b.1 b.2 * (W b.1 b.2)⁻¹) * (u b.2)⁻¹ : G.carrier) : GLN) : Mat)) - 1 =
      Ad (u b.2 : GLN) ((((V b.1 b.2 * (W b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1) := by
    simp only [Ad, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, mul_sub, sub_mul, mul_one,
      Units.mul_inv]
  rw [h]
  exact congrArg _ (NNReal.eq (SmallPlaquettes.norm_Ad_unitary G (u b.2).2 _))

omit [CompactSpace G.carrier] in
/-- **The norm of the logarithm of the deviation of two gauge fields at a bond is gauge
invariant**: the logarithm of a conjugate is the conjugate of the logarithm
(`Average.logU_conj`). -/
theorem norm_bondLog_gauge {m : ℕ} (V W : GField G m) (u : Site m → G.carrier)
    (b : Fin 4 × Site m) : ‖bondLog (V.gauge u) (W.gauge u) b‖ = ‖bondLog V W b‖ := by
  unfold bondLog
  rw [GField.gauge_apply_mul_inv_gauge_apply]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Average.logU_conj, norm_smul,
    SmallPlaquettes.norm_Ad_unitary G (u b.2).2]

omit [CompactSpace G.carrier] in
/-- **The deviation at a bond reads the two fields at the bond only.** -/
theorem bondDeviation_congr {m : ℕ} {V V' W W' : GField G m} {b : Fin 4 × Site m}
    (hV : V b.1 b.2 = V' b.1 b.2) (hW : W b.1 b.2 = W' b.1 b.2) :
    bondDeviation V W b = bondDeviation V' W' b := by
  rw [bondDeviation, bondDeviation, hV, hW]

omit [CompactSpace G.carrier] in
/-- **The largest deviation on a set of bonds reads the two fields on it only.** -/
theorem bondsDeviation_congr {m : ℕ} {B : Finset (Fin 4 × Site m)} {V V' W W' : GField G m}
    (hV : ∀ b ∈ B, V b.1 b.2 = V' b.1 b.2) (hW : ∀ b ∈ B, W b.1 b.2 = W' b.1 b.2) :
    bondsDeviation B V W = bondsDeviation B V' W' :=
  Finset.sup_congr rfl fun b hb ↦ bondDeviation_congr (hV b hb) (hW b hb)

omit [CompactSpace G.carrier] in
/-- **The logarithm of the deviation at a bond reads the two fields at the bond only.** -/
theorem bondLog_congr {m : ℕ} {V V' W W' : GField G m} {b : Fin 4 × Site m}
    (hV : V b.1 b.2 = V' b.1 b.2) (hW : W b.1 b.2 = W' b.1 b.2) :
    bondLog V W b = bondLog V' W' b := by
  rw [bondLog, bondLog, hV, hW]

/-- The bonds `(□'^{∼2})^*` of the deviation test of a cube `□'` of `𝗌_{n+1}` (Core,
`def:step-regions`(iii)): the bonds `𝖻^*(□'^{∼2})` of `T^{(n)}` of the step of the order `n`
(`Scales.stepStarBonds`, `def:step-setting`(ii)). -/
def deviationBonds (n : ℕ) (hk : n < C.k) (c : (C.s (n + 1) hk).Idx) :
    Finset (Fin 4 × Site (C.cellNum n)) :=
  C.stepStarBonds n hk (cubeSupport C (n + 1) hk c 2)

/-- The records of the bonds `(□'^{∼2})^*` are `Scales.starBonds (n + 1)` of `□'^{∼2}`. -/
theorem image_fineBond_deviationBonds (n : ℕ) (hk : n < C.k) (c : (C.s (n + 1) hk).Idx) :
    C.fineBond n hk.le '' ↑(deviationBonds n hk c) =
      C.starBonds (n + 1) hk (cubeSupport C (n + 1) hk c 2) :=
  (C.starBonds_succ n hk _).symm

/-- A bond of `T^{(n)}` is a bond of `(□'^{∼2})^*` iff its record is in `Scales.starBonds`. -/
theorem mem_deviationBonds_iff_fineBond_mem {n : ℕ} {hk : n < C.k} {c : (C.s (n + 1) hk).Idx}
    {b : Fin 4 × Site (C.cellNum n)} :
    b ∈ deviationBonds n hk c ↔
      C.fineBond n hk.le b ∈ C.starBonds (n + 1) hk (cubeSupport C (n + 1) hk c 2) :=
  (Set.ext_iff.1 (C.preimage_fineBond_starBonds_succ n hk _) b).symm

/-- **The largest deviation of a field `V` from a field `W` on the bonds `(□'^{∼2})^*`** of a
cube `□'` of `𝗌_{n+1}`: `sup_{b ∈ (□'^{∼2})^*} ‖V(b) W(b)⁻¹ - 1‖` (Core, `eq:deviation-test`,
`eq:local-deviation-test`), `bondsDeviation` on `deviationBonds`. -/
def cubeDeviation (n : ℕ) (hk : n < C.k) (c : (C.s (n + 1) hk).Idx) (V W : GField G (C.cellNum n)) :
    ℝ≥0∞ :=
  bondsDeviation (deviationBonds n hk c) V W

omit [CompactSpace G.carrier] in
/-- The deviation at a bond of `(□'^{∼2})^*` is at most the largest deviation. -/
theorem bondDeviation_le_cubeDeviation {n : ℕ} {hk : n < C.k} {c : (C.s (n + 1) hk).Idx}
    {V W : GField G (C.cellNum n)} {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ deviationBonds n hk c) : bondDeviation V W b ≤ cubeDeviation n hk c V W :=
  bondDeviation_le_bondsDeviation hb

omit [CompactSpace G.carrier] in
/-- **The largest deviation is a Borel function of the two fields.** -/
theorem measurable_cubeDeviation {α : Type*} [MeasurableSpace α] {n : ℕ} {hk : n < C.k}
    {V W : α → GField G (C.cellNum n)} (hV : Measurable V) (hW : Measurable W)
    (c : (C.s (n + 1) hk).Idx) : Measurable fun x ↦ cubeDeviation n hk c (V x) (W x) :=
  measurable_bondsDeviation hV hW _

omit [CompactSpace G.carrier] in
/-- **The triangle inequality for the largest deviation** on the bonds `(□'^{∼2})^*`
(`bondsDeviation_le_add`). -/
theorem cubeDeviation_le_add {n : ℕ} {hk : n < C.k} {c : (C.s (n + 1) hk).Idx}
    (U V W : GField G (C.cellNum n)) :
    cubeDeviation n hk c U W ≤ cubeDeviation n hk c U V + cubeDeviation n hk c V W :=
  bondsDeviation_le_add _ U V W

namespace CubeTestParams

variable (P : CubeTestParams C G) (𝔱 : TransportRule G C.toScales)

/-- **The reference field `V^{(n)}_{□'} = M^n(U_{n+1,□'}(V_{n+1}))` of a cube** (Core,
`def:step-regions`(iii)): the field `evaluationField` (`eq:evaluation-field`) of the problem of
the cube `□'` of `𝗌_{n+1}`, the average of order `n` of the minimiser on `□'^{∼4}` in the axial
gauge of `𝔱` (`axialMinimiser`, `def:cube-minimiser`(ii)) for the data `cubeData` of `V_{n+1}`,
continued by the datum `V₀` of the data. -/
def cubeReferenceField (n : ℕ) (hk : n < C.k) (c : (C.s (n + 1) hk).Idx)
    (V : GField G (C.cellNum (n + 1))) : GField G (C.cellNum n) :=
  evaluationField P.hr (cubeSeq C P.eMc P.M₁ P.heMc (n + 1) hk c) (cubeSupport C (n + 1) hk c 4)
    P.hG 𝔱 P.a₀v P.a₁v n hk (cubeData C P.hr (n + 1) hk V)

/-- The reference field is `M^n` of the minimiser of the cube, continued by the datum `V₀`. -/
theorem cubeReferenceField_eq_fieldAverage (n : ℕ) (hk : n < C.k) (c : (C.s (n + 1) hk).Idx)
    (V : GField G (C.cellNum (n + 1))) :
    P.cubeReferenceField 𝔱 n hk c V = fieldAverage C.toScales P.hr n hk.le
      ((axialMinimiser P.hr (cubeSeq C P.eMc P.M₁ P.heMc (n + 1) hk c)
        (cubeSupport C (n + 1) hk c 4) P.hG 𝔱 P.a₀v P.a₁v (cubeData C P.hr (n + 1) hk V)).extend
          (cubeData C P.hr (n + 1) hk V).background) :=
  rfl

open scoped Classical in
/-- **The deviation test `f'_{□'}(V_n)` of a cube `□'` of `𝗌_{n+1}`** (Core,
`def:step-regions`(iii), `eq:deviation-test`): `∞` if the plaquette test `f_{□'}(M(V_n))` is
`∞`, and otherwise `sup_{b ∈ (□'^{∼2})^*} ‖V_n(b) V^{(n)}_{□'}(b)^{-1} - 1‖`, with the reference
field `V^{(n)}_{□'} = M^n(U_{n+1,□'}(M(V_n)))` (`cubeReferenceField`) and the operator norm. -/
def deviationTest (n : ℕ) (hk : n < C.k) (c : (C.s (n + 1) hk).Idx)
    (V : GField G (C.cellNum n)) : ℝ≥0∞ :=
  if P.test (n + 1) hk c (stepAverage C.toScales P.hr n hk V) = ⊤ then ⊤ else
    cubeDeviation n hk c V (P.cubeReferenceField 𝔱 n hk c (stepAverage C.toScales P.hr n hk V))

variable {P 𝔱}

/-- Where the plaquette test of the cube fails, so does the deviation test. -/
theorem deviationTest_of_test_eq_top {n : ℕ} {hk : n < C.k} {c : (C.s (n + 1) hk).Idx}
    {V : GField G (C.cellNum n)}
    (h : P.test (n + 1) hk c (stepAverage C.toScales P.hr n hk V) = ⊤) :
    P.deviationTest 𝔱 n hk c V = ⊤ :=
  ite_eq_left h

/-- Where the plaquette test of the cube passes, the deviation test is the largest deviation of
`V_n` from the reference field on the bonds `(□'^{∼2})^*`. -/
theorem deviationTest_of_test_ne_top {n : ℕ} {hk : n < C.k} {c : (C.s (n + 1) hk).Idx}
    {V : GField G (C.cellNum n)}
    (h : P.test (n + 1) hk c (stepAverage C.toScales P.hr n hk V) ≠ ⊤) :
    P.deviationTest 𝔱 n hk c V = (deviationBonds n hk c).sup
      (bondDeviation V (P.cubeReferenceField 𝔱 n hk c (stepAverage C.toScales P.hr n hk V))) :=
  ite_eq_right h

/-- A deviation test below a finite threshold bounds the deviation of `V_n` from the reference
field on every bond of `(□'^{∼2})^*`, and the plaquette test of the cube is finite. -/
theorem le_of_deviationTest_le {n : ℕ} {hk : n < C.k} {c : (C.s (n + 1) hk).Idx}
    {V : GField G (C.cellNum n)} {t : ℝ≥0∞} (ht : t ≠ ⊤) (h : P.deviationTest 𝔱 n hk c V ≤ t) :
    P.test (n + 1) hk c (stepAverage C.toScales P.hr n hk V) ≠ ⊤ ∧
      ∀ b ∈ deviationBonds n hk c,
        bondDeviation V (P.cubeReferenceField 𝔱 n hk c (stepAverage C.toScales P.hr n hk V)) b
          ≤ t := by
  have hne : P.test (n + 1) hk c (stepAverage C.toScales P.hr n hk V) ≠ ⊤ := fun htop ↦
    ht (top_le_iff.1 ((deviationTest_of_test_eq_top htop).symm.trans_le h))
  refine ⟨hne, fun b hb ↦ le_trans ?_ ((deviationTest_of_test_ne_top hne).symm.trans_le h)⟩
  exact Finset.le_sup hb

/-- **A bound on the deviation test through an intermediate field**: if the plaquette test of the
cube is finite, `V_n` deviates from a field `W` by at most `t` and `W` from the reference field by
at most `t'` on the bonds `(□'^{∼2})^*`, then `f'_{□'}(V_n) ≤ t + t'` (`cubeDeviation_le_add`). -/
theorem deviationTest_le_add {n : ℕ} {hk : n < C.k} {c : (C.s (n + 1) hk).Idx}
    {V W : GField G (C.cellNum n)} {t t' : ℝ≥0∞}
    (htest : P.test (n + 1) hk c (stepAverage C.toScales P.hr n hk V) ≠ ⊤)
    (hV : ∀ b ∈ deviationBonds n hk c, bondDeviation V W b ≤ t)
    (hW : ∀ b ∈ deviationBonds n hk c,
      bondDeviation W (P.cubeReferenceField 𝔱 n hk c (stepAverage C.toScales P.hr n hk V)) b ≤ t') :
    P.deviationTest 𝔱 n hk c V ≤ t + t' := by
  rw [deviationTest_of_test_ne_top htest]
  exact (cubeDeviation_le_add V W _).trans
    (add_le_add (bondsDeviation_le_iff.2 hV) (bondsDeviation_le_iff.2 hW))

/-- **The deviation test is a Borel function of the field** `V_n`, where the minimiser
`U_{n+1,□'}` of the cube is a Borel function of its data (`measurable_axialMinimiser`, under the
hypotheses of `thm:minimiser`). -/
theorem measurable_deviationTest {n : ℕ} {hk : n < C.k} {c : (C.s (n + 1) hk).Idx}
    (hU : Measurable (axialMinimiser P.hr (cubeSeq C P.eMc P.M₁ P.heMc (n + 1) hk c)
      (cubeSupport C (n + 1) hk c 4) P.hG 𝔱 P.a₀v P.a₁v)) :
    Measurable (P.deviationTest 𝔱 n hk c) := by
  have hM := measurable_stepAverage (G := G) C.toScales P.hr n hk
  have hW : Measurable fun V ↦ P.cubeReferenceField 𝔱 n hk c (stepAverage C.toScales P.hr n hk V) :=
    (measurable_evaluationField n hk hU).comp
      ((Measurable.of_eval (measurable_cubeData C P.hr (n + 1) hk)).comp hM)
  have hT : MeasurableSet {V | P.test (n + 1) hk c (stepAverage C.toScales P.hr n hk V) = ⊤} :=
    (P.measurable_test (n + 1) hk c).comp hM (measurableSet_singleton ⊤)
  unfold deviationTest
  exact Measurable.ite hT measurable_const (measurable_cubeDeviation measurable_id hW c)

end CubeTestParams

end

end WilsonLoop

end CoreLean
