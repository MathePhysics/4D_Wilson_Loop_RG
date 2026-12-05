import CoreLean.WilsonLoop.Core.StepBackground
import CoreLean.WilsonLoop.Core.StepSetting

/-!
# The deviation test of a step

This file defines the function `f'_{□'}(V_n)` of the test (iii) of the step `n + 1`, Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) `def:step-regions`(iii), `eq:deviation-test`
(l.12822-12826): the largest deviation of the field `V_n` of `T^{(n)}` from the reference field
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
* `CoreLean.WilsonLoop.bondDeviation`: `‖V(b) W(b)⁻¹ - 1‖`.
* `CoreLean.WilsonLoop.deviationBonds`: the bonds `(□'^{∼2})^* = 𝖻^*(□'^{∼2})` of `T^{(n)}`.
* `CoreLean.WilsonLoop.CubeTestParams.deviationTest`: `f'_{□'}(V_n)` in `[0, ∞]`.

## Main statements

* `CoreLean.WilsonLoop.image_fineBond_deviationBonds`: the records of the bonds `(□'^{∼2})^*`
  are `Scales.starBonds (n + 1)` of `□'^{∼2}`.
* `CoreLean.WilsonLoop.CubeTestParams.le_of_deviationTest_le`: a finite bound on the test bounds
  the deviation on every bond of `(□'^{∼2})^*`.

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
    (deviationBonds n hk c).sup
      (bondDeviation V (P.cubeReferenceField 𝔱 n hk c (stepAverage C.toScales P.hr n hk V)))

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

end CubeTestParams

end

end WilsonLoop

end CoreLean
