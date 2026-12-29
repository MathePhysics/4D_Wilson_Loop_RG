module

public import CoreLean.WilsonLoop.Core.History
public import CoreLean.WilsonLoop.Core.StepCascade
public import CoreLean.WilsonLoop.Core.StepWeights

/-!
# The tests of the fluctuation field and the weights of a step

This file defines the functions of the fluctuation field `A` which a step of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-regions`(v), (vi), `def:step-weights`,
`def:step-operation`) inserts into its integrand, and the weight `ζ(Ω^c_{n+1})` of the cubes
outside the new region.

## The definitions of the Core

* `def:step-regions`(v): for a cube `□'` of `𝗌_{n+1}` in `Ω_{n+1}^{∼-1}`,
  `f''_{□'}(A) = sup_{b ∈ (□'^{∼2})^*} g_n ‖A(b)‖`, with the threshold `ϑ_n` and the
  characteristic functions of `{f'' < ϑ_n}` and of its complement; `def:step-weights`(ii):
  `χ^{(n)}(X)`, `χ^{(n)c}(X)` are their products over the cubes of `X`.
* `def:step-operation`: `𝟏_{Λ_{n+1}}(A')` is one if the region of `def:step-regions`(vi) formed
  with `A'` is `Λ_{n+1}`; `z^{(n)}_out` is the product of the factors of `z^{(n)}` of the bonds `c`
  with an end outside `Λ_{n+1}`, and `z^{(n)}_in` (`def:inner-integral`) that of the bonds of
  `(Λ_{n+1})^{(n+1)}_b`.  The outer bonds `𝖡^out` are `Scales.unitStarBondsOut`.
* `def:step-weights`(i): `ζ(Ω^c_{n+1})` is the sum, over the pairs `(𝖯, 𝖰)` for which
  `eq:new-omega` is `Ω_{n+1}`, of the product of the factors of
  `χ(D₁ \ 𝖯; f, ε_{n+1}) χ^c(𝖯; f, ε_{n+1}) χ(D₃ \ 𝖰; f', 2ϑ_n) χ^c(𝖰; f', 2ϑ_n)` which belong to
  cubes not contained in `Ω_{n+1}`, and of
  `z_n^{-(L⁴-1)#(𝖯¹ \ Ω_{n+1})} χ_Ax(𝖯¹ \ Ω_{n+1}, V_n) exp(-g_n^{-2} 𝐆(𝖯¹ \ Ω_{n+1}, V_n))`.

## Main definitions

* `CoreLean.WilsonLoop.Scales.fluctOnBonds`: a function on a set of bonds of the unit lattice of
  `T^{(n+1)}` (a fluctuation field on `𝖻^*(Ω_{n+1})`) read on the bonds of `T^{(n)}`, extended by
  zero (`Scales.fluctOnBonds_eq_extend`).
* `CoreLean.WilsonLoop.Scales.bondOfUnitBond`: the bond of `T^{(n)}` of a bond of such a set,
  with `Scales.fluctOnBonds_bondOfUnitBond`.
* `CoreLean.WilsonLoop.fluctMagnitude g A`: the magnitudes `g ‖A(b)‖`, in the operator norm.
* `CoreLean.WilsonLoop.fluctuationTest`: `f''_{□'}`, for the magnitudes `a b = g_n ‖A(b)‖`.
* `CoreLean.WilsonLoop.fluctPassProduct`, `fluctFailProduct`: `χ^{(n)}(X)`, `χ^{(n)c}(X)`, the
  sharp products (`sharpProduct`, `sharpFailProduct`) of the tests of the fluctuation.
* `CoreLean.WilsonLoop.CubeSystem.regionIndicator`: `𝟏_{Λ_{n+1}}`, for a region `Ω_{n+1}`.
* `CoreLean.WilsonLoop.Scales.centralFactorIn`, `Scales.centralFactorOut`: `z^{(n)}_in`,
  `z^{(n)}_out`.
* `CoreLean.WilsonLoop.HistoryTests.zetaTerm`, `HistoryTests.stepZeta`: the term of a pair
  `(𝖯, 𝖰)` and `ζ(Ω^c_{n+1})`.

## Main statements

* `CoreLean.WilsonLoop.measurable_fluctuationTest`, `measurable_fluctPassProduct`,
  `measurable_fluctFailProduct`, `CubeSystem.measurable_regionIndicator`,
  `measurable_fluctMagnitude_fluctOnBonds`, `CubeSystem.measurable_regionIndicator_fluctOnBonds`:
  the functions are Borel functions of the field.
* `CoreLean.WilsonLoop.sum_powerset_fluctPassProduct_mul_fluctFailProduct`: the decomposition of
  unity of `def:step-regions`(v); `CubeSystem.sum_regionIndicator`: `1 = Σ_Λ 𝟏_Λ`.
* `CoreLean.WilsonLoop.fluctuationTest_lt_iff_of_forall_lt_iff`, `fluctPassProduct_congr`,
  `fluctFailProduct_congr`: the tests read the magnitudes on their bonds only, and the sharp tests
  only whether they pass there.
* `CoreLean.WilsonLoop.CubeSystem.fluctPassProduct_eq_of_forall`,
  `CubeSystem.fluctFailProduct_eq_of_forall`, `CubeSystem.regionIndicator_eq_of_forall`: two
  magnitudes which agree, or are both at least the threshold, at the bonds `𝖳` of the tests give
  the same characteristic functions of the fluctuation and the same region (the proof of
  `prop:boundary-change`(iii), `lem:region-cascade`(iv)).
* `CoreLean.WilsonLoop.Scales.centralFactorIn_mul_centralFactorOut`:
  `z^{(n)} = z^{(n)}_in z^{(n)}_out`.
* `HistoryTests.zetaTerm_eq` factors each term of `ζ` into the two soft test terms off the
  region and the gauge-fixing weight.
* `CoreLean.WilsonLoop.HistoryTests.measurable_stepZeta`: `ζ` is a Borel function of
  `(V_n, V_{n+1})` where the minimisers of the cubes are Borel functions of their data.

## Implementation notes

* **The field.**  The tests read the field only through the magnitudes `a b = g_n ‖A(b)‖ ∈ [0, ∞]`
  at the bonds of `T^{(n)}`, and are defined for any such `a`.  The step's fluctuation field is a
  function on the set `𝖻^*(Ω_{n+1})` of bonds of the unit lattice of `T^{(n+1)}`; at a bond of
  `T^{(n)}` outside it, it is read as `0` (`Scales.fluctOnBonds`), the convention of the Core in the
  proof of `prop:boundary-change`(iii).  The convention is never used by the tests of the cubes of
  `Ω_{n+1}^{∼-1}`: the bonds which they read lie in `𝖻^*(Ω_{n+1})`
  (`CubeSystem.fluctTestBonds_subset_stepStarBonds`; Core, the text after `def:step-operation`).
* **The norm** of `A(b) ∈ 𝔤` is the operator norm of the matrix (`Matrix.Norms.L2Operator`), not
  the Hilbert–Schmidt norm of the Euclidean space `𝔤`.
* **Sets of cubes.**  `χ^{(n)}` and `χ^{(n)c}` are products over a `Finset` of cubes of `𝗌_{n+1}`;
  the Core's `χ^{(n)}((Ω^{∼-1}_{n+1} \ 𝖱) \ Λ_{n+1})` is the product over
  `refine (shrink 1 Ω_{n+1}) \ 𝖱 \ refine Λ_{n+1}`.
* **`ζ`.**  The numbers are those of `HistoryTests` (`κ_s`, `ε_j`, `ϑ_j`, the plaquette tests and
  the transport rule `𝔱` of the transports `V_n(y, x)`), and the coupling `g = g_n`; the radius of
  the gauge fixing is `ε_n` (`z_n = z(g_n, ε_n)`, the real number `(ε_n).toReal`).  `ζ` is a
  function of the two fields `V_n` and `V_{n+1}`: the plaquette tests read `V_{n+1}`, the
  deviation tests read `V_n` (with their reference fields formed at `M(V_n)`,
  `CubeTestParams.deviationTest`).  It is the Core's `ζ` at `V_{n+1} = M(V_n)`, the setting of
  `sec:step-regions`; off this diagonal it is not.  The cubes not contained in `Ω_{n+1}` are the
  cubes of `𝗌_{n+1}` not in `refine Ω_{n+1}`, and `𝖯¹ \ Ω_{n+1}` is `Label.gaugePointsOff`.

## References

* Core, `def:step-regions`(v), (vi), `def:step-weights`, `def:step-operation` and the text after
  it, `def:inner-integral`, `prop:boundary-change`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup

variable {N : ℕ}

/-! ### The fluctuation field on the bonds of `T^{(n)}` -/

namespace Scales

variable (S : Scales) (n : ℕ) (hn : n + 1 ≤ S.k) {E : Type*} [Zero E]

/-- **A fluctuation field read on the bonds of `T^{(n)}`**: a function `A` on a set `T` of bonds
of the unit lattice of `T^{(n+1)}` (for a step, `T = 𝖻^*(Ω_{n+1})`, `Scales.unitStarBonds`), at a
bond `b` of `T^{(n)}`: `A(b)` if `b ∈ T` and `0` otherwise, the extension by zero
(`fluctOnBonds_eq_extend`). -/
def fluctOnBonds (T : Finset (Fin 4 × Site (S.L * S.cellNum (n + 1)))) (A : T → E)
    (b : Fin 4 × Site (S.cellNum n)) : E :=
  if h : S.unitBond n hn b ∈ T then A ⟨_, h⟩ else 0

/-- The bond of `T^{(n)}` of a bond of a set `T` of bonds of the unit lattice of `T^{(n+1)}`
(`Scales.unitBond`), the inclusion of `T` in the bonds of `T^{(n)}`. -/
def bondOfUnitBond (T : Finset (Fin 4 × Site (S.L * S.cellNum (n + 1)))) (t : T) :
    Fin 4 × Site (S.cellNum n) :=
  (S.unitBond n hn).symm t

variable {S n hn} {T : Finset (Fin 4 × Site (S.L * S.cellNum (n + 1)))}

@[simp]
theorem bondOfUnitBond_mk {b : Fin 4 × Site (S.cellNum n)} (hb : S.unitBond n hn b ∈ T) :
    S.bondOfUnitBond n hn T ⟨_, hb⟩ = b :=
  (S.unitBond n hn).symm_apply_apply b

@[simp]
theorem unitBond_bondOfUnitBond (t : T) : S.unitBond n hn (S.bondOfUnitBond n hn T t) = t :=
  (S.unitBond n hn).apply_symm_apply t

theorem bondOfUnitBond_injective : Function.Injective (S.bondOfUnitBond n hn T) :=
  fun _ _ h ↦ Subtype.ext ((S.unitBond n hn).symm.injective h)

@[simp]
theorem fluctOnBonds_of_mem (A : T → E) {b : Fin 4 × Site (S.cellNum n)}
    (h : S.unitBond n hn b ∈ T) : S.fluctOnBonds n hn T A b = A ⟨_, h⟩ := by
  unfold fluctOnBonds
  split_ifs
  rfl

@[simp]
theorem fluctOnBonds_of_notMem (A : T → E) {b : Fin 4 × Site (S.cellNum n)}
    (h : S.unitBond n hn b ∉ T) : S.fluctOnBonds n hn T A b = 0 := by
  unfold fluctOnBonds
  split_ifs
  rfl

/-- **The field read at the bond of `T^{(n)}` of a bond `t` of `T`** is its value at `t`. -/
@[simp]
theorem fluctOnBonds_bondOfUnitBond (A : T → E) (t : T) :
    S.fluctOnBonds n hn T A (S.bondOfUnitBond n hn T t) = A t := by
  have h : S.unitBond n hn (S.bondOfUnitBond n hn T t) ∈ T := by
    rw [unitBond_bondOfUnitBond]
    exact t.2
  rw [fluctOnBonds_of_mem A h]
  exact congrArg A (Subtype.ext (unitBond_bondOfUnitBond t))

/-- **The field read on the bonds of `T^{(n)}` is its extension by zero** along the inclusion of
`T` in the bonds of `T^{(n)}` (`Function.extend`, `bondOfUnitBond`). -/
theorem fluctOnBonds_eq_extend (A : T → E) :
    S.fluctOnBonds n hn T A = Function.extend (fun t : T ↦ (S.unitBond n hn).symm t) A 0 := by
  change _ = Function.extend (S.bondOfUnitBond n hn T) A 0
  funext b
  by_cases h : S.unitBond n hn b ∈ T
  · rw [← bondOfUnitBond_mk h, fluctOnBonds_bondOfUnitBond,
      bondOfUnitBond_injective.extend_apply]
  · have hne : ¬∃ t : T, S.bondOfUnitBond n hn T t = b := fun ⟨t, ht⟩ ↦
      h (by rw [← ht, unitBond_bondOfUnitBond]; exact t.2)
    rw [fluctOnBonds_of_notMem A h, Function.extend_apply' _ _ _ hne, Pi.zero_apply]

/-- The value at a bond is a continuous function of the field. -/
theorem continuous_fluctOnBonds_apply [TopologicalSpace E] (b : Fin 4 × Site (S.cellNum n)) :
    Continuous fun A : T → E ↦ S.fluctOnBonds n hn T A b := by
  unfold fluctOnBonds
  split_ifs
  exacts [continuous_apply _, continuous_const]

end Scales

/-! ### The magnitudes and the tests of the fluctuation field -/

section Tests

variable {G : GaugeGroup N} {hG : G.LieInput} {β : Type*}

/-- **The magnitudes `g ‖A(b)‖` of a field `A` with values in `𝔤`** (Core,
`def:step-regions`(v), (vi)), in `[0, ∞]`, with the operator norm of the matrix `A(b)`. -/
def fluctMagnitude (g : ℝ) (A : β → LieSpace hG) (b : β) : ℝ≥0∞ :=
  ENNReal.ofReal (g * ‖LieSpace.val (A b)‖)

/-- The magnitude is a continuous function of the value of the field. -/
theorem continuous_fluctMagnitude_apply (g : ℝ) (b : β) :
    Continuous fun A : β → LieSpace hG ↦ fluctMagnitude g A b :=
  ENNReal.continuous_ofReal.comp
    (continuous_const.mul (LieSpace.continuous_val.comp (continuous_apply b)).norm)

/-- **The magnitudes of a fluctuation field of a step are Borel functions of the field.** -/
theorem measurable_fluctMagnitude_fluctOnBonds {S : Scales} {n : ℕ} {hn : n + 1 ≤ S.k}
    {T : Finset (Fin 4 × Site (S.L * S.cellNum (n + 1)))} (g : ℝ)
    (b : Fin 4 × Site (S.cellNum n)) :
    Measurable fun A : T → LieSpace hG ↦ fluctMagnitude g (S.fluctOnBonds n hn T A) b :=
  ((continuous_fluctMagnitude_apply g b).comp
    (continuous_pi fun b' ↦ Scales.continuous_fluctOnBonds_apply b')).measurable

variable {C : CubeSystem} {n : ℕ} {hk : n < C.k}

variable (hk) in
/-- **The test `f''_{□'}` of the fluctuation** (Core, `def:step-regions`(v)):
`sup_{b ∈ (□'^{∼2})^*} a b` for the magnitudes `a b = g_n ‖A(b)‖` (`fluctMagnitude`) of the
field, over the bonds `(□'^{∼2})^*` of the cube `□'` of `𝗌_{n+1}` (`deviationBonds`). -/
def fluctuationTest (a : Fin 4 × Site (C.cellNum n) → ℝ≥0∞) (c : (C.s (n + 1) hk).Idx) : ℝ≥0∞ :=
  (deviationBonds n hk c).sup a

theorem fluctuationTest_lt_iff {a : Fin 4 × Site (C.cellNum n) → ℝ≥0∞}
    {c : (C.s (n + 1) hk).Idx} {t : ℝ≥0∞} (ht : ⊥ < t) :
    fluctuationTest hk a c < t ↔ ∀ b ∈ deviationBonds n hk c, a b < t :=
  Finset.sup_lt_iff ht

/-- The test of the fluctuation is a Borel function of the point, for magnitudes which are. -/
theorem measurable_fluctuationTest {α : Type*} [MeasurableSpace α]
    {a : α → Fin 4 × Site (C.cellNum n) → ℝ≥0∞} (ha : ∀ b, Measurable fun x ↦ a x b)
    (c : (C.s (n + 1) hk).Idx) : Measurable fun x ↦ fluctuationTest hk (a x) c :=
  Finset.measurable_sup_apply fun b _ ↦ ha b

variable (hk) in
/-- **`χ^{(n)}(X)`** (Core, `def:step-weights`(ii)): the product over the cubes `□'` of `X` of the
characteristic functions of `{f''_{□'} < t}` (`sharpProduct`); the Core's threshold is
`t = ϑ_n`. -/
def fluctPassProduct (t : ℝ≥0∞) (a : Fin 4 × Site (C.cellNum n) → ℝ≥0∞)
    (X : Finset (C.s (n + 1) hk).Idx) : ℝ :=
  sharpProduct t (fluctuationTest hk a) X

variable (hk) in
/-- **`χ^{(n)c}(X)`** (Core, `def:step-weights`(ii)): the product over the cubes `□'` of `X` of the
characteristic functions of `{f''_{□'} ≥ t}` (`sharpFailProduct`). -/
def fluctFailProduct (t : ℝ≥0∞) (a : Fin 4 × Site (C.cellNum n) → ℝ≥0∞)
    (X : Finset (C.s (n + 1) hk).Idx) : ℝ :=
  sharpFailProduct t (fluctuationTest hk a) X

/-- **The decomposition of unity by the tests of the fluctuation** (Core, `def:step-regions`(v),
the proof of `thm:step-identity`): `Σ_{𝖱 ⊆ s} χ^{(n)}(s \ 𝖱) χ^{(n)c}(𝖱) = 1`, the sharp
decomposition `sum_powerset_sharpTerm`. -/
theorem sum_powerset_fluctPassProduct_mul_fluctFailProduct (t : ℝ≥0∞)
    (a : Fin 4 × Site (C.cellNum n) → ℝ≥0∞) (s : Finset (C.s (n + 1) hk).Idx) :
    ∑ R ∈ s.powerset, fluctPassProduct hk t a (s \ R) * fluctFailProduct hk t a R = 1 :=
  sum_powerset_sharpTerm t _ s

/-- `χ^{(n)}(X)` takes its values in `[0, 1]`. -/
theorem fluctPassProduct_mem_Icc (t : ℝ≥0∞) (a : Fin 4 × Site (C.cellNum n) → ℝ≥0∞)
    (X : Finset (C.s (n + 1) hk).Idx) : fluctPassProduct hk t a X ∈ Set.Icc (0 : ℝ) 1 :=
  sharpProduct_mem_Icc ..

/-- `χ^{(n)c}(X)` takes its values in `[0, 1]`. -/
theorem fluctFailProduct_mem_Icc (t : ℝ≥0∞) (a : Fin 4 × Site (C.cellNum n) → ℝ≥0∞)
    (X : Finset (C.s (n + 1) hk).Idx) : fluctFailProduct hk t a X ∈ Set.Icc (0 : ℝ) 1 :=
  sharpFailProduct_mem_Icc ..

section Congr

variable {a a' : Fin 4 × Site (C.cellNum n) → ℝ≥0∞} {t : ℝ≥0∞} {c : (C.s (n + 1) hk).Idx}
  {X : Finset (C.s (n + 1) hk).Idx}

/-- **The product of the sharp test functions depends only on which tests pass.** -/
theorem sharpProduct_congr {ι : Type*} {f f' : ι → ℝ≥0∞} {s : Finset ι}
    (h : ∀ i ∈ s, f i < t ↔ f' i < t) : sharpProduct t f s = sharpProduct t f' s :=
  prod_congr rfl fun i hi ↦ if_congr (h i hi) rfl rfl

/-- **The product of the complementary sharp test functions depends only on which tests pass.** -/
theorem sharpFailProduct_congr {ι : Type*} {f f' : ι → ℝ≥0∞} {s : Finset ι}
    (h : ∀ i ∈ s, f i < t ↔ f' i < t) : sharpFailProduct t f s = sharpFailProduct t f' s :=
  prod_congr rfl fun i hi ↦ if_congr (by simpa only [not_lt] using not_congr (h i hi)) rfl rfl

/-- **The tests agree where the magnitudes pass together**: two magnitudes which, at every bond of
`(□'^{∼2})^*`, are both below `t` or both not, pass and fail the test of `□'` together. -/
theorem fluctuationTest_lt_iff_of_forall_lt_iff
    (h : ∀ b ∈ deviationBonds n hk c, a b < t ↔ a' b < t) :
    fluctuationTest hk a c < t ↔ fluctuationTest hk a' c < t := by
  rcases eq_or_ne t ⊥ with rfl | ht
  · simp
  · rw [fluctuationTest_lt_iff (bot_lt_iff_ne_bot.2 ht),
      fluctuationTest_lt_iff (bot_lt_iff_ne_bot.2 ht)]
    exact forall₂_congr h

/-- **The test `f''_{□'}` reads the magnitudes at the bonds of `(□'^{∼2})^*` only.** -/
theorem fluctuationTest_congr (h : ∀ b ∈ deviationBonds n hk c, a b = a' b) :
    fluctuationTest hk a c = fluctuationTest hk a' c :=
  sup_congr rfl h

/-- **`χ^{(n)}(X)` depends only on which bonds of the tests of `X` pass.** -/
theorem fluctPassProduct_congr (h : ∀ c ∈ X, ∀ b ∈ deviationBonds n hk c, a b < t ↔ a' b < t) :
    fluctPassProduct hk t a X = fluctPassProduct hk t a' X :=
  sharpProduct_congr fun c hc ↦ fluctuationTest_lt_iff_of_forall_lt_iff (h c hc)

/-- **`χ^{(n)c}(X)` depends only on which bonds of the tests of `X` pass.** -/
theorem fluctFailProduct_congr (h : ∀ c ∈ X, ∀ b ∈ deviationBonds n hk c, a b < t ↔ a' b < t) :
    fluctFailProduct hk t a X = fluctFailProduct hk t a' X :=
  sharpFailProduct_congr fun c hc ↦ fluctuationTest_lt_iff_of_forall_lt_iff (h c hc)

end Congr

variable {α : Type*} [MeasurableSpace α] {a : α → Fin 4 × Site (C.cellNum n) → ℝ≥0∞}

/-- `χ^{(n)}(X)` is a Borel function of the point, for magnitudes which are. -/
theorem measurable_fluctPassProduct (ha : ∀ b, Measurable fun x ↦ a x b) (t : ℝ≥0∞)
    (X : Finset (C.s (n + 1) hk).Idx) : Measurable fun x ↦ fluctPassProduct hk t (a x) X :=
  measurable_sharpProduct (f := fun c x ↦ fluctuationTest hk (a x) c)
    (fun c ↦ measurable_fluctuationTest ha c) t X

/-- `χ^{(n)c}(X)` is a Borel function of the point, for magnitudes which are. -/
theorem measurable_fluctFailProduct (ha : ∀ b, Measurable fun x ↦ a x b) (t : ℝ≥0∞)
    (X : Finset (C.s (n + 1) hk).Idx) : Measurable fun x ↦ fluctFailProduct hk t (a x) X :=
  measurable_sharpFailProduct (f := fun c x ↦ fluctuationTest hk (a x) c)
    (fun c ↦ measurable_fluctuationTest ha c) t X

end Tests

/-! ### The indicator of the region `Λ_{n+1}` -/

namespace CubeSystem

variable (C : CubeSystem) {ord : ℕ} (hk : ord < C.k) (Ω : Finset (C.r (ord + 1) hk).Idx)
  (R : Finset (C.s (ord + 1) hk).Idx)

/-- **`𝟏_{Λ}`** (Core, `def:step-operation`): for the region `Ω = Ω_{n+1}` and `𝖱`, one if the
region `Λ_{n+1}` of `def:step-regions`(vi) formed with the magnitudes `a b = g_n ‖A(b)‖` of the
field, at the threshold `t = ϑ_n / K_m` of the second test, is `Λ`, and zero otherwise. -/
def regionIndicator (t : ℝ≥0∞) (Λ : Finset (C.r (ord + 1) hk).Idx)
    (a : Fin 4 × Site (C.cellNum ord) → ℝ≥0∞) : ℝ :=
  if C.cascadeRegion hk Ω R (failingBonds a t) = Λ then 1 else 0

/-- **`1 = Σ_Λ 𝟏_Λ`** (Core, after `def:step-operation`), the sum over the unions of cubes of
`𝗋_{n+1}`. -/
theorem sum_regionIndicator (t : ℝ≥0∞) (a : Fin 4 × Site (C.cellNum ord) → ℝ≥0∞) :
    ∑ Λ : Finset (C.r (ord + 1) hk).Idx, C.regionIndicator hk Ω R t Λ a = 1 := by
  simp [regionIndicator]

variable {C hk}

/-- `𝟏_Λ` is a Borel function of the point, for magnitudes which are (`lem:region-cascade`(iii)). -/
theorem measurable_regionIndicator {α : Type*} [MeasurableSpace α]
    {a : α → Fin 4 × Site (C.cellNum ord) → ℝ≥0∞} (ha : ∀ b, Measurable fun x ↦ a x b)
    (t : ℝ≥0∞) (Λ : Finset (C.r (ord + 1) hk).Idx) :
    Measurable fun x ↦ C.regionIndicator hk Ω R t Λ (a x) :=
  Measurable.ite (measurableSet_cascadeRegion_eq ha t Λ) measurable_const measurable_const

/-- **`𝟏_Λ` is a Borel function of the fluctuation field** `A` on a set `T` of bonds of the unit
lattice (for a step, `T = 𝖻^*(Ω_{n+1})`), through its magnitudes `g ‖A(b)‖`. -/
theorem measurable_regionIndicator_fluctOnBonds {G : GaugeGroup N} {hG : G.LieInput}
    {T : Finset (Fin 4 × Site (C.L * C.cellNum (ord + 1)))} (g : ℝ) (t : ℝ≥0∞)
    (Λ : Finset (C.r (ord + 1) hk).Idx) :
    Measurable fun A : T → LieSpace hG ↦
      C.regionIndicator hk Ω R t Λ (fluctMagnitude g (C.fluctOnBonds ord hk T A)) :=
  measurable_regionIndicator Ω R (fun b ↦ measurable_fluctMagnitude_fluctOnBonds g b) t Λ

end CubeSystem

/-! ### Fields which pass and fail the tests together -/

namespace CubeSystem

variable {C : CubeSystem} {ord : ℕ} {hk : ord < C.k} {Ω : Finset (C.r (ord + 1) hk).Idx}
  {a a' : Fin 4 × Site (C.cellNum ord) → ℝ≥0∞} {t : ℝ≥0∞}

/-- **Two fields whose magnitudes agree, or both fail, at the bonds of a test of the fluctuation
pass and fail the test together** (Core, the proof of `prop:boundary-change`(iii)). -/
theorem fluctuationTest_lt_iff_of_forall {c : (C.s (ord + 1) hk).Idx}
    (h : ∀ b ∈ deviationBonds ord hk c, a b = a' b ∨ t ≤ a b ∧ t ≤ a' b) :
    fluctuationTest hk a c < t ↔ fluctuationTest hk a' c < t :=
  fluctuationTest_lt_iff_of_forall_lt_iff fun b hb ↦ (h b hb).elim (fun e ↦ e ▸ Iff.rfl)
    fun ⟨h₁, h₂⟩ ↦ iff_of_false (not_lt.2 h₁) (not_lt.2 h₂)

/-- **`χ^{(n)}(X)` is the same for two fields whose magnitudes agree, or both fail, at the bonds
`𝖳` of the tests of the fluctuation**, for a set `X` of cubes of `Ω^{∼-1}_{n+1}` (Core, the proof
of `prop:boundary-change`(iii)). -/
theorem fluctPassProduct_eq_of_forall {X : Finset (C.s (ord + 1) hk).Idx}
    (hX : X ⊆ refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) (shrink 1 Ω))
    (h : ∀ b ∈ C.fluctTestBonds hk Ω, a b = a' b ∨ t ≤ a b ∧ t ≤ a' b) :
    fluctPassProduct hk t a X = fluctPassProduct hk t a' X :=
  sharpProduct_congr fun _ hc ↦ fluctuationTest_lt_iff_of_forall fun b hb ↦
    h b (deviationBonds_subset_fluctTestBonds (hX hc) hb)

/-- **`χ^{(n)c}(X)` is the same for two fields whose magnitudes agree, or both fail, at the bonds
`𝖳` of the tests of the fluctuation**, for a set `X` of cubes of `Ω^{∼-1}_{n+1}`. -/
theorem fluctFailProduct_eq_of_forall {X : Finset (C.s (ord + 1) hk).Idx}
    (hX : X ⊆ refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) (shrink 1 Ω))
    (h : ∀ b ∈ C.fluctTestBonds hk Ω, a b = a' b ∨ t ≤ a b ∧ t ≤ a' b) :
    fluctFailProduct hk t a X = fluctFailProduct hk t a' X :=
  sharpFailProduct_congr fun _ hc ↦ fluctuationTest_lt_iff_of_forall fun b hb ↦
    h b (deviationBonds_subset_fluctTestBonds (hX hc) hb)

/-- **`𝟏_Λ` is the same for two fields whose magnitudes agree, or both fail, at the bonds `𝖳` of
the tests of the fluctuation** (`lem:region-cascade`(iv)). -/
theorem regionIndicator_eq_of_forall (R : Finset (C.s (ord + 1) hk).Idx)
    (Λ : Finset (C.r (ord + 1) hk).Idx)
    (h : ∀ b ∈ C.fluctTestBonds hk Ω, a b = a' b ∨ t ≤ a b ∧ t ≤ a' b) :
    C.regionIndicator hk Ω R t Λ a = C.regionIndicator hk Ω R t Λ a' := by
  rw [regionIndicator, regionIndicator, cascadeRegion_failingBonds_eq_of_forall_fluctTestBonds h]

end CubeSystem

/-! ### The factors of the central bonds -/

namespace Scales

variable {S : Scales} {n : ℕ} {hn : n + 1 ≤ S.k}

variable {G : GaugeGroup N} (hG : G.LieInput) (r : ℝ) [NeZero (S.L * S.cellNum (n + 1))]

variable (n hn) in
/-- **`z^{(n)}_in`** (Core, `def:inner-integral`): the product of the factors `|det(L q_c)|⁻¹` of
`z^{(n)}` (`centralFactor`) of the bonds `c` of `𝖼(Ω_{n+1})` with both ends in `Λ_{n+1}`. -/
def centralFactorIn (V : Config N (S.L * S.cellNum (n + 1))) (Ω Λ : Finset (Site S.size)) : ℝ :=
  centralFactor hG r S.L V (S.bondsMeeting (n + 1) hn Ω ∩ S.bondsWithin (n + 1) hn Λ)

variable (n hn) in
/-- **`z^{(n)}_out`** (Core, `def:step-operation`): the product of the factors of `z^{(n)}` of the
bonds `c` of `𝖼(Ω_{n+1})` with an end outside `Λ_{n+1}`. -/
def centralFactorOut (V : Config N (S.L * S.cellNum (n + 1))) (Ω Λ : Finset (Site S.size)) : ℝ :=
  centralFactor hG r S.L V (S.bondsMeeting (n + 1) hn Ω \ S.bondsWithin (n + 1) hn Λ)

/-- **`z^{(n)} = z^{(n)}_in z^{(n)}_out`.** -/
theorem centralFactorIn_mul_centralFactorOut (V : Config N (S.L * S.cellNum (n + 1)))
    (Ω Λ : Finset (Site S.size)) :
    S.centralFactorIn n hn hG r V Ω Λ * S.centralFactorOut n hn hG r V Ω Λ =
      centralFactor hG r S.L V (S.bondsMeeting (n + 1) hn Ω) :=
  prod_inter_mul_prod_sdiff _ _ _

end Scales

/-! ### The weight `ζ(Ω^c_{n+1})` -/

namespace HistoryTests

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] (H : HistoryTests C G)
  {n : ℕ} (ℓ : Label C n) (hk : n < C.k) (g : ℝ) (Ω : Finset (C.r (n + 1) hk).Idx)

/-- **The term of a pair `(𝖯, 𝖰)` in `ζ(Ω^c_{n+1})`** (Core, `def:step-weights`(i)): the factors
of `χ(D₁ \ 𝖯; f, ε_{n+1}) χ^c(𝖯; f, ε_{n+1})` and of `χ(D₃ \ 𝖰; f', 2ϑ_n) χ^c(𝖰; f', 2ϑ_n)` which
belong to cubes of `𝗌_{n+1}` not contained in `Ω_{n+1}`, the plaquette tests `f` at `V_{n+1}` and
the deviation tests `f'` at `V_n`, times
`z_n^{-(L⁴-1)#(𝖯¹ \ Ω_{n+1})} χ_Ax(𝖯¹ \ Ω_{n+1}, V_n) exp(-g_n^{-2} 𝐆(𝖯¹ \ Ω_{n+1}, V_n))` with
`z_n = z(g_n, ε_n)`.

It is meant at `V_{n+1} = M(V_n)`, the setting of `sec:step-regions`, where the reference fields
of the deviation tests are formed at `V_{n+1}`; off this diagonal it is not the Core's term.  The
radius of the gauge fixing is the real number `(ε_n).toReal`, so `ε_n = ⊤` gives the radius `0`;
the coupling enters through `g²`, so that its sign does not matter. -/
def zetaTerm (P Q : Finset (C.s (n + 1) hk).Idx) (V : GField G (C.cellNum n))
    (W : GField G (C.cellNum (n + 1))) : ℝ :=
  let rf := refine (C.s (n + 1) hk) (C.r (n + 1) hk)
  softTerm H.κs (H.ε (n + 1)) (fun c ↦ H.cubeTest.test (n + 1) hk c W)
      (rf (ℓ.D₁ hk) \ rf Ω) (P \ rf Ω) *
    softTerm H.κs (2 * H.ϑ n) (fun c ↦ H.deviation n hk c V) (rf (ℓ.D₃ hk P) \ rf Ω)
      (Q \ rf Ω) *
    (gaugeNormalisation G g (H.ε n).toReal ^
      ((C.L ^ 4 - 1) * #(ℓ.gaugePointsOff hk P Ω)))⁻¹ *
    H.𝔱.axialCutoff n hk (H.ε n).toReal (ℓ.gaugePointsOff hk P Ω) V *
    Real.exp (-(1 / g ^ 2) * H.𝔱.gaugeFixingFunction n hk (ℓ.gaugePointsOff hk P Ω) V)

/-- **The term of a pair in `ζ(Ω^c_{n+1})`** (`zetaTerm`, `def:step-weights`(i)) as the product of
the terms of the two decompositions off `Ω` and of the gauge-fixing weight of `𝖯¹ \ Ω`. -/
theorem zetaTerm_eq (P Q : Finset (C.s (n + 1) hk).Idx)
    (V : GField G (C.cellNum n)) (W : GField G (C.cellNum (n + 1))) :
    H.zetaTerm ℓ hk g Ω P Q V W =
      softTerm H.κs (H.ε (n + 1)) (fun c ↦ H.cubeTest.test (n + 1) hk c W)
          (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk) \
            refine (C.s (n + 1) hk) (C.r (n + 1) hk) Ω)
          (P \ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Ω) *
        softTerm H.κs (2 * H.ϑ n) (fun c ↦ H.deviation n hk c V)
          (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P) \
            refine (C.s (n + 1) hk) (C.r (n + 1) hk) Ω)
          (Q \ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Ω) *
        H.𝔱.gaugeFixingWeight n hk g (H.ε n).toReal (ℓ.gaugePointsOff hk P Ω) V := by
  simp only [zetaTerm, TransportRule.gaugeFixingWeight, mul_assoc]

/-- **The weight `ζ(Ω^c_{n+1})` of a step** (Core, `def:step-weights`(i)): the sum of the terms
`zetaTerm` over the pairs `(𝖯, 𝖰)`, `𝖯` a union of cubes of `𝗌_{n+1}` in `D₁` and `𝖰` one in
`D₃`, for which `eq:new-omega` is `Ω_{n+1}`.  It is meant at `V_{n+1} = M(V_n)` (see
`zetaTerm`). -/
def stepZeta (V : GField G (C.cellNum n)) (W : GField G (C.cellNum (n + 1))) : ℝ :=
  ∑ P ∈ (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk)).powerset,
    ∑ Q ∈ (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P)).powerset.filter
      (fun Q ↦ ℓ.newΩ hk P Q = Ω), H.zetaTerm ℓ hk g Ω P Q V W

/-- The term of a pair in `ζ(Ω^c_{n+1})` is nonnegative. -/
theorem zetaTerm_nonneg (P Q : Finset (C.s (n + 1) hk).Idx) (V : GField G (C.cellNum n))
    (W : GField G (C.cellNum (n + 1))) : 0 ≤ H.zetaTerm ℓ hk g Ω P Q V W :=
  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (softTerm_nonneg ..) (softTerm_nonneg ..))
    (inv_nonneg.2 (pow_nonneg (gaugeNormalisation_nonneg G g _) _)))
    (H.𝔱.axialCutoff_nonneg ..)) (Real.exp_pos _).le

/-- **`ζ(Ω^c_{n+1}) ≥ 0`.** -/
theorem stepZeta_nonneg (V : GField G (C.cellNum n)) (W : GField G (C.cellNum (n + 1))) :
    0 ≤ H.stepZeta ℓ hk g Ω V W :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ H.zetaTerm_nonneg ℓ hk g Ω _ _ V W

variable {ℓ hk g Ω} in
/-- `ζ(Ω^c_{n+1})` vanishes at the sets which are not regions of the step: its sum is empty. -/
theorem stepZeta_of_notMem_newRegions (hΩ : Ω ∉ ℓ.newRegions hk) (V : GField G (C.cellNum n))
    (W : GField G (C.cellNum (n + 1))) : H.stepZeta ℓ hk g Ω V W = 0 := by
  refine Finset.sum_eq_zero fun P hP ↦ ?_
  rw [Finset.filter_false_of_mem fun Q hQ hPQ ↦
    hΩ (Label.mem_newRegions.2 ⟨P, mem_powerset.1 hP, Q, mem_powerset.1 hQ, hPQ⟩), sum_empty]

/-- **`ζ(Ω^c_{n+1})` is a Borel function of `(V_n, V_{n+1})`**, where the minimisers of the
cubes of the deviation tests are Borel functions of their data (`measurable_axialMinimiser`). -/
theorem measurable_stepZeta
    (hU : ∀ c : (C.s (n + 1) hk).Idx, Measurable (axialMinimiser H.cubeTest.hr
      (cubeSeq C H.cubeTest.eMc H.cubeTest.M₁ H.cubeTest.heMc (n + 1) hk c)
      (cubeSupport C (n + 1) hk c 4) H.cubeTest.hG H.𝔱 H.cubeTest.a₀v H.cubeTest.a₁v)) :
    Measurable fun p : GField G (C.cellNum n) × GField G (C.cellNum (n + 1)) ↦
      H.stepZeta ℓ hk g Ω p.1 p.2 := by
  have hf : ∀ c, Measurable fun p : GField G (C.cellNum n) × GField G (C.cellNum (n + 1)) ↦
      H.cubeTest.test (n + 1) hk c p.2 := fun c ↦
    (H.cubeTest.measurable_test (n + 1) hk c).comp measurable_snd
  have hf' : ∀ c, Measurable fun p : GField G (C.cellNum n) × GField G (C.cellNum (n + 1)) ↦
      H.deviation n hk c p.1 := fun c ↦
    (CubeTestParams.measurable_deviationTest (hU c)).comp measurable_fst
  refine Finset.measurable_sum _ fun P _ ↦ Finset.measurable_sum _ fun Q _ ↦ ?_
  refine ((((measurable_softTerm (fun c ↦ hf c) _ _).mul
    (measurable_softTerm (fun c ↦ hf' c) _ _)).mul measurable_const).mul
    ((H.𝔱.measurable_axialCutoff n hk _ _).comp measurable_fst)).mul ?_
  exact Real.measurable_exp.comp (measurable_const.mul
    ((H.𝔱.measurable_gaugeFixingFunction n hk _).comp measurable_fst))

end HistoryTests

end WilsonLoop

end CoreLean

end
