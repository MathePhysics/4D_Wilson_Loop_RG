module

public import CoreLean.WilsonLoop.Core.OperationFactors
public import CoreLean.WilsonLoop.Core.OuterVariables
public import CoreLean.WilsonLoop.Core.TermConstruction
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.MeasurableOrConst

/-!
# The factors of the operation on the fields of a term, and the terms `τ_{t,𝒳}`

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`)
forms, for every term `τ_t` of a density and every small and old component `X` of its label, the
products `Π^Θ_X`, `P_X` and `Π_X` of `eq:operation-factors` "with the fields of the label of each
term", and for every set `𝒳` of small and old components the measure `τ_{t,𝒳}`, "the density of
`τ_t` times the factor `Π^Θ_X` for every `X ∈ 𝒳` and the factor `1 - P_X` for every small and old
component `X ∉ 𝒳`" (`def:r-operation`(ii)).  The products are functions of the data of the label
and of the outer variables of its steps (`Label.IsSmallOld.operationProduct`,
`Core/OperationFactors.lean`); this file reads them at the fields of a term, through the data
`CoreTerm.data` and the outer variables `CoreTerm.outerVariables` of its state, and defines the
terms `τ_{t,𝒳}` (`CoreTerm.rDecompositionTerm`).

## Main definitions

* `CoreLean.WilsonLoop.CoreTerm.labelFunction`: a function of the data and the outer variables,
  read at the fields of a term, as a measurable function.
* `CoreTerm.operationFactor`: the product `χ^{(0)}_X ∏_{m<N} φ_m F_m · φ_Λ` of a small and old
  component, for a family `F` of functions of the stages, on the fields of a term; `0` at the
  other sets of cubes.  Its instances `CoreTerm.operationGaugeFactor`,
  `CoreTerm.operationAverageFactor`, `CoreTerm.operationTestFactor` are `Π^Θ_X`, `P_X` and `Π_X`.
* `CoreTerm.smallOldComponents`: the small and old components of the label of a term.
* `CoreTerm.rDecompositionWeight`: `∏_{X ∈ 𝒳} Π^Θ_X ∏_{X ∈ S \ 𝒳} (1 - P_X)`, for the set `S` of
  the components which the operation may treat.
* `CoreTerm.rDecompositionTerm`: the term `τ_{t,𝒳}` (`def:r-operation`(ii)).

## Main statements

* `CoreTerm.operationGaugeFactor_eq`, `.operationAverageFactor_eq`, `.operationTestFactor_eq`:
  the factors are the products of the operation at the data and the outer variables of the term,
  under the hypotheses `Label.IsBoxMeasurable`.
* `CoreTerm.operationAverageFactor_mem_Icc`, `.operationTestFactor_mem_Icc`,
  `.operationGaugeFactor_nonneg`: `P_X, Π_X ∈ [0, 1]` and `Π^Θ_X ≥ 0` (`lem:r-decomposition`).
* `CoreTerm.operationGaugeFactor_le`, `.bddAbove_range_rDecompositionWeight`,
  `.integrable_integrand_rDecompositionTerm`: `Π^Θ_X` is bounded, hence so is the factor of
  `τ_{t,𝒳}`, whose density is integrable if that of `τ_t` is.
* `CoreTerm.operationGaugeFactor_eq_mul`,
  `.operationTestFactor_ne_zero_of_operationGaugeFactor_ne_zero`,
  `.operationTestFactor_ne_zero_of_integrand_rDecompositionTerm_ne_zero`:
  `Π^Θ_X = Π_X ∏ 𝗀_{h+m}`, so that `Π_X ≠ 0` for `X ∈ 𝒳` where the density of `τ_{t,𝒳}` does
  not vanish.
* `CoreTerm.labelFunction_apply_eq_of_comp`: the invariances of the factors on the fields need no
  measurability.
* `CoreTerm.isPositive_rDecompositionTerm`: `τ_{t,𝒳}` is positive for a positive `τ_t`
  (`lem:r-integrals`, the positivity of the factors).
* `CoreTerm.sum_rDecompositionWeight`: the factors of the `τ_{t,𝒳}` sum to
  `∏_X (Π^Θ_X + (1 - P_X))`, the product which the proof of `lem:r-decomposition` expands into the
  sum over `𝒳` (`CoreTerm.sum_complexIntegral_rDecompositionTerm`, `Core/RDecomposition.lean`).

## Implementation notes

* **Measurable by definition.**  The factors are Borel functions of the fields under the hypotheses
  `Label.IsBoxMeasurable` of the factor of the box (`measurable_operationProduct`).  The term
  `τ_{t,𝒳}` needs a measurable density, so the factors on the fields of a term are made measurable
  by `measurableOrConst` (`CoreTerm.labelFunction`): they are the products of the operation
  wherever these are measurable functions of the fields, in particular under `IsBoxMeasurable`,
  and the constant `0` otherwise.  The definitions are then total and take no hypothesis, and the
  identification with the products carries `IsBoxMeasurable` (ledger debt #629), as
  `MeasureTheory.integral` is
  defined for every function and computed for the integrable ones.  The Core's functions are Borel
  functions of the fields (its measures `τ_{t,𝒳}` have them as densities), so the Core assumes
  this implicitly.  The zero convention of `def:r-operation`(i) ("each function being defined to be
  zero where a field or a configuration which enters it is not defined") is that of the products
  themselves (`boxFactor_of_not_isBoxDefinedAt`, the stage tests), unchanged here.
* **The isometry `r` is a parameter**, one signed permutation `r X` of the axes for every small
  and old component (ledger #626): `ν_X` is the mean of the `ν^r_X` over the isometries, so that
  `𝐑_X` does not depend on `r`, which enters `τ_{t,𝒳}` only through `φ_Λ` in `Π^Θ_X` and `P_X`.
  Every statement holds for every `r`.  So is the number `s` of the critical set of `U^r_0`.
* **The coordinates of the stages.**  `def:r-operation`(ii) writes the field of the label in a
  component of `𝒳` in the coordinates of the stages (`lem:stage-coordinates`).  `τ_{t,𝒳}` keeps
  the coordinates of `τ_t`: the change of variables does not change the measure on the fields
  `V_n` and is deferred to `lem:stage-coordinates` and the chain.
* **Other sets of cubes.**  The factors are defined for every set `X` of cubes of `π_n`, as `0`
  when `X` is not small and old; the products over `𝒳` and over the small and old components
  outside `𝒳` read them at small and old components only.

## References

* Core, `def:r-operation`(i), (ii), `eq:operation-factors`, `def:preparatory-tests`,
  `eq:stage-factors`, `lem:r-decomposition` and its proof, `lem:r-integrals`,
  `lem:stage-coordinates`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ComplexOrder

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace CoreTerm

variable {C : CubeSystem} {G : GaugeGroup N} {n : ℕ} (t : CoreTerm C G n)

/-! ### Functions of the data and the outer variables on the fields of a term -/

section LabelFunction

variable (f : Data G C.toScales → ((j : ℕ) → Form1 N (C.cellNum j)) → ℝ)

/-- **A function of the data and the outer variables, on the fields of a term**: the function
`x ↦ f (V, A')` at the data `V` of the label and the outer variables `A'` of the steps at the
field `x`, if this is a measurable function of the field, and `0` otherwise (`measurableOrConst`).
It is that function where `f` is a Borel function (`labelFunction_of_measurable`); for the products
of the operation, under `Label.IsBoxMeasurable` (ledger debt #629).  Its invariances need no
measurability (`labelFunction_apply_eq_of_comp`). -/
def labelFunction : t.Field → ℝ :=
  measurableOrConst (fun x ↦ f (t.data x) (t.outerVariables x)) 0

/-- A function of the data and the outer variables is a measurable function of the fields. -/
@[fun_prop]
theorem measurable_labelFunction : Measurable (t.labelFunction f) :=
  measurable_measurableOrConst _ _

variable {f}

/-- **For a Borel function `f`, the function on the fields is `f` at the data and the outer
variables.** -/
theorem labelFunction_of_measurable
    (hf : Measurable fun p : Data G C.toScales × ((j : ℕ) → Form1 N (C.cellNum j)) ↦ f p.1 p.2)
    (x : t.Field) : t.labelFunction f x = f (t.data x) (t.outerVariables x) := by
  rw [labelFunction, measurableOrConst_of_measurable
    (f := fun x ↦ f (t.data x) (t.outerVariables x))
    (hf.comp (t.measurable_data.prodMk t.measurable_outerVariables))]

/-- **The function on the fields of a function with values in a set `S ∋ 0` has values in
`S`.** -/
theorem labelFunction_mem {S : Set ℝ} (hf : ∀ V A, f V A ∈ S) (h0 : (0 : ℝ) ∈ S) (x : t.Field) :
    t.labelFunction f x ∈ S :=
  measurableOrConst_mem (fun _ ↦ hf _ _) h0 x

/-- The function on the fields of a function with values in `[0, 1]` has values in `[0, 1]`. -/
theorem labelFunction_mem_Icc (hf : ∀ V A, f V A ∈ Set.Icc (0 : ℝ) 1) (x : t.Field) :
    t.labelFunction f x ∈ Set.Icc (0 : ℝ) 1 :=
  t.labelFunction_mem hf unitInterval.zero_mem x

/-- The function on the fields of a nonnegative function is nonnegative. -/
theorem labelFunction_nonneg (hf : ∀ V A, 0 ≤ f V A) (x : t.Field) : 0 ≤ t.labelFunction f x :=
  t.labelFunction_mem (S := Set.Ici 0) hf (Set.mem_Ici.2 le_rfl) x

/-- **The function on the fields is invariant under a map `φ` of the fields which leaves `f` at the
data and the outer variables invariant**, with no measurability hypothesis (the invariances of
`lem:r-decomposition` under the groups `𝒢_j`). -/
theorem labelFunction_apply_eq_of_comp {φ : t.Field → t.Field}
    (h : ∀ x, f (t.data (φ x)) (t.outerVariables (φ x)) = f (t.data x) (t.outerVariables x))
    (x : t.Field) : t.labelFunction f (φ x) = t.labelFunction f x :=
  measurableOrConst_apply_eq_of_comp h x

end LabelFunction

/-! ### The products of the operation on the fields of a term -/

variable [CompactSpace G.carrier] (P : ROperationParams) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

section Factor

variable (F : (X : Finset (C.pi n t.label.ord_le).Idx) → t.label.IsSmallOld P.toOperationParams X →
  (m : ℕ) → P.oldOrder n + m < n → Data G C.toScales → Form1 N (C.cellNum (P.oldOrder n + m)) → ℝ)

open Classical in
/-- **The product of the operation of a set `X` of cubes on the fields of a term** (Core,
`def:r-operation`(i), `eq:operation-factors`): for a small and old component `X` of the label, the
product `χ^{(0)}_X ∏_{m<N} φ_m F_m · φ_Λ` (`Label.IsSmallOld.operationProduct`) with the family
`F X` of functions of the stages, the isometry `R` and the number `s` of the critical set, at the
data and the outer variables of the term (`labelFunction`; the identification with the product
carries `IsBoxMeasurable`, ledger debt #629); `0` if `X` is not small and old. -/
def operationFactor (X : Finset (C.pi n t.label.ord_le).Idx) (R : SignedPerm (Fin 4)) (s : ℝ) :
    t.Field → ℝ :=
  if hX : t.label.IsSmallOld P.toOperationParams X then
    t.labelFunction (hX.operationProduct hL 𝔫 (F X hX) R s)
  else 0

variable {X : Finset (C.pi n t.label.ord_le).Idx} {R : SignedPerm (Fin 4)} {s : ℝ}

/-- At a small and old component the factor is the product read on the term. -/
theorem operationFactor_of_isSmallOld (hX : t.label.IsSmallOld P.toOperationParams X) :
    t.operationFactor P hL 𝔫 F X R s = t.labelFunction (hX.operationProduct hL 𝔫 (F X hX) R s) := by
  simp [operationFactor, hX]

/-- At a set of cubes which is not small and old the factor is `0`. -/
theorem operationFactor_of_not_isSmallOld (hX : ¬t.label.IsSmallOld P.toOperationParams X) :
    t.operationFactor P hL 𝔫 F X R s = 0 := by
  simp [operationFactor, hX]

/-- The product of the operation is a measurable function of the fields. -/
@[fun_prop]
theorem measurable_operationFactor : Measurable (t.operationFactor P hL 𝔫 F X R s) := by
  unfold operationFactor
  split_ifs
  exacts [t.measurable_labelFunction _, measurable_const]

/-- **The product of the operation on the fields is the product at the data and the outer
variables of the term**, for Borel functions of the stages, under the hypotheses `IsBoxMeasurable`
of the factor of the box. -/
theorem operationFactor_eq (hX : t.label.IsSmallOld P.toOperationParams X)
    (hF : ∀ m hm, Measurable fun p : Data G C.toScales ×
      Form1 N (C.cellNum (P.oldOrder n + m)) ↦ F X hX m hm p.1 p.2)
    (H : t.label.IsBoxMeasurable P X 𝔫 R s) (x : t.Field) :
    t.operationFactor P hL 𝔫 F X R s x =
      hX.operationProduct hL 𝔫 (F X hX) R s (t.data x) (t.outerVariables x) := by
  rw [t.operationFactor_of_isSmallOld P hL 𝔫 F hX,
    t.labelFunction_of_measurable (hX.measurable_operationProduct hL 𝔫 hF H)]

/-- The product of the operation with functions of the stages in `[0, 1]` is in `[0, 1]`. -/
theorem operationFactor_mem_Icc (hF : ∀ hX m hm W A, F X hX m hm W A ∈ Set.Icc (0 : ℝ) 1)
    (x : t.Field) : t.operationFactor P hL 𝔫 F X R s x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold operationFactor
  split_ifs with hX
  exacts [t.labelFunction_mem_Icc (fun V A ↦ hX.operationProduct_mem_Icc hL 𝔫 (hF hX) R s V A)
    x, unitInterval.zero_mem]

/-- The product of the operation with nonnegative functions of the stages is nonnegative. -/
theorem operationFactor_nonneg (hF : ∀ hX m hm W A, 0 ≤ F X hX m hm W A) (x : t.Field) :
    0 ≤ t.operationFactor P hL 𝔫 F X R s x := by
  unfold operationFactor
  split_ifs with hX
  exacts [t.labelFunction_nonneg (fun V A ↦ hX.operationProduct_nonneg hL 𝔫 (hF hX) R s V A) x,
    le_rfl]

end Factor

section Instances

/-- **`Π^Θ_X` on the fields of a term** (Core, `def:r-operation`(i), `eq:operation-factors`):
`χ^{(0)}_X ∏_{m<N} φ_m 𝗀_{h+m} ψ_{h+m} · φ_Λ` at the data and the outer variables of the term, for
a small and old component `X` of its label (`operationFactor`). -/
def operationGaugeFactor (X : Finset (C.pi n t.label.ord_le).Idx) (R : SignedPerm (Fin 4))
    (s : ℝ) : t.Field → ℝ :=
  t.operationFactor P hL 𝔫 (fun _ hX ↦ hX.stageWeight hL 𝔫) X R s

/-- **`P_X` on the fields of a term** (Core, `def:r-operation`(i), `eq:operation-factors`):
`χ^{(0)}_X ∏_{m<N} φ_m θ̄_{h+m} · φ_Λ` at the data and the outer variables of the term, for a
small and old component `X` of its label (`operationFactor`). -/
def operationAverageFactor (X : Finset (C.pi n t.label.ord_le).Idx) (R : SignedPerm (Fin 4))
    (s : ℝ) : t.Field → ℝ :=
  t.operationFactor P hL 𝔫 (fun _ hX ↦ hX.stageGaugeAverage hL 𝔫) X R s

/-- **`Π_X` on the fields of a term** (Core, `def:r-operation`(i)): `Π^Θ_X` without the gauge
fixings, `χ^{(0)}_X ∏_{m<N} φ_m ψ_{h+m} · φ_Λ`, at the data and the outer variables of the term,
for a small and old component `X` of its label (`operationFactor`). -/
def operationTestFactor (X : Finset (C.pi n t.label.ord_le).Idx) (R : SignedPerm (Fin 4))
    (s : ℝ) : t.Field → ℝ :=
  t.operationFactor P hL 𝔫 (fun _ hX ↦ hX.stageTestFactor hL 𝔫) X R s

variable {X : Finset (C.pi n t.label.ord_le).Idx} {R : SignedPerm (Fin 4)} {s : ℝ}

@[fun_prop]
theorem measurable_operationGaugeFactor : Measurable (t.operationGaugeFactor P hL 𝔫 X R s) :=
  t.measurable_operationFactor ..

@[fun_prop]
theorem measurable_operationAverageFactor : Measurable (t.operationAverageFactor P hL 𝔫 X R s) :=
  t.measurable_operationFactor ..

@[fun_prop]
theorem measurable_operationTestFactor : Measurable (t.operationTestFactor P hL 𝔫 X R s) :=
  t.measurable_operationFactor ..

/-- **`Π^Θ_X` on the fields is `Π^Θ_X` at the data and the outer variables of the term**, under
the hypotheses `IsBoxMeasurable`. -/
theorem operationGaugeFactor_eq (hX : t.label.IsSmallOld P.toOperationParams X)
    (H : t.label.IsBoxMeasurable P X 𝔫 R s) (x : t.Field) :
    t.operationGaugeFactor P hL 𝔫 X R s x =
      hX.operationGaugeProduct hL 𝔫 R s (t.data x) (t.outerVariables x) :=
  t.operationFactor_eq P hL 𝔫 _ hX (fun m hm ↦ hX.measurable_stageWeight hL 𝔫 m hm) H x

/-- **`P_X` on the fields is `P_X` at the data and the outer variables of the term**, under the
hypotheses `IsBoxMeasurable`. -/
theorem operationAverageFactor_eq (hX : t.label.IsSmallOld P.toOperationParams X)
    (H : t.label.IsBoxMeasurable P X 𝔫 R s) (x : t.Field) :
    t.operationAverageFactor P hL 𝔫 X R s x =
      hX.operationAverageProduct hL 𝔫 R s (t.data x) (t.outerVariables x) :=
  t.operationFactor_eq P hL 𝔫 _ hX
    (fun m hm ↦ hX.measurable_stageGaugeAverage hL 𝔫 m hm) H x

/-- **`Π_X` on the fields is `Π_X` at the data and the outer variables of the term**, under the
hypotheses `IsBoxMeasurable`. -/
theorem operationTestFactor_eq (hX : t.label.IsSmallOld P.toOperationParams X)
    (H : t.label.IsBoxMeasurable P X 𝔫 R s) (x : t.Field) :
    t.operationTestFactor P hL 𝔫 X R s x =
      hX.operationTestProduct hL 𝔫 R s (t.data x) (t.outerVariables x) :=
  t.operationFactor_eq P hL 𝔫 _ hX
    (fun m hm ↦ hX.measurable_stageTestFactor hL 𝔫 m hm) H x

/-- **`P_X ∈ [0, 1]`** (Core, `lem:r-decomposition`, the first assertion), on the fields of a
term. -/
theorem operationAverageFactor_mem_Icc (x : t.Field) :
    t.operationAverageFactor P hL 𝔫 X R s x ∈ Set.Icc (0 : ℝ) 1 :=
  t.operationFactor_mem_Icc P hL 𝔫 _
    (fun hX ↦ hX.stageGaugeAverage_mem_Icc hL 𝔫) x

/-- **`Π_X ∈ [0, 1]`**, on the fields of a term. -/
theorem operationTestFactor_mem_Icc (x : t.Field) :
    t.operationTestFactor P hL 𝔫 X R s x ∈ Set.Icc (0 : ℝ) 1 :=
  t.operationFactor_mem_Icc P hL 𝔫 _ (fun hX ↦ hX.stageTestFactor_mem_Icc hL 𝔫) x

/-- **`Π^Θ_X ≥ 0`**, on the fields of a term. -/
theorem operationGaugeFactor_nonneg (x : t.Field) : 0 ≤ t.operationGaugeFactor P hL 𝔫 X R s x :=
  t.operationFactor_nonneg P hL 𝔫 _ (fun _ _ _ _ _ ↦ mul_nonneg
    (Label.stageGaugeFixing_nonneg _ _ _) (Label.IsSmallOld.stageTestFactor_mem_Icc ..).1) x

/-- **`Π^Θ_X ≤ ∏_{m<N} z_{h+m}^{-(L⁴-1)#𝖯_{h+m}}`**, on the fields of a term, for a small and old
component `X` (`Label.IsSmallOld.operationGaugeProduct_le`). -/
theorem operationGaugeFactor_le (hX : t.label.IsSmallOld P.toOperationParams X) (x : t.Field) :
    t.operationGaugeFactor P hL 𝔫 X R s x ≤
      ∏ m : Fin P.depth, t.label.stageGaugeFixingBound P.toOperationParams X 𝔫
        (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2) := by
  rw [operationGaugeFactor, t.operationFactor_of_isSmallOld P hL 𝔫 _ hX]
  exact (t.labelFunction_mem (S := Set.Iic _) (fun V A ↦ hX.operationGaugeProduct_le hL 𝔫 R s V A)
    (prod_nonneg fun _ _ ↦ Label.stageGaugeFixingBound_nonneg _ _) x)

/-- **`Π^Θ_X` is bounded** on the fields of a term (`operationGaugeFactor_le`; it is `0` at the
sets of cubes which are not small and old). -/
theorem bddAbove_range_operationGaugeFactor :
    BddAbove (Set.range (t.operationGaugeFactor P hL 𝔫 X R s)) := by
  by_cases hX : t.label.IsSmallOld P.toOperationParams X
  · exact ⟨_, Set.forall_mem_range.2 (t.operationGaugeFactor_le P hL 𝔫 hX)⟩
  · refine ⟨0, Set.forall_mem_range.2 fun x ↦ ?_⟩
    rw [operationGaugeFactor, t.operationFactor_of_not_isSmallOld P hL 𝔫 _ hX]
    rfl

/-- `1 - P_X ∈ [0, 1]`, on the fields of a term. -/
theorem one_sub_operationAverageFactor_mem_Icc (x : t.Field) :
    1 - t.operationAverageFactor P hL 𝔫 X R s x ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Icc.mem_iff_one_sub_mem.1 (t.operationAverageFactor_mem_Icc P hL 𝔫 x)

/-- **`Π^Θ_X = Π_X ∏_{m<N} 𝗀_{h+m}`** on the fields of a term, under the hypotheses
`IsBoxMeasurable`: `Π_X` is `Π^Θ_X` without the gauge fixings. -/
theorem operationGaugeFactor_eq_mul (hX : t.label.IsSmallOld P.toOperationParams X)
    (H : t.label.IsBoxMeasurable P X 𝔫 R s) (x : t.Field) :
    t.operationGaugeFactor P hL 𝔫 X R s x =
      t.operationTestFactor P hL 𝔫 X R s x *
        ∏ m : Fin P.depth, t.label.stageGaugeFixing P.toOperationParams X 𝔫
          (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2)
          (t.label.stageData P.toOperationParams X 𝔫.cubeTest.hr (t.data x) m) := by
  rw [t.operationGaugeFactor_eq P hL 𝔫 hX H, t.operationTestFactor_eq P hL 𝔫 hX H,
    hX.operationGaugeProduct_eq]

/-- **`Π_X ≠ 0` where `Π^Θ_X ≠ 0`**, under the hypotheses `IsBoxMeasurable`: the hypothesis
"`𝒩^r_X > 0` wherever `Π_X` does not vanish" of `lem:r-integrals` gives `𝒩^r_X > 0` wherever the
density of `τ_{t,𝒳}` does not vanish. -/
theorem operationTestFactor_ne_zero_of_operationGaugeFactor_ne_zero
    (H : t.label.IsBoxMeasurable P X 𝔫 R s) {x : t.Field}
    (hx : t.operationGaugeFactor P hL 𝔫 X R s x ≠ 0) :
    t.operationTestFactor P hL 𝔫 X R s x ≠ 0 := by
  by_cases hX : t.label.IsSmallOld P.toOperationParams X
  · rw [t.operationGaugeFactor_eq_mul P hL 𝔫 hX H] at hx
    exact left_ne_zero_of_mul hx
  · rw [operationGaugeFactor, t.operationFactor_of_not_isSmallOld P hL 𝔫 _ hX] at hx
    exact absurd rfl hx

end Instances

/-! ### The terms `τ_{t,𝒳}` -/

/-- The small and old components of the label of the term (`Label.smallOldComponents`), for the
data `P` of the operation, without the condition (iv) of `def:treated-components`. -/
abbrev smallOldComponents : Finset (Finset (C.pi n t.label.ord_le).Idx) :=
  t.label.smallOldComponents P.toOperationParams

variable (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  (S 𝒳 : Finset (Finset (C.pi n t.label.ord_le).Idx))

/-- **The factor of `τ_{t,𝒳}`** (Core, `def:r-operation`(ii)), for the set `S` of the components
which the operation may treat: `Π^Θ_X` for every `X ∈ 𝒳` and `1 - P_X` for every component
`X ∈ S` outside `𝒳`, with the isometry `r X` of each component and the number `s` of the critical
set.  In the Core `S` is the set of the small and old components with the condition (iv) of
`def:treated-components`, which reads the history of the term; `smallOldComponents` does not ask
(iv). -/
def rDecompositionWeight (x : t.Field) : ℝ :=
  (∏ X ∈ 𝒳, t.operationGaugeFactor P hL 𝔫 X (r X) s x) *
    ∏ X ∈ S \ 𝒳,
      (1 - t.operationAverageFactor P hL 𝔫 X (r X) s x)

@[fun_prop]
theorem measurable_rDecompositionWeight : Measurable (t.rDecompositionWeight P hL 𝔫 r s S 𝒳) :=
  (Finset.measurable_fun_prod _ fun _ _ ↦ t.measurable_operationGaugeFactor P hL 𝔫).mul
    (Finset.measurable_fun_prod _ fun _ _ ↦
      measurable_const.sub (t.measurable_operationAverageFactor P hL 𝔫))

/-- The factor of `τ_{t,𝒳}` is nonnegative. -/
theorem rDecompositionWeight_nonneg (x : t.Field) : 0 ≤ t.rDecompositionWeight P hL 𝔫 r s S 𝒳 x :=
  mul_nonneg (prod_nonneg fun _ _ ↦ t.operationGaugeFactor_nonneg P hL 𝔫 x)
    (prod_nonneg fun _ _ ↦ (t.one_sub_operationAverageFactor_mem_Icc P hL 𝔫 x).1)

/-- **The factor of `τ_{t,𝒳}` is bounded**: `Π^Θ_X` is (`bddAbove_range_operationGaugeFactor`) and
`1 - P_X ∈ [0, 1]`. -/
theorem bddAbove_range_rDecompositionWeight :
    BddAbove (Set.range (t.rDecompositionWeight P hL 𝔫 r s S 𝒳)) := by
  choose c hc using fun X ↦
    t.bddAbove_range_operationGaugeFactor P hL 𝔫 (X := X) (R := r X) (s := s)
  refine ⟨∏ X ∈ 𝒳, c X, Set.forall_mem_range.2 fun x ↦ ?_⟩
  exact (mul_le_of_le_one_right (prod_nonneg fun _ _ ↦ t.operationGaugeFactor_nonneg P hL 𝔫 x)
    (prod_le_one₀ (fun _ _ ↦ (t.one_sub_operationAverageFactor_mem_Icc P hL 𝔫 x).1)
      fun _ _ ↦ (t.one_sub_operationAverageFactor_mem_Icc P hL 𝔫 x).2)).trans
    (prod_le_prod₀ (fun _ _ ↦ t.operationGaugeFactor_nonneg P hL 𝔫 x)
      fun X _ ↦ hc X (Set.mem_range_self x))

/-- **A function integrable against `τ_t` stays integrable when multiplied by the factor of
`τ_{t,𝒳}`.** -/
theorem integrable_rDecompositionWeight_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : t.Field → E} (hΦ : Integrable Φ t.measure) :
    Integrable (fun x ↦ t.rDecompositionWeight P hL 𝔫 r s S 𝒳 x • Φ x) t.measure :=
  hΦ.smul_of_nonneg_of_bddAbove
    (t.measurable_rDecompositionWeight P hL 𝔫 r s S 𝒳).aestronglyMeasurable
    (t.rDecompositionWeight_nonneg P hL 𝔫 r s S 𝒳)
    (t.bddAbove_range_rDecompositionWeight P hL 𝔫 r s S 𝒳)

/-- **The term `τ_{t,𝒳}`** (Core, `def:r-operation`(ii)) for a set `𝒳` of the components `S` which
the operation may treat: the term `τ_t` with its density multiplied by `Π^Θ_X` for every `X ∈ 𝒳` and
by `1 - P_X` for every `X ∈ S` outside `𝒳` (`rDecompositionWeight`), its label, state, action,
formation and history kept. The isometries `r` and the number `s` are parameters. The field of the
label keeps the coordinates of `τ_t`; the Core writes it, in a component of `𝒳`, in the coordinates
of the stages (`lem:stage-coordinates`), a change of variables which is deferred to the chain. -/
def rDecompositionTerm : CoreTerm C G n :=
  t.mulIntegrand (fun x ↦ (t.rDecompositionWeight P hL 𝔫 r s S 𝒳 x : ℂ))
    (Complex.measurable_ofReal.comp (t.measurable_rDecompositionWeight P hL 𝔫 r s S 𝒳))

@[simp]
theorem toExpansionTerm_rDecompositionTerm :
    (t.rDecompositionTerm P hL 𝔫 r s S 𝒳).toExpansionTerm =
      t.toExpansionTerm.mulIntegrand (fun x ↦ (t.rDecompositionWeight P hL 𝔫 r s S 𝒳 x : ℂ))
        (Complex.measurable_ofReal.comp (t.measurable_rDecompositionWeight P hL 𝔫 r s S 𝒳)) :=
  rfl

@[simp]
theorem integrand_rDecompositionTerm (x : t.Field) :
    (t.rDecompositionTerm P hL 𝔫 r s S 𝒳).integrand x =
      t.integrand x * (t.rDecompositionWeight P hL 𝔫 r s S 𝒳 x : ℂ) :=
  rfl

@[simp]
theorem state_rDecompositionTerm : (t.rDecompositionTerm P hL 𝔫 r s S 𝒳).state = t.state :=
  rfl

@[simp]
theorem label_rDecompositionTerm : (t.rDecompositionTerm P hL 𝔫 r s S 𝒳).label = t.label :=
  rfl

@[simp]
theorem action_rDecompositionTerm : (t.rDecompositionTerm P hL 𝔫 r s S 𝒳).action = t.action :=
  rfl

@[simp]
theorem history_rDecompositionTerm : (t.rDecompositionTerm P hL 𝔫 r s S 𝒳).history = t.history :=
  rfl

@[simp]
theorem formation_rDecompositionTerm :
    (t.rDecompositionTerm P hL 𝔫 r s S 𝒳).formation = t.formation :=
  rfl

/-- **The density of `τ_{t,𝒳}` is integrable if that of `τ_t` is**: its factor is bounded. -/
theorem integrable_integrand_rDecompositionTerm (hF : Integrable t.integrand t.measure) :
    Integrable (t.rDecompositionTerm P hL 𝔫 r s S 𝒳).integrand
      (t.rDecompositionTerm P hL 𝔫 r s S 𝒳).measure :=
  (t.integrable_rDecompositionWeight_smul P hL 𝔫 r s S 𝒳 hF).congr
    (.of_forall fun _ ↦ Complex.real_smul.trans (mul_comm ..))

/-- **`τ_{t,𝒳}` is `τ_t` multiplied by `∏_{X ∈ 𝒳} Π^Θ_X`, then by `∏_{X ∈ S \ 𝒳} (1 - P_X)`.** -/
theorem rDecompositionTerm_eq_mulIntegrand_mulIntegrand :
    t.rDecompositionTerm P hL 𝔫 r s S 𝒳 =
      (t.mulIntegrand (fun x ↦ ((∏ X ∈ 𝒳, t.operationGaugeFactor P hL 𝔫 X (r X) s x : ℝ) : ℂ))
        (by fun_prop)).mulIntegrand
        (fun x : t.Field ↦ ((∏ X ∈ S \ 𝒳,
          (1 - t.operationAverageFactor P hL 𝔫 X (r X) s x) : ℝ) : ℂ)) (by fun_prop) :=
  (t.mulIntegrand_congr _ _ (funext fun x ↦ by simp [rDecompositionWeight])).trans
    (t.mulIntegrand_mulIntegrand _ _ _ _).symm

/-- **`τ_{t,𝒳}` is positive for a positive term `τ_t`** (Core, the proof of `lem:r-integrals`:
"the positivity of the factors `Π^Θ_X` and `1 - P_X`"). -/
theorem isPositive_rDecompositionTerm (ht : t.IsPositive) :
    (t.rDecompositionTerm P hL 𝔫 r s S 𝒳).IsPositive :=
  isPositive_mulIntegrand ht _ fun x ↦
    Complex.zero_le_real.2 (t.rDecompositionWeight_nonneg P hL 𝔫 r s S 𝒳 x)

variable {r s S 𝒳} in
/-- **`Π^Θ_X ≠ 0` for `X ∈ 𝒳` where the factor of `τ_{t,𝒳}` does not vanish.** -/
theorem operationGaugeFactor_ne_zero_of_rDecompositionWeight_ne_zero
    {X : Finset (C.pi n t.label.ord_le).Idx} (hX : X ∈ 𝒳) {x : t.Field}
    (hx : t.rDecompositionWeight P hL 𝔫 r s S 𝒳 x ≠ 0) :
    t.operationGaugeFactor P hL 𝔫 X (r X) s x ≠ 0 :=
  (prod_ne_zero_iff.1 (left_ne_zero_of_mul hx)) X hX

variable {r s S 𝒳} in
/-- **`Π_X ≠ 0` for `X ∈ 𝒳` where the density of `τ_{t,𝒳}` does not vanish**, under the
hypotheses `IsBoxMeasurable` for the isometry `r X`: the hypothesis "`𝒩^r_X > 0` wherever `Π_X`
does not vanish" of `lem:r-integrals` holds wherever the density of `τ_{t,𝒳}` does not vanish. -/
theorem operationTestFactor_ne_zero_of_integrand_rDecompositionTerm_ne_zero
    {X : Finset (C.pi n t.label.ord_le).Idx} (hX : X ∈ 𝒳)
    (H : t.label.IsBoxMeasurable P X 𝔫 (r X) s) {x : t.Field}
    (hx : (t.rDecompositionTerm P hL 𝔫 r s S 𝒳).integrand x ≠ 0) :
    t.operationTestFactor P hL 𝔫 X (r X) s x ≠ 0 :=
  t.operationTestFactor_ne_zero_of_operationGaugeFactor_ne_zero P hL 𝔫 H
    (t.operationGaugeFactor_ne_zero_of_rDecompositionWeight_ne_zero P hL 𝔫 hX
      (Complex.ofReal_ne_zero.1 (right_ne_zero_of_mul hx)))

/-! ### The expansion over the sets `𝒳` -/

/-- **The factors of the `τ_{t,𝒳}` sum to `∏_X (Π^Θ_X + (1 - P_X))`**, the sum over the subsets `𝒳`
of `S` and the product over `S` (Core, the proof of `lem:r-decomposition`; `Finset.prod_add`). -/
theorem sum_rDecompositionWeight (x : t.Field) :
    ∑ 𝒳 ∈ S.powerset,
      t.rDecompositionWeight P hL 𝔫 r s S 𝒳 x =
      ∏ X ∈ S,
        (t.operationGaugeFactor P hL 𝔫 X (r X) s x +
          (1 - t.operationAverageFactor P hL 𝔫 X (r X) s x)) :=
  (prod_add _ _ _).symm

end CoreTerm

end WilsonLoop

end CoreLean
