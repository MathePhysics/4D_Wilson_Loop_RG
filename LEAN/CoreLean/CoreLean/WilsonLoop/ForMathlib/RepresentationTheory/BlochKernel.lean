module

public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochFibre

/-!
# The Bloch fibre of an operator through its kernel

An operator `T : (X → V) → (Y → W)` between the functions on two finite sets is given by its
kernel, the operators `V → W` from the value at a point `x` to the value at a point `y`.  Read in
fundamental charts `c`, `c'` of an action of `H`, the kernel from the point `c(h, d)` to the point
`c'(0, d')` of the cell is `Representation.chartKernel c c' T h d' d`, and the Bloch fibre of `T`
at `χ` is the sum over the translations `h` of `χ(h)` times this kernel
(`Representation.blochFibre_apply_eq_sum`):
`T̂(χ) v (d') = Σ_h Σ_d χ(h) K(h, d', d) (v d)`.

This is the form in which the fibres of local operators are seen to be trigonometric polynomials
in the quasi-momentum (Supplement `S-sec:symbols`, "Symbols").

## Main definitions

* `Representation.chartKernel c c' T h d' d`: the kernel of `T` from `c(h, d)` to `c'(0, d')`.
* `Representation.cellOperator κ`: the operator on the functions on the cells with the kernel
  `κ d' d`.

## Main statements

* `Representation.chartKernel_comp_funLeft_snd`, `Representation.chartKernel_funLeft_comp`: the
  kernels of the operators on the functions on `X` are those on `ι × X`, `ι` with one element.
* `Representation.blochFibre_comp_funLeft_snd`, `Representation.blochFibre_funLeft_comp`: the
  fibres of the operators on the functions on `X` are those on `ι × X`, for every `ι`.
* `Representation.blochFibre_apply_eq_sum`: `T̂(χ) v (d') = Σ_h Σ_d χ(h) K(h, d', d) (v d)`.
* `Representation.blochFibre_eq_sum`: `T̂(χ) = Σ_h χ(h) K(h)`, `K(h)` the cell operator of the
  kernel at `h`.
* `Representation.cellOperator_add`, `Representation.cellOperator_smul`,
  `Representation.cellOperator_sum`, and `Representation.cellOperator_fun_smul`,
  `Representation.cellOperator_fun_sum` for kernels written pointwise: the cell operator is linear
  in the kernel.
* `Representation.cellOperator_comp`: cell operators compose as their kernels.

## Implementation notes

Goes with the Bloch fibres of `BlochFibre.lean` (the fundamental charts
`AddAction.FundamentalChart` of a free action and the Bloch waves); with them, a Mathlib
candidate for a new file in `Mathlib/RepresentationTheory/`.
-/

@[expose] public section

open AddAction

namespace Representation

variable {k H D D' X Y V W : Type*} [CommRing k] [AddCommGroup H] [AddAction H X]
  [AddAction H Y] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- **The operator on the functions on the cells with the kernel `κ`**:
`v ↦ (d' ↦ Σ_d κ d' d (v d))`. -/
noncomputable def cellOperator [Fintype D] (κ : D' → D → V →ₗ[k] W) : (D → V) →ₗ[k] (D' → W) :=
  -- `LinearMap.lsum` asks for a decidable equality on `D`, which only its inverse uses
  haveI := Classical.decEq D
  LinearMap.pi fun d' ↦ LinearMap.lsum k (fun _ ↦ V) k (κ d')

@[simp]
theorem cellOperator_apply [Fintype D] (κ : D' → D → V →ₗ[k] W) (v : D → V) (d' : D') :
    cellOperator κ v d' = ∑ d, κ d' d (v d) := by
  simp [cellOperator]

@[simp]
theorem cellOperator_zero [Fintype D] : cellOperator (0 : D' → D → V →ₗ[k] W) = 0 := by
  ext
  simp

@[simp]
theorem cellOperator_add [Fintype D] (κ κ' : D' → D → V →ₗ[k] W) :
    cellOperator (κ + κ') = cellOperator κ + cellOperator κ' :=
  LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [Finset.sum_add_distrib]

@[simp]
theorem cellOperator_smul [Fintype D] (a : k) (κ : D' → D → V →ₗ[k] W) :
    cellOperator (a • κ) = a • cellOperator κ :=
  LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [Finset.smul_sum]

theorem cellOperator_sum [Fintype D] {P : Type*} (s : Finset P) (κ : P → D' → D → V →ₗ[k] W) :
    cellOperator (∑ r ∈ s, κ r) = ∑ r ∈ s, cellOperator (κ r) :=
  map_sum (⟨⟨cellOperator, cellOperator_add⟩, cellOperator_smul⟩ :
    (D' → D → V →ₗ[k] W) →ₗ[k] (D → V) →ₗ[k] (D' → W)) κ s

/-- `cellOperator_smul` for a kernel written pointwise. -/
theorem cellOperator_fun_smul [Fintype D] (a : k) (κ : D' → D → V →ₗ[k] W) :
    (cellOperator fun d' d ↦ a • κ d' d) = a • cellOperator κ :=
  cellOperator_smul a κ

/-- `cellOperator_sum` for a kernel written pointwise. -/
theorem cellOperator_fun_sum [Fintype D] {P : Type*} (s : Finset P)
    (κ : P → D' → D → V →ₗ[k] W) :
    (cellOperator fun d' d ↦ ∑ r ∈ s, κ r d' d) = ∑ r ∈ s, cellOperator (κ r) := by
  rw [← cellOperator_sum]
  congr 1
  ext d' d : 2
  simp [Finset.sum_apply]

/-- **Cell operators compose as their kernels**: the composite of the cell operators with the
kernels `κ` and `κ'` is the cell operator with the kernel `d'' d ↦ Σ_{d'} κ'(d'', d') κ(d', d)`. -/
theorem cellOperator_comp [Fintype D] [Fintype D'] {D'' U : Type*} [AddCommGroup U] [Module k U]
    (κ' : D'' → D' → W →ₗ[k] U) (κ : D' → D → V →ₗ[k] W) :
    cellOperator κ' ∘ₗ cellOperator κ = cellOperator fun d'' d ↦ ∑ d', κ' d'' d' ∘ₗ κ d' d :=
  LinearMap.ext fun _ ↦ funext fun _ ↦ by
    simp only [LinearMap.comp_apply, cellOperator_apply, map_sum, LinearMap.sum_apply]
    exact Finset.sum_comm

variable [DecidableEq X] (c : FundamentalChart H D X) (c' : FundamentalChart H D' Y)
  (χ : AddChar H k)

/-- **The kernel of an operator in fundamental charts**: the operator `V → W` from the value at
the point `c(h, d)` to the value at the point `c'(0, d')` of the cell,
`v ↦ T (δ_{c(h,d)} v) (c'(0, d'))`. -/
def chartKernel (T : (X → V) →ₗ[k] (Y → W)) (h : H) (d' : D') (d : D) : V →ₗ[k] W :=
  LinearMap.proj (c'.equiv (0, d')) ∘ₗ T ∘ₗ LinearMap.single k (fun _ ↦ V) (c.equiv (h, d))

@[simp]
theorem chartKernel_apply (T : (X → V) →ₗ[k] (Y → W)) (h : H) (d' : D') (d : D) (v : V) :
    chartKernel c c' T h d' d v = T (Pi.single (c.equiv (h, d)) v) (c'.equiv (0, d')) :=
  rfl

section Unique

attribute [local instance] AddAction.prodSnd

variable {ι : Type*} [Unique ι]

/-- **The kernel of an operator on the functions on `X`, read on `ι × X`** with one component
`ι`: if `T` acts on the functions on `ι × X` (`FundamentalChart.prodSnd`), the kernel of
`T ∘ (f ↦ f ∘ Prod.snd)` in the chart `c` is that of `T` in the chart `c.prodSnd ι`.  This
transports the statements on the fields with components to the fields on `X`. -/
theorem chartKernel_comp_funLeft_snd (T : (ι × X → V) →ₗ[k] (Y → W)) (h : H) (d' : D')
    (d : D) :
    chartKernel c c' (T ∘ₗ LinearMap.funLeft k V Prod.snd) h d' d =
      chartKernel (c.prodSnd ι) c' T h d' (default, d) := by
  refine LinearMap.ext fun v ↦ ?_
  rw [chartKernel_apply, chartKernel_apply, LinearMap.comp_apply,
    FundamentalChart.prodSnd_equiv_apply]
  refine congrFun (congrArg T (funext fun b ↦ ?_)) _
  simp only [LinearMap.funLeft_apply, Pi.single_apply, Prod.ext_iff,
    Subsingleton.elim b.1 default, true_and]

/-- **The kernel of an operator to the functions on `Y`, read on `ι × Y`** with one component
`ι`: the kernel of `(f ↦ f ∘ (default, ·)) ∘ T` in the chart `c'` is that of `T` in the chart
`c'.prodSnd ι`. -/
theorem chartKernel_funLeft_comp (T : (X → V) →ₗ[k] (ι × Y → W)) (h : H) (d' : D')
    (d : D) :
    chartKernel c c' (LinearMap.funLeft k W (fun y : Y ↦ ((default : ι), y)) ∘ₗ T) h d' d =
      chartKernel c (c'.prodSnd ι) T h (default, d') d :=
  rfl

end Unique

variable [Fintype H] [Fintype D]

/-- **The Bloch fibre through the kernel**: `T̂(χ) v (d') = Σ_h Σ_d χ(h) K(h, d', d) (v d)`, the
kernel `K` being read in the charts (`chartKernel`). -/
theorem blochFibre_apply_eq_sum (T : (X → V) →ₗ[k] (Y → W)) (v : D → V) (d' : D') :
    blochFibre c c' χ T v d' = ∑ h, ∑ d, χ h • chartKernel c c' T h d' d (v d) := by
  have : Fintype X := Fintype.ofEquiv _ c.equiv
  have hw : blochWave c χ v = ∑ p : H × D, Pi.single (c.equiv p) (χ p.1 • v p.2) := by
    conv_lhs => rw [← Finset.univ_sum_single (blochWave c χ v)]
    exact (Fintype.sum_equiv c.equiv _ _ fun ⟨h, d⟩ ↦ by rw [blochWave_apply_equiv]).symm
  rw [blochFibre_apply, blochRestrict_apply, hw, map_sum, Finset.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← map_smul, chartKernel_apply]

/-- **The Bloch fibre is a sum over the translations**: `T̂(χ) = Σ_h χ(h) K(h)`, `K(h)` the operator
on the cells with the kernel `chartKernel c c' T h`. -/
theorem blochFibre_eq_sum (T : (X → V) →ₗ[k] (Y → W)) :
    blochFibre c c' χ T = ∑ h, χ h • cellOperator (chartKernel c c' T h) :=
  LinearMap.ext fun v ↦ funext fun d' ↦ by
    simp [blochFibre_apply_eq_sum, Finset.smul_sum]

end Representation

namespace Representation

open AddAction

section Components

attribute [local instance] AddAction.prodSnd

variable {k H D D' X Y V W ι : Type*} [CommRing k] [AddCommGroup H] [AddAction H X]
  [AddAction H Y] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {c : FundamentalChart H D X} {c' : FundamentalChart H D' Y} {χ : AddChar H k}

/-- **The fibre of an operator on the functions on `X`, read on `ι × X`**: the fibre of
`T ∘ (f ↦ f ∘ Prod.snd)` in the chart `c` is that of `T` in the chart `c.prodSnd ι`, read on the
functions on the cell `D` through `Prod.snd : ι × D → D`: the Bloch waves of `c` read on `ι × X`
are those of `c.prodSnd ι`.  This transports the symbols of the fields with components to those
of the fields on `X` (as `chartKernel_comp_funLeft_snd` for the kernels). -/
theorem blochFibre_comp_funLeft_snd (T : (ι × X → V) →ₗ[k] (Y → W)) :
    blochFibre c c' χ (T ∘ₗ LinearMap.funLeft k V Prod.snd) =
      blochFibre (c.prodSnd ι) c' χ T ∘ₗ LinearMap.funLeft k V Prod.snd :=
  rfl

/-- **The fibre of an operator to the functions on `Y`, read on `ι × Y`**: the fibre of
`(f ↦ f (i, ·)) ∘ T` in the chart `c'` is that of `T` in the chart `c'.prodSnd ι`, read at the
component `i` of the cell. -/
theorem blochFibre_funLeft_comp (T : (X → V) →ₗ[k] (ι × Y → W)) (i : ι) :
    blochFibre c c' χ (LinearMap.funLeft k W (fun y : Y ↦ (i, y)) ∘ₗ T) =
      LinearMap.funLeft k W (fun d' : D' ↦ (i, d')) ∘ₗ blochFibre c (c'.prodSnd ι) χ T :=
  rfl

end Components

end Representation
