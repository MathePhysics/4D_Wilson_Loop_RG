module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import CoreLean.OpNorm
public import CoreLean.WilsonLoop.GaugeGroup.LieSubspace
public import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Exponential
public import CoreLean.WilsonLoop.GaugeGroup.Logarithm
public import CoreLean.WilsonLoop.Lattice

@[expose] public section

/-!
# The Lie algebra `𝔤` as a Euclidean space — scalar product, Lebesgue measure, exponential chart

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:group`(ii)) puts on `M_N(ℂ)` the scalar
product `⟨X, Y⟩ = tr X^* Y`, with the normalised trace `tr X = N⁻¹ Tr X`, and the step of the
Core integrates over functions with values in `𝔤` against "the Lebesgue measure of `𝔤` which
belongs to the scalar product of `def:group`" (`lem:haar-density`, `thm:fluctuation-coordinates`,
`def:unit-form`(iii)).  This file makes `M_N(ℂ)` a real inner product space with the real part of
this scalar product, and `𝔤` a subspace of it, so that Mathlib's `volume` of an inner product
space (`measureSpaceOfInnerProductSpace`) on `𝔤` is that Lebesgue measure.

## Main definitions

* `CoreLean.traceForm`: the real bilinear form `(X, Y) ↦ Re tr X^* Y` on `M_N(ℂ)`, built on
  upstream's normalised trace `CoreLean.ntr`; `traceForm X X = hs2 X` (`traceForm_self`).
* `CoreLean.TraceSpace N`: a type synonym of `M_N(ℂ)` with the real inner product `traceForm`, its
  norm (the Hilbert–Schmidt norm `CoreLean.hs`), the Borel σ-algebra and the Lebesgue measure.
* `CoreLean.GaugeGroup.lieTrace hG`: `𝔤` as a subspace of `TraceSpace N`, and
  `CoreLean.GaugeGroup.LieSpace hG` the Euclidean space `↥(lieTrace hG)`, with the inner product
  and the norm of the subspace, the Borel σ-algebra and the Lebesgue measure `volume`.
* `CoreLean.GaugeGroup.LieSpace.val`: the inclusion `𝔤 → M_N(ℂ)`, a real linear map, and
  `LieSpace.equivLieSubmodule`: `𝔤` as the real subspace `G.lieSubmodule hG` of `M_N(ℂ)`.
* `CoreLean.GaugeGroup.LieSpace.expChart`: the exponential chart `X ↦ e^{iX}` of `G`, and
  `LieSpace.logChart` its left inverse on the ball `‖X‖ < π` (operator norm);
  `LieSpace.expChartAt z`, `LieSpace.logChartAt hG w`: the exponential chart
  `X ↦ (e^{iX(b)} z(b))_b` of the gauge fields on a set `β` centred at `z`, and its inverse
  `V ↦ (arg(V(b) w(b)⁻¹))_b` near `w`.
* `CoreLean.GaugeGroup.LieSpace.proj`: the orthogonal projection of `M_N(ℂ)` onto `𝔤`
  (`Submodule.orthogonalProjectionOnto`), and `LieSpace.compress T = proj ∘ T ∘ val`, the real
  linear map of `𝔤` defined by a real linear map `T` of `M_N(ℂ)`; it is the restriction of `T`
  when `T` maps `𝔤` to itself (`LieSpace.compress_eq_restrict`); `LieSpace.valL`, `LieSpace.projL`:
  `val` and `proj` as continuous linear maps.
* `CoreLean.GaugeGroup.LieSpace.adIsometry hG hw`: `Ad_w` on `𝔤`, `w ∈ G`, a linear isometry
  (`lem:norms`(iii)), and `LieSpace.adHom hG`: the adjoint representation of `G` on `𝔤`;
  `CoreLean.TraceSpace.adIsometry hw`: `Ad_w` on `M_N(ℂ)` for a unitary `w`, a linear isometry
  (`lem:norms`(ii)).

## Main statements

* `CoreLean.GaugeGroup.LieSpace.inner_def`: `⟨A, B⟩ = Re tr A^* B`;
  `LieSpace.norm_eq_hs`: `‖A‖ = |A|`, the Hilbert–Schmidt norm; `LieSpace.norm_val_le`:
  `‖A‖_op ≤ √N |A|`.
* `CoreLean.GaugeGroup.LieSpace.logChart_expChart`, `LieSpace.injOn_expChart`: the exponential
  chart is injective on the ball `‖X‖ < π` (Core, `lem:logarithm`(i), `lem:haar-density`).
* `CoreLean.GaugeGroup.LieSpace.norm_expChart_sub_one_le`: `‖e^{iX} - 1‖ ≤ ‖X‖` in the operator
  norm (Core, the proof of `prop:boundary-change`(iii)).
* `CoreLean.GaugeGroup.LieSpace.compress_comp_of_mapsTo`, `compress_sub`, ...: `compress` is
  linear, and multiplicative on the maps which preserve `𝔤`;
  `LieSpace.hasFDerivAt_proj_comp`: a derivative of a map of `M_N(ℂ)`, read on `𝔤`, is its
  compression.
* `CoreLean.GaugeGroup.LieSpace.proj_Ad`: the projection onto `𝔤` commutes with `Ad_w`, `w ∈ G`;
  `LieSpace.expChart_adIsometry`, `LieSpace.expChart_adHom`: `e^{i Ad_w X} = w e^{iX} w⁻¹`.

## Implementation notes

* `TraceSpace N` is a type synonym, so that its norm, the Hilbert–Schmidt norm of the inner
  product, does not clash with the operator norm of `M_N(ℂ)` (`Matrix.Norms.L2Operator`) used
  elsewhere: the balls `‖X‖ < log 2` of `lem:haar-density` and the supremum norms of the forms are
  taken for the operator norm of the underlying matrices, `‖val X‖`.
* The scalar product is the real part of `tr X^* Y`; on `𝔤`, whose elements are Hermitian,
  `tr A^* B = tr AB` is real.
* `proj` turns the maps of `M_N(ℂ)` of the unit lattice, which preserve `𝔤` in the Core's real
  settings (`lem:unit-average-bond`(iv)), into total real linear maps of `𝔤` whose determinants
  appear in the Jacobian `eq:jacobian`.

## References

* Core, `def:group`(i), (ii), `lem:norms`(iii), `lem:logarithm`(i), `lem:haar-density`,
  `thm:fluctuation-coordinates`.
-/

open Matrix Complex MeasureTheory

open scoped ComplexOrder

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The scalar product of `def:group`(ii) -/

variable (N) in
/-- **The scalar product of `def:group`(ii)**, real part: `⟨X, Y⟩ = Re tr X^* Y`, with the
normalised trace `tr X = N⁻¹ Tr X` (`ntr`), as a real bilinear form on `M_N(ℂ)`. -/
def traceForm : Mat →ₗ[ℝ] Mat →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Y ↦ (ntr (Xᴴ * Y)).re)
    (fun X X' Y ↦ by simp [ntr, conjTranspose_add, add_mul, trace_add, mul_add])
    (fun a X Y ↦ by simp [ntr, conjTranspose_smul, trace_smul, mul_left_comm])
    (fun X Y Y' ↦ by simp [ntr, mul_add, trace_add])
    (fun a X Y ↦ by simp [ntr, trace_smul, mul_left_comm])

theorem traceForm_apply (X Y : Mat) : traceForm N X Y = (ntr (Xᴴ * Y)).re := rfl

theorem traceForm_comm (X Y : Mat) : traceForm N X Y = traceForm N Y X := by
  have e : (Yᴴ * X).trace = star (Xᴴ * Y).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [traceForm_apply, ntr, e, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im, inv_re, inv_im, natCast_re, natCast_im]
  ring

/-- **The trace form** `(X, Y) ↦ tr XY` of `M_N(ℂ)`, with the normalised trace `tr = N⁻¹ Tr` of
`def:group`(ii), a complex bilinear form; the pairing `Σ tr B̃ B̃'` of the forms of the unit lattice
(`eq:unit-gauge-fixing`) and, at `X^*`, the scalar product `traceForm`
(`traceForm_eq_re_traceMulForm`). -/
def traceMulForm : LinearMap.BilinForm ℂ Mat :=
  (LinearMap.mul ℂ Mat).compr₂ ((N : ℂ)⁻¹ • Matrix.traceLinearMap (Fin N) ℂ ℂ)

@[simp]
theorem traceMulForm_apply (X Y : Mat) : traceMulForm X Y = ntr (X * Y) := by
  simp [traceMulForm, ntr]

theorem traceMulForm_comm (X Y : Mat) : traceMulForm X Y = traceMulForm Y X := by
  simp only [traceMulForm_apply, ntr, Matrix.trace_mul_comm X]

theorem isSymm_traceMulForm : (traceMulForm (N := N)).IsSymm :=
  ⟨fun X Y ↦ traceMulForm_comm X Y⟩

/-- The scalar product of `def:group`(ii) is the real part of the trace form at `X^*`. -/
theorem traceForm_eq_re_traceMulForm (X Y : Mat) : traceForm N X Y = (traceMulForm Xᴴ Y).re := by
  rw [traceForm_apply, traceMulForm_apply]

/-- `⟨X, X⟩ = |X|²`, the square of the Hilbert–Schmidt norm. -/
theorem traceForm_self (X : Mat) : traceForm N X X = hs2 X := rfl

theorem traceForm_self_nonneg (X : Mat) : 0 ≤ traceForm N X X := hs2_nonneg X

theorem traceForm_self_eq_zero {X : Mat} (h : traceForm N X X = 0) : X = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Subsingleton.elim _ _
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [traceForm_apply, ntr, Complex.mul_re, inv_re, inv_im, natCast_re, natCast_im, neg_zero,
    zero_div, zero_mul, sub_zero, mul_eq_zero] at h
  refine trace_conjTranspose_mul_self_eq_zero_iff.1 ?_
  rcases h with h | h
  · simp [Complex.normSq_natCast] at h
    omega
  refine Complex.ext h ?_
  exact (Complex.nonneg_iff.1 (posSemidef_conjTranspose_mul_self X).trace_nonneg).2.symm

/-! ### `M_N(ℂ)` with the scalar product of `def:group`(ii) -/

variable (N) in
/-- **`M_N(ℂ)` as a real Euclidean space** with the scalar product `Re tr X^* Y` of `def:group`(ii)
(`traceForm`): a type synonym of `M_N(ℂ)`, whose norm is the Hilbert–Schmidt norm `|X|`
(`TraceSpace.norm_def`), not the operator norm. -/
def TraceSpace : Type := Matrix (Fin N) (Fin N) ℂ

namespace TraceSpace

instance : AddCommGroup (TraceSpace N) := inferInstanceAs (AddCommGroup Mat)

instance : Module ℝ (TraceSpace N) := inferInstanceAs (Module ℝ Mat)

variable (N) in
/-- The identification of `TraceSpace N` with `M_N(ℂ)`, a real linear equivalence. -/
def equiv : TraceSpace N ≃ₗ[ℝ] Mat := LinearEquiv.refl ℝ _

/-- The scalar product of `def:group`(ii). -/
instance instCore : InnerProductSpace.Core ℝ (TraceSpace N) where
  inner X Y := traceForm N (equiv N X) (equiv N Y)
  conj_inner_symm X Y := by simp [traceForm_comm]
  re_inner_nonneg X := traceForm_self_nonneg _
  add_left X Y Z := by simp
  smul_left X Y a := by simp
  definite X h := (equiv N).injective (by rw [map_zero]; exact traceForm_self_eq_zero h)

instance : NormedAddCommGroup (TraceSpace N) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

instance : InnerProductSpace ℝ (TraceSpace N) := InnerProductSpace.ofCore instCore.toCore

instance : FiniteDimensional ℝ (TraceSpace N) := inferInstanceAs (FiniteDimensional ℝ Mat)

instance : MeasurableSpace (TraceSpace N) := borel _

instance : BorelSpace (TraceSpace N) := ⟨rfl⟩

/-- **The scalar product of `TraceSpace N`**: `⟨X, Y⟩ = Re tr X^* Y`. -/
theorem inner_def (X Y : TraceSpace N) :
    inner ℝ X Y = traceForm N (equiv N X) (equiv N Y) := rfl

/-- **The norm of `TraceSpace N` is the Hilbert–Schmidt norm** `|X| = (tr X^* X)^{1/2}`. -/
theorem norm_def (X : TraceSpace N) : ‖X‖ = hs (equiv N X) := rfl

/-- **`Ad_w` on `M_N(ℂ)`, a linear isometry of the scalar product of `def:group`(ii)** for an
invertible unitary `w` (Core, `lem:norms`(ii): the Hilbert–Schmidt norm is invariant under
unitary conjugation, `hs_unitary_mul`). -/
def adIsometry {w : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hw : (w : Mat) ∈ unitaryGroup (Fin N) ℂ) :
    TraceSpace N ≃ₗᵢ[ℝ] TraceSpace N where
  toFun X := (equiv N).symm (Ad w (equiv N X))
  invFun X := (equiv N).symm (Ad w⁻¹ (equiv N X))
  map_add' X Y := Ad_add w X Y
  map_smul' c X := by
    change Ad w (c • equiv N X) = c • Ad w (equiv N X)
    simp only [Ad, Matrix.mul_smul, Matrix.smul_mul]
  left_inv X := Ad_inv_Ad w X
  right_inv X := by
    change Ad w (Ad w⁻¹ (equiv N X)) = equiv N X
    rw [← Ad_mul, mul_inv_cancel, Ad_one]
  norm_map' X := by
    have hinv : ((w⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ unitaryGroup (Fin N) ℂ := by
      rw [Units.inv_eq_of_mul_eq_one_right (Unitary.mul_star_self_of_mem hw)]
      exact Unitary.star_mem hw
    exact hs_unitary_mul _ _ _ hw hinv

@[simp]
theorem adIsometry_apply {w : (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hw : (w : Mat) ∈ unitaryGroup (Fin N) ℂ) (X : TraceSpace N) :
    adIsometry hw X = (equiv N).symm (Ad w (equiv N X)) :=
  rfl

/-- The inverse of `Ad_w` is `Ad_{w⁻¹}`. -/
theorem adIsometry_symm {w : (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hw : (w : Mat) ∈ unitaryGroup (Fin N) ℂ)
    (hw' : ((w⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ unitaryGroup (Fin N) ℂ) :
    (adIsometry hw).symm = adIsometry hw' :=
  rfl

end TraceSpace

namespace GaugeGroup

/-! ### The space `𝔤` -/

variable {G : GaugeGroup N}

/-- **`𝔤` as a subspace of `M_N(ℂ)` with the scalar product of `def:group`(ii)**: the
submodule `G.lieSubmodule hG` of `TraceSpace N`. -/
def lieTrace (hG : G.LieInput) : Submodule ℝ (TraceSpace N) :=
  (G.lieSubmodule hG).comap (TraceSpace.equiv N).toLinearMap

theorem mem_lieTrace {hG : G.LieInput} {X : TraceSpace N} :
    X ∈ lieTrace hG ↔ TraceSpace.equiv N X ∈ G.lie :=
  Iff.rfl

/-- **The Lie algebra `𝔤` as a Euclidean space** (Core, `def:group`): the real vector space `𝔤`
with the scalar product `⟨A, B⟩ = Re tr A^* B` of `def:group`(ii) (normalised trace), its norm
(the Hilbert–Schmidt norm `|A|`), and the Lebesgue measure `volume` of this scalar product. -/
abbrev LieSpace (hG : G.LieInput) : Type := ↥(lieTrace hG)

namespace LieSpace

variable {hG : G.LieInput}

/-- The inclusion `𝔤 → M_N(ℂ)`, a real linear map. -/
def val : LieSpace hG →ₗ[ℝ] Mat := (TraceSpace.equiv N).toLinearMap ∘ₗ (lieTrace hG).subtype

/-- The element of `𝔤` given by a matrix of `𝔤`. -/
def mk (A : Mat) (hA : A ∈ G.lie) : LieSpace hG := ⟨(TraceSpace.equiv N).symm A, hA⟩

@[simp]
theorem val_mk (A : Mat) (hA : A ∈ G.lie) : val (mk (hG := hG) A hA) = A := rfl

theorem val_mem (X : LieSpace hG) : val X ∈ G.lie := X.2

/-- The elements of `𝔤` are Hermitian matrices. -/
theorem isHermitian_val (X : LieSpace hG) : (val X).IsHermitian := (val_mem X).1

@[simp]
theorem mk_val (X : LieSpace hG) : mk (val X) (val_mem X) = X := rfl

theorem val_injective : Function.Injective (val (hG := hG)) := Subtype.val_injective

@[ext]
theorem ext {X Y : LieSpace hG} (h : val X = val Y) : X = Y := val_injective h

variable (hG) in
/-- **The Euclidean space `𝔤` is the real subspace `G.lieSubmodule hG` of `M_N(ℂ)`**, as real
vector spaces: `X ↦ val X`. -/
def equivLieSubmodule : LieSpace hG ≃ₗ[ℝ] G.lieSubmodule hG where
  toFun X := ⟨val X, val_mem X⟩
  invFun A := mk A A.2
  map_add' X Y := Subtype.ext (map_add val X Y)
  map_smul' r X := Subtype.ext (map_smul val r X)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_equivLieSubmodule_apply (X : LieSpace hG) :
    (equivLieSubmodule hG X : Mat) = val X :=
  rfl

@[simp]
theorem val_equivLieSubmodule_symm_apply (A : G.lieSubmodule hG) :
    val ((equivLieSubmodule hG).symm A) = A :=
  rfl

/-- **The scalar product of `𝔤`** (Core, `def:group`(ii)): `⟨A, B⟩ = Re tr A^* B`. -/
theorem inner_def (X Y : LieSpace hG) : inner ℝ X Y = traceForm N (val X) (val Y) := rfl

/-- **The norm of `𝔤` is the Hilbert–Schmidt norm** `|A| = (tr A^* A)^{1/2}`. -/
theorem norm_eq_hs (X : LieSpace hG) : ‖X‖ = hs (val X) := rfl

open scoped Matrix.Norms.L2Operator in
/-- **The operator norm is at most `√N` times the Hilbert–Schmidt norm** on `𝔤`. -/
theorem norm_val_le (X : LieSpace hG) : ‖val X‖ ≤ Real.sqrt N * ‖X‖ := by
  rw [norm_eq_hs]
  exact opNorm_le_sqrt_mul_hs _

/-- The inclusion `𝔤 → M_N(ℂ)` is continuous. -/
theorem continuous_val : Continuous (val (hG := hG)) := LinearMap.continuous_of_finiteDimensional _

open scoped Matrix.Norms.L2Operator in
/-- The operator norm `‖A(b)‖` of the value at `b` of a function `A` into `𝔤` is continuous in
`A`. -/
theorem continuous_norm_val_apply {β : Type*} (b : β) :
    Continuous fun A : β → LieSpace hG ↦ ‖val (A b)‖ :=
  (continuous_val.comp (continuous_apply b)).norm

/-! ### The exponential chart -/

theorem expU_mem (X : LieSpace hG) : expU (Complex.I • val X) ∈ G.carrier :=
  expU_I_smul_mem (val_mem X)

/-- **The exponential chart** `X ↦ e^{iX}` of `G` on `𝔤` (Core, `lem:haar-density`). -/
def expChart (X : LieSpace hG) : G.carrier := ⟨expU (Complex.I • val X), expU_mem X⟩

@[simp]
theorem coe_expChart (X : LieSpace hG) :
    ((expChart X : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) = expU (Complex.I • val X) :=
  rfl

@[simp]
theorem expChart_zero : expChart (0 : LieSpace hG) = 1 := Subtype.ext (by simp [expChart])

/-- `e^{-iX} = (e^{iX})⁻¹`. -/
@[simp]
theorem expChart_neg (X : LieSpace hG) : expChart (-X) = (expChart X)⁻¹ :=
  Subtype.ext (by simp [expChart, expU_inv])

/-- The exponential chart is continuous. -/
theorem continuous_expChart : Continuous (expChart (hG := hG)) :=
  (continuous_expU.comp (continuous_val.const_smul Complex.I)).subtype_mk _

/-- The exponential chart is measurable. -/
theorem measurable_expChart : Measurable (expChart (hG := hG)) :=
  continuous_expChart.measurable

variable (hG) in
open scoped Matrix.Norms.L2Operator in
/-- **The logarithm of the exponential chart**: `W ↦ arg W`, Mathlib's `Unitary.argSelfAdjoint`
(the logarithm `log W = i arg W` near `1`, `GaugeGroup.IsLogRadius.logM_eq`), projected onto
`𝔤`; a left inverse of `expChart` on the ball `‖X‖ < π` (`logChart_expChart`). -/
def logChart (W : G.carrier) : LieSpace hG :=
  (lieTrace hG).orthogonalProjectionOnto
    ((TraceSpace.equiv N).symm
      (Unitary.argSelfAdjoint ⟨(((W : (Matrix (Fin N) (Fin N) ℂ)ˣ)) : Mat), G.unitary _ W.2⟩ :
        Mat))

open scoped Matrix.Norms.L2Operator in
/-- **`logChart` is a left inverse of the exponential chart on the ball `‖X‖ < π`** (operator
norm; Core, `lem:logarithm`(i)). -/
theorem logChart_expChart {X : LieSpace hG} (hX : ‖val X‖ < Real.pi) :
    logChart hG (expChart X) = X := by
  have h := IsLogRadius.argSelfAdjoint_eq (W := expChart X) (val_mem X) hX
    (by rw [coe_expChart, expU_val])
  rw [logChart, h]
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self X

open scoped Matrix.Norms.L2Operator in
/-- **The exponential chart is injective on the ball `‖X‖ < π`** (operator norm; Core,
`lem:logarithm`(i), `lem:haar-density`, which uses the smaller ball `‖X‖ < log 2`). -/
theorem injOn_expChart : Set.InjOn (expChart (hG := hG)) {X | ‖val X‖ < Real.pi} :=
  fun X hX Y hY h ↦ by
    rw [← logChart_expChart hX, ← logChart_expChart (X := Y) hY, h]

open scoped Matrix.Norms.L2Operator in
/-- **`‖e^{iX} - 1‖ ≤ ‖X‖`** in the operator norm, for `X ∈ 𝔤` (Core, the proof of
`prop:boundary-change`(iii)): `iX` is skew-adjoint
(`NormedSpace.norm_exp_sub_one_le_of_mem_skewAdjoint`). -/
theorem norm_expChart_sub_one_le (X : LieSpace hG) :
    ‖(((expChart X : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
      ‖val X‖ := by
  rw [coe_expChart, expU_val]
  refine (NormedSpace.norm_exp_sub_one_le_of_mem_skewAdjoint
    (Complex.I_smul_mem_skewAdjoint_iff_isSelfAdjoint.2 (isHermitian_val X))).trans_eq ?_
  rw [norm_smul, Complex.norm_I, one_mul]

/-! ### The exponential chart of the gauge fields on a finite set -/

section ChartAt

open scoped Matrix.Norms.L2Operator

variable {β : Type*}

/-- **The exponential chart of the gauge fields on `β` centred at `z`**:
`X ↦ (e^{iX(b)} z(b))_b`. -/
def expChartAt (z : β → G.carrier) (X : β → LieSpace hG) : β → G.carrier :=
  fun b ↦ expChart (X b) * z b

@[simp]
theorem expChartAt_apply (z : β → G.carrier) (X : β → LieSpace hG) (b : β) :
    expChartAt z X b = expChart (X b) * z b :=
  rfl

@[simp]
theorem expChartAt_zero (z : β → G.carrier) : expChartAt z (0 : β → LieSpace hG) = z := by
  funext b
  simp [expChart_zero]

theorem continuous_expChartAt (z : β → G.carrier) :
    Continuous (expChartAt (hG := hG) z) :=
  continuous_pi fun b ↦ (continuous_expChart.comp (continuous_apply b)).mul continuous_const

/-- The exponential chart is jointly continuous in the centre and the point. -/
theorem continuous_expChartAt₂ :
    Continuous fun p : (β → G.carrier) × (β → LieSpace hG) ↦ expChartAt p.1 p.2 :=
  continuous_pi fun b ↦ (continuous_expChart.comp ((continuous_apply b).comp continuous_snd)).mul
    ((continuous_apply b).comp continuous_fst)

variable (hG) in
/-- **The inverse of the exponential chart centred at `w`**: `V ↦ (arg(V(b) w(b)⁻¹))_b`
(`logChart`). -/
def logChartAt (w V : β → G.carrier) : β → LieSpace hG :=
  fun b ↦ logChart hG (V b * (w b)⁻¹)

@[simp]
theorem logChartAt_apply (w V : β → G.carrier) (b : β) :
    logChartAt hG w V b = logChart hG (V b * (w b)⁻¹) :=
  rfl

/-- `logChartAt` is a left inverse of `expChartAt` on the functions with values in the ball
`‖X‖ < π` (operator norm). -/
theorem logChartAt_expChartAt (z : β → G.carrier) {X : β → LieSpace hG}
    (hX : ∀ b, ‖val (X b)‖ < Real.pi) : logChartAt hG z (expChartAt z X) = X := by
  funext b
  simp [mul_inv_cancel_right, logChart_expChart (hX b)]

/-- The exponential chart centred at `z` is injective on the functions with values in the ball
`‖X‖ < π` (operator norm; `injOn_expChart`). -/
theorem injOn_expChartAt (z : β → G.carrier) :
    Set.InjOn (expChartAt (hG := hG) z) (Set.univ.pi fun _ ↦ {X | ‖val X‖ < Real.pi}) :=
  fun _ hX _ hY h ↦ funext fun b ↦
    injOn_expChart (hX b trivial) (hY b trivial) (mul_right_cancel (congrFun h b))

end ChartAt

/-! ### The orthogonal projection onto `𝔤` -/

variable (hG) in
/-- **The orthogonal projection of `M_N(ℂ)` onto `𝔤`** for the real scalar product
`Re tr X^* Y` of `def:group`(ii) (`Submodule.orthogonalProjectionOnto`). -/
def proj : Mat →ₗ[ℝ] LieSpace hG :=
  (lieTrace hG).orthogonalProjectionOnto.toLinearMap ∘ₗ (TraceSpace.equiv N).symm.toLinearMap

/-- **`proj` is the identity on `𝔤`.** -/
@[simp]
theorem proj_val (X : LieSpace hG) : proj hG (val X) = X :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self X

theorem proj_eq_mk {A : Mat} (hA : A ∈ G.lie) : proj hG A = mk A hA := proj_val (mk A hA)

/-- The inclusion `𝔤 → M_N(ℂ)` as a continuous real linear map. -/
def valL : LieSpace hG →L[ℝ] Mat := LinearMap.toContinuousLinearMap val

@[simp]
theorem coe_valL : ⇑(valL (hG := hG)) = val := rfl

@[simp]
theorem toLinearMap_valL : (valL (hG := hG) : LieSpace hG →ₗ[ℝ] Mat) = val := rfl

variable (hG) in
/-- The orthogonal projection of `M_N(ℂ)` onto `𝔤` as a continuous real linear map. -/
def projL : Mat →L[ℝ] LieSpace hG := LinearMap.toContinuousLinearMap (proj hG)

@[simp]
theorem coe_projL : ⇑(projL hG) = proj hG := rfl

@[simp]
theorem toLinearMap_projL : (projL hG : Mat →ₗ[ℝ] LieSpace hG) = proj hG := rfl

open scoped Matrix.Norms.L2Operator in
/-- `logChart` is the projection onto `𝔤` of `arg W`. -/
theorem logChart_eq_proj (W : G.carrier) :
    logChart hG W = proj hG
      (Unitary.argSelfAdjoint ⟨((W : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat), G.unitary _ W.2⟩) :=
  rfl

open scoped Matrix.Norms.L2Operator in
/-- **`logChart` through the logarithm series near `1`** (Core, `lem:logarithm`(ii)): on the ball
`‖W - 1‖ ≤ r_G` of `G`, `logChart W` is the projection onto `𝔤` of `(1/i) log W`, with the logarithm
series (`IsLogRadius.logM_eq`); the projection changes nothing there, since `(1/i) log W ∈ 𝔤`
(`val_logChart_eq_smul_logM`). -/
theorem logChart_eq_proj_smul_logM {r : ℝ} (hr : G.IsLogRadius r) {W : G.carrier}
    (hW : ‖((W : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ r) :
    logChart hG W =
      proj hG ((1 / Complex.I : ℂ) • LogM ((W : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)) := by
  rw [logChart_eq_proj, hr.logM_eq hW, smul_smul, one_div, inv_mul_cancel₀ Complex.I_ne_zero,
    one_smul]

open scoped Matrix.Norms.L2Operator in
/-- **`logChart` is `(1/i) log` near `1`** (Core, `lem:logarithm`(ii)): on the ball `‖W - 1‖ ≤ r_G`
of `G`, `logChart W = (1/i) log W` in `M_N(ℂ)`, with the logarithm series. -/
theorem val_logChart_eq_smul_logM {r : ℝ} (hr : G.IsLogRadius r) {W : G.carrier}
    (hW : ‖((W : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ r) :
    val (logChart hG W) = (1 / Complex.I : ℂ) • LogM ((W : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) := by
  rw [logChart_eq_proj_smul_logM hr hW, proj_eq_mk (hr.smul_logM_mem_lie W.2 hW), val_mk]

variable (hG) in
/-- **The real linear map of `𝔤` defined by a real linear map `T` of `M_N(ℂ)`**: `proj ∘ T ∘ val`.
If `T` maps `𝔤` to itself, it is the restriction of `T` to `𝔤` (`compress_eq_restrict`); the
Core's determinants "of real linear maps of `𝔤`" (`eq:jacobian`) are those of these maps. -/
def compress (T : Mat →ₗ[ℝ] Mat) : LieSpace hG →ₗ[ℝ] LieSpace hG := proj hG ∘ₗ T ∘ₗ val

theorem compress_apply (T : Mat →ₗ[ℝ] Mat) (X : LieSpace hG) :
    compress hG T X = proj hG (T (val X)) := rfl

/-- If `T` maps `𝔤` to itself, `compress T` is the restriction of `T`. -/
theorem val_compress_of_mapsTo {T : Mat →ₗ[ℝ] Mat} (hT : Set.MapsTo T G.lie G.lie)
    (X : LieSpace hG) : val (compress hG T X) = T (val X) := by
  rw [compress_apply, proj_eq_mk (hT (val_mem X)), val_mk]

/-- **If `T` maps `𝔤` to itself, `compress T` is the restriction `LinearMap.restrict` of `T`**
(read on `TraceSpace N`) to `𝔤`. -/
theorem compress_eq_restrict {T : Mat →ₗ[ℝ] Mat} (hT : Set.MapsTo T G.lie G.lie) :
    compress hG T =
      (((TraceSpace.equiv N).symm.toLinearMap ∘ₗ T ∘ₗ (TraceSpace.equiv N).toLinearMap).restrict
        (p := lieTrace hG) (q := lieTrace hG) fun _ hX ↦ hT hX) :=
  LinearMap.ext fun X ↦ ext (val_compress_of_mapsTo hT X)

@[simp]
theorem compress_id : compress hG LinearMap.id = LinearMap.id :=
  LinearMap.ext proj_val

@[simp]
theorem compress_one : compress hG 1 = 1 :=
  compress_id

theorem compress_add (T U : Mat →ₗ[ℝ] Mat) : compress hG (T + U) = compress hG T + compress hG U :=
  LinearMap.ext fun _ ↦ map_add (proj hG) _ _

theorem compress_sub (T U : Mat →ₗ[ℝ] Mat) : compress hG (T - U) = compress hG T - compress hG U :=
  LinearMap.ext fun _ ↦ map_sub (proj hG) _ _

theorem compress_smul (c : ℝ) (T : Mat →ₗ[ℝ] Mat) : compress hG (c • T) = c • compress hG T :=
  LinearMap.ext fun _ ↦ map_smul (proj hG) _ _

/-- **`compress` is multiplicative on the maps which preserve `𝔤`**: if `U` maps `𝔤` to itself,
`compress (T ∘ U) = compress T ∘ compress U`. -/
theorem compress_comp_of_mapsTo (T : Mat →ₗ[ℝ] Mat) {U : Mat →ₗ[ℝ] Mat}
    (hU : Set.MapsTo U G.lie G.lie) : compress hG (T ∘ₗ U) = compress hG T ∘ₗ compress hG U :=
  LinearMap.ext fun X ↦ by
    rw [LinearMap.comp_apply, compress_apply, compress_apply, val_compress_of_mapsTo hU]
    rfl

open scoped Matrix.Norms.L2Operator in
/-- **The derivative of a map of `M_N(ℂ)` read on `𝔤`**: if `φ` has the real derivative `φ'` at
`val x`, the map `η ↦ proj (φ (val η))` of `𝔤` has at `x` the derivative `compress φ'`. -/
theorem hasFDerivAt_proj_comp {φ : Mat → Mat} {φ' : Mat →L[ℝ] Mat} {x : LieSpace hG}
    (hφ : HasFDerivAt φ φ' (val x)) :
    HasFDerivAt (fun η ↦ proj hG (φ (val η)))
      (compress hG (φ' : Mat →ₗ[ℝ] Mat)).toContinuousLinearMap x := by
  refine ((projL hG).hasFDerivAt.comp x (hφ.comp x valL.hasFDerivAt)).congr_fderiv ?_
  ext X : 1
  rfl

/-! ### The adjoint action of `G` on `𝔤` -/

section Ad

variable (hG) in
/-- **The adjoint action of an element of `G` on `𝔤`**, a linear isometry (Core, `lem:norms`(iii):
`Ad_w` preserves `𝔤` and the Hilbert–Schmidt norm). -/
def adIsometry {w : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hw : w ∈ G.carrier) :
    LieSpace hG ≃ₗᵢ[ℝ] LieSpace hG where
  toFun X := mk (Ad w (val X)) (Ad_mem_lie hw (val_mem X))
  invFun X := mk (Ad w⁻¹ (val X)) (Ad_mem_lie (G.carrier.inv_mem hw) (val_mem X))
  map_add' X Y := ext (by simp [val_mk, Ad_add])
  map_smul' c X := ext (by
    simp only [val_mk, map_smul, RingHom.id_apply, Ad, Matrix.mul_smul, Matrix.smul_mul])
  left_inv X := ext (by simp [val_mk, Ad_inv_Ad])
  right_inv X := ext (by simp [val_mk, ← Ad_mul])
  norm_map' X := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, norm_eq_hs, val_mk, hs_Ad hw]

variable {w w' : (Matrix (Fin N) (Fin N) ℂ)ˣ}

@[simp]
theorem val_adIsometry (hw : w ∈ G.carrier) (X : LieSpace hG) :
    val (adIsometry hG hw X) = Ad w (val X) :=
  rfl

@[simp]
theorem adIsometry_symm (hw : w ∈ G.carrier) :
    (adIsometry hG hw).symm = adIsometry hG (G.carrier.inv_mem hw) :=
  rfl

@[simp]
theorem adIsometry_one : adIsometry hG G.carrier.one_mem = LinearIsometryEquiv.refl ℝ _ :=
  LinearIsometryEquiv.ext fun X ↦ ext (by simp [Ad])

theorem adIsometry_mul (hw : w ∈ G.carrier) (hw' : w' ∈ G.carrier) :
    adIsometry hG (G.carrier.mul_mem hw hw') = (adIsometry hG hw').trans (adIsometry hG hw) :=
  LinearIsometryEquiv.ext fun X ↦ ext (by simp [Ad_mul])

variable (hG) in
/-- **The adjoint representation of `G` on `𝔤`**, by linear isometries. -/
def adHom : G.carrier →* (LieSpace hG ≃ₗᵢ[ℝ] LieSpace hG) where
  toFun w := adIsometry hG w.2
  map_one' := adIsometry_one
  map_mul' w w' := adIsometry_mul w.2 w'.2

@[simp]
theorem adHom_apply (w : G.carrier) : adHom hG w = adIsometry hG w.2 :=
  rfl

/-- **The orthogonal projection onto `𝔤` commutes with `Ad_w`** for `w ∈ G`: `Ad_w` is an isometry
of `M_N(ℂ)` which preserves `𝔤`, hence also its orthogonal complement (Core, `lem:norms`(iii)). -/
theorem proj_Ad (hw : w ∈ G.carrier) (X : Mat) :
    proj hG (Ad w X) = adIsometry hG hw (proj hG X) := by
  set K := lieTrace hG
  set f := TraceSpace.adIsometry (G.unitary w hw)
  set x := (TraceSpace.equiv N).symm X
  have key : K.starProjection (f x) = f (K.starProjection x) := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (Ad_mem_lie hw (K.starProjection_apply_mem x)) fun z hz ↦ ?_
    rw [← f.map_sub, ← f.apply_symm_apply z, f.inner_map_map]
    exact Submodule.starProjection_inner_eq_zero x _
      (Ad_mem_lie (G.carrier.inv_mem hw) hz)
  exact ext key

/-- **The exponential chart is covariant**: `e^{i Ad_w X} = w e^{iX} w⁻¹` for `w ∈ G`. -/
theorem expChart_adIsometry (hw : w ∈ G.carrier) (X : LieSpace hG) :
    expChart (adIsometry hG hw X) = ⟨w, hw⟩ * expChart X * (⟨w, hw⟩ : G.carrier)⁻¹ :=
  Subtype.ext <| by
    simp only [coe_expChart, Subgroup.coe_mul, Subgroup.coe_inv, val_adIsometry, expU_conj,
      Ad_smul]

/-- **The exponential chart is covariant**: `e^{i Ad_w X} = w e^{iX} w⁻¹`
(`expChart_adIsometry`). -/
theorem expChart_adHom (w : G.carrier) (X : LieSpace hG) :
    expChart (adHom hG w X) = w * expChart X * w⁻¹ :=
  expChart_adIsometry w.2 X

end Ad

end LieSpace

end GaugeGroup

end CoreLean
