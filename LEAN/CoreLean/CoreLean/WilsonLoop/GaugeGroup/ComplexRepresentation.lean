module

public import CoreLean.LieAlgebra
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.ExtendSelfAdjoint
public import CoreLean.WilsonLoop.GaugeGroup.LieSpace
public import CoreLean.WilsonLoop.GaugeGroup.OneParamProduct
public import CoreLean.WilsonLoop.GaugeGroup.Representation

@[expose] public section

/-!
# The complexified differential of a representation and its exponential

[WL] reads the transports `π(U(J))` of the loops at complex fields, the configurations
`e^{iηH}e^{iηa'}U` of the large-field step (`lem:tensor-size`, `lem:tensor-members`), through
`π(e^{iX}) = e^{iπ_*(X)}` for `X ∈ 𝔤^c`, with the complex-linear extension `π_*` of the
differential and the bound `‖π_*(X)‖ ≤ c_π(‖X₁‖ + ‖X₂‖)`, `X = X₁ + iX₂` (the paragraph before
`eq:tensor-size-condition`).  This file builds these objects.

* The differential `A ↦ dπ(iA)` of `CoreLean.WilsonLoop.UnitaryRep.differential` is additive
  (`UnitaryRep.IsDifferential.add`), by the Lie product formula on both sides of `π`, hence
  real-linear on `𝔤` (`UnitaryRep.differentialₗ`); [WL] and the Core take this for granted (Hall,
  Theorem 3.28).
* `π_*` is its complex-linear extension to `𝔤^c = 𝔤 ⊕ i𝔤` (`UnitaryRep.complexDifferential`), with
  [WL]'s `‖π_*(X)‖ ≤ c_π(‖ℜX‖ + ‖ℑX‖)` on `𝔤^c` in the operator norm, hence `≤ 2c_π‖X‖`.
* `π_c(e^{iX}) := e^{iπ_*(X)}` (`UnitaryRep.complexExp`) is entire in `X`, equals `π(e^{iX})` for
  `X ∈ 𝔤`, and has norm at most `e^{c_π(‖ℜX‖ + ‖ℑX‖)} ≤ e^{2c_π‖X‖}` on `𝔤^c`.
* `π_*(Y)` is Hermitian for `Y ∈ 𝔤` ([WL] `app:conventions`), and `π_*` and `π_c` are
  equivariant, `π_*(Ad_g X) = π(g)π_*(X)π(g)⁻¹` on `𝔤^c` (the proofs of `lem:lasso` and of
  `eq:casimir-number`; the covariance in the proof of `lem:new-insertions`).

## Main definitions

* `CoreLean.WilsonLoop.UnitaryRep.differentialₗ π hG`: `A ↦ dπ(iA)`, a real-linear map on
  `𝔤 = GaugeGroup.LieSpace hG`.
* `CoreLean.WilsonLoop.UnitaryRep.complexDifferential π hG`: `π_*`, a continuous complex-linear map
  of `M_N(ℂ)` with `π_*(A) = -i dπ(iA)` on `𝔤`.
* `CoreLean.WilsonLoop.UnitaryRep.complexExp π hG X`: `π_c(e^{iX}) = e^{iπ_*(X)}`.

## Main statements

* `CoreLean.WilsonLoop.UnitaryRep.IsDifferential.add`: `dπ(i(A + B)) = dπ(iA) + dπ(iB)`.
* `CoreLean.WilsonLoop.UnitaryRep.norm_complexDifferential_le_add`,
  `UnitaryRep.norm_complexDifferential_le`: `‖π_*(X)‖ ≤ c_π(‖ℜX‖ + ‖ℑX‖) ≤ 2c_π‖X‖` for `X ∈ 𝔤^c`.
* `CoreLean.WilsonLoop.UnitaryRep.isHermitian_complexDifferential_of_mem_lie`: `π_*(A)` is Hermitian
  for `A ∈ 𝔤`; `UnitaryRep.complexDifferential_conjTranspose`: `π_*(X^*) = π_*(X)^*`.
* `CoreLean.WilsonLoop.UnitaryRep.complexDifferential_Ad`, `UnitaryRep.complexExp_Ad`:
  `π_*(Ad_g X) = Ad_{π(g)} π_*(X)` and `π_c(e^{i Ad_g X}) = Ad_{π(g)} π_c(e^{iX})` for `g ∈ G`,
  `X ∈ 𝔤^c`.
* `CoreLean.WilsonLoop.UnitaryRep.conjTranspose_complexExp`: `π_c(e^{iX})^* = π_c(e^{-iX^*})`.
* `CoreLean.WilsonLoop.UnitaryRep.complexExp_of_mem_lie`: `π_c(e^{iA}) = π(e^{iA})` for `A ∈ 𝔤`.
* `CoreLean.WilsonLoop.UnitaryRep.norm_complexExp_of_mem_lie`,
  `UnitaryRep.norm_complexExp_sub_one_le_of_mem_lie`,
  `UnitaryRep.norm_complexExp_sub_one_le_repConst_mul`: `‖π(e^{iA})‖ = 1` and
  `‖π(e^{iA}) - 1‖ ≤ ‖π_*(A)‖ ≤ c_π‖A‖` for `A ∈ 𝔤`.
* `CoreLean.WilsonLoop.UnitaryRep.norm_complexExp_le_add`, `UnitaryRep.norm_complexExp_le`:
  `‖π_c(e^{iX})‖ ≤ e^{c_π(‖ℜX‖ + ‖ℑX‖)} ≤ e^{2c_π‖X‖}` for `X ∈ 𝔤^c`.
* `CoreLean.WilsonLoop.UnitaryRep.analyticAt_complexExp`: `X ↦ π_c(e^{iX})` is entire.

## Implementation notes

* The objects are built for every continuous unitary representation `π : UnitaryRep G n`
  (`GaugeGroup/UnitaryRep.lean`).  [WL] states them for an irreducible `π`, and irreducibility is
  not used; for `π : Irrep G` they are applied to `π.toUnitaryRep`.
* The holomorphic extension of `π` to the complexified group `G^c` as a homomorphism (the
  universal complexification of a compact group) is not built: its well-definedness on `G^c`, where
  a matrix has several factorisations into exponentials, is a theorem of Lie theory which [WL]
  uses only through its values on exponentials.  The complexified transports are therefore read
  on the exponentials `e^{iX}`, `X ∈ 𝔤^c`, and on the moved configurations `e^{iB}V` through the
  exponents of their bonds (`Lattice/ComplexTransport.lean`).
* `π_*` is defined on all of `M_N(ℂ)` (`LinearMap.extendSelfAdjoint` of `A ↦ -i dπ(i proj A)` on
  the Hermitian matrices, `proj` the orthogonal projection onto `𝔤`), so that it is a continuous
  linear map of `M_N(ℂ)` with the analytic API of Mathlib; on `𝔤^c` it is the complex-linear
  extension of `A ↦ -i dπ(iA)`, and its values off `𝔤^c` are not used.
* The bounds are in the operator norm.  [WL] states `‖π(e^{iX})‖ ≤ e^{c'_π|X|}` with
  `c'_π = 2√N c_π` and the norm `|X|` of the test functions; it follows from
  `UnitaryRep.norm_complexExp_le_add` as in [WL], by `‖X_j‖ ≤ √N|X_j|` for the parts `X_j ∈ 𝔤`
  (`GaugeGroup.LieSpace.norm_val_le`) and `|X_j| ≤ |X|`.

## References

* [WL] `eq:representation-constant`; the paragraph before `eq:tensor-size-condition` (proof of
  `lem:tensor-size`); `app:conventions` ("The Lie algebra"); the conventions after `eq:average`
  in `sec:coarse-loop`; the proofs of `lem:lasso` and of `eq:casimir-number`.
* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, Theorems 2.11, 2.14, 3.28.
-/

open Complex Filter Topology

open scoped Matrix Matrix.Norms.L2Operator ComplexStarModule

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace UnitaryRep

/-- **The differential is additive** ([WL] uses that `dπ` is linear on `Lie G`, Hall,
Theorem 3.28): if `π(e^{itA}) = e^{tD}` and `π(e^{itB}) = e^{tD'}`, then
`π(e^{it(A + B)}) = e^{t(D + D')}`, by the Lie product formula
`(e^{itA/k} e^{itB/k})^k → e^{it(A + B)}` in `G` (`GaugeGroup.tendsto_oneParam_mul_pow`) and in the
matrices of size `n` (upstream's `CoreLean.lie_product`), and the continuity of `π`. -/
theorem IsDifferential.add {π : UnitaryRep G n} {A B : Mat} (hA : A ∈ G.lie) (hB : B ∈ G.lie)
    (hAB : A + B ∈ G.lie) {D D' : Matrix (Fin n) (Fin n) ℂ} (h : π.IsDifferential A D)
    (h' : π.IsDifferential B D') : π.IsDifferential (A + B) (D + D') := by
  rw [isDifferential_iff hAB]
  intro t
  set g : ℕ → G.carrier := fun k ↦ (G.oneParam hA (t / k) * G.oneParam hB (t / k)) ^ k
  have hg : Tendsto g atTop (𝓝 (G.oneParam hAB t)) :=
    GaugeGroup.tendsto_oneParam_mul_pow hA hB hAB t
  have h1 := (π.continuous_toMatrix.tendsto _).comp hg
  have h2 : (fun k ↦ (π (g k) : Matrix (Fin n) (Fin n) ℂ)) = fun k : ℕ ↦
      (NormedSpace.exp ((k : ℂ)⁻¹ • (t • D)) * NormedSpace.exp ((k : ℂ)⁻¹ • (t • D'))) ^ k := by
    funext k
    have e (s : ℝ) (E : Matrix (Fin n) (Fin n) ℂ) :
        (s / k : ℝ) • E = (k : ℂ)⁻¹ • (s • E) := by
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul]
      congr 1
      push_cast
      ring
    simp only [g, map_pow, map_mul, SubmonoidClass.coe_pow, Submonoid.coe_mul,
      (isDifferential_iff hA).1 h, (isDifferential_iff hB).1 h', e]
  have h3 := lie_product norm_one_mat_le (t • D) (t • D')
  rw [← smul_add, ← h2] at h3
  exact tendsto_nhds_unique h1 h3

/-! ### The differential as a real-linear map of `𝔤` -/

variable (π : UnitaryRep G n) (hG : G.LieInput)

open GaugeGroup.LieSpace in
/-- **The differential of `π` as a real-linear map of `𝔤`**: `A ↦ dπ(iA)` on the Euclidean space
`𝔤 = GaugeGroup.LieSpace hG` (Hall, Theorem 3.28; [WL] `eq:representation-constant`).  It is
additive by `IsDifferential.add`, which needs `𝔤` to be closed under addition (the first
sentence of `lem:lie-algebra` of the Core, `GaugeGroup.LieInput`). -/
def differentialₗ : GaugeGroup.LieSpace hG →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun X := π.differential (val_mem X)
  map_add' X Y := by
    have h := (π.isDifferential_differential (val_mem X)).add (val_mem X) (val_mem Y)
      (by rw [← map_add]; exact val_mem _) (π.isDifferential_differential (val_mem Y))
    rw [← map_add] at h
    exact (h.eq_differential _).symm
  map_smul' r X := by
    have h := (π.isDifferential_differential (val_mem X)).smul r
    rw [Complex.coe_smul, ← map_smul] at h
    exact (h.eq_differential _).symm

open GaugeGroup.LieSpace in
theorem differentialₗ_apply (X : GaugeGroup.LieSpace hG) :
    π.differentialₗ hG X = π.differential (val_mem X) :=
  rfl

@[simp]
theorem differentialₗ_mk {A : Mat} (hA : A ∈ G.lie) :
    π.differentialₗ hG (GaugeGroup.LieSpace.mk A hA) = π.differential hA :=
  rfl

/-! ### The complexified differential `π_*` -/

/-- **The complexified differential `π_*` of a representation** ([WL], the paragraph before
`eq:tensor-size-condition` in the proof of `lem:tensor-size`): the complex-linear map of `M_N(ℂ)`
with `π_*(A) = -i dπ(iA)` for `A ∈ 𝔤`, so that `π(e^{iA}) = e^{iπ_*(A)}`
(`UnitaryRep.complexExp_of_mem_lie`), and `π_*(A + iB) = π_*(A) + iπ_*(B)` on `𝔤^c = 𝔤 ⊕ i𝔤`.  It is
the complex-linear extension (`LinearMap.extendSelfAdjoint`) of `A ↦ -i dπ(i proj A)` on the
Hermitian matrices, with the orthogonal projection `proj` onto `𝔤`; only its values on `𝔤^c`
are meaningful. -/
def complexDifferential : Mat →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap
    ((-I) • (π.differentialₗ hG ∘ₗ GaugeGroup.LieSpace.proj hG ∘ₗ
      (selfAdjoint.submodule ℝ Mat).subtype)).extendSelfAdjoint

/-- `π_*(A) = -i dπ(iA)` for `A ∈ 𝔤`. -/
theorem complexDifferential_of_mem_lie {A : Mat} (hA : A ∈ G.lie) :
    π.complexDifferential hG A = -I • π.differential hA := by
  have e := (((-I) • (π.differentialₗ hG ∘ₗ GaugeGroup.LieSpace.proj hG ∘ₗ
      (selfAdjoint.submodule ℝ Mat).subtype))).extendSelfAdjoint_apply_coe ⟨A, hA.1⟩
  rw [complexDifferential, LinearMap.coe_toContinuousLinearMap']
  refine e.trans ?_
  change -I • π.differentialₗ hG (GaugeGroup.LieSpace.proj hG A) = _
  rw [GaugeGroup.LieSpace.proj_eq_mk hA, differentialₗ_mk]

/-- `‖π_*(A)‖ ≤ c_π ‖A‖` for `A ∈ 𝔤` ([WL] `eq:representation-constant`). -/
theorem norm_complexDifferential_le_of_mem_lie {A : Mat} (hA : A ∈ G.lie) :
    ‖π.complexDifferential hG A‖ ≤ π.repConst * ‖A‖ := by
  rw [π.complexDifferential_of_mem_lie hG hA, norm_smul, norm_neg, norm_I, one_mul]
  exact norm_le_repConst_mul hA (π.isDifferential_differential hA)

/-- **`‖π_*(X)‖ ≤ c_π (‖ℜX‖ + ‖ℑX‖)` for `X ∈ 𝔤^c`** ([WL], before `eq:tensor-size-condition`:
`‖π_*(X)‖ ≤ c_π(‖X₁‖ + ‖X₂‖)` for `X = X₁ + iX₂`, `X₁, X₂ ∈ 𝔤`): `π_*` is complex-linear, the real
and imaginary parts of `X` lie in `𝔤`, and `‖π_*(A)‖ ≤ c_π ‖A‖` on `𝔤`. -/
theorem norm_complexDifferential_le_add {X : Mat} (hX : X ∈ G.lieC) :
    ‖π.complexDifferential hG X‖ ≤ π.repConst * (‖(ℜ X : Mat)‖ + ‖(ℑ X : Mat)‖) := by
  conv_lhs => rw [← realPart_add_I_smul_imaginaryPart X, map_add, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_I, one_mul, mul_add]
  exact add_le_add (π.norm_complexDifferential_le_of_mem_lie hG (GaugeGroup.realPart_mem_lie hX))
    (π.norm_complexDifferential_le_of_mem_lie hG (GaugeGroup.imaginaryPart_mem_lie hX))

/-- **`‖π_*(X)‖ ≤ 2 c_π ‖X‖` for `X ∈ 𝔤^c`**: `UnitaryRep.norm_complexDifferential_le_add` with
`‖ℜX‖, ‖ℑX‖ ≤ ‖X‖`.  [WL] bounds the parts instead in the norm `|X|` of the test functions,
`‖X_j‖ ≤ √N |X_j| ≤ √N |X|`, whence `c'_π = 2√N c_π`. -/
theorem norm_complexDifferential_le {X : Mat} (hX : X ∈ G.lieC) :
    ‖π.complexDifferential hG X‖ ≤ 2 * π.repConst * ‖X‖ := by
  refine (π.norm_complexDifferential_le_add hG hX).trans ?_
  have h₁ : ‖(ℜ X : Mat)‖ ≤ ‖X‖ := realPart.norm_le X
  have h₂ : ‖(ℑ X : Mat)‖ ≤ ‖X‖ := imaginaryPart.norm_le X
  nlinarith [π.repConst_nonneg]

/-! ### Hermitian values and equivariance of `π_*` -/

/-- **`π_*(A)` is Hermitian for `A ∈ 𝔤`** ([WL] `app:conventions`: for a unitary representation
`π` and `Y ∈ 𝔤`, `π_*(Y) = -i dπ(iY)` is a Hermitian matrix): `dπ(iA)` is skew-adjoint
(`UnitaryRep.IsDifferential.mem_skewAdjoint`). -/
theorem isHermitian_complexDifferential_of_mem_lie {A : Mat} (hA : A ∈ G.lie) :
    (π.complexDifferential hG A).IsHermitian := by
  have hD : star (π.differential hA) = -π.differential hA :=
    skewAdjoint.mem_iff.1 ((π.isDifferential_differential hA).mem_skewAdjoint hA)
  rw [π.complexDifferential_of_mem_lie hG hA, Matrix.IsHermitian, Matrix.conjTranspose_smul,
    ← Matrix.star_eq_conjTranspose, hD, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
    smul_neg, neg_smul]

/-- On a Hermitian matrix `H`, `π_*(H) = π_*(proj H)`, with the orthogonal projection `proj` onto
`𝔤`: the definition of `π_*` as the complex-linear extension of `H ↦ -i dπ(i proj H)`. -/
theorem complexDifferential_coe_selfAdjoint (H : selfAdjoint Mat) :
    π.complexDifferential hG H =
      π.complexDifferential hG (GaugeGroup.LieSpace.val (GaugeGroup.LieSpace.proj hG H)) := by
  have e := (((-I) • (π.differentialₗ hG ∘ₗ GaugeGroup.LieSpace.proj hG ∘ₗ
      (selfAdjoint.submodule ℝ Mat).subtype))).extendSelfAdjoint_apply_coe H
  rw [π.complexDifferential_of_mem_lie hG (GaugeGroup.LieSpace.val_mem _), complexDifferential,
    LinearMap.coe_toContinuousLinearMap']
  exact e

/-- **`π_*` commutes with the adjoint**: `π_*(X^*) = π_*(X)^*`.  On `𝔤^c` this is the
complex-linearity of `π_*` and its Hermitian values on `𝔤`
(`UnitaryRep.isHermitian_complexDifferential_of_mem_lie`); off `𝔤^c` it is read through the
extension which defines `π_*` (`UnitaryRep.complexDifferential_coe_selfAdjoint`), whose values there
are not used by [WL]. -/
@[simp]
theorem complexDifferential_conjTranspose (X : Mat) :
    π.complexDifferential hG Xᴴ = (π.complexDifferential hG X)ᴴ := by
  have hH (H : selfAdjoint Mat) :
      (π.complexDifferential hG H)ᴴ = π.complexDifferential hG H := by
    rw [complexDifferential_coe_selfAdjoint]
    exact (π.isHermitian_complexDifferential_of_mem_lie hG (GaugeGroup.LieSpace.val_mem _)).eq
  have h₁ : (ℜ X : Mat)ᴴ = ℜ X := (ℜ X).2.star_eq
  have h₂ : (ℑ X : Mat)ᴴ = ℑ X := (ℑ X).2.star_eq
  conv_lhs => rw [← realPart_add_I_smul_imaginaryPart X]
  conv_rhs => rw [← realPart_add_I_smul_imaginaryPart X]
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, h₁, h₂, map_add, map_smul, map_add,
    map_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hH, hH]

/-- **`π_*(A)` is Hermitian for every Hermitian `A`**:
`UnitaryRep.complexDifferential_conjTranspose`. For `A ∈ 𝔤` this is
`UnitaryRep.isHermitian_complexDifferential_of_mem_lie`, the statement of [WL]. -/
theorem isHermitian_complexDifferential {A : Mat} (hA : A.IsHermitian) :
    (π.complexDifferential hG A).IsHermitian := by
  rw [Matrix.IsHermitian, ← complexDifferential_conjTranspose, hA.eq]

/-- **`π_*` is equivariant on `𝔤`**: `π_*(Ad_g A) = Ad_{π(g)} π_*(A)` for `g ∈ G` and `A ∈ 𝔤`
(`UnitaryRep.IsDifferential.Ad`). -/
theorem complexDifferential_Ad_of_mem_lie (g : G.carrier) {A : Mat} (hA : A ∈ G.lie) :
    π.complexDifferential hG (Ad g A) = Ad (π.toGL g) (π.complexDifferential hG A) := by
  rw [π.complexDifferential_of_mem_lie hG (G.Ad_mem_lie g.2 hA),
    π.complexDifferential_of_mem_lie hG hA,
    ← ((π.isDifferential_differential hA).Ad g).eq_differential, Ad_smul]

/-- **`π_*` is equivariant on `𝔤^c`** ([WL]: `π(g)π_*(X)π(g)⁻¹ = π_*(Ad(g)X)`, in the proofs of
`lem:lasso` and of `eq:casimir-number`): `π_*(Ad_g X) = Ad_{π(g)} π_*(X)`, that is
`π(g) π_*(X) π(g)⁻¹` (`UnitaryRep.Ad_toGL`), for `g ∈ G` and `X ∈ 𝔤^c`, by complex linearity from
`UnitaryRep.complexDifferential_Ad_of_mem_lie`. -/
theorem complexDifferential_Ad (g : G.carrier) {X : Mat} (hX : X ∈ G.lieC) :
    π.complexDifferential hG (Ad g X) = Ad (π.toGL g) (π.complexDifferential hG X) := by
  obtain ⟨A, hA, B, hB, rfl⟩ := hX
  rw [Ad_add, Ad_smul, map_add, map_smul, π.complexDifferential_Ad_of_mem_lie hG g hA,
    π.complexDifferential_Ad_of_mem_lie hG g hB, map_add, map_smul, Ad_add, Ad_smul]

/-! ### The exponential `π(e^{iX}) = e^{iπ_*(X)}` -/

/-- **The transport `π(e^{iX}) = e^{iπ_*(X)}` at `X ∈ 𝔤^c`** ([WL], before
`eq:tensor-size-condition` in the proof of `lem:tensor-size`): the holomorphic extension to the
complexified exponentials of `X ↦ π(e^{iX})` on `𝔤` (`UnitaryRep.complexExp_of_mem_lie`), entire in
`X` (`UnitaryRep.analyticAt_complexExp`), with `‖π(e^{iX})‖ ≤ e^{2c_π‖X‖}` on `𝔤^c`
(`UnitaryRep.norm_complexExp_le`). -/
def complexExp (X : Mat) : Matrix (Fin n) (Fin n) ℂ :=
  NormedSpace.exp (I • π.complexDifferential hG X)

theorem complexExp_def (X : Mat) :
    π.complexExp hG X = NormedSpace.exp (I • π.complexDifferential hG X) :=
  rfl

/-- **`π_c(e^{iA}) = π(e^{iA})` for `A ∈ 𝔤`**: the complexified exponential extends the
representation along the exponential of `𝔤`. -/
theorem complexExp_of_mem_lie {A : Mat} (hA : A ∈ G.lie) :
    π.complexExp hG A = π ⟨expU (I • A), GaugeGroup.expU_I_smul_mem hA⟩ := by
  have e : (⟨expU (I • A), GaugeGroup.expU_I_smul_mem hA⟩ : G.carrier) = G.oneParam hA 1 :=
    Subtype.ext (by simp)
  rw [e, (isDifferential_iff hA).1 (π.isDifferential_differential hA) 1, one_smul, complexExp_def,
    π.complexDifferential_of_mem_lie hG hA, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]

@[simp]
theorem complexExp_zero : π.complexExp hG 0 = 1 := by
  simp [complexExp_def]

/-- `π_c(e^{-iX}) π_c(e^{iX}) = 1`: the transport backwards along a bond. -/
theorem complexExp_neg_mul (X : Mat) : π.complexExp hG (-X) * π.complexExp hG X = 1 := by
  rw [complexExp_def, complexExp_def, map_neg, smul_neg,
    ← Matrix.exp_add_of_commute _ _ ((Commute.refl (I • π.complexDifferential hG X)).neg_left),
    neg_add_cancel, NormedSpace.exp_zero]

/-- `π_c(e^{iX}) π_c(e^{-iX}) = 1`. -/
theorem complexExp_mul_neg (X : Mat) : π.complexExp hG X * π.complexExp hG (-X) = 1 := by
  simpa using π.complexExp_neg_mul hG (-X)

/-- **The complexified exponential is equivariant**: `π_c(e^{i Ad_g X}) = Ad_{π(g)} π_c(e^{iX})`,
that is `π(g) π_c(e^{iX}) π(g)⁻¹` (`UnitaryRep.Ad_toGL`), for `g ∈ G` and `X ∈ 𝔤^c`: the covariance
of the transports at complex fields under the gauge transformations with values in `G` ([WL] the
proof of `lem:new-insertions`, "Covariance"). -/
theorem complexExp_Ad (g : G.carrier) {X : Mat} (hX : X ∈ G.lieC) :
    π.complexExp hG (Ad g X) = Ad (π.toGL g) (π.complexExp hG X) := by
  rw [complexExp_def, complexExp_def, π.complexDifferential_Ad hG g hX, ← Ad_smul]
  exact Matrix.exp_units_conj (π.toGL g) _

/-- **The adjoint of a transport at a complex field**: `π_c(e^{iX})^* = π_c(e^{-iX^*})`. -/
theorem conjTranspose_complexExp (X : Mat) :
    (π.complexExp hG X)ᴴ = π.complexExp hG (-Xᴴ) := by
  rw [complexExp_def, complexExp_def, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul,
    map_neg, complexDifferential_conjTranspose, smul_neg, ← neg_smul, Complex.star_def,
    Complex.conj_I]

/-- **`π_c(e^{iA})` is unitary for `A ∈ 𝔤`**: it is `π(e^{iA})`
(`UnitaryRep.complexExp_of_mem_lie`); the transports at real fields ([WL] `lem:tensor-size`,
`lem:new-insertions`). -/
theorem complexExp_mem_unitary_of_mem_lie {A : Mat} (hA : A ∈ G.lie) :
    π.complexExp hG A ∈ unitary (Matrix (Fin n) (Fin n) ℂ) := by
  rw [π.complexExp_of_mem_lie hG hA]
  exact (π _).2

/-- **`‖π(e^{iA})‖ = 1` for `A ∈ 𝔤`**, in the operator norm (the transports at real fields in
[WL] `lem:tensor-size`): `π_c(e^{iA}) = π(e^{iA})` is unitary, of positive size. -/
theorem norm_complexExp_of_mem_lie [NeZero n] {A : Mat} (hA : A ∈ G.lie) :
    ‖π.complexExp hG A‖ = 1 := by
  rw [π.complexExp_of_mem_lie hG hA]
  exact π.norm_apply _

/-- **`‖π(e^{iA}) - 1‖ ≤ ‖π_*(A)‖` for `A ∈ 𝔤`** ([WL] `sec:coarse-loop`, the conventions after
`eq:average`: `‖π(e^{iY}) - 1‖ ≤ ‖π_*(Y)‖ ≤ c_π‖Y‖`): `e^{iπ_*(A)}` is the end point of the unitary
one-parameter group `t ↦ e^{itπ_*(A)}`, which moves at speed `‖π_*(A)‖`. -/
theorem norm_complexExp_sub_one_le_of_mem_lie {A : Mat} (hA : A ∈ G.lie) :
    ‖π.complexExp hG A - 1‖ ≤ ‖π.complexDifferential hG A‖ := by
  have e : I • π.complexDifferential hG A = π.differential hA := by
    rw [π.complexDifferential_of_mem_lie hG hA, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]
  have hn : ‖π.complexDifferential hG A‖ = ‖I • π.complexDifferential hG A‖ := by
    rw [norm_smul, norm_I, one_mul]
  rw [complexExp_def, hn, e]
  exact (π.isDifferential_differential hA).norm_exp_sub_one_le hA

/-- **`‖π(e^{iA}) - 1‖ ≤ c_π‖A‖` for `A ∈ 𝔤`** ([WL] `sec:coarse-loop`, the conventions after
`eq:average`), from `UnitaryRep.norm_complexExp_sub_one_le_of_mem_lie` and
`UnitaryRep.norm_complexDifferential_le_of_mem_lie`. -/
theorem norm_complexExp_sub_one_le_repConst_mul {A : Mat} (hA : A ∈ G.lie) :
    ‖π.complexExp hG A - 1‖ ≤ π.repConst * ‖A‖ :=
  (π.norm_complexExp_sub_one_le_of_mem_lie hG hA).trans
    (π.norm_complexDifferential_le_of_mem_lie hG hA)

/-- **`‖π(e^{iX})‖ ≤ e^{c_π(‖ℜX‖ + ‖ℑX‖)}` for `X ∈ 𝔤^c`** ([WL], before
`eq:tensor-size-condition`), in the operator norm, from `‖e^Y‖ ≤ e^{‖Y‖}` and
`UnitaryRep.norm_complexDifferential_le_add`. -/
theorem norm_complexExp_le_add {X : Mat} (hX : X ∈ G.lieC) :
    ‖π.complexExp hG X‖ ≤ Real.exp (π.repConst * (‖(ℜ X : Mat)‖ + ‖(ℑ X : Mat)‖)) := by
  refine (norm_exp_le_of_one norm_one_mat_le _).trans (Real.exp_le_exp.2 ?_)
  rw [norm_smul, norm_I, one_mul]
  exact π.norm_complexDifferential_le_add hG hX

/-- **`‖π(e^{iX})‖ ≤ e^{2c_π‖X‖}` for `X ∈ 𝔤^c`**, in the operator norm, from
`UnitaryRep.norm_complexExp_le_add` and `‖ℜX‖, ‖ℑX‖ ≤ ‖X‖`.  [WL]'s `‖π(e^{iX})‖ ≤ e^{c'_π|X|}`,
`c'_π = 2√N c_π`, follows from `UnitaryRep.norm_complexExp_le_add` instead, by `‖X_j‖ ≤ √N|X_j|` for
the parts `X_j ∈ 𝔤` (`GaugeGroup.LieSpace.norm_val_le`) and `|X_j| ≤ |X|`. -/
theorem norm_complexExp_le {X : Mat} (hX : X ∈ G.lieC) :
    ‖π.complexExp hG X‖ ≤ Real.exp (2 * π.repConst * ‖X‖) := by
  refine (norm_exp_le_of_one norm_one_mat_le _).trans (Real.exp_le_exp.2 ?_)
  rw [norm_smul, norm_I, one_mul]
  exact π.norm_complexDifferential_le hG hX

/-- **The complexified exponential is entire**: `X ↦ e^{iπ_*(X)}` is analytic on `M_N(ℂ)`. -/
theorem analyticAt_complexExp (X : Mat) : AnalyticAt ℂ (π.complexExp hG) X :=
  (NormedSpace.exp_analytic _).comp ((I • π.complexDifferential hG).analyticAt X)

theorem analyticOnNhd_complexExp (s : Set Mat) : AnalyticOnNhd ℂ (π.complexExp hG) s :=
  fun X _ ↦ π.analyticAt_complexExp hG X

theorem differentiable_complexExp : Differentiable ℂ (π.complexExp hG) :=
  fun X ↦ (π.analyticAt_complexExp hG X).differentiableAt

theorem continuous_complexExp : Continuous (π.complexExp hG) :=
  (π.differentiable_complexExp hG).continuous

end UnitaryRep

end WilsonLoop

end CoreLean
