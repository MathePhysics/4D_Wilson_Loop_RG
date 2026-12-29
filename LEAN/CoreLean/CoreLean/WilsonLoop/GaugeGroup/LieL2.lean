module

public import CoreLean.Differences
public import CoreLean.WilsonLoop.GaugeGroup.LieSpace
public import CoreLean.WilsonLoop.Core.ExactDecomposition

/-!
# The `ℓ²` spaces of functions with values in `𝔤`, and the real compressions of matrix operators

The operators of the Core and of the Supplement (the Hessian `Δ(U)`, the covariant derivative
`D_U`, the linear parts of the averages) are defined upstream as complex linear maps of functions
with values in `M_N(ℂ)` (`Form0`, `Form1`).  The finite-dimensional linear algebra of the
Supplement (`S-eq:linear-setting`) takes place on real inner product spaces of functions with
values in `𝔤`.  This file sets up these spaces and the two maps which connect them: the inclusion
`val` and the orthogonal projection `proj` onto `𝔤`, applied at every point.  A real linear map
`T` of matrix-valued functions defines the real linear map `proj ∘ T ∘ val` of `𝔤`-valued
functions, its *compression*; where `T` preserves the `𝔤`-valued functions it is the restriction of
`T` (`valL2_compressL2_of_mapsTo`).  This is `LieSpace.compress` applied to functions.

## Main definitions

* `CoreLean.GaugeGroup.LieSpace.L2 hG ι`: the `ℓ²` functions on a type `ι` with values in `𝔤`,
  `PiLp 2 (fun _ : ι ↦ 𝔤)`, with the scalar product `Σ_i ⟨f i, f' i⟩`.
* `LieSpace.valL2`, `LieSpace.projL2`: the inclusion into the functions `ι → M_N(ℂ)` and the
  pointwise orthogonal projection onto `𝔤`, real linear maps.
* `LieSpace.valForm1L2`, `LieSpace.projForm1L2`: the same for the `1`-forms, functions on the bonds
  `Fin 4 × Site n`, read as upstream's curried `Form1 N n`.
* `LieSpace.compressL2`, `LieSpace.compressForm1L2`, `LieSpace.compressForm01L2`: the compression
  `proj ∘ T ∘ val` of a real linear map of matrix-valued functions, of `1`-forms, and from `0`-forms
  to `1`-forms.

## Main statements

* `LieSpace.projL2_valL2`, `LieSpace.projForm1L2_valForm1L2`: `proj ∘ val = 1`.
* `LieSpace.valL2_projL2_of_mem`, `LieSpace.valForm1L2_projForm1L2_of_mem`: `val ∘ proj` is the
  identity on the functions with values in `𝔤`.
* `LieSpace.compressL2_comp_of_mapsTo`, `LieSpace.compressForm1L2_comp_of_mapsTo`,
  `LieSpace.compressForm01L2_comp_of_mapsTo`, `LieSpace.compressForm01L2_comp_compressL2_of_mapsTo`:
  the compressions are multiplicative on the maps which preserve the `𝔤`-valued forms.
* `LieSpace.seqComp_compressL2`, `LieSpace.seqComp_compressForm1L2`: the composite of the
  compressions of a sequence of maps which preserve the `𝔤`-valued forms is the compression of their
  composite.
* `LieSpace.inner_projL2`, `LieSpace.inner_projForm1L2`: the scalar product with a projection;
  for the `1`-forms it is the real part of upstream's pairing `pair1` at the spacing `1`.

## References

* Core `def:group`(ii) (the scalar product of `𝔤`), `def:hessian`, `def:differences`.
* Supplement `S-sec:exact-decomposition` (`S-eq:linear-setting`: "`X` is a space of fine
  Lie-algebra-valued `1`-forms").
-/

@[expose] public section

open Matrix

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace GaugeGroup.LieSpace

variable {G : GaugeGroup N} (hG : G.LieInput)

/-! Instance shortcuts.  `LieSpace hG` is the subtype `↥(lieTrace hG)`, and its normed
instances are those of a submodule; under the binder of `PiLp 2 (fun _ : ι ↦ LieSpace hG)` the
search does not unify `LieSpace hG` with `↥(?K i)` and wanders through the normed rings, so that
`CompleteSpace K` for a submodule `K` of `L2 hG ι`, needed by the orthogonal projections, times
out.  The shortcuts below make the search immediate.  They are scoped (`open scoped LieSpace`), so
that the statements elaborated elsewhere keep upstream's instance terms. -/

scoped instance : SeminormedAddCommGroup (LieSpace hG) := inferInstance
scoped instance : NormedAddCommGroup (LieSpace hG) := inferInstance
scoped instance : NormedSpace ℝ (LieSpace hG) := inferInstance
scoped instance : InnerProductSpace ℝ (LieSpace hG) := inferInstance

/-- **The `ℓ²` functions on `ι` with values in `𝔤`** (Supplement `S-eq:linear-setting`): the real
inner product space `PiLp 2 (fun _ : ι ↦ 𝔤)`, with the scalar product `Σ_i ⟨f i, f' i⟩` of
`def:group`(ii) at every point.  Clients which use its orthogonal projections (the projections onto
its subspaces) must `open scoped LieSpace`: without the scoped instance shortcuts above the search
for `CompleteSpace K`, `K` a subspace, times out. -/
abbrev L2 (ι : Type*) : Type _ := PiLp 2 fun _ : ι ↦ LieSpace hG

variable {hG} {ι κ ν : Type*}

/-- **The scalar product with a projection**: `⟨X, proj A⟩ = Re tr X^* A` for `X ∈ 𝔤`, `proj`
being the orthogonal projection. -/
theorem inner_proj (X : LieSpace hG) (A : Mat) : inner ℝ X (proj hG A) = traceForm N (val X) A :=
  (lieTrace hG).inner_orthogonalProjectionOnto_eq_of_mem_left X ((TraceSpace.equiv N).symm A)

variable (hG ι) in
/-- **The inclusion of the `𝔤`-valued `ℓ²` functions into the matrix-valued functions**, a real
linear map: `f ↦ (i ↦ val (f i))`. -/
def valL2 : L2 hG ι →ₗ[ℝ] (ι → Mat) :=
  LinearMap.compLeft val ι ∘ₗ (WithLp.linearEquiv 2 ℝ (ι → LieSpace hG)).toLinearMap

variable (hG ι) in
/-- **The pointwise orthogonal projection of the matrix-valued functions onto `𝔤`**, a real
linear map: `A ↦ (i ↦ proj (A i))`. -/
def projL2 : (ι → Mat) →ₗ[ℝ] L2 hG ι :=
  (WithLp.linearEquiv 2 ℝ (ι → LieSpace hG)).symm.toLinearMap ∘ₗ LinearMap.compLeft (proj hG) ι

@[simp]
theorem valL2_apply (f : L2 hG ι) (i : ι) : valL2 hG ι f i = val (f.ofLp i) :=
  rfl

@[simp]
theorem ofLp_projL2_apply (A : ι → Mat) (i : ι) : (projL2 hG ι A).ofLp i = proj hG (A i) :=
  rfl

/-- **`proj ∘ val = 1`** on the `𝔤`-valued functions. -/
@[simp]
theorem projL2_valL2 (f : L2 hG ι) : projL2 hG ι (valL2 hG ι f) = f :=
  WithLp.ofLp_injective 2 (funext fun i ↦ proj_val (f.ofLp i))

/-- **`val ∘ proj` is the identity on the functions with values in `𝔤`.** -/
theorem valL2_projL2_of_mem {A : ι → Mat} (hA : ∀ i, A i ∈ G.lie) :
    valL2 hG ι (projL2 hG ι A) = A :=
  funext fun i ↦ by rw [valL2_apply, ofLp_projL2_apply, proj_eq_mk (hA i), val_mk]

theorem valL2_apply_mem (f : L2 hG ι) (i : ι) : valL2 hG ι f i ∈ G.lie :=
  val_mem _

theorem projL2_comp_valL2 : projL2 hG ι ∘ₗ valL2 hG ι = LinearMap.id :=
  LinearMap.ext projL2_valL2

/-- **The scalar product with a projection**: `⟨f, proj A⟩ = Σ_i Re tr (f i)^* A i`. -/
theorem inner_projL2 [Fintype ι] (f : L2 hG ι) (A : ι → Mat) :
    inner ℝ f (projL2 hG ι A) = ∑ i, traceForm N (valL2 hG ι f i) (A i) :=
  Finset.sum_congr rfl fun i _ ↦ inner_proj (f.ofLp i) (A i)

/-! ### The compressions -/

variable (hG) in
/-- **The compression of a real linear map of matrix-valued functions** to the `𝔤`-valued `ℓ²`
functions: `proj ∘ T ∘ val`.  Where `T` preserves the `𝔤`-valued functions it is the restriction of
`T` (`valL2_compressL2_of_mapsTo`); this is `LieSpace.compress` applied to functions. -/
def compressL2 (T : (ι → Mat) →ₗ[ℝ] (κ → Mat)) : L2 hG ι →ₗ[ℝ] L2 hG κ :=
  projL2 hG κ ∘ₗ T ∘ₗ valL2 hG ι

theorem compressL2_apply (T : (ι → Mat) →ₗ[ℝ] (κ → Mat)) (f : L2 hG ι) :
    compressL2 hG T f = projL2 hG κ (T (valL2 hG ι f)) :=
  rfl

@[simp]
theorem compressL2_id : compressL2 hG (LinearMap.id : (ι → Mat) →ₗ[ℝ] (ι → Mat)) = LinearMap.id :=
  projL2_comp_valL2

/-- **The compression of a map which preserves the `𝔤`-valued functions is its restriction.** -/
theorem valL2_compressL2_of_mapsTo {T : (ι → Mat) →ₗ[ℝ] (κ → Mat)}
    (hT : ∀ f k, T (valL2 hG ι f) k ∈ G.lie) (f : L2 hG ι) :
    valL2 hG κ (compressL2 hG T f) = T (valL2 hG ι f) :=
  valL2_projL2_of_mem (hT f)

/-- **The compressions are multiplicative on the maps which preserve the `𝔤`-valued functions**:
if `T'` maps the `𝔤`-valued functions to `𝔤`-valued functions, the compression of `T ∘ T'` is the
compression of `T` after that of `T'`. -/
theorem compressL2_comp_of_mapsTo (T : (κ → Mat) →ₗ[ℝ] (ν → Mat))
    {T' : (ι → Mat) →ₗ[ℝ] (κ → Mat)} (hT' : ∀ f k, T' (valL2 hG ι f) k ∈ G.lie) :
    compressL2 hG (T ∘ₗ T') = compressL2 hG T ∘ₗ compressL2 hG T' :=
  LinearMap.ext fun f ↦ by
    simp only [LinearMap.comp_apply, compressL2_apply, valL2_projL2_of_mem (hT' f)]

/-! ### The `1`-forms -/

variable {n n' n'' : ℕ}

variable (hG n) in
/-- **The inclusion of the `𝔤`-valued `ℓ²` `1`-forms into upstream's `1`-forms**: the functions
on the bonds `Fin 4 × Site n` read as the curried `Form1 N n` (`valL2` and `LinearEquiv.curry`). -/
def valForm1L2 : L2 hG (Fin 4 × Site n) →ₗ[ℝ] Form1 N n :=
  (LinearEquiv.curry ℝ Mat (Fin 4) (Site n)).toLinearMap ∘ₗ valL2 hG _

variable (hG n) in
/-- **The pointwise orthogonal projection of upstream's `1`-forms onto `𝔤`**, as an `ℓ²` function
on the bonds: `B ↦ ((μ, x) ↦ proj (B μ x))` (`projL2` and `LinearEquiv.curry`). -/
def projForm1L2 : Form1 N n →ₗ[ℝ] L2 hG (Fin 4 × Site n) :=
  projL2 hG _ ∘ₗ (LinearEquiv.curry ℝ Mat (Fin 4) (Site n)).symm.toLinearMap

@[simp]
theorem valForm1L2_apply (f : L2 hG (Fin 4 × Site n)) (μ : Fin 4) (x : Site n) :
    valForm1L2 hG n f μ x = val (f.ofLp (μ, x)) :=
  rfl

@[simp]
theorem ofLp_projForm1L2_apply (B : Form1 N n) (c : Fin 4 × Site n) :
    (projForm1L2 hG n B).ofLp c = proj hG (B c.1 c.2) :=
  rfl

/-- **`proj ∘ val = 1`** on the `𝔤`-valued `1`-forms. -/
@[simp]
theorem projForm1L2_valForm1L2 (f : L2 hG (Fin 4 × Site n)) :
    projForm1L2 hG n (valForm1L2 hG n f) = f :=
  projL2_valL2 f

/-- **`val ∘ proj` is the identity on the `1`-forms with values in `𝔤`.** -/
theorem valForm1L2_projForm1L2_of_mem {B : Form1 N n} (hB : ∀ μ x, B μ x ∈ G.lie) :
    valForm1L2 hG n (projForm1L2 hG n B) = B :=
  congrArg Function.curry (valL2_projL2_of_mem fun c ↦ hB c.1 c.2)

theorem valForm1L2_apply_mem (f : L2 hG (Fin 4 × Site n)) (μ : Fin 4) (x : Site n) :
    valForm1L2 hG n f μ x ∈ G.lie :=
  val_mem _

theorem projForm1L2_comp_valForm1L2 : projForm1L2 hG n ∘ₗ valForm1L2 hG n = LinearMap.id :=
  projL2_comp_valL2

/-- **The scalar product with a projection of a `1`-form** is the real part of upstream's pairing
at the spacing `1`: `⟨f, proj B⟩ = Re ⟨val f, B⟩` (`pair1`), the values of `f` being Hermitian. -/
theorem inner_projForm1L2 [NeZero n] (f : L2 hG (Fin 4 × Site n)) (B : Form1 N n) :
    inner ℝ f (projForm1L2 hG n B) = (pair1 1 (valForm1L2 hG n f) B).re := by
  rw [projForm1L2, LinearMap.comp_apply, inner_projL2, Fintype.sum_prod_type]
  simp only [pair1, pair0, one_pow, one_mul, Complex.re_sum, traceForm_apply, valL2_apply,
    valForm1L2_apply, (isHermitian_val _).eq]
  rfl

variable (hG) in
/-- **The compression of a real linear map of upstream's `1`-forms** to the `𝔤`-valued `ℓ²`
`1`-forms: `proj ∘ T ∘ val` (`compressL2` read through `LinearEquiv.curry`). -/
def compressForm1L2 (T : Form1 N n →ₗ[ℝ] Form1 N n') :
    L2 hG (Fin 4 × Site n) →ₗ[ℝ] L2 hG (Fin 4 × Site n') :=
  projForm1L2 hG n' ∘ₗ T ∘ₗ valForm1L2 hG n

variable (hG) in
/-- **The compression of a real linear map from upstream's `0`-forms to its `1`-forms** to the
`𝔤`-valued `ℓ²` forms: `proj ∘ T ∘ val`. -/
def compressForm01L2 (T : Form0 N n →ₗ[ℝ] Form1 N n') :
    L2 hG (Site n) →ₗ[ℝ] L2 hG (Fin 4 × Site n') :=
  projForm1L2 hG n' ∘ₗ T ∘ₗ valL2 hG (Site n)

/-- The compression of the `1`-forms is `compressL2` of the map read on the uncurried forms. -/
theorem compressForm1L2_eq_compressL2 (T : Form1 N n →ₗ[ℝ] Form1 N n') :
    compressForm1L2 hG T =
      compressL2 hG ((LinearEquiv.curry ℝ Mat (Fin 4) (Site n')).symm.toLinearMap ∘ₗ T ∘ₗ
        (LinearEquiv.curry ℝ Mat (Fin 4) (Site n)).toLinearMap) :=
  rfl

/-- The compression from the `0`-forms is `compressL2` of the map read on the uncurried forms. -/
theorem compressForm01L2_eq_compressL2 (T : Form0 N n →ₗ[ℝ] Form1 N n') :
    compressForm01L2 hG T =
      compressL2 hG ((LinearEquiv.curry ℝ Mat (Fin 4) (Site n')).symm.toLinearMap ∘ₗ T) :=
  rfl

@[simp]
theorem compressForm1L2_id :
    compressForm1L2 hG (LinearMap.id : Form1 N n →ₗ[ℝ] Form1 N n) = LinearMap.id :=
  projForm1L2_comp_valForm1L2

/-- **The compressions of the `1`-forms are multiplicative on the maps which preserve the
`𝔤`-valued forms** (as `compressL2_comp_of_mapsTo`). -/
theorem compressForm1L2_comp_of_mapsTo (T : Form1 N n' →ₗ[ℝ] Form1 N n'')
    {T' : Form1 N n →ₗ[ℝ] Form1 N n'} (hT' : ∀ f μ x, T' (valForm1L2 hG n f) μ x ∈ G.lie) :
    compressForm1L2 hG (T ∘ₗ T') = compressForm1L2 hG T ∘ₗ compressForm1L2 hG T' :=
  LinearMap.ext fun f ↦ by
    simp only [compressForm1L2, LinearMap.comp_apply, valForm1L2_projForm1L2_of_mem (hT' f)]

/-- **The compressions from the `0`-forms are multiplicative on the maps which preserve the
`𝔤`-valued forms**, after a map of the `1`-forms (as `compressL2_comp_of_mapsTo`). -/
theorem compressForm01L2_comp_of_mapsTo (T : Form1 N n' →ₗ[ℝ] Form1 N n'')
    {T' : Form0 N n →ₗ[ℝ] Form1 N n'} (hT' : ∀ f μ x, T' (valL2 hG (Site n) f) μ x ∈ G.lie) :
    compressForm01L2 hG (T ∘ₗ T') = compressForm1L2 hG T ∘ₗ compressForm01L2 hG T' :=
  LinearMap.ext fun f ↦ by
    simp only [compressForm1L2, compressForm01L2, LinearMap.comp_apply,
      valForm1L2_projForm1L2_of_mem (hT' f)]

/-- **The compressions from the `0`-forms are multiplicative on the maps which preserve the
`𝔤`-valued forms**, before a map of the `0`-forms (as `compressL2_comp_of_mapsTo`). -/
theorem compressForm01L2_comp_compressL2_of_mapsTo (T : Form0 N n' →ₗ[ℝ] Form1 N n'')
    {T' : Form0 N n →ₗ[ℝ] Form0 N n'} (hT' : ∀ f x, T' (valL2 hG (Site n) f) x ∈ G.lie) :
    compressForm01L2 hG (T ∘ₗ T') = compressForm01L2 hG T ∘ₗ compressL2 hG T' :=
  LinearMap.ext fun f ↦ by
    simp only [compressForm01L2, compressL2, LinearMap.comp_apply, valL2_projL2_of_mem (hT' f)]

/-- **The compression of a map which preserves the `𝔤`-valued `1`-forms is its restriction.** -/
theorem valForm1L2_compressForm1L2_of_mapsTo {T : Form1 N n →ₗ[ℝ] Form1 N n'}
    (hT : ∀ f μ x, T (valForm1L2 hG n f) μ x ∈ G.lie) (f : L2 hG (Fin 4 × Site n)) :
    valForm1L2 hG n' (compressForm1L2 hG T f) = T (valForm1L2 hG n f) :=
  valForm1L2_projForm1L2_of_mem (hT f)

/-! ### The composites of compressions -/

/-- **The composite of the compressions of a sequence of maps which preserve the `𝔤`-valued
functions is the compression of their composite** (`WilsonLoop.seqComp_compress`). -/
theorem seqComp_compressL2 {α : ℕ → Type*} {T : ∀ j, (α j → Mat) →ₗ[ℝ] (α (j + 1) → Mat)}
    {j : ℕ} (hT : ∀ i < j, ∀ f k, T i (valL2 hG (α i) f) k ∈ G.lie) :
    WilsonLoop.seqComp (fun i ↦ compressL2 hG (T i)) j = compressL2 hG (WilsonLoop.seqComp T j) :=
  WilsonLoop.seqComp_compress (fun _ ↦ projL2_comp_valL2) fun i hi ↦
    LinearMap.ext (valL2_compressL2_of_mapsTo (hT i hi))

/-- **The composite of the compressions of a sequence of maps which preserve the `𝔤`-valued
`1`-forms is the compression of their composite** (`WilsonLoop.seqComp_compress`). -/
theorem seqComp_compressForm1L2 {s : ℕ → ℕ} {T : ∀ j, Form1 N (s j) →ₗ[ℝ] Form1 N (s (j + 1))}
    {j : ℕ} (hT : ∀ i < j, ∀ f μ x, T i (valForm1L2 hG (s i) f) μ x ∈ G.lie) :
    WilsonLoop.seqComp (fun i ↦ compressForm1L2 hG (T i)) j =
      compressForm1L2 hG (WilsonLoop.seqComp T j) :=
  WilsonLoop.seqComp_compress (fun _ ↦ projForm1L2_comp_valForm1L2) fun i hi ↦
    LinearMap.ext (valForm1L2_compressForm1L2_of_mapsTo (hT i hi))

end GaugeGroup.LieSpace

end CoreLean
