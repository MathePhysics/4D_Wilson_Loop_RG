module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.SymmetricEigenspaces

/-!
# Orthonormal eigenbases on a real part of a space

Let `V` be a set of elements of a finite-dimensional space `E` over `𝕜 = ℝ` or `ℂ`, closed under
real linear combinations (the functions with values in a Lie algebra `𝔤` among the functions with
values in `𝔤^c`), and `B` a bilinear form on `E` whose real part is a scalar product on `V` (the
trace pairing).  Then `V` with `re B` is a Euclidean space, and an operator `A` which maps `V` to
itself and is symmetric there for `re B` has an eigenbasis of `V` orthonormal for `re B`: the
spectral theorem, on a real subspace of a space which carries a norm of its own.

Through such an eigenbasis the functions of `A` are handled one eigenvalue at a time: an operator
`T` with `T (v i) = f (t i) • v i` is `f(A)` on `V`.  It maps `V` to `V` if `f` is real, it is
symmetric for `B` wherever `A` is, and positive definite for `re B` if `f` is positive on the
eigenvalues; two operators agree on `V` if they agree on the eigenbasis.

## Main definitions

* `Set.IsRealSpanClosed 𝕜 V`: `V` is closed under real linear combinations.
* `ContinuousLinearMap.IsOrthonormalEigenbasisOn V B A v t`: the family `v` is an eigenbasis of `A`
  on `V` for the eigenvalues `t`, orthonormal for `re B`.

## Main statements

* `ContinuousLinearMap.exists_isOrthonormalEigenbasisOn`: the spectral theorem on `V`.
* `ContinuousLinearMap.IsOrthonormalEigenbasisOn.eqOn_of_forall_apply_eq`: two operators which
  agree on the eigenbasis agree on `V`.
* `ContinuousLinearMap.IsOrthonormalEigenbasisOn.mapsTo_of_apply_eq_smul`,
  `ContinuousLinearMap.IsOrthonormalEigenbasisOn.apply_apply_eq_of_apply_eq_smul`,
  `ContinuousLinearMap.IsOrthonormalEigenbasisOn.re_apply_apply_pos_of_apply_eq_smul`: the
  function `f(A)` of `A` maps `V` to `V` for a real `f`, is symmetric for `B` if `A` is, and is
  positive definite for `re B` if `f` is positive on the eigenvalues.
* `ContinuousLinearMap.eqOn_of_forall_re_apply_eq_zero`: two operators which are symmetric on `V`
  agree there if their eigenvectors in `V` for distinct real eigenvalues are orthogonal.

## Implementation notes

`V` is a set, not a submodule: the real elements of a complex space form a real subspace, which as
a `Submodule ℝ E` would carry a second `ℝ`-module structure on the spaces of matrices.  The real
structure of `E`, the subspace and its scalar product are built inside the proof of
`exists_isOrthonormalEigenbasisOn`, from `LinearMap.IsSelfAdjoint.exists_orthonormal_eigenbasis`;
everything else is derived from the eigenbasis.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:square-root-walks`,
  `lem:logarithm-walks`: "by the spectral decomposition".
-/

@[expose] public section

open Set

/-! ### Sets closed under real linear combinations -/

/-- **`V` is closed under real linear combinations**: `a • μ + b • ν ∈ V` for `μ, ν ∈ V` and real
`a, b` (the functions with values in a Lie algebra `𝔤` among the functions with values in `𝔤^c`).
A nonempty such set is a real subspace of `E`; it is a set, not a `Submodule ℝ E` (see the
implementation notes). -/
def Set.IsRealSpanClosed (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    (V : Set E) : Prop :=
  ∀ μ ∈ V, ∀ ν ∈ V, ∀ a b : ℝ, (a : 𝕜) • μ + (b : 𝕜) • ν ∈ V

namespace Set.IsRealSpanClosed

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] {V : Set E} {μ ν : E}

theorem smul_add_smul_mem (hV : V.IsRealSpanClosed 𝕜) (hμ : μ ∈ V) (hν : ν ∈ V) (a b : ℝ) :
    (a : 𝕜) • μ + (b : 𝕜) • ν ∈ V :=
  hV μ hμ ν hν a b

/-- A nonempty set closed under real linear combinations contains `0`. -/
theorem zero_mem (hV : V.IsRealSpanClosed 𝕜) (hμ : μ ∈ V) : (0 : E) ∈ V := by
  simpa using hV.smul_add_smul_mem hμ hμ 0 0

theorem add_mem (hV : V.IsRealSpanClosed 𝕜) (hμ : μ ∈ V) (hν : ν ∈ V) : μ + ν ∈ V := by
  simpa using hV.smul_add_smul_mem hμ hν 1 1

theorem sub_mem (hV : V.IsRealSpanClosed 𝕜) (hμ : μ ∈ V) (hν : ν ∈ V) : μ - ν ∈ V := by
  simpa [sub_eq_add_neg] using hV.smul_add_smul_mem hμ hν 1 (-1)

theorem ofReal_smul_mem (hV : V.IsRealSpanClosed 𝕜) (hμ : μ ∈ V) (a : ℝ) : (a : 𝕜) • μ ∈ V := by
  simpa using hV.smul_add_smul_mem hμ hμ a 0

/-- **A set closed under real linear combinations contains the real linear combinations of its
elements**, if it contains `0` (for instance if it is nonempty, `zero_mem`). -/
theorem sum_mem (hV : V.IsRealSpanClosed 𝕜) (h0 : (0 : E) ∈ V) {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) {x : ι → E} (hx : ∀ i ∈ s, x i ∈ V) : ∑ i ∈ s, (a i : 𝕜) • x i ∈ V := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simpa using hV.smul_add_smul_mem (hx i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hx j (Finset.mem_insert_of_mem hj)) (a i) 1

/-- The elements of `V` fixed by a linear map `f` are closed under real linear combinations if `V`
is. -/
theorem inter_fixedPoints {F : Type*} [FunLike F E E] [LinearMapClass F 𝕜 E E]
    (hV : V.IsRealSpanClosed 𝕜) (f : F) : (V ∩ Function.fixedPoints f).IsRealSpanClosed 𝕜 :=
  fun _ hμ _ hν a b ↦ ⟨hV.smul_add_smul_mem hμ.1 hν.1 a b, by
    rw [Function.mem_fixedPoints, Function.IsFixedPt, map_add, map_smul, map_smul, hμ.2.eq,
      hν.2.eq]⟩

end Set.IsRealSpanClosed

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

namespace ContinuousLinearMap

variable {V : Set E} {B : LinearMap.BilinForm 𝕜 E} {A : E →L[𝕜] E}

variable (V B A) in
/-- **`v` is an eigenbasis of `A` on `V` for the eigenvalues `t`, orthonormal for `re B`**: the
`v i` lie in `V`, `A (v i) = t i • v i`, `re B (v i) (v j) = δᵢⱼ`, and every `μ ∈ V` is
`∑ i, re B (v i) μ • v i`.  For `V` closed under real linear combinations, with `re B` a scalar
product there, this is an orthonormal eigenbasis of the Euclidean space `(V, re B)`; it exists if
`A` maps `V` to itself and is symmetric there for `re B` (`exists_isOrthonormalEigenbasisOn`). -/
structure IsOrthonormalEigenbasisOn {ι : Type*} [Fintype ι] (v : ι → E) (t : ι → ℝ) : Prop where
  /-- The vectors of the basis lie in `V`. -/
  mem : ∀ i, v i ∈ V
  /-- They are eigenvectors of `A`. -/
  apply_eq : ∀ i, A (v i) = (t i : 𝕜) • v i
  /-- They have norm `1` for `re B`. -/
  re_apply_self : ∀ i, RCLike.re (B (v i) (v i)) = 1
  /-- They are orthogonal for `re B`. -/
  re_apply_of_ne : ∀ i j, i ≠ j → RCLike.re (B (v i) (v j)) = 0
  /-- They span `V`, with the coefficients `re B (v i) μ`. -/
  sum_eq : ∀ μ ∈ V, ∑ i, (RCLike.re (B (v i) μ) : 𝕜) • v i = μ

/-- **The spectral theorem on a real part `V` of the space**: in finite dimension, for `V` closed
under real linear combinations and a form `B` whose real part is symmetric and positive definite on
`V`, an operator `A` which maps `V` to itself and is symmetric there for `re B` has an eigenbasis
of `V` orthonormal for `re B`.  This is `LinearMap.IsSelfAdjoint.exists_orthonormal_eigenbasis` on
the real subspace `V` with the form `re B`. -/
theorem exists_isOrthonormalEigenbasisOn [FiniteDimensional 𝕜 E]
    (hV : V.IsRealSpanClosed 𝕜)
    (hBsymm : ∀ μ ∈ V, ∀ ν ∈ V, RCLike.re (B μ ν) = RCLike.re (B ν μ))
    (hBpos : ∀ μ ∈ V, μ ≠ 0 → 0 < RCLike.re (B μ μ)) (hA : MapsTo A V V)
    (hAB : ∀ μ ∈ V, ∀ ν ∈ V, RCLike.re (B μ (A ν)) = RCLike.re (B (A μ) ν)) :
    ∃ (n : ℕ) (v : Fin n → E) (t : Fin n → ℝ), IsOrthonormalEigenbasisOn V B A v t := by
  rcases V.eq_empty_or_nonempty with rfl | ⟨μ₀, hμ₀⟩
  · exact ⟨0, Fin.elim0, Fin.elim0, ⟨Fin.elim0, Fin.rec0, Fin.rec0, Fin.rec0, fun μ hμ ↦ hμ.elim⟩⟩
  let _ : Module ℝ E := Module.compHom E (algebraMap ℝ 𝕜)
  have hsmul (r : ℝ) (x : E) : r • x = (r : 𝕜) • x := rfl
  have : IsScalarTower ℝ 𝕜 E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : FiniteDimensional ℝ E := .trans ℝ 𝕜 E
  -- the real subspace `V`, with the real part of `B` as a scalar product
  let p : Submodule ℝ E :=
    { carrier := V
      add_mem' := hV.add_mem
      zero_mem' := hV.zero_mem hμ₀
      smul_mem' := fun r _ hx ↦ by rw [hsmul]; exact hV.ofReal_smul_mem hx r }
  let b : LinearMap.BilinForm ℝ p := LinearMap.mk₂ ℝ (fun x y ↦ RCLike.re (B x y))
    (fun x y z ↦ by simp)
    (fun r x y ↦ by simp only [Submodule.coe_smul, hsmul]; simp [RCLike.smul_re])
    (fun x y z ↦ by simp)
    (fun r x y ↦ by simp only [Submodule.coe_smul, hsmul]; simp [RCLike.smul_re])
  let T : p →ₗ[ℝ] p := ((A : E →ₗ[𝕜] E).restrictScalars ℝ).restrict fun x hx ↦ hA hx
  obtain ⟨n, w, t, hT, horth, hsum⟩ := LinearMap.IsSelfAdjoint.exists_orthonormal_eigenbasis
    (b := b) ⟨fun x y ↦ hBsymm x x.2 y y.2⟩ (fun x hx ↦ hBpos x x.2 fun h0 ↦ hx (Subtype.ext h0))
    (T := T) fun x y ↦ (hAB x x.2 y y.2).symm
  refine ⟨n, fun i ↦ w i, t, fun i ↦ (w i).2, fun i ↦ congr(($(hT i) : E)),
    fun i ↦ (horth i i).trans (by simp), fun i j hij ↦ (horth i j).trans (by simp [hij]),
    fun μ hμ ↦ ?_⟩
  have := congr(($(hsum ⟨μ, hμ⟩) : E))
  rw [Submodule.coe_sum] at this
  exact this

namespace IsOrthonormalEigenbasisOn

variable {ι : Type*} [Fintype ι] {v : ι → E} {t : ι → ℝ}

/-- The vectors of an orthonormal basis are not `0`. -/
theorem ne_zero (hv : IsOrthonormalEigenbasisOn V B A v t) (i : ι) : v i ≠ 0 := fun h ↦ by
  simpa [h] using hv.re_apply_self i

/-- **An operator on `V` is determined by its values on the basis**: `T μ` is
`∑ i, re B (v i) μ • T (v i)`. -/
theorem apply_eq_sum (hv : IsOrthonormalEigenbasisOn V B A v t) (T : E →L[𝕜] E) {μ : E}
    (hμ : μ ∈ V) : T μ = ∑ i, (RCLike.re (B (v i) μ) : 𝕜) • T (v i) := by
  conv_lhs => rw [← hv.sum_eq μ hμ]
  simp [map_sum, map_smul]

/-- **Two operators which agree on the basis agree on `V`.** -/
theorem eqOn_of_forall_apply_eq (hv : IsOrthonormalEigenbasisOn V B A v t) {T T' : E →L[𝕜] E}
    (h : ∀ i, T (v i) = T' (v i)) : EqOn T T' V := fun μ hμ ↦ by
  rw [hv.apply_eq_sum T hμ, hv.apply_eq_sum T' hμ]
  simp only [h]

/-- **The real part of `B` on real combinations of the basis**: `re B (∑ xᵢ vᵢ) (∑ yⱼ vⱼ)` is
`∑ xᵢ yᵢ`, the basis being orthonormal for `re B`. -/
theorem re_apply_sum_smul_sum_smul (hv : IsOrthonormalEigenbasisOn V B A v t) (x y : ι → ℝ) :
    RCLike.re (B (∑ i, (x i : 𝕜) • v i) (∑ j, (y j : 𝕜) • v j)) = ∑ i, x i * y i := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    RCLike.re_ofReal_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [hv.re_apply_of_ne i j hij, mul_zero])
    (by simp), hv.re_apply_self, mul_one, mul_comm]

/-- **A function of `A` which is real on the eigenvalues maps `V` to `V`**, if `V` is closed
under real linear combinations: an operator `T` with `T (v i) = cᵢ • v i` for real `cᵢ`. -/
theorem mapsTo_of_apply_eq_smul (hv : IsOrthonormalEigenbasisOn V B A v t)
    (hV : V.IsRealSpanClosed 𝕜) {T : E →L[𝕜] E}
    {c : ι → ℝ} (hT : ∀ i, T (v i) = (c i : 𝕜) • v i) : MapsTo T V V := fun μ hμ ↦ by
  rw [hv.apply_eq_sum T hμ]
  simp only [hT, smul_smul, ← RCLike.ofReal_mul]
  exact hV.sum_mem (hV.zero_mem hμ) _ _ fun i _ ↦ hv.mem i

/-- **Eigenvectors for distinct eigenvalues are orthogonal for `B`**, if `A` is symmetric for `B`
on `V` (not only for its real part). -/
theorem apply_eq_zero_of_ne (hv : IsOrthonormalEigenbasisOn V B A v t)
    (hA : ∀ μ ∈ V, ∀ ν ∈ V, B μ (A ν) = B (A μ) ν) {i j : ι} (hij : t i ≠ t j) :
    B (v i) (v j) = 0 :=
  B.apply_eq_zero_of_apply_eq_smul (hA _ (hv.mem i) _ (hv.mem j)) (hv.apply_eq i) (hv.apply_eq j)
    (RCLike.ofReal_injective.ne hij)

/-- **Two operators are adjoint for `B` on `V` if they are adjoint on the basis**:
`B (v i) (T (v j)) = B (S (v i)) (v j)` for all `i, j` gives `B μ (T ν) = B (S μ) ν` on `V`. -/
theorem apply_apply_eq_of_forall (hv : IsOrthonormalEigenbasisOn V B A v t) {T S : E →L[𝕜] E}
    (h : ∀ i j, B (v i) (T (v j)) = B (S (v i)) (v j)) :
    ∀ μ ∈ V, ∀ ν ∈ V, B μ (T ν) = B (S μ) ν := fun μ hμ ν hν ↦ by
  rw [← hv.sum_eq μ hμ, ← hv.sum_eq ν hν]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h]

/-- **A function of `A` is symmetric for `B` on `V` wherever `A` is**: an operator `T` with
`T (v i) = f (t i) • v i` is symmetric for `B` on `V` if `A` is (eigenvectors for distinct
eigenvalues being orthogonal for `B`). -/
theorem apply_apply_eq_of_apply_eq_smul (hv : IsOrthonormalEigenbasisOn V B A v t)
    (hA : ∀ μ ∈ V, ∀ ν ∈ V, B μ (A ν) = B (A μ) ν) {T : E →L[𝕜] E} {f : ℝ → 𝕜}
    (hT : ∀ i, T (v i) = f (t i) • v i) : ∀ μ ∈ V, ∀ ν ∈ V, B μ (T ν) = B (T μ) ν :=
  hv.apply_apply_eq_of_forall fun i j ↦ by
    rw [hT, hT, map_smul, LinearMap.map_smul₂]
    rcases eq_or_ne (t i) (t j) with h | h
    · rw [h]
    · simp [hv.apply_eq_zero_of_ne hA h]

/-- **A function of `A` which is positive on the eigenvalues is positive definite for `re B` on
`V`**: an operator `T` with `T (v i) = cᵢ • v i` for real `cᵢ > 0`. -/
theorem re_apply_apply_pos_of_apply_eq_smul (hv : IsOrthonormalEigenbasisOn V B A v t)
    {T : E →L[𝕜] E} {c : ι → ℝ} (hT : ∀ i, T (v i) = (c i : 𝕜) • v i) (hc : ∀ i, 0 < c i)
    {μ : E} (hμ : μ ∈ V) (hμ0 : μ ≠ 0) : 0 < RCLike.re (B μ (T μ)) := by
  let x : ι → ℝ := fun i ↦ RCLike.re (B (v i) μ)
  have hTμ : T μ = ∑ i, ((x i * c i : ℝ) : 𝕜) • v i := by
    rw [hv.apply_eq_sum T hμ]
    simp [hT, smul_smul, x]
  rw [hTμ]
  conv_rhs => rw [← hv.sum_eq μ hμ]
  rw [hv.re_apply_sum_smul_sum_smul]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    refine hμ0 ?_
    rw [← hv.sum_eq μ hμ]
    simp [show ∀ i, RCLike.re (B (v i) μ) = 0 from h]
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · rw [← mul_assoc]
    exact mul_nonneg (mul_self_nonneg _) (hc j).le
  · rw [← mul_assoc]
    exact mul_pos (mul_self_pos.2 hi) (hc i)

end IsOrthonormalEigenbasisOn

/-- **Two operators which are symmetric on a real part `V` of the space are equal there if their
eigenvectors in `V` for distinct real eigenvalues are orthogonal**: in finite dimension, for a set
`V` closed under real linear combinations on which the real part of `B` is a symmetric positive
definite form.  The real subspace `V` with this form is a Euclidean space, on which `X` and `X'`
have orthonormal eigenbases (`exists_isOrthonormalEigenbasisOn`); an eigenvector `w` of `X'` for
`c` is a combination of eigenvectors of `X` for `c` only, hence an eigenvector of `X` for `c`.
Only the real parts of the symmetry conditions are used.  This is how the functions of a symmetric
operator (its inverse square root, its logarithm) are shown to be unique. -/
theorem eqOn_of_forall_re_apply_eq_zero [FiniteDimensional 𝕜 E]
    (hV : V.IsRealSpanClosed 𝕜)
    (hBsymm : ∀ μ ∈ V, ∀ ν ∈ V, RCLike.re (B μ ν) = RCLike.re (B ν μ))
    (hBpos : ∀ μ ∈ V, μ ≠ 0 → 0 < RCLike.re (B μ μ)) {X X' : E →L[𝕜] E}
    (hX : MapsTo X V V) (hX' : MapsTo X' V V)
    (hXB : ∀ μ ∈ V, ∀ ν ∈ V, RCLike.re (B μ (X ν)) = RCLike.re (B (X μ) ν))
    (hX'B : ∀ μ ∈ V, ∀ ν ∈ V, RCLike.re (B μ (X' ν)) = RCLike.re (B (X' μ) ν))
    (h : ∀ a b : ℝ, a ≠ b → ∀ μ ∈ V, X μ = (a : 𝕜) • μ → ∀ ν ∈ V, X' ν = (b : 𝕜) • ν →
      RCLike.re (B μ ν) = 0) :
    EqOn X X' V := by
  obtain ⟨n, v, a, hv⟩ := exists_isOrthonormalEigenbasisOn hV hBsymm hBpos hX hXB
  obtain ⟨m, w, c, hw⟩ := exists_isOrthonormalEigenbasisOn hV hBsymm hBpos hX' hX'B
  refine hw.eqOn_of_forall_apply_eq fun j ↦ ?_
  rw [hv.apply_eq_sum X (hw.mem j), hw.apply_eq j]
  conv_rhs => rw [← hv.sum_eq _ (hw.mem j), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hv.apply_eq i, smul_comm]
  rcases eq_or_ne (a i) (c j) with hij | hij
  · rw [hij]
  · simp [h _ _ hij _ (hv.mem i) (hv.apply_eq i) _ (hw.mem j) (hw.apply_eq j)]

end ContinuousLinearMap
