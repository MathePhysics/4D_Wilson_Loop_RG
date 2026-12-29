module

public import CoreLean.Projection
public import CoreLean.WilsonLoop.GaugeGroup.LieSpace

/-!
# The complexification of a real linear map of `𝔤`

A real linear map `φ` of `𝔤` extends to a complex linear map `φ^c` of `𝔤^c = 𝔤 ⊕ i𝔤`,
`φ^c(A + iB) = φA + iφB`, the complex-linear extension to the `𝔤^c` of Core `def:group`(i);
`LieSpace.complexify φ` is the complex linear map of
`M_N(ℂ)` which is `φ^c` on `𝔤^c` and `0` on its orthogonal complement, the kernel of the projection
`π` onto `𝔤^c` (`CoreLean.piProj`).  It is defined through the orthogonal projection `proj` onto
`𝔤` (`LieSpace.proj`), which reads the real part `A = proj(A + iB)` and the imaginary part
`B = proj(-i(A + iB))` of an element of `𝔤^c`: `i𝔤` is orthogonal to `𝔤`
(`LieSpace.proj_I_smul_val`).  It commutes with `π` (`complexify_piProj`, `piProj_complexify`),
so the operators of the Core at the trivial configuration, which act on the values through `π` and
otherwise alike on every component, commute with it; on `𝔤` it is `φ` (`complexify_val`).

## Main definitions

* `CoreLean.GaugeGroup.LieSpace.complexify φ`: the complex linear map `φ^c ∘ π` of `M_N(ℂ)`.

## Main statements

* `LieSpace.proj_I_smul_val`: `proj(iA) = 0` for `A ∈ 𝔤`;
  `LieSpace.proj_eq_zero_of_forall_re_ntr_mul`: `proj Y = 0` if `Re tr AY = 0` for all `A ∈ 𝔤`;
  `LieSpace.proj_piProj`: `proj(πY) = proj Y`.
* `LieSpace.complexify_val`: `φ^c A = φA` for `A ∈ 𝔤`.
* `LieSpace.complexify_mem_lieC`, `LieSpace.piProj_complexify`, `LieSpace.complexify_piProj`:
  `φ^c ∘ π` takes its values in `𝔤^c` and commutes with `π`.

## References

* Core `def:group`(i)–(iii), `lem:norms`(iv).
-/

@[expose] public section

open Matrix Complex

noncomputable section

namespace CoreLean.GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The orthogonal of `𝔤` -/

/-- **The projection onto `𝔤` vanishes on the orthogonal of `𝔤`**: if `Re tr AY = 0` for every
`A ∈ 𝔤`, then `proj Y = 0`; the elements of `𝔤` being Hermitian, `Re tr AY` is the scalar product
`Re tr A^*Y` of `def:group`(ii). -/
theorem proj_eq_zero_of_forall_re_ntr_mul {Y : Mat} (h : ∀ A ∈ G.lie, (ntr (A * Y)).re = 0) :
    proj hG Y = 0 := by
  change (lieTrace hG).orthogonalProjectionOnto ((TraceSpace.equiv N).symm Y) = 0
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.mem_orthogonal]
  intro u hu
  rw [TraceSpace.inner_def, traceForm_apply, (mem_lieTrace.1 hu).1]
  exact h _ (mem_lieTrace.1 hu)

/-- The trace `tr AB` of two Hermitian matrices is real. -/
theorem im_ntr_mul_of_isHermitian {A B : Mat} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (ntr (A * B)).im = 0 := by
  have h : star (A * B).trace = (A * B).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hA.eq, hB.eq, trace_mul_comm]
  have him : ((A * B).trace).im = 0 := by
    have := congrArg Complex.im h
    rw [Complex.star_def, Complex.conj_im] at this
    linarith
  simp [ntr, Complex.mul_im, him]

/-- **`i𝔤` is orthogonal to `𝔤`**: `proj(iA) = 0` for `A ∈ 𝔤`, since `tr A'(iA) = i tr A'A` is
imaginary for `A, A' ∈ 𝔤` (`im_ntr_mul_of_isHermitian`). -/
@[simp]
theorem proj_I_smul_val (X : LieSpace hG) : proj hG (I • val X) = 0 := by
  refine proj_eq_zero_of_forall_re_ntr_mul fun A hA ↦ ?_
  rw [Matrix.mul_smul, ntr_smul, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, im_ntr_mul_of_isHermitian hA.1 (isHermitian_val X), neg_zero]

/-- **The projection onto `𝔤` factors through `π`**: `proj(πY) = proj Y`, since `𝔤 ⊆ 𝔤^c` and both
projections are orthogonal for the real scalar product `Re tr X^* Y`: `Y - πY` is orthogonal to
`𝔤^c ⊇ 𝔤` (`CoreLean.proj_orth`). -/
theorem proj_piProj [NeZero N] (Y : Mat) : proj hG (piProj hG Y) = proj hG Y := by
  have h : proj hG (Y - piProj hG Y) = 0 := proj_eq_zero_of_forall_re_ntr_mul fun A hA ↦ by
    have e := proj_orth hG Y (lie_subset_lieC hA)
    rw [hA.1] at e
    rw [e, Complex.zero_re]
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

/-! ### The complexification -/

/-- The real linear map `Y ↦ φ(proj Y) + iφ(proj(-iY))` of `M_N(ℂ)`, which `complexify` makes
complex linear. -/
def complexifyAux (φ : LieSpace hG →ₗ[ℝ] LieSpace hG) : Mat →ₗ[ℝ] Mat :=
  val ∘ₗ φ ∘ₗ proj hG +
    (I • LinearMap.id : Mat →ₗ[ℝ] Mat) ∘ₗ val ∘ₗ φ ∘ₗ proj hG ∘ₗ
      ((-I) • LinearMap.id : Mat →ₗ[ℝ] Mat)

theorem complexifyAux_apply (φ : LieSpace hG →ₗ[ℝ] LieSpace hG) (Y : Mat) :
    complexifyAux φ Y = val (φ (proj hG Y)) + I • val (φ (proj hG (-I • Y))) :=
  rfl

theorem complexifyAux_I_smul (φ : LieSpace hG →ₗ[ℝ] LieSpace hG) (Y : Mat) :
    complexifyAux φ (I • Y) = I • complexifyAux φ Y := by
  have e : -I • I • Y = Y := by rw [smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]
  have e' : I • Y = -(-I • Y) := by rw [neg_smul, neg_neg]
  rw [complexifyAux_apply, complexifyAux_apply, e, smul_add, smul_smul, I_mul_I, neg_one_smul,
    add_comm, e', map_neg, map_neg, map_neg]

/-- **The complexification of a real linear map `φ` of `𝔤`, composed with `π`**: the
complex-linear extension to the `𝔤^c` of Core `def:group`(i), the complex linear map of `M_N(ℂ)`
with `φ^c(A + iB) = φA + iφB` on `𝔤^c = 𝔤 ⊕ i𝔤`, and `0` on the orthogonal complement of `𝔤^c`:
`Y ↦ φ(proj Y) + iφ(proj(-iY))` (`complexify_apply`). -/
def complexify (φ : LieSpace hG →ₗ[ℝ] LieSpace hG) : Mat →ₗ[ℂ] Mat where
  toFun := complexifyAux φ
  map_add' := map_add _
  map_smul' c Y := by
    have hc : c • Y = c.re • Y + c.im • (I • Y) := by
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
    rw [hc, map_add, map_smul, map_smul, complexifyAux_I_smul, RingHom.id_apply,
      ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]

theorem complexify_apply (φ : LieSpace hG →ₗ[ℝ] LieSpace hG) (Y : Mat) :
    complexify φ Y = val (φ (proj hG Y)) + I • val (φ (proj hG (-I • Y))) :=
  rfl

/-- **The complexification is `φ` on `𝔤`.** -/
@[simp]
theorem complexify_val (φ : LieSpace hG →ₗ[ℝ] LieSpace hG) (X : LieSpace hG) :
    complexify φ (val X) = val (φ X) := by
  rw [complexify_apply, proj_val, neg_smul, map_neg, proj_I_smul_val, neg_zero, map_zero,
    map_zero, smul_zero, add_zero]

/-- The complexification takes its values in `𝔤^c = 𝔤 ⊕ i𝔤`. -/
theorem complexify_mem_lieC (φ : LieSpace hG →ₗ[ℝ] LieSpace hG) (Y : Mat) :
    complexify φ Y ∈ G.lieC :=
  ⟨_, val_mem _, _, val_mem _, rfl⟩

/-- **`π` fixes the values of the complexification** (`complexify_mem_lieC`). -/
@[simp]
theorem piProj_complexify [NeZero N] (φ : LieSpace hG →ₗ[ℝ] LieSpace hG) (Y : Mat) :
    piProj hG (complexify φ Y) = complexify φ Y :=
  proj_eq hG (complexify_mem_lieC φ Y) fun Z _ ↦ by simp [ntr]

/-- **The complexification reads `π`**: `φ^c(πY) = φ^c(Y)`, the projection onto `𝔤` reading `π`
(`proj_piProj`). -/
@[simp]
theorem complexify_piProj [NeZero N] (φ : LieSpace hG →ₗ[ℝ] LieSpace hG) (Y : Mat) :
    complexify φ (piProj hG Y) = complexify φ Y := by
  rw [complexify_apply, complexify_apply, proj_piProj, ← proj_smul, proj_piProj]

end CoreLean.GaugeGroup.LieSpace
