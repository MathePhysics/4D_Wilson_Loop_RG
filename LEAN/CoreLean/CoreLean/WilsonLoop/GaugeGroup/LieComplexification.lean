module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import CoreLean.WilsonLoop.GaugeGroup.LieSpace
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormExtend
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormPi

/-!
# `𝔤^c = 𝔤 ⊕ i𝔤` as real vector spaces, and `dim_ℂ 𝔤^c = dim_ℝ 𝔤`

The complexification `𝔤^c = {A + iB | A, B ∈ 𝔤}` of the Lie algebra `𝔤` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:group`(i)) is a direct sum: the elements of `𝔤`
are Hermitian, so `A + iB = 0` forces `A = B = 0` (`𝔤` is totally real).  Hence `𝔤^c` is, as a
real vector space, `𝔤 × 𝔤`, and its complex dimension is the real dimension `d` of `𝔤`.

## Main definitions

* `CoreLean.GaugeGroup.LieSpace.prodEquivLieC hG`: `𝔤 × 𝔤 ≃ₗ[ℝ] 𝔤^c`, `(A, B) ↦ A + iB`.
* `CoreLean.GaugeGroup.LieSpace.realForm hG`: `𝔤` as a real form of `𝔤^c` (`RealForm`).
* `CoreLean.GaugeGroup.LieSpace.toLieC hG`: the inclusion `𝔤 → 𝔤^c`, real linear and continuous.
* `CoreLean.GaugeGroup.adLieC hG hU`: the adjoint action `Ad_U` on `𝔤^c`, a complex linear
  equivalence, for `U` in the stabiliser of `𝔤^c`.

## Main statements

* `CoreLean.GaugeGroup.LieSpace.add_I_smul_eq_zero_iff`: for `A, B ∈ 𝔤`, `A + iB = 0` iff
  `A = B = 0`.
* `CoreLean.GaugeGroup.LieSpace.eq_zero_of_forall_toLieC`: a complex linear map on the fields with
  values in `𝔤^c` which vanishes at the fields with values in `𝔤` is zero.
* `CoreLean.GaugeGroup.finrank_lieCSubmodule`: `dim_ℂ 𝔤^c = dim_ℝ 𝔤`.
* `CoreLean.GaugeGroup.adLieC_realForm_incl`: for `h ∈ G`, `Ad_h` on `𝔤^c` extends the isometry
  `Ad_h` of `𝔤` (`LieSpace.adIsometry`).

## References

* Core, `def:group`(i).
-/

@[expose] public section

open Module

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace GaugeGroup

variable {G : GaugeGroup N} {hG : G.LieInput}

namespace LieSpace

/-- **`𝔤` is totally real**: for `A, B ∈ 𝔤`, `A + iB = 0` iff `A = B = 0`, the elements of `𝔤`
being Hermitian (`(A + iB)^* = A - iB`). -/
theorem add_I_smul_eq_zero_iff {X Y : LieSpace hG} :
    val X + Complex.I • val Y = 0 ↔ X = 0 ∧ Y = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hX, hY⟩ ↦ by simp [hX, hY]⟩
  have h' : val X - Complex.I • val Y = 0 := by
    have := congrArg Matrix.conjTranspose h
    rwa [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, (isHermitian_val X).eq,
      (isHermitian_val Y).eq, Complex.star_def, Complex.conj_I, neg_smul, ← sub_eq_add_neg,
      Matrix.conjTranspose_zero] at this
  have hA : (2 : ℂ) • val X = (val X + Complex.I • val Y) + (val X - Complex.I • val Y) := by
    rw [two_smul]; abel
  have hB : (2 * Complex.I) • val Y =
      (val X + Complex.I • val Y) - (val X - Complex.I • val Y) := by
    rw [mul_smul, two_smul]; abel
  rw [h, h', add_zero] at hA
  rw [h, h', sub_zero] at hB
  refine ⟨val_injective ?_, val_injective ?_⟩
  · simpa using (smul_eq_zero.1 hA).resolve_left two_ne_zero
  · simpa using (smul_eq_zero.1 hB).resolve_left (by simp)

variable (hG) in
/-- **`𝔤^c = 𝔤 ⊕ i𝔤`** (Core, `def:group`(i)) as real vector spaces: `(A, B) ↦ A + iB`, a
bijection by the definition of `𝔤^c` and `add_I_smul_eq_zero_iff`. -/
def prodEquivLieC : (LieSpace hG × LieSpace hG) ≃ₗ[ℝ] G.lieCSubmodule hG :=
  LinearEquiv.ofBijective
    { toFun p := ⟨val p.1 + Complex.I • val p.2, ⟨_, val_mem p.1, _, val_mem p.2, rfl⟩⟩
      map_add' p q := Subtype.ext <| by
        simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add, Submodule.coe_add]
        abel
      map_smul' r p := Subtype.ext <| by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply,
          Submodule.coe_smul_of_tower, smul_add]
        rw [smul_comm] }
    ⟨(injective_iff_map_eq_zero _).2 fun p hp ↦ by
      have := add_I_smul_eq_zero_iff.1 (congrArg Subtype.val hp)
      exact Prod.ext this.1 this.2,
    fun Z ↦ by
      obtain ⟨A, hA, B, hB, hZ⟩ := Z.2
      exact ⟨(mk A hA, mk B hB), Subtype.ext hZ.symm⟩⟩

@[simp]
theorem coe_prodEquivLieC_apply (p : LieSpace hG × LieSpace hG) :
    (prodEquivLieC hG p : Mat) = val p.1 + Complex.I • val p.2 :=
  rfl

variable (hG) in
/-- **`𝔤` is a real form of `𝔤^c`** (Core, `def:group`(i)): `𝔤^c = 𝔤 ⊕ i𝔤` by
`prodEquivLieC`. -/
def realForm : RealForm (LieSpace hG) (G.lieCSubmodule hG) where
  equiv := prodEquivLieC hG
  equiv_apply_eq_add_I_smul _ _ := Subtype.ext (by simp)

@[simp]
theorem coe_realForm_incl_apply (X : LieSpace hG) : ((realForm hG).incl X : Mat) = val X := by
  simp [RealForm.incl_apply, realForm]

section ToLieC

open scoped Matrix.Norms.L2Operator

variable (hG) in
/-- **The inclusion `𝔤 → 𝔤^c`** (Core `def:group`(i), `𝔤^c = 𝔤 ⊕ i𝔤`), a real continuous linear
map. -/
def toLieC : LieSpace hG →L[ℝ] G.lieCSubmodule hG :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ ⟨val X, lie_subset_lieC (val_mem X)⟩
      map_add' := fun X Y ↦ Subtype.ext (map_add val X Y)
      map_smul' := fun r X ↦ Subtype.ext (map_smul val r X) }

variable (hG) in
@[simp]
theorem coe_toLieC (X : LieSpace hG) : ((toLieC hG X : G.lieCSubmodule hG) : Matrix _ _ ℂ) =
    val X :=
  rfl

/-- A complex linear map on the fields with values in `𝔤^c` which vanishes at the fields with values
in `𝔤` is zero (Core `def:group`(i)). -/
theorem eq_zero_of_forall_toLieC {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {T : (ι → G.lieCSubmodule hG) →L[ℂ] F}
    (h : ∀ B : ι → LieSpace hG, T (fun b ↦ toLieC hG (B b)) = 0) : T = 0 := by
  refine ContinuousLinearMap.coe_injective <|
    (RealForm.pi fun _ : ι ↦ realForm hG).ext_incl fun B ↦ ?_
  rw [show (RealForm.pi fun _ : ι ↦ realForm hG).incl B =
    fun b ↦ toLieC hG (B b) from funext fun b ↦ Subtype.ext (by simp)]
  exact h B

end ToLieC

end LieSpace

/-! ### The adjoint action on `𝔤^c` -/

variable (hG) in
/-- **The adjoint action `Ad_U` on `𝔤^c`**, a complex linear equivalence of `𝔤^c`, for `U` in the
stabiliser of `𝔤^c` (`GaugeGroup.lieCStabilizer`), which contains `G`
(`GaugeGroup.carrier_le_lieCStabilizer`) and `G^c`.  On `𝔤` and for `U ∈ G` it is
`LieSpace.adIsometry`. -/
def adLieC {U : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hU : U ∈ G.lieCStabilizer) :
    G.lieCSubmodule hG ≃ₗ[ℂ] G.lieCSubmodule hG where
  toFun Z := ⟨Ad U Z, Ad_mem_lieC_of_mem_lieCStabilizer hU Z.2⟩
  invFun Z := ⟨Ad U⁻¹ Z, Ad_mem_lieC_of_mem_lieCStabilizer (inv_mem hU) Z.2⟩
  map_add' Z Z' := Subtype.ext (Ad_add U Z Z')
  map_smul' c Z := Subtype.ext (Ad_smul U c Z)
  left_inv Z := Subtype.ext (Ad_inv_Ad U Z)
  right_inv Z := Subtype.ext (by simp only [← Ad_mul, mul_inv_cancel, Ad_one])

@[simp]
theorem coe_adLieC_apply {U : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hU : U ∈ G.lieCStabilizer)
    (Z : G.lieCSubmodule hG) : (adLieC hG hU Z : Mat) = Ad U Z :=
  rfl

@[simp]
theorem coe_adLieC_symm_apply {U : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hU : U ∈ G.lieCStabilizer)
    (Z : G.lieCSubmodule hG) : ((adLieC hG hU).symm Z : Mat) = Ad U⁻¹ Z :=
  rfl

/-- **`Ad_h` on `𝔤^c` extends the isometry `Ad_h` of `𝔤`** for `h ∈ G`, along the real form
`LieSpace.realForm`. -/
theorem adLieC_realForm_incl {h : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hh : h ∈ G.carrier)
    (X : LieSpace hG) :
    adLieC hG (G.carrier_le_lieCStabilizer hh) ((LieSpace.realForm hG).incl X) =
      (LieSpace.realForm hG).incl (LieSpace.adIsometry hG hh X) :=
  Subtype.ext (by simp [LieSpace.val_adIsometry])

variable (hG) in
/-- **`dim_ℂ 𝔤^c = dim_ℝ 𝔤`** (Core, `def:group`(i)): `𝔤^c ≅ 𝔤 × 𝔤` as real vector spaces
(`LieSpace.prodEquivLieC`), and the real dimension of a complex space is twice its complex
dimension. -/
theorem finrank_lieCSubmodule : finrank ℂ (G.lieCSubmodule hG) = finrank ℝ (LieSpace hG) := by
  have h := (LieSpace.prodEquivLieC hG).finrank_eq
  rw [finrank_prod, finrank_real_of_complex] at h
  omega

end GaugeGroup

end CoreLean
