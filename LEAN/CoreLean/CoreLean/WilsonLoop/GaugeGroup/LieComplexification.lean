import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import CoreLean.WilsonLoop.GaugeGroup.LieSpace

/-!
# `𝔤^c = 𝔤 ⊕ i𝔤` as real vector spaces, and `dim_ℂ 𝔤^c = dim_ℝ 𝔤`

The complexification `𝔤^c = {A + iB | A, B ∈ 𝔤}` of the Lie algebra `𝔤` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:group`(i)) is a direct sum: the elements of `𝔤`
are Hermitian, so `A + iB = 0` forces `A = B = 0` (`𝔤` is totally real).  Hence `𝔤^c` is, as a
real vector space, `𝔤 × 𝔤`, and its complex dimension is the real dimension `d` of `𝔤`.

## Main definitions

* `CoreLean.GaugeGroup.LieSpace.prodEquivLieC hG`: `𝔤 × 𝔤 ≃ₗ[ℝ] 𝔤^c`, `(A, B) ↦ A + iB`.

## Main statements

* `CoreLean.GaugeGroup.LieSpace.add_I_smul_eq_zero_iff`: for `A, B ∈ 𝔤`, `A + iB = 0` iff
  `A = B = 0`.
* `CoreLean.GaugeGroup.finrank_lieCSubmodule`: `dim_ℂ 𝔤^c = dim_ℝ 𝔤`.

## References

* Core, `def:group`(i).
-/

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

end LieSpace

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
