import CoreLean.WilsonLoop.ForMathlib.Algebra.Lie.Classical
import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Matrix
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Algebra.MatrixExponential
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.Trace
import CoreLean.WilsonLoop.GaugeGroup.Killing

/-!
# The gauge group `SU(N)` and its Killing constant `κ = 2N²`

[WL] `lem:invariant-forms` ends with "`κ = 2N²` for `G = SU(N)` in its defining representation",
from `K(X, Y) = 2N Tr(XY) = 2N² tr(XY)` on `𝔰𝔲(N)`.  This file builds `SU(N)` as a gauge group,
computes its Lie algebra `𝔤 = i 𝔰𝔲(N)` (the traceless Hermitian matrices), and computes the
Killing form of `𝔤` for every group whose Lie algebra contains these matrices.

## Main definitions

* `CoreLean.GaugeGroup.specialUnitary N`: `SU(N)` in its defining representation, the units of
  `Matrix.specialUnitaryGroup`; it is compact (a `CompactSpace` instance).

## Main statements

* `CoreLean.GaugeGroup.mem_lie_specialUnitary`: the Lie algebra of `SU(N)` is the space of the
  traceless Hermitian matrices (from `det e^X = e^{Tr X}`, `Matrix.det_exp_complex`).
* `CoreLean.GaugeGroup.killingForm_eq_of_specialUnitary_lie_subset`: if `𝔤` contains the Lie
  algebra of `SU(N)` (for instance if `SU(N) ⊆ G ⊆ U(N)`), then
  **`K(A, B) = -2N² (⟨A, B⟩ - tr A tr B)`** on `𝔤`.
* `CoreLean.GaugeGroup.killingConstant_eq_of_lie_eq`: if `𝔤` is the Lie algebra of `SU(N)` and
  `N ≥ 2`, then **`κ = 2N²`** ([WL] `eq:killing-constant`).
* `CoreLean.GaugeGroup.killingConstant_specialUnitary`: **`κ = 2N²` for `SU(N)`**, `N ≥ 2`.
* `CoreLean.GaugeGroup.oneLoopCoefficient_specialUnitary`: the one-loop coefficient of `SU(N)` is
  **`c = 11 κ / (48 π²) = 11 N² / (24 π²)`**, `N ≥ 2` ([WL] `eq:one-loop-coefficient`).

## Implementation notes

* The bracket of `𝔤` is `i[A, B]`, so `ad A ∘ ad B = -[A, [B, ·]]` on `𝔤`.  The complex-linear
  map `T = -[A, [B, ·]]` of `M_N(ℂ)` commutes with `X ↦ X^*` and maps the Hermitian matrices into
  the traceless Hermitian ones, hence into `𝔤`; so the trace of `ad A ∘ ad B` on `𝔤` is the real
  part of the complex trace of `T` on `M_N(ℂ)` (`LinearMap.re_trace_eq_trace_restrict_of_le`),
  which is `-K_{𝔤𝔩(N)}(A, B) = -(2N Tr AB - 2 Tr A Tr B)` (`Matrix.killingForm_apply_apply`).
* With the scalar product `⟨A, B⟩ = tr AB = N⁻¹ Tr AB` of `def:group`(ii), the identity
  `K(X, Y) = 2N Tr XY` of [WL] on `𝔰𝔲(N) = i 𝔤` reads `K(A, B) = -2N² ⟨A, B⟩` on `𝔤`, which is
  `κ = 2N²` in the normalisation of `CoreLean.GaugeGroup.killingConstant`.  For `SU(2)`, `κ = 8`.
* The results on `κ` are stated for every proof of `LieInput`, so that they apply to the proof
  `GaugeGroup.lieInput_of_compactSpace` used by `oneLoopCoefficient`.

## References

* [WL] `lem:invariant-forms`, `eq:killing-constant`, `eq:one-loop-coefficient`.
-/

noncomputable section

namespace CoreLean

open Matrix Complex NormedSpace

open scoped InnerProductSpace

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace GaugeGroup

/-! ### The gauge group `SU(N)` -/

variable (N) in
/-- **`SU(N)` in its defining representation** as a gauge group: the invertible matrices which
are unitary with determinant one (the units of `Matrix.specialUnitaryGroup`). -/
def specialUnitary : GaugeGroup N where
  carrier := (specialUnitaryGroup (Fin N) ℂ).units
  unitary _ hU := specialUnitaryGroup_le_unitaryGroup hU.1

/-- An invertible matrix lies in `SU(N)` if and only if it is unitary with determinant one: its
inverse is then its adjoint, which is unitary with determinant one as well. -/
@[simp]
theorem mem_specialUnitary_carrier {U : (Matrix (Fin N) (Fin N) ℂ)ˣ} :
    U ∈ (specialUnitary N).carrier ↔ (U : Mat) ∈ specialUnitaryGroup (Fin N) ℂ := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  have hinv : ((U⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) = star (U : Mat) :=
    Units.inv_eq_of_mul_eq_one_right (mem_unitaryGroup_iff.1 h.1)
  change ((U⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ specialUnitaryGroup (Fin N) ℂ
  rw [hinv]
  exact (star (⟨U, h⟩ : specialUnitaryGroup (Fin N) ℂ)).2

/-- **`SU(N)` is compact**, as the image of the compact set `Matrix.specialUnitaryGroup` in the
units. -/
instance compactSpace_specialUnitary : CompactSpace (specialUnitary N).carrier :=
  isCompact_iff_compactSpace.1 (Submonoid.units_isCompact isCompact_specialUnitaryGroup)

/-- **The Lie algebra of `SU(N)` is the space of the traceless Hermitian matrices**: `e^{itA}`
is unitary for Hermitian `A`, with determinant `e^{it Tr A}` (`Matrix.det_exp_complex`), which is
`1` for every real `t` if and only if `Tr A = 0`. -/
theorem mem_lie_specialUnitary {A : Mat} :
    A ∈ (specialUnitary N).lie ↔ Aᴴ = A ∧ A.trace = 0 := by
  refine and_congr_right fun hA ↦ ?_
  have hdet (t : ℝ) : (exp ((I * t) • A)).det = Complex.exp (I * t * A.trace) := by
    rw [det_exp_complex, trace_smul, smul_eq_mul]
  have hskew (t : ℝ) : (I * t) • A ∈ skewAdjoint Mat :=
    IsSelfAdjoint.smul_mem_skewAdjoint (by simp [skewAdjoint.mem_iff]) hA
  simp only [mem_specialUnitary_carrier, expU_val, mem_specialUnitaryGroup_iff,
    exp_mem_unitaryGroup_of_mem_skewAdjoint (hskew _), true_and, hdet]
  refine ⟨fun h ↦ ?_, fun h t ↦ by rw [h, mul_zero, Complex.exp_zero]⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, A.trace = r :=
    ⟨A.trace.re, Complex.ext rfl (by simp [IsHermitian.im_trace hA])⟩
  rw [hr, ofReal_eq_zero]
  by_contra hne
  have h1 := h (Real.pi / r)
  rw [hr, mul_assoc, ← ofReal_mul, div_mul_cancel₀ _ hne, mul_comm, exp_pi_mul_I] at h1
  norm_num at h1

/-- The Lie algebra of `SU(N)` is a Lie algebra (`LieInput`): the traceless Hermitian matrices
are closed under sums and under `(A, B) ↦ i[A, B]`. -/
theorem lieInput_specialUnitary : (specialUnitary N).LieInput where
  add_mem A hA B hB := by
    rw [mem_lie_specialUnitary] at hA hB ⊢
    rw [conjTranspose_add, hA.1, hB.1, trace_add, hA.2, hB.2, add_zero]
    exact ⟨rfl, rfl⟩
  bracket_mem A hA B hB := by
    rw [mem_lie_specialUnitary] at hA hB ⊢
    refine ⟨?_, by rw [trace_smul, trace_sub, trace_mul_comm, sub_self, smul_zero]⟩
    rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hA.1, hB.1,
      star_def, conj_I, neg_smul, ← smul_neg, neg_sub]

/-! ### The Killing form of `𝔤` when `𝔤` contains the traceless Hermitian matrices -/

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : GaugeGroup N} {hG : G.LieInput}

open LieAlgebra LinearMap LieSpace

/-- **The Killing form of `𝔤` when `𝔤 ⊇ i 𝔰𝔲(N)`** (for instance `SU(N) ⊆ G ⊆ U(N)`): if `𝔤`
contains the traceless Hermitian matrices (the Lie algebra of `SU(N)`), then
`K(A, B) = -2N² (⟨A, B⟩ - tr A tr B)`, with the normalised trace `tr = N⁻¹ Tr`.  On
`Lie G = i 𝔤` this is `K(X, Y) = 2N Tr XY - 2 Tr X Tr Y`, the Killing form of `𝔤𝔩(N, ℂ)`. -/
theorem killingForm_eq_of_specialUnitary_lie_subset (hsu : (specialUnitary N).lie ⊆ G.lie)
    (A B : LieSpace hG) :
    killingForm ℝ (LieSpace hG) A B =
      -(2 * N ^ 2) * (⟪A, B⟫_ℝ - (ntr (val A)).re * (ntr (val B)).re) := by
  set a := val A
  set b := val B
  have ha : aᴴ = a := (val_mem A).1
  have hb : bᴴ = b := (val_mem B).1
  set T : Mat →ₗ[ℂ] Mat := -(ad ℂ Mat a ∘ₗ ad ℂ Mat b)
  have hT (Z : Mat) : T (star Z) = star (T Z) := by
    simp only [T, LinearMap.neg_apply, LinearMap.comp_apply, LieAlgebra.ad_apply, star_neg,
      IsSelfAdjoint.star_lie_lie ha hb]
  have hW : G.lieSubmodule hG ≤ selfAdjoint.submodule ℝ Mat := fun Z hZ ↦ hZ.1
  have hTW (Z : Mat) (hZ : IsSelfAdjoint Z) : T Z ∈ G.lieSubmodule hG := by
    refine hsu (mem_lie_specialUnitary.2 ⟨T.isSelfAdjoint_apply_of_map_star hT hZ, ?_⟩)
    simp only [T, LinearMap.neg_apply, LinearMap.comp_apply, LieAlgebra.ad_apply, Ring.lie_def,
      trace_neg, trace_sub, trace_mul_comm a, sub_self, neg_zero]
  -- `ad A ∘ ad B` on `𝔤` is the restriction of `T`
  have hconj : (equivLieSubmodule hG).conj (ad ℝ (LieSpace hG) A ∘ₗ ad ℝ (LieSpace hG) B) =
      (T.restrictScalars ℝ).restrict fun Z hZ ↦ hTW Z (hW hZ) := by
    refine LinearMap.ext fun Z ↦ Subtype.ext ?_
    change val ⁅A, ⁅B, (equivLieSubmodule hG).symm Z⁆⁆ = T Z
    simp only [val_lie, val_equivLieSubmodule_symm_apply, T, LinearMap.neg_apply,
      LinearMap.comp_apply, LieAlgebra.ad_apply, Ring.lie_def, Matrix.mul_smul, Matrix.smul_mul,
      mul_sub, sub_mul, smul_sub, smul_smul, I_mul_I, neg_one_smul]
    abel
  have htr := T.re_trace_eq_trace_restrict_of_le hT hW hTW
  rw [← hconj, LinearMap.trace_conj', ← _root_.killingForm_apply_apply] at htr
  have hntr (X : Mat) : (ntr X).re = (N : ℝ)⁻¹ * X.trace.re := by
    rw [ntr, ← ofReal_natCast, ← ofReal_inv, re_ofReal_mul]
  have e₁ : ((2 : ℂ) * Fintype.card (Fin N) * (a * b).trace).re = 2 * N * (a * b).trace.re := by
    simp
  have e₂ : ((2 : ℂ) * a.trace * b.trace).re = 2 * a.trace.re * b.trace.re := by
    simp [mul_re, IsHermitian.im_trace ha, IsHermitian.im_trace hb]
  rw [← htr, map_neg, ← _root_.killingForm_apply_apply, Matrix.killingForm_apply_apply, neg_re,
    sub_re, e₁, e₂, inner_eq_re_ntr, hntr, hntr, hntr]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Matrix.trace]
  · field_simp
    ring

/-- **`𝔤 ≠ 0` if it contains the Lie algebra of `SU(N)` and `N ≥ 2`**: it contains
`diag(1, -1, 0, …, 0)`. -/
theorem nontrivial_lieSpace_of_specialUnitary_lie_subset (hsu : (specialUnitary N).lie ⊆ G.lie)
    (hN : 2 ≤ N) : Nontrivial (LieSpace hG) := by
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have hi : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  set D : Mat := single i₀ i₀ 1 - single i₁ i₁ 1
  have hD : D ∈ G.lie :=
    hsu (mem_lie_specialUnitary.2 ⟨by simp [D, conjTranspose_sub], by simp [D]⟩)
  refine ⟨⟨LieSpace.mk D hD, 0, fun h ↦ ?_⟩⟩
  have := congrFun (congrFun (congrArg val h) i₀) i₀
  simp [D, hi.symm] at this

/-- **[WL] `eq:killing-constant` for `SU(N)`, `κ = 2N²`**, for every gauge group whose Lie
algebra `𝔤` is that of `SU(N)`, the space of the traceless Hermitian matrices, `N ≥ 2`: then
`K(A, B) = -2N² ⟨A, B⟩` on `𝔤`, that is `K(X, Y) = 2N² tr XY = 2N Tr XY` on `Lie G = i 𝔤`. -/
theorem killingConstant_eq_of_lie_eq (hlie : G.lie = (specialUnitary N).lie) (hN : 2 ≤ N) :
    killingConstant hG = 2 * N ^ 2 := by
  have := nontrivial_lieSpace_of_specialUnitary_lie_subset (hG := hG) hlie.ge hN
  refine killingConstant_eq_of_killingForm_eq fun A B ↦ ?_
  rw [killingForm_eq_of_specialUnitary_lie_subset hlie.ge, ntr,
    (mem_lie_specialUnitary.1 (hlie ▸ val_mem A)).2]
  simp

/-- **[WL] `lem:invariant-forms`: `κ = 2N²` for `G = SU(N)` in its defining representation**,
`N ≥ 2`, for every proof `hG` that its Lie algebra is a Lie algebra. -/
theorem killingConstant_specialUnitary (hN : 2 ≤ N) (hG : (specialUnitary N).LieInput) :
    killingConstant hG = 2 * N ^ 2 :=
  killingConstant_eq_of_lie_eq rfl hN

/-- For `SU(2)`, `κ = 8`. -/
example (hG : (specialUnitary 2).LieInput) : killingConstant hG = 8 := by
  rw [killingConstant_specialUnitary le_rfl]
  norm_num

/-- **[WL] `eq:one-loop-coefficient` for `SU(N)`**: `c = 11 κ / (48 π²) = 11 N² / (24 π²)`,
`N ≥ 2`. -/
theorem oneLoopCoefficient_specialUnitary (hN : 2 ≤ N) :
    (specialUnitary N).oneLoopCoefficient = 11 * N ^ 2 / (24 * Real.pi ^ 2) := by
  rw [oneLoopCoefficient_eq _ lieInput_specialUnitary, killingConstant_specialUnitary hN]
  ring

end GaugeGroup

end CoreLean
