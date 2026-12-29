module

public import CoreLean.WilsonLoop.ForMathlib.Algebra.Lie.Classical
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Lie.SpecialLinear
public import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Matrix
public import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Unitary.Connected
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Algebra.MatrixExponential
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.Module
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.Trace
public import CoreLean.WilsonLoop.GaugeGroup.Killing

/-!
# The gauge group `SU(N)`: compact, connected, simple, with Killing constant `κ = 2N²`

[WL] `sec:lattice-theory` takes "a compact connected simple Lie group in a fixed unitary
realisation `G ⊂ U(N)`", with `SU(N)` as its example, and [WL] `lem:invariant-forms` ends with
"`κ = 2N²` for `G = SU(N)` in its defining representation", from `K(X, Y) = 2N Tr(XY) = 2N² tr(XY)`
on `𝔰𝔲(N)`.  This file builds `SU(N)` as a gauge group, computes its Lie algebra `𝔤 = i 𝔰𝔲(N)`
(the traceless Hermitian matrices), proves that it meets the three assumptions of [WL] for
`N ≥ 2` (its Lie algebra is simple exactly when `N ≥ 2`), and computes the Killing form of `𝔤`
for every group whose Lie algebra contains these matrices.

## Main definitions

* `CoreLean.GaugeGroup.specialUnitary N`: `SU(N)` in its defining representation, the units of
  `Matrix.specialUnitaryGroup`; it is compact (a `CompactSpace` instance).

## Main statements

* `CoreLean.GaugeGroup.mem_lie_specialUnitary`: the Lie algebra of `SU(N)` is the space of the
  traceless Hermitian matrices (from `det e^X = e^{Tr X}`, `Matrix.det_exp_complex`), and
  `CoreLean.GaugeGroup.mem_lieC_specialUnitary`: its complexification is `𝔰𝔩(N, ℂ)`.
* `CoreLean.GaugeGroup.killingForm_eq_of_specialUnitary_lie_subset`: if `𝔤` contains the Lie
  algebra of `SU(N)` (for instance if `SU(N) ⊆ G ⊆ U(N)`), then
  **`K(A, B) = -2N² (⟨A, B⟩ - tr A tr B)`** on `𝔤`.
* `CoreLean.GaugeGroup.killingConstant_eq_of_lie_eq`: if `𝔤` is the Lie algebra of `SU(N)` and
  `N ≥ 2`, then **`κ = 2N²`** ([WL] `eq:killing-constant`).
* `CoreLean.GaugeGroup.killingConstant_specialUnitary`: **`κ = 2N²` for `SU(N)`**, `N ≥ 2`.
* `CoreLean.GaugeGroup.oneLoopCoefficient_specialUnitary`: the one-loop coefficient of `SU(N)` is
  **`c = 11 κ / (48 π²) = 11 N² / (24 π²)`**, `N ≥ 2` ([WL] `eq:one-loop-coefficient`).
* `CoreLean.GaugeGroup.isConnected_specialUnitary`: **`SU(N)` is connected** (path connected, from
  `Matrix.isPathConnected_specialUnitaryGroup`), and the instance
  `CoreLean.GaugeGroup.pathConnectedSpace_specialUnitary`, which gives
  `ConnectedSpace (specialUnitary N).carrier`.
* `CoreLean.GaugeGroup.isSimple_of_lie_eq`: **a gauge group whose Lie algebra is that of `SU(N)`,
  `N ≥ 2`, is simple** in the sense of `CoreLean.GaugeGroup.IsSimple` (the complex span of an
  ideal is a Lie ideal of `𝔤𝔩(N, ℂ)`, `CoreLean.GaugeGroup.commutator_mem_span_of_mem_lieC`, and
  `Matrix.sl_le_or_subset_range_scalar`).
* `CoreLean.GaugeGroup.isSimple_specialUnitary`, `CoreLean.GaugeGroup.isSimple_specialUnitary_iff`:
  **the Lie algebra of `SU(N)` is simple if and only if `N ≥ 2`**.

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

* [WL] `sec:lattice-theory`, `lem:invariant-forms`, `eq:killing-constant`,
  `eq:one-loop-coefficient`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Matrix Complex NormedSpace

open scoped InnerProductSpace ComplexStarModule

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

/-- `E_ii - E_jj` lies in the Lie algebra of `SU(N)`. -/
theorem single_sub_single_mem_lie_specialUnitary (i j : Fin N) :
    single i i 1 - single j j 1 ∈ (specialUnitary N).lie :=
  mem_lie_specialUnitary.2 ⟨by simp [conjTranspose_sub], by simp⟩

/-- **The complexified Lie algebra of `SU(N)` is `𝔰𝔩(N, ℂ)`**: `𝔤^c` is the space of the
traceless matrices.  Its elements are `A + iB` with `A`, `B` traceless Hermitian, and a traceless
`Z` has traceless real and imaginary parts `(Z + Z^*)/2` and `(Z - Z^*)/(2i)`. -/
theorem mem_lieC_specialUnitary {Z : Mat} : Z ∈ (specialUnitary N).lieC ↔ Z.trace = 0 := by
  refine ⟨?_, fun hZ ↦ mem_lieC_iff.2 ⟨mem_lie_specialUnitary.2 ⟨(ℜ Z).2, ?_⟩,
    mem_lie_specialUnitary.2 ⟨(ℑ Z).2, ?_⟩⟩⟩
  · rintro ⟨A, hA, B, hB, rfl⟩
    rw [trace_add, trace_smul, (mem_lie_specialUnitary.1 hA).2, (mem_lie_specialUnitary.1 hB).2,
      smul_zero, add_zero]
  · simp [realPart_apply_coe, trace_smul, star_eq_conjTranspose, trace_conjTranspose, hZ]
  · simp [imaginaryPart_apply_coe, trace_smul, star_eq_conjTranspose, trace_conjTranspose, hZ]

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
  obtain ⟨i₀, i₁, hi⟩ := (Fin.nontrivial_iff_two_le.2 hN).exists_pair_ne
  refine ⟨⟨LieSpace.mk _ (hsu (single_sub_single_mem_lie_specialUnitary i₀ i₁)), 0, fun h ↦ ?_⟩⟩
  have := congrFun (congrFun (congrArg val h) i₀) i₀
  simp [hi.symm] at this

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

/-! ### `SU(N)` is connected -/

/-- **`SU(N)` is path connected** ([WL] `sec:lattice-theory`), as the image of the path connected
space `Matrix.specialUnitaryGroup` (`Matrix.isPathConnected_specialUnitaryGroup`) under the
continuous map `U ↦ (U, U^*)` into the units. -/
theorem isPathConnected_specialUnitary :
    IsPathConnected ((specialUnitary N).carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  let f (U : specialUnitaryGroup (Fin N) ℂ) : (Matrix (Fin N) (Fin N) ℂ)ˣ :=
    Unitary.toUnits ⟨U, specialUnitaryGroup_le_unitaryGroup U.2⟩
  have hf : Continuous f :=
    Units.continuous_iff.2 ⟨continuous_subtype_val, continuous_star.comp continuous_subtype_val⟩
  have hrange : Set.range f = (specialUnitary N).carrier := by
    ext U
    refine ⟨?_, fun hU ↦ ⟨⟨U, mem_specialUnitary_carrier.1 hU⟩, Units.ext rfl⟩⟩
    rintro ⟨V, rfl⟩
    exact mem_specialUnitary_carrier.2 V.2
  rw [← hrange]
  exact isPathConnected_range hf

/-- **`SU(N)` is a path connected space** ([WL] `sec:lattice-theory`), hence a connected space
(`PathConnectedSpace.connectedSpace`): the typeclass form of
`CoreLean.GaugeGroup.isPathConnected_specialUnitary`. -/
instance pathConnectedSpace_specialUnitary : PathConnectedSpace (specialUnitary N).carrier :=
  isPathConnected_iff_pathConnectedSpace.1 isPathConnected_specialUnitary

/-- **`SU(N)` is connected** ([WL] `sec:lattice-theory`): the set form of the instance
`pathConnectedSpace_specialUnitary`, for upstream's lemmas that take
`hconn : IsConnected (G.carrier : Set GLN)`. -/
theorem isConnected_specialUnitary :
    IsConnected ((specialUnitary N).carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ) :=
  isPathConnected_specialUnitary.isConnected

/-! ### The Lie algebra of `SU(N)` is simple -/

/-- The traceless part `X - tr X · 1` of a matrix is traceless, `N ≠ 0`. -/
theorem trace_sub_ntr_smul_one [NeZero N] (X : Mat) : (X - ntr X • (1 : Mat)).trace = 0 := by
  rw [trace_sub, trace_smul, Matrix.trace_one, ntr, Fintype.card_fin, smul_eq_mul, mul_comm,
    ← mul_assoc, mul_inv_cancel₀ (NeZero.ne _), one_mul, sub_self]

/-- **[WL] `sec:lattice-theory`: the Lie algebra of `SU(N)` is simple**, for every gauge group
whose Lie algebra `𝔤` is that of `SU(N)` (the traceless Hermitian matrices), `N ≥ 2`.

A real ideal `J ⊆ 𝔤` spans a complex subspace `J + iJ` of `M_N(ℂ)`
(`Submodule.mem_span_complex_iff`) which is a Lie ideal of `𝔤𝔩(N, ℂ)`, since every matrix is
`A + iB + c 1` with `A, B ∈ 𝔤`.  By
`Matrix.sl_le_or_subset_range_scalar` it consists of scalar matrices, and then `J = 0` since the
elements of `J` are traceless, or it contains `𝔰𝔩(N, ℂ) ⊇ 𝔤`, and then `J = 𝔤` by taking real
parts. -/
theorem isSimple_of_lie_eq (hlie : G.lie = (specialUnitary N).lie) (hN : 2 ≤ N) : G.IsSimple := by
  have : NeZero N := ⟨by omega⟩
  have hmem {A : Mat} : A ∈ G.lie ↔ Aᴴ = A ∧ A.trace = 0 := by rw [hlie, mem_lie_specialUnitary]
  have hlieC : G.lieC = (specialUnitary N).lieC := by
    simp only [GaugeGroup.lieC, hlie]
  refine ⟨?_, fun J hJ hJI ↦ ?_⟩
  · -- `[E₀₁ + E₁₀, E₀₀ - E₁₁] ≠ 0`
    obtain ⟨i₀, i₁, hi⟩ := (Fin.nontrivial_iff_two_le.2 hN).exists_pair_ne
    refine ⟨single i₀ i₁ 1 + single i₁ i₀ 1, hmem.2 ⟨?_, ?_⟩, single i₀ i₀ 1 - single i₁ i₁ 1,
      hlie ▸ single_sub_single_mem_lie_specialUnitary i₀ i₁, fun h ↦ ?_⟩
    · simp [conjTranspose_add, add_comm]
    · simp [hi, hi.symm]
    · have h01 : (-1 - 1 : ℂ) = 0 := by
        simpa [hi, hi.symm, mul_add, add_mul, mul_sub, sub_mul] using congrFun (congrFun h i₀) i₁
      norm_num at h01
  have hJsa : J ≤ selfAdjoint.submodule ℝ Mat := fun B hB ↦ (hmem.1 (hJ hB)).1
  set Jc := Submodule.span ℂ (J : Set Mat)
  -- `J + iJ` is a Lie ideal of `𝔤𝔩(N, ℂ)`: a bracket with `X` is one with `X - tr X · 1 ∈ 𝔤^c`
  let Ic : LieIdeal ℂ Mat :=
    { Jc with
      lie_mem := fun {X Y} hY ↦ by
        have hX : X - ntr X • (1 : Mat) ∈ G.lieC :=
          hlieC ▸ mem_lieC_specialUnitary.2 (trace_sub_ntr_smul_one X)
        have h := commutator_mem_span_of_mem_lieC hJI hX hY
        rwa [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
          sub_sub_sub_cancel_right, ← Ring.lie_def] at h }
  rcases sl_le_or_subset_range_scalar (.inl two_ne_zero) Ic with h | h
  · -- `J + iJ ⊇ 𝔰𝔩(N, ℂ) ⊇ 𝔤`, and `J = 𝔤` by taking real parts
    right
    refine subset_antisymm hJ fun A hA ↦ ?_
    have hAc : A ∈ Jc := h (LieAlgebra.SpecialLinear.mem_sl.2 (hmem.1 hA).2)
    simpa [IsSelfAdjoint.coe_realPart (hmem.1 hA).1] using
      ((Submodule.mem_span_complex_iff_of_le_selfAdjoint hJsa).1 hAc).1
  · -- `J + iJ` consists of scalars, which are traceless only if they vanish
    left
    refine (Submodule.eq_bot_iff J).2 fun B hB ↦ ?_
    obtain ⟨c, hc⟩ := h (Submodule.subset_span hB : B ∈ Jc)
    have htr : c = 0 := by simpa [← hc, NeZero.ne] using (hmem.1 (hJ hB)).2
    rw [← hc, htr, map_zero]

/-- **[WL] `sec:lattice-theory`: the Lie algebra of `SU(N)` is simple**, `N ≥ 2`. -/
theorem isSimple_specialUnitary (hN : 2 ≤ N) : (specialUnitary N).IsSimple :=
  isSimple_of_lie_eq rfl hN

/-- **The Lie algebra of `SU(N)` is simple if and only if `N ≥ 2`**: for `N ≤ 1` the matrices
commute, so that `𝔤` is abelian. -/
theorem isSimple_specialUnitary_iff : (specialUnitary N).IsSimple ↔ 2 ≤ N := by
  refine ⟨fun h ↦ ?_, isSimple_specialUnitary⟩
  by_contra hN
  have : Subsingleton (Fin N) := Fin.subsingleton_iff_le_one.2 (by omega)
  obtain ⟨A, -, B, -, hAB⟩ := h.1
  refine hAB (sub_eq_zero.2 (Matrix.ext fun i j ↦ ?_))
  obtain rfl := Subsingleton.elim i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Subsingleton.elim k i, mul_comm]

end GaugeGroup

end CoreLean
