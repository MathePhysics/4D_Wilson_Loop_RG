module

public import Mathlib.Algebra.Lie.InvariantForm
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.BilinearForm.RelativeTrace

/-!
# Invariant inner products on real Lie algebras: the Killing form and the constant `κ`

Let `L` be a finite-dimensional real Lie algebra with an invariant inner product `B`: a
symmetric, positive definite bilinear form with `B ⁅x, y⁆ z = -B y ⁅x, z⁆`
(`LieAlgebra.IsInvariantInner`).  This is the setting of the Lie algebra of a compact group with
an `Ad`-invariant inner product.  Then:

* the maps `ad x` are `B`-antisymmetric, and the Killing form `K(x, y) = Tr(ad x ad y)` is
  negative semidefinite: `K(x, x) = -∑ⱼ B ⁅x, bⱼ⁆ ⁅x, bⱼ⁆` for every `B`-orthonormal basis;
* every invariant bilinear form on a simple `L` is a multiple of `B`;
* hence `K = -κ B` on a simple `L`, with `κ = LieAlgebra.killingConstant B > 0`.

## Main definitions

* `LieAlgebra.IsInvariantInner B`: `B` is an invariant inner product.
* `LieAlgebra.killingOperator B`: the operator `S` with `B (S x) y = K(x, y)`.
* `LieAlgebra.killingConstant B`: `κ = -Tr S / dim L`, minus the mean of the eigenvalues of `S`.

## Main statements

* `LieAlgebra.killingConstant_eq_relTrace`: `κ = -relTrace K B / dim L`
  (`LinearMap.BilinForm.relTrace`).
* `LieAlgebra.killingConstant_eq_sum`, `LieAlgebra.sum_killingForm_self_of_orthonormal`:
  `κ dim L = -∑ᵢ K(bᵢ, bᵢ)` for a `B`-orthonormal basis, every `B`.
* `LieAlgebra.IsInvariantInner.killingForm_self_eq`,
  `LieAlgebra.IsInvariantInner.killingForm_self_nonpos`: the Killing form is negative
  semidefinite.
* `LieAlgebra.IsInvariantInner.killingConstant_eq_of_killingForm_eq`: if `K = -c B`, then
  `κ = c`.
* `LieAlgebra.IsInvariantInner.killingConstant_pos`: `κ > 0` if `L` is not abelian.
* `LinearMap.eq_zero_of_map_lie_of_derivedSeries`: on a perfect Lie algebra (`⁅L, L⁆ = L`) a
  linear map which vanishes on brackets vanishes.
* `LinearMap.BilinForm.eq_zero_of_isAlt_of_lieInvariant`,
  `LinearMap.BilinForm.isSymm_of_lieInvariant`: on a perfect Lie algebra (`⁅L, L⁆ = L`, for
  instance a simple one, `LieAlgebra.IsSimple.derivedSeries_one_eq_top`) an alternating invariant
  form vanishes, and every invariant form is symmetric.
* `LieAlgebra.IsInvariantInner.exists_eq_mul_of_lieInvariant`: on a simple `L`, every invariant
  bilinear form is `c B` ([WL] `lem:invariant-forms`).
* `LieAlgebra.IsInvariantInner.killingForm_eq_neg_killingConstant_mul`: `K = -κ B` on a simple
  `L`.

## Implementation notes

* The inner product is a bilinear form `B` and not an `InnerProductSpace` instance: a
  `NormedAddCommGroup L` and a `LieRing L` would carry two unrelated additive groups.  The two
  statements which need the Euclidean structure (a `B`-orthonormal basis, and an eigenvector of a
  `B`-symmetric operator) build it locally from `B` (`IsInvariantInner.core`), over the additive
  group of `L`.  For the same reason `killingOperator` is `LinearMap.BilinForm.relOperator`,
  built on `symmCompOfNondegenerate`, the bilinear-form version of
  `InnerProductSpace.continuousLinearMapOfBilin`.
* The proof that an invariant form is a multiple of `B` reduces to symmetric forms
  (`isSymm_of_lieInvariant`), and then follows
  `YM.Gauge.invariant_scalar` of OpenAI's Lean Yang–Mills release (`YM/Gauge/Casimir.lean`,
  Apache-2.0), there stated for the Lie algebra of a matrix group in colour coordinates: the
  operator `A` with `B (A x) y = B' x y` is `B`-symmetric and commutes with every `ad x`, so that
  each of its eigenspaces is an ideal, hence all of `L`.  `LieAlgebra.killingConstant`
  corresponds to `YM.Gauge.casimir` there, defined here basis-free through the trace of `S`.

## References

* [WL] `lem:invariant-forms`, `eq:killing-constant`.
-/

@[expose] public section

noncomputable section

open Module

/-! ### Invariant forms on perfect Lie algebras -/

section Perfect

variable {R L M : Type*} [CommRing R] [LieRing L] [AddCommGroup M] [Module R M]
  [LieRingModule L M]

/-- The transpose of an invariant bilinear form is invariant. -/
theorem LinearMap.BilinForm.lieInvariant_flip {Φ : LinearMap.BilinForm R M}
    (hΦ : Φ.lieInvariant L) : Φ.flip.lieInvariant L := fun x y z ↦ by
  change Φ z ⁅x, y⁆ = -Φ ⁅x, z⁆ y
  rw [hΦ x z y, neg_neg]

variable [LieAlgebra R L]

/-- **A simple Lie algebra is perfect**: `⁅L, L⁆ = L`. -/
theorem LieAlgebra.IsSimple.derivedSeries_one_eq_top (R L : Type*) [CommRing R] [LieRing L]
    [LieAlgebra R L] [LieAlgebra.IsSimple R L] : LieAlgebra.derivedSeries R L 1 = ⊤ := by
  have h : ¬IsLieAbelian (⊤ : LieIdeal R L) := fun h ↦ LieAlgebra.IsSimple.non_abelian R
    ((lie_abelian_iff_equiv_lie_abelian LieIdeal.topEquiv).1 h)
  simpa using lie_eq_self_of_isAtom_of_nonabelian ⊤ (LieAlgebra.IsSimple.isAtom_top R L) h

/-- **A linear map on a perfect Lie algebra which vanishes on brackets vanishes**: if
`⁅L, L⁆ = L` and `f ⁅x, y⁆ = 0` for all `x, y`, then `f = 0`.  For instance, a trace of a
representation of a perfect (e.g. simple) Lie algebra vanishes. -/
theorem LinearMap.eq_zero_of_map_lie_of_derivedSeries {V : Type*} [AddCommGroup V] [Module R V]
    (hL : LieAlgebra.derivedSeries R L 1 = ⊤) (f : L →ₗ[R] V) (hf : ∀ x y : L, f ⁅x, y⁆ = 0) :
    f = 0 := by
  ext x
  have hx : x ∈ Submodule.span R {⁅u, v⁆ | (u : L) (v : L)} := by
    rw [← LieAlgebra.coe_derivedSeries_one_eq, hL]
    trivial
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a, b, rfl⟩ := hu
    exact hf a b
  | zero => simp
  | add u v _ _ hu hv => simp [hu, hv]
  | smul r u _ hu => simp [hu]

/-- **An alternating invariant bilinear form on a perfect Lie algebra vanishes**: if
`⁅L, L⁆ = L` and `ω ⁅x, y⁆ z = -ω y ⁅x, z⁆`, `ω x x = 0`, then `ω = 0`.  The trilinear form
`ω ⁅x, y⁆ z` is antisymmetric in `(x, y)` and symmetric in `(y, z)`, hence zero. -/
theorem LinearMap.BilinForm.eq_zero_of_isAlt_of_lieInvariant [IsAddTorsionFree R]
    (hL : LieAlgebra.derivedSeries R L 1 = ⊤) {ω : LinearMap.BilinForm R L} (hω : ω.IsAlt)
    (hinv : ω.lieInvariant L) : ω = 0 := by
  have hs (x y z : L) : ω ⁅x, y⁆ z = ω ⁅x, z⁆ y := by rw [hinv, hω.neg_eq]
  have ha (x y z : L) : ω ⁅x, y⁆ z = -ω ⁅y, x⁆ z := by
    rw [← lie_skew, map_neg, LinearMap.neg_apply]
  have hφ (x y z : L) : ω ⁅x, y⁆ z = 0 := by
    refine self_eq_neg.1 ?_
    linear_combination hs x y z + ha x z y - hs z x y - ha z y x + hs y z x + ha y x z
  ext x z
  exact LinearMap.congr_fun (LinearMap.eq_zero_of_map_lie_of_derivedSeries hL (ω.flip z)
    fun x y ↦ hφ x y z) x

/-- **An invariant bilinear form on a perfect Lie algebra is symmetric.** -/
theorem LinearMap.BilinForm.isSymm_of_lieInvariant [IsAddTorsionFree R]
    (hL : LieAlgebra.derivedSeries R L 1 = ⊤) {Φ : LinearMap.BilinForm R L}
    (hinv : Φ.lieInvariant L) : Φ.IsSymm := by
  have hf := LinearMap.BilinForm.lieInvariant_flip hinv
  have h := LinearMap.BilinForm.eq_zero_of_isAlt_of_lieInvariant hL (ω := Φ - Φ.flip)
    (fun x ↦ by simp) fun x y z ↦ by
      simp only [LinearMap.sub_apply, hinv x y z, hf x y z]
      ring
  refine ⟨fun x y ↦ ?_⟩
  simpa [sub_eq_zero] using LinearMap.congr_fun₂ h x y

end Perfect

namespace LieAlgebra

/-- In a Lie algebra which is not abelian, two vectors of a basis do not commute. -/
theorem exists_lie_basis_ne_zero {R L ι : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (b : Basis ι R L) (h : ¬IsLieAbelian L) : ∃ i j, ⁅b i, b j⁆ ≠ 0 := by
  by_contra! hb
  refine h ⟨fun x y ↦ ?_⟩
  have had : (ad R L : L →ₗ[R] Module.End R L) = 0 :=
    b.ext fun i ↦ b.ext fun j ↦ by simpa using hb i j
  simpa using LinearMap.congr_fun (LinearMap.congr_fun had x) y

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- `B` is an **invariant inner product** on the real Lie algebra `L`: symmetric, positive
definite, and invariant, `B ⁅x, y⁆ z = -B y ⁅x, z⁆`. -/
structure IsInvariantInner (B : LinearMap.BilinForm ℝ L) : Prop where
  /-- `B` is symmetric. -/
  isSymm : B.IsSymm
  /-- `B` is positive definite. -/
  pos : ∀ x, x ≠ 0 → 0 < B x x
  /-- `B` is invariant: `B ⁅x, y⁆ z = -B y ⁅x, z⁆`. -/
  lieInvariant : B.lieInvariant L

variable (B : LinearMap.BilinForm ℝ L)

/-- The operator `S` with `B (S x) y = K(x, y)`, which represents the Killing form in the inner
product `B` (and is `0` if `B` is degenerate). -/
def killingOperator [FiniteDimensional ℝ L] : L →ₗ[ℝ] L :=
  (killingForm ℝ L).relOperator B

/-- **The constant `κ` of the Killing form relative to `B`**: minus the mean of the eigenvalues
of the operator `S` which represents the Killing form, `κ = -Tr S / dim L`.  When `K = -c B`
this is `c` (`IsInvariantInner.killingConstant_eq_of_killingForm_eq`), as it is on a simple Lie
algebra (`IsInvariantInner.killingForm_eq_neg_killingConstant_mul`). -/
def killingConstant [FiniteDimensional ℝ L] : ℝ :=
  -LinearMap.trace ℝ L (killingOperator B) / finrank ℝ L

/-- `κ` is minus the trace of the Killing form relative to `B`, divided by `dim L`. -/
theorem killingConstant_eq_relTrace [FiniteDimensional ℝ L] :
    killingConstant B = -(killingForm ℝ L).relTrace B / finrank ℝ L :=
  rfl

section Orthonormal

variable [FiniteDimensional ℝ L] {B} {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ L}
  (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
include hb

/-- **`κ` from an orthonormal basis**: `κ = -(∑ᵢ K(bᵢ, bᵢ)) / dim L` for a basis `(bᵢ)`
orthonormal for `B` (`LinearMap.BilinForm.relTrace_eq_sum_of_orthonormal`).  No invariance or
positivity of `B` is used. -/
theorem killingConstant_eq_sum :
    killingConstant B = -(∑ i, killingForm ℝ L (b i) (b i)) / finrank ℝ L := by
  rw [killingConstant_eq_relTrace, LinearMap.BilinForm.relTrace_eq_sum_of_orthonormal _ hb]

/-- **The sum of the Killing form over an orthonormal basis**: `∑ᵢ K(bᵢ, bᵢ) = -κ dim L` for a
basis `(bᵢ)` orthonormal for `B` (`killingConstant_eq_sum`). -/
theorem sum_killingForm_self_of_orthonormal :
    ∑ i, killingForm ℝ L (b i) (b i) = -(killingConstant B * finrank ℝ L) := by
  rw [killingConstant_eq_sum hb]
  rcases eq_or_ne (finrank ℝ L) 0 with h | h
  · have : Subsingleton L := finrank_zero_iff.1 h
    simp [Subsingleton.elim _ (0 : L)]
  · field_simp

end Orthonormal

namespace IsInvariantInner

variable {B} (hB : IsInvariantInner B)
include hB

theorem self_nonneg (x : L) : 0 ≤ B x x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (hB.pos x hx).le

theorem eq_zero_of_self_eq_zero {x : L} (h : B x x = 0) : x = 0 := by
  by_contra hx
  exact (hB.pos x hx).ne' h

theorem nondegenerate : B.Nondegenerate :=
  ⟨fun x hx ↦ hB.eq_zero_of_self_eq_zero (hx x), fun y hy ↦ hB.eq_zero_of_self_eq_zero (hy y)⟩

/-- `B ⁅x, y⁆ z = -B y ⁅x, z⁆`. -/
theorem apply_lie_left (x y z : L) : B ⁅x, y⁆ z = -B y ⁅x, z⁆ :=
  hB.lieInvariant x y z

/-- The Euclidean structure of `L` given by `B`, over the additive group of `L`.  It is used
locally, in the proofs of `exists_orthonormal` and `exists_eigenvector`. -/
abbrev core : InnerProductSpace.Core ℝ L where
  inner x y := B x y
  conj_inner_symm x y := by simp [hB.isSymm.eq]
  re_inner_nonneg x := hB.self_nonneg x
  add_left x y z := by simp
  smul_left x y r := by simp
  definite _ h := hB.eq_zero_of_self_eq_zero h

variable [FiniteDimensional ℝ L]

/-- The operator `S` represents the Killing form: `B (S x) y = K(x, y)`. -/
theorem killingOperator_apply_left (x y : L) : B (killingOperator B x) y = killingForm ℝ L x y :=
  (killingForm ℝ L).relOperator_left_apply hB.nondegenerate x y

/-- `L` has a `B`-orthonormal basis. -/
theorem exists_orthonormal :
    ∃ b : Basis (Fin (finrank ℝ L)) ℝ L, ∀ i j, B (b i) (b j) = if i = j then 1 else 0 := by
  let : InnerProductSpace.Core ℝ L := hB.core
  let : NormedAddCommGroup L := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ L := InnerProductSpace.ofCore hB.core.toCore
  refine ⟨(stdOrthonormalBasis ℝ L).toBasis, fun i j ↦ ?_⟩
  have h := (stdOrthonormalBasis ℝ L).orthonormal
  rw [orthonormal_iff_ite] at h
  exact h i j

/-- A `B`-symmetric operator of a nonzero `L` has an eigenvector. -/
theorem exists_eigenvector [Nontrivial L] (A : L →ₗ[ℝ] L) (hA : ∀ x y, B (A x) y = B x (A y)) :
    ∃ (c : ℝ) (v : L), v ≠ 0 ∧ A v = c • v := by
  let : InnerProductSpace.Core ℝ L := hB.core
  let : NormedAddCommGroup L := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ L := InnerProductSpace.ofCore hB.core.toCore
  have ha : A.IsSymmetric := hA
  let i : Fin (finrank ℝ L) := ⟨0, finrank_pos⟩
  have hv := ha.hasEigenvector_eigenvectorBasis rfl i
  exact ⟨_, _, hv.2, Module.End.mem_eigenspace_iff.1 hv.1⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ L}
  (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
include hb

omit [FiniteDimensional ℝ L] in
/-- **The Killing form is negative semidefinite**: `K(x, x) = -∑ⱼ B ⁅x, bⱼ⁆ ⁅x, bⱼ⁆` for a
`B`-orthonormal basis. -/
theorem killingForm_self_eq (x : L) :
    killingForm ℝ L x x = -∑ j, B ⁅x, b j⁆ ⁅x, b j⁆ := by
  rw [killingForm_apply_apply, LinearMap.BilinForm.trace_eq_sum_of_orthonormal hb,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [LinearMap.comp_apply, LieAlgebra.ad_apply]
  rw [hB.isSymm.eq, hB.apply_lie_left]

/-- `κ dim L = ∑ᵢⱼ B ⁅bᵢ, bⱼ⁆ ⁅bᵢ, bⱼ⁆` for a `B`-orthonormal basis. -/
theorem killingConstant_mul_finrank :
    killingConstant B * finrank ℝ L = ∑ i, ∑ j, B ⁅b i, b j⁆ ⁅b i, b j⁆ := by
  rw [← neg_neg (killingConstant B * _), ← sum_killingForm_self_of_orthonormal hb]
  simp only [hB.killingForm_self_eq hb, Finset.sum_neg_distrib, neg_neg]

omit hb

/-- `K(x, x) ≤ 0`. -/
theorem killingForm_self_nonpos (x : L) : killingForm ℝ L x x ≤ 0 := by
  obtain ⟨b, hb⟩ := hB.exists_orthonormal
  rw [hB.killingForm_self_eq hb, neg_nonpos]
  exact Finset.sum_nonneg fun _ _ ↦ hB.self_nonneg _

/-- **`κ` is the constant of the Killing form**: if `K(x, y) = -c B x y` for all `x, y` and
`L ≠ 0`, then `κ = c`. -/
theorem killingConstant_eq_of_killingForm_eq [Nontrivial L] {c : ℝ}
    (h : ∀ x y : L, killingForm ℝ L x y = -c * B x y) : killingConstant B = c := by
  obtain ⟨b, hb⟩ := hB.exists_orthonormal
  have hd : (finrank ℝ L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  rw [LieAlgebra.killingConstant_eq_sum hb]
  simp only [h, hb, ↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

/-- `κ ≥ 0`. -/
theorem killingConstant_nonneg : 0 ≤ killingConstant B := by
  rcases (finrank ℝ L).eq_zero_or_pos with hd | hd
  · simp [killingConstant, hd]
  obtain ⟨b, hb⟩ := hB.exists_orthonormal
  have hs : 0 ≤ ∑ i, ∑ j, B ⁅b i, b j⁆ ⁅b i, b j⁆ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hB.self_nonneg _
  rw [← hB.killingConstant_mul_finrank hb] at hs
  exact nonneg_of_mul_nonneg_left hs (by positivity)

/-- **`κ > 0`** if `L` is not abelian. -/
theorem killingConstant_pos (h : ¬IsLieAbelian L) : 0 < killingConstant B := by
  obtain ⟨b, hb⟩ := hB.exists_orthonormal
  obtain ⟨i, j, hij⟩ := exists_lie_basis_ne_zero b h
  have hd : 0 < finrank ℝ L := finrank_pos_iff_exists_ne_zero.2 ⟨b i, b.ne_zero i⟩
  have hs : 0 < ∑ i, ∑ j, B ⁅b i, b j⁆ ⁅b i, b j⁆ :=
    Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hB.self_nonneg _)
      ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun _ _ ↦ hB.self_nonneg _)
        ⟨j, Finset.mem_univ _, hB.pos _ hij⟩⟩
  rw [← hB.killingConstant_mul_finrank hb] at hs
  exact pos_of_mul_pos_left hs (by positivity)

/-! ### Invariant forms on a simple Lie algebra -/

/-- **Every invariant bilinear form on a simple real Lie algebra is a multiple of an invariant
inner product** ([WL] `lem:invariant-forms`).  An invariant form on a simple Lie algebra is
symmetric (`LinearMap.BilinForm.isSymm_of_lieInvariant`); for symmetric forms the proof follows
`YM.Gauge.invariant_scalar` of OpenAI's Lean Yang–Mills release (`YM/Gauge/Casimir.lean`,
Apache-2.0). -/
theorem exists_eq_mul_of_lieInvariant [IsSimple ℝ L] (B' : LinearMap.BilinForm ℝ L)
    (hinv : B'.lieInvariant L) : ∃ c : ℝ, ∀ x y : L, B' x y = c * B x y := by
  have hs := LinearMap.BilinForm.isSymm_of_lieInvariant (IsSimple.derivedSeries_one_eq_top ℝ L) hinv
  have := IsSimple.nontrivial ℝ L
  -- the operator `A` with `B (A x) y = B' x y`
  set A := B'.symmCompOfNondegenerate B hB.nondegenerate
  have hA (x y : L) : B (A x) y = B' x y :=
    LinearMap.BilinForm.symmCompOfNondegenerate_left_apply _ _ _ _
  have hsymm (x y : L) : B (A x) y = B x (A y) := by
    rw [hA, hB.isSymm.eq x, hA, hs.eq]
  -- `A` commutes with every `ad x`
  have hcomm (x y : L) : A ⁅x, y⁆ = ⁅x, A y⁆ := by
    refine sub_eq_zero.1 (hB.nondegenerate.1 _ fun z ↦ ?_)
    rw [map_sub, LinearMap.sub_apply, hA, hinv, ← hA, hB.apply_lie_left, sub_self]
  -- an eigenvalue of `A`; its eigenspace is an ideal, hence all of `L`
  obtain ⟨c, v, hv, hAv⟩ := hB.exists_eigenvector A hsymm
  let I : LieIdeal ℝ L :=
    { toSubmodule := Module.End.eigenspace A c
      lie_mem := fun {x y} hy ↦ by
        change y ∈ Module.End.eigenspace A c at hy
        change ⁅x, y⁆ ∈ Module.End.eigenspace A c
        rw [Module.End.mem_eigenspace_iff] at hy ⊢
        rw [hcomm, hy, lie_smul] }
  have hI : I = ⊤ := by
    refine (IsSimple.eq_bot_or_eq_top I).resolve_left fun h ↦ hv ?_
    have hmem : v ∈ I := Module.End.mem_eigenspace_iff.2 hAv
    rwa [h, LieSubmodule.mem_bot] at hmem
  refine ⟨c, fun x y ↦ ?_⟩
  have hx : A x = c • x := Module.End.mem_eigenspace_iff.1 (hI ▸ LieSubmodule.mem_top x : x ∈ I)
  rw [← hA, hx, LinearMap.map_smul₂, smul_eq_mul]

/-- **`K = -κ B` on a simple real Lie algebra** ([WL] `lem:invariant-forms`,
`eq:killing-constant`). -/
theorem killingForm_eq_neg_killingConstant_mul [IsSimple ℝ L] (x y : L) :
    killingForm ℝ L x y = -killingConstant B * B x y := by
  have := IsSimple.nontrivial ℝ L
  obtain ⟨c, hc⟩ :=
    hB.exists_eq_mul_of_lieInvariant (killingForm ℝ L) (LieModule.traceForm_lieInvariant ℝ L L)
  have hκ : killingConstant B = -c :=
    hB.killingConstant_eq_of_killingForm_eq fun x y ↦ by rw [hc, neg_neg]
  rw [hc, hκ, neg_neg]

/-- **`κ > 0` on a simple real Lie algebra.** -/
theorem killingConstant_pos_of_isSimple [IsSimple ℝ L] : 0 < killingConstant B :=
  hB.killingConstant_pos (IsSimple.non_abelian (R := ℝ))

end IsInvariantInner

end LieAlgebra
