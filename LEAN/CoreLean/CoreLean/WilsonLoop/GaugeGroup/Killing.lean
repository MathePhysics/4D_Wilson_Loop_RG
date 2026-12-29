module

public import CoreLean.LieAlgebra
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Lie.InvariantInner
public import CoreLean.WilsonLoop.GaugeGroup
public import CoreLean.WilsonLoop.GaugeGroup.LieSpace
public import CoreLean.WilsonLoop.GaugeGroup.Logarithm

/-!
# The Lie algebra `𝔤`, its Killing form, and the one-loop coefficient

[WL] `lem:invariant-forms` compares the Killing form `K(X, Y) = Tr(ad X ad Y)` of the Lie
algebra `Lie G ⊂ 𝔲(N)` of a simple group with the trace form: `K(X, Y) = κ tr(XY)`
(`eq:killing-constant`), with a number `κ > 0` which depends on `G` and on its realisation.  The
first coefficient of the `β`-function is `c = 11 κ / (48 π²)` ([WL] `eq:one-loop-coefficient`),
and the inverse square of the coupling decreases by `2 c ln L` per step of the renormalisation
group ([WL] `thm:coupling-flow`).

This file makes the space `𝔤 = i Lie G` of the Core (`CoreLean.GaugeGroup.LieSpace`) a real Lie
algebra, with the bracket `⁅A, B⁆ = i[A, B]` of `CoreLean.GaugeGroup.LieInput`, shows that its
scalar product is an invariant inner product, and specialises to it the general theory of
`CoreLean/WilsonLoop/ForMathlib/Algebra/Lie/InvariantInner.lean`.

## Main definitions

* `CoreLean.GaugeGroup.LieSpace.instLieRing`, `CoreLean.GaugeGroup.LieSpace.instLieAlgebra`:
  `𝔤` is a real Lie algebra with the bracket `⁅A, B⁆ = i(AB - BA)`.
* `CoreLean.GaugeGroup.killingConstant`: the number `κ` of [WL] `eq:killing-constant`, the
  constant `LieAlgebra.killingConstant` of the scalar product of `𝔤`.
* `CoreLean.GaugeGroup.oneLoopCoefficient`: `c = 11 κ / (48 π²)` for a compact group
  ([WL] `eq:one-loop-coefficient`).

## Main statements

* `CoreLean.GaugeGroup.LieSpace.isInvariantInner`: the scalar product of `𝔤` is an invariant
  inner product, `⟨⁅A, B⁆, C⟩ = -⟨B, ⁅A, C⁆⟩` (`LieSpace.inner_lie_left`).
* `CoreLean.GaugeGroup.IsSimple.lieAlgebra_isSimple`: `𝔤` is a simple real Lie algebra if the
  group is simple in the sense of `GaugeGroup.IsSimple`.
* `CoreLean.GaugeGroup.commutator_mem_span_of_mem_lieC`: the complex span of an ideal of `𝔤` is
  closed under the commutator with `𝔤^c`.
* `CoreLean.GaugeGroup.IsSimple.killingForm_eq_neg_killingConstant_mul_inner`:
  **`K(A, B) = -κ ⟨A, B⟩` on `𝔤`** for a simple group, which is [WL] `eq:killing-constant` (see
  the implementation notes), derived from `lem:invariant-forms`
  (`LieAlgebra.IsInvariantInner.exists_eq_mul_of_lieInvariant`).
* `CoreLean.GaugeGroup.killingConstant_pos`, `CoreLean.GaugeGroup.IsSimple.oneLoopCoefficient_pos`:
  `κ > 0` and `c > 0` for a group whose Lie algebra is not abelian.

## Implementation notes

* [WL] states `eq:killing-constant` on `Lie G`, a space of anti-Hermitian matrices, with the
  bracket `[X, Y]`.  The multiplication by `i` is an isomorphism of real Lie algebras from `𝔤`
  with the bracket `i[A, B]` onto `Lie G` (`[iA, iB] = i (i[A, B])`), which maps the trace form
  `tr(XY)` of `Lie G` to `-tr(AB) = -⟨A, B⟩` ([WL] Appendix, "The Lie algebra").  Hence
  `eq:killing-constant` reads `K(A, B) = -κ ⟨A, B⟩` on `𝔤`.
* `killingConstant` is defined for every group with `LieInput`, as minus the mean of the
  eigenvalues of the operator which represents the Killing form; on a simple group it is the
  number of `eq:killing-constant`.  The proof that every invariant form on a simple Lie algebra
  is a multiple of the scalar product (`lem:invariant-forms`) reduces to symmetric forms, since
  a simple Lie algebra is perfect, and then follows `YM.Gauge.invariant_scalar` of OpenAI's Lean
  Yang–Mills release (`YM/Gauge/Casimir.lean`, Apache-2.0), where the number is
  `YM.Gauge.casimir`; see `LieAlgebra.IsInvariantInner.exists_eq_mul_of_lieInvariant`.
* The scalar product of `𝔤` is `⟨A, B⟩ = Re tr A^* B = tr AB` with the normalised trace
  `tr = N⁻¹ Tr` (Core, `def:group`(ii)), as in [WL].
* The value `κ = 2N²` for `SU(N)` (the end of `lem:invariant-forms`) is
  `CoreLean.GaugeGroup.killingConstant_specialUnitary`, in
  `CoreLean/WilsonLoop/GaugeGroup/SpecialUnitary.lean`.

## References

* [WL] `lem:invariant-forms`, `eq:killing-constant`, `eq:one-loop-coefficient`; Appendix,
  "The Lie algebra".
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Matrix Complex

open scoped InnerProductSpace

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `tr(i[A, B] C) = -tr(B · i[A, C])`: the trace form is invariant under the bracket
`i[A, B]`. -/
theorem ntr_smul_commutator_mul (A B C : Mat) :
    ntr ((I • (A * B - B * A)) * C) = -ntr (B * (I • (A * C - C * A))) := by
  simp only [ntr, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, trace_smul, trace_sub,
    Matrix.mul_assoc, smul_eq_mul]
  rw [← Matrix.mul_assoc B C A, ← Matrix.trace_mul_comm A (B * C)]
  ring

namespace GaugeGroup

variable {G : GaugeGroup N} {hG : G.LieInput}

namespace LieSpace

/-! ### `𝔤` as a real Lie algebra -/

/-- The bracket `⁅A, B⁆ = i(AB - BA)` of `𝔤` (Core, `lem:lie-algebra`;
`CoreLean.GaugeGroup.LieInput`). -/
instance instBracket : Bracket (LieSpace hG) (LieSpace hG) where
  bracket A B := mk (I • (val A * val B - val B * val A))
    (hG.bracket_mem _ (val_mem A) _ (val_mem B))

/-- The bracket of `𝔤` is `⁅A, B⁆ = i(AB - BA)` as matrices. -/
@[simp]
theorem val_lie (A B : LieSpace hG) : val ⁅A, B⁆ = I • (val A * val B - val B * val A) :=
  rfl

/-- The real multiples in `𝔤` are the complex multiples of the matrices by real numbers. -/
theorem val_real_smul (r : ℝ) (A : LieSpace hG) : val (r • A) = (r : ℂ) • val A := by
  rw [map_smul, Complex.coe_smul]

/-- **`𝔤` is a Lie ring** with the bracket `⁅A, B⁆ = i(AB - BA)`. -/
instance instLieRing : LieRing (LieSpace hG) where
  add_lie A B C := by
    ext1
    simp only [val_lie, map_add]
    rw [← smul_add]
    congr 1
    noncomm_ring
  lie_add A B C := by
    ext1
    simp only [val_lie, map_add]
    rw [← smul_add]
    congr 1
    noncomm_ring
  lie_self A := by
    ext1
    simp
  leibniz_lie A B C := by
    ext1
    simp only [val_lie, map_add, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc]
    module

/-- **`𝔤` is a real Lie algebra** with the bracket `⁅A, B⁆ = i(AB - BA)`. -/
instance instLieAlgebra : LieAlgebra ℝ (LieSpace hG) where
  lie_smul r A B := by
    ext1
    simp only [val_lie, val_real_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    module

/-! ### The invariance of the scalar product -/

/-- The scalar product of `𝔤` is `⟨A, B⟩ = Re tr AB`: the elements of `𝔤` are Hermitian. -/
theorem inner_eq_re_ntr (A B : LieSpace hG) : ⟪A, B⟫_ℝ = (ntr (val A * val B)).re := by
  rw [inner_def, traceForm_apply, (val_mem A).1]

/-- **The scalar product of `𝔤` is invariant**: `⟨⁅A, B⁆, C⟩ = -⟨B, ⁅A, C⁆⟩`, the maps `ad A`
are antisymmetric. -/
theorem inner_lie_left (A B C : LieSpace hG) : ⟪⁅A, B⁆, C⟫_ℝ = -⟪B, ⁅A, C⁆⟫_ℝ := by
  rw [inner_eq_re_ntr, inner_eq_re_ntr, val_lie, val_lie, ntr_smul_commutator_mul,
    Complex.neg_re]

/-- `⟨A, ⁅B, C⁆⟩ = -⟨⁅B, A⁆, C⟩`. -/
theorem inner_lie_right (A B C : LieSpace hG) : ⟪A, ⁅B, C⁆⟫_ℝ = -⟪⁅B, A⁆, C⟫_ℝ := by
  rw [inner_lie_left, neg_neg]

/-- The scalar product of `𝔤` is an invariant bilinear form. -/
theorem lieInvariant_innerₗ :
    LinearMap.BilinForm.lieInvariant (LieSpace hG) (innerₗ (LieSpace hG)) :=
  inner_lie_left

/-- **The scalar product of `𝔤` is an invariant inner product.** -/
theorem isInvariantInner : LieAlgebra.IsInvariantInner (innerₗ (LieSpace hG)) where
  isSymm := ⟨fun A B ↦ real_inner_comm B A⟩
  pos A hA := by
    rw [innerₗ_apply_apply]
    exact real_inner_self_pos.2 hA
  lieInvariant := lieInvariant_innerₗ

/-- **The Killing form of `𝔤` is negative semidefinite.** -/
theorem killingForm_self_nonpos (A : LieSpace hG) : killingForm ℝ (LieSpace hG) A A ≤ 0 :=
  isInvariantInner.killingForm_self_nonpos A

end LieSpace

open LieSpace

/-! ### Simple groups -/

/-- **The complex span of an ideal of `𝔤` is an ideal for `𝔤^c`**: if a real subspace `J` of
`M_N(ℂ)` is closed under `B ↦ i[A, B]` for `A ∈ 𝔤` (as the ideals of `GaugeGroup.IsSimple` are),
then its complex span `J + iJ` is closed under the commutator with `𝔤^c = 𝔤 + i𝔤`
(Core, `def:group`(i)): `[A, B] = -i (i[A, B])`. -/
theorem commutator_mem_span_of_mem_lieC {J : Submodule ℝ Mat}
    (hJ : ∀ A ∈ G.lie, ∀ B ∈ J, I • (A * B - B * A) ∈ J) {X : Mat} (hX : X ∈ G.lieC) {Y : Mat}
    (hY : Y ∈ Submodule.span ℂ (J : Set Mat)) :
    X * Y - Y * X ∈ Submodule.span ℂ (J : Set Mat) := by
  have hA {A : Mat} (hA : A ∈ G.lie) {B : Mat} (hB : B ∈ J) :
      A * B - B * A ∈ Submodule.span ℂ (J : Set Mat) := by
    have h := Submodule.smul_mem _ (-I) (Submodule.subset_span (hJ A hA B hB))
    rwa [smul_smul, neg_mul, I_mul_I, neg_neg, one_smul] at h
  obtain ⟨A, hA', B, hB', rfl⟩ := hX
  induction hY using Submodule.span_induction with
  | mem Y hY =>
    have h := add_mem (hA hA' hY) (Submodule.smul_mem _ I (hA hB' hY))
    convert h using 1
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  | zero => simp
  | add Y Z _ _ hY hZ =>
    convert add_mem hY hZ using 1
    simp only [add_mul, mul_add]
    abel
  | smul c Y _ hY =>
    convert Submodule.smul_mem _ c hY using 1
    rw [mul_smul_comm, smul_mul_assoc, smul_sub]

variable (hG) in
/-- **The Lie algebra of a simple group is simple**: if `G` is simple in the sense of
`GaugeGroup.IsSimple`, then `𝔤` with the bracket `i[A, B]` is a simple real Lie algebra.  Its
ideals are the subspaces of matrices of `GaugeGroup.IsSimple`. -/
theorem IsSimple.lieAlgebra_isSimple (hsimple : G.IsSimple) :
    LieAlgebra.IsSimple ℝ (LieSpace hG) where
  non_abelian h := by
    obtain ⟨A, hA, B, hB, hAB⟩ := hsimple.1
    have h' := congrArg val (h.trivial (LieSpace.mk (hG := hG) A hA) (LieSpace.mk B hB))
    rw [val_lie, val_mk, val_mk, map_zero, smul_eq_zero] at h'
    exact hAB (h'.resolve_left I_ne_zero)
  eq_bot_or_eq_top J := by
    let J' : Submodule ℝ Mat := (J : Submodule ℝ (LieSpace hG)).map val
    have hsub : (J' : Set Mat) ⊆ G.lie := by
      rintro _ ⟨A, -, rfl⟩
      exact val_mem A
    have hlie : ∀ A ∈ G.lie, ∀ B ∈ J', I • (A * B - B * A) ∈ J' := by
      rintro A hA _ ⟨B, hB, rfl⟩
      exact ⟨⁅LieSpace.mk A hA, B⁆, J.lie_mem hB, by simp⟩
    rcases hsimple.2 J' hsub hlie with h | h
    · refine Or.inl ((LieSubmodule.eq_bot_iff J).2 fun A hA ↦ val_injective ?_)
      have : val A ∈ J' := ⟨A, hA, rfl⟩
      rwa [h, Submodule.mem_bot, ← map_zero (val (hG := hG))] at this
    · refine Or.inr (eq_top_iff.2 fun A _ ↦ ?_)
      obtain ⟨B, hB, hBA⟩ : val A ∈ J' := by
        rw [← SetLike.mem_coe, h]
        exact val_mem A
      rwa [← val_injective hBA]

/-! ### The number `κ` -/

variable (hG) in
/-- **The number `κ` of [WL] `eq:killing-constant`**: minus the mean of the eigenvalues of the
operator which represents the Killing form in the scalar product of `𝔤`
(`LieAlgebra.killingConstant`).  For a simple group the Killing form is `K(A, B) = -κ ⟨A, B⟩`
on `𝔤` (`IsSimple.killingForm_eq_neg_killingConstant_mul_inner`), that is `K(X, Y) = κ tr(XY)`
on `Lie G = i 𝔤`. -/
def killingConstant : ℝ :=
  LieAlgebra.killingConstant (innerₗ (LieSpace hG))

/-- **`κ` is the constant of the Killing form**: if `K(A, B) = -c ⟨A, B⟩` for all `A, B ∈ 𝔤`
(that is, `K(X, Y) = c tr(XY)` on `Lie G = i 𝔤`) and `𝔤 ≠ 0`, then `κ = c`. -/
theorem killingConstant_eq_of_killingForm_eq [Nontrivial (LieSpace hG)] {c : ℝ}
    (h : ∀ A B : LieSpace hG, killingForm ℝ (LieSpace hG) A B = -c * ⟪A, B⟫_ℝ) :
    killingConstant hG = c :=
  isInvariantInner.killingConstant_eq_of_killingForm_eq h

/-- `κ ≥ 0`. -/
theorem killingConstant_nonneg : 0 ≤ killingConstant hG :=
  isInvariantInner.killingConstant_nonneg

/-- **`κ > 0`** if `𝔤` is not abelian. -/
theorem killingConstant_pos (h : ¬IsLieAbelian (LieSpace hG)) : 0 < killingConstant hG :=
  isInvariantInner.killingConstant_pos h

variable (hG) in
/-- **[WL] `eq:killing-constant`**: for a simple group the Killing form of `𝔤` is
`K(A, B) = -κ ⟨A, B⟩`, that is `K(X, Y) = κ tr(XY)` on `Lie G = i 𝔤`.  It is derived from
[WL] `lem:invariant-forms` (`LieAlgebra.IsInvariantInner.exists_eq_mul_of_lieInvariant`). -/
theorem IsSimple.killingForm_eq_neg_killingConstant_mul_inner (hsimple : G.IsSimple)
    (A B : LieSpace hG) :
    killingForm ℝ (LieSpace hG) A B = -killingConstant hG * ⟪A, B⟫_ℝ :=
  have := hsimple.lieAlgebra_isSimple hG
  isInvariantInner.killingForm_eq_neg_killingConstant_mul A B

variable (hG) in
/-- **`κ > 0`** for a simple group ([WL] `eq:killing-constant`). -/
theorem IsSimple.killingConstant_pos (hsimple : G.IsSimple) : 0 < killingConstant hG :=
  GaugeGroup.killingConstant_pos (hsimple.lieAlgebra_isSimple hG).non_abelian

/-! ### The one-loop coefficient -/

/-- **The first coefficient of the `β`-function**, `c = 11 κ / (48 π²)`
([WL] `eq:one-loop-coefficient`), for a compact group, with the number `κ` of
[WL] `eq:killing-constant` (`killingConstant`).  At zero coupling the inverse square of the
coupling decreases by `2 c ln L` per step ([WL] `thm:coupling-flow`, `thm:one-loop-window`). -/
def oneLoopCoefficient (G : GaugeGroup N) [CompactSpace G.carrier] : ℝ :=
  11 * killingConstant G.lieInput_of_compactSpace / (48 * Real.pi ^ 2)

/-- `c = 11 κ / (48 π²)` for every proof `hG` of `LieInput` (they are all equal). -/
theorem oneLoopCoefficient_eq (G : GaugeGroup N) [CompactSpace G.carrier] (hG : G.LieInput) :
    G.oneLoopCoefficient = 11 * killingConstant hG / (48 * Real.pi ^ 2) :=
  rfl

/-- `c ≥ 0`. -/
theorem oneLoopCoefficient_nonneg (G : GaugeGroup N) [CompactSpace G.carrier] :
    0 ≤ G.oneLoopCoefficient := by
  have := killingConstant_nonneg (hG := G.lieInput_of_compactSpace)
  unfold oneLoopCoefficient
  positivity

/-- **`c > 0`** for a compact simple group. -/
theorem IsSimple.oneLoopCoefficient_pos [CompactSpace G.carrier] (hsimple : G.IsSimple) :
    0 < G.oneLoopCoefficient := by
  have := hsimple.killingConstant_pos G.lieInput_of_compactSpace
  unfold oneLoopCoefficient
  positivity

end GaugeGroup

end CoreLean
