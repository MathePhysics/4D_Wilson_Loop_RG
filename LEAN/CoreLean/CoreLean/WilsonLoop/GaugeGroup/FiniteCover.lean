module

public import CoreLean.WilsonLoop.GaugeGroup
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Haar
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.CompactIntertwiner
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.RegularKernel
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Star.Unitary
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.UrysohnsLemma

/-!
# Faithful unitary realisations of finite covers

## Main statements

* `ContinuousMonoidHom.exists_unitary_apply_ne_one`: the point separation part of
  Peter–Weyl.
* `CoreLean.GaugeGroup.exists_injective_unitary_of_finite_ker`: a compact Hausdorff group
  mapping continuously to a gauge group with finite kernel has a faithful unitary representation.
* `CoreLean.GaugeGroup.exists_continuousMulEquiv_of_injective_unitary`: realise the group as a
  gauge group using the image of such a representation.

## Implementation notes

For point separation at `x ≠ 1`, choose a continuous function `f` separating the points
and use the kernel `k(a, b) = f(a * b⁻¹)`. Right translation by `x` moves a row of `k`,
so it acts nontrivially on the range of the compact intertwiner `T` defined by `k`.
A nonzero eigenvalue of `T† ∘L T` supplies a finite-dimensional unitary representation
detecting `x`. This uses only integrals in one variable, even for groups without a
countable base.

For the cover in [FV] `sec:flux`, form the direct sum of the given matrix representation
downstairs, pulled back to the cover, and one representation detecting each nonidentity element
of the kernel. This yields the faithful representation required in [FV] `lem:fill`.
-/

@[expose] public section

open Matrix

/-- A block diagonal matrix is unitary exactly when all its blocks are unitary.
Used for direct sums in [FV] `lem:fill`. -/
theorem Matrix.blockDiagonal'_mem_unitary_iff {ι R : Type*} [Fintype ι] [DecidableEq ι]
    {n : ι → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [Semiring R] [StarRing R]
    (A : ∀ i, Matrix (n i) (n i) R) :
    blockDiagonal' A ∈ unitary _ ↔ ∀ i, A i ∈ unitary _ := by
  simp only [Unitary.mem_iff, star_eq_conjTranspose, blockDiagonal'_conjTranspose,
    ← blockDiagonal'_mul, ← blockDiagonal'_one, blockDiagonal'_inj, funext_iff, Pi.one_apply,
    forall_and]

namespace ContinuousMonoidHom

/-- A finite family of continuous unitary matrix representations admits a single
representation with kernel the intersection of the kernels ([FV] `lem:fill`). -/
theorem exists_unitary_eq_one_iff {E ι : Type*} [Monoid E] [TopologicalSpace E]
    [Finite ι] {n : ι → ℕ} (ρ : ∀ i, E →ₜ* unitaryGroup (Fin (n i)) ℂ) :
    ∃ d, ∃ σ : E →ₜ* unitaryGroup (Fin d) ℂ, ∀ x, σ x = 1 ↔ ∀ i, ρ i x = 1 := by
  classical
  let := Fintype.ofFinite ι
  let e := Fintype.equivFin (Σ i, Fin (n i))
  let A (x : E) (i : ι) := (ρ i x).val
  let B (x : E) := reindexRingEquiv ℂ e (blockDiagonal' (A x))
  have hB (x : E) : B x ∈ unitary _ := by
    apply (submatrix_equiv_mem_unitary (e₁ := e.symm) (e₂ := e.symm)).mpr
    exact (blockDiagonal'_mem_unitary_iff _).mpr fun i ↦ (ρ i x).property
  have hc : Continuous A := continuous_pi fun i ↦ continuous_subtype_val.comp (ρ i).continuous
  let σ : E →ₜ* unitaryGroup (Fin (Fintype.card (Σ i, Fin (n i)))) ℂ :=
    { toFun := fun x ↦ ⟨B x, hB x⟩
      map_one' := by
        apply Subtype.ext
        have ha : A 1 = 1 := funext fun i ↦ congrArg Subtype.val (map_one (ρ i))
        change B 1 = 1
        simp only [B, ha, blockDiagonal'_one, map_one]
      map_mul' := by
        intro x y
        apply Subtype.ext
        have ha : A (x * y) = fun i ↦ A x i * A y i :=
          funext fun i ↦ congrArg Subtype.val (map_mul (ρ i) x y)
        change B (x * y) = B x * B y
        simp only [B, ha, blockDiagonal'_mul, map_mul]
      continuous_toFun := (hc.matrix_blockDiagonal'.matrix_reindex e e).subtype_mk _ }
  refine ⟨_, σ, fun x ↦ ?_⟩
  rw [← map_one σ]
  change (⟨B x, hB x⟩ : unitary _) = ⟨B 1, hB 1⟩ ↔ _
  rw [Subtype.mk.injEq, show B x = B 1 ↔ A x = A 1 from
    (reindexRingEquiv ℂ e).injective.eq_iff.trans blockDiagonal'_inj, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [← map_one (ρ i)]
  exact Subtype.ext_iff.symm

open MeasureTheory Representation in
/-- **Peter–Weyl, point separation** ([FV] `lem:fill`). Continuous finite-dimensional
unitary representations of a compact Hausdorff group separate each nonidentity element
from the identity. See Folland, *A Course in Abstract Harmonic Analysis*, Chapter 5. -/
theorem exists_unitary_apply_ne_one {E : Type*} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] {x : E} (hx : x ≠ 1) :
    ∃ n, ∃ ρ : E →ₜ* unitaryGroup (Fin n) ℂ, ρ x ≠ 1 := by
  let := borel E
  have : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.haar
  obtain ⟨f, hf, hf', -⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_singleton isClosed_singleton (Set.disjoint_singleton.mpr hx)
  let k : C(E × E, ℂ) := ⟨fun p ↦ f (p.1 * p.2⁻¹), by fun_prop⟩
  have hk : ∀ g a b, k (a * g, b * g) = k (a, b) := by
    simp [k, mul_assoc]
  have hne : k (1 * x, 1) ≠ k (1, 1) := by
    have hx₀ : f x = 0 := hf (Set.mem_singleton x)
    have h₁ : f 1 = 1 := hf' (Set.mem_singleton 1)
    simp [k, hx₀, h₁]
  have hu := isUnitary_rightRegularL2 μ
  obtain ⟨P, hP, hxP⟩ :=
    (isIntertwiningMap_kernelOperator μ k hk).exists_finiteDimensional_subrepresentation hu hu
      (isCompactOperator_kernelOperator μ k) (exists_rightRegularL2_kernelOperator_ne μ k hne)
  have hc := (isContinuous_rightRegularL2 μ).subrepresentation P
  exact ⟨_, (hu.subrepresentation P).toUnitaryGroup hc, fun h ↦ hxP
    (((hu.subrepresentation P).toUnitaryGroup_eq_one_iff hc x).mp h)⟩

end ContinuousMonoidHom

namespace CoreLean.GaugeGroup

variable {E : Type*} [Group E] [TopologicalSpace E] [CompactSpace E]

/-- A continuous homomorphism into a gauge group with finite kernel can be made faithful
by adjoining a finite family of representations ([FV] `sec:flux`, `lem:fill`). -/
theorem exists_injective_unitary_of_finite_ker [IsTopologicalGroup E] [T2Space E]
    {N : ℕ} {G : GaugeGroup N} (p : E →* G.carrier) (hp : Continuous p) [Finite p.ker] :
    ∃ n, ∃ ρ : E →ₜ* unitaryGroup (Fin n) ℂ, Function.Injective ρ := by
  let K := {x : p.ker // x.val ≠ 1}
  let P : Option K → E → Prop
    | none, x => p x = 1
    | some k, x => x ≠ k.val.val
  have h (i : Option K) : ∃ n, ∃ ρ : E →ₜ* unitaryGroup (Fin n) ℂ, ∀ x, ρ x = 1 → P i x := by
    cases i with
    | none =>
      let ρ : E →ₜ* unitaryGroup (Fin N) ℂ :=
        { toFun := fun x ↦ ⟨(p x).val.val, G.unitary _ (p x).property⟩
          map_one' := Subtype.ext (congrArg (fun y : G.carrier ↦ y.val.val) (map_one p))
          map_mul' := fun x y ↦ Subtype.ext
            (congrArg (fun z : G.carrier ↦ z.val.val) (map_mul p x y))
          continuous_toFun :=
            (Units.continuous_val.comp (continuous_subtype_val.comp hp)).subtype_mk _ }
      exact ⟨N, ρ, fun _ hx ↦ Subtype.ext (Units.ext (congrArg Subtype.val hx))⟩
    | some k =>
      obtain ⟨n, ρ, hρ⟩ := ContinuousMonoidHom.exists_unitary_apply_ne_one k.property
      exact ⟨n, ρ, fun _ hx he ↦ hρ (he ▸ hx)⟩
  choose n ρ hρ using h
  obtain ⟨d, σ, hσ⟩ := ContinuousMonoidHom.exists_unitary_eq_one_iff ρ
  refine ⟨d, σ, (injective_iff_map_eq_one σ).mpr fun x hx ↦ ?_⟩
  have hall (i) := hρ i x ((hσ x).mp hx i)
  by_contra hne
  exact hall (some ⟨⟨x, hall none⟩, hne⟩) rfl

/-- A compact group with a faithful continuous unitary representation is topologically
isomorphic to a gauge group ([FV] `lem:fill`). -/
theorem exists_continuousMulEquiv_of_injective_unitary {n : ℕ}
    (ρ : E →ₜ* unitaryGroup (Fin n) ℂ) (hρ : Function.Injective ρ) :
    ∃ H : GaugeGroup n, Nonempty (E ≃ₜ* H.carrier) := by
  let f := Unitary.toUnits.comp ρ.toMonoidHom
  have hf : Function.Injective f := Unitary.toUnits_injective.comp hρ
  let H : GaugeGroup n := {
    carrier := f.range
    unitary := by
      rintro _ ⟨x, rfl⟩
      exact (ρ x).property }
  let e : E ≃* H.carrier := MonoidHom.ofInjective hf
  have hc : Continuous e.toEquiv :=
    (Unitary.continuous_toUnits.comp ρ.continuous).subtype_mk _
  exact ⟨H, ⟨⟨e, hc, hc.homeoOfEquivCompactToT2.symm.continuous⟩⟩⟩

end CoreLean.GaugeGroup
