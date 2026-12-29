module

public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Finite products of measures: currying and exchanging coordinates

Two facts about the finite product measure `Measure.pi`, used for lattice gauge fields, whose
law is a product of Haar measures over the bonds.

* Currying `(ι × κ → α) ≃ᵐ (ι → κ → α)` identifies the product over `ι × κ` with the iterated
  product; the dependent version is the currying `(Σ i, κ i) → _` of `MeasurableEquiv.piCurry`.
* Let `V, W` be two independent random points of `∏ i, α i`, each with law `Measure.pi μ`.
  Exchanging their coordinates outside a set `s` of indices, that is mapping `(V, W)` to
  `(s.piecewise V W, s.piecewise W V)`, preserves the law of the pair.

In [WL] they serve the product `dU` of Haar measures over the bonds (`eq:lattice-measure`) and
the proof of reflection positivity (`lem:lattice-reflection-positivity`).

## Main results

* `MeasureTheory.measurePreserving_curry`, `MeasureTheory.measurePreserving_piCurry`.
* `MeasurableEquiv.coe_piCongrLeft_symm`: the missing `simp` lemma for the inverse of the
  reindexing `MeasurableEquiv.piCongrLeft`, so that `(measurePreserving_piCongrLeft μ e).symm`
  is the statement that `g ↦ g ∘ e` preserves the product measure.
* `Measurable.set_piecewise`, `measurable_set_piecewise`: the coordinatewise
  `Set.piecewise` of two measurable maps into a product is measurable.
* `MeasureTheory.measurePreserving_prodMk_piecewise`: exchanging the coordinates outside `s` of
  two independent points `V ∼ pi μ`, `W ∼ pi ν` gives independent points with laws
  `pi (s.piecewise μ ν)` and `pi (s.piecewise ν μ)`; for `μ = ν` the law of the pair is
  preserved (`MeasureTheory.measurePreserving_prodMk_piecewise_self`).

## Implementation notes

These are Mathlib candidates, for `Mathlib/MeasureTheory/Constructions/Pi.lean`
(`measurePreserving_curry`, `measurePreserving_piCurry`, `measurePreserving_prodMk_piecewise`),
`Mathlib/MeasureTheory/MeasurableSpace/Embedding.lean` (`coe_piCongrLeft_symm`)
and `Mathlib/MeasureTheory/MeasurableSpace/Constructions.lean` (`Measurable.set_piecewise`,
`measurable_set_piecewise`).
Mathlib has the infinite-product analogue of the currying, `Measure.infinitePi_map_piCurry_symm`,
for probability measures only.
-/

@[expose] public section

open Set Function

namespace MeasurableEquiv

/-- The inverse of the reindexing `MeasurableEquiv.piCongrLeft π f` is `g ↦ g ∘ f`. -/
@[simp]
theorem coe_piCongrLeft_symm {δ δ' : Type*} (π : δ' → Type*) [∀ a, MeasurableSpace (π a)]
    (f : δ ≃ δ') : ⇑(piCongrLeft π f).symm = fun g b ↦ g (f b) :=
  rfl

end MeasurableEquiv

namespace MeasureTheory

section Curry

/-- **Currying preserves the product measure.**  Currying identifies the product measure over
a product `ι × κ` of finite index types with the iterated product measure. -/
theorem measurePreserving_curry {ι κ α : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace α]
    (μ : ι → κ → Measure α) [∀ i k, SigmaFinite (μ i k)] :
    MeasurePreserving (MeasurableEquiv.curry ι κ α) (Measure.pi fun p : ι × κ ↦ μ p.1 p.2)
      (Measure.pi fun i ↦ Measure.pi fun k ↦ μ i k) := by
  refine MeasurePreserving.symm _
    ⟨(MeasurableEquiv.curry ι κ α).symm.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  have hpre : (MeasurableEquiv.curry ι κ α).symm ⁻¹' univ.pi s =
      univ.pi fun i ↦ univ.pi fun k ↦ s (i, k) := by
    ext V
    simp [MeasurableEquiv.coe_curry_symm, uncurry]
  rw [MeasurableEquiv.map_apply, hpre, Measure.pi_pi]
  simp only [Measure.pi_pi]
  exact (Fintype.prod_prod_type' fun i k ↦ μ i k (s (i, k))).symm

/-- **Currying preserves the product measure**, dependent version: `Sigma.curry` identifies the
product measure over `Σ i, κ i` with the iterated product measure. -/
theorem measurePreserving_piCurry {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] {X : ∀ i, κ i → Type*} [∀ i j, MeasurableSpace (X i j)]
    (μ : ∀ i j, Measure (X i j)) [∀ i j, SigmaFinite (μ i j)] :
    MeasurePreserving (MeasurableEquiv.piCurry X) (Measure.pi fun p : Σ i, κ i ↦ μ p.1 p.2)
      (Measure.pi fun i ↦ Measure.pi fun j ↦ μ i j) := by
  refine MeasurePreserving.symm _
    ⟨(MeasurableEquiv.piCurry X).symm.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  have hpre : (MeasurableEquiv.piCurry X).symm ⁻¹' univ.pi s =
      univ.pi fun i ↦ univ.pi fun j ↦ s ⟨i, j⟩ := by
    ext V
    simp [MeasurableEquiv.coe_piCurry_symm, Sigma.uncurry, Sigma.forall]
  rw [MeasurableEquiv.map_apply, hpre, Measure.pi_pi]
  simp only [Measure.pi_pi]
  exact (Fintype.prod_sigma fun p : Σ i, κ i ↦ μ p.1 p.2 (s p)).symm

end Curry

section Piecewise

variable {ι β : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)] [MeasurableSpace β]

/-- The coordinatewise `Set.piecewise` of two measurable maps into a product is measurable. -/
@[fun_prop]
theorem _root_.Measurable.set_piecewise {s : Set ι} [∀ i, Decidable (i ∈ s)]
    {f g : β → ∀ i, α i} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ s.piecewise (f x) (g x) := by
  refine Measurable.of_eval fun i ↦ ?_
  by_cases hi : i ∈ s
  · simp only [piecewise_eq_of_mem _ _ _ hi]
    fun_prop
  · simp only [piecewise_eq_of_notMem _ _ _ hi]
    fun_prop

/-- The coordinatewise `Set.piecewise` of two points of a product is measurable in the pair. -/
@[fun_prop]
theorem _root_.measurable_set_piecewise (s : Set ι) [∀ i, Decidable (i ∈ s)] :
    Measurable fun p : (∀ i, α i) × (∀ i, α i) ↦ s.piecewise p.1 p.2 :=
  measurable_fst.set_piecewise measurable_snd

/-- **Exchanging coordinates of independent points.**  Let `V, W` be independent points of a
finite product of σ-finite measure spaces, with laws `Measure.pi μ` and `Measure.pi ν`.  The map
`(V, W) ↦ (s.piecewise V W, s.piecewise W V)`, which exchanges their coordinates outside `s`,
sends the law of `(V, W)` to the product of `Measure.pi (s.piecewise μ ν)` and
`Measure.pi (s.piecewise ν μ)`. -/
theorem measurePreserving_prodMk_piecewise [Fintype ι] (s : Set ι) [∀ i, Decidable (i ∈ s)]
    (μ ν : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] :
    MeasurePreserving
      (fun p : (∀ i, α i) × (∀ i, α i) ↦ (s.piecewise p.1 p.2, s.piecewise p.2 p.1))
      ((Measure.pi μ).prod (Measure.pi ν))
      ((Measure.pi (s.piecewise μ ν)).prod (Measure.pi (s.piecewise ν μ))) := by
  have hσ : ∀ (μ ν : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] (i : ι),
      SigmaFinite (s.piecewise μ ν i) := fun μ ν _ _ i ↦ by
    by_cases hi : i ∈ s
    · rw [piecewise_eq_of_mem _ _ _ hi]; infer_instance
    · rw [piecewise_eq_of_notMem _ _ _ hi]; infer_instance
  have := hσ μ ν
  have := hσ ν μ
  have hm := measurable_set_piecewise (α := α) s
  have hm : Measurable fun p : (∀ i, α i) × (∀ i, α i) ↦
      (s.piecewise p.1 p.2, s.piecewise p.2 p.1) := hm.prodMk (hm.comp measurable_swap)
  have hS := Measure.FiniteSpanningSetsIn.pi fun i ↦ (s.piecewise μ ν i).toFiniteSpanningSetsIn
  have hT := Measure.FiniteSpanningSetsIn.pi fun i ↦ (s.piecewise ν μ i).toFiniteSpanningSetsIn
  refine ⟨hm, (Measure.FiniteSpanningSetsIn.ext ?_ (isPiSystem_pi.prod isPiSystem_pi)
    (hS.prod hT) ?_).symm⟩
  · exact (generateFrom_eq_prod generateFrom_pi generateFrom_pi hS.isCountablySpanning
      hT.isCountablySpanning).symm
  · rintro _ ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, rfl⟩
    have hpre : (fun p : (∀ i, α i) × (∀ i, α i) ↦ (s.piecewise p.1 p.2, s.piecewise p.2 p.1)) ⁻¹'
        (univ.pi A ×ˢ univ.pi B) = univ.pi (s.piecewise A B) ×ˢ univ.pi (s.piecewise B A) := by
      ext ⟨V, W⟩
      simp only [mem_preimage, mem_prod, mem_univ_pi, ← forall_and]
      refine forall_congr' fun i ↦ ?_
      by_cases hi : i ∈ s <;> simp [hi, and_comm]
    rw [Measure.map_apply hm ((MeasurableSet.univ_pi fun i ↦ hA i (mem_univ i)).prod
      (MeasurableSet.univ_pi fun i ↦ hB i (mem_univ i))), hpre,
      Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi,
      Measure.pi_pi, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ s
    · simp [hi]
    · simp [hi, mul_comm]

/-- **Exchanging coordinates of independent points**, identically distributed case: for two
independent points `V, W` with the same law `Measure.pi μ`, the map
`(V, W) ↦ (s.piecewise V W, s.piecewise W V)` preserves the law of the pair. -/
theorem measurePreserving_prodMk_piecewise_self [Fintype ι] (s : Set ι)
    [∀ i, Decidable (i ∈ s)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving
      (fun p : (∀ i, α i) × (∀ i, α i) ↦ (s.piecewise p.1 p.2, s.piecewise p.2 p.1))
      ((Measure.pi μ).prod (Measure.pi μ)) ((Measure.pi μ).prod (Measure.pi μ)) := by
  simpa only [piecewise_same] using measurePreserving_prodMk_piecewise s μ μ

end Piecewise

end MeasureTheory
