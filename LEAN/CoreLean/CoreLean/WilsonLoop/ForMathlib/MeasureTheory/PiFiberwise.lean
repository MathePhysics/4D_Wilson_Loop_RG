module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-!
# Products over the fibres of a map

For a map `c : ι → κ` of a finite type into a finite set `s` the functions on `ι` are the families, over `s`, of the functions on the fibres of `c`
(`MeasurableEquiv.piFiberwise`), and the product of measures on `ι` is the product over `s` of the products on the fibres
(`MeasureTheory.measurePreserving_piFiberwise`).
-/

open MeasureTheory Set

namespace MeasurableEquiv

variable {ι κ : Type*} {c : ι → κ} {s : Finset κ} (h : ∀ i, c i ∈ s) (α : ι → Type*) [∀ i, MeasurableSpace (α i)]

/-- **The functions on `ι` as families of functions on the fibres of `c : ι → κ`**, over a finite set `s` which contains the values of `c`. -/
def piFiberwise : (∀ i, α i) ≃ᵐ ∀ k : s, ∀ i : {i // c i = k}, α i where
  toFun f _ i := f i
  invFun g i := g ⟨c i, h i⟩ ⟨i, rfl⟩
  left_inv _ := rfl
  right_inv g := funext fun k => funext fun i => match k, i with
    | ⟨_, _⟩, ⟨_, rfl⟩ => rfl
  measurable_toFun := Measurable.of_eval fun _ => Measurable.of_eval fun i => measurable_pi_apply (i : ι)
  measurable_invFun := Measurable.of_eval fun i =>
    (measurable_pi_apply (X := fun j : {j // c j = c i} => α j) ⟨i, rfl⟩).comp
      (measurable_pi_apply (X := fun k : s => ∀ j : {j // c j = k}, α j) ⟨c i, h i⟩)

@[simp] theorem piFiberwise_apply (f : ∀ i, α i) (k : s) (i : {i // c i = k}) : piFiberwise h α f k i = f i := rfl

@[simp] theorem piFiberwise_symm_apply (g : ∀ k : s, ∀ i : {i // c i = k}, α i) (i : ι) :
    (piFiberwise h α).symm g i = g ⟨c i, h i⟩ ⟨i, rfl⟩ := rfl

end MeasurableEquiv

namespace MeasureTheory

variable {ι κ : Type*} [Fintype ι] [DecidableEq κ] {c : ι → κ} {s : Finset κ} (h : ∀ i, c i ∈ s) {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]

/-- **The product of measures is the product over `s` of the products over the fibres of `c : ι → κ`.** -/
theorem measurePreserving_piFiberwise : MeasurePreserving (MeasurableEquiv.piFiberwise h α) (Measure.pi μ)
    (Measure.pi fun k : s => Measure.pi fun i : {i // c i = k} => μ i) := by
  refine MeasurePreserving.symm (MeasurableEquiv.piFiberwise h α).symm ⟨(MeasurableEquiv.piFiberwise h α).symm.measurable, ?_⟩
  refine (Measure.pi_eq fun t _ => ?_).symm
  rw [MeasurableEquiv.map_apply]
  have h1 : (MeasurableEquiv.piFiberwise h α).symm ⁻¹' univ.pi t = univ.pi fun k : s => univ.pi fun i : {i // c i = k} => t i := by
    ext g
    simp only [mem_preimage, mem_univ_pi, MeasurableEquiv.piFiberwise_symm_apply]
    exact ⟨fun h2 k i => match k, i with
      | ⟨_, _⟩, ⟨i, rfl⟩ => h2 i, fun h2 i => h2 ⟨c i, h i⟩ ⟨i, rfl⟩⟩
  rw [h1, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := s) (g := c) (fun i _ => h i), ← Finset.prod_coe_sort s]
  exact Finset.prod_congr rfl fun k _ => (Finset.prod_subtype (Finset.univ.filter fun i => c i = k) (fun i => by simp) fun i => μ i (t i)).symm

/-- A measure preserving equivalence preserves the measures with a density. -/
theorem MeasurePreserving.withDensity_comp {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {a : Measure A} {b : Measure B} {e : A ≃ᵐ B}
    (h : MeasurePreserving e a b) (g : B → ENNReal) : MeasurePreserving e (a.withDensity fun x => g (e x)) (b.withDensity g) := by
  refine ⟨e.measurable, Measure.ext fun s hs => ?_⟩
  rw [e.map_apply, withDensity_apply _ (e.measurable hs), withDensity_apply _ hs]
  exact h.setLIntegral_comp_preimage_emb e.measurableEmbedding g s

/-- The middle factor of a product of three in front. -/
def _root_.MeasurableEquiv.prodLeftComm' (A B D : Type*) [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace D] : A × B × D ≃ᵐ B × A × D where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := (measurable_fst.comp measurable_snd).prodMk (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  measurable_invFun := (measurable_fst.comp measurable_snd).prodMk (measurable_fst.prodMk (measurable_snd.comp measurable_snd))

theorem measurePreserving_prodLeftComm' {A B D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace D] (a : Measure A) (b : Measure B)
    (d : Measure D) [SFinite a] [SFinite b] [SFinite d] :
    MeasurePreserving (MeasurableEquiv.prodLeftComm' A B D) (a.prod (b.prod d)) (b.prod (a.prod d)) := by
  have h1 := (measurePreserving_prodAssoc a b d).symm
  have h2 : MeasurePreserving (Prod.map Prod.swap id) ((a.prod b).prod d) ((b.prod a).prod d) :=
    Measure.measurePreserving_swap.prod (MeasurePreserving.id d)
  exact (measurePreserving_prodAssoc b a d).comp (h2.comp h1)

end MeasureTheory

end
