module

public import CoreLean.ParamExpFace

@[expose] public section

/-! # The terms of the parameter expansion from the corner values

Two functions analytic on a polydisc of a radius `R > 1`, whose values at the corners `1_σ`, `σ ⊂ A`, correspond under
a bijection of the variables of `A` and `A'`, have the same term at `A` and `A'` (`term_eq_of_corners`); a function
whose corner values on `A` vanish has a vanishing term at `A` (`term_eq_zero_of_corners`). Both are `terms_unique`
on the variables of `A`, with `face_expansion` for the sums.
* `term_eq_of_corners`, `term_eq_zero_of_corners`. -/

noncomputable section

namespace CoreLean
namespace ParamExp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The corner values of `f` on the subsets of `A` are the sums of the terms at the subsets. -/
lemma corner_sum {ι : Type*} [DecidableEq ι] [Fintype ι] [CompleteSpace E] (l : List ι) (hl : l.Nodup) (hlu : ∀ i, i ∈ l) {R : ℝ}
    (hR : 1 < R) (f : (ι → ℂ) → E) (hf : ∀ p ∈ Poly (fun _ => R), AnalyticAt ℂ f p) (A : Finset ι)
    (σ : Finset {i // i ∈ A}) :
    f (restr (σ.map (Function.Embedding.subtype _)) fun _ => 1) =
      ∑ σ'' ∈ σ.powerset, term l (σ''.map (Function.Embedding.subtype _)) f 0 := by
  have hp : (σ.map (Function.Embedding.subtype _)).powerset =
      σ.powerset.map (Finset.mapEmbedding (Function.Embedding.subtype (· ∈ A))).toEmbedding := by
    ext t
    simp only [Finset.mem_powerset, Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
    constructor
    · intro h
      obtain ⟨u, hu, rfl⟩ := Finset.subset_map_iff.1 h
      exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact Finset.map_subset_map.2 hu
  rw [face_expansion l hl hlu hR f hf, hp, Finset.sum_map]
  rfl

lemma univ_map_subtype {ι : Type*} (A : Finset ι) :
    (Finset.univ : Finset {i // i ∈ A}).map (Function.Embedding.subtype _) = A := by
  rw [Finset.univ_eq_attach, Finset.attach_map_val]

/-- **Corresponding corner values give the same term.** -/
theorem term_eq_of_corners {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι'] [Fintype ι] [Fintype ι'] [CompleteSpace E] (l : List ι) (hl : l.Nodup)
    (hlu : ∀ i, i ∈ l) (l' : List ι') (hl' : l'.Nodup) (hlu' : ∀ i, i ∈ l') {R : ℝ} (hR : 1 < R)
    (f : (ι → ℂ) → E) (hf : ∀ p ∈ Poly (fun _ => R), AnalyticAt ℂ f p)
    (f' : (ι' → ℂ) → E) (hf' : ∀ p ∈ Poly (fun _ => R), AnalyticAt ℂ f' p)
    (A : Finset ι) (A' : Finset ι') (φ : {i // i ∈ A} ≃ {i // i ∈ A'})
    (hc : ∀ σ : Finset {i // i ∈ A},
      f' (restr ((σ.map φ.toEmbedding).map (Function.Embedding.subtype _)) fun _ => 1) =
        f (restr (σ.map (Function.Embedding.subtype _)) fun _ => 1)) :
    term l' A' f' 0 = term l A f 0 := by
  have key := terms_unique φ (fun σ => term l (σ.map (Function.Embedding.subtype _)) f 0)
    (fun σ => f (restr (σ.map (Function.Embedding.subtype _)) fun _ => 1))
    (fun σ => term l' (σ.map (Function.Embedding.subtype _)) f' 0)
    (fun σ => f' (restr (σ.map (Function.Embedding.subtype _)) fun _ => 1))
    (corner_sum l hl hlu hR f hf A) (corner_sum l' hl' hlu' hR f' hf' A') hc Finset.univ
  simp only [Finset.map_univ_equiv, univ_map_subtype] at key
  exact key

/-- **Vanishing corner values give a vanishing term.** -/
theorem term_eq_zero_of_corners {ι : Type*} [DecidableEq ι] [Fintype ι] [CompleteSpace E] (l : List ι) (hl : l.Nodup)
    (hlu : ∀ i, i ∈ l) {R : ℝ} (hR : 1 < R) (f : (ι → ℂ) → E) (hf : ∀ p ∈ Poly (fun _ => R), AnalyticAt ℂ f p)
    (A : Finset ι) (hc : ∀ σ ⊆ A, f (restr σ fun _ => 1) = 0) : term l A f 0 = 0 := by
  have key := terms_unique (Equiv.refl {i // i ∈ A})
    (fun σ => term l (σ.map (Function.Embedding.subtype _)) f 0)
    (fun σ => f (restr (σ.map (Function.Embedding.subtype _)) fun _ => 1))
    (fun _ => (0 : E)) (fun _ => (0 : E)) (corner_sum l hl hlu hR f hf A) (fun _ => by simp)
    (fun σ => (hc _ fun x hx => by obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx; exact y.2).symm) Finset.univ
  rw [univ_map_subtype] at key
  exact key.symm

end ParamExp
end CoreLean
