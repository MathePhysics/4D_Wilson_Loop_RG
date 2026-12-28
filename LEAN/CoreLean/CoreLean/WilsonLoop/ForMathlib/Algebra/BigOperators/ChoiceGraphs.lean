module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The graphs of the choice functions of a family of finite sets

For a finite set `s` and finite sets `C a` of choices, `a ∈ s`, a choice function `x ∈ s.pi C` has
the graph `{(x a, a) | a ∈ s}`, a finite set of pairs.  The graphs of the choice functions
(`Finset.choiceGraphs C s`) are the finite sets `t` of pairs whose second coordinates are the
elements of `s`, each once, and whose first coordinates are choices (`Finset.mem_choiceGraphs`).
Summing a product over them is expanding a product of sums (`Finset.sum_choiceGraphs_prod`); with
the weights `1 / #(C a)`, the choices add up to one (`Finset.sum_choiceGraphs_prod_div_card`).

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:groups-of-step`) lets a
marked polymer *carry* each link `(T, 𝒞)` and each vacuum occurrence, with equal weights of sum one
over the choices of the carrier; the links of a term with their carriers are such a graph.

A Mathlib candidate, next to `Finset.prod_sum` in `Mathlib/Algebra/BigOperators/Ring/Finset.lean`.

## Main definitions

* `Finset.choiceGraphs C s`: the graphs of the choice functions of `C` on `s`.

## Main statements

* `Finset.mem_choiceGraphs`: the graphs are the sets of pairs which project onto `s` injectively,
  with choices as first coordinates.
* `Finset.sum_choiceGraphs_prod`: `Σ_t Π_{p ∈ t} f p = Π_{a ∈ s} Σ_{c ∈ C a} f (c, a)`.
* `Finset.sum_choiceGraphs_prod_div_card`: `Σ_t Π_{p ∈ t} g(p.2) / #C(p.2) = Π_{a ∈ s} g a`.
-/

@[expose] public section

namespace Finset

variable {α γ : Type*} [DecidableEq α] [DecidableEq γ] {C : α → Finset γ} {s : Finset α}
  {t : Finset (γ × α)}

/-- **The graphs of the choice functions** of the finite sets `C a` on `s`: the sets
`{(x a, a) | a ∈ s}` for the functions `x` with `x a ∈ C a`. -/
def choiceGraphs (C : α → Finset γ) (s : Finset α) : Finset (Finset (γ × α)) :=
  (s.pi C).image fun x ↦ s.attach.image fun a ↦ (x a.1 a.2, a.1)

/-- **The graphs of the choice functions** are the finite sets of pairs whose second coordinates
are the elements of `s`, each once, and whose first coordinates are choices. -/
theorem mem_choiceGraphs :
    t ∈ s.choiceGraphs C ↔
      t.image Prod.snd = s ∧ (∀ p ∈ t, p.1 ∈ C p.2) ∧ Set.InjOn Prod.snd (t : Set (γ × α)) := by
  constructor
  · rintro h
    obtain ⟨x, hx, rfl⟩ := mem_image.1 h
    refine ⟨?_, ?_, ?_⟩
    · rw [image_image]
      exact (image_congr fun _ _ ↦ rfl).trans (attach_image_val)
    · intro p hp
      obtain ⟨a, -, rfl⟩ := mem_image.1 hp
      exact mem_pi.1 hx a.1 a.2
    · intro p hp q hq e
      obtain ⟨a, -, rfl⟩ := mem_image.1 (mem_coe.1 hp)
      obtain ⟨b, -, rfl⟩ := mem_image.1 (mem_coe.1 hq)
      obtain rfl : a = b := Subtype.ext e
      rfl
  · rintro ⟨hs, hC, hinj⟩
    have hex : ∀ a ∈ s, ∃ p ∈ t, p.2 = a := fun a ha ↦ mem_image.1 (hs ▸ ha)
    choose y hy hya using hex
    refine mem_image.2 ⟨fun a ha ↦ (y a ha).1, mem_pi.2 fun a ha ↦ ?_, ?_⟩
    · simpa only [hya a ha] using hC _ (hy a ha)
    ext p
    simp only [mem_image, mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨a, ha, rfl⟩
      convert hy a ha
      exact (hya a ha).symm
    · intro hp
      have ha : p.2 ∈ s := hs ▸ mem_image_of_mem _ hp
      refine ⟨p.2, ha, ?_⟩
      have : y p.2 ha = p := hinj (hy _ ha) hp (hya _ ha)
      rw [this]

/-- The second coordinate of a pair of a graph of a choice function is an element of `s`. -/
theorem snd_mem_of_mem_choiceGraphs (ht : t ∈ s.choiceGraphs C) {p : γ × α} (hp : p ∈ t) :
    p.2 ∈ s :=
  (mem_choiceGraphs.1 ht).1 ▸ mem_image_of_mem _ hp

/-- The first coordinate of a pair of a graph of a choice function is a choice. -/
theorem fst_mem_of_mem_choiceGraphs (ht : t ∈ s.choiceGraphs C) {p : γ × α} (hp : p ∈ t) :
    p.1 ∈ C p.2 :=
  (mem_choiceGraphs.1 ht).2.1 p hp

/-- **Expanding a product of sums over the graphs of the choice functions**:
`Σ_t Π_{p ∈ t} f p = Π_{a ∈ s} Σ_{c ∈ C a} f (c, a)`, the sum over the graphs `t` of the choice
functions of `C` on `s`. -/
theorem sum_choiceGraphs_prod {R : Type*} [CommSemiring R] (f : γ × α → R) :
    ∑ t ∈ s.choiceGraphs C, ∏ p ∈ t, f p = ∏ a ∈ s, ∑ c ∈ C a, f (c, a) := by
  rw [prod_sum, choiceGraphs, sum_image]
  · refine sum_congr rfl fun x _ ↦ prod_image fun a _ b _ e ↦ Subtype.ext (congrArg Prod.snd e)
  · intro x _ y _ e
    funext a ha
    have h : (x a ha, a) ∈ s.attach.image fun a ↦ (y a.1 a.2, a.1) := by
      have := mem_image_of_mem (fun a ↦ (x a.1 a.2, a.1)) (mem_attach _ ⟨a, ha⟩)
      simp only at e
      rwa [e] at this
    obtain ⟨⟨b, hb⟩, -, e'⟩ := mem_image.1 h
    obtain ⟨e₁, rfl⟩ := Prod.mk.inj e'
    exact e₁.symm

/-- **Choices with equal weights of sum one**: if every `C a` is nonempty,
`Σ_t Π_{p ∈ t} g(p.2) / #C(p.2) = Π_{a ∈ s} g a`, the sum over the graphs `t` of the choice
functions of `C` on `s`. -/
theorem sum_choiceGraphs_prod_div_card {K : Type*} [Semifield K] [CharZero K] (g : α → K)
    (hC : ∀ a ∈ s, (C a).Nonempty) :
    ∑ t ∈ s.choiceGraphs C, ∏ p ∈ t, g p.2 / #(C p.2) = ∏ a ∈ s, g a := by
  rw [sum_choiceGraphs_prod fun p ↦ g p.2 / #(C p.2)]
  refine prod_congr rfl fun a ha ↦ ?_
  simp only
  rw [sum_const, nsmul_eq_mul, mul_div_cancel₀]
  exact Nat.cast_ne_zero.2 (hC a ha).card_pos.ne'

end Finset
