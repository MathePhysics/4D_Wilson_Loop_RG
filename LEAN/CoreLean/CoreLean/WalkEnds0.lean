module

public import CoreLean.WalkFamilies

@[expose] public section

/-! # Lists of cubes of composed walks

The first and the last cube of a walk whose list of cubes is an append or a flattening of the lists of other walks,
and the value of a product `𝓣_{k₁}⋯𝓣_{kₙ}` at two arguments at which its last factor agrees; for the ends of the walks
of the products and series of families of walk terms (`prop:parameter-field`(i)).
* `foldr_apply_eq_of_last`, `getLast_flatten_map`, `head_flatten_map`, `rw_first_app`, `rw_last_app`,
  `rw_first_flatten`, `factor_right`, `LieValued`, `LieValued.comp`, `LieValued.sum`, `lie_foldr`, `foldr_head_eq`. -/

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-- A product `𝓣_{k₁}⋯𝓣_{kₙ}` takes the same value at two arguments at which its last factor does. -/
lemma foldr_apply_eq_of_last {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (Θ : ι → E →L[ℂ] E)
    (l : List ι) (hl : l ≠ []) {f f' : E} (h : Θ (l.getLast hl) f = Θ (l.getLast hl) f') :
    l.foldr (fun k T => (Θ k).comp T) (ContinuousLinearMap.id ℂ E) f =
      l.foldr (fun k T => (Θ k).comp T) (ContinuousLinearMap.id ℂ E) f' := by
  induction l with
  | nil => exact absurd rfl hl
  | cons k l ih =>
    rcases l with _ | ⟨k', l'⟩
    · simpa using h
    · exact congrArg (Θ k)
        (ih (List.cons_ne_nil _ _) (by simpa only [List.getLast_cons (List.cons_ne_nil k' l')] using h))

/-- The last entry of a flattened list of nonempty lists. -/
lemma getLast_flatten_map {α β : Type*} (g : α → List β) (hg : ∀ a, g a ≠ []) (l : List α) (hl : l ≠ [])
    (h : (l.map g).flatten ≠ []) : (l.map g).flatten.getLast h = (g (l.getLast hl)).getLast (hg _) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    rcases l with _ | ⟨a', l'⟩
    · simp
    · have hne : ((a' :: l').map g).flatten ≠ [] := by simp [hg a']
      simp only [List.map_cons, List.flatten_cons] at h ⊢
      rw [List.getLast_append_of_ne_nil _ (by simpa using hne)]
      have := ih (List.cons_ne_nil _ _) (by simpa using hne)
      simp only [List.map_cons, List.flatten_cons] at this
      rw [this, List.getLast_cons (List.cons_ne_nil a' l')]

/-- The first cube of a walk whose cubes begin with those of another. -/
lemma rw_first_app {ω a : RWalk hD RW} {l : List (Cube S hM hR × ℕ)} (h : ω.cubes = a.cubes ++ l) :
    ω.first = a.first := by
  unfold RWalk.first
  simp only [h]
  exact List.head_append_of_ne_nil a.ne

/-- The last cube of a walk whose cubes end with those of another. -/
lemma rw_last_app {ω a : RWalk hD RW} {l : List (Cube S hM hR × ℕ)} (h : ω.cubes = l ++ a.cubes) :
    ω.last = a.last := by
  unfold RWalk.last
  simp only [h]
  exact List.getLast_append_of_ne_nil _ a.ne

/-- The first entry of a flattened list of nonempty lists. -/
lemma head_flatten_map {α β : Type*} (g : α → List β) (hg : ∀ a, g a ≠ []) (l : List α) (hl : l ≠ [])
    (h : (l.map g).flatten ≠ []) : (l.map g).flatten.head h = (g (l.head hl)).head (hg _) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a l => simp only [List.map_cons, List.flatten_cons, List.head_cons]; exact List.head_append_of_ne_nil _

/-- The first cube of a composed chain `𝓡_{ι₁}⋯𝓡_{ιₙ}` is that of its first factor. -/
lemma rw_first_flatten {I : Type*} {ω : I → RWalk hD RW} {ω' : RWalk hD RW} (l : List I) (hl : l ≠ [])
    (h : ω'.cubes = (l.map fun ι => (ω ι).cubes).flatten) : ω'.first = (ω (l.head hl)).first := by
  unfold RWalk.first
  simp only [h]
  exact head_flatten_map (fun ι => (ω ι).cubes) (fun ι => (ω ι).ne) l hl _

/-- **Products keep a factorization of the right factors**: if `W_q = W'_q ∘ A`, then `L_q W_q = (L_q W'_q) ∘ A`. -/
lemma factor_right {Q Ω E₁ F₁ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup F₁]
    [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℂ E₀] (A : Ω → E₀ →L[ℂ] E₁) (L : Q → Ω → F₁ →L[ℂ] F₂) (Wq : Q → Ω → E₀ →L[ℂ] F₁)
    (W' : Q → Ω → E₁ →L[ℂ] F₁) (h : ∀ q Φ, Wq q Φ = (W' q Φ).comp (A Φ)) :
    ∃ K' : Q → Ω → E₁ →L[ℂ] F₂, ∀ q Φ, (L q Φ).comp (Wq q Φ) = (K' q Φ).comp (A Φ) :=
  ⟨fun q Φ => (L q Φ).comp (W' q Φ), fun q Φ => by rw [h]; rfl⟩

/-- **The values of the terms lie in `𝔤^c`** (F593): at every quadruple and every argument, the `1`-form `K_ι f` takes
values in `𝔤^c`. -/
def LieValued (G : GaugeGroup N) {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K : I → Quad S N → E →L[ℂ] Form1 N (SequenceAverages.N0 S)) : Prop :=
  ∀ ι Φ f μ x, K ι Φ f μ x ∈ G.lieC

/-- **Products**: the values of `K_ιK'_{ι'}` are values of `K_ι`. -/
lemma LieValued.comp (G : GaugeGroup N) {I J E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] {K : I → Quad S N → E →L[ℂ] Form1 N (SequenceAverages.N0 S)}
    (hK : LieValued G K) (π : J → I) (K' : J → Quad S N → E' →L[ℂ] E) :
    LieValued G (fun j Φ => (K (π j) Φ).comp (K' j Φ)) :=
  fun j Φ f μ x => hK (π j) Φ (K' j Φ f) μ x

/-- **Unions.** -/
lemma LieValued.sum (G : GaugeGroup N) {I J E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K₁ : I → Quad S N → E →L[ℂ] Form1 N (SequenceAverages.N0 S)}
    {K₂ : J → Quad S N → E →L[ℂ] Form1 N (SequenceAverages.N0 S)} (h₁ : LieValued G K₁) (h₂ : LieValued G K₂) :
    LieValued G (Sum.elim K₁ K₂) := by
  rintro (ι | ι)
  exacts [h₁ ι, h₂ ι]

/-- **Chains**: the value of a nonempty product `g(a₁)⋯g(a_n)` is a value of `g(a₁)`. -/
lemma lie_foldr (G : GaugeGroup N) {α : Type*} {n : ℕ} (g : α → Form1 N n →L[ℂ] Form1 N n)
    (hg : ∀ a f μ x, g a f μ x ∈ G.lieC) : ∀ (l : List α), l ≠ [] → ∀ f μ x,
    (l.foldr (fun a T => (g a).comp T) (ContinuousLinearMap.id ℂ (Form1 N n))) f μ x ∈ G.lieC
  | [], h => absurd rfl h
  | a :: _, _ => fun _ μ x => hg a _ μ x

/-- **Chains**: a nonempty product `g(a₁)⋯g(a_n)` applied to a vector is `g(a₁)` applied to a vector. -/
lemma foldr_head_eq {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : α → E →L[ℂ] E) :
    ∀ (l : List α) (hl : l ≠ []) (f : E),
      ∃ y, l.foldr (fun a T => (g a).comp T) (ContinuousLinearMap.id ℂ E) f = g (l.head hl) y
  | [], h, _ => absurd rfl h
  | _ :: _, _, _ => ⟨_, rfl⟩

end WalkFamilies
end CoreLean

end
