module

public import CoreLean.WalkEnds0
public import CoreLean.LW1b
public import CoreLean.MW4c0

@[expose] public section

/-! # The ends of the terms of a family of walk terms

BALABAN_CORE.tex, proof of `prop:parameter-field`(i) (l. 10518): the value of a term vanishes outside the cube
`□̃₀⁴` of the first cube of its walk, and the term reads its argument on `□̃_m⁴` of the last cube. (W1) gives the
enlargements `r₀ + 4` and `r_m + 4` of the radii; the finer statements are properties of the ends of the walks, and
the core derives them from the first and the last factors. `FirstLoc κ₂ 𝔔 e ω K`: at a quadruple admissible on
`X(ω(ι))` the block norms of `K_ι f` vanish at the points outside `enl(□₀, e)`; `LastLoc κ₁ 𝔔 e ω K`: `K_ι` reads its
argument on `enl(□_m, e)`. Both hold with `e = 4` for a family whose first (last) cubes have the radius `0`, by (W1),
and they pass to the products (the walks composed by `++`), to the series (the walks composed by `flatten`), to the
unions, to the negatives, and to smaller families of local domains.
* `FirstLoc`, `LastLoc`, `FirstLoc.of_radius0`, `LastLoc.of_radius0`, `FirstLoc.prod`, `LastLoc.prod`,
  `FirstLoc.series`, `LastLoc.series`, `FirstLoc.sum`, `LastLoc.sum`, `FirstLoc.neg`, `LastLoc.neg`,
  `FirstLoc.mono_dom`, `LastLoc.mono_dom`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

section Defs

variable {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]

/-- **The values of the terms lie at the first cube**: at a quadruple admissible on `X(ω(ι))` the block norms of
`K_ι f` vanish at the points of `𝐁` outside `enl(□₀, e)`, `□₀` the first cube of `ω(ι)`. -/
def FirstLoc (κ₂ : ObjKind (N := N) (S := S) E₂) (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (e : ℕ)
    {I : Type*} (ω : I → RWalk hD RW) (K : I → Quad S N → E₁ →L[ℂ] E₂) : Prop :=
  ∀ ι Φ, Admissible hD RW 𝔔 (ω ι).X Φ → ∀ f (y : WalkLocal.Bp S), y.1 ∉ enl (ω ι).first.1 e →
    κ₂.blk Φ.U (K ι Φ f) y = 0

/-- **The terms read their arguments at the last cube**: at a quadruple admissible on `X(ω(ι))`,
`K_ι f = K_ι (f|_{enl(□_m, e)})`, `□_m` the last cube of `ω(ι)`. -/
def LastLoc (κ₁ : ObjKind (N := N) (S := S) E₁) (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (e : ℕ)
    {I : Type*} (ω : I → RWalk hD RW) (K : I → Quad S N → E₁ →L[ℂ] E₂) : Prop :=
  ∀ ι Φ, Admissible hD RW 𝔔 (ω ι).X Φ → ∀ f, K ι Φ f = K ι Φ (κ₁.rest (enl (ω ι).last.1 e) f)

variable {G : GaugeGroup N} {κ₁ : ObjKind (N := N) (S := S) E₁} {κ₂ : ObjKind (N := N) (S := S) E₂} {κ₃ : ObjKind (N := N) (S := S) E₃}
  {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {e : ℕ}

/-- **Radius `0` at the first cubes**: (W1). -/
lemma FirstLoc.of_radius0 {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ}
    {K : I → Quad S N → E₁ →L[ℂ] E₂} (h : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (hr : ∀ ι, (ω ι).first.2 = 0) :
    FirstLoc κ₂ 𝔔 4 ω K := fun ι Φ hΦ f y hy =>
  h.vanishes_first ι Φ hΦ f y (by rwa [hr ι, zero_add])

/-- **Radius `0` at the last cubes**: (W1). -/
lemma LastLoc.of_radius0 {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ}
    {K : I → Quad S N → E₁ →L[ℂ] E₂} (h : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (hr : ∀ ι, (ω ι).last.2 = 0) :
    LastLoc κ₁ 𝔔 4 ω K := fun ι Φ hΦ f => by
  have := h.reads_last ι Φ hΦ f
  rwa [hr ι, zero_add] at this

/-- The sets of the walks of an appended list of cubes. -/
lemma RWalk.X_sub_of_cubes {ω ω'' : RWalk hD RW} (h : ∀ c ∈ ω.cubes, c ∈ ω''.cubes) : ω.X ⊆ ω''.X := by
  intro x hx
  simp only [RWalk.X, Set.mem_iUnion] at hx ⊢
  obtain ⟨c, hc, hx⟩ := hx
  exact ⟨c, h c hc, hx⟩

/-- **Products**: the values of `K_ιK'_{ι'}` are values of `K_ι`. -/
lemma FirstLoc.prod {I I' : Type*} {ω : I → RWalk hD RW} {K : I → Quad S N → E₂ →L[ℂ] E₃}
    {ω' : I' → RWalk hD RW} {K' : I' → Quad S N → E₁ →L[ℂ] E₂} {J : Type*} (π₁ : J → I) (π₂ : J → I')
    {ω'' : J → RWalk hD RW} (hc : ∀ q, (ω'' q).cubes = (ω (π₁ q)).cubes ++ (ω' (π₂ q)).cubes)
    (hF : FirstLoc κ₃ 𝔔 e ω K) :
    FirstLoc κ₃ 𝔔 e ω'' (fun q Φ => (K (π₁ q) Φ).comp (K' (π₂ q) Φ)) := by
  intro q Φ hΦ f y hy
  rw [RWalk.first_of_append (hc q)] at hy
  exact hF (π₁ q) Φ (hΦ.mono (RWalk.X_sub_of_cubes fun c h => by rw [hc q]; exact List.mem_append_left _ h))
    (K' (π₂ q) Φ f) y hy

/-- **Products**: `K_ιK'_{ι'}` reads its argument where `K'_{ι'}` does. -/
lemma LastLoc.prod {I I' : Type*} {ω : I → RWalk hD RW} {K : I → Quad S N → E₂ →L[ℂ] E₃}
    {ω' : I' → RWalk hD RW} {K' : I' → Quad S N → E₁ →L[ℂ] E₂} {J : Type*} (π₁ : J → I) (π₂ : J → I')
    {ω'' : J → RWalk hD RW} (hc : ∀ q, (ω'' q).cubes = (ω (π₁ q)).cubes ++ (ω' (π₂ q)).cubes)
    (hL : LastLoc κ₁ 𝔔 e ω' K') :
    LastLoc κ₁ 𝔔 e ω'' (fun q Φ => (K (π₁ q) Φ).comp (K' (π₂ q) Φ)) := by
  intro q Φ hΦ f
  rw [RWalk.last_of_append (hc q)]
  simp only [ContinuousLinearMap.comp_apply]
  rw [← hL (π₂ q) Φ (hΦ.mono (RWalk.X_sub_of_cubes fun c h => by rw [hc q]; exact List.mem_append_right _ h)) f]

/-- **Unions.** -/
lemma FirstLoc.sum {I J : Type*} {ω₁ : I → RWalk hD RW} {K₁ : I → Quad S N → E₁ →L[ℂ] E₂}
    {ω₂ : J → RWalk hD RW} {K₂ : J → Quad S N → E₁ →L[ℂ] E₂} (h₁ : FirstLoc κ₂ 𝔔 e ω₁ K₁)
    (h₂ : FirstLoc κ₂ 𝔔 e ω₂ K₂) : FirstLoc κ₂ 𝔔 e (Sum.elim ω₁ ω₂) (Sum.elim K₁ K₂) := by
  rintro (ι | ι)
  exacts [h₁ ι, h₂ ι]

/-- **Unions.** -/
lemma LastLoc.sum {I J : Type*} {ω₁ : I → RWalk hD RW} {K₁ : I → Quad S N → E₁ →L[ℂ] E₂}
    {ω₂ : J → RWalk hD RW} {K₂ : J → Quad S N → E₁ →L[ℂ] E₂} (h₁ : LastLoc κ₁ 𝔔 e ω₁ K₁)
    (h₂ : LastLoc κ₁ 𝔔 e ω₂ K₂) : LastLoc κ₁ 𝔔 e (Sum.elim ω₁ ω₂) (Sum.elim K₁ K₂) := by
  rintro (ι | ι)
  exacts [h₁ ι, h₂ ι]

/-- **Negatives**, for a kind whose block norm is invariant under the negation. -/
lemma FirstLoc.neg {I : Type*} {ω : I → RWalk hD RW} {K : I → Quad S N → E₁ →L[ℂ] E₂}
    (hneg : ∀ U g y, κ₂.blk U (-g) y = κ₂.blk U g y) (h : FirstLoc κ₂ 𝔔 e ω K) :
    FirstLoc κ₂ 𝔔 e ω (fun ι Φ => -K ι Φ) := fun ι Φ hΦ f y hy => by
  rw [neg_apply, hneg]
  exact h ι Φ hΦ f y hy

/-- **Negatives.** -/
lemma LastLoc.neg {I : Type*} {ω : I → RWalk hD RW} {K : I → Quad S N → E₁ →L[ℂ] E₂}
    (h : LastLoc κ₁ 𝔔 e ω K) : LastLoc κ₁ 𝔔 e ω (fun ι Φ => -K ι Φ) := fun ι Φ hΦ f => by
  simp only [neg_apply]
  rw [← h ι Φ hΦ f]

/-- **Smaller families of local domains.** -/
lemma FirstLoc.mono_dom {𝔔' : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    (h𝔔 : ∀ q r Φ, Φ ∈ 𝔔' q r → Φ ∈ 𝔔 q r) {I : Type*} {ω : I → RWalk hD RW}
    {K : I → Quad S N → E₁ →L[ℂ] E₂} (h : FirstLoc κ₂ 𝔔 e ω K) : FirstLoc κ₂ 𝔔' e ω K :=
  fun ι Φ hΦ => h ι Φ (hΦ.of_sub h𝔔)

/-- **Smaller families of local domains.** -/
lemma LastLoc.mono_dom {𝔔' : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    (h𝔔 : ∀ q r Φ, Φ ∈ 𝔔' q r → Φ ∈ 𝔔 q r) {I : Type*} {ω : I → RWalk hD RW}
    {K : I → Quad S N → E₁ →L[ℂ] E₂} (h : LastLoc κ₁ 𝔔 e ω K) : LastLoc κ₁ 𝔔' e ω K :=
  fun ι Φ hΦ => h ι Φ (hΦ.of_sub h𝔔)

end Defs

section Series

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {κ : ObjKind (N := N) (S := S) E}
  {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {e : ℕ}

/-- The product of a nonempty list of terms. -/
lemma foldr_cons_apply {I : Type*} (R : I → Quad S N → E →L[ℂ] E) (Φ : Quad S N) (ι : I) (l : List I) (f : E) :
    (ι :: l).foldr (fun ι T => (R ι Φ).comp T) (ContinuousLinearMap.id ℂ E) f =
      R ι Φ (l.foldr (fun ι T => (R ι Φ).comp T) (ContinuousLinearMap.id ℂ E) f) := rfl

/-- **Series**: the values of `𝓡_{ι₁}⋯𝓡_{ιₙ}` are values of `𝓡_{ι₁}`. -/
lemma FirstLoc.series {I : Type*} {ω : I → RWalk hD RW} {R : I → Quad S N → E →L[ℂ] E} {J : Type*}
    (lst : J → List I) (hne : ∀ j, lst j ≠ []) {ω'' : J → RWalk hD RW}
    (hc : ∀ j, (ω'' j).cubes = ((lst j).map fun ι => (ω ι).cubes).flatten) (hF : FirstLoc κ 𝔔 e ω R) :
    FirstLoc κ 𝔔 e ω''
      (fun j Φ => (lst j).foldr (fun ι T => (R ι Φ).comp T) (ContinuousLinearMap.id ℂ E)) := by
  intro j Φ hΦ f y hy
  obtain ⟨ι, l, hl⟩ := List.exists_cons_of_ne_nil (hne j)
  have hc' : (ω'' j).cubes = (ω ι).cubes ++ (l.map fun ι => (ω ι).cubes).flatten := by
    rw [hc j, hl]; simp
  have hfirst : (ω'' j).first = (ω ι).first := by
    unfold RWalk.first
    simp only [hc']
    exact List.head_append_of_ne_nil (ω ι).ne
  rw [hfirst] at hy
  have hsub : (ω ι).X ⊆ (ω'' j).X := RWalk.X_sub_of_cubes fun c h => by
    rw [hc']; exact List.mem_append_left _ h
  simp only [hl]
  rw [foldr_cons_apply]
  exact hF ι Φ (hΦ.mono hsub) _ y hy

/-- **Series**: `𝓡_{ι₁}⋯𝓡_{ιₙ}` reads its argument where `𝓡_{ιₙ}` does. -/
lemma LastLoc.series {I : Type*} {ω : I → RWalk hD RW} {R : I → Quad S N → E →L[ℂ] E} {J : Type*}
    (lst : J → List I) (hne : ∀ j, lst j ≠ []) {ω'' : J → RWalk hD RW}
    (hc : ∀ j, (ω'' j).cubes = ((lst j).map fun ι => (ω ι).cubes).flatten) (hL : LastLoc κ 𝔔 e ω R) :
    LastLoc κ 𝔔 e ω''
      (fun j Φ => (lst j).foldr (fun ι T => (R ι Φ).comp T) (ContinuousLinearMap.id ℂ E)) := by
  intro j Φ hΦ f
  -- the last factor and its cube
  have key : ∀ (l : List I) (hl : l ≠ []), (∀ ι ∈ l, Admissible hD RW 𝔔 (ω ι).X Φ) →
      ∀ g, l.foldr (fun ι T => (R ι Φ).comp T) (ContinuousLinearMap.id ℂ E) g =
        l.foldr (fun ι T => (R ι Φ).comp T) (ContinuousLinearMap.id ℂ E)
          (κ.rest (enl (ω (l.getLast hl)).last.1 e) g) := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons ι l ih =>
      intro _ hadm g
      rw [foldr_cons_apply, foldr_cons_apply]
      rcases l with _ | ⟨ι', l'⟩
      · simp only [List.foldr_nil, ContinuousLinearMap.id_apply, List.getLast_singleton]
        exact hL ι Φ (hadm ι List.mem_cons_self) g
      · rw [ih (List.cons_ne_nil _ _) (fun κ' h => hadm κ' (List.mem_cons_of_mem _ h)) g]
        simp only [List.getLast_cons (List.cons_ne_nil ι' l')]
  have hsub : ∀ ι ∈ lst j, (ω ι).X ⊆ (ω'' j).X := fun ι hι => RWalk.X_sub_of_cubes fun c h => by
    rw [hc j]
    exact List.mem_flatten.mpr ⟨(ω ι).cubes, List.mem_map.mpr ⟨ι, hι, rfl⟩, h⟩
  have hlast : (ω'' j).last = (ω ((lst j).getLast (hne j))).last := by
    apply CoreLean.WalkFamilies.rw_last_app (l := ((lst j).dropLast.map fun ι => (ω ι).cubes).flatten)
    rw [hc j]
    conv_lhs => rw [← List.dropLast_append_getLast (hne j)]
    simp only [List.map_append, List.flatten_append, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil]
  rw [hlast]
  exact key (lst j) (hne j) (fun ι hι => hΦ.mono (hsub ι hι)) f

end Series

end WalkFamilies
end CoreLean
