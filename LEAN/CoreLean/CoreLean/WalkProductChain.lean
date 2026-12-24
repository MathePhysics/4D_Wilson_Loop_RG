module

public import CoreLean.WalkProductI

@[expose] public section

/-! # `lem:walk-expansion-product`(ii): chains of linked walks

BALABAN_CORE.tex, l. 9780 (ii). For a family of walks `ω` and a nonempty list `ι₁, …, ιₙ` of indices with consecutive
walks linked, the cubes of `ω(ι₁)` followed by those of `ω(ι₂)`, … form a walk (`chainRW`): the junctions meet because
consecutive walks are linked (`flatten_chain`). As a cube list it is the abstract composed walk
`WalkProduct.chainWalk` (`chainRW_toCL`); its first cube is that of `ω(ι₁)`, its last that of `ω(ιₙ)`, and `X` is the
union. The product `𝓡_{ι₁}⋯𝓡_{ιₙ}` written as a right fold is `WalkProduct.chainOp` (`foldr_eq_chainOp`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

section Chains

variable {I : Type*} (ω : I → RWalk hD RW)

lemma flatten_ne (l : List I) (hne : l ≠ []) : (l.map fun ι => (ω ι).cubes).flatten ≠ [] := by
  obtain ⟨ι, l', rfl⟩ := List.exists_cons_of_ne_nil hne
  simp [(ω ι).ne]

/-- **The flattened cube list of a chain of linked walks is a chain** (the junction cubes meet). -/
lemma flatten_chain : ∀ (l : List I), l.IsChain (fun a b => (ω a).Linked (ω b)) →
    ((l.map fun ι => (ω ι).cubes).flatten).IsChain
      (fun a b : Cube S hM hR × ℕ => (enl a.1 (a.2 + 4) ∩ enl b.1 (b.2 + 4)).Nonempty)
  | [], _ => by simp
  | [ι], _ => by simpa using (ω ι).chain
  | ι :: ι' :: l, h => by
    obtain ⟨hl, ht⟩ := List.isChain_cons_cons.mp h
    rw [List.map_cons, List.flatten_cons]
    refine List.IsChain.append (ω ι).chain (flatten_chain (ι' :: l) ht) ?_
    intro a ha b hb
    have ha' : a = (ω ι).last := by
      rw [List.getLast?_eq_getLast (ω ι).ne] at ha
      exact (Option.some_inj.1 ha).symm
    have hb' : b = (ω ι').first := by
      rw [List.map_cons, List.flatten_cons, List.head?_append, List.head?_eq_head (ω ι').ne] at hb
      exact (Option.some_inj.1 hb).symm
    subst ha' hb'
    exact linked_junction hl

/-- **The walk of a chain of linked walks.** -/
def chainRW (l : List I) (hne : l ≠ []) (hch : l.IsChain (fun a b => (ω a).Linked (ω b))) : RWalk hD RW where
  cubes := (l.map fun ι => (ω ι).cubes).flatten
  ne := flatten_ne ω l hne
  mem := fun c hc => by
    obtain ⟨cs, hcs, hc'⟩ := List.mem_flatten.mp hc
    obtain ⟨ι, -, rfl⟩ := List.mem_map.mp hcs
    exact (ω ι).mem c hc'
  chain := flatten_chain ω l hch

lemma chainRW_first (ι : I) (l : List I) (hne) (hch) : (chainRW ω (ι :: l) hne hch).first = (ω ι).first := by
  unfold RWalk.first chainRW
  simp only [List.map_cons, List.flatten_cons]
  exact List.head_append_of_ne_nil (ω ι).ne

lemma chainRW_last : ∀ (l : List I) (hne : l ≠ []) (hch : l.IsChain (fun a b => (ω a).Linked (ω b))),
    (chainRW ω l hne hch).last = (ω (l.getLast hne)).last
  | [], hne, _ => absurd rfl hne
  | [ι], _, _ => by
    unfold RWalk.last chainRW
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.getLast_singleton]
  | ι :: ι' :: l, hne, hch => by
    have ih := chainRW_last (ι' :: l) (by simp) (List.isChain_cons_cons.mp hch).2
    have e : (chainRW ω (ι :: ι' :: l) hne hch).last = (chainRW ω (ι' :: l) (by simp)
        (List.isChain_cons_cons.mp hch).2).last := by
      unfold RWalk.last chainRW
      simp only [List.map_cons, List.flatten_cons]
      exact List.getLast_append_of_ne_nil _ (flatten_ne ω (ι' :: l) (by simp))
    rw [e, ih, List.getLast_cons_cons]

lemma chainRW_X (l : List I) (hne) (hch) : (chainRW ω l hne hch).X = ⋃ ι ∈ l, (ω ι).X := by
  unfold RWalk.X chainRW
  ext x
  simp only [Set.mem_iUnion, exists_prop, List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨c, ⟨cs, ⟨ι, hι, rfl⟩, hc⟩, hx⟩
    exact ⟨ι, hι, c, hc, hx⟩
  · rintro ⟨ι, hι, c, hc, hx⟩
    exact ⟨c, ⟨_, ⟨ι, hι, rfl⟩, hc⟩, hx⟩

/-- The left fold of concatenations is the flattening. -/
lemma foldl_append_map (f : I → List (Cube S hM hR × ℕ)) :
    ∀ (l : List I) (a : List (Cube S hM hR × ℕ)), l.foldl (fun acc ι => acc ++ f ι) a = a ++ (l.map f).flatten
  | [], a => by simp
  | ι :: l, a => by
    rw [List.foldl_cons, foldl_append_map f l, List.map_cons, List.flatten_cons, List.append_assoc]

/-- **The walk of a chain as the abstract composed walk.** -/
lemma chainRW_toCL (ι : I) (l : List I) (hne) (hch) :
    (chainRW ω (ι :: l) hne hch).toCL = WalkProduct.chainWalk (W := walksB hD) (fun ι => (ω ι).toCL) ι l := by
  apply Subtype.ext
  have key : ∀ (l : List I) (Ω₀ : CubeList hD),
      (l.foldl (fun Ω₀ ι => (walksB hD).comp Ω₀ (ω ι).toCL) Ω₀).1 = Ω₀.1 ++ (l.map fun ι => (ω ι).cubes).flatten := by
    intro l
    induction l with
    | nil => intro Ω₀; simp
    | cons ι' l ih =>
      intro Ω₀
      rw [List.foldl_cons, ih]
      show (Ω₀.1 ++ (ω ι').cubes) ++ _ = _
      rw [List.map_cons, List.flatten_cons, List.append_assoc]
  unfold WalkProduct.chainWalk
  rw [key]
  rfl

end Chains

section Ops

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {I : Type*}

/-- The right fold of compositions as a left fold of functions. -/
lemma foldl_comp_eq (R : I → E →L[ℂ] E) :
    ∀ (l : List I) (P : E → E),
      l.foldl (fun P ι => P ∘ ⇑(R ι)) P = P ∘ ⇑(l.foldr (fun ι T => (R ι).comp T) (ContinuousLinearMap.id ℂ E))
  | [], P => by simp
  | ι :: l, P => by
    rw [List.foldl_cons, foldl_comp_eq R l, List.foldr_cons]
    funext x
    simp

/-- **The product `𝓡_{ι₁}⋯𝓡_{ιₙ}` as `WalkProduct.chainOp`.** -/
lemma foldr_eq_chainOp (R : I → E →L[ℂ] E) (ι : I) (l : List I) :
    ⇑((ι :: l).foldr (fun ι T => (R ι).comp T) (ContinuousLinearMap.id ℂ E)) =
      WalkProduct.chainOp (fun ι => ⇑(R ι)) ι l := by
  unfold WalkProduct.chainOp
  rw [foldl_comp_eq R l, List.foldr_cons]
  funext x
  simp

end Ops

end WalkFamilies
end CoreLean

end
