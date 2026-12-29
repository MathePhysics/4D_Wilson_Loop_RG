module

public import CoreLean.WilsonLoop.Core.PieceExpansion
public import CoreLean.WilsonLoop.Core.LinearSizeBounds

/-!
# The clusters of a piece — `lem:piece-domain`

A piece of a term is given by three sets `σ` of cubes with parameters.  For each of them one chooses
a smallest set `T` of inner cubes which joins the components of `σ` to the inner sets `J_X` of the
components `X` of the operation; the *clusters* are the connected components of the unions `σ ∪ T`
(Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:piece-domain`).  This file has what the Core
says of them before the parts of the lemma: by the minimality of `T` every cluster contains a cube
of `σ` and touches a set `J_X`, it therefore crosses the layers between `J_X` and the boundary of
`X^{∼3}` and has more than `R` cubes, and together the clusters have the `#σ + m°` cubes which the
bound of the pieces (`lem:term-pieces`(iii)) pays for.

## Main definitions

* `CoreLean.WilsonLoop.Cubes.besideSources`: the cubes which touch a set `J_X`.
* `CoreLean.WilsonLoop.Cubes.IsMinimalJoin`: a smallest set of inner cubes which joins `σ` to the
  sets `J_X`.

## Main statements

* `ParamExp.inter_nonempty_of_card_eq_joinNumber`: by minimality every component of `σ ∪ T`
  meets `σ` and the set to which `σ` is joined.
* `Cubes.IsMinimalJoin.inter_nonempty`, `Cubes.IsMinimalJoin.inter_enlarge_nonempty`: a cluster
  has a cube of `σ`, and a cube of `X^{∼3}` beside `J_X`.
* `Cubes.IsMinimalJoin.lt_card`: a cluster has more than `R` cubes.
* `Cubes.IsMinimalJoin.sum_card_components`: the clusters have `#σ + m°` cubes together.

## References

* Core, `lem:piece-domain`, `def:term-pieces`, `lem:term-pieces`(iii).
-/

@[expose] public section

open Finset

namespace CoreLean.ParamExp

open SimpleGraph

variable {V : Type*} [DecidableEq V] {Γ : SimpleGraph V} {A N σ T C : Finset V}

/-- **By minimality every component of `σ ∪ T` meets `σ` and `A`** (Core, `lem:piece-domain`), if
`T` is a smallest set of inner vertices which joins the components of `σ` to `A`. -/
theorem inter_nonempty_of_card_eq_joinNumber (hT : T ⊆ N)
    (hσ : σ ⊆ Γ.touchingPart (σ ∪ T) A) (hcard : #T = joinNumber Γ A N σ)
    (hC : C ∈ (Γ.componentsIn (σ ∪ T)).parts) : (C ∩ σ).Nonempty ∧ (C ∩ A).Nonempty := by
  have hCsub : C ⊆ σ ∪ T := (Γ.componentsIn (σ ∪ T)).le hC
  have h1 : (C ∩ σ).Nonempty := by
    by_contra hdisj
    rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hdisj
    have hCT : C ⊆ T := fun c hc ↦
      (mem_union.1 (hCsub hc)).resolve_left (Finset.disjoint_left.1 hdisj hc)
    -- without the component `C` the set `T` still joins `σ` to `A`
    have hle : joinNumber Γ A N σ ≤ #(T \ C) := by
      refine joinNumber_le (sdiff_subset.trans hT) fun a ha ↦ ?_
      obtain ⟨-, hdA⟩ := mem_touchingPart.1 (hσ ha)
      obtain ⟨b, hb, hbA⟩ := not_disjoint_iff.1 hdA
      obtain ⟨-, -, hab⟩ := mem_part_componentsIn.1 hb
      have haC : a ∉ C := fun h ↦ Finset.disjoint_left.1 hdisj h ha
      have hab' : Γ.ReachableIn ((σ ∪ T) \ C : Finset V) a b := by
        refine hab.of_closed (by simp [ha, haC]) fun u hu v hv huv ↦ ?_
        rw [mem_coe, mem_sdiff] at hu ⊢
        refine ⟨hv, fun hvC ↦ hu.2 ?_⟩
        exact ((Γ.componentsIn _).part_eq_of_mem hC hvC) ▸ mem_part_componentsIn.2
          ⟨hv, hu.1, huv.symm.reachableIn hv hu.1⟩
      have heq : (σ ∪ T) \ C = σ ∪ T \ C := by
        rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint hdisj.symm]
      rw [heq] at hab'
      have has : a ∈ (σ ∪ T \ C : Finset V) := mem_union_left _ ha
      refine mem_touchingPart.2 ⟨has, not_disjoint_iff.2 ⟨b, mem_part_componentsIn.2
        ⟨has, hab'.mem has, hab'⟩, hbA⟩⟩
    have hlt : #(T \ C) < #T := by
      refine card_lt_card (sdiff_ssubset hCT ((Γ.componentsIn _).nonempty_of_mem_parts hC))
    omega
  refine ⟨h1, ?_⟩
  obtain ⟨a, ha⟩ := h1
  rw [mem_inter] at ha
  have := (mem_touchingPart.1 (hσ ha.2)).2
  rw [(Γ.componentsIn _).part_eq_of_mem hC ha.1] at this
  exact not_disjoint_iff_nonempty_inter.1 this

end CoreLean.ParamExp

namespace CoreLean.WilsonLoop.Cubes

variable {m : ℕ} [NeZero m] {κ : Type*} [Fintype κ] {X J : κ → Finset (Fin 4 → ZMod m)}
  {D C σ T : Finset (Fin 4 → ZMod m)} {c d : Fin 4 → ZMod m} {R : ℕ}

/-- Two cubes of a connected union of `N` cubes are at most `N - 1` steps apart. -/
theorem IsConn.near_card_sub_one (hC : IsConn C) (hc : c ∈ C) (hd : d ∈ C) :
    Near (#C - 1) c d := by
  classical
  obtain ⟨p, hp⟩ := (hC.preconnected ⟨c, hc⟩ ⟨d, hd⟩).exists_isPath
  have key : ∀ {u v : (C : Set (Fin 4 → ZMod m))}
      (q : ((wallGraph (ZMod m)).induce (C : Set (Fin 4 → ZMod m))).Walk u v),
      Near q.length u.1 v.1 := by
    intro u v q
    induction q with
    | nil => exact near_refl _ _
    | cons h q ih =>
      rw [SimpleGraph.Walk.length_cons, add_comm]
      exact (touch_of_adj h).trans ih
  refine (key p).mono ?_
  have := hp.length_lt
  simp only [coe_sort_coe, Fintype.card_coe] at this
  omega

open Classical in
/-- **The cubes which lie in a set `J_X` or have a common wall with one**: the cubes to which the
parameters are joined (Core, `lem:term-pieces`(iii)). -/
noncomputable def besideSources (J : κ → Finset (Fin 4 → ZMod m)) : Finset (Fin 4 → ZMod m) :=
  univ.filter fun c ↦ ∃ k, ∃ d ∈ J k, c = d ∨ (wallGraph (ZMod m)).Adj c d

theorem mem_besideSources :
    c ∈ besideSources J ↔ ∃ k, ∃ d ∈ J k, c = d ∨ (wallGraph (ZMod m)).Adj c d := by
  simp [besideSources]

/-! ### The choice of the inner cubes of one expansion -/

/-- **A minimising choice of inner cubes** for the parameters `σ` of one expansion (Core,
`lem:piece-domain`): `m°` cubes `T` of the sets `X^{∼3}` which join the components of `σ` to the
sets `J_X`. -/
structure IsMinimalJoin (X J : κ → Finset (Fin 4 → ZMod m)) (σ T : Finset (Fin 4 → ZMod m)) :
    Prop where
  /-- The cubes of `T` are inner. -/
  subset : T ⊆ innerCubes X
  /-- They join the components of `σ` to the sources. -/
  joins : σ ⊆ (wallGraph (ZMod m)).touchingPart (σ ∪ T) (besideSources J)
  /-- Their number is the least possible. -/
  card_eq : #T = ParamExp.joinNumber (wallGraph (ZMod m)) (besideSources J) (innerCubes X) σ

section Join

variable (h : IsMinimalJoin X J σ T)

include h

/-- **A cluster contains a cube of the parameters and a cube beside a set `J_X`** (Core,
`lem:piece-domain`). -/
theorem IsMinimalJoin.inter_nonempty (hC : C ∈ components (σ ∪ T)) :
    (C ∩ σ).Nonempty ∧ (C ∩ besideSources J).Nonempty := by
  rw [components_eq_parts_componentsIn] at hC
  exact ParamExp.inter_nonempty_of_card_eq_joinNumber h.subset h.joins h.card_eq hC

/-- **The chosen inner cubes lie in reached sets** (Core, `lem:piece-domain`): a set `X^{∼3}` with a
cube of `T` has a cube in common with `σ^∼`, for separated components. -/
theorem IsMinimalJoin.inter_enlarge_nonempty
    (hsep : Pairwise fun k l ↦ Disjoint (enlarge (enlargeIter 3 (X k))) (enlargeIter 3 (X l)))
    (hc : c ∈ T) {k : κ} (hck : c ∈ enlargeIter 3 (X k)) :
    (enlargeIter 3 (X k) ∩ enlarge σ).Nonempty := by
  by_contra hdisj
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hdisj
  have hcU : c ∈ σ ∪ T := mem_union_right _ hc
  obtain ⟨s, hs⟩ := (h.inter_nonempty (mem_components.2 ⟨c, hcU, rfl⟩)).1
  rw [mem_inter, component_eq_part_componentsIn, SimpleGraph.mem_part_componentsIn] at hs
  have hsI : s ∈ (enlargeIter 3 (X k) : Set (Fin 4 → ZMod m)) := by
    refine hs.1.2.2.mem_of_closed hck fun u hu v hv huv ↦ ?_
    obtain hv | hv := mem_union.1 (mem_coe.1 hv)
    · exact absurd (mem_enlarge.2 ⟨v, hv, (touch_of_adj huv).symm⟩) (disjoint_left.1 hdisj hu)
    · obtain ⟨l, -, hl⟩ := mem_biUnion.1 (h.subset hv)
      obtain rfl : k = l := by
        by_contra hkl
        exact disjoint_left.1 (hsep hkl) (mem_enlarge.2 ⟨u, hu, touch_of_adj huv⟩) hl
      exact hl
  exact disjoint_left.1 hdisj hsI (subset_enlarge _ hs.2)

/-- **A cluster has many cubes** (Core, `lem:piece-domain`(iii)): it leads from beside a set `J_X`
to an outer cube, which is more than `R` steps from `J_X`. -/
theorem IsMinimalJoin.lt_card (hσ : Disjoint σ (innerCubes X))
    (hgap : ∀ k, ∀ c ∈ J k, ∀ d ∉ enlargeIter 3 (X k), ¬Near R c d)
    (hC : C ∈ components (σ ∪ T)) : R < #C := by
  obtain ⟨⟨s, hs⟩, a, ha⟩ := h.inter_nonempty hC
  rw [mem_inter] at hs ha
  obtain ⟨k, d, hd, had⟩ := mem_besideSources.1 ha.2
  have hda : Near 1 d a := by
    rcases had with rfl | had
    exacts [near_refl 1 _, (touch_of_adj had).symm]
  have hsk : s ∉ enlargeIter 3 (X k) := fun hsk ↦
    disjoint_left.1 hσ hs.2 (mem_biUnion.2 ⟨k, mem_univ k, hsk⟩)
  by_contra hlt
  have hnear := hda.trans ((isConn_of_mem_components hC).near_card_sub_one ha.1 hs.1)
  have hpos : 0 < #C := card_pos.2 ⟨a, ha.1⟩
  exact hgap k d hd s hsk (hnear.mono (by omega))

/-- The clusters of one expansion have together `#σ + m°` cubes. -/
theorem IsMinimalJoin.sum_card_components (hσ : Disjoint σ (innerCubes X)) :
    ∑ C ∈ components (σ ∪ T), #C = #σ + ParamExp.joinNumber (wallGraph (ZMod m))
      (besideSources J) (innerCubes X) σ := by
  rw [← h.card_eq, ← card_union_of_disjoint (hσ.mono_right h.subset),
    components_eq_parts_componentsIn, Finpartition.sum_card_parts]

end Join

end CoreLean.WilsonLoop.Cubes
