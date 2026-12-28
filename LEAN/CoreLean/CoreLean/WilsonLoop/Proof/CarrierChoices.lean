module

public import CoreLean.WilsonLoop.ForMathlib.Algebra.BigOperators.ChoiceGraphs
public import CoreLean.WilsonLoop.Proof.TermFactors

/-!
# The choices of the carriers of the links and the vacuum occurrences — [WL] `sec:groups-of-step`

Inserting the link and vacuum expansions into `eq:pre-grouping`, [WL]
(`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:groups-of-step`) lets one
marked polymer *carry* each link `λ = (T, 𝒞)`, a member of `T`, with the weight `1 / #T`, and each
vacuum occurrence `𝒞`, one of the `s(𝒞)` marked polymers with which it is incompatible, with the
weight `1 / s(𝒞)` ("with equal weights of sum one", "retaining each choice and its weight in the
index").  A term
(`PreGroupingTerm`) records its links and vacuum occurrences with their carriers.  This file
proves that the carriers of a valid term are the graphs of a choice of a carrier for each link and
each vacuum occurrence (`PreGroupingTerm.IsValid.links_mem_choiceGraphs`,
`PreGroupingTerm.IsValid.vacuum_mem_choiceGraphs`), that every other choice gives a valid term
with the same data (`PreGroupingTerm.IsValid.withCarriers`), and that summing the numerical
factors of the terms over these choices removes the weights
(`PreGroupingTerm.IsValid.sum_termFactor_withCarriers`): the sum over the carriers of the term is
the product of the factors `u_λ` of `eq:link-expansion` and `v_𝒞` of `eq:vacuum-occurrences`.

## Main definitions

* `PreGroupingTerm.linkSet t`, `PreGroupingTerm.vacuumSet t`: the links `(T, 𝒞)` and the vacuum
  occurrences of a term, without their carriers.
* `PreGroupingTerm.vacuumCarriers t 𝒞`: the marked polymers with which `𝒞` is incompatible, the
  possible carriers of a vacuum occurrence.
* `PreGroupingTerm.withCarriers t L O`: the term `t` with the links and vacuum occurrences carried
  as `L` and `O` say.

## Main statements

* `PreGroupingTerm.IsValid.links_mem_choiceGraphs`,
  `PreGroupingTerm.IsValid.vacuum_mem_choiceGraphs`:
  the carriers of a valid term are a choice of a carrier for each link and vacuum occurrence.
* `PreGroupingTerm.IsValid.withCarriers`: any such choice gives a valid term.
* `PreGroupingTerm.vacuumCount_toConstituents`: the number `s(𝒞)` of a term is `incCount` of its
  marked polymers, the number of `eq:vacuum-occurrences`.
* `PreGroupingTerm.IsValid.sum_termFactor_withCarriers`: **the choices of the carriers have
  weights of sum one**.

## References

* [WL] `eq:link-expansion`, `eq:vacuum-occurrences`, `def:groups-of-step`, `prop:regrouping`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open ClusterIncidence

section Step

variable {C : CubeSystem} {κ : Type*} {γ : κ → List (Bond C.size)} {k : ℕ}
  {hk : k ≤ C.k} {hk' : k + 1 ≤ C.k}

namespace PreGroupingTerm

variable (t : PreGroupingTerm γ hk hk')

/-- **The links of a term without their carriers**: the pairs `(T, 𝒞)`. -/
def linkSet :
    Finset (Finset (Finset (C.pi (k + 1) hk').Idx) × Multiset (Finset (C.pi (k + 1) hk').Idx)) :=
  t.links.image Prod.snd

/-- **The vacuum occurrences of a term without their carriers.** -/
def vacuumSet : Finset (Multiset (Finset (C.pi (k + 1) hk').Idx)) :=
  t.vacuum.image Prod.snd

open scoped Classical in
/-- **The possible carriers of a vacuum occurrence** ([WL] `eq:vacuum-occurrences`): the marked
polymers of the term with which the cluster `𝒞` is incompatible; there are `s(𝒞)` of them
(`PreGroupingTerm.card_vacuumCarriers`). -/
def vacuumCarriers (𝒞 : Multiset (Finset (C.pi (k + 1) hk').Idx)) :
    Finset (Finset (C.pi (k + 1) hk').Idx) :=
  {M ∈ t.polymers | Cubes.ClusterNotSim 𝒞 M}

/-- **A term with other carriers**: `t` with the links carried as `L` and the vacuum occurrences
carried as `O` say. -/
def withCarriers (L : Finset (Finset (C.pi (k + 1) hk').Idx ×
      (Finset (Finset (C.pi (k + 1) hk').Idx) × Multiset (Finset (C.pi (k + 1) hk').Idx))))
    (O : Finset (Finset (C.pi (k + 1) hk').Idx × Multiset (Finset (C.pi (k + 1) hk').Idx))) :
    PreGroupingTerm γ hk hk' :=
  { t with links := L, vacuum := O }

variable {t} {L : Finset (Finset (C.pi (k + 1) hk').Idx ×
    (Finset (Finset (C.pi (k + 1) hk').Idx) × Multiset (Finset (C.pi (k + 1) hk').Idx)))}
  {O : Finset (Finset (C.pi (k + 1) hk').Idx × Multiset (Finset (C.pi (k + 1) hk').Idx))}
  {𝒞 : Multiset (Finset (C.pi (k + 1) hk').Idx)}

@[simp] theorem withCarriers_links : (t.withCarriers L O).links = L := rfl

@[simp] theorem withCarriers_vacuum : (t.withCarriers L O).vacuum = O := rfl

@[simp] theorem withCarriers_polymers : (t.withCarriers L O).polymers = t.polymers := rfl

@[simp] theorem withCarriers_members : (t.withCarriers L O).members = t.members := rfl

@[simp] theorem withCarriers_occurrences : (t.withCarriers L O).occurrences = t.occurrences := rfl

@[simp] theorem withCarriers_components : (t.withCarriers L O).components = t.components := rfl

@[simp] theorem withCarriers_self : t.withCarriers t.links t.vacuum = t := rfl

@[simp] theorem vacuumCarriers_withCarriers :
    (t.withCarriers L O).vacuumCarriers = t.vacuumCarriers := rfl

theorem mem_vacuumCarriers {M : Finset (C.pi (k + 1) hk').Idx} :
    M ∈ t.vacuumCarriers 𝒞 ↔ M ∈ t.polymers ∧ Cubes.ClusterNotSim 𝒞 M := by
  classical
  simp only [vacuumCarriers, mem_filter]

/-- **There are `s(𝒞)` possible carriers of a vacuum occurrence.** -/
theorem card_vacuumCarriers : #(t.vacuumCarriers 𝒞) = incCount Cubes.ClusterNotSim t.polymers 𝒞 :=
  rfl

/-- The links of a term carried by a choice are the links of the term. -/
theorem linkSet_withCarriers (hL : L ∈ t.linkSet.choiceGraphs Prod.fst) :
    (t.withCarriers L O).linkSet = t.linkSet :=
  (mem_choiceGraphs.1 hL).1

/-- The vacuum occurrences of a term carried by a choice are those of the term. -/
theorem vacuumSet_withCarriers (hO : O ∈ t.vacuumSet.choiceGraphs t.vacuumCarriers) :
    (t.withCarriers L O).vacuumSet = t.vacuumSet :=
  (mem_choiceGraphs.1 hO).1

variable [DecidableEq κ]

/-- **The number `s(𝒞)` of a vacuum occurrence in a term** (`TermConstituent.vacuumCount`) is the
number of its marked polymers with which `𝒞` is incompatible, the number of
`eq:vacuum-occurrences`. -/
theorem vacuumCount_toConstituents :
    TermConstituent.vacuumCount t.toConstituents 𝒞 =
      incCount Cubes.ClusterNotSim t.polymers 𝒞 := by
  classical
  rw [TermConstituent.vacuumCount, toConstituents, toRight_disjSum, filter_map, card_map,
    incCount_eq_card]
  refine congrArg card (ext fun M ↦ ?_)
  simp only [mem_filter, Function.comp_apply, Function.Embedding.coeFn_mk, marked_polymer]

variable {Inc R : TermGroup C γ hk → TermGroup C γ hk → Prop}
  {IsOld : Multiset (TermGroup C γ hk) → Prop}
  {IsVac : Multiset (Finset (C.pi (k + 1) hk').Idx) → Prop}

/-- **The carriers of the links of a valid term are a choice**: a member of `T` for each link
`(T, 𝒞)`. -/
theorem IsValid.links_mem_choiceGraphs (ht : t.IsValid Inc R IsOld IsVac) :
    t.links ∈ t.linkSet.choiceGraphs Prod.fst :=
  mem_choiceGraphs.2 ⟨rfl, ht.carrier_mem_links, ht.injOn_links⟩

/-- **The carriers of the vacuum occurrences of a valid term are a choice**: one of the marked
polymers with which it is incompatible for each vacuum occurrence. -/
theorem IsValid.vacuum_mem_choiceGraphs (ht : t.IsValid Inc R IsOld IsVac) :
    t.vacuum ∈ t.vacuumSet.choiceGraphs t.vacuumCarriers :=
  mem_choiceGraphs.2 ⟨rfl, fun o ho ↦ mem_vacuumCarriers.2 (ht.carrier_mem_vacuum o ho),
    ht.injOn_vacuum⟩

/-- **Any choice of the carriers gives a valid term**: the validity of a term constrains its
carriers only by `T ∋ M` for a link and `𝒞 ≁ M` for a vacuum occurrence. -/
theorem IsValid.withCarriers (ht : t.IsValid Inc R IsOld IsVac)
    (hL : L ∈ t.linkSet.choiceGraphs Prod.fst)
    (hO : O ∈ t.vacuumSet.choiceGraphs t.vacuumCarriers) :
    (t.withCarriers L O).IsValid Inc R IsOld IsVac := by
  have hL' : ∀ l ∈ L, ∃ l' ∈ t.links, l'.2 = l.2 := fun l hl ↦
    mem_image.1 (snd_mem_of_mem_choiceGraphs hL hl)
  have hO' : ∀ o ∈ O, ∃ o' ∈ t.vacuum, o'.2 = o.2 := fun o ho ↦
    mem_image.1 (snd_mem_of_mem_choiceGraphs hO ho)
  refine
    { pairwise_members := ht.pairwise_members
      isGraph_occurrences := ht.isGraph_occurrences
      isOld := ht.isOld
      exists_incompatible := ht.exists_incompatible
      isComponentFamily := ht.isComponentFamily
      active := ht.active
      pairwise_polymers := ht.pairwise_polymers
      isMarked := fun M hM ↦ (MarkedConstituent.isMarked_congr (M := t.marked M)
        (M' := (t.withCarriers L O).marked M) rfl rfl rfl).1 (ht.isMarked M hM)
      exists_cover_subset := ht.exists_cover_subset
      eq_of_touchesSites := ht.eq_of_touchesSites
      carrier_mem_links := fun l hl ↦ fst_mem_of_mem_choiceGraphs hL hl
      subset_polymers_of_mem_links := fun l hl ↦ ?_
      isVac_of_mem_links := fun l hl ↦ ?_
      notSim_of_mem_links := fun l hl ↦ ?_
      injOn_links := (mem_choiceGraphs.1 hL).2.2
      isVac_of_mem_vacuum := fun o ho' ↦ ?_
      carrier_mem_vacuum := fun o ho' ↦ mem_vacuumCarriers.1 (fst_mem_of_mem_choiceGraphs hO ho')
      exists_ne_of_mem_vacuum := fun o ho' ↦ ?_
      injOn_vacuum := (mem_choiceGraphs.1 hO).2.2 }
  · obtain ⟨l', hl', e⟩ := hL' l hl
    exact e ▸ ht.subset_polymers_of_mem_links l' hl'
  · obtain ⟨l', hl', e⟩ := hL' l hl
    exact e ▸ ht.isVac_of_mem_links l' hl'
  · obtain ⟨l', hl', e⟩ := hL' l hl
    exact e ▸ ht.notSim_of_mem_links l' hl'
  · obtain ⟨o', ho', e⟩ := hO' o ho'
    exact e ▸ ht.isVac_of_mem_vacuum o' ho'
  · obtain ⟨o', ho', e⟩ := hO' o ho'
    exact e ▸ ht.exists_ne_of_mem_vacuum o' ho'

variable {K : Type*} [Field K] [CharZero K]
  (u : Finset (Finset (C.pi (k + 1) hk').Idx) × Multiset (Finset (C.pi (k + 1) hk').Idx) → K)
  (v : ℕ → Multiset (Finset (C.pi (k + 1) hk').Idx) → K) (φ : Multiset (TermGroup C γ hk) → K)

/-- **The choices of the carriers have weights of sum one**, for given links and vacuum
occurrences: if `t`, carried in any way by a choice of a member of `T` for each link
`(T, 𝒞) ∈ ls` and of a marked polymer incompatible with `𝒞` for each `𝒞 ∈ vs`, is valid, the sum of
the numerical factors over these choices is the product of the factors of the old occurrences of
`t`, of `u_λ` over `ls` and of `v_𝒞(s(𝒞))` over `vs` (`IsValid.sum_termFactor_withCarriers`). -/
theorem sum_termFactor_withCarriers_eq {ls : Finset (Finset (Finset (C.pi (k + 1) hk').Idx) ×
      Multiset (Finset (C.pi (k + 1) hk').Idx))}
    {vs : Finset (Multiset (Finset (C.pi (k + 1) hk').Idx))}
    (hv : ∀ L ∈ ls.choiceGraphs Prod.fst, ∀ O ∈ vs.choiceGraphs t.vacuumCarriers,
      (t.withCarriers L O).IsValid Inc R IsOld IsVac)
    (hT : ∀ l ∈ ls, (Prod.fst l).Nonempty) (hs : ∀ 𝒞 ∈ vs, (t.vacuumCarriers 𝒞).Nonempty) :
    ∑ L ∈ ls.choiceGraphs Prod.fst, ∑ O ∈ vs.choiceGraphs t.vacuumCarriers,
        TermConstituent.termFactor u v φ (t.withCarriers L O).toConstituents =
      (∏ o ∈ t.occurrences, (-φ o.1) ^ o.2 / o.2.factorial) *
        ((∏ l ∈ ls, u l) * ∏ 𝒞 ∈ vs, v (incCount Cubes.ClusterNotSim t.polymers 𝒞) 𝒞) := by
  calc _ = ∑ L ∈ ls.choiceGraphs Prod.fst, ∑ O ∈ vs.choiceGraphs t.vacuumCarriers,
        (∏ o ∈ t.occurrences, (-φ o.1) ^ o.2 / o.2.factorial) *
          ((∏ l ∈ L, u l.2 / #(Prod.fst l.2)) *
            ∏ o ∈ O, v (incCount Cubes.ClusterNotSim t.polymers o.2) o.2 /
              #(t.vacuumCarriers o.2)) := by
        refine sum_congr rfl fun L hL ↦ sum_congr rfl fun O hO ↦ ?_
        rw [(hv L hL O hO).termFactor_toConstituents]
        simp only [vacuumCount_toConstituents, withCarriers_occurrences, withCarriers_links,
          withCarriers_vacuum, withCarriers_polymers, card_vacuumCarriers]
    _ = _ := by
        rw [← sum_choiceGraphs_prod_div_card u hT,
          ← sum_choiceGraphs_prod_div_card (fun 𝒞 ↦ v (incCount Cubes.ClusterNotSim t.polymers 𝒞) 𝒞)
            hs, sum_mul_sum, mul_sum]
        simp only [mul_sum]

/-- **The choices of the carriers have weights of sum one** ([WL] `sec:groups-of-step`: a link is
carried "by a member of `T`, with weight `1/#T` for each choice", a vacuum occurrence "with equal
weights of sum one"): the sum of the numerical factors (`TermConstituent.termFactor`,
with the weights `1 / #T` and `1 / s(𝒞)`) of a valid term over all choices of the carriers of its
links and vacuum occurrences is the product of the factors of its old occurrences, of the factors
`u_λ` of its links (`eq:link-expansion`) and of the factors `v_𝒞(s(𝒞))` of its vacuum
occurrences (`eq:vacuum-occurrences`), `s(𝒞)` the number of its marked polymers with which `𝒞` is
incompatible. -/
theorem IsValid.sum_termFactor_withCarriers (ht : t.IsValid Inc R IsOld IsVac) :
    ∑ L ∈ t.linkSet.choiceGraphs Prod.fst, ∑ O ∈ t.vacuumSet.choiceGraphs t.vacuumCarriers,
        TermConstituent.termFactor u v φ (t.withCarriers L O).toConstituents =
      (∏ o ∈ t.occurrences, (-φ o.1) ^ o.2 / o.2.factorial) *
        ((∏ l ∈ t.linkSet, u l) *
          ∏ 𝒞 ∈ t.vacuumSet, v (incCount Cubes.ClusterNotSim t.polymers 𝒞) 𝒞) := by
  refine sum_termFactor_withCarriers_eq u v φ (fun L hL O hO ↦ ht.withCarriers hL hO)
    (fun l hl ↦ ?_) fun 𝒞 h𝒞 ↦ ?_
  · obtain ⟨l', hl', rfl⟩ := mem_image.1 hl
    exact ⟨_, ht.carrier_mem_links l' hl'⟩
  · obtain ⟨o, ho, rfl⟩ := mem_image.1 h𝒞
    exact ⟨_, mem_vacuumCarriers.2 (ht.carrier_mem_vacuum o ho)⟩

end PreGroupingTerm

end Step

end CoreLean.WilsonLoop
