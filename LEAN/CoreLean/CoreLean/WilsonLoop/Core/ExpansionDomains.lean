module

public import CoreLean.WilsonLoop.Core.PieceDomains
public import CoreLean.WilsonLoop.Core.WilsonPartFields

/-!
# The domains of the expansions about a body

The pieces of a function of the third configuration on the body `𝖻_X` of a component (Core
`def:wilson-part`, the last paragraph) are formed as those of a term of the label
(`def:term-pieces`), with `D°_1 = 𝖻_X` and with `𝖻_X` in the place of `I_X = X^{∼3}` at each stage.
This file shows that the change of `I_X` does not change the domains, and that without outer
parameters they are the domains `𝖻_X ⊂ 𝖻_X^∼ ⊂ 𝖻_X^{∼2} ⊂ 𝖻_X^{∼3}` of the chain of the body.

## Main definitions

* `Cubes.expansionDomain I D σ`: the domains `D°_{i+1}` of the expansions from any first domain `D`,
  with any inner sets `I`; `Cubes.pieceDomain` is the case of `D_*` and `I_X = X^{∼3}`.

## Main statements

* `Cubes.expansionDomain_congr`: an inner set inside `D` may be replaced by another one inside `D`.
* `Label.enlargeIter_three_subset_bodyCubes`: `X^{∼3} ⊆ 𝖻_X`.
* `Label.AreSmallOld.disjoint_bodyCubes_enlargeIter`: the domains of the body of `X` do not meet
  `X'^{∼3}` for the other components.
* `Label.AreSmallOld.expansionDomain_bodyCubes_empty`: the domains of the body.

## References

* Core `def:term-pieces`(i), `def:wilson-part`, `lem:wilson-part`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

namespace Cubes

variable {m : ℕ} [NeZero m] {κ : Type*} [Fintype κ]

/-- **The domains `D°_{i+1}` of the expansions** (Core `def:term-pieces`(i)) from a first domain
`D`, with the inner sets `I k`: `D°_{i+1} = B_i ∪ ⋃ I_X^∼` with `B_i = (D°_i ∪ σ_i)^∼`, the union
over the `X` whose set `I_X` has a cube in common with `B_i`.  The expansions are counted from
`0`. -/
def expansionDomain (I : κ → Finset (Fin 4 → ZMod m)) (D : Finset (Fin 4 → ZMod m))
    (σ : ℕ → Finset (Fin 4 → ZMod m)) : ℕ → Finset (Fin 4 → ZMod m)
  | 0 => D
  | i + 1 => enlarge (expansionDomain I D σ i ∪ σ i) ∪
      meetingUnion I (fun k ↦ enlarge (I k)) (enlarge (expansionDomain I D σ i ∪ σ i))

variable {X I J : κ → Finset (Fin 4 → ZMod m)} {D : Finset (Fin 4 → ZMod m)}
  {σ : ℕ → Finset (Fin 4 → ZMod m)}

/-- The domains of the pieces of a term: the first one is `D_*`, and `I_X = X^{∼3}`. -/
theorem pieceDomain_eq_expansionDomain (i : ℕ) : pieceDomain X D σ i =
    expansionDomain (fun k ↦ enlargeIter 3 (X k)) (pieceBase X D) σ i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pieceDomain_succ, ih, expansionDomain]

theorem expansionDomain_zero : expansionDomain I D σ 0 = D := rfl

theorem expansionDomain_succ (i : ℕ) : expansionDomain I D σ (i + 1) =
    enlarge (expansionDomain I D σ i ∪ σ i) ∪
      meetingUnion I (fun k ↦ enlarge (I k)) (enlarge (expansionDomain I D σ i ∪ σ i)) :=
  rfl

theorem subset_expansionDomain (i : ℕ) : D ⊆ expansionDomain I D σ i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    exact ih.trans ((subset_union_left.trans (subset_enlarge _)).trans subset_union_left)

/-- **An inner set inside the first domain does not enter the domains**: it may be replaced by
another one inside `D`, as `X^{∼3}` by the body `𝖻_X` in Core `def:wilson-part`. -/
theorem expansionDomain_congr (h : ∀ k, I k = J k ∨ I k ⊆ D ∧ J k ⊆ D) (i : ℕ) :
    expansionDomain I D σ i = expansionDomain J D σ i := by
  have key {I J : κ → Finset (Fin 4 → ZMod m)} (h : ∀ k, I k = J k ∨ I k ⊆ D ∧ J k ⊆ D) (i : ℕ) :
      expansionDomain I D σ i ⊆ expansionDomain J D σ i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hB := enlarge_mono (union_subset_union_left (t := σ i) ih)
      refine union_subset (hB.trans subset_union_left) fun c hc ↦ ?_
      obtain ⟨k, hk, hc⟩ := mem_meetingUnion.1 hc
      obtain hk' | ⟨hI, -⟩ := h k
      · exact mem_union_right _ (mem_meetingUnion.2
          ⟨k, hk' ▸ hk.mono (inter_subset_inter_left hB), hk' ▸ hc⟩)
      · exact mem_union_left _ (enlarge_mono
          ((hI.trans (subset_expansionDomain i)).trans subset_union_left) hc)
  exact (key h i).antisymm (key (fun k ↦ (h k).imp Eq.symm And.symm) i)

end Cubes

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X X' : Finset (C.pi n ℓ.ord_le).Idx} {k l i : ℕ}

/-- **`X^{∼3} ⊆ 𝖻_X`**, with the operation of `π_n` on the left and `𝖻_X = X^{∼2}` with that of
`𝗋_n` (Core `lem:wilson-part`: "`B` contains `I_X` of the original expansion"): three cubes of `π_n`
are shorter than two of `𝗋_n` as soon as `R_n ≥ 2`. -/
theorem enlargeIter_three_subset_bodyCubes (hX : ℓ.IsSmallOld P X) (hR : 2 ≤ C.R n) :
    Cubes.enlargeIter 3 X ⊆ ℓ.bodyCubes X 0 := by
  intro c hc
  obtain ⟨d, hd, hdc⟩ := Cubes.mem_enlargeIter.1 hc
  have hdX : (C.pi n ℓ.ord_le).centre d ∈ (C.pi n ℓ.ord_le).unionSites X :=
    CubeGrid.mem_unionSites.2 (by rwa [CubeGrid.cubeOf_centre])
  rw [← hX.unionSites_cover] at hdX
  refine CubeGrid.mem_meeting_iff_exists_cubeOf_eq.2 ⟨(C.pi n ℓ.ord_le).centre c, ?_, by simp⟩
  rw [componentNbhd, ← hX.unionSites_cover, CubeGrid.enlargeSites_unionSites]
  refine CubeGrid.mem_unionSites.2 (Cubes.mem_enlargeIter.2
    ⟨_, CubeGrid.mem_unionSites.1 hdX, CubeGrid.near_of_dinf_le ?_⟩)
  have h := CubeGrid.near_cubeOf_iff_dinf_centre_le.1
    (((C.pi n ℓ.ord_le).cubeOf_centre d).symm ▸ hdc)
  refine h.trans ?_
  rw [C.r_side, C.pi_side]
  have : C.M * C.L ^ n * 2 ≤ C.M * C.R n * C.L ^ n := by
    rw [mul_right_comm]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hR)
  omega

/-- **The domains of the body of `X` do not meet `X'^{∼3}`** for another component `X'` (Core
`lem:wilson-part`: "is separated from every other inner set"). -/
theorem AreSmallOld.disjoint_bodyCubes_enlargeIter (h𝒳 : ℓ.AreSmallOld P 𝒳) (hX : X ∈ 𝒳)
    (hX' : X' ∈ 𝒳) (hne : X' ≠ X) (hk : k ≤ 3) (hl : l ≤ 3) :
    Disjoint (ℓ.bodyCubes X k) (Cubes.enlargeIter l X') := by
  have hw := P.three_le_width
  have hs := h𝒳 X hX
  have hs' := h𝒳 X' hX'
  refine disjoint_left.2 fun c hc hc' ↦ ?_
  have hx : (C.pi n ℓ.ord_le).centre c ∈ ℓ.bodyDomain X k :=
    CubeGrid.mem_unionSites.2 (by rwa [CubeGrid.cubeOf_centre])
  have hx' : (C.pi n ℓ.ord_le).centre c ∈
      (C.pi n ℓ.ord_le).enlargeSites l ((C.pi n ℓ.ord_le).unionSites X') := by
    rw [CubeGrid.enlargeSites_unionSites]
    exact CubeGrid.mem_unionSites.2 (by rwa [CubeGrid.cubeOf_centre])
  have hx := bodyDomain_subset_componentNbhd hk hx
  have hx' := CubeGrid.enlargeSites_subset_of_dvd (C.pi_side_dvd_r ℓ.ord_le) (k := 3) (by omega) _
    ((C.pi n ℓ.ord_le).enlargeSites_mono_left hl _ hx')
  rw [componentNbhd, ← hs.unionSites_cover, CubeGrid.enlargeSites_unionSites] at hx
  rw [← hs'.unionSites_cover, CubeGrid.enlargeSites_unionSites] at hx'
  exact disjoint_left.1 (hs.free X' hs'.mem_largeComponents hne)
    (Cubes.enlargeIter_mono_left (by omega) _ (CubeGrid.mem_unionSites.1 hx))
    (Cubes.enlargeIter_mono_left (by omega) _ (CubeGrid.mem_unionSites.1 hx'))

theorem bodyCubes_succ : ℓ.bodyCubes X (k + 1) = Cubes.enlarge (ℓ.bodyCubes X k) :=
  Cubes.enlargeIter_succ _ _

variable (ℓ 𝒳 X) in
/-- **The inner sets `I_{X'}` of the expansions about the body of `X`** (Core `def:wilson-part`):
`𝖻_X` for `X` itself, and `X'^{∼3}` for the other components. -/
def bodyInner (Y : 𝒳) : Finset (C.pi n ℓ.ord_le).Idx :=
  if Y.1 = X then ℓ.bodyCubes X 0 else Cubes.enlargeIter 3 Y.1

theorem bodyInner_self (hX : X ∈ 𝒳) : ℓ.bodyInner 𝒳 X ⟨X, hX⟩ = ℓ.bodyCubes X 0 := ite_eq_left rfl

theorem bodyInner_of_ne {Y : 𝒳} (hY : Y.1 ≠ X) : ℓ.bodyInner 𝒳 X Y = Cubes.enlargeIter 3 Y.1 :=
  ite_eq_right hY

/-- **With `𝖻_X` in the place of `X^{∼3}` the domains of the expansions about the body are the
same** (Core `def:wilson-part`, `lem:wilson-part`), whatever the outer parameters. -/
theorem AreSmallOld.expansionDomain_bodyInner (h𝒳 : ℓ.AreSmallOld P 𝒳) (hR : 2 ≤ C.R n)
    (σ : ℕ → Finset (C.pi n ℓ.ord_le).Idx) (i : ℕ) :
    Cubes.expansionDomain (ℓ.bodyInner 𝒳 X) (ℓ.bodyCubes X 0) σ i =
      Cubes.expansionDomain (fun Y : 𝒳 ↦ Cubes.enlargeIter 3 Y.1) (ℓ.bodyCubes X 0) σ i := by
  refine Cubes.expansionDomain_congr (fun Y ↦ ?_) i
  by_cases hY : Y.1 = X
  · refine .inr ⟨(ite_eq_left hY).subset, ?_⟩
    subst hY
    exact enlargeIter_three_subset_bodyCubes (h𝒳 _ Y.2) hR
  · exact .inl (bodyInner_of_ne hY)

/-- **Without outer parameters the domains of the expansions about the body are `𝖻_X^{∼i}`** (Core
`def:wilson-part`): no other component is admitted. -/
theorem AreSmallOld.expansionDomain_bodyCubes_empty (h𝒳 : ℓ.AreSmallOld P 𝒳) (hX : X ∈ 𝒳)
    (hi : i ≤ 3) :
    Cubes.expansionDomain (ℓ.bodyInner 𝒳 X) (ℓ.bodyCubes X 0) (fun _ ↦ ∅) i = ℓ.bodyCubes X i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Cubes.expansionDomain_succ, ih (by omega), union_empty, ← bodyCubes_succ]
    refine union_eq_left.2 fun c hc ↦ ?_
    obtain ⟨Y, hne, hcY⟩ := Cubes.mem_meetingUnion.1 hc
    by_cases h : Y.1 = X
    · rw [bodyCubes_succ]
      rw [bodyInner, ite_eq_left h] at hcY
      exact Cubes.enlarge_mono (Cubes.enlargeIter_mono_left (Nat.zero_le i) _) hcY
    · rw [bodyInner_of_ne h] at hne
      exact absurd (h𝒳.disjoint_bodyCubes_enlargeIter hX Y.2 h hi le_rfl).symm
        (not_disjoint_iff_nonempty_inter.2 hne)

end Label

end CoreLean.WilsonLoop
