module

public import CoreLean.WilsonLoop.Core.TouchComponentFamilies
public import CoreLean.WilsonLoop.Core.ComponentStep
public import CoreLean.WilsonLoop.Core.LabelComponents
public import CoreLean.WilsonLoop.Core.OldOperationMarks
public import CoreLean.WilsonLoop.Core.StepComponents

/-!
# The remaining components of the earlier operations

The condition (iv) of `def:treated-components` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`)
speaks of the small and old components of the orders `h ≤ j < n` which lie in a component `X` of
`Z_n`; `CubeSystem.HasNoRemainingMarks` states it for the marks at the cubes of `𝗌_j` in `X`.  This
file shows that the two are the same.  The components of the order `j` which the operation of this
order has left untreated or made components of the second class, the *remaining* ones, are read from
the index of a term, and one of them which meets a small and old component `X` lies in `X`.

The reason is that the regions of large fields increase with the order.  A step keeps `Z_n`
(`Z_n ⊆ Z_{n+1}`, `def:step-regions`), and an operation removes from it only the components of the
first class (the new label after `lem:r-integrals`), in which the condition (iv) excludes remaining
components.  So the remaining components of the order `j` stay in the region of large fields, and,
being touch-connected, each lies in one component of it.  The Core has the statement inside the proof
of `prop:large-field-factors`, step (2) ("the regions increasing with the order"), not as a lemma.

## Main definitions

* `CoreLean.WilsonLoop.CubeSystem.remainingCubes`: the cubes of `𝗋_j` with a mark of a remaining
  component; its components for the touching are the remaining components of the order `j`.
* `CoreLean.WilsonLoop.CubeSystem.RemainingMarksIn`: the remaining components of the orders `j ≥ H`
  lie in a set, the region `Z_n` of a term in the use below.

## Main statements

* `Label.mem_touchComponents_remainingCubes_operationIndex`: after the operation of the order `n`, the
  components of `remainingCubes` at `n` are the components which the operation may treat and which
  are not of the first class.
* `Label.StepTermIndex.remainingCubes_index`, `Label.remainingCubes_operationIndex_of_lt`: the later
  steps and operations do not change them.
* `Label.StepTermIndex.remainingMarksIn_index`, `Label.remainingMarksIn_operationIndex`: they stay
  in the region of large fields of the terms.
* `Label.IsSmallOld.unionSites_subset_of_isTouchConn`: a touch-connected part of `Z_n` which meets a
  small and old component lies in it.
* `CubeSystem.RemainingMarksIn.unionSites_subset`: a remaining component of the order `j ≥ h` which
  meets a small and old component `X` lies in `X`.
* `CubeSystem.RemainingMarksIn.hasNoRemainingMarks_iff`: the condition on the marks is the condition
  of the Core on the components.

## Implementation notes

* **The orders.**  An operation of the order `i` asks the condition (iv) for the orders `j ≥ h_i`,
  that of the order `n > i` for `j ≥ h_n`.  The statements have a common bound `H` with
  `h_i ≤ H ≤ h_n`, which exists because `h_i = i - N(i) ≤ n - N(n) = h_n`, the depth being
  nonincreasing in the order ([WL] `lem:depth`(i); Core, the remarks after `def:collection`).
* **The condition (iv) in the operation.**  The operation may treat the components of a set `S`
  of small and old components of the label (`Density.rCoreMeanOn`).  That the components of the
  first class have the condition (iv) is a hypothesis of `Label.remainingMarksIn_operationIndex`; it
  holds if `S` is the set of the Core.
* **Orders without an operation.**  Where the operation is not active (`OperationParams.IsActive`)
  no component is small and old, and `h_n ≤ H` is not asked.

## References

* Core, `def:treated-components`, `def:step-regions`, `def:r-operation`, `lem:operation-gluing`,
  the proof of `prop:large-field-factors`; [WL] `lem:depth`(i).
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Cubes CubeGrid

variable {N : ℕ}

/-! ### Connected parts of the region of large fields -/

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The cover by cubes of `𝗋_n` of a small and old component adds no site.** -/
theorem unionSites_cover (hX : ℓ.IsSmallOld P X) :
    (C.r n ℓ.ord_le).unionSites (cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X) =
      (C.pi n ℓ.ord_le).unionSites X := by
  rw [← unionSites_refine (C.pi_side_dvd_r ℓ.ord_le), hX.refine_cover]

/-- A small and old component as a union of cubes of `𝗋_n` is touch-connected. -/
theorem isTouchConn_cover (hX : ℓ.IsSmallOld P X) :
    Cubes.IsTouchConn (cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X) :=
  (isTouchConn_of_mem_largeComponents hX.mem_largeComponents).cover (C.pi_side_dvd_r ℓ.ord_le)

/-- **A small and old component lies in a cube of `100` cubes of `𝗋_n` per side** (Core,
`def:treated-components`(i)), as a union of cubes of `𝗋_n`. -/
theorem isSmall_cover (hX : ℓ.IsSmallOld P X) :
    IsSmall 100 (cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X) := by
  have h := hX.inCube
  rw [← hX.unionSites_cover,
    CubeSystem.inCube_iff_isSmall ℓ.ord_le (isUnion_unionSites _)] at h
  rwa [inner_unionSites] at h

/-- **A small and old component is a component in the grid `𝗋_n`** of every union of cubes between
it and the cover of `Z_n`, by the freeness (v). -/
theorem cover_mem_touchComponents (hX : ℓ.IsSmallOld P X) {W : Finset (C.r n ℓ.ord_le).Idx}
    (hXW : cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X ⊆ W)
    (hW : W ⊆ cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) (ℓ.largeCubes n ℓ.ord_le)) :
    cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X ∈ touchComponents W := by
  refine mem_touchComponents_of_forall_mem_enlarge_iff
    (by rw [isTouchConn_iff_touchComponents_eq.1 hX.isTouchConn_cover, mem_singleton])
    fun c hc ↦ ⟨fun h ↦ hXW h, fun h ↦ ?_⟩
  obtain ⟨d, hd, rfl⟩ := mem_cover.1 (hW h)
  have hd' := self_mem_touchComponent hd
  by_cases he : touchComponent (ℓ.largeCubes n ℓ.ord_le) d = X
  · exact mem_cover.2 ⟨d, he ▸ hd', rfl⟩
  · exact (disjoint_left.1 (hX.free _ (mem_touchComponents.2 ⟨d, hd, rfl⟩) he)
      (enlargeIter_mono_left (by omega : 1 ≤ 2 * P.width + 2) _ hc)
      (subset_enlargeIter _ _ (mem_cover.2 ⟨d, hd', rfl⟩))).elim

/-- **A touch-connected part of `Z_n` which meets a small and old component lies in it**, for the
cubes of
a grid which refines `𝗋_n`. -/
theorem unionSites_subset_of_isTouchConn (hX : ℓ.IsSmallOld P X) {g : CubeGrid C.size}
    (hg : g.side ∣ (C.r n ℓ.ord_le).side) {Y : Finset g.Idx} (hY : IsTouchConn Y)
    (hYZ : g.unionSites Y ⊆ ℓ.Z n)
    (hYX : ¬Disjoint (g.unionSites Y) ((C.pi n ℓ.ord_le).unionSites X)) :
    g.unionSites Y ⊆ (C.pi n ℓ.ord_le).unionSites X := by
  have hπ := C.pi_side_dvd_r ℓ.ord_le
  obtain ⟨x, hxY, hxX⟩ := not_disjoint_iff.1 hYX
  have hcov : cover g (C.r n ℓ.ord_le) Y ⊆
      cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) (ℓ.largeCubes n ℓ.ord_le) := by
    rw [cover_subset_iff_unionSites hg]
    refine hYZ.trans ?_
    conv_lhs => rw [← (ℓ.isUnion_Z le_rfl).unionSites_inner]
    exact unionSites_subset_cover hπ _
  rw [← hX.unionSites_cover, ← cover_subset_iff_unionSites hg]
  exact (hY.cover hg).subset_of_mem_touchComponents hcov (hX.cover_mem_touchComponents
    (cover_mono (subset_of_mem_touchComponents hX.mem_largeComponents)) Subset.rfl)
    ⟨_, mem_inter.2 ⟨mem_unionSites.1 (unionSites_subset_cover hg Y hxY),
      mem_unionSites.1 (unionSites_subset_cover hπ X hxX)⟩⟩

end Label.IsSmallOld

/-! ### The remaining components of an index -/

namespace CubeSystem

variable {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {A : Type} {a₀ : A}

open Classical in
/-- **The cubes of `𝗋_j` in the remaining components of the order `j`** of an index `𝔥` (Core,
`def:treated-components`(iv)): those with a cube of `𝗌_j` which has the mark of a component left
untreated or made a component of the second class by the operation of the order `j`.  The remaining
components of the order `j` are the components of this union for the touching
(`Label.mem_touchComponents_remainingCubes_operationIndex`). -/
noncomputable def remainingCubes (m : Density.OperationMarks A a₀) (𝔥 : C.HistorySlot n hn → A)
    (j : ℕ) (hj : j ≤ C.k) : Finset (C.r j hj).Idx :=
  univ.filter fun c ↦ ∃ q : C.HistorySlot n hn,
    (q.1 : ℕ) + 1 = j ∧ q.sites ⊆ (C.r j hj).sites c ∧ m.IsRemaining (𝔥 q)

/-- **The remaining components of the orders `j ≥ H` of an index `𝔥` lie in the set `Z`**, the
region `Z_n` of large fields of a term. -/
def RemainingMarksIn (m : Density.OperationMarks A a₀) (H : ℕ) (𝔥 : C.HistorySlot n hn → A)
    (Z : Finset (Site C.size)) : Prop :=
  ∀ j (hj : j ≤ C.k), H ≤ j → (C.r j hj).unionSites (C.remainingCubes m 𝔥 j hj) ⊆ Z

variable {m : Density.OperationMarks A a₀} {P : OperationParams} {H : ℕ}
  {𝔥 : C.HistorySlot n hn → A} {Z : Finset (Site C.size)} {j : ℕ} {hj : j ≤ C.k}

theorem mem_remainingCubes {c : (C.r j hj).Idx} : c ∈ C.remainingCubes m 𝔥 j hj ↔
    ∃ q : C.HistorySlot n hn, (q.1 : ℕ) + 1 = j ∧ q.sites ⊆ (C.r j hj).sites c ∧
      m.IsRemaining (𝔥 q) := by
  classical
  simp [remainingCubes]

/-- The cube of a slot of the order `j` lies in a cube of `𝗋_j`. -/
theorem HistorySlot.exists_sites_subset (q : C.HistorySlot n hn) (hq : (q.1 : ℕ) + 1 = j) :
    ∃ c : (C.r j hj).Idx, q.sites ⊆ (C.r j hj).sites c := by
  subst hq
  refine ⟨CubeGrid.parent _ _ q.2, fun x hx ↦ ?_⟩
  rw [mem_sites, ← mem_sites.1 hx, parent_cubeOf (C.s_side_dvd_r hj)]

/-- There are no remaining components of an order above the order of the index. -/
theorem remainingCubes_of_lt (h : n < j) : C.remainingCubes m 𝔥 j hj = ∅ := by
  refine eq_empty_of_forall_notMem fun c hc ↦ ?_
  obtain ⟨q, hq, -⟩ := mem_remainingCubes.1 hc
  have := q.1.isLt
  omega

/-- The density `ϱ₀` has no remaining components. -/
theorem remainingMarksIn_zero {h0 : 0 ≤ C.k} {𝔥 : C.HistorySlot 0 h0 → A} :
    C.RemainingMarksIn m H 𝔥 Z := fun j hj _ ↦ by
  have : C.remainingCubes m 𝔥 j hj = ∅ :=
    eq_empty_of_forall_notMem fun c hc ↦ (mem_remainingCubes.1 hc).choose.1.elim0
  simp [this]

namespace RemainingMarksIn

/-- The condition on fewer orders and for a larger set is weaker. -/
theorem mono {H' : ℕ} {Z' : Finset (Site C.size)} (h : C.RemainingMarksIn m H 𝔥 Z) (hH : H ≤ H')
    (hZ : Z ⊆ Z') : C.RemainingMarksIn m H' 𝔥 Z' :=
  fun j hj hHj ↦ (h j hj (hH.trans hHj)).trans hZ

variable {ℓ : Label C n} {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔥 : C.HistorySlot n ℓ.ord_le → A}

/-- **A remaining component of the order `j` which meets a small and old component `X` lies in
`X`** (Core, `def:treated-components`(iv); the proof of `prop:large-field-factors`, step (2)): it is
a touch-connected part of `Z_n`. -/
theorem unionSites_subset (h : C.RemainingMarksIn m H 𝔥 (ℓ.Z n)) (hX : ℓ.IsSmallOld P X)
    (hH : H ≤ j) (hjn : j ≤ n) {Y : Finset (C.r j hj).Idx}
    (hY : Y ∈ touchComponents (C.remainingCubes m 𝔥 j hj))
    (hYX : ¬Disjoint ((C.r j hj).unionSites Y) ((C.pi n ℓ.ord_le).unionSites X)) :
    (C.r j hj).unionSites Y ⊆ (C.pi n ℓ.ord_le).unionSites X :=
  hX.unionSites_subset_of_isTouchConn (C.r_side_dvd_r_of_le hjn ℓ.ord_le)
    (isTouchConn_of_mem_touchComponents hY)
    ((unionSites_mono (subset_of_mem_touchComponents hY)).trans (h j hj hH)) hYX

/-- **The condition (iv) of `def:treated-components`** (Core) for a small and old component `X`:
its form on the marks (`CubeSystem.HasNoRemainingMarks`) says that no remaining component of an
order `h ≤ j < n` lies in `X`. -/
theorem hasNoRemainingMarks_iff (h : C.RemainingMarksIn m H 𝔥 (ℓ.Z n)) (hH : H ≤ P.oldOrder n)
    (hX : ℓ.IsSmallOld P X) : C.HasNoRemainingMarks m P X 𝔥 ↔
      ∀ j (hj : j ≤ C.k), P.oldOrder n ≤ j → j < n →
        ∀ Y ∈ touchComponents (C.remainingCubes m 𝔥 j hj),
          ¬(C.r j hj).unionSites Y ⊆ (C.pi n ℓ.ord_le).unionSites X := by
  constructor
  · intro hiv j hj hhj hjn Y hY hYX
    obtain ⟨c, hc⟩ := nonempty_of_mem_touchComponents hY
    obtain ⟨q, rfl, hqc, hq⟩ := mem_remainingCubes.1 (subset_of_mem_touchComponents hY hc)
    exact hiv q ((hqc.trans fun x hx ↦ mem_unionSites.2 (by rwa [mem_sites.1 hx])).trans hYX)
      hhj hjn hq
  · intro hiv q hqX hhj hjn hq
    obtain ⟨c, hqc⟩ := q.exists_sites_subset (hj := q.succ_le) rfl
    have hc : c ∈ C.remainingCubes m 𝔥 _ q.succ_le := mem_remainingCubes.2 ⟨q, rfl, hqc, hq⟩
    have hY := mem_touchComponents.2 ⟨c, hc, rfl⟩
    obtain ⟨x, hx⟩ := q.sites_nonempty
    refine hiv _ q.succ_le hhj hjn _ hY (h.unionSites_subset hX (hH.trans hhj) hjn.le hY
      (not_disjoint_iff.2 ⟨x, mem_unionSites.2 ?_, hqX hx⟩))
    rw [mem_sites.1 (hqc hx)]
    exact self_mem_touchComponent hc

end RemainingMarksIn

end CubeSystem

/-! ### The remaining components after an operation and after a step -/

namespace Label

variable {C : CubeSystem} {n : ℕ} {A : Type} {a₀ : A} {m : Density.OperationMarks A a₀}

section Operation

variable {hn : n ≤ C.k} {P : OperationParams} {ℓ : Label C n} {𝔥 : C.HistorySlot n hn → A}
  {S : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {p : ℓ.Orientations S × ℓ.SmallOldChoice P S}

/-- **An operation of the order `n` does not change the remaining components of the orders
`j < n`.** -/
theorem remainingCubes_operationIndex_of_lt {j : ℕ} {hj : j ≤ C.k} (hjn : j < n) :
    C.remainingCubes m (ℓ.operationIndex m 𝔥 p) j hj = C.remainingCubes m 𝔥 j hj := by
  ext c
  simp only [CubeSystem.mem_remainingCubes]
  refine exists_congr fun q ↦ and_congr_right fun hq ↦ ?_
  rw [operationIndex_of_forall_not fun X _ hq' ↦ absurd hq' (by omega)]

variable (hS : S ⊆ ℓ.smallOldComponents P) (h𝔥 : m.PlainAt 𝔥)

include hS h𝔥

/-- The cubes of `𝗋_n` in the remaining components of the operation of the order `n`. -/
theorem mem_remainingCubes_operationIndex {c : (C.r n hn).Idx} :
    c ∈ C.remainingCubes m (ℓ.operationIndex m 𝔥 p) n hn ↔
      ∃ X ∈ S, X ∉ p.2.choice.first ∧ c ∈ cover (C.pi n hn) (C.r n hn) X := by
  rw [CubeSystem.mem_remainingCubes]
  constructor
  · rintro ⟨q, hq, hqc, hr⟩
    obtain ⟨X, hX, hqX, hXf⟩ := (isRemaining_operationIndex_iff hS h𝔥 hq).1 hr
    obtain ⟨x, hx⟩ := q.sites_nonempty
    refine ⟨X, hX, hXf, ?_⟩
    rw [← mem_sites.1 (hqc hx)]
    exact mem_unionSites.1 (unionSites_subset_cover (C.pi_side_dvd_r hn) X (hqX hx))
  · rintro ⟨X, hXS, hXf, hc⟩
    have hX := mem_smallOldComponents.1 (hS hXS)
    obtain ⟨q, hq, hcq⟩ := C.exists_slot_of_site hn hX.one_le ((C.r n hn).centre c)
    have hcX : (C.r n hn).centre c ∈ (C.pi n hn).unionSites X := by
      rw [← hX.unionSites_cover]
      exact mem_unionSites.2 (by rwa [cubeOf_centre])
    have hqc : q.sites ⊆ (C.r n hn).sites c := by
      refine (CubeSystem.HistorySlot.sites_subset_iff_of_mem hcq fun x hx ↦ ?_).2
        (centre_mem_sites c)
      rw [mem_sites.1 hx]
    have hqX := (CubeSystem.HistorySlot.sites_subset_iff_of_mem hcq hX.isUnion_r).2 hcX
    exact ⟨q, hq, hqc, (isRemaining_operationIndex_iff hS h𝔥 hq).2 ⟨X, hXS, hqX, hXf⟩⟩

/-- **The remaining components of the operation of the order `n`** (Core,
`def:treated-components`(iv)): the components of `CubeSystem.remainingCubes` at the order `n` are
the components which the operation may treat and which are untreated or of the second class. -/
theorem mem_touchComponents_remainingCubes_operationIndex {Y : Finset (C.r n hn).Idx} :
    Y ∈ touchComponents (C.remainingCubes m (ℓ.operationIndex m 𝔥 p) n hn) ↔
      ∃ X ∈ S, X ∉ p.2.choice.first ∧ cover (C.pi n hn) (C.r n hn) X = Y := by
  have key : ∀ X ∈ S, X ∉ p.2.choice.first →
      cover (C.pi n hn) (C.r n hn) X ∈
        touchComponents (C.remainingCubes m (ℓ.operationIndex m 𝔥 p) n hn) := fun X hX hXf ↦ by
    refine (mem_smallOldComponents.1 (hS hX)).cover_mem_touchComponents
      (fun c hc ↦ (mem_remainingCubes_operationIndex hS h𝔥).2 ⟨X, hX, hXf, hc⟩) fun c hc ↦ ?_
    obtain ⟨X', hX', -, hc⟩ := (mem_remainingCubes_operationIndex hS h𝔥).1 hc
    exact cover_mono (subset_of_mem_touchComponents
      (mem_smallOldComponents.1 (hS hX')).mem_largeComponents) hc
  constructor
  · intro hY
    obtain ⟨c, hc⟩ := nonempty_of_mem_touchComponents hY
    obtain ⟨X, hX, hXf, hcX⟩ :=
      (mem_remainingCubes_operationIndex hS h𝔥).1 (subset_of_mem_touchComponents hY hc)
    exact ⟨X, hX, hXf, ((touchComponent_eq_iff (key X hX hXf)).2 hcX).symm.trans
      ((touchComponent_eq_iff hY).2 hc)⟩
  · rintro ⟨X, hX, hXf, rfl⟩
    exact key X hX hXf

/-- **The remaining components stay in the region of large fields under an operation** (Core, the
new label after `lem:r-integrals`): the operation of the order `n` removes from `Z_n` the components
of the first class only.  They contain no remaining component of an order `h ≤ j < n`, by the
condition (iv) of `def:treated-components`. -/
theorem remainingMarksIn_operationIndex {H : ℕ} (hH : P.IsActive C n → P.oldOrder n ≤ H)
    (h : C.RemainingMarksIn m H 𝔥 (ℓ.Z n))
    (hiv : ∀ X ∈ p.2.choice.first, C.HasNoRemainingMarks m P X 𝔥)
    (hLR : 27 < C.L * C.R n) :
    C.RemainingMarksIn m H (ℓ.operationIndex m 𝔥 p)
      ((ℓ.rLabel p.2.choice hLR).Z n) := by
  intro j hj hHj x hx
  have hx := mem_unionSites.1 hx
  rw [rLabel_Z_self, mem_sdiff, RChoice.mem_firstRegion]
  rcases lt_trichotomy j n with hjn | rfl | hjn
  · rw [remainingCubes_operationIndex_of_lt hjn] at hx
    refine ⟨h j hj hHj (mem_unionSites.2 hx), ?_⟩
    rintro ⟨X, hXf, hxX⟩
    have hX := p.2.treatsSmallOld X (p.2.choice.first_subset hXf)
    obtain ⟨q, rfl, hqx, hq⟩ := CubeSystem.mem_remainingCubes.1 hx
    exact hiv X hXf q (hqx.trans (hX.isUnion_r.of_dvd (C.r_side_dvd_r_of_le hjn.le hn) x hxX))
      ((hH hX.isActive).trans hHj) hjn hq
  · obtain ⟨X, hXS, hXf, hxX⟩ := (mem_remainingCubes_operationIndex hS h𝔥).1 hx
    have hX := mem_smallOldComponents.1 (hS hXS)
    have hxX : x ∈ (C.pi j hn).unionSites X := hX.unionSites_cover ▸ mem_unionSites.2 hxX
    refine ⟨hX.unionSites_subset_Z hxX, ?_⟩
    rintro ⟨X', hX', hxX'⟩
    exact hXf (hX.eq_of_mem (p.2.treatsSmallOld X' (p.2.choice.first_subset hX')) hxX hxX' ▸ hX')
  · rw [CubeSystem.remainingCubes_of_lt hjn] at hx
    exact absurd hx (notMem_empty _)

end Operation

end Label

namespace Label.StepTermIndex

variable {C : CubeSystem} {n : ℕ} {A : Type} {a₀ : A} {m : Density.OperationMarks A a₀}
  {hk : n < C.k} {ℓ : Label C n} {s : Density.StepMarks A a₀} {𝔥 : C.HistorySlot n hk.le → A}
  {p : ℓ.StepTermIndex hk}

/-- **A step does not change the remaining components of the earlier orders and has none of its
own**, if its marks are without marks of an operation. -/
theorem remainingCubes_index (hs : ∀ b, s.mark b ∈ m.plain) {j : ℕ} {hj : j ≤ C.k} :
    C.remainingCubes m (p.index s 𝔥) j hj = C.remainingCubes m 𝔥 j hj := by
  ext c
  simp only [CubeSystem.mem_remainingCubes]
  constructor
  · rintro ⟨⟨i, b⟩, hq, hqc, hr⟩
    induction i using Fin.lastCases with
    | last =>
      exact absurd ((p.index_last s 𝔥 b) ▸ hr)
        (Density.OperationMarks.not_isRemaining_of_mem_plain (hs _))
    | cast i => exact ⟨⟨i, b⟩, hq, hqc, (p.index_castSucc s 𝔥 ⟨i, b⟩) ▸ hr⟩
  · rintro ⟨q, hq, hqc, hr⟩
    exact ⟨q.castSucc, hq, hqc, (p.index_castSucc s 𝔥 q).symm ▸ hr⟩

/-- **The remaining components stay in the region of large fields under a step**: `Z_n ⊆ Z_{n+1}`
(Core, `def:step-regions`, `Label.Z_subset_Z_step`). -/
theorem remainingMarksIn_index (hs : ∀ b, s.mark b ∈ m.plain) {H : ℕ}
    (h : C.RemainingMarksIn m H 𝔥 (ℓ.Z n)) (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) :
    C.RemainingMarksIn m H (p.index s 𝔥) ((ℓ.step σ hLR).Z (n + 1)) :=
  CubeSystem.RemainingMarksIn.mono
    (fun j hj hHj ↦ by rw [remainingCubes_index hs]; exact h j hj hHj)
    le_rfl (Label.Z_subset_Z_step σ hLR)

end Label.StepTermIndex

end CoreLean.WilsonLoop
