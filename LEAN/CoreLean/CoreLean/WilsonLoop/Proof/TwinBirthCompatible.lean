module

public import CoreLean.WilsonLoop.Core.BoxUnion
public import CoreLean.WilsonLoop.Core.QuietComponents
public import CoreLean.WilsonLoop.Core.ReplayedTermsBirth
public import CoreLean.WilsonLoop.Proof.HistoryMarkReading

/-!
# The same components are marked for treatment in the twin

In [WL] `lem:matched-decomposition` the twin skips the operations of old order below two.
For a later active operation we compare the tests of Core `def:treated-components` on the
fresh labels. Work backwards through the window of the tests. A remaining skipped region
prevents selection in the original by (iv). In the twin, fusion forces a disconnected
large field at the order of the region. Without fusion, a nonempty predecessor and the
box at the next order would witness fusion. Thus neither label can select such a component.
On every other candidate the two labels and remaining marks agree where the tests read them.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop


open Cubes CubeGrid CubeSystem Density

variable {C : CubeSystem} {m n j : ℕ} {hm : m ≤ C.k} {hn : n ≤ C.k}
  {ℓ ℓ' : Label C m} {Q : OperationParams} {X : Finset (C.pi m hm).Idx}
  {M M' : C.HistorySlot m hm → HistoryMark} {T : C.HistorySlot n hn → HistoryMark}
  {O : Set ℕ} {P : ℕ → OperationParams} {Z : Finset (Site C.size)}

/-- The small and old test only needs the sets in the component during the window,
and the final large fields (Core `def:treated-components`(i)–(iii),(v)). -/
theorem Label.IsSmallOld.of_window (hu : ℓ.IsSmallOld Q X) (ht : ℓ'.Z m = ℓ.Z m)
    (hz : ∀ j, Q.oldOrder m ≤ j → j ≤ m →
      ℓ'.Z j ∩ (C.pi m hm).unionSites X = ℓ.Z j ∩ (C.pi m hm).unionSites X)
    (ho : ∀ j, Q.oldOrder m < j → j ≤ m → ∀ y ∈ (C.pi m hm).unionSites X, y ∈ ℓ'.Ω j ↔ y ∈ ℓ.Ω j)
    (hs : ∀ j, Q.oldOrder m < j → j ≤ m →
      ℓ'.S j ∩ (C.pi m hm).unionSites X = ℓ.S j ∩ (C.pi m hm).unionSites X) :
    ℓ'.IsSmallOld Q X := by
  have hc : ℓ'.largeComponents = ℓ.largeComponents := by
    rw [Label.largeComponents, Label.largeComponents, Label.largeCubes, Label.largeCubes, ht]
  refine
    { mem_largeComponents := hc.symm ▸ hu.mem_largeComponents
      isActive := hu.isActive
      inCube := hu.inCube
      inShortBox := hu.inShortBox
      isBox_inter := fun j hj hn ↦ by rw [hz j hj hn]; exact hu.isBox_inter j hj hn
      inCube_inter := fun j hj hn ↦ by rw [hz j hj hn]; exact hu.inCube_inter j hj hn
      free := fun X' hX' hne ↦ hu.free _ (hc ▸ hX') hne
      sdiff_Ω := fun j hj hn ↦ ?_
      Z_inter := fun j hj hn ↦ ?_
      S_inter := fun j hj hn ↦ ?_ }
  · rw [Label.oldNbhd_congr hn hn (hz j hj hn.le), ← hu.sdiff_Ω j hj hn]
    ext x
    simp only [mem_sdiff]
    exact and_congr_right fun hx ↦ not_congr (ho _ (Nat.succ_le_succ hj) hn x hx)
  · rw [Label.oldNbhd_congr hn hn (hz j hj hn.le), ← hu.Z_inter j hj hn,
      hz _ (hj.trans j.le_succ) hn]
  · rw [hs _ (Nat.succ_le_succ hj) hn, hu.S_inter j hj hn]
    have hd := C.r_side_dvd_r_of_le (Nat.succ_le_of_lt hn) hm
    ext x
    simp only [mem_inter, mem_sdiff, shrinkSites, mem_unionSites (g := C.r (j + 1) _),
      mem_shrink]
    refine and_congr_right fun hx ↦ and_congr (ho _ (Nat.succ_le_succ hj) hn x hx).symm
      (not_congr (forall₂_congr fun c hxc ↦ ?_))
    rw [mem_inner, mem_inner]
    refine forall₂_congr fun y hy ↦ ?_
    by_cases h : y ∈ ℓ.Z m
    · apply (ho _ (Nat.succ_le_succ hj) hn y (hu.mem_unionSites_of_near hx h ?_)).symm
      rw [← parent_cubeOf hd x, ← parent_cubeOf hd y, mem_sites.1 hy]
      exact (Near.parent hd hxc).mono one_le_two
    · have h' : y ∉ ℓ'.Z m := ht.symm ▸ h
      exact iff_of_true (ℓ.Λ_subset_Ω _ (ℓ.Λ_anti hn (notMem_compl.1 h)))
        (ℓ'.Λ_subset_Ω _ (ℓ'.Λ_anti hn (notMem_compl.1 h')))

/-- Sites of a box in a step region all belong to the same component of meeting
cubes (Core `def:treated-components`(ii)). -/
private theorem box_in_component {g : CubeGrid C.size} {B : Finset (Site C.size)}
    (hb : IsBox B) (hsub : B ⊆ Z) {x y : Site C.size} (hx : x ∈ B) (hy : y ∈ B) :
    ∃ A ∈ touchComponents (g.meeting Z), x ∈ g.unionSites A ∧ y ∈ g.unionSites A := by
  obtain ⟨A, hA, h⟩ := exists_mem_touchComponents
    (mem_unionSites.1 (g.subset_unionSites_meeting Z (hsub hx)))
  refine ⟨A, hA, mem_unionSites.2 h, ?_⟩
  have hc : IsTouchClosed (B ∩ g.unionSites A) B := by
    refine ⟨inter_subset_left, fun u hu v hv huv ↦ mem_inter.2 ⟨hv, mem_unionSites.2 ?_⟩⟩
    exact (isTouchClosed_of_mem_touchComponents hA).mem_of_touch
      (mem_unionSites.1 (mem_inter.1 hu).2)
      (mem_unionSites.1 (g.subset_unionSites_meeting Z (hsub hv))) (near_cubeOf_of_dinf_le huv)
  exact (mem_inter.1 ((hc.eq_of_isBox hb ⟨x, mem_inter.2 ⟨hx, mem_unionSites.2 h⟩⟩).symm ▸
    hy : y ∈ B ∩ g.unionSites A)).2

variable (hw : RetainsWindow (Q.oldOrder m) M ℓ)
    (he : ∀ j < m, markAt M j = markAt T j)
    (hst : stepSites M m = stepSites T m)
    (hr : RecordsBirths P T Z)
    (h2 : 2 ≤ Q.oldOrder m) (hmn : m ≤ n)
    (hmO : m ∉ O) (hb : ∀ y, birthMap T O y ≤ m)
    (ha : ℓ.AgreeAbove (birthMap T O) O (birthExceptions T O) ℓ')
    (ht : ℓ'.IsTrivialBelowAt (birthMap T O))

include hw he h2 hmO hb in
/-- If a large field is still unborn and no later remaining region meets the
component, its birth comes from an unfused region at this order
([WL] `lem:matched-decomposition`). -/
private theorem late_birth {i : ℕ} (hj : j ≤ m) (hh : Q.oldOrder m ≤ j)
    (hd : ∀ k (hk : k < m), j < k → k ∈ O →
      Disjoint ((C.pi m hm).unionSites X)
        ((C.r k (hk.le.trans hm)).unionSites (C.remainingCubes .historyMark T k (hk.le.trans hm))))
    {y : Site C.size} (hy : y ∈ (C.pi m hm).unionSites X) (hz : y ∈ ℓ.Z j)
    (hi : j ≤ i) (hlt : i < birthMap T O y) :
    i = j ∧ j ∈ O ∧ ∃ E ∈ touchComponents (C.remainingCubes .historyMark T j (hj.trans hm)),
      y ∈ (C.r j (hj.trans hm)).unionSites E ∧ ¬Fuses T j ((C.r j (hj.trans hm)).unionSites E) := by
  obtain h | ⟨k, hk, ho, E, hE, hyE, h⟩ := lt_birthMap_iff.1 hlt
  · exact (h.not_ge (h2.trans (hh.trans hi))).elim
  have hik := Nat.le_of_lt_succ (h.trans_le birthOrder_le_succ)
  have hkm := lt_of_le_of_ne
    (le_birthOrder.trans ((hE.birthOrder_le_birthMap hk ho hyE).trans (hb y)))
    (ne_of_mem_of_not_mem ho hmO)
  have hjk := hi.trans hik
  rcases hE with rfl | ⟨_, A, hA, rfl⟩
  · have hy' := (mem_sdiff.1 ((hw k hkm.le (hh.trans hjk)).1 (ℓ.Z_mono hjk hz))).2
    rw [mem_firstSites, he k hkm, ← mem_firstSites] at hy'
    contradiction
  rcases hjk.eq_or_lt with rfl | hjk
  · refine ⟨hik.antisymm hi, ho, A, hA, hyE, fun hf ↦ ?_⟩
    rw [birthOrder_of_fuses hf] at h
    exact h.not_ge hi
  exact (disjoint_left.1 (hd k hkm hjk ho) hy
    (unionSites_mono (subset_of_mem_touchComponents hA) hyE)).elim

include hw he hst hr h2 hmn hmO hb ha ht in
/-- A remaining young mark excludes a small and old component in the replay.
Fusion is detected by the box at the next order, and precludes a box at the
current order ([WL] `lem:matched-decomposition`, Core `def:treated-components`). -/
private theorem no_young_overlap (hu : ℓ'.IsSmallOld Q X) :
    ∀ j (hj : j < m), Q.oldOrder m ≤ j → j ∈ O →
      Disjoint ((C.pi m hm).unionSites X)
        ((C.r j (hj.le.trans hm)).unionSites
          (C.remainingCubes .historyMark T j (hj.le.trans hm))) := by
  intro j hj
  generalize hd : m - j = d
  induction d using Nat.strong_induction_on generalizing j with
  | ind d ih =>
    intro hh ho
    have hs : ∀ k ≤ m, stepSites M k = stepSites T k := by
      intro k hk
      rcases hk.eq_or_lt with rfl | h
      · exact hst
      ext y
      rw [mem_stepSites, mem_stepSites, he k h]
    have hfirst : firstSites M j = firstSites T j := by
      ext y
      rw [mem_firstSites, mem_firstSites, he j hj]
    have hwin := hw j hj.le hh
    rw [remainingCubes_congr (he j hj), hs j hj.le, hs _ hj, hfirst] at hwin
    obtain ⟨hsub, hrem, hf⟩ := hwin
    have hlate := fun {i y} ↦ late_birth (X := X) (i := i) (y := y) hw he h2 hmO hb
      hj.le hh (fun k hk hjk ↦ ih (m - k) (by omega) k hk rfl (hh.trans hjk.le))
    refine disjoint_left.2 fun y hy hyr ↦ ?_
    have hyz := hrem hyr
    obtain ⟨E, hE, hyE⟩ := exists_mem_touchComponents (mem_unionSites.1 hyr)
    let g := C.r j (hj.le.trans hm)
    have hB : BirthRegion T j (g.unionSites E) := .inr ⟨_, E, hE, rfl⟩
    have hEY := hu.unionSites_subset_of_isTouchConn (C.r_side_dvd_r_of_le hj.le hm)
      (isTouchConn_of_mem_touchComponents hE) ((unionSites_mono
        (subset_of_mem_touchComponents hE)).trans (hrem.trans
          ((ℓ.Z_mono hj.le).trans (ha.Z_eq hb).symm.subset)))
      (not_disjoint_iff.2 ⟨y, mem_unionSites.2 hyE, hy⟩)
    by_cases hfu : Fuses T j (g.unionSites E)
    · -- Both sides of a fusion are already born at j.
      obtain ⟨_, A, hA, hx, hz⟩ := hfu
      obtain ⟨x, hxA, hx⟩ := not_disjoint_iff.1 hx
      obtain ⟨z, hzA, hz⟩ := not_disjoint_iff.1 hz
      obtain ⟨hxs, hxE⟩ := mem_inter.1 hx
      obtain ⟨hzs, hzE⟩ := mem_sdiff.1 hz
      obtain ⟨hAz, hp⟩ := hf hj A hA (not_disjoint_iff.2
        ⟨x, hxA, unionSites_mono (subset_of_mem_touchComponents hE) hxE⟩)
      have hAY := hu.unionSites_subset_of_isTouchConn (C.r_side_dvd_r_of_le hj hm)
        (isTouchConn_of_mem_touchComponents hA)
        (hAz.trans ((ℓ.Z_mono hj).trans (ha.Z_eq hb).symm.subset))
        (not_disjoint_iff.2 ⟨x, hxA, hEY hxE⟩)
      let B := ℓ'.Z j ∩ (C.pi m hm).unionSites X
      have hmem : ∀ w ∈ (C.r (j + 1) (hj.trans_le hm)).unionSites A,
          w ∈ stepSites T j \ firstSites T j → w ∈ B := by
        intro w hwA hws
        have hwz := hp (mem_inter.2 ⟨hws, hwA⟩)
        refine mem_inter.2 ⟨mem_compl.2 (fun h ↦ mem_compl.1 hwz
          ((ha.mem_Λ_iff j w ?_).1 h)), hAY hwA⟩
        by_contra! hlt
        obtain ⟨_, _, F, hF, hwF, hnf⟩ := hlate (hAY hwA) hwz le_rfl hlt
        have hxF : x ∈ g.unionSites F := by
          by_contra hnF
          exact hnf ⟨_, A, hA, not_disjoint_iff.2 ⟨w, hwA, mem_inter.2 ⟨hws, hwF⟩⟩,
            not_disjoint_iff.2 ⟨x, hxA, mem_sdiff.2 ⟨hxs, hnF⟩⟩⟩
        have heq := ((touchComponent_eq_iff hF).2 (mem_unionSites.1 hxF)).symm.trans
          ((touchComponent_eq_iff hE).2 (mem_unionSites.1 hxE))
        subst F
        exact hnf ⟨_, A, hA, not_disjoint_iff.2 ⟨x, hxA, hx⟩, not_disjoint_iff.2 ⟨z, hzA, hz⟩⟩
      have hc : IsTouchClosed (B ∩ g.unionSites E) B := by
        refine ⟨inter_subset_left, fun u hu v hv huv ↦ mem_inter.2 ⟨hv, ?_⟩⟩
        exact (hr.free j (hj.le.trans hmn) _ hB u (mem_inter.1 hu).2).2 v
          (mem_sdiff.1 (hsub (ha.Z_subset ht hj.le (mem_inter.1 hv).1))).1
          ((near_cubeOf_of_dinf_le (g := g) huv).mono one_le_two)
      have heq := hc.eq_of_isBox (hu.isBox_inter j hh hj.le)
        ⟨x, mem_inter.2 ⟨hmem x hxA hxs, hxE⟩⟩
      exact hzE (mem_inter.1 (heq.symm ▸ hmem z hzA hzs : z ∈ B ∩ g.unionSites E)).2
    · -- A predecessor in the twin would join E to a different survivor at j+1.
      obtain ⟨x, hx⟩ := hu.inter_Z_nonempty hh hj.le
      obtain ⟨hxz, hxY⟩ := mem_inter.1 hx
      have hxE : x ∉ g.unionSites E := by
        intro hx'
        have h := hB.birthOrder_le_birthMap (hj.le.trans hmn) ho hx'
        rw [birthOrder_of_not_fuses hfu] at h
        exact mem_compl.1 hxz (ht _ hj.le x h)
      have hby : birthMap T O y ≤ j + 1 := le_of_not_gt fun h ↦
        (Nat.succ_ne_self j) (hlate hy hyz j.le_succ h).1
      have hyz' : y ∈ ℓ'.Z (j + 1) := mem_compl.2 fun h ↦
        mem_compl.1 (ℓ.Z_mono j.le_succ hyz) ((ha.mem_Λ_iff _ y hby).1 h)
      have hnext : ℓ'.Z (j + 1) ∩ (C.pi m hm).unionSites X ⊆ stepSites T (j + 1) := by
        rw [← hs _ hj]
        exact inter_subset_left.trans ((ha.Z_subset ht hj).trans
          ((hw _ hj (hh.trans j.le_succ)).1.trans sdiff_subset))
      obtain ⟨A, hA, hyA, hxA⟩ := box_in_component (C := C) (g := C.r _ (hj.trans_le hm))
        (hu.isBox_inter _ (hh.trans j.le_succ) hj) hnext (mem_inter.2 ⟨hyz', hy⟩)
        (mem_inter.2 ⟨ℓ'.Z_mono j.le_succ hxz, hxY⟩)
      exact hfu ⟨_, A, hA, not_disjoint_iff.2
        ⟨y, hyA, mem_inter.2 ⟨hsub hyz, mem_unionSites.2 hyE⟩⟩,
        not_disjoint_iff.2 ⟨x, hxA, mem_sdiff.2 ⟨hsub (ha.Z_subset ht hj.le hxz), hxE⟩⟩⟩

include hw he hst hr h2 hmn hmO hb ha ht in
/-- The component tests select the same regions on a replay of an active order
([WL] `lem:matched-decomposition`, Core `def:treated-components`(i)–(v)). -/
theorem markedOldComponents_eq_of_retainsWindow
    (haM : MarksAgreeAbove (birthMap T O) O .historyMark M M')
    (htM : CubeSystem.IsTrivialBelowAt (birthMap T O) .trivial M') :
    ℓ'.markedOldComponents .historyMark Q M' = ℓ.markedOldComponents .historyMark Q M := by
  ext X
  by_cases hX : X ∈ ℓ'.markedOldComponents .historyMark Q M' ∨
      X ∈ ℓ.markedOldComponents .historyMark Q M
  · -- In either term selection rules out a remaining young mark in the window.
    have hd : ∀ j (hj : j < m), Q.oldOrder m ≤ j → j ∈ O →
        Disjoint ((C.pi m hm).unionSites X) ((C.r j (hj.le.trans hm)).unionSites
          (C.remainingCubes .historyMark T j (hj.le.trans hm))) := by
      rcases hX with h | h
      · exact no_young_overlap hw he hst hr h2 hmn hmO hb ha ht
          (Label.mem_markedOldComponents.1 h).1
      intro j hj hh _
      rw [← remainingCubes_congr (he j hj)]
      exact disjoint_remainingCubes h hj hh
    have born : ∀ j ≤ m, Q.oldOrder m ≤ j → ∀ y ∈ (C.pi m hm).unionSites X, y ∈ ℓ.Z j →
        birthMap T O y ≤ j := by
      intro j hj hh y hy hz
      by_contra! hlt
      obtain ⟨_, ho, E, hE, hyE, _⟩ := late_birth hw he h2 hmO hb hj hh
        (fun k hk hjk ↦ hd k hk (hh.trans hjk.le)) hy hz le_rfl hlt
      exact disjoint_left.1 (hd j (lt_of_le_of_ne hj (ne_of_mem_of_not_mem ho hmO)) hh ho)
        hy (unionSites_mono (subset_of_mem_touchComponents hE) hyE)
    have agree : ∀ j ≤ m, Q.oldOrder m ≤ j → ∀ y ∈ (C.pi m hm).unionSites X,
        (y ∈ ℓ'.Z j ↔ y ∈ ℓ.Z j) ∧ (y ∈ ℓ'.Ω j ↔ y ∈ ℓ.Ω j) ∧ (y ∈ ℓ'.S j ↔ y ∈ ℓ.S j) := by
      intro j hj hh y hy
      by_cases hz : y ∈ ℓ.Z j
      · have hby := born j hj hh y hy hz
        refine ⟨mem_compl.trans ((not_congr (ha.mem_Λ_iff j y hby)).trans mem_compl.symm),
          ha.mem_Ω_iff j y hby ?_, ha.mem_S_iff j y hby⟩
        intro h
        have ho := (mem_birthExceptions.1 h).1
        exact disjoint_left.1 (hd j (lt_of_le_of_ne hj (ne_of_mem_of_not_mem ho hmO)) hh ho)
          hy (mem_unionSites.2 (mem_remainingCubes_iff_markAt.2
            ⟨y, mem_sites_cubeOf y, (remaining_of_mem_birthExceptions h).2⟩))
      have hz' : y ∉ ℓ'.Z j := fun h ↦ hz (ha.Z_subset ht hj h)
      have h := notMem_compl.1 hz
      have h' := notMem_compl.1 hz'
      exact ⟨iff_of_false hz' hz, iff_of_true (ℓ'.Λ_subset_Ω _ h') (ℓ.Λ_subset_Ω _ h),
        iff_of_false (disjoint_right.1 (ℓ'.disjoint_S_Λ j) h')
          (disjoint_right.1 (ℓ.disjoint_S_Λ j) h)⟩
    have hz := fun j hh hj ↦ Finset.ext fun y ↦ mem_inter.trans
      ((and_congr_left fun hy ↦ (agree j hj hh y hy).1).trans mem_inter.symm)
    have hs := fun j (hh : Q.oldOrder m < j) hj ↦ Finset.ext fun y ↦ mem_inter.trans
      ((and_congr_left fun hy ↦ (agree j hj hh.le y hy).2.2).trans mem_inter.symm)
    have ho := fun j (hh : Q.oldOrder m < j) hj y hy ↦ (agree j hj hh.le y hy).2.1
    rw [Label.mem_markedOldComponents, Label.mem_markedOldComponents]
    refine and_congr ⟨fun h ↦ h.of_window (ha.Z_eq hb).symm
      (fun j hh hj ↦ (hz j hh hj).symm) (fun j hh hj y hy ↦ (ho j hh hj y hy).symm)
      (fun j hh hj ↦ (hs j hh hj).symm), fun h ↦ h.of_window (ha.Z_eq hb) hz ho hs⟩ ?_
    -- A remaining mark in either term is born, at an order copied by the replay.
    unfold HasNoRemainingMarks
    refine forall_congr' fun q ↦ imp_congr_right fun hq ↦ imp_congr_right fun hh ↦
      imp_congr_right fun hj ↦ not_congr ?_
    obtain ⟨x, hx⟩ := q.sites_nonempty
    constructor
    · intro h
      have hbx : birthMap T O x ≤ (q.1 : ℕ) + 1 := by
        by_contra! hlt
        rw [htM q x hx hlt] at h
        exact OperationMarks.not_isRemaining_of_mem_plain OperationMarks.historyMark.trivial_mem h
      by_cases hO : (q.1 : ℕ) + 1 ∈ O
      · exact (OperationMarks.not_isRemaining_of_mem_plain
          (haM.isPlainPart q hO x hx hbx).1 h).elim
      rwa [haM.eq q hO x hx hbx] at h
    · intro h
      have hr' := (mem_remainingCubes_iff_markAt (hj := hj.le.trans hm)
        (c := (C.r _ (hj.le.trans hm)).cubeOf x) (𝔥 := M)).2
          ⟨x, mem_sites_cubeOf x, by rwa [markAt_of_mem rfl hx]⟩
      have hbx := born _ hj.le hh x (hq hx) ((hw _ hj.le hh).2.1 (mem_unionSites.2 hr'))
      rw [remainingCubes_congr (he _ hj)] at hr'
      have hO := fun hO ↦ disjoint_left.1 (hd _ hj hh hO) (hq hx) (mem_unionSites.2 hr')
      rwa [haM.eq q hO x hx hbx]
  exact iff_of_false (mt Or.inl hX) (mt Or.inr hX)


end CoreLean.WilsonLoop
