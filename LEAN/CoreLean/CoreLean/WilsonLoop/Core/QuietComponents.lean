module

public import CoreLean.WilsonLoop.Core.CreditRunStep
public import CoreLean.WilsonLoop.Core.OldComponentOrders
public import CoreLean.WilsonLoop.Core.SmallOldAgreement
public import CoreLean.WilsonLoop.Core.SmallOldExample

/-!
# Components in which no step has created a new large field

Core (`BALABAN_CORE.tex`), the proof of `prop:large-field-factors`, step (2): the conditions (ii) and (iii) of `def:treated-components` for the components on which the last steps and operations have not acted.

* `Label.IsQuietSince`: the conditions (ii), (iii) of `def:treated-components` from the order `h` on.
* `Label.IsQuietSince.isSmallOld`: with the freeness they give a small and old component.
* `Label.IsQuietSince.step`: they pass through a step without failures.
* `Label.IsQuietSince.rLabel`: they pass through an operation which does not treat the component.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.Label

open Cubes CubeGrid

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-- **The conditions (ii) and (iii) of `def:treated-components` for the component `X` from the order `h` on** (Core, `eq:old-component`). -/
structure IsQuietSince (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx) (h : ℕ) : Prop where
  /-- (ii) for `h ≤ j ≤ n`, `Z_j ∩ X` is a product of intervals. -/
  isBox_inter : ∀ j, h ≤ j → j ≤ n → IsBox (ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X)
  /-- (ii) in a cube of side `100 M R_j a_j` which is a union of cubes of `𝗋_j`. -/
  inCube_inter : ∀ j, h ≤ j → j ≤ n → C.InCube j 100 (ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X)
  /-- (iii) `X \ Ω_{j+1} = W_j^{∼8}` for `h ≤ j < n`. -/
  sdiff_Ω : ∀ j, h ≤ j → j < n → (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω (j + 1) = ℓ.oldNbhd X j 8
  /-- (iii) `Z_{j+1} ∩ X = W_j^{∼10}` for `h ≤ j < n`. -/
  Z_inter : ∀ j, h ≤ j → j < n → ℓ.Z (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X = ℓ.oldNbhd X j 10
  /-- (iii) `S_{j+1} ∩ X = X ∩ (Ω_{j+1} \ Ω_{j+1}^{∼-1})` for `h ≤ j < n`. -/
  S_inter : ∀ j, h ≤ j → ∀ hj : j < n, ℓ.S (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X =
    (C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.Ω (j + 1) \ (C.r (j + 1) (hj.trans_le ℓ.ord_le)).shrinkSites (ℓ.Ω (j + 1)) 1)

namespace IsQuietSince

variable {X : Finset (C.pi n ℓ.ord_le).Idx} {h h' : ℕ}

theorem mono (hX : ℓ.IsQuietSince X h) (hh : h ≤ h') : ℓ.IsQuietSince X h' where
  isBox_inter j hj := hX.isBox_inter j (hh.trans hj)
  inCube_inter j hj := hX.inCube_inter j (hh.trans hj)
  sdiff_Ω j hj := hX.sdiff_Ω j (hh.trans hj)
  Z_inter j hj := hX.Z_inter j (hh.trans hj)
  S_inter j hj := hX.S_inter j (hh.trans hj)

/-- **A free component with the conditions (ii), (iii) is small and old** (Core, `def:treated-components`). -/
theorem isSmallOld {P : OperationParams} (hX : ℓ.IsQuietSince X (P.oldOrder n)) (hXm : X ∈ ℓ.largeComponents) (hP : P.IsActive C n) (hs : InShortBox ((C.pi n ℓ.ord_le).unionSites X))
    (hfree : ∀ X' ∈ ℓ.largeComponents, X' ≠ X → Disjoint (enlargeIter (2 * P.width + 2) (cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X)) (enlargeIter P.width (cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X'))) :
    ℓ.IsSmallOld P X where
  mem_largeComponents := hXm
  isActive := hP
  inCube := by
    have h1 := hX.inCube_inter n (Nat.sub_le _ _) le_rfl
    rwa [inter_eq_right.2 (unionSites_subset_Z_of_mem_largeComponents hXm)] at h1
  inShortBox := hs
  isBox_inter := hX.isBox_inter
  inCube_inter := hX.inCube_inter
  sdiff_Ω := hX.sdiff_Ω
  Z_inter := hX.Z_inter
  S_inter := hX.S_inter
  free := hfree

end IsQuietSince

/-- The neighbourhoods `W_j^{∼k}` of two sets of cubes, for two labels, with the same intersection with `Z_j`. -/
theorem oldNbhd_congr {m : ℕ} {ℓ' : Label C m} {X : Finset (C.pi n ℓ.ord_le).Idx} {Y : Finset (C.pi m ℓ'.ord_le).Idx} {j : ℕ} (hj : j < n) (hj' : j < m)
    (h : ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X = ℓ'.Z j ∩ (C.pi m ℓ'.ord_le).unionSites Y) (k : ℕ) : ℓ.oldNbhd X j k = ℓ'.oldNbhd Y j k := by
  rw [oldNbhd_of_lt hj, oldNbhd_of_lt hj', oldCubes, oldCubes]
  congr 3
  refine unionSites_injective ?_
  rw [unionSites_largeCubes_inter_refine hj.le, unionSites_largeCubes_inter_refine hj'.le]
  exact h

/-! ### A step -/

section Step

variable {hk : n < C.k} {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)} {X : Finset (C.pi (n + 1) (ℓ.step σ hLR).ord_le).Idx} {Z : Finset (C.pi n ℓ.ord_le).Idx}

/-- A site of `Z_{n+1}` in a cube of `𝗋_{n+1}` which touches a cube of a component lies in the component. -/
theorem mem_unionSites_of_touch (hX : X ∈ (ℓ.step σ hLR).largeComponents) {x y : Site C.size} (hx : x ∈ (C.pi (n + 1) (ℓ.step σ hLR).ord_le).unionSites X) (hy : y ∈ (ℓ.step σ hLR).Z (n + 1))
    (hxy : Touch ((C.r (n + 1) hk).cubeOf x) ((C.r (n + 1) hk).cubeOf y)) : y ∈ (C.pi (n + 1) (ℓ.step σ hLR).ord_le).unionSites X := by
  rw [← unionSites_compCubes hX, mem_unionSites] at hx ⊢
  exact (isTouchClosed_of_mem_touchComponents (compCubes_mem hX)).mem_of_touch hx (mem_compl.2 fun h ↦ (mem_step_Z σ hLR).1 hy (mem_unionSites.2 h)) hxy

/-- A component in a cube of `100` cubes per side which is a product of intervals has the conditions (ii), (iii) from its own order on. -/
theorem isQuietSince_self (hX : X ∈ (ℓ.step σ hLR).largeComponents) (hbox : IsBox (compCubes σ hLR X)) (hcube : IsSmall 100 (compCubes σ hLR X)) : (ℓ.step σ hLR).IsQuietSince X (n + 1) := by
  have h1 : (ℓ.step σ hLR).Z (n + 1) ∩ (C.pi (n + 1) (ℓ.step σ hLR).ord_le).unionSites X = (C.r (n + 1) hk).unionSites (compCubes σ hLR X) := by
    rw [inter_eq_right.2 (unionSites_subset_Z_of_mem_largeComponents hX), unionSites_compCubes hX]
  refine ⟨fun j hj hjn ↦ ?_, fun j hj hjn ↦ ?_, fun j hj hjn ↦ absurd hjn (by omega), fun j hj hjn ↦ absurd hjn (by omega), fun j hj hjn ↦ absurd hjn (by omega)⟩
  · obtain rfl : j = n + 1 := le_antisymm hjn hj
    rw [h1]
    exact isBox_unionSites_of_isBox hbox
  · obtain rfl : j = n + 1 := le_antisymm hjn hj
    rw [h1, CubeSystem.inCube_iff_isSmall hk (isUnion_unionSites _), inner_unionSites]
    exact hcube

/-- **The conditions (ii), (iii) of `def:treated-components` pass through a step without failures** (Core, the proof of `prop:large-field-factors`, step (2)): `X` contains the component `Z` of `Z_n` only, it is `S(Z)`, the complement of the
new region in `X` is the part of `Z'^{∼8}_n` in it, and no cube of `𝖱` lies in `X`. -/
theorem IsQuietSince.step {h : ℕ} (hhn : h ≤ n) (hZ : ℓ.IsQuietSince Z h) (hZm : Z ∈ ℓ.largeComponents) (hX : X ∈ (ℓ.step σ hLR).largeComponents)
    (hXZ : ℓ.Z n ∩ (C.pi (n + 1) (ℓ.step σ hLR).ord_le).unionSites X = (C.pi n ℓ.ord_le).unionSites Z) (hcube : IsSmall 100 (compCubes σ hLR X))
    (hS : compCubes σ hLR X = enlargeIter 10 (meet (C.pi n hk.le) (C.r (n + 1) hk) Z)) (hΩ : ∀ c ∈ compCubes σ hLR X, c ∉ (σ.region : Finset (C.r (n + 1) hk).Idx) ↔ c ∈ enlargeIter 8 (ℓ.Zp hk))
    (hR : ∀ e ∈ σ.R, sCube hk e ∉ compCubes σ hLR X) : (ℓ.step σ hLR).IsQuietSince X h := by
  have hZbox : IsBox Z := by
    have h1 := hZ.isBox_inter n hhn le_rfl
    rw [inter_eq_right.2 (unionSites_subset_Z_of_mem_largeComponents hZm)] at h1
    exact isBox_of_isBox_unionSites h1
  have hbox : IsBox (compCubes σ hLR X) := hS ▸ (IsBox.meet (C.pi_side_dvd_r_succ hk) hZbox).enlargeIter 10
  have hself := isQuietSince_self hX hbox hcube
  have hXs := unionSites_compCubes hX
  have hZZ := unionSites_subset_Z_of_mem_largeComponents hZm
  have hZX : (C.pi n ℓ.ord_le).unionSites Z ⊆ (C.pi (n + 1) (ℓ.step σ hLR).ord_le).unionSites X := hXZ ▸ inter_subset_right
  have hstepZ : ∀ j ≤ n, (ℓ.step σ hLR).Z j = ℓ.Z j := fun j hj ↦ congrArg compl (step_Λ_of_ne σ hLR (by omega))
  -- the old regions in `X`
  have hin : ∀ {j} {x : Site C.size}, j ≤ n → x ∈ ℓ.Z j → x ∈ (C.pi (n + 1) (ℓ.step σ hLR).ord_le).unionSites X → x ∈ (C.pi n ℓ.ord_le).unionSites Z := fun hj hx hxX ↦
    hXZ.subset (mem_inter.2 ⟨ℓ.Z_mono hj hx, hxX⟩)
  have hinter : ∀ j ≤ n, (ℓ.step σ hLR).Z j ∩ (C.pi (n + 1) (ℓ.step σ hLR).ord_le).unionSites X = ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites Z := fun j hj ↦ by
    rw [hstepZ j hj]
    ext x
    simp only [mem_inter]
    exact ⟨fun hx ↦ ⟨hx.1, hin hj hx.1 hx.2⟩, fun hx ↦ ⟨hx.1, hZX hx.2⟩⟩
  have hnbhd : ∀ j (_ : j < n) k, (ℓ.step σ hLR).oldNbhd X j k = ℓ.oldNbhd Z j k := fun j hj k ↦ oldNbhd_congr (hj.trans (Nat.lt_succ_self n)) hj (hinter j hj.le) k
  have hcubes : (ℓ.step σ hLR).oldCubes X (Nat.lt_succ_self n) = meet (C.pi n hk.le) (C.r (n + 1) hk) Z := by
    unfold oldCubes
    congr 1
    refine unionSites_injective ?_
    rw [unionSites_largeCubes_inter_refine (Nat.le_succ n), hinter n le_rfl, inter_eq_right.2 hZZ]
  have hΛsub : ∀ {c : (C.r (n + 1) hk).Idx}, c ∉ (σ.region : Finset (C.r (n + 1) hk).Idx) → c ∈ σ.newΛᶜ := fun hc ↦ mem_compl.2 fun h1 ↦ hc (shrink_subset 2 _ (σ.newΛ_subset_shrink_two h1))
  have hclosed := isTouchClosed_of_mem_touchComponents (compCubes_mem hX)
  -- the cubes of `Z'^{∼8}_n` in `X`
  have h8 : ∀ c ∈ compCubes σ hLR X, c ∈ enlargeIter 8 (ℓ.Zp hk) ↔ c ∈ enlargeIter 8 (meet (C.pi n hk.le) (C.r (n + 1) hk) Z) := fun c hc ↦ by
    refine ⟨fun h1 ↦ ?_, fun h1 ↦ enlargeIter_mono (meet_mono (subset_of_mem_touchComponents hZm)) 8 h1⟩
    obtain ⟨e, he, hec⟩ := mem_enlargeIter.1 h1
    have hpre : ∀ e' ∈ enlargeIter 8 {e}, e' ∈ enlargeIter 8 (ℓ.Zp hk) := fun e' he' ↦ enlargeIter_mono (singleton_subset_iff.2 he) 8 he'
    obtain ⟨P, -, Q, -, hPQ⟩ := mem_newRegions.1 σ.region.2
    have hout : ∀ e' ∈ enlargeIter 8 (ℓ.Zp hk), e' ∈ σ.newΛᶜ := fun e' he' ↦ hΛsub (by
      rw [← hPQ]
      exact notMem_newΩ_iff.2 (Or.inr (Or.inr he')))
    have heX : e ∈ compCubes σ hLR X := ((isConn_singleton e).enlargeIter 8).isTouchConn.subset_of_mem_touchComponents (fun e' he' ↦ hout e' (hpre e' he')) (compCubes_mem hX)
      ⟨c, mem_inter.2 ⟨mem_enlargeIter.2 ⟨e, mem_singleton_self e, hec⟩, hc⟩⟩ (subset_enlargeIter 8 _ (mem_singleton_self e))
    refine mem_enlargeIter.2 ⟨e, ?_, hec⟩
    obtain ⟨q, rfl, d, hd, hqd⟩ := mem_meet.1 he
    refine mem_meet.2 ⟨q, rfl, d, ?_, hqd⟩
    have hdp : parent (C.pi n hk.le) (C.r (n + 1) hk) d ∈ compCubes σ hLR X :=
      hclosed.mem_of_touch heX (hout _ (subset_enlargeIter 8 _ (mem_meet.2 ⟨d, rfl, d, hd, near_refl _ _⟩))) (Touch.parent (C.pi_side_dvd_r_succ hk) hqd.symm)
    have hdX : (C.pi n hk.le).centre d ∈ (C.pi (n + 1) (ℓ.step σ hLR).ord_le).unionSites X := by
      rw [← hXs, mem_unionSites, cubeOf_centre_eq_parent (C.pi_side_dvd_r_succ hk)]
      exact hdp
    have h2 := hin le_rfl ((mem_largeCubes _).1 hd (centre_mem_sites d)) hdX
    rwa [mem_unionSites, cubeOf_centre] at h2
  refine ⟨fun j hj hjn ↦ ?_, fun j hj hjn ↦ ?_, fun j hj hjn ↦ ?_, fun j hj hjn ↦ ?_, fun j hj hjn ↦ ?_⟩
  · rcases Nat.le_succ_iff.1 hjn with h1 | rfl
    · rw [hinter j h1]
      exact hZ.isBox_inter j hj h1
    · exact hself.isBox_inter _ le_rfl le_rfl
  · rcases Nat.le_succ_iff.1 hjn with h1 | rfl
    · rw [hinter j h1]
      exact hZ.inCube_inter j hj h1
    · exact hself.inCube_inter _ le_rfl le_rfl
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hjn with h1 | rfl
    · rw [hnbhd j h1, ← hZ.sdiff_Ω j hj h1, step_Ω_of_ne σ hLR (by omega)]
      ext x
      simp only [mem_sdiff]
      exact ⟨fun hx ↦ ⟨hin h1 (ℓ.compl_Ω_subset_Z _ (mem_compl.2 hx.2)) hx.1, hx.2⟩, fun hx ↦ ⟨hZX hx.1, hx.2⟩⟩
    · rw [oldNbhd_of_lt (Nat.lt_succ_self j), hcubes, step_Ω_succ]
      ext x
      rw [mem_sdiff, ← hXs, mem_unionSites, mem_unionSites, mem_unionSites]
      refine ⟨fun hx ↦ (h8 _ hx.1).1 ((hΩ _ hx.1).1 hx.2), fun hx ↦ ?_⟩
      have hxX : (C.r (j + 1) hk).cubeOf x ∈ compCubes σ hLR X := hS ▸ enlargeIter_mono_left (by norm_num) _ hx
      exact ⟨hxX, (hΩ _ hxX).2 ((h8 _ hxX).2 hx)⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hjn with h1 | rfl
    · rw [hnbhd j h1, ← hZ.Z_inter j hj h1, hinter (j + 1) h1]
    · rw [oldNbhd_of_lt (Nat.lt_succ_self j), hcubes, inter_eq_right.2 (unionSites_subset_Z_of_mem_largeComponents hX), ← hXs, hS]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hjn with h1 | rfl
    · have hS1 := hZ.S_inter j hj h1
      have hSj : (ℓ.step σ hLR).S (j + 1) = ℓ.S (j + 1) := Function.update_of_ne (by omega) ..
      rw [step_Ω_of_ne σ hLR (by omega), hSj]
      ext x
      simp only [mem_inter, mem_sdiff]
      constructor
      · rintro ⟨hxS, hxX⟩
        have hxZ := hin (j := j + 1) h1 (mem_compl.2 fun h2 ↦ disjoint_left.1 (ℓ.disjoint_S_Λ (j + 1)) hxS h2) hxX
        have h2 := hS1.subset (mem_inter.2 ⟨hxS, hxZ⟩)
        exact ⟨hxX, (mem_sdiff.1 (mem_inter.1 h2).2).1, (mem_sdiff.1 (mem_inter.1 h2).2).2⟩
      · rintro ⟨hxX, hxΩ, hxs⟩
        -- a cube outside `Ω_{j+1}` touches the cube of `x`
        obtain ⟨c, hcx, hc⟩ : ∃ c, Touch ((C.r (j + 1) (Nat.succ_le_of_lt (h1.trans hk))).cubeOf x) c ∧ c ∉ (C.r (j + 1) (Nat.succ_le_of_lt (h1.trans hk))).inner (ℓ.Ω (j + 1)) := by
          by_contra! h2
          exact hxs (mem_unionSites.2 (mem_shrink.2 h2))
        obtain ⟨y, hyc, hyΩ⟩ : ∃ y ∈ (C.r (j + 1) (Nat.succ_le_of_lt (h1.trans hk))).sites c, y ∉ ℓ.Ω (j + 1) := by
          by_contra! h2
          exact hc (mem_inner.2 h2)
        have hyZ := ℓ.compl_Ω_subset_Z _ (mem_compl.2 hyΩ)
        have hd := C.r_side_dvd_r_of_le (show j + 1 ≤ n + 1 by omega) hk
        have hcy : (C.r (j + 1) (Nat.succ_le_of_lt (h1.trans hk))).cubeOf y = c := mem_sites.1 hyc
        have hyX := mem_unionSites_of_touch hX hxX (Z_subset_step_Z σ hLR (ℓ.Z_mono h1 hyZ)) (by
          have h2 := Touch.parent hd hcx
          rwa [← hcy, parent_cubeOf hd, parent_cubeOf hd] at h2)
        have hy8 := (hZ.sdiff_Ω j hj h1).subset (mem_sdiff.2 ⟨hin h1 hyZ hyX, hyΩ⟩)
        rw [oldNbhd_of_lt h1, mem_unionSites, hcy] at hy8
        have hx10 : x ∈ ℓ.oldNbhd Z j 10 := by
          rw [oldNbhd_of_lt h1, mem_unionSites]
          refine enlargeIter_mono_left (show 8 + 1 ≤ 10 by norm_num) _ ?_
          rw [← enlargeIter_enlargeIter]
          exact mem_enlargeIter.2 ⟨c, hy8, hcx.symm⟩
        have hxZ := (mem_inter.1 ((hZ.Z_inter j hj h1).symm.subset hx10)).2
        exact ⟨(mem_inter.1 (hS1.symm.subset (mem_inter.2 ⟨hxZ, mem_sdiff.2 ⟨hxΩ, hxs⟩⟩))).1, hxX⟩
    · rw [step_S_succ, step_Ω_succ, StepChoice.newS, shrinkSites, inner_unionSites, ← unionSites_sdiff, inter_comm, inter_union_distrib_left]
      refine union_eq_left.2 fun x hx ↦ ?_
      obtain ⟨hxX, hxR⟩ := mem_inter.1 hx
      refine absurd ?_ (hR _ (mem_unionSites.1 hxR))
      rw [← hXs, mem_unionSites] at hxX
      rwa [sCube, parent_cubeOf (C.s_side_dvd_r hk)]

end Step

/-! ### An operation -/

/-- **The conditions (ii), (iii) of `def:treated-components` pass through an operation which does not treat the component** (Core, the proof of `prop:large-field-factors`, step (2)). -/
theorem IsQuietSince.rLabel {ρ : ℓ.RChoice} {hLR : 27 < C.L * C.R n} {Z : Finset (C.pi n ℓ.ord_le).Idx} {h : ℕ} (hZ : ℓ.IsQuietSince Z h) (hr : (C.r n ℓ.ord_le).IsUnion (ℓ.Z n)) (hZm : Z ∈ ℓ.largeComponents) (hρ : Z ∉ ρ.treated) :
    (ℓ.rLabel ρ hLR).IsQuietSince Z h := by
  have hZZ := unionSites_subset_Z_of_mem_largeComponents hZm
  have hdisj : ∀ {x}, x ∈ (C.pi n ℓ.ord_le).unionSites Z → x ∉ ρ.region := fun {x} hx hxρ ↦ by
    obtain ⟨Y, hY, hxY⟩ := ρ.mem_region.1 hxρ
    exact hρ (eq_of_mem_unionSites_of_mem_largeComponents (ρ.treated_subset hY) hZm hxY hx ▸ hY)
  have hag := (rLabel_agreeIn ρ hLR).symm
  have hZeq : ∀ j, (ℓ.rLabel ρ hLR).Z j ∩ (C.pi n ℓ.ord_le).unionSites Z = ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites Z := fun j ↦ (hag.Z_inter_eq (fun x hx ↦ mem_compl.2 (hdisj hx)) j).symm
  have hnbhd : ∀ j (_ : j < n) k, (ℓ.rLabel ρ hLR).oldNbhd Z j k = ℓ.oldNbhd Z j k := fun j hj k ↦ oldNbhd_congr hj hj (hZeq j) k
  refine ⟨fun j hj hjn ↦ ?_, fun j hj hjn ↦ ?_, fun j hj hjn ↦ ?_, fun j hj hjn ↦ ?_, fun j hj hjn ↦ ?_⟩
  · exact (hZeq j).symm ▸ hZ.isBox_inter j hj hjn
  · exact (hZeq j).symm ▸ hZ.inCube_inter j hj hjn
  · rw [hnbhd j hjn, ← hZ.sdiff_Ω j hj hjn]
    ext x
    simp only [mem_sdiff]
    exact and_congr_right fun hx ↦ not_congr (hag.mem_Ω_iff (mem_compl.2 (hdisj hx)) _).symm
  · rw [hnbhd j hjn, ← hZ.Z_inter j hj hjn, hZeq]
  · have hS : (ℓ.rLabel ρ hLR).S (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites Z = ℓ.S (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites Z := by
      ext x
      simp only [mem_inter]
      exact and_congr_left fun hx ↦ (hag.mem_S_iff (mem_compl.2 (hdisj hx)) _).symm
    rw [hS, hZ.S_inter j hj hjn]
    ext x
    simp only [mem_inter, mem_sdiff]
    refine and_congr_right fun hx ↦ and_congr (hag.mem_Ω_iff (mem_compl.2 (hdisj hx)) _) (not_congr ⟨fun h1 ↦ shrinkSites_mono (Ω_subset_rLabel_Ω ρ hLR _) 1 h1, fun h1 ↦ ?_⟩)
    refine mem_unionSites.2 (mem_shrink.2 fun c hc ↦ mem_inner.2 fun y hy ↦ ?_)
    have hy' := mem_inner.1 (mem_shrink.1 (mem_unionSites.1 h1) c hc) hy
    by_contra hyΩ
    have hyZ : y ∈ ℓ.Z n := ℓ.Z_mono hjn (ℓ.compl_Ω_subset_Z _ (mem_compl.2 hyΩ))
    have hyρ : y ∈ ρ.region := by
      by_contra h2
      exact hyΩ ((hag.mem_Ω_iff (mem_compl.2 h2) _).2 hy')
    -- `y` lies in the component `Z`
    have hd := C.r_side_dvd_r_of_le (Nat.succ_le_of_lt hjn) ℓ.ord_le
    obtain ⟨x₁, hx₁, y₁, hy₁, hdist⟩ := exists_dinf_le_one_of_touch hc
    have hZr := isUnion_r_of_mem_largeComponents hr hZm
    have h2 : x₁ ∈ (C.pi n ℓ.ord_le).unionSites Z := hZr.of_dvd hd x hx hx₁
    have h3 : y₁ ∈ ℓ.Z n := hr.of_dvd hd y hyZ ((mem_sites.1 hy).symm ▸ hy₁)
    have h4 : ℓ.compAt y₁ = ℓ.compAt x₁ := compAt_eq_of_dinf_le (hZZ h2) h3 (hdist.trans (C.pi n ℓ.ord_le).side_pos)
    have h5 : y₁ ∈ (C.pi n ℓ.ord_le).unionSites Z := by
      rw [← compAt_eq_of_mem hZm h2, ← h4]
      exact mem_unionSites_compAt h3
    exact hdisj (hZr.of_dvd hd y₁ h5 (by rw [mem_sites.1 hy₁]; exact hy)) hyρ

end CoreLean.WilsonLoop.Label

end
