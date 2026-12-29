module

public import CoreLean.WilsonLoop.Core.EnlargeSites
public import CoreLean.WilsonLoop.Core.BoxTests
public import CoreLean.WilsonLoop.Core.LabelExtension
public import CoreLean.WilsonLoop.Core.StepZetaComponents

/-!
# The regions of a step in a treated component — `lem:preparatory-geometry`(i), (ii)

Let `X` be a small and old component of a label `ℓ` of the order `n` and `h ≤ j < n`.  The regions
of the index `j + 1` of `ℓ` were formed by the step `j + 1` from a label `ℓ'` of the order `j`
(Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:preparatory-geometry`: "the sets of
`def:step-regions` for the step which formed the regions of the index `j + 1` of the label").  In
`X` this step has left the cubes `W_j^{∼8}` of `𝗋_{j+1}` outside `Ω_{j+1}`.  This file identifies
the sets `D₁`, `D₂`, `D₃` of the step in these cubes, and proves that no cube of `𝖯` and `𝖰` lies
there.  So the cubes of `W_j^{∼8}` are one component of the complement of `Ω_{j+1}`, and in
`lem:step-weight-components` its factor of `ζ(Ω^c_{j+1})` is the term of the pair `(∅, ∅)` alone.

## Main statements

* `CoreLean.WilsonLoop.Label.ExtendsIn.largeCubes_inter_refine`: a label and an earlier label which
  it extends in `X` have the same cubes of `Z_i` there.
* `CoreLean.WilsonLoop.Label.IsSmallOld.sites_subset_inter_Ω`: the layer `W_j^{∼9} \ W_j^{∼8}` lies
  in `X ∩ Ω_{j+1}`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.mem_oldCubes_of_mem_meet`: a cube of `W_j^{∼8}` which meets
  a cube of `Z_j` is one of `W_j`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.oldNbhd_seven_eq_sdiff`: `W_j^{∼7} = X \ Ω_{j+1}^∼`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.mem_enlargeIter_Zp_iff`: `Z'^{∼k}_j ∩ W_j^{∼8} = W_j^{∼k}`
  for `k ≤ 8`; hence `D₁_inter`, `D₂_inter`, `D₃_inter`: in `W_j^{∼8}` the cubes outside `D₁`, `D₂`,
  `D₃` are those of `W_j^{∼4}`, `W_j^{∼5}`, `W_j^{∼6}`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.enlargeIter_oldCubes_mem_touchComponents`: `W_j^{∼8}` is a
  component of the complement of `Ω_{j+1}`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.piecePairs_eq`: its only pair is `(∅, ∅)`.

## Implementation notes

* **The label before the step.**  That the step with the choice `σ` formed the regions of the index
  `j + 1` of `ℓ` in `X` is `ℓ.ExtendsIn (ℓ'.step σ hLR) X` (`Core/LabelExtension.lean`).  It holds
  for the label of the step itself, and the later steps and the operations which do not treat a
  part of `X` keep it (`extendsIn_step`, `extendsIn_rLabel`, `ExtendsIn.trans`).
* **Short components.**  `piecePairs_eq` uses that `X` does not wrap around the torus
  (`IsSmallOld.inShortBox`), as `lem:box-tests` does.

## References

* Core, `def:step-regions`, `def:treated-components`, `eq:old-component`,
  `lem:preparatory-geometry`(i), (ii), `lem:step-weight-components`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Cubes CubeGrid

/-- **The cubes of `Z_i` in `X`** are the same for a label and an earlier label which it extends in
`X`. -/
theorem Label.ExtendsIn.largeCubes_inter_refine {C : CubeSystem} {n m : ℕ} {ℓ : Label C n}
    {ℓ₀ : Label C m} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (h : ℓ.ExtendsIn ℓ₀ ((C.pi n ℓ.ord_le).unionSites X)) {i : ℕ} (hi : i ≤ m) (hik : i ≤ C.k) :
    ℓ₀.largeCubes i hik ∩ refine (C.pi i hik) (C.pi n ℓ.ord_le) X =
      ℓ.largeCubes i hik ∩ refine (C.pi i hik) (C.pi n ℓ.ord_le) X := by
  ext c
  simp only [mem_inter, mem_largeCubes, and_congr_left_iff]
  refine fun hc ↦ forall₂_congr fun x hx ↦ ?_
  have hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X := by
    rw [← unionSites_refine (C.pi_side_dvd_pi_of_le (hi.trans h.ord_le) ℓ.ord_le), mem_unionSites,
      mem_sites.1 hx]
    exact hc
  have hΛ := congrArg (x ∈ ·) (h.sets i hi).2.1
  simp only [mem_inter, hxX, and_true, eq_iff_iff] at hΛ
  rw [Z, Z, mem_compl, mem_compl, hΛ]

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
include hX

/-! ### The cubes of `𝗋_{j+1}` about `W_j` -/

/-- **The layer `W_j^{∼9} \ W_j^{∼8}` lies in `X ∩ Ω_{j+1}`** (Core, `eq:old-component`). -/
theorem sites_subset_inter_Ω {j : ℕ} (hhj : P.oldOrder n ≤ j) (hj : j < n)
    {c : (C.r (j + 1) (hj.trans_le ℓ.ord_le)).Idx} (hc : c ∈ enlargeIter 10 (ℓ.oldCubes X hj))
    (hc' : c ∉ enlargeIter 8 (ℓ.oldCubes X hj)) :
    (C.r (j + 1) (hj.trans_le ℓ.ord_le)).sites c ⊆
      (C.pi n ℓ.ord_le).unionSites X ∩ ℓ.Ω (j + 1) := by
  intro x hx
  rw [← mem_sites.1 hx, ← mem_oldNbhd_iff hj] at hc hc'
  have hxX := hX.oldNbhd_subset_unionSites hhj hj le_rfl hc
  rw [← hX.sdiff_Ω j hhj hj, mem_sdiff, not_and, not_not] at hc'
  exact mem_inter.2 ⟨hxX, hc' hxX⟩

/-- **A cube of `W_j^{∼8}` which meets a cube of `Z_j` is one of `W_j`** (Core,
`def:treated-components`(iii)), for a set `𝒵` of cubes of `π_j` whose cubes in `X` are cubes of
`Z_j`: the cube of `π_j` lies in `W_j^{∼9} ⊂ X`. -/
theorem mem_oldCubes_of_mem_meet {j : ℕ} (hhj : P.oldOrder n ≤ j) (hj : j < n)
    {𝒵 : Finset (C.pi j (hj.le.trans ℓ.ord_le)).Idx}
    (h𝒵 : 𝒵 ∩ refine (C.pi j (hj.le.trans ℓ.ord_le)) (C.pi n ℓ.ord_le) X ⊆ ℓ.largeCubes j _)
    {q : (C.r (j + 1) (hj.trans_le ℓ.ord_le)).Idx}
    (hq : q ∈ meet (C.pi j (hj.le.trans ℓ.ord_le)) (C.r (j + 1) (hj.trans_le ℓ.ord_le)) 𝒵)
    (hq8 : q ∈ enlargeIter 8 (ℓ.oldCubes X hj)) : q ∈ ℓ.oldCubes X hj := by
  obtain ⟨p, rfl, d, hd, hdp⟩ := mem_meet.1 hq
  have hdvd := C.pi_side_dvd_r_succ (hj.trans_le ℓ.ord_le)
  have hdX : d ∈ refine (C.pi j (hj.le.trans ℓ.ord_le)) (C.pi n ℓ.ord_le) X := by
    rw [mem_refine, ← cubeOf_centre_eq_parent (C.pi_side_dvd_pi_of_le hj.le ℓ.ord_le),
      ← mem_unionSites]
    refine hX.oldNbhd_subset_unionSites hhj hj (show 9 ≤ 10 by norm_num) ?_
    rw [mem_oldNbhd_iff hj, cubeOf_centre_eq_parent hdvd, enlargeIter_succ, mem_enlarge]
    exact ⟨_, hq8, (Near.parent hdvd hdp).symm⟩
  exact mem_meet.2 ⟨p, rfl, d, mem_inter.2 ⟨h𝒵 (mem_inter.2 ⟨hd, hdX⟩), hdX⟩, hdp⟩

/-- `W_j` is not empty, `h ≤ j < n`: a component is not empty, and `X = W_{n-1}^{∼10}`,
`Z_{j+1} ∩ X = W_j^{∼10}` (Core, `eq:old-component`). -/
theorem oldCubes_nonempty {j : ℕ} (hhj : P.oldOrder n ≤ j) (hj : j < n) :
    (ℓ.oldCubes X hj).Nonempty := by
  have key : ∀ d i (hi : i < n), P.oldOrder n ≤ i → i + d + 1 = n → (ℓ.oldCubes X hi).Nonempty := by
    intro d
    induction d with
    | zero =>
      rintro i hi hhi rfl
      obtain ⟨c, hc⟩ := nonempty_of_mem_largeComponents hX.mem_largeComponents
      have := hX.unionSites_eq_oldNbhd ▸ mem_unionSites.2 ((cubeOf_centre c).symm ▸ hc)
      obtain ⟨q, hq, -⟩ := mem_enlargeIter.1 ((mem_oldNbhd_iff hi).1 this)
      exact ⟨q, hq⟩
    | succ d ih =>
      intro i hi hhi hd
      obtain ⟨q, hq⟩ := ih (i + 1) (by omega) (by omega) (by omega)
      obtain ⟨-, -, c, hc, -⟩ := mem_meet.1 hq
      have hcZ := unionSites_largeCubes_inter_refine (ℓ := ℓ) (X := X) (j := i + 1) (by omega) ▸
        mem_unionSites.2 ((cubeOf_centre c).symm ▸ hc)
      rw [hX.Z_inter i hhi hi, mem_oldNbhd_iff hi] at hcZ
      obtain ⟨q, hq, -⟩ := mem_enlargeIter.1 hcZ
      exact ⟨q, hq⟩
  exact key (n - 1 - j) j hj hhj (by omega)

/-! ### The sets of the step -/

variable {j : ℕ} {ℓ' : Label C j} {hk : j < C.k} {σ : ℓ'.StepChoice hk}
  {hLR : 27 < 8 * C.L * C.R (j + 1)}

/-- The layer around `W_j^{∼8}` consists of cubes of the region `Ω_{j+1}` of the step. -/
theorem mem_region_of_layer
    (h : ℓ.ExtendsIn (ℓ'.step σ hLR) ((C.pi n ℓ.ord_le).unionSites X))
    (hhj : P.oldOrder n ≤ j) {c : (C.r (j + 1) hk).Idx}
    (hc : c ∈ enlarge (enlargeIter 8 (ℓ.oldCubes X h.ord_le)))
    (hc' : c ∉ enlargeIter 8 (ℓ.oldCubes X h.ord_le)) : c ∈ σ.region.1 := by
  obtain ⟨hcX, hcΩ⟩ := mem_inter.1 (hX.sites_subset_inter_Ω hhj h.ord_le
    (enlargeIter_mono_left (show 9 ≤ 10 by norm_num) _ (by rwa [enlargeIter_succ])) hc'
      (centre_mem_sites c))
  rw [h.mem_Ω_iff le_rfl hcX, step_Ω_succ, mem_unionSites, cubeOf_centre] at hcΩ
  exact hcΩ

/-- **`Z'^{∼k}_j ∩ W_j^{∼8} = W_j^{∼k}`, `k ≤ 8`** (Core, `lem:preparatory-geometry`(i)), for the
label before the step: `Z'^{∼8}_j` misses `Ω_{j+1}`, and `W_j^{∼9} \ W_j^{∼8}` lies in it. -/
theorem mem_enlargeIter_Zp_iff
    (h : ℓ.ExtendsIn (ℓ'.step σ hLR) ((C.pi n ℓ.ord_le).unionSites X))
    (hhj : P.oldOrder n ≤ j) {k : ℕ} (hk8 : k ≤ 8) {c : (C.r (j + 1) hk).Idx}
    (hc : c ∈ enlargeIter 8 (ℓ.oldCubes X h.ord_le)) :
    c ∈ enlargeIter k (ℓ'.Zp hk) ↔ c ∈ enlargeIter k (ℓ.oldCubes X h.ord_le) := by
  have hcubes := (h.trans (extendsIn_step σ hLR)).largeCubes_inter_refine le_rfl hk.le
  refine mem_enlargeIter_iff_of_notMem_layer
    (meet_mono (hcubes.symm.subset.trans inter_subset_left)) (fun q hq hq8 ↦ ?_)
    (fun d hd hd' hdZ ↦ ?_) hc
  · exact hX.mem_oldCubes_of_mem_meet hhj h.ord_le (hcubes.subset.trans inter_subset_left) hq hq8
  · exact mem_compl.1 (enlargeIter_eight_Zp_subset_compl σ.region.2
      (enlargeIter_mono_left hk8 _ hdZ)) (hX.mem_region_of_layer h hhj hd hd')

/-- **`D₁ ∩ W_j^{∼8} = W_j^{∼8} \ W_j^{∼4}`** (Core, `lem:preparatory-geometry`(i)). -/
theorem D₁_inter (h : ℓ.ExtendsIn (ℓ'.step σ hLR) ((C.pi n ℓ.ord_le).unionSites X))
    (hhj : P.oldOrder n ≤ j) : ℓ'.D₁ hk ∩ enlargeIter 8 (ℓ.oldCubes X h.ord_le) =
      enlargeIter 8 (ℓ.oldCubes X h.ord_le) \ enlargeIter 4 (ℓ.oldCubes X h.ord_le) := by
  ext c
  rw [mem_inter, mem_sdiff, and_comm]
  exact and_congr_right fun hc ↦ by
    rw [D₁, mem_compl, hX.mem_enlargeIter_Zp_iff h hhj (by norm_num) hc]

/-- **`D₂ ∩ W_j^{∼8} = W_j^{∼8} \ W_j^{∼5}`** (Core, `lem:preparatory-geometry`(i)), for
`𝖯 = ∅`. -/
theorem D₂_inter (h : ℓ.ExtendsIn (ℓ'.step σ hLR) ((C.pi n ℓ.ord_le).unionSites X))
    (hhj : P.oldOrder n ≤ j) : ℓ'.D₂ hk ∅ ∩ enlargeIter 8 (ℓ.oldCubes X h.ord_le) =
      enlargeIter 8 (ℓ.oldCubes X h.ord_le) \ enlargeIter 5 (ℓ.oldCubes X h.ord_le) := by
  ext c
  rw [mem_inter, mem_sdiff, and_comm]
  refine and_congr_right fun hc ↦ ?_
  rw [← hX.mem_enlargeIter_Zp_iff h hhj (by norm_num) hc]
  simp [D₂]

/-- **`D₃ ∩ W_j^{∼8} = W_j^{∼8} \ W_j^{∼6}`** (Core, `lem:preparatory-geometry`(i)), for
`𝖯 = ∅`. -/
theorem D₃_inter (h : ℓ.ExtendsIn (ℓ'.step σ hLR) ((C.pi n ℓ.ord_le).unionSites X))
    (hhj : P.oldOrder n ≤ j) : ℓ'.D₃ hk ∅ ∩ enlargeIter 8 (ℓ.oldCubes X h.ord_le) =
      enlargeIter 8 (ℓ.oldCubes X h.ord_le) \ enlargeIter 6 (ℓ.oldCubes X h.ord_le) := by
  ext c
  rw [mem_inter, mem_sdiff, and_comm]
  refine and_congr_right fun hc ↦ ?_
  rw [← hX.mem_enlargeIter_Zp_iff h hhj (by norm_num) hc, ← not_iff_not, ← mem_compl, compl_D₃]
  simp [enlargeIter_empty]

/-! ### The component of the step -/

/-- The cubes of `W_j^{∼8}` are separated from the other cubes outside `Ω_{j+1}`. -/
theorem isTouchClosed_enlargeIter_oldCubes
    (h : ℓ.ExtendsIn (ℓ'.step σ hLR) ((C.pi n ℓ.ord_le).unionSites X)) (hhj : P.oldOrder n ≤ j) :
    IsTouchClosed (enlargeIter 8 (ℓ.oldCubes X h.ord_le)) σ.region.1ᶜ where
  subset c hc := by
    have hc' := (mem_oldNbhd_iff h.ord_le).2 ((cubeOf_centre c).symm ▸ hc)
    rw [← hX.sdiff_Ω j hhj h.ord_le] at hc'
    obtain ⟨hcX, hcΩ⟩ := mem_sdiff.1 hc'
    rw [h.mem_Ω_iff le_rfl hcX, step_Ω_succ, mem_unionSites, cubeOf_centre] at hcΩ
    exact mem_compl.2 hcΩ
  mem_of_touch c hc d hd hcd := by_contra fun hd' ↦ mem_compl.1 hd
    (hX.mem_region_of_layer h hhj (mem_enlarge.2 ⟨c, hc, hcd⟩) hd')

/-- **The cubes of `W_j^{∼8}` are a component of the complement of `Ω_{j+1}`** (Core,
`lem:step-weight-components`, `eq:old-component`): one of the sets `𝒞_k` whose factors form
`ζ(Ω^c_{j+1})`. -/
theorem enlargeIter_oldCubes_mem_touchComponents
    (h : ℓ.ExtendsIn (ℓ'.step σ hLR) ((C.pi n ℓ.ord_le).unionSites X)) (hhj : P.oldOrder n ≤ j) :
    enlargeIter 8 (ℓ.oldCubes X h.ord_le) ∈ touchComponents σ.region.1ᶜ := by
  refine IsBox.mem_touchComponents ?_ ?_ (hX.isTouchClosed_enlargeIter_oldCubes h hhj)
  · have := hX.isBox_oldNbhd hhj h.ord_le 8
    rw [oldNbhd_of_lt h.ord_le] at this
    exact isBox_of_isBox_unionSites this
  · exact (hX.oldCubes_nonempty hhj h.ord_le).mono (subset_enlargeIter _ _)

/-- **A cube of `W_j^{∼8} \ W_j^{∼s}` is within `8 - s` of a cube of `W_j^{∼10} \ W_j^{∼8}`**,
`s ≤ 8`: the box `W_j^{∼10}` does not wrap around the torus. -/
theorem exists_near_mem_layer {j : ℕ} (hhj : P.oldOrder n ≤ j) (hj : j < n) {s d : ℕ}
    (hsd : s + d = 8) {c : (C.r (j + 1) (hj.trans_le ℓ.ord_le)).Idx}
    (hc : c ∈ enlargeIter 8 (ℓ.oldCubes X hj)) (hc' : c ∉ enlargeIter s (ℓ.oldCubes X hj)) :
    ∃ q ∈ enlargeIter 10 (ℓ.oldCubes X hj), q ∉ enlargeIter 8 (ℓ.oldCubes X hj) ∧ Near d c q := by
  have hS := hX.inShortBox.mono (hX.oldNbhd_subset_unionSites hhj hj le_rfl)
  have hbox := hX.isBox_oldNbhd hhj hj 0
  rw [oldNbhd_of_lt hj] at hS hbox
  obtain ⟨q, hq₁₀, hq, hcq⟩ := (show IsBox (ℓ.oldCubes X hj) by
    simpa using isBox_of_isBox_unionSites hbox).exists_near_mem_enlargeIter_notMem (s := s) (d := d)
      (t := 10) (by omega) (inShortBox_of_inShortBox_unionSites hS)
      (enlargeIter_mono_left (by norm_num) _ hc) hc'
  exact ⟨q, hq₁₀, hsd ▸ hq, hcq⟩

/-- **`W_j^{∼7} = X \ Ω_{j+1}^∼`** (Core, `eq:old-component`), `h ≤ j < n`: a point of `W_j^{∼7}` is
not in a cube which touches one of `Ω_{j+1}`, as `Ω_{j+1}` does not meet `W_j^{∼8}`; and every cube
of `W_j^{∼8} \ W_j^{∼7}` touches one of `W_j^{∼9} \ W_j^{∼8} ⊆ Ω_{j+1}`. -/
theorem oldNbhd_seven_eq_sdiff {j : ℕ} (hj : P.oldOrder n ≤ j) (hjn : j < n) :
    ℓ.oldNbhd X j 7 = (C.pi n ℓ.ord_le).unionSites X \
      (C.r (j + 1) (hjn.trans_le ℓ.ord_le)).enlargeSites 1 (ℓ.Ω (j + 1)) := by
  ext x
  rw [mem_sdiff]
  refine ⟨fun h₇ ↦ ⟨hX.oldNbhd_subset_unionSites hj hjn (by norm_num) h₇, ?_⟩, fun ⟨hx, h⟩ ↦ ?_⟩
  · rw [enlargeSites, mem_unionSites]
    intro h
    obtain ⟨q, hq, hq'⟩ := mem_enlargeIter.1 h
    obtain ⟨y, hy, rfl⟩ := mem_meeting_iff_exists_cubeOf_eq.1 hq
    have h₈ : y ∈ ℓ.oldNbhd X j 8 := by
      rw [mem_oldNbhd_iff hjn] at h₇ ⊢
      rw [enlargeIter_succ]
      exact mem_enlarge.2 ⟨_, h₇, hq'.symm⟩
    exact (mem_sdiff.1 (hX.sdiff_Ω j hj hjn ▸ h₈)).2 hy
  · have h₈ : x ∈ ℓ.oldNbhd X j 8 := hX.sdiff_Ω j hj hjn ▸ mem_sdiff.2
      ⟨hx, fun h' ↦ h (subset_enlargeSites _ _ _ h')⟩
    by_contra h₇
    rw [mem_oldNbhd_iff hjn] at h₈ h₇
    obtain ⟨q, hq, hq', hxq⟩ := hX.exists_near_mem_layer hj hjn (s := 7) (d := 1) rfl h₈ h₇
    apply h
    rw [enlargeSites, mem_unionSites]
    exact mem_enlargeIter.2 ⟨q, mem_meeting_iff_exists_cubeOf_eq.2 ⟨_,
      (mem_inter.1 (hX.sites_subset_inter_Ω hj hjn hq hq' (centre_mem_sites q))).2,
        cubeOf_centre q⟩, hxq.symm⟩

/-- In `X`, membership in `W_j^{∼7}` is equivalent to lying outside `Ω_{j+1}^∼`
(Core, `eq:old-component`). -/
theorem mem_oldNbhd_seven_iff {j : ℕ} (hj : P.oldOrder n ≤ j) (hjn : j < n) {x : Site C.size}
    (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X) : x ∈ ℓ.oldNbhd X j 7 ↔
      x ∉ (C.r (j + 1) (hjn.trans_le ℓ.ord_le)).enlargeSites 1 (ℓ.Ω (j + 1)) := by
  rw [hX.oldNbhd_seven_eq_sdiff hj hjn, mem_sdiff, and_iff_right hx]

/-- No point of `W_j^{∼7}` belongs to `Ω_{j+1}^∼` (Core, `eq:old-component`). -/
theorem notMem_enlargeSites_Ω_succ {j : ℕ} (hj : P.oldOrder n ≤ j) (hjn : j < n) {x : Site C.size}
    (hx : x ∈ ℓ.oldNbhd X j 7) :
    x ∉ (C.r (j + 1) (hjn.trans_le ℓ.ord_le)).enlargeSites 1 (ℓ.Ω (j + 1)) := by
  rw [hX.oldNbhd_seven_eq_sdiff hj hjn] at hx
  exact (mem_sdiff.1 hx).2

/-- **No test of the step `j + 1` has failed in `X`** (Core, `lem:preparatory-geometry`(ii),
`lem:step-weight-components`): the only pair `(𝖯_k, 𝖰_k)` of the component `W_j^{∼8}` is `(∅, ∅)`.
A cube of `𝖯` in `D₁` lies outside `W_j^{∼4}`, a cube of `𝖰` in `D₃` outside `W_j^{∼6}`, and
`𝖯'^{∼4}` and `𝖰'^{∼2}` would leave `W_j^{∼8}`. -/
theorem piecePairs_eq (h : ℓ.ExtendsIn (ℓ'.step σ hLR) ((C.pi n ℓ.ord_le).unionSites X))
    (hhj : P.oldOrder n ≤ j) :
    ℓ'.piecePairs hk (enlargeIter 8 (ℓ.oldCubes X h.ord_le)) = {(∅, ∅)} := by
  have key : ∀ {s d : ℕ} (_ : s + d = 8) {Y : Finset (C.s (j + 1) hk).Idx},
      (Y ⊆ refine (C.s (j + 1) hk) (C.r (j + 1) hk) (enlargeIter 8 (ℓ.oldCubes X h.ord_le) \
        enlargeIter s (ℓ.oldCubes X h.ord_le))) →
      enlargeIter d (meet (C.s (j + 1) hk) (C.r (j + 1) hk) Y) ⊆
        enlargeIter 8 (ℓ.oldCubes X h.ord_le) → Y = ∅ := by
    refine fun hsd Y hY hsub ↦ eq_empty_of_forall_notMem fun y hy ↦ ?_
    obtain ⟨hy₁, hy₂⟩ := mem_sdiff.1 (mem_refine.1 (hY hy))
    obtain ⟨q, -, hq, hyq⟩ := hX.exists_near_mem_layer hhj h.ord_le hsd hy₁ hy₂
    exact hq (hsub (mem_enlargeIter.2 ⟨_, mem_refine.1 (subset_refine_meet Y hy), hyq⟩))
  ext ⟨p, q⟩
  rw [mem_piecePairs, mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨hp, hq, heq⟩
    obtain rfl : p = ∅ := key (s := 4) rfl (hX.D₁_inter h hhj ▸ hp)
      ((subset_union_left.trans subset_union_right).trans heq.subset)
    exact ⟨rfl, key (s := 6) rfl (hX.D₃_inter h hhj ▸ hq) (subset_union_left.trans heq.subset)⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨empty_subset _, empty_subset _, ?_⟩
    ext c
    simp only [meet_empty, enlargeIter_empty, mem_union, mem_inter, notMem_empty, false_or]
    exact ⟨And.right, fun hc ↦ ⟨(hX.mem_enlargeIter_Zp_iff h hhj le_rfl hc).2 hc, hc⟩⟩

end Label.IsSmallOld

end CoreLean.WilsonLoop
