module

public import CoreLean.WilsonLoop.Core.CascadeRoom
public import CoreLean.WilsonLoop.Core.CubeTestLocality
public import CoreLean.WilsonLoop.Core.EnlargeSites

/-!
# The cubes of a stage in the layers of the sequences — `lem:preparatory-geometry`

The tests which a stage of the operation on `X` removes are those of the cubes `□` of `𝗌_i` in
`X ∩ (Ω_i^{∼4} \ Ω_{i+1}^∼)`, for the indices `i = j` and `i = j + 1` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:preparatory-tests`(ii), (iii)).  For such a cube
`Y = □^{∼4}` lies in `W_i^{∼8} = X \ Ω_{i+1}` and does not meet `W_{i-1}^{∼3} ⊃ Z''_i`: it lies in
one layer of the sequences of the stage, and in `□^{∼4}` the thresholds of the cascade are at most a
number less than one times `ε_i (a₀/a_i)²`.  This is the part of `lem:preparatory-geometry`(iii),
(iv) which the proof of the proposition uses, with the bounds of the numbers `N_{m+1}` of (ii) and
(iii) of that proof.

## Main definitions

* `Label.stageShell`: the points of `X` outside `Ω_{i+1}` and outside `W_{i-1}^{∼3}`, or outside
  `W_h^{∼1}` for `i = h`.

## Main statements

* `Label.IsSmallOld.reducedRegion_succ_subset_oldNbhd`: `Z''_{j+1} ⊂ W_j^{∼3}`.
* `Label.IsSmallOld.cubeSupport_subset_stageShell`: `□^{∼4}` lies in the shell.
* `Label.IsSmallOld.unionSites_sdiff_Ω_subset_cascadeInterior`: `X \ Ω_{i+1} ⊂ X^{∼-1}`.
* `Label.IsSmallOld.stageShell_subset_reducedΩ`,
  `Label.IsSmallOld.stageShell_subset_cascadeInterior`: the shell lies in `Ω''_i` and in `X^{∼-1}`.
* `Label.IsSmallOld.cascadeThreshold_succ_le_of_subset_stageShell`,
  `Label.IsSmallOld.cascadeThreshold_le_of_subset_stageShell`: the thresholds in the shell.

## References

* Core, `lem:preparatory-geometry`, `prop:preparatory-tests`(ii), (iii), `def:cascade`,
  `def:reduced-regions`, `eq:old-component`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ENNReal

namespace CoreLean.WilsonLoop

open Cubes

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n)

/-- **The shell of the index `i` in `X`** (Core, the proof of `prop:preparatory-tests`(ii), (iii)):
the points of `X` outside `Ω_{i+1}`, and outside `W_{i-1}^{∼3}` with the operations of `𝗋_i`, or
outside `W_h^{∼1}` for `i = h`. -/
def stageShell (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (i : ℕ) :
    Finset (Site C.size) :=
  ((C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω (i + 1)) \
    if i = P.oldOrder n then ℓ.oldNbhd X i 1 else ℓ.oldNbhd X (i - 1) 3

namespace IsSmallOld

variable {ℓ} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
include hX

/-- **`Z''_{j+1} ⊂ W_j^{∼3}`** for `h ≤ j < n`, with the operations of `𝗋_{j+1}` (Core,
`lem:preparatory-geometry`(iii)). -/
theorem reducedRegion_succ_subset_oldNbhd {j : ℕ} (hj : P.oldOrder n ≤ j) (hjn : j < n) :
    ℓ.reducedRegion P X (j + 1) ⊆ ℓ.oldNbhd X j 3 := by
  have h₁ := hX.isActive.oldOrder_lt_baseOrder
  rcases lt_or_ge j (P.baseOrder C n) with h | h
  · rw [reducedRegion_of_le_baseOrder (by omega) h hjn]
    rfl
  · refine (hX.reducedRegion_mono (by omega) hjn).trans ?_
    rw [hX.reducedRegion_self]
    rcases h.eq_or_lt with h | h
    · rw [h]
    · exact (hX.oldNbhd_subset_oldNbhd h₁.le h hjn (by norm_num)).trans (oldNbhd_mono (by norm_num))

omit hX in
/-- The shell of the index `i` does not meet `Z''_i`, or `W_h^{∼1}` for `i = h`: its points have no
number of a scale below `i` in the cascade. -/
theorem notMem_cascadeInner_of_mem_stageShell {P : ROperationParams}
    (hX : ℓ.IsSmallOld P.toOperationParams X) {i : ℕ} (hi : P.oldOrder n ≤ i) (hin : i ≤ n)
    {x : Site C.size} (hx : x ∈ ℓ.stageShell P.toOperationParams X i) :
    x ∉ ℓ.cascadeInner P X i := by
  have hx' := (mem_sdiff.1 hx).2
  rcases hi.eq_or_lt with rfl | hi
  · simpa [cascadeInner_oldOrder] using hx'
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hi
    rw [cascadeInner_of_oldOrder_lt hi]
    rw [ite_eq_right hi.ne', Nat.add_sub_cancel] at hx'
    exact fun h ↦ hx' (hX.reducedRegion_succ_subset_oldNbhd (by omega) hin h)

/-- A point of `X` outside `W_h^{∼1}` lies in `Ω_h`, as `X \ Ω_h ⊂ W_h`. -/
theorem mem_Ω_oldOrder_of_notMem_oldNbhd {x : Site C.size}
    (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X) (hx' : x ∉ ℓ.oldNbhd X (P.oldOrder n) 1) :
    x ∈ ℓ.Ω (P.oldOrder n) := by
  by_contra h
  exact hx' (oldNbhd_mono (Nat.zero_le 1) (hX.sdiff_Ω_oldOrder_subset (mem_sdiff.2 ⟨hx, h⟩)))

/-- **The shell of the index `i` lies in `Ω''_i`.** -/
theorem stageShell_subset_reducedΩ {i : ℕ} (hi : P.oldOrder n ≤ i) (hin : i ≤ n) :
    ℓ.stageShell P X i ⊆ ℓ.reducedΩ P X i := by
  intro x hx
  obtain ⟨hx, hx'⟩ := mem_sdiff.1 hx
  rcases hi.eq_or_lt with rfl | hi
  · rw [ite_eq_left rfl] at hx'
    rw [reducedΩ_of_le_oldOrder le_rfl]
    exact hX.mem_Ω_oldOrder_of_notMem_oldNbhd (mem_sdiff.1 hx).1 hx'
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hi
    rw [ite_eq_right hi.ne', Nat.add_sub_cancel] at hx'
    exact (mem_reducedΩ_iff_of_mem_unionSites hi (mem_sdiff.1 hx).1).2 fun h ↦
      hx' (hX.reducedRegion_succ_subset_oldNbhd (by omega) hin h)

/-- **`X \ Ω_{i+1} = W_i^{∼8} ⊂ X^{∼-1}`** for `h ≤ i < n`, with the operation of `𝗋_n` (Core,
`lem:preparatory-geometry`(iv), which has `X^{∼-2}`). -/
theorem unionSites_sdiff_Ω_subset_cascadeInterior {i : ℕ} (hi : P.oldOrder n ≤ i) (hin : i < n) :
    (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω (i + 1) ⊆ ℓ.cascadeInterior X := by
  have hn : n - 1 < n := by omega
  have h₁ : (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω (i + 1) ⊆ ℓ.oldNbhd X (n - 1) 8 := by
    refine (hX.sdiff_Ω i hi hin).subset.trans ?_
    rcases (Nat.le_sub_one_of_lt hin).eq_or_lt with h | h
    · rw [h]
    · exact (hX.oldNbhd_subset_oldNbhd hi h hn (by norm_num)).trans (oldNbhd_mono (by norm_num))
  refine h₁.trans ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h₂ : (C.pi (n + 1) ℓ.ord_le).unionSites X = ℓ.oldNbhd X n 10 := hX.unionSites_eq_oldNbhd
  rw [cascadeInterior, h₂, CubeGrid.shrinkSites, Nat.succ_sub_one, oldNbhd_of_lt n.lt_succ_self,
    oldNbhd_of_lt n.lt_succ_self, CubeGrid.inner_unionSites]
  refine CubeGrid.unionSites_mono (enlargeIter_subset_iff.1 ?_)
  rw [enlargeIter_enlargeIter]
  exact enlargeIter_mono_left (by norm_num) _

/-- The shell of the index `i`, `h ≤ i < n`, lies in `X^{∼-1}`
(`unionSites_sdiff_Ω_subset_cascadeInterior`). -/
theorem stageShell_subset_cascadeInterior {i : ℕ} (hi : P.oldOrder n ≤ i) (hin : i < n) :
    ℓ.stageShell P X i ⊆ ℓ.cascadeInterior X :=
  sdiff_subset.trans (hX.unionSites_sdiff_Ω_subset_cascadeInterior hi hin)

/-- **`□^{∼4}` lies in the shell** (Core, the proof of `prop:preparatory-tests`(ii), (iii)): for a
cube `□` of `𝗌_i` in `X ∩ (Ω_i^{∼4} \ Ω_{i+1}^∼)`, `h ≤ i < n`, where for `i = h` the set `□^{∼4}`
does not meet `W_h^{∼1}`. -/
theorem cubeSupport_subset_stageShell (hL : 28 ≤ C.L) {i : ℕ} (hi : P.oldOrder n ≤ i) (hin : i < n)
    {c : (C.s i (hin.trans_le ℓ.ord_le).le).Idx}
    (hc : c ∈ (C.s i (hin.trans_le ℓ.ord_le).le).inner ((C.pi n ℓ.ord_le).unionSites X ∩
      ((C.r i (hin.trans_le ℓ.ord_le).le).enlargeSites 4 (ℓ.Ω i) \
        (C.r (i + 1) (hin.trans_le ℓ.ord_le)).enlargeSites 1 (ℓ.Ω (i + 1)))))
    (hd : i = P.oldOrder n → Disjoint (cubeSupport C i (hin.trans_le ℓ.ord_le).le c 4)
      (ℓ.oldNbhd X i 1)) :
    cubeSupport C i (hin.trans_le ℓ.ord_le).le c 4 ⊆ ℓ.stageShell P X i := by
  have hl : C.L + 4 ≤ C.L ^ 2 := by nlinarith
  have hk := hin.trans_le ℓ.ord_le
  obtain ⟨hx₁, hx₂⟩ := mem_inter.1 (CubeGrid.mem_inner.1 hc (CubeGrid.centre_mem_sites c))
  obtain ⟨hx₂, hx₃⟩ := mem_sdiff.1 hx₂
  -- `□^{∼4}` does not meet `Ω_{i+1}`
  have hΩ : Disjoint (cubeSupport C i hk.le c 4) (ℓ.Ω (i + 1)) := by
    refine (CubeSystem.disjoint_cubeSupport_unionSites i.le_succ hk c (fun h ↦ hx₃ ?_)
      hl).mono_right (CubeGrid.subset_unionSites_meeting _)
    rwa [CubeGrid.enlargeSites, CubeGrid.mem_unionSites, enlargeIter_one]
  have hX' : cubeSupport C i hk.le c 4 ⊆ (C.pi n ℓ.ord_le).unionSites X := by
    have h : (C.s i hk.le).centre c ∈ ℓ.oldNbhd X i 8 :=
      hX.sdiff_Ω i hi hin ▸ mem_sdiff.2 ⟨hx₁, fun h ↦ hx₃ (CubeGrid.subset_enlargeSites _ _ _ h)⟩
    refine (CubeSystem.cubeSupport_subset_unionSites_enlarge_cubeOf i.le_succ hk c hl).trans
      (Subset.trans ?_ (hX.oldNbhd_subset_unionSites hi hin (by norm_num : 9 ≤ 10)))
    rw [oldNbhd_of_lt hin, CubeGrid.mem_unionSites] at h
    rw [oldNbhd_of_lt hin, enlargeIter_succ]
    exact CubeGrid.unionSites_mono (enlarge_mono (singleton_subset_iff.2 h))
  refine subset_sdiff.2 ⟨subset_sdiff.2 ⟨hX', hΩ⟩, ?_⟩
  split_ifs with h
  · exact hd h
  · obtain ⟨j, hj, rfl⟩ : ∃ j, P.oldOrder n ≤ j ∧ i = j + 1 := ⟨i - 1, by omega, by omega⟩
    rw [Nat.add_sub_cancel, oldNbhd_of_lt (by omega : j < n)]
    refine CubeSystem.disjoint_cubeSupport_unionSites le_rfl hk.le c (fun h' ↦ ?_) hl
    -- otherwise a cube of `𝗋_i` which meets `Ω_i` would lie in `W_{i-1}^{∼8}`
    rw [← enlargeIter_succ] at h'
    obtain ⟨q, hq, hq'⟩ := mem_enlargeIter.1 (CubeGrid.mem_unionSites.1 hx₂)
    obtain ⟨x, hx, rfl⟩ := CubeGrid.mem_meeting_iff_exists_cubeOf_eq.1 hq
    obtain ⟨w, hw, hw'⟩ := mem_enlargeIter.1 h'
    have h₈ : x ∈ ℓ.oldNbhd X j 8 := by
      rw [oldNbhd_of_lt (by omega : j < n)]
      exact CubeGrid.mem_unionSites.2 (mem_enlargeIter.2 ⟨w, hw, hw'.trans hq'.symm⟩)
    exact (mem_sdiff.1 (hX.sdiff_Ω j hj (by omega) ▸ h₈)).2 hx

/-- A point of the shell of the index `i` lies in `Ω_{l}` for `l < i`, for the domains of the
label. -/
theorem mem_Ω_of_mem_stageShell {i l : ℕ} (hl : P.oldOrder n ≤ l) (hli : l + 1 < i) (hin : i ≤ n)
    {x : Site C.size} (hx : x ∈ ℓ.stageShell P X i) : x ∈ ℓ.Ω (l + 1) := by
  obtain ⟨hx, hx'⟩ := mem_sdiff.1 hx
  rw [ite_eq_right (by omega)] at hx'
  by_contra h
  have h₁ : x ∈ ℓ.oldNbhd X l 8 := hX.sdiff_Ω l hl (by omega) ▸ mem_sdiff.2 ⟨(mem_sdiff.1 hx).1, h⟩
  exact hx' (oldNbhd_mono (by norm_num)
    (hX.oldNbhd_subset_oldNbhd hl (by omega : l < i - 1) (by omega) (by norm_num) h₁))

end IsSmallOld

/-! ### The thresholds of the cascade in the shell -/

namespace IsSmallOld

variable {ℓ} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {ε : ℕ → ℝ≥0∞} {m : ℕ}
  (hX : ℓ.IsSmallOld P.toOperationParams X)

/-- A threshold is at most a bound of the numbers of its corners, if they have numbers. -/
theorem cascadeThreshold_le {t : ℝ≥0∞}
    {p : Site C.size × Fin 4 × Fin 4}
    (h : ∀ x ∈ plaqCorners p.1 p.2.1 p.2.2, ∃ q, ℓ.cascadeMarks P X ε m x = {q} ∧ q.2 ≤ t) :
    ℓ.cascadeThreshold P X ε m p ≤ t := by
  rw [cascadeThreshold_of_forall_nonempty fun x hx ↦ by
    obtain ⟨q, hq, -⟩ := h x hx
    rw [hq]; exact singleton_nonempty q]
  refine Finset.sup_le fun x hx ↦ ?_
  obtain ⟨q, hq, hqt⟩ := h x hx
  rwa [hq, sup_singleton]

include hX

/-- **The thresholds `T_{m+1}` in the shell of the index `j = h + m`** (Core, the proof of
`prop:preparatory-tests`(ii)): they are at most `(1 - ¾ β) ε_j (a₀/a_j)²`, for `L ≥ 28` and
`ε_{j+1} ≤ 2 ε_j`. -/
theorem cascadeThreshold_succ_le_of_subset_stageShell (hL : 28 ≤ C.L) (hm : P.oldOrder n + m < n)
    (hε : ε (P.oldOrder n + m + 1) ≤ 2 * ε (P.oldOrder n + m)) {p : Site C.size × Fin 4 × Fin 4}
    (hp : plaqCorners p.1 p.2.1 p.2.2 ⊆
      ℓ.stageShell P.toOperationParams X (P.oldOrder n + m)) :
    ℓ.cascadeThreshold P X ε (m + 1) p ≤
      C.cascadeNumber ε (1 - 3 / 4 * P.β) (P.oldOrder n + m) := by
  refine cascadeThreshold_le fun x hx ↦ ?_
  have hβ := P.β_pos
  have hβ' := P.β_le
  have hxs := hp hx
  obtain ⟨hxX, hxΩ⟩ := mem_sdiff.1 (mem_sdiff.1 hxs).1
  have hxc := notMem_cascadeInner_of_mem_stageShell hX (Nat.le_add_right _ _) hm.le hxs
  have h₀ := hX.isActive.oldOrder_lt_baseOrder
  by_cases hr : x ∈ ℓ.reducedRegion P.toOperationParams X (P.oldOrder n + m + 1)
  · -- `x ∈ Z''_{j+1}`: the number of the scale `j`, and `j ≤ n₀`
    have hj : P.oldOrder n + m ≤ P.baseOrder C n := by
      by_contra! hj
      have h₁ := hX.reducedRegion_mono (by omega) hm hr
      rw [hX.reducedRegion_self] at h₁
      have h₂ := (mem_sdiff.1 hxs).2
      rw [ite_eq_right (by omega)] at h₂
      rcases (Nat.le_sub_one_of_lt hj).eq_or_lt with h | h
      · exact h₂ (h ▸ h₁)
      · exact h₂ (oldNbhd_mono (by norm_num)
          (hX.oldNbhd_subset_oldNbhd h₀.le h (by omega) (by norm_num) h₁))
    refine ⟨_, hX.cascadeMarks_of_mem_reducedRegion (Nat.le_add_right _ _) (by omega) hr hxc,
      CubeSystem.cascadeNumber_le_cascadeNumber ?_⟩
    rw [show P.oldOrder n + (m + 1) - (P.oldOrder n + m) + 1 = 2 by omega,
      show 2 * (P.oldOrder n + m - P.baseOrder C n - 1) = 0 by omega]
    norm_num
    linarith
  -- `x ∈ D_j`: a number of the scale `j + 1` with a factor of at most `12`
  have hL' : (784 : ℝ) ≤ (C.L : ℝ) ^ 2 := by
    have : (28 : ℝ) ≤ C.L := by exact_mod_cast hL
    nlinarith
  have key {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 12) : C.cascadeNumber ε c (P.oldOrder n + m + 1) ≤
      C.cascadeNumber ε (1 - 3 / 4 * P.β) (P.oldOrder n + m) := by
    refine (CubeSystem.cascadeNumber_succ_le hc hε).trans
      (CubeSystem.cascadeNumber_le_cascadeNumber ?_)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hxc' : x ∉ ℓ.cascadeInner P X (P.oldOrder n + (m + 1)) := by
    rwa [cascadeInner_of_oldOrder_lt (by omega)]
  have hxΩ' : x ∉ ℓ.Ω (P.oldOrder n + (m + 1) + 1) := fun h ↦ hxΩ (ℓ.Ω_succ_subset _ h)
  rcases le_or_gt (P.oldOrder n + (m + 1)) (P.baseOrder C n) with hj | hj
  · exact ⟨_, hX.cascadeMarks_of_le_baseOrder hj hxX hxΩ' hxc', key (by linarith) (by linarith)⟩
  · obtain ⟨l, hl₀, hlj, hxl, hxl'⟩ := exists_mem_cascadeDomain
      (by omega : P.baseOrder C n ≤ P.oldOrder n + m) hxX hxΩ
    have hl : P.oldOrder n + m ≤ l + 1 := by
      by_contra! h
      exact hxl' (hX.mem_Ω_of_mem_stageShell (by omega) h hm.le hxs)
    refine ⟨_, hX.cascadeMarks_of_baseOrder_lt hj hl₀ (by omega) hxX hxl hxl' hxc', ?_⟩
    have h4 : (2 : ℝ) ^ (2 * (P.oldOrder n + (m + 1) - l - 1)) ≤ 4 :=
      (pow_le_pow_right₀ one_le_two (by omega : _ ≤ 2)).trans (by norm_num)
    refine key ?_ ?_
    · have : 0 ≤ 1 - P.β / 2 := by linarith
      split_ifs <;> positivity
    · have h3 : (if P.oldOrder n + (m + 1) = n ∧ n - 1 ≤ l then (3 : ℝ) else 1) * (1 - P.β / 2) ≤
          3 := by split_ifs <;> linarith
      calc _ ≤ 3 * (4 : ℝ) := mul_le_mul h3 h4 (by positivity) (by norm_num)
        _ = 12 := by norm_num

/-- **The thresholds `T_m` in the shell of the index `j = h + m < n`** are at most
`(1 - ½ β) ε_j (a₀/a_j)²` (Core, the proof of `prop:preparatory-tests`(iii), where this is used for
the stage `m + 1`). -/
theorem cascadeThreshold_le_of_subset_stageShell (hm : P.oldOrder n + m < n)
    {p : Site C.size × Fin 4 × Fin 4}
    (hp : plaqCorners p.1 p.2.1 p.2.2 ⊆
      ℓ.stageShell P.toOperationParams X (P.oldOrder n + m)) :
    ℓ.cascadeThreshold P X ε m p ≤ C.cascadeNumber ε (1 - P.β / 2) (P.oldOrder n + m) := by
  refine cascadeThreshold_le fun x hx ↦ ?_
  have hxs := hp hx
  obtain ⟨hxX, hxΩ⟩ := mem_sdiff.1 (mem_sdiff.1 hxs).1
  have hxc := notMem_cascadeInner_of_mem_stageShell hX (Nat.le_add_right _ _) hm.le hxs
  have h₀ := hX.isActive.oldOrder_lt_baseOrder
  rcases le_or_gt (P.oldOrder n + m) (P.baseOrder C n) with hj | hj
  · exact ⟨_, hX.cascadeMarks_of_le_baseOrder hj hxX hxΩ hxc, le_rfl⟩
  · obtain ⟨l, hl₀, hlj, hxl, hxl'⟩ := exists_mem_cascadeDomain hj.le hxX hxΩ
    have hl : P.oldOrder n + m ≤ l + 1 := by
      by_contra! h
      exact hxl' (hX.mem_Ω_of_mem_stageShell (by omega) h hm.le hxs)
    refine ⟨_, hX.cascadeMarks_of_baseOrder_lt hj hl₀ hlj hxX hxl hxl' hxc, le_of_eq ?_⟩
    rw [ite_eq_right (by omega), show 2 * (P.oldOrder n + m - l - 1) = 0 by omega, one_mul,
      pow_zero, mul_one]

end IsSmallOld

end Label

end CoreLean.WilsonLoop
