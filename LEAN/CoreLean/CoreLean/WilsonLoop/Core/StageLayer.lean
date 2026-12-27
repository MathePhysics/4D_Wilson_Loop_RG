module

public import CoreLean.WilsonLoop.Core.ChainCutRegularData
public import CoreLean.WilsonLoop.Core.StageCubeTests

/-!
# The part of `X` next to `D_j` — `prop:preparatory-tests`(iv), (vi)

At the stage `m` of the operation on `X`, `j = h + m`, the set `D_j = X ∩ (Ω''_{j+1} \ Ω_{j+1})`
is added to the domain of the scale `j + 1`.  The blocks of `T^{(j+1)}` in `D_j` and the plaquettes
of the layer `j` which contain a bond of `𝖻(D_j)` lie in the part of `X \ Ω_{j+1}` outside `Z''_j`,
for `j = h` outside `W_h^{∼1}`: these are the points of `X` which have a number of the scale `j` in
the cascade of the stage `m` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:cascade`(ii),
(iii)).
There the thresholds of the stage `m + 1` are at most `L² 4^{N₀} ε_j (a₀/a_j)²`, which is what the
proof of `prop:preparatory-tests`(vi) uses of the cascade.

## Main definitions

* `Label.cascadeLayer`: this part of `X`.

## Main statements

* `Label.IsSmallOld.stageDomain_subset_cascadeLayer`: it contains `D_j`.
* `Label.IsSmallOld.plaqCells_subset_cascadeLayer`: it contains the blocks of the plaquettes of the
  layer `j` with a bond of `𝖻(D_j)`.
* `Label.IsSmallOld.cascadeThreshold_succ_le_of_subset_cascadeLayer`: the thresholds in it.

## References

* Core, `prop:preparatory-tests`(iv), (vi), `def:cascade`, `def:successive-sequences`,
  `lem:reduced-regions`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ENNReal

namespace CoreLean.WilsonLoop

open Cubes Blocks

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n)

/-- **The points of `X` with a number of the scale `i` in the cascade** of the stage `i - h` (Core,
`def:cascade`(ii), (iii)): the points of `X` outside `Ω_{i+1}` and outside `Z''_i`, for `i = h`
outside `W_h^{∼1}`. -/
def cascadeLayer (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (i : ℕ) :
    Finset (Site C.size) :=
  ((C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω (i + 1)) \ ℓ.cascadeInner P X i

namespace IsSmallOld

variable {ℓ} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X)
include hX

/-- The points of `X` with a number of the scale `i` lie in `Ω''_i`. -/
theorem cascadeLayer_subset_reducedΩ {i : ℕ} (hi : P.oldOrder n ≤ i) :
    ℓ.cascadeLayer P X i ⊆ ℓ.reducedΩ P.toOperationParams X i := fun x hx ↦ by
  obtain ⟨hx, hx'⟩ := mem_sdiff.1 hx
  rcases hi.eq_or_lt with rfl | hi
  · rw [cascadeInner_oldOrder] at hx'
    rw [reducedΩ_of_le_oldOrder le_rfl]
    exact hX.mem_Ω_oldOrder_of_notMem_oldNbhd (mem_sdiff.1 hx).1 hx'
  · rw [cascadeInner_of_oldOrder_lt hi] at hx'
    exact (mem_reducedΩ_iff_of_mem_unionSites hi (mem_sdiff.1 hx).1).2 hx'

/-- **The points within `2 a_j` of `D_j` do not lie in `Z''_j`**, for `j = h` not in `W_h^{∼1}`
(Core, `lem:reduced-regions`(i)). -/
theorem notMem_cascadeInner_of_dinf_le (hL : 28 ≤ C.L) {j : ℕ} (hj : P.oldOrder n ≤ j) (hjn : j < n)
    {x w : Site C.size} (hw : w ∈ ℓ.stageDomain P.toOperationParams X j)
    (hxw : dinf x w ≤ 2 * C.L ^ j) : x ∉ ℓ.cascadeInner P X j := fun hx ↦ by
  obtain ⟨hwX, hwΩ⟩ := mem_inter.1 hw
  have hwΩ := (mem_sdiff.1 hwΩ).1
  rcases hj.eq_or_lt with rfl | hj
  · rw [cascadeInner_oldOrder] at hx
    have h := hX.two_mul_pow_lt_dinf_of_notMem_reducedRegion hL (Nat.lt_succ_self _) hjn hx
      ((mem_reducedΩ_iff_of_mem_unionSites (Nat.lt_succ_self _) hwX).1 hwΩ)
    have := Nat.pow_le_pow_right C.L_pos (P.oldOrder n).le_succ
    omega
  · rw [cascadeInner_of_oldOrder_lt hj] at hx
    have hxX := hX.reducedRegion_subset_unionSites j hx
    refine (hX.distGE_reducedΩ hL (by omega) (hjn.trans_le ℓ.ord_le)).notMem_of_dinf_le hwΩ
      (fun h ↦ mem_compl.1 h (hX.reducedΩ_succ_subset _ hwΩ)) (hxw.trans ?_)
      (mem_compl.2 fun h ↦ (mem_reducedΩ_iff_of_mem_unionSites hj hxX).1 h hx)
    have : 0 < C.L ^ C.eM := pow_pos C.L_pos _
    nlinarith [pow_pos C.L_pos j]

/-- **`D_j` consists of points with a number of the scale `j`.** -/
theorem stageDomain_subset_cascadeLayer (hL : 28 ≤ C.L) {j : ℕ} (hj : P.oldOrder n ≤ j)
    (hjn : j < n) : ℓ.stageDomain P.toOperationParams X j ⊆ ℓ.cascadeLayer P X j := fun x hx ↦ by
  obtain ⟨hxX, hxΩ⟩ := mem_inter.1 hx
  exact mem_sdiff.2 ⟨mem_sdiff.2 ⟨hxX, (mem_sdiff.1 hxΩ).2⟩,
    hX.notMem_cascadeInner_of_dinf_le hL hj hjn hx ((dinf_self x).trans_le (Nat.zero_le _))⟩

/-- **The blocks of a plaquette of `T^{(j)}`, `h ≤ j < n`, with no corner in `Ω_{j+1}` which
contains a bond of `𝖻(D_j)`** consist of points with a number of the scale `j`, within `2 a_j` of
`D_j` (Core, the proofs of `prop:preparatory-tests`(vi) and `lem:label-data-real`(i)). -/
theorem plaqCells_subset_cascadeLayer_of_notMem (hL : 28 ≤ C.L) {m : ℕ} (hm : P.oldOrder n + m < n)
    {p : Site (C.cellNum (P.oldOrder n + m)) × Fin 4 × Fin 4}
    (hlt : p.2.1 ≠ p.2.2) (hno : ∀ x ∈ DomainSeq.plaqCornerSites (P.oldOrder n + m)
      (hm.trans_le ℓ.ord_le).le p, x ∉ ℓ.Ω (P.oldOrder n + m + 1))
    {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∈ bondsIn (plaqCorners p.1 p.2.1 p.2.2))
    (hbD : b ∈ ℓ.stageFineBonds P.toOperationParams X (P.oldOrder n + m) hm) :
    C.plaqCells (hm.trans_le ℓ.ord_le).le p ⊆ ℓ.cascadeLayer P X (P.oldOrder n + m) ∧
      ∀ x ∈ C.plaqCells (hm.trans_le ℓ.ord_le).le p,
        ∃ w ∈ ℓ.stageDomain P.toOperationParams X (P.oldOrder n + m),
          dinf x w ≤ 2 * C.L ^ (P.oldOrder n + m) := by
  have hj := hm.trans_le ℓ.ord_le
  -- the end of `b` in `D_j` is a corner of the plaquette
  obtain ⟨w, hw, hwD⟩ : ∃ w ∈ C.plaqCells hj.le p,
      w ∈ ℓ.stageDomain P.toOperationParams X (P.oldOrder n + m) := by
    obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
    rcases Scales.mem_bondsMeeting.1 (mem_stageFineBonds.1 hbD).1 with h | h
    · exact ⟨_, Scales.centre_mem_plaqCells h₁, h⟩
    · exact ⟨_, Scales.centre_mem_plaqCells h₂, h⟩
  obtain ⟨hwX, hwΩ⟩ := mem_inter.1 hwD
  refine ⟨fun x hx ↦ ?_, fun x hx ↦
    ⟨w, hwD, Scales.dinf_le_two_mul_of_mem_plaqCells hlt hx hw⟩⟩
  have hd := Scales.dinf_le_two_mul_of_mem_plaqCells hlt hx hw
  refine mem_sdiff.2 ⟨mem_sdiff.2 ⟨?_, fun hxΩ ↦ ?_⟩,
    hX.notMem_cascadeInner_of_dinf_le hL (Nat.le_add_right _ _) hm hwD hd⟩
  · by_contra hxX
    refine (mem_sdiff.1 hwΩ).2 (ℓ.toDomainSeq.Ω_anti hm (hX.mem_Ω_of_dinf_le hwX hxX ?_))
    rw [dinf_comm]
    have h₁ : C.L ^ (P.oldOrder n + m) < C.L ^ n := Nat.pow_lt_pow_right C.one_lt_L hm
    have h₂ := C.two_mul_pow_le_M_mul_R_mul_pow n n
    omega
  · exact hno _ (Scales.centre_cubeOf_mem_plaqCornerSites hx)
      (((ℓ.toDomainSeq.isUnion_cells_succ hj.le).mem_iff_centre x).1 hxΩ)

/-- **The blocks of a plaquette of the layer `j` which contains a bond of `𝖻(D_j)`** consist of
points with a number of the scale `j` (Core, the proof of `prop:preparatory-tests`(vi)); the layer
is that of the sequence of the stage `m`, `j = h + m`. -/
theorem plaqCells_subset_cascadeLayer (hL : 28 ≤ C.L) {m : ℕ} (hm : P.oldOrder n + m < n)
    {p : Site (C.cellNum (P.oldOrder n + m)) × Fin 4 × Fin 4}
    (hp : p ∈ (hX.stageSeq hL m).layerPlaquettes (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le)
    {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∈ bondsIn (plaqCorners p.1 p.2.1 p.2.2))
    (hbD : b ∈ ℓ.stageFineBonds P.toOperationParams X (P.oldOrder n + m) hm) :
    C.plaqCells (hm.trans_le ℓ.ord_le).le p ⊆ ℓ.cascadeLayer P X (P.oldOrder n + m) := by
  obtain ⟨hlt, -, hno⟩ := (DomainSeq.mem_layerPlaquettes _).1 hp
  rw [stageSeq_Ω, stageΩ_of_gt (Nat.lt_succ_self _)] at hno
  exact (hX.plaqCells_subset_cascadeLayer_of_notMem hL hm hlt.ne hno hb hbD).1

/-- **The thresholds `T_{m+1}` at the points with a number of the scale `j = h + m`** (Core, the
proof of `prop:preparatory-tests`(vi)): they are at most `L² 4^{N₀} ε_j (a₀/a_j)²`, for `L ≥ 28` and
`ε_{j+1} ≤ 2 ε_j`. -/
theorem cascadeThreshold_succ_le_of_subset_cascadeLayer {ε : ℕ → ℝ≥0∞} {m : ℕ} (hL : 28 ≤ C.L)
    (hm : P.oldOrder n + m < n)
    (hε : ε (P.oldOrder n + m + 1) ≤ 2 * ε (P.oldOrder n + m)) {p : Site C.size × Fin 4 × Fin 4}
    (hp : plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.cascadeLayer P X (P.oldOrder n + m)) :
    ℓ.cascadeThreshold P X ε (m + 1) p ≤
      C.cascadeNumber ε ((C.L : ℝ) ^ 2 * 4 ^ P.startDepth C n) (P.oldOrder n + m) := by
  refine cascadeThreshold_le fun x hx ↦ ?_
  have hβ := P.β_pos
  have hβ' := P.β_le
  obtain ⟨hxs, hxc⟩ := mem_sdiff.1 (hp hx)
  obtain ⟨hxX, hxΩ⟩ := mem_sdiff.1 hxs
  have h₀ := hX.isActive.oldOrder_lt_baseOrder
  have hbase : P.baseOrder C n = n - P.startDepth C n := rfl
  have hL' : (784 : ℝ) ≤ (C.L : ℝ) ^ 2 := by
    have : (28 : ℝ) ≤ C.L := by exact_mod_cast hL
    nlinarith
  have h4 {a : ℕ} (ha : a ≤ P.startDepth C n) : (2 : ℝ) ^ (2 * a) ≤ 4 ^ P.startDepth C n := by
    rw [pow_mul]
    norm_num
    exact pow_le_pow_right₀ (by norm_num) ha
  have h4' : (1 : ℝ) ≤ 4 ^ P.startDepth C n := one_le_pow₀ (by norm_num)
  by_cases hr : x ∈ ℓ.reducedRegion P.toOperationParams X (P.oldOrder n + m + 1)
  · -- `x ∈ Z''_{j+1}`: the number of the scale `j`
    refine ⟨_, hX.cascadeMarks_of_mem_reducedRegion (Nat.le_add_right _ _) (by omega) hr hxc,
      CubeSystem.cascadeNumber_le_cascadeNumber ?_⟩
    refine mul_le_mul ?_ (h4 (by omega)) (by positivity) (by positivity)
    have : (2⁻¹ : ℝ) ^ (P.oldOrder n + (m + 1) - (P.oldOrder n + m) + 1) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  -- `x ∈ D_j`: a number of the scale `j + 1`
  have key {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 3 * 4 ^ P.startDepth C n) :
      C.cascadeNumber ε c (P.oldOrder n + m + 1) ≤
        C.cascadeNumber ε ((C.L : ℝ) ^ 2 * 4 ^ P.startDepth C n) (P.oldOrder n + m) := by
    refine (CubeSystem.cascadeNumber_succ_le hc hε).trans
      (CubeSystem.cascadeNumber_le_cascadeNumber ?_)
    rw [div_le_iff₀ (by positivity)]
    calc 2 * c ≤ 6 * 4 ^ P.startDepth C n := by linarith
      _ ≤ (C.L : ℝ) ^ 2 * (C.L : ℝ) ^ 2 * 4 ^ P.startDepth C n := by gcongr; nlinarith
      _ = _ := by ring
  have hxc' : x ∉ ℓ.cascadeInner P X (P.oldOrder n + (m + 1)) := by
    rwa [cascadeInner_of_oldOrder_lt (by omega)]
  have hxΩ' : x ∉ ℓ.Ω (P.oldOrder n + (m + 1) + 1) := fun h ↦ hxΩ (ℓ.Ω_succ_subset _ h)
  rcases le_or_gt (P.oldOrder n + (m + 1)) (P.baseOrder C n) with hj | hj
  · exact ⟨_, hX.cascadeMarks_of_le_baseOrder hj hxX hxΩ' hxc', key (by linarith) (by linarith)⟩
  · obtain ⟨l, hl₀, hlj, hxl, hxl'⟩ := exists_mem_cascadeDomain
      (by omega : P.baseOrder C n ≤ P.oldOrder n + m) hxX hxΩ
    refine ⟨_, hX.cascadeMarks_of_baseOrder_lt hj hl₀ (by omega) hxX hxl hxl' hxc', ?_⟩
    have h : 0 ≤ 1 - P.β / 2 := by linarith
    refine key (by split_ifs <;> positivity) ?_
    refine mul_le_mul ?_ (h4 (by omega)) (by positivity) (by norm_num)
    split_ifs <;> linarith

end IsSmallOld

end Label

end CoreLean.WilsonLoop
