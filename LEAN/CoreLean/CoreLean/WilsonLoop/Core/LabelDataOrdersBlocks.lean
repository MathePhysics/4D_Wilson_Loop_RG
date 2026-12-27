module

public import CoreLean.WilsonLoop.Core.BoundaryBonds
public import CoreLean.WilsonLoop.Core.JacobianLevelTerm
public import CoreLean.WilsonLoop.Core.LabelDataReal

/-!
# The blocks of a stage in the far part of a component

## Main statements

* `Label.IsSmallOld.stageDomain_subset_oldFarSites` puts the gauge blocks in `𝖷_⋆`.
* `Label.IsSmallOld.bondCells_subset_oldFarSites_of_mem_stageCoarseBonds` includes the
  neighbouring block even when only one end of the coarse bond lies in `D_j`.
* `DomainSeq.plaqDev_le_of_le_plaqMinLayer` reads the bound at the scale of a domain.

## References

Core `lem:label-data-real`(ii), the induction step for (i), and `cor:label-data-orders`(iii).
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Blocks Cubes

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)

include hX

/-- The first excluded region `Z''_{h+1}` is `W_h^{∼3}`. Thus a point outside it is more
than one side of `𝗋_{h+1}` away from `W_h^{∼2}` (Core, `def:reduced-regions`). -/
theorem lt_dinf_of_notMem_reducedRegion_succ_oldOrder {x y : Site C.size}
    (hx : x ∉ ℓ.reducedRegion P X (P.oldOrder n + 1)) (hy : y ∈ ℓ.oldNbhd X (P.oldOrder n) 2) :
    C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) < dinf x y := by
  rw [reducedRegion_of_le_baseOrder (Nat.lt_succ_self _) hX.isActive.oldOrder_lt_baseOrder
    hX.oldOrder_lt, Nat.succ_sub_one] at hx
  have h := distGE_oldNbhd hX.oldOrder_lt 2 1 y hy x (mem_compl.2 hx)
  rw [one_mul, dinf_comm] at h
  have := C.two_mul_pow_le_M_mul_R_mul_pow (P.oldOrder n + 1) (P.oldOrder n + 1)
  have := pow_pos C.L_pos (P.oldOrder n + 1)
  omega

/-- Every point of `D_j` belongs to `𝖷_⋆` (Core, `lem:label-data-real`(ii)). -/
theorem stageDomain_subset_oldFarSites {j : ℕ} (hj : P.oldOrder n ≤ j) :
    ℓ.stageDomain P X j ⊆ ℓ.oldFarSites P X := by
  intro x hx
  obtain ⟨hxX, hxΩ⟩ := mem_inter.1 hx
  have ho := (mem_reducedΩ_iff_of_mem_unionSites (Nat.lt_succ_of_le hj) hxX).1
    (mem_sdiff.1 hxΩ).1
  refine mem_oldFarSites.2 ⟨hxX, fun y hy ↦ ?_⟩
  have := hX.lt_dinf_of_notMem_reducedRegion_succ_oldOrder
    (fun h ↦ ho (hX.reducedRegion_mono (Nat.le_succ _) (Nat.succ_le_succ hj) h)) hy
  omega

/-- Both blocks of a bond of `𝖼(D_j)` lie in `𝖷_⋆` (Core, `lem:label-data-real`, step for (i)).
At `j = h` the neighbouring block uses part of the margin between the second and third
enlargements. At later stages the separation of consecutive reduced regions suffices. -/
theorem bondCells_subset_oldFarSites_of_mem_stageCoarseBonds (hL : 28 ≤ C.L)
    {j : ℕ} (hj : P.oldOrder n ≤ j) {hjn : j < n} {c : Fin 4 × Site (C.cellNum (j + 1))}
    (hc : c ∈ ℓ.stageCoarseBonds P X j hjn) :
    C.bondCells (hjn.trans_le ℓ.ord_le) c ⊆ ℓ.oldFarSites P X := by
  have hk := hjn.trans_le ℓ.ord_le
  have hD := (mem_stageCoarseBonds.1 hc).1
  have hW := Scales.mem_bondsWithin.1 (hX.bondsMeeting_stageDomain_subset_bondsWithin hk le_rfl hD)
  have hu := (CubeGrid.isUnion_unionSites X).of_dvd
    ((Scales.cells_side_dvd_cells hk ℓ.ord_le hjn).trans (C.cells_side_dvd_pi ℓ.ord_le))
  obtain ⟨w, hw, hwD⟩ : ∃ w ∈ C.bondCells hk c, w ∈ ℓ.stageDomain P X j := by
    rcases Scales.mem_bondsMeeting.1 hD with h | h
    · exact ⟨_, C.centre_mem_bondCells_left hk c, h⟩
    · exact ⟨_, C.centre_mem_bondCells_right hk c, h⟩
  have hwX := (mem_inter.1 hwD).1
  have ho := (mem_reducedΩ_iff_of_mem_unionSites (Nat.lt_succ_of_le hj) hwX).1
    (mem_sdiff.1 (mem_inter.1 hwD).2).1
  intro x hx
  refine mem_oldFarSites.2 ⟨C.bondCells_subset hk hu hW.1 hW.2 hx, fun y hy ↦ ?_⟩
  have hd := Scales.dinf_le_two_mul_of_mem_bondCells hx hw
  rcases hj.eq_or_lt with rfl | hj
  · have hs := hX.lt_dinf_of_notMem_reducedRegion_succ_oldOrder ho hy
    have ht := dinf_triangle w x y
    change dinf x w ≤ 2 * C.L ^ (P.oldOrder n + 1) at hd
    rw [dinf_comm x w] at hd
    have hM := C.two_mul_pow_mul_pow_le_M_mul_R_mul_pow (e := 1)
      (by have := C.eM₂_add_two_le; omega) (P.oldOrder n + 1) (P.oldOrder n + 1)
    rw [pow_one, mul_assoc] at hM
    have := Nat.mul_le_mul_right (C.L ^ (P.oldOrder n + 1)) hL
    omega
  · have hM := C.L_le_M
    have hle : dinf x w ≤ 27 * C.M * C.L ^ j + 1 := by
      rw [pow_succ'] at hd
      exact hd.trans (by nlinarith [Nat.mul_le_mul_right (C.L ^ j) hM])
    have hx' : x ∉ ℓ.reducedRegion P X j := fun h ↦ by
      have := hX.distGE_reducedRegion_succ hL hj hjn x h w (mem_compl.2 ho)
      omega
    have := hX.lt_dinf_of_notMem_reducedRegion_succ_oldOrder
      (fun h ↦ hx' (hX.reducedRegion_mono (Nat.le_succ _) hj h)) hy
    omega

end Label.IsSmallOld

/-- On the domain of scale `j` all corners have layer index at least `j`. Read the plaquette
estimate of `lem:label-data-real`(ii) there in units of `a_j`, in either orientation. -/
theorem DomainSeq.plaqDev_le_of_le_plaqMinLayer {S : Scales} {e : ℕ} {he : e ≤ S.mT}
    {R : ℕ} (D : DomainSeq S e he R) {N : ℕ} {G : GaugeGroup N} {V : GField G S.size}
    {W : Finset (Site S.size)} {t : ℝ} (ht : 0 ≤ t)
    (hV : ∀ p ∈ plaquettesIn W, (plaqDev V p : ℝ) ≤
      t * (S.spacing 0 / S.spacing (D.plaqMinLayer p)) ^ 2)
    {j : ℕ} {x : Site S.size} {μ ν : Fin 4} (hx : plaqCorners x μ ν ⊆ W)
    (hΩ : plaqCorners x μ ν ⊆ D.Ω j) :
    (plaqDev V (x, μ, ν) : ℝ) ≤ t * (S.spacing 0 / S.spacing j) ^ 2 := by
  refine plaqDev_le_of_forall_mem_plaquettesIn (by positivity) (fun p hp ↦ ?_)
    (subset_inter hx hΩ)
  have hj : j ≤ D.plaqMinLayer p := Finset.le_inf' _ _ fun z hz ↦
    (D.toDomSeq.mem_iff z j).1 (D.mem_toDomSeq_Ω.2 (mem_inter.1 ((mem_plaquettesIn.1 hp).2 hz)).2)
  exact (hV p (plaquettesIn_mono inter_subset_left hp)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (S.spacing_pos 0).le (S.spacing_pos _).le)
      (div_le_div_of_nonneg_left (S.spacing_pos 0).le (S.spacing_pos _)
        (S.spacing_monotone hj)) _) ht)

end CoreLean.WilsonLoop
