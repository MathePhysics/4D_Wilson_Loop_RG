module

public import CoreLean.WilsonLoop.Core.BoundarySupport
public import CoreLean.WilsonLoop.Core.ComponentMassLocal
public import CoreLean.WilsonLoop.Core.TreatedLabelLocality

/-!
# The label of an operation near a component on which it does not act

An operation changes the label in the components which it treats.  These are small and old, and so free (Core, `BALABAN_CORE.tex`, `def:treated-components`(v)): at least `2c + 2` layers of cubes of
`𝗋_n` separate them from the other components of `Z_n`.  So the support of the label is unchanged on the support of a relic term of a region in another component.

* `Label.IsSmallOld.mem_of_dinf_le`: a site of `Z_n` within `2c + 2` cubes of `𝗋_n` of a small and old component `X` lies in `X`.
* `Label.RChoice.TreatsSmallOld.notMem_region_of_dinf_le`: a site near another component does not lie in a treated one.
* `Label.RChoice.TreatsSmallOld.boundarySupport_inter_support`: the statement on the supports.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}

/-- **A small and old component is far from the rest of `Z_n`** (Core, `def:treated-components`(v)): a site of `Z_n` within `2c + 2` cubes of `𝗋_n` of `X` lies in `X`. -/
theorem IsSmallOld.mem_of_dinf_le {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) {x y : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X) (hy : y ∈ ℓ.Z n)
    (h : dinf x y ≤ (2 * P.width + 2) * (C.r n ℓ.ord_le).side) : y ∈ (C.pi n ℓ.ord_le).unionSites X := by
  by_contra hyX
  have hyc := mem_unionSites_compAt hy
  have hne : ℓ.compAt y ≠ X := by
    rintro rfl
    exact hyX hyc
  have hcover {Y : Finset (C.pi n ℓ.ord_le).Idx} {z : Site C.size} (hz : z ∈ (C.pi n ℓ.ord_le).unionSites Y) :
      (C.r n ℓ.ord_le).cubeOf z ∈ cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) Y :=
    mem_unionSites.1 (unionSites_subset_cover (C.pi_side_dvd_r ℓ.ord_le) Y hz)
  exact disjoint_left.1 (hX.free _ (compAt_mem_largeComponents hy) hne) (mem_enlargeIter.2 ⟨_, hcover hx, near_of_dinf_le h⟩) (subset_enlargeIter _ _ (hcover hyc))

/-- The cubes of `𝗋_j`, `j ≤ n`, are not larger than those of `𝗋_n`. -/
theorem r_side_le {j : ℕ} (hj : j ≤ n) : C.M * C.R j * C.L ^ j ≤ (C.r n ℓ.ord_le).side := by
  rw [← C.r_side (hj.trans ℓ.ord_le)]
  exact Nat.le_of_dvd (C.r n ℓ.ord_le).side_pos (C.r_side_dvd_r_of_le hj ℓ.ord_le)

/-- The cubes of `π_j`, `j ≤ n`, are not larger than those of `𝗋_n`. -/
theorem pi_side_le {j : ℕ} (hj : j ≤ n) : C.M * C.L ^ j ≤ (C.r n ℓ.ord_le).side := by
  refine le_trans ?_ (ℓ.r_side_le hj)
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))

namespace RChoice.TreatsSmallOld

variable {ρ : ℓ.RChoice} (hρ : ρ.TreatsSmallOld P)
include hρ

/-- **A site near a component which the operation does not treat lies in no treated component.** -/
theorem notMem_region_of_dinf_le {Y : Finset (C.pi n ℓ.ord_le).Idx} (hY : Y ∈ ℓ.largeComponents) (hYt : Y ∉ ρ.treated) {x y : Site C.size} (hy : y ∈ (C.pi n ℓ.ord_le).unionSites Y)
    (h : dinf x y ≤ (2 * P.width + 2) * (C.r n ℓ.ord_le).side) : x ∉ ρ.region := by
  intro hx
  obtain ⟨X, hX, hxX⟩ := ρ.mem_region.1 hx
  have h1 := (hρ X hX).mem_of_dinf_le hxX (unionSites_subset_Z_of_mem_largeComponents hY hy) h
  have hne : X ≠ Y := fun h ↦ hYt (h ▸ hX)
  exact disjoint_left.1 (disjoint_unionSites_of_mem_largeComponents (ρ.treated_subset hX) hY hne) h1 hy

/-- **The support of a relic term of a region in an untreated component does not see the change of the support of the label** (Core, `def:other-terms`(iii), `def:r-operation`): `□^♮ ∩ W` is the same
for the new label and the old one, `□` a cube of `π_j` in the component. -/
theorem boundarySupport_inter_support (hLR : 27 < C.L * C.R n) (hP : 8 ≤ P.width) (hn : 1 ≤ n) {Y : Finset (C.pi n ℓ.ord_le).Idx} (hY : Y ∈ ℓ.largeComponents) (hYt : Y ∉ ρ.treated)
    {j w k : ℕ} (hj : j ≤ n) (hw : w ≤ 3) (hk : k ≤ C.R j / 8 + 4) {c : (C.pi j (hj.trans ℓ.ord_le)).Idx} (hc : (C.pi j (hj.trans ℓ.ord_le)).sites c ⊆ (C.pi n ℓ.ord_le).unionSites Y) :
    ℓ.boundarySupport j (hj.trans ℓ.ord_le) w k {c} ∩ (ℓ.rLabel ρ hLR).support = ℓ.boundarySupport j (hj.trans ℓ.ord_le) w k {c} ∩ ℓ.support := by
  obtain ⟨s, hs⟩ : ∃ s, s = (C.r n ℓ.ord_le).side := ⟨_, rfl⟩
  have hs1 : ∀ i ≤ n, C.M * C.L ^ i ≤ s := fun i hi ↦ hs ▸ ℓ.pi_side_le hi
  have hs2 : ∀ i ≤ n, C.M * C.R i * C.L ^ i ≤ s := fun i hi ↦ hs ▸ ℓ.r_side_le hi
  have hs0 : 1 ≤ s := hs ▸ (C.r n ℓ.ord_le).side_pos
  have hcY : (C.pi j (hj.trans ℓ.ord_le)).centre c ∈ (C.pi n ℓ.ord_le).unionSites Y := hc ((C.pi j (hj.trans ℓ.ord_le)).centre_mem_sites c)
  -- a treated site has a large distance from the cube
  have key : ∀ u ∈ ρ.region, ¬ dinf u ((C.pi j (hj.trans ℓ.ord_le)).centre c) ≤ 18 * s := fun u hu h ↦
    hρ.notMem_region_of_dinf_le hY hYt hcY (h.trans (hs ▸ Nat.mul_le_mul_right _ (by omega))) hu
  -- the sites of `□^{∼w}`
  have hnear : ∀ a ∈ (C.pi j (hj.trans ℓ.ord_le)).unionSites (enlargeIter w {c}), dinf a ((C.pi j (hj.trans ℓ.ord_le)).centre c) ≤ 4 * s := fun a ha ↦ by
    obtain ⟨c', hc', h1⟩ := mem_enlargeIter.1 (mem_unionSites.1 ha)
    rw [mem_singleton.1 hc'] at h1
    have h2 := dinf_le_of_near (g := C.pi j (hj.trans ℓ.ord_le)) (r := w) (x := a) (y := (C.pi j (hj.trans ℓ.ord_le)).centre c) (by rw [cubeOf_centre]; exact h1.symm)
    rw [C.pi_side] at h2
    exact h2.trans (Nat.mul_le_mul (by omega) (hs1 j hj))
  ext x
  simp only [mem_inter]
  refine and_congr_right fun hx ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [support_of_one_le _ hn] at h ⊢
    obtain ⟨c₀, hc₀, h1⟩ := mem_enlarge.1 (mem_unionSites.1 h)
    refine mem_unionSites.2 (mem_enlarge.2 ⟨c₀, mem_inner.2 fun u hu ↦ ?_, h1⟩)
    have hu' := mem_inner.1 hc₀ hu
    rw [rLabel_Ω_of_le _ _ hn] at hu'
    refine (mem_union.1 hu').resolve_right fun huZ ↦ ?_
    have hux : dinf u x ≤ 2 * s := by
      have h2 := dinf_le_of_near (g := C.pi 1 (hn.trans ℓ.ord_le)) (r := 1) (x := u) (y := x) (by rw [mem_sites.1 hu]; exact h1)
      rw [C.pi_side] at h2
      exact h2.trans (Nat.mul_le_mul_left _ (hs1 1 hn))
    rcases ℓ.mem_boundarySupport.1 hx with h | h | ⟨q, hq, h⟩
    · refine key u huZ ((dinf_triangle u x _).trans ?_)
      have := hnear x h
      omega
    · obtain ⟨⟨y, hy, hxy⟩, -⟩ := ℓ.exists_dinf_le_of_mem_largeLayers h
      have h3 := hnear y hy
      have h4 : k * (C.M * C.L ^ j) ≤ 5 * s := by
        have h5 := hs1 j hj
        have h6 := hs2 j hj
        calc k * (C.M * C.L ^ j) ≤ (C.R j + 4) * (C.M * C.L ^ j) := Nat.mul_le_mul_right _ (by omega)
          _ = C.M * C.R j * C.L ^ j + 4 * (C.M * C.L ^ j) := by ring
          _ ≤ _ := by omega
      have h7 := dinf_triangle u x y
      have h8 := dinf_triangle u y ((C.pi j (hj.trans ℓ.ord_le)).centre c)
      exact key u huZ (by omega)
    · -- a relic region near the cube lies in the treated component
      obtain ⟨hq1, hq2, hq3⟩ := ℓ.mem_nearRelics.1 hq
      have hqn : q.2 ⊆ ℓ.Z n := Subset.trans (fun v hv ↦ mem_compl.2 (disjoint_left.1 (ℓ.relic_disjoint_Λ q hq1) hv)) (ℓ.Z_mono (hq2.trans hj))
      have hfar : ∀ z ∈ (C.pi j (hj.trans ℓ.ord_le)).unionSites (enlargeIter (w + 3) (C.relicCubes j (hj.trans ℓ.ord_le) q)), ∃ z' ∈ q.2, dinf z z' ≤ 9 * s := fun z hz ↦ by
        obtain ⟨-, ⟨z', hz', h2, -⟩, -⟩ := ℓ.exists_dinf_le_of_mem_relicLayers hw hq1 hq2 hz
        have h5 := hs1 j hj
        have h6 := hs2 q.1 (hq2.trans hj)
        exact ⟨z', hz', by omega⟩
      obtain ⟨X, hX, huX⟩ := ρ.mem_region.1 huZ
      obtain ⟨z, hz, hxz⟩ := hfar x h
      have h7 := dinf_triangle u x z
      have hzX := (hρ X hX).mem_of_dinf_le huX (hqn hz) (hs ▸ (show dinf u z ≤ 18 * s by omega).trans (Nat.mul_le_mul_right _ (by omega)))
      have hcomp : ∀ v ∈ (C.pi n ℓ.ord_le).unionSites X, ℓ.compAt v = X := fun v hv ↦ by
        by_contra hne
        have hvZ := unionSites_subset_Z_of_mem_largeComponents (ρ.treated_subset hX) hv
        exact disjoint_left.1 (disjoint_unionSites_of_mem_largeComponents (compAt_mem_largeComponents hvZ) (ρ.treated_subset hX) hne) (mem_unionSites_compAt hvZ) hv
      obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ (C.pi j (hj.trans ℓ.ord_le)).unionSites (enlargeIter w {c}), ∃ b ∈ C.relicPlus q, dinf a b ≤ 1 := by
        by_contra hne
        push Not at hne
        exact hq3 fun a ha b hb ↦ Nat.le_sub_one_of_lt (hne a ha b hb)
      obtain ⟨z', hz', hbz⟩ := hfar b (mem_unionSites.2 (subset_enlargeIter _ _ (mem_meeting_iff_exists_cubeOf_eq.2 ⟨b, hb, rfl⟩)))
      have hz'X : z' ∈ ρ.region := by
        refine ρ.mem_region.2 ⟨X, hX, ?_⟩
        rw [← hcomp z hzX, ← compAt_eq_of_isDinfPreconnected (ℓ.relic_box q hq1).isDinfPreconnected hqn hz hz']
        exact mem_unionSites_compAt (hqn hz')
      have h8 := hnear a ha
      have h9 := dinf_triangle z' b a
      have h10 := dinf_triangle z' a ((C.pi j (hj.trans ℓ.ord_le)).centre c)
      rw [dinf_comm] at hbz hab
      exact key z' hz'X (by omega)
  · rw [support_of_one_le _ hn] at h ⊢
    exact unionSites_mono (enlarge_mono (inner_mono (ℓ.Ω_subset_rLabel_Ω ρ hLR 1))) h

end RChoice.TreatsSmallOld

end Label

end CoreLean.WilsonLoop

end

end
