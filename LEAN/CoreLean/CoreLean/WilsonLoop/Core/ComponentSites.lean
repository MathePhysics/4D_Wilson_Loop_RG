module

public import CoreLean.WilsonLoop.Core.ComponentForm
public import CoreLean.WilsonLoop.Core.StepField
public import CoreLean.WilsonLoop.Core.CellCentreDistance

@[expose] public section

/-!
# The components of the region of large fields after a step

The region `Z_{n+1}` of the label of a step contains `Z_n` and the complement of `Ω_{n+1}`. Each component of `Z_n`, each bond of `T^{(n)}` without an end
in `Ω_{n+1}`, and each outer bond of the step lies in one component of `Z_{n+1}` (Core, the proof of `thm:step-density`: the factors of the operation of
the step "are functions of the fields in" one component each).
-/

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks CubeGrid

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g : CubeGrid n} {x y : Site n} {r : ℕ}

/-- Sites at a distance of at most `r` sides lie in cubes within the index distance `r`. -/
theorem near_of_dinf_le_mul_side (h : dinf x y ≤ r * g.side) : Cubes.Near r (g.cubeOf x) (g.cubeOf y) := by
  by_contra h1
  have h2 := g.distGE_unionSites (r := r) (X := {g.cubeOf x}) (Y := {g.cubeOf y}) (fun c hc c' hc' => by
    rwa [Finset.mem_singleton.1 hc, Finset.mem_singleton.1 hc']) x (mem_unionSites.2 (Finset.mem_singleton_self _)) y
    (mem_unionSites.2 (Finset.mem_singleton_self _))
  have h3 : dinf x y ≠ 0 := fun h3 => h1 (by
    have h4 : dinf x y ≤ 0 := h3.le
    exact (near_cubeOf_of_dinf_le h4).mono (Nat.zero_le r))
  omega

/-- Sites of cubes within the index distance `r` have a distance of less than `r + 1` sides. -/
theorem dinf_lt_of_near (h : Cubes.Near r (g.cubeOf x) (g.cubeOf y)) : dinf x y < (r + 1) * g.side := by
  have h1 := near_cubeOf_iff_dinf_centre_le.1 h
  have h2 := near_cubeOf_iff_dinf_centre_le.1 (Cubes.near_refl 0 (g.cubeOf y))
  have h3 := dinf_triangle x (g.centre (g.cubeOf y)) y
  rw [dinf_comm (g.centre _) y] at h3
  rw [mul_zero, add_zero] at h2
  have h4 : g.side * r = r * g.side := mul_comm _ _
  have h5 : (r + 1) * g.side = r * g.side + g.side := Nat.succ_mul _ _
  have h6 := g.side_pos
  omega

end CubeGrid

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n)

/-- **The component of `Z_n` which contains a site.** -/
def compAt (x : Site C.size) : Finset (C.pi n ℓ.ord_le).Idx := Cubes.touchComponent (ℓ.largeCubes n ℓ.ord_le) ((C.pi n ℓ.ord_le).cubeOf x)

variable {ℓ} {x y : Site C.size}

theorem cubeOf_mem_largeCubes (hx : x ∈ ℓ.Z n) : (C.pi n ℓ.ord_le).cubeOf x ∈ ℓ.largeCubes n ℓ.ord_le :=
  ℓ.mem_largeCubes.2 ((ℓ.isUnion_Λ n le_rfl).compl x hx)

theorem compAt_mem_largeComponents (hx : x ∈ ℓ.Z n) : ℓ.compAt x ∈ ℓ.largeComponents :=
  Cubes.mem_touchComponents.2 ⟨_, cubeOf_mem_largeCubes hx, rfl⟩

theorem mem_unionSites_compAt (hx : x ∈ ℓ.Z n) : x ∈ (C.pi n ℓ.ord_le).unionSites (ℓ.compAt x) :=
  mem_unionSites.2 (Cubes.self_mem_touchComponent (cubeOf_mem_largeCubes hx))

/-- The component of a site of a component. -/
theorem compAt_eq_of_mem {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ℓ.largeComponents) (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X) : ℓ.compAt x = X :=
  Cubes.touchComponent_eq_of_mem_touchComponents hX (mem_unionSites.1 hx)

/-- Two sites of `Z_n` at a distance of at most the side of a cube of `π_n` lie in the same component. -/
theorem compAt_eq_of_dinf_le (hx : x ∈ ℓ.Z n) (hy : y ∈ ℓ.Z n) (h : dinf x y ≤ (C.pi n ℓ.ord_le).side) : ℓ.compAt y = ℓ.compAt x :=
  Cubes.touchComponent_eq (cubeOf_mem_largeCubes hx) (cubeOf_mem_largeCubes hy) (near_of_dinf_le_mul_side (by rwa [one_mul]))

/-- **A component of the region of large fields of a label lies in one component of the region of large fields of a label of a higher order.** -/
theorem compAt_eq_of_mem_component {m : ℕ} {ℓ' : Label C m} (hnm : n ≤ m) (hZ : ℓ.Z n ⊆ ℓ'.Z m) {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : X ∈ ℓ.largeComponents) (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X) (hy : y ∈ (C.pi n ℓ.ord_le).unionSites X) : ℓ'.compAt x = ℓ'.compAt y := by
  have hside : (C.pi n ℓ.ord_le).side ≤ (C.pi m ℓ'.ord_le).side := Nat.le_of_dvd (C.pi m ℓ'.ord_le).side_pos (C.pi_side_dvd_pi_of_le hnm ℓ'.ord_le)
  have hZX : ∀ z, z ∈ (C.pi n ℓ.ord_le).unionSites X → z ∈ ℓ'.Z m := fun z hz => hZ (unionSites_subset_Z_of_mem_largeComponents hX hz)
  -- a site and the centre of its cube
  have hcen : ∀ z ∈ (C.pi n ℓ.ord_le).unionSites X, ℓ'.compAt ((C.pi n ℓ.ord_le).centre ((C.pi n ℓ.ord_le).cubeOf z)) = ℓ'.compAt z := fun z hz => by
    have h1 : (C.pi n ℓ.ord_le).centre ((C.pi n ℓ.ord_le).cubeOf z) ∈ (C.pi n ℓ.ord_le).unionSites X := mem_unionSites.2 (by rw [cubeOf_centre]; exact mem_unionSites.1 hz)
    refine compAt_eq_of_dinf_le (hZX z hz) (hZX _ h1) (le_trans ?_ hside)
    have h2 := near_cubeOf_iff_dinf_centre_le.1 (Cubes.near_refl 0 ((C.pi n ℓ.ord_le).cubeOf z))
    rw [mul_zero, add_zero] at h2
    omega
  -- the centres of two touching cubes
  have hstep : ∀ c d, Cubes.Touch c d → c ∈ X → d ∈ X → ℓ'.compAt ((C.pi n ℓ.ord_le).centre d) = ℓ'.compAt ((C.pi n ℓ.ord_le).centre c) := fun c d hcd hc hd => by
    refine compAt_eq_of_dinf_le (hZX _ (mem_unionSites.2 (by rwa [cubeOf_centre]))) (hZX _ (mem_unionSites.2 (by rwa [cubeOf_centre]))) (le_trans ?_ hside)
    rw [(C.pi n ℓ.ord_le).dinf_centre_centre]
    exact (Nat.mul_le_mul_left _ (dinf_le_iff.2 (Cubes.near_iff.1 hcd))).trans_eq (mul_one _)
  obtain ⟨c, hc, hcX⟩ := Cubes.mem_touchComponents.1 hX
  have hchain : ∀ d ∈ X, ℓ'.compAt ((C.pi n ℓ.ord_le).centre d) = ℓ'.compAt ((C.pi n ℓ.ord_le).centre c) := fun d hd => by
    obtain ⟨-, h1⟩ := Cubes.mem_touchComponent.1 (hcX ▸ hd)
    induction h1 with
    | refl => rfl
    | tail h2 h3 ih =>
      have h4 := hcX ▸ Cubes.mem_touchComponent.2 ⟨h3.2.1, h2⟩
      exact (hstep _ _ h3.1 h4 hd).trans (ih h4)
  rw [← hcen x hx, ← hcen y hy, hchain _ (mem_unionSites.1 hx), hchain _ (mem_unionSites.1 hy)]

/-! ### The label of a step -/

variable {hk : n < C.k} (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1))

/-- The region `Z_{n+1}` of the label of a step is the complement of `Λ_{n+1}`. -/
theorem mem_step_Z {x : Site C.size} : x ∈ (ℓ.step σ hLR).Z (n + 1) ↔ x ∉ (C.r (n + 1) hk).unionSites σ.newΛ := by
  rw [Z, step_Λ_succ, mem_compl]

/-- The complement of `Ω_{n+1}` lies in `Z_{n+1}`. -/
theorem mem_step_Z_of_notMem_region {x : Site C.size} (hx : x ∉ (C.r (n + 1) hk).unionSites (σ.region : Finset _)) : x ∈ (ℓ.step σ hLR).Z (n + 1) :=
  (mem_step_Z σ hLR).2 fun h => hx (unionSites_mono σ.newΛ_subset_region h)

/-- `Z_n` lies in `Z_{n+1}`. -/
theorem Z_subset_step_Z : ℓ.Z n ⊆ (ℓ.step σ hLR).Z (n + 1) := fun x hx =>
  mem_step_Z_of_notMem_region σ hLR fun h => mem_compl.1 hx (unionSites_subset_Λ_of_mem_newRegions σ.region.2 h)

/-- The label of a step has no relic regions of its own order. -/
theorem relicsAt_step : (ℓ.step σ hLR).relicsAt (n + 1) = ∅ :=
  Finset.eq_empty_of_forall_notMem fun r hr => by
    obtain ⟨h1, h2⟩ := mem_relicsAt.1 hr
    have h3 := (ℓ.relic_scale r h1).2
    omega

/-- **The Haar distributed bonds of the label of a step are the bonds of `𝖼(Ω_{n+1})`.** -/
theorem haarBonds_step : (ℓ.step σ hLR).haarBonds = (ℓ.stepCoordinateSets hLR σ.region).coarse := by
  rw [haarBonds_eq_innerBonds _ (relicsAt_step σ hLR), innerBonds, step_Ω_succ, stepCoordinateSets, DomainSeq.coarse_stepCoordinateSets,
    stepSeq_Ω_succ]

end Label

end WilsonLoop

end CoreLean

end
