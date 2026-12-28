module

public import CoreLean.WilsonLoop.Core.CascadeComponents
public import CoreLean.WilsonLoop.Core.SiteGraph

@[expose] public section

/-!
# The components of the region of large fields after a step in the cubes of `𝗋_{n+1}`

The region `Z_{n+1}` of the label of a step is the complement of `Λ_{n+1}`, a union of cubes of `𝗋_{n+1}`.  Its components as a union of cubes of
`π_{n+1}` (`Label.largeComponents`) have the same sites as its components as a union of cubes of `𝗋_{n+1}`, with which the factors of the operation of
the step are formed (Core, `def:component-weight`(ii)).
-/

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks Cubes CubeGrid

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) {x y : Site C.size}

/-- **Two sites of `Z_{n+1}` lie in the same component of the cubes of `π_{n+1}` if and only if their cubes of `𝗋_{n+1}` lie in the same component.** -/
theorem compAt_step_eq_iff (hx : x ∈ (ℓ.step σ hLR).Z (n + 1)) (hy : y ∈ (ℓ.step σ hLR).Z (n + 1)) : (ℓ.step σ hLR).compAt y = (ℓ.step σ hLR).compAt x ↔
    (C.r (n + 1) hk).cubeOf y ∈ touchComponent σ.newΛᶜ ((C.r (n + 1) hk).cubeOf x) := by
  set T := ℓ.step σ hLR with hT
  have hZ : ∀ {z : Site C.size}, z ∈ T.Z (n + 1) ↔ (C.r (n + 1) hk).cubeOf z ∈ σ.newΛᶜ := fun {z} => by
    rw [hT, mem_step_Z, mem_unionSites, mem_compl]
  constructor
  · intro h
    have h1 : (C.pi (n + 1) T.ord_le).cubeOf y ∈ touchComponent (T.largeCubes (n + 1) T.ord_le) ((C.pi (n + 1) T.ord_le).cubeOf x) := by
      have h3 : touchComponent (T.largeCubes (n + 1) T.ord_le) ((C.pi (n + 1) T.ord_le).cubeOf y) =
        touchComponent (T.largeCubes (n + 1) T.ord_le) ((C.pi (n + 1) T.ord_le).cubeOf x) := h
      rw [← h3]
      exact self_mem_touchComponent (cubeOf_mem_largeCubes hy)
    have key : ∀ d ∈ touchComponent (T.largeCubes (n + 1) T.ord_le) ((C.pi (n + 1) T.ord_le).cubeOf x),
        parent (C.pi (n + 1) T.ord_le) (C.r (n + 1) hk) d ∈ touchComponent σ.newΛᶜ ((C.r (n + 1) hk).cubeOf x) := fun d hd => by
      obtain ⟨-, h2⟩ := mem_touchComponent.1 hd
      induction h2 with
      | refl =>
        rw [parent_cubeOf (C.pi_side_dvd_r hk)]
        exact self_mem_touchComponent (hZ.1 hx)
      | @tail u v h3 h4 ih =>
        have h5 := ih (mem_touchComponent.2 ⟨h4.2.1, h3⟩)
        rw [← touchComponent_eq_of_mem h5]
        have h6 : ∀ w ∈ T.largeCubes (n + 1) T.ord_le, parent (C.pi (n + 1) T.ord_le) (C.r (n + 1) hk) w ∈ σ.newΛᶜ := fun w hw => by
          rw [← cubeOf_centre_eq_parent (C.pi_side_dvd_r hk)]
          exact hZ.1 (T.mem_largeCubes.1 hw (mem_sites.2 (cubeOf_centre (g := C.pi (n + 1) hk) w)))
        rw [← touchComponent_eq (h6 _ h4.2.1) (h6 _ h4.2.2) (Touch.parent (C.pi_side_dvd_r hk) h4.1)]
        exact self_mem_touchComponent (h6 _ h4.2.2)
    have h2 := key _ h1
    rwa [parent_cubeOf (C.pi_side_dvd_r hk)] at h2
  · intro h
    have hconn : IsDinfPreconnected ((C.r (n + 1) hk).unionSites (touchComponent σ.newΛᶜ ((C.r (n + 1) hk).cubeOf x))) := by
      refine isDinfPreconnected_unionSites _ (fun d d' => Touch d d') (fun _ _ h => h) ((C.r (n + 1) hk).cubeOf x) fun d hd => ?_
      obtain ⟨-, h1⟩ := mem_touchComponent.1 hd
      induction h1 with
      | refl => exact Relation.ReflTransGen.refl
      | @tail u v h3 h4 ih =>
        have h5 := mem_touchComponent.2 ⟨h4.2.1, h3⟩
        exact (ih h5).tail ⟨h5, hd, h4.1⟩
    have hsub : ∀ z ∈ (C.r (n + 1) hk).unionSites (touchComponent σ.newΛᶜ ((C.r (n + 1) hk).cubeOf x)), z ∈ T.Z (n + 1) := fun z hz =>
      hZ.2 (touchComponent_subset _ _ (mem_unionSites.1 hz))
    have hside : 1 ≤ (C.pi (n + 1) T.ord_le).side := (C.pi (n + 1) T.ord_le).side_pos
    have hxK : x ∈ (C.r (n + 1) hk).unionSites (touchComponent σ.newΛᶜ ((C.r (n + 1) hk).cubeOf x)) :=
      mem_unionSites.2 (self_mem_touchComponent (hZ.1 hx))
    rcases isDinfPreconnected_iff.1 hconn (univ.filter fun z => T.compAt z = T.compAt x) fun a ha b hb hab h1 =>
      mem_filter.2 ⟨mem_univ _, (compAt_eq_of_dinf_le (hsub a ha) (hsub b hb) (hab.trans hside)).trans (mem_filter.1 h1).2⟩ with h1 | h1
    · exact (mem_filter.1 (h1 (mem_unionSites.2 h))).2
    · have h2 : x ∈ univ.filter fun z => T.compAt z = T.compAt x := mem_filter.2 ⟨mem_univ _, rfl⟩
      exact (disjoint_left.1 h1 hxK h2).elim

/-- **The cubes of `𝗋_{n+1}` of a component of `Z_{n+1}`.** -/
def compCubes (X : Finset (C.pi (n + 1) (ℓ.step σ hLR).ord_le).Idx) : Finset (C.r (n + 1) hk).Idx :=
  cover (C.pi (n + 1) (ℓ.step σ hLR).ord_le) (C.r (n + 1) hk) X

variable {σ hLR} {X : Finset (C.pi (n + 1) (ℓ.step σ hLR).ord_le).Idx}

/-- A site of `Z_{n+1}` lies in a component if and only if its cube of `𝗋_{n+1}` is one of the component. -/
theorem cubeOf_mem_compCubes_iff (hX : X ∈ (ℓ.step σ hLR).largeComponents) (hx : x ∈ (ℓ.step σ hLR).Z (n + 1)) :
    (C.r (n + 1) hk).cubeOf x ∈ compCubes σ hLR X ↔ (ℓ.step σ hLR).compAt x = X := by
  constructor
  · intro h
    obtain ⟨d, hd, hdx⟩ := mem_cover.1 h
    have hdX : (C.pi (n + 1) hk).centre d ∈ (C.pi (n + 1) (ℓ.step σ hLR).ord_le).unionSites X := mem_unionSites.2 (by
      rw [cubeOf_centre (g := C.pi (n + 1) hk) d]; exact hd)
    have hdZ := unionSites_subset_Z_of_mem_largeComponents hX hdX
    rw [← compAt_eq_of_mem hX hdX, compAt_step_eq_iff σ hLR hdZ hx, ← hdx, ← cubeOf_centre_eq_parent (C.pi_side_dvd_r hk)]
    exact self_mem_touchComponent (mem_compl.2 fun h1 => (mem_step_Z σ hLR).1 hdZ (mem_unionSites.2 h1))
  · rintro rfl
    exact mem_cover.2 ⟨_, mem_unionSites.1 (mem_unionSites_compAt hx), parent_cubeOf (C.pi_side_dvd_r hk) x⟩

theorem compCubes_subset (hX : X ∈ (ℓ.step σ hLR).largeComponents) : compCubes σ hLR X ⊆ σ.newΛᶜ := fun c hc => by
  obtain ⟨d, hd, rfl⟩ := mem_cover.1 hc
  have hdX : (C.pi (n + 1) hk).centre d ∈ (C.pi (n + 1) (ℓ.step σ hLR).ord_le).unionSites X := mem_unionSites.2 (by
    rw [cubeOf_centre (g := C.pi (n + 1) hk) d]; exact hd)
  refine mem_compl.2 fun h => (mem_step_Z σ hLR).1 (unionSites_subset_Z_of_mem_largeComponents hX hdX) (mem_unionSites.2 ?_)
  rwa [cubeOf_centre_eq_parent (C.pi_side_dvd_r hk)]

/-- **The cubes of a component of `Z_{n+1}` form a component of the complement of `Λ_{n+1}`.** -/
theorem compCubes_mem (hX : X ∈ (ℓ.step σ hLR).largeComponents) : compCubes σ hLR X ∈ touchComponents σ.newΛᶜ := by
  obtain ⟨d, hd⟩ := nonempty_of_mem_largeComponents hX
  have hdX : (C.pi (n + 1) hk).centre d ∈ (C.pi (n + 1) (ℓ.step σ hLR).ord_le).unionSites X := mem_unionSites.2 (by
    rw [cubeOf_centre (g := C.pi (n + 1) hk) d]; exact hd)
  have hdZ := unionSites_subset_Z_of_mem_largeComponents hX hdX
  refine mem_touchComponents.2 ⟨(C.r (n + 1) hk).cubeOf ((C.pi (n + 1) hk).centre d), mem_compl.2 fun h1 => (mem_step_Z σ hLR).1 hdZ (mem_unionSites.2 h1), ?_⟩
  ext c
  by_cases hc : c ∈ σ.newΛᶜ
  · have hcZ : (C.r (n + 1) hk).centre c ∈ (ℓ.step σ hLR).Z (n + 1) := (mem_step_Z σ hLR).2 fun h => mem_compl.1 hc (by
      rwa [mem_unionSites, cubeOf_centre] at h)
    have h1 := cubeOf_mem_compCubes_iff hX hcZ
    have h2 := compAt_step_eq_iff σ hLR hdZ hcZ
    rw [cubeOf_centre] at h1 h2
    rw [← h2, h1, compAt_eq_of_mem hX hdX]
  · exact iff_of_false (fun h => hc (touchComponent_subset _ _ h)) fun h => hc (compCubes_subset hX h)

/-- The sites of the cubes of a component are its sites. -/
theorem unionSites_compCubes (hX : X ∈ (ℓ.step σ hLR).largeComponents) :
    (C.r (n + 1) hk).unionSites (compCubes σ hLR X) = (C.pi (n + 1) (ℓ.step σ hLR).ord_le).unionSites X := by
  ext x
  constructor
  · intro h
    have hx : x ∈ (ℓ.step σ hLR).Z (n + 1) := (mem_step_Z σ hLR).2 fun h1 =>
      mem_compl.1 (compCubes_subset hX (mem_unionSites.1 h)) (mem_unionSites.1 h1)
    rw [← (cubeOf_mem_compCubes_iff hX hx).1 (mem_unionSites.1 h)]
    exact mem_unionSites_compAt hx
  · intro h
    exact mem_unionSites.2 ((cubeOf_mem_compCubes_iff hX (unionSites_subset_Z_of_mem_largeComponents hX h)).2 (compAt_eq_of_mem hX h))

/-- **A product over the components of the complement of `Λ_{n+1}` as a product over the components of `Z_{n+1}`.** -/
theorem prod_touchComponents_eq (g : Finset (C.r (n + 1) hk).Idx → ℝ) :
    ∏ X ∈ touchComponents σ.newΛᶜ, g X = ∏ X : (ℓ.step σ hLR).largeComponents, g (compCubes σ hLR X.1) := by
  refine (prod_bij (fun X _ => compCubes σ hLR X.1) (fun X _ => compCubes_mem X.2) (fun X _ Y _ h => Subtype.ext ?_) (fun K hK => ?_) fun _ _ => rfl).symm
  · obtain ⟨d, hd⟩ := nonempty_of_mem_largeComponents X.2
    have hdX : (C.pi (n + 1) hk).centre d ∈ (C.pi (n + 1) (ℓ.step σ hLR).ord_le).unionSites X.1 := mem_unionSites.2 (by
      rw [cubeOf_centre (g := C.pi (n + 1) hk) d]; exact hd)
    have hdZ := unionSites_subset_Z_of_mem_largeComponents X.2 hdX
    have h1 := (cubeOf_mem_compCubes_iff X.2 hdZ).2 (compAt_eq_of_mem X.2 hdX)
    rw [h] at h1
    rw [← compAt_eq_of_mem X.2 hdX, (cubeOf_mem_compCubes_iff Y.2 hdZ).1 h1]
  · obtain ⟨c, hc⟩ := nonempty_of_mem_touchComponents hK
    have hcZ : (C.r (n + 1) hk).centre c ∈ (ℓ.step σ hLR).Z (n + 1) := (mem_step_Z σ hLR).2 fun h =>
      mem_compl.1 (subset_of_mem_touchComponents hK hc) (by rwa [mem_unionSites, cubeOf_centre] at h)
    have hX := compAt_mem_largeComponents hcZ
    have h1 := (cubeOf_mem_compCubes_iff hX hcZ).2 rfl
    rw [cubeOf_centre] at h1
    exact ⟨⟨_, hX⟩, mem_univ _, by_contra fun hne => disjoint_left.1 (disjoint_of_mem_touchComponents (compCubes_mem hX) hK hne) h1 hc⟩

/-- **Two sites of `Z_{n+1}` at a distance of at most the side of a cube of `𝗋_{n+1}` lie in the same component.** -/
theorem compAt_step_eq_of_dinf_le (hx : x ∈ (ℓ.step σ hLR).Z (n + 1)) (hy : y ∈ (ℓ.step σ hLR).Z (n + 1)) (h : dinf x y ≤ (C.r (n + 1) hk).side) :
    (ℓ.step σ hLR).compAt y = (ℓ.step σ hLR).compAt x := by
  have hc : ∀ {z : Site C.size}, z ∈ (ℓ.step σ hLR).Z (n + 1) → (C.r (n + 1) hk).cubeOf z ∈ σ.newΛᶜ := fun hz =>
    mem_compl.2 fun h1 => (mem_step_Z σ hLR).1 hz (mem_unionSites.2 h1)
  rw [compAt_step_eq_iff σ hLR hx hy, ← touchComponent_eq (hc hx) (hc hy) (near_of_dinf_le_mul_side (by rwa [one_mul]))]
  exact self_mem_touchComponent (hc hy)

end Label

end WilsonLoop

end CoreLean

end
