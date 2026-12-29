module

public import CoreLean.WilsonLoop.Core.EnlargeSitesDistance
public import CoreLean.WilsonLoop.Core.SeparatedLabels

/-!
# Cutting a gauge transformation off a set of cells — `lem:stage-invariance`, `thm:r-operation`

An operation `𝐑` takes the old fields in the treated components of the first class out of a term
(Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`), and its new label `ℓ⁺` has
fewer relic regions than the old one: the group `𝒢(ℓ⁺)` of the gauge transformations of the new
label (`Label.gaugeGroup`) does not lie in the group `𝒢(ℓ)` of the old one.  This file compares the
two.  If `K` is a union of cells of `T^{(n)}` which contains the points within `a_m` of the relic
regions `(Y, m)` in the components of the first class, then the transformation equal to `id` on `K`
and to `w ∈ 𝒢(ℓ⁺)` outside `K` belongs to `𝒢(ℓ)`.

It is used for two sets.  With `K` the components of the first class and the layer of cells about
them (`RChoice.firstNbhd`) the transformation does not move the fields of a component of the first
class, and is `w` near all the other components: so the state of the new term, which reads the state
of the old term at fixed values in the first class, is covariant.  With `K` the union of the boxes
`Λ_X` of the first class (Core, `def:reduced-regions`) it is `w` on the slabs of the component,
where the old fields are integrated out.

## Main definitions

* `CoreLean.WilsonLoop.Label.RChoice.firstNbhd`: the components of the first class with the layer of
  cells of `T^{(n)}` about them.

## Main statements

* `Label.RChoice.mulIndicator_compl_mem_gaugeGroup`: the cut lemma.
* `Label.RChoice.mulIndicator_compl_firstNbhd_mem_gaugeGroup`,
  `Label.RChoice.mulIndicator_compl_treatedBox_mem_gaugeGroup`: the cut off the two sets `K`.
* `Label.RChoice.disjoint_firstNbhd_siteNbhd`, `Label.RChoice.notMem_firstNbhd_of_notMem_Ω`: the
  first set `K` is farther than `a_n` from the other components of `Z_n`, and lies in
  `Ω_{j+1} ∪ 𝒵`, `j < n`, which has no end of a bond of the scale `j` where the new term has data.
* `Label.IsSmallOld.siteNbhd_relic_subset_treatedBox`: the relic regions in a small and old
  component lie in its box `Λ_X`, with their neighbourhoods.
* `Label.Separated.gaugeGroup_rLabel_apply_centre`: `w ∈ 𝒢(ℓ⁺)` is constant on the cells of the
  treated components.

## Implementation notes

The transformation is the mathlib function `Set.mulIndicator Kᶜ w`, which is `w` on `Kᶜ` and `1` on
`K`; `w ↦ Set.mulIndicator Kᶜ w` is a homomorphism (`Set.mulIndicatorHom`).

**Not in the Core**, which reads the invariance of a term off the closed formula of its integrand.

## References

* Core `def:r-operation`, the new label after `lem:r-integrals`, `def:reduced-regions`,
  `lem:stage-invariance`, `thm:r-operation`.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

namespace CubeGrid

variable {n : ℕ} [NeZero n] (g : CubeGrid n)

/-! ### Functions constant on cubes -/

variable {g} in
/-- A function which is constant on a cube stays so when it is cut off a union of cubes. -/
theorem IsUnion.mulIndicator_compl_apply_centre {K : Finset (Site n)} (hK : g.IsUnion K)
    {β : Type*} [One β] {w : Site n → β} {x : Site n}
    (hw : w (g.centre (g.cubeOf x)) = w x) :
    (K : Set (Site n))ᶜ.mulIndicator w (g.centre (g.cubeOf x)) =
      (K : Set (Site n))ᶜ.mulIndicator w x := by
  classical
  simp only [Set.mulIndicator_apply, Set.mem_compl_iff, mem_coe, ← hK.mem_iff_centre x, hw]

end CubeGrid

namespace Label

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-- The region where a step can fix the gauge grows with the region of small fields. -/
theorem gaugeRegion_mono {n' : ℕ} {ℓ' : Label C n'} {j : ℕ} (hj : j < C.k) (h : ℓ.Λ j ⊆ ℓ'.Λ j) :
    ℓ.gaugeRegion j hj ⊆ ℓ'.gaugeRegion j hj := by
  refine unionSites_mono (compl_subset_compl.2 (enlargeIter_mono (meet_mono ?_) 5))
  exact inner_mono (compl_subset_compl.2 h)

namespace RChoice

variable (ρ : ℓ.RChoice)

/-- A relic region of the old label in `𝒵` lies in one treated component. -/
theorem exists_relic_subset_unionSites {r : ℕ × Finset (Site C.size)} (hr : r ∈ ℓ.relics)
    (h : r.2 ⊆ ρ.region) : ∃ X ∈ ρ.treated, r.2 ⊆ (C.pi n ℓ.ord_le).unionSites X := by
  obtain ⟨x, hx⟩ := (ℓ.relic_box r hr).nonempty
  obtain ⟨X, hX, hxX⟩ := ρ.mem_region.1 (h hx)
  refine ⟨X, hX, (ρ.subset_or_disjoint_unionSites (ℓ.relic_box r hr).isDinfPreconnected
    ((ℓ.relic_subset_Z hr).trans (ℓ.Z_mono (ℓ.relic_scale r hr).2)) hX).resolve_right fun hd ↦ ?_⟩
  exact disjoint_left.1 hd hx hxX

variable {hLR : 27 < C.L * C.R n} {w : Site C.size → G.carrier}

/-- **The cut lemma**: let `K` be a union of cells of `T^{(n)}` which contains the points within
`a_m` of the relic regions `(Y, m)` in the components of the first class.  A gauge transformation of
the new label, replaced by `id` on `K`, belongs to the group of the old label.  Outside `K` the
relic regions of the old label are those of the new one, or lie in a component of the second class,
which is a relic region of the scale `n` of the new label; and the new label asks that `w` be
constant on more cells, as `Z_j` does not grow. -/
theorem mulIndicator_compl_mem_gaugeGroup (hw : w ∈ (ℓ.rLabel ρ hLR).gaugeGroup G)
    {K : Finset (Site C.size)} (hK : (C.cells n ℓ.ord_le).IsUnion K)
    (hrK : ∀ r ∈ ℓ.relics, r.2 ⊆ ρ.firstRegion → siteNbhd r.2 (C.L ^ r.1) ⊆ K) :
    (K : Set (Site C.size))ᶜ.mulIndicator w ∈ ℓ.gaugeGroup G := by
  refine mem_gaugeGroup.2 ⟨fun j hj x hx ↦ ?_, fun r hr x hx ↦ ?_⟩
  · refine (hK.of_dvd (Scales.cells_side_dvd_cells _ ℓ.ord_le hj)).mulIndicator_compl_apply_centre
      (apply_centre_cubeOf_of_mem_gaugeGroup hw hj
        (gaugeRegion_mono _ (Λ_subset_rLabel_Λ ρ hLR j) hx))
  · by_cases hxK : x ∈ K
    · exact Set.mulIndicator_of_notMem (by simpa using hxK) w
    rw [Set.mulIndicator_of_mem (by simpa using hxK)]
    by_cases hrZ : r.2 ⊆ ρ.region
    · obtain ⟨X, hX, hrX⟩ := ρ.exists_relic_subset_unionSites hr hrZ
      by_cases hX1 : X ∈ ρ.first
      · exact absurd (hrK r hr (fun y hy ↦ ρ.mem_firstRegion.2 ⟨X, hX1, hrX hy⟩) hx) hxK
      · exact apply_eq_one_of_mem_gaugeGroup hw
          ((mem_rLabel_relics ρ hLR).2 (.inl ⟨X, mem_sdiff.2 ⟨hX, hX1⟩, rfl⟩))
          (siteNbhd_mono hrX (Nat.pow_le_pow_right C.L_pos (ℓ.relic_scale r hr).2) hx)
    · exact apply_eq_one_of_mem_gaugeGroup hw ((mem_rLabel_relics ρ hLR).2 (.inr ⟨hr, hrZ⟩)) hx

/-! ### The cut near the components of the first class -/

/-- The components of the first class with the layer of the cells of `T^{(n)}` about them. -/
def firstNbhd : Finset (Site C.size) := (C.cells n ℓ.ord_le).enlargeSites 1 ρ.firstRegion

theorem isUnion_firstNbhd : (C.cells n ℓ.ord_le).IsUnion ρ.firstNbhd :=
  isUnion_enlargeSites _ _ _

/-- The points within `a_n` of a component of the first class lie in `firstNbhd`. -/
theorem siteNbhd_firstRegion_subset_firstNbhd :
    siteNbhd ρ.firstRegion (C.L ^ n) ⊆ ρ.firstNbhd := by
  simpa [firstNbhd] using (C.cells n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 ρ.firstRegion

/-- The components of the first class are at an `ℓ^∞`-distance of at least `M R_n a_n` from the rest
of `Z_n`. -/
theorem distGE_firstRegion :
    DistGE (C.M * C.R n * C.L ^ n) ρ.firstRegion (ℓ.Z n \ ρ.firstRegion) := by
  intro x hx y hy
  obtain ⟨X, hX, hxX⟩ := ρ.mem_firstRegion.1 hx
  exact ρ.distGE X (ρ.first_subset hX) x hxX y (sdiff_subset_sdiff Subset.rfl
    (fun z hz ↦ ρ.mem_firstRegion.2 ⟨X, hX, hz⟩) hy)

/-- **The layer about the first class does not reach the other components**: `firstNbhd` has no
point within `a_n` of the rest of `Z_n`, since it lies within `2 a_n` of the first class and
`M R_n a_n ≥ 4 a_n`. -/
theorem disjoint_firstNbhd_siteNbhd :
    Disjoint ρ.firstNbhd (siteNbhd (ℓ.Z n \ ρ.firstRegion) (C.L ^ n)) := by
  have h3 : 4 * C.L ^ n ≤ C.M * C.R n * C.L ^ n := by
    refine Nat.mul_le_mul_right _ ?_
    have h1 : C.L ^ 2 ≤ C.M :=
      Nat.pow_le_pow_right C.L_pos (by have := C.eM₂_add_two_le; omega)
    have h2 : 1 ≤ C.R n := Nat.one_le_pow _ _ C.L_pos
    have := C.three_le_L
    nlinarith
  have hsub : ρ.firstNbhd ⊆ siteNbhd ρ.firstRegion (2 * C.L ^ n) :=
    ((C.cells n ℓ.ord_le).enlargeSites_subset_siteNbhd 1 ρ.firstRegion).trans
      (siteNbhd_mono Subset.rfl (by simp; omega))
  have key : DistGE (C.L ^ n + 1) ρ.firstNbhd (ℓ.Z n \ ρ.firstRegion) :=
    (DistGE.siteNbhd (ρ.distGE_firstRegion.mono (by
      have : 0 < C.L ^ n := pow_pos C.L_pos n
      omega) Subset.rfl Subset.rfl)).mono le_rfl hsub Subset.rfl
  refine disjoint_left.2 fun x hx hx' ↦ ?_
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx'
  have := key x hx y hy
  omega

/-- A point of `firstNbhd` outside the first class lies in `Λ_n`. -/
theorem firstNbhd_subset : ρ.firstNbhd ⊆ ℓ.Λ n ∪ ρ.firstRegion := fun x hx ↦ by
  by_contra h
  rw [mem_union, not_or] at h
  exact disjoint_left.1 ρ.disjoint_firstNbhd_siteNbhd hx
    (subset_siteNbhd _ _ (mem_sdiff.2 ⟨mem_compl.2 h.1, h.2⟩))

/-- **The data of the new term do not see the cut**: at a scale `j < n` the new term has data at the
bonds with no end in `Ω_{j+1} ∪ 𝒵`, the set `Ω_{j+1}` of the new label, and such a point does not
lie in `firstNbhd`. -/
theorem notMem_firstNbhd_of_notMem_Ω {j : ℕ} (hj : j < n) {x : Site C.size}
    (hx : x ∉ (ℓ.rLabel ρ hLR).Ω (j + 1)) : x ∉ ρ.firstNbhd := fun h ↦ hx <| by
  rw [rLabel_Ω_of_le _ _ hj]
  exact union_subset_union ((ℓ.Λ_subset_Ω n).trans (ℓ.toDomainSeq.Ω_anti hj))
    ρ.firstRegion_subset_region (ρ.firstNbhd_subset h)

/-- **The cut off the components of the first class and the layer about them.** -/
theorem mulIndicator_compl_firstNbhd_mem_gaugeGroup
    (hw : w ∈ (ℓ.rLabel ρ hLR).gaugeGroup G) :
    (ρ.firstNbhd : Set (Site C.size))ᶜ.mulIndicator w ∈ ℓ.gaugeGroup G :=
  ρ.mulIndicator_compl_mem_gaugeGroup hw ρ.isUnion_firstNbhd fun r hr h ↦
    (siteNbhd_mono h (Nat.pow_le_pow_right C.L_pos (ℓ.relic_scale r hr).2)).trans
      ρ.siteNbhd_firstRegion_subset_firstNbhd

end RChoice

/-! ### The cut off the boxes of the first class -/

/-- **The points within `a_m` of a relic region `(Y, m)` in a small and old component `X` lie in the
box `Λ_X`** (Core, `lem:reduced-regions`(i), `lem:preparatory-geometry`), in a label with isolated
relic regions: they lie in `W_h^{∼1}`, and `h ≤ n₀`. -/
theorem IsSmallOld.siteNbhd_relic_subset_treatedBox {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hℓ : ℓ.IsolatedRelics)
    {r : ℕ × Finset (Site C.size)} (hr : r ∈ ℓ.relics)
    (hrX : r.2 ⊆ (C.pi n ℓ.ord_le).unionSites X) :
    siteNbhd r.2 (C.L ^ r.1) ⊆ ℓ.treatedBox P X := by
  have h1 := hX.isActive.oldOrder_lt_baseOrder
  have h2 := hX.isActive.baseOrder_add_one_lt
  exact (hX.siteNbhd_relic_subset_oldNbhd hr hrX (hX.relic_scale_le_oldOrder hℓ hr hrX)).trans
    ((hX.oldNbhd_subset_oldNbhd le_rfl h1 (by omega) (by norm_num)).trans
      (oldNbhd_mono (Nat.zero_le 4)))

/-- **The cut off the boxes `Λ_X` of the first class.** -/
theorem RChoice.mulIndicator_compl_treatedBox_mem_gaugeGroup (ρ : ℓ.RChoice)
    {P : OperationParams} (hρ : ρ.TreatsSmallOld P) (hℓ : ℓ.IsolatedRelics)
    {hLR : 27 < C.L * C.R n} {w : Site C.size → G.carrier}
    (hw : w ∈ (ℓ.rLabel ρ hLR).gaugeGroup G) :
    (ρ.first.biUnion (ℓ.treatedBox P) : Set (Site C.size))ᶜ.mulIndicator w ∈ ℓ.gaugeGroup G := by
  refine ρ.mulIndicator_compl_mem_gaugeGroup hw (fun x hx ↦ ?_) fun r hr h ↦ ?_
  · obtain ⟨X, hX, hxX⟩ := mem_biUnion.1 hx
    exact ((hρ X (ρ.first_subset hX)).isUnion_treatedBox.of_dvd (C.cells_side_dvd_pi _) x hxX).trans
      (subset_biUnion_of_mem (ℓ.treatedBox P) hX)
  · obtain ⟨X, hX, hrX⟩ := ρ.exists_relic_subset_unionSites hr
      (h.trans ρ.firstRegion_subset_region)
    obtain ⟨y, hy⟩ := (ℓ.relic_box r hr).nonempty
    obtain ⟨X', hX', hyX'⟩ := ρ.mem_firstRegion.1 (h hy)
    obtain rfl : X = X' := by
      by_contra hne
      exact disjoint_left.1 (ρ.disjoint_unionSites hX (ρ.first_subset hX') hne) (hrX hy) hyX'
    exact ((hρ X hX).siteNbhd_relic_subset_treatedBox hℓ hr hrX).trans
      (subset_biUnion_of_mem (ℓ.treatedBox P) hX')

/-! ### The treated components -/

/-- **A gauge transformation of the new label is constant on the cells of `T^{(j)}`, `1 ≤ j ≤ n`, in
the treated components** (`gaugeGroup_apply_centre_of_Ω`): they lie in the domains `Ω_j ∪ 𝒵` of the
new label, which is separated.  So the transformation acts on the variables `B_j` of the slabs of a
treated component by its adjoint action (Core, `def:preparatory-tests`(v)). -/
theorem Separated.gaugeGroup_rLabel_apply_centre (h : ℓ.Separated) (ρ : ℓ.RChoice)
    {hLR : 27 < C.L * C.R n} {w : Site C.size → G.carrier}
    (hw : w ∈ (ℓ.rLabel ρ hLR).gaugeGroup G) {j : ℕ} (hj : j < n) {x : Site C.size}
    (hx : x ∈ ρ.region) :
    w ((C.cells (j + 1) (hj.trans_le ℓ.ord_le)).centre
      ((C.cells (j + 1) (hj.trans_le ℓ.ord_le)).cubeOf x)) = w x := by
  refine gaugeGroup_apply_centre_of_Ω (rLabel_separated ρ hLR h) hw hj ?_
  rw [rLabel_Ω_of_le _ _ hj]
  exact mem_union_right _ hx

end Label

end WilsonLoop

end CoreLean
