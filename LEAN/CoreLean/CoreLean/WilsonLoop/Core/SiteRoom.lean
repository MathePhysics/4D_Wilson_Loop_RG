module

public import CoreLean.WilsonLoop.Core.LumpedFamilyRelic
public import CoreLean.WilsonLoop.Core.OperationCouplings
public import CoreLean.WilsonLoop.Core.OuterOperationSetup
public import CoreLean.WilsonLoop.Core.RelicLayer
public import CoreLean.WilsonLoop.Core.SeparatedLabels
public import CoreLean.WilsonLoop.Core.SiteNear

/-!
# The radius at a site and the room of the rotations

Core, `eq:layer-factor-plus`, `eq:rotation-bound`, `eq:anchor-rotation`, `lem:preparatory-geometry`: the radius which the pair leaves at a site of the reading set, and its comparison with the room of the rotations there.

* `OperationFamily.siteRadius`: `ρ_{0,l}` in the components, and `2^{-(n-l)}ρ_{0,l}` outside of them.
* `OperationFamily.oldOrder_le_sc`: a site of the reading set in a component has a layer of at least `h`.
* `OperationFamily.anchor_notMem_region`: the anchors of the relic regions on the reading set lie outside the components.
* `OperationFamily.siteRoom`: the radius against which the transformation of the third configuration is measured at a site: the radius of the rotations of the layer in the components, and the radius at the site outside of them.
* `forSmall_layerRoom`: the radius of the rotations of the layer is at least `2^{-(n-l)}ρ_{0,l}`.
* `forSmall_siteRoom`: on the reading set the number `siteRoom` is at least the radius at the site.
* `forSmall_regionRoom`: in the components it is large against `ρ_{0,n}`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label Cubes Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

namespace OperationFamily

variable (S : OperationFamily G K T f c ϖ a C n)

open scoped Classical in
/-- **The radius at a site** `x` of the layer `l` of the label (Core, `eq:layer-factor-plus`): `ρ_{0,l}` in the treated components, where the layer of the new label is `n`, and `2^{-(n-l)}ρ_{0,l}` outside of them. -/
def siteRadius (x : Site C.size) : ℝ :=
  (if x ∈ S.ξ.region then 1 else 2⁻¹ ^ (S.n - S.ℓ.toDomainSeq.toDomSeq.sc x)) * S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x)

open scoped Classical in
/-- **The radius of the transformation of the third configuration at a site** (Core, `eq:rotation-bound`, `lem:argument-gauge`(ii)): the radius of the rotations of the layer in the treated components, and `2^{-(n-l)}ρ_{0,l}` outside of them. -/
def siteRoom (x : Site C.size) : ℝ :=
  if x ∈ S.ξ.region then S.layerRoom x else 2⁻¹ ^ (S.n - S.ℓ.toDomainSeq.toDomSeq.sc x) * S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x)

variable {S}

/-- A site of the reading set in a component lies in `Ω_h` (Core, `lem:preparatory-geometry`): the part of the component outside `Ω_h` lies in the old region. -/
theorem oldOrder_le_sc {x : Site C.size} (hx : x ∈ S.A.outerReadingSet) (hxr : x ∈ S.ξ.region) : S.old ≤ S.ℓ.toDomainSeq.toDomSeq.sc x := by
  obtain ⟨X, hX, hxX⟩ := S.ξ.mem_region.1 hxr
  refine S.ℓ.le_sc_iff.2 (by_contra fun h ↦ (mem_sdiff.1 hx).2 (subset_siteNbhd _ _ ?_))
  exact mem_chainNbhd.2 ⟨X, hX, oldNbhd_mono (Nat.zero_le 2) ((S.A.h𝒳 X hX).sdiff_Ω_oldOrder_subset (mem_sdiff.2 ⟨hxX, h⟩))⟩

/-- **The anchors on the reading set lie outside the components** (Core, `lem:preparatory-geometry`): a relic region within the distance `a_m` of a component lies in it, its scale is at most `h`, and its anchors lie in the first neighbourhood of the old region. -/
theorem anchor_notMem_region {x : Site C.size} (hx : x ∈ S.A.outerReadingSet) {q : ℕ × Finset (Site C.size)} (hq : q ∈ S.ℓ.relics) (hxq : x ∈ C.relicAnchors q) : x ∉ S.ξ.region := by
  intro hxr
  obtain ⟨X, hX, hxX⟩ := S.ξ.mem_region.1 hxr
  have hX' := S.A.h𝒳 X hX
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ q.2, dinf x y ≤ C.L ^ q.1 := by
    have h := hxq
    rw [CubeSystem.relicAnchors, dite_eq_left (S.ℓ.relic_scale_le_k hq)] at h
    exact (mem_filter.1 h).2.2
  have hqn : q.1 ≤ S.n := (S.ℓ.relic_scale q hq).2
  have hyZ : q.2 ⊆ S.ℓ.Z S.n := (S.ℓ.relic_subset_Z hq).trans (S.ℓ.Z_mono hqn)
  -- the relic region lies in the component
  have hyX : y ∈ (C.pi S.n S.ℓ.ord_le).unionSites X := by
    by_contra h
    have h₁ : C.M * C.R S.n * C.L ^ S.n ≤ dinf x y - 1 := S.ξ.distGE X hX x hxX y (mem_sdiff.2 ⟨hyZ hy, h⟩)
    have h₂ : C.L ^ q.1 ≤ C.L ^ S.n := Nat.pow_le_pow_right C.L_pos hqn
    have h₃ : 2 * C.L ^ S.n ≤ C.M * C.R S.n * C.L ^ S.n := Nat.mul_le_mul_right _ (((by have := S.A.hL; omega : 2 ≤ C.L).trans C.L_le_M).trans (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)))
    have h₄ : 1 ≤ C.L ^ S.n := Nat.one_le_pow _ _ C.L_pos
    have h₅ : 2 * C.L ^ S.n ≤ C.L ^ S.n - 1 := (h₃.trans h₁).trans (Nat.sub_le_sub_right (hxy.trans h₂) 1)
    omega
  have hqX : q.2 ⊆ (C.pi S.n S.ℓ.ord_le).unionSites X :=
    (S.ξ.subset_or_disjoint_unionSites (S.ℓ.relic_box q hq).isDinfPreconnected hyZ hX).resolve_right fun h ↦ disjoint_left.1 h hy hyX
  refine (mem_sdiff.1 hx).2 (subset_siteNbhd _ _ (mem_chainNbhd.2 ⟨X, hX, oldNbhd_mono (show 1 ≤ 2 by norm_num) ?_⟩))
  exact hX'.siteNbhd_relic_subset_oldNbhd hq hqX (hX'.relic_scale_le_oldOrder S.isolated hq hqX) (mem_siteNbhd.2 ⟨y, hy, hxy⟩)

/-- **The closeness in the radius of the site on the reading set**: the conditions of `OperationFamily.IsNearSite` with the one number `siteRoom`, since the anchors on the reading set lie outside the components. -/
theorem IsNearSite.of_siteRoom {κ : ℝ} {z : ℂ} {x : Site C.size} {t : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hx : x ∈ S.A.outerReadingSet) (ho : x ∉ S.ξ.region → G.NearGroup (t * S.argGauge z x) (κ * S.siteRoom x)) (hi : x ∈ S.ξ.region → G.NearGroup t (κ * S.siteRoom x))
    (ha : ∀ q ∈ S.ℓ.relics, x ∈ C.relicAnchors q → AnchorBound t (κ * S.siteRoom x)) : S.IsNearSite κ z x t := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun q hq hxq ↦ ?_⟩
  · have h₁ : G.NearGroup (t * S.argGauge z x) (κ * S.siteRoom x) := ho h
    rwa [siteRoom, ite_eq_right h] at h₁
  · have h₁ : G.NearGroup t (κ * S.siteRoom x) := hi h
    rwa [siteRoom, ite_eq_left h] at h₁
  · have h₁ : AnchorBound t (κ * S.siteRoom x) := ha q hq hxq
    rwa [siteRoom, ite_eq_right (anchor_notMem_region (S := S) (x := x) (q := q) hx hq hxq)] at h₁

end OperationFamily

open OperationFamily

/-- **The radius of the rotations of the layer** `l` of a site is at least `2^{-(n-l)}ρ_{0,l}` (Core, `eq:rotation-bound`). -/
theorem forSmall_layerRoom (B : OperationBase G) : ForSmallOperations B fun {_ _ _ _ _ _ C _} S ↦ ∀ x : Site C.size, 2⁻¹ ^ (S.n - S.ℓ.toDomainSeq.toDomSeq.sc x) * S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x) ≤ S.layerRoom x := by
  refine (forSmall_operationCouplings B (τ := fun _ ↦ 1) fun _ ↦ one_pos).mono fun {K _ f _ _ a C n} S ⟨_, h₂, _⟩ x ↦ ?_
  obtain ⟨l, hl⟩ : ∃ l, l = S.ℓ.toDomainSeq.toDomSeq.sc x := ⟨_, rfl⟩
  have hln : l ≤ n := hl ▸ S.ℓ.sc_le x
  have hρ : 0 ≤ S.Φ.ρ.ρ₀ l := S.hΦ.valid.ρ₀_nonneg l
  have h : S.Φ.ρ.ρ₀ l ≤ 1 * S.Φ.c.rotationRadius (max 1 l) := (h₂ l hln).1
  rw [one_mul] at h
  rw [layerRoom, ← hl, mul_comm]
  exact mul_le_mul h (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le_sub_left (le_max_right 1 l) S.n)) (by positivity) (hρ.trans h)

/-- **The radius at a site of the reading set** is at most the number `siteRoom` (Core, `eq:layer-factor-plus`, `eq:rotation-bound`, `eq:component-rotation-room`). -/
theorem forSmall_siteRoom (B : OperationBase G) : ForSmallOperations B fun {_ _ _ _ _ _ _ _} S ↦ ∀ x ∈ S.A.outerReadingSet, S.siteRadius x ≤ S.siteRoom x := by
  refine (forSmall_operationCouplings B (τ := fun _ ↦ 1) fun _ ↦ one_pos).mono fun {K _ f _ _ a C n} S ⟨h₁, _, h₃⟩ x hx ↦ ?_
  rw [siteRadius, siteRoom]
  split_ifs with hxr
  · obtain ⟨X, hX, -⟩ := S.ξ.mem_region.1 hxr
    have hold : S.old ≤ S.ℓ.toDomainSeq.toDomSeq.sc x := oldOrder_le_sc (S := S) (x := x) hx hxr
    have hln : S.ℓ.toDomainSeq.toDomSeq.sc x ≤ n := S.ℓ.sc_le x
    have hl₁ : max 1 (S.ℓ.toDomainSeq.toDomSeq.sc x) = S.ℓ.toDomainSeq.toDomSeq.sc x := max_eq_right (S.one_le.trans hold)
    have h : S.Φ.ρ.ρ₀ n ≤ 1 * (S.Φ.c.rotationRadius (S.ℓ.toDomainSeq.toDomSeq.sc x) * 2⁻¹ ^ (n - S.ℓ.toDomainSeq.toDomSeq.sc x)) := (h₁ ⟨X, hX⟩ (S.ℓ.toDomainSeq.toDomSeq.sc x) hold hln).2
    rw [one_mul] at h
    rw [one_mul, layerRoom, hl₁]
    exact (h₃ (S.ℓ.toDomainSeq.toDomSeq.sc x) n hln le_rfl).trans h
  · exact le_rfl

/-- **The room of the rotations in the components** (Core, `eq:rotation-bound`): on the reading set it is large against the radius `ρ_{0,n}`. -/
theorem forSmall_regionRoom (B : OperationBase G) {τ : OperationConstants G B → ℝ} (hτ : ∀ K, 0 < τ K) : ForSmallOperations B fun {K _ _ _ _ _ _ n} S ↦ ∀ x ∈ S.A.outerReadingSet, x ∈ S.ξ.region → S.Φ.ρ.ρ₀ n ≤ τ K * S.siteRoom x := by
  refine (forSmall_operationCouplings B hτ).mono fun {K _ f _ _ a C n} S ⟨h₁, _, _⟩ x hx hxr ↦ ?_
  obtain ⟨X, hX, -⟩ := S.ξ.mem_region.1 hxr
  have hold : S.old ≤ S.ℓ.toDomainSeq.toDomSeq.sc x := oldOrder_le_sc (S := S) (x := x) hx hxr
  have hl₁ : max 1 (S.ℓ.toDomainSeq.toDomSeq.sc x) = S.ℓ.toDomainSeq.toDomSeq.sc x := max_eq_right (S.one_le.trans hold)
  rw [siteRoom, ite_eq_left hxr, layerRoom, hl₁]
  exact (h₁ ⟨X, hX⟩ (S.ℓ.toDomainSeq.toDomSeq.sc x) hold (S.ℓ.sc_le x)).2

end CoreLean.WilsonLoop

end
