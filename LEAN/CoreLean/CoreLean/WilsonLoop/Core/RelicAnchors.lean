module

public import CoreLean.WilsonLoop.Core.BoundarySupport
public import CoreLean.WilsonLoop.Core.BoundaryMove
public import CoreLean.WilsonLoop.Core.StepArgRotation

@[expose] public section

/-!
# The anchors of a relic region and the admissible rotations

Core, `def:label`, the paragraph on the relic regions, and `def:other-terms`(iii), `eq:anchor-rotation`. A boundary term may depend on the pending variables of the relic regions
`(X_r, m)` for which its set `X^{∼w}` and `X_r^+` have a point in common (`Label.nearRelics`). The anchors of such a region lie in `X_r^+`, and hence in the support of the term. The
rotations which are close to `1` at these anchors form a closed set which is read on the support only and which contains the conjugates.

* `CubeSystem.relicAnchors_subset_relicPlus`, `Label.relicAnchors_subset_boundarySupport`: the anchors lie in `X_r^+` and in the support.
* `Label.nearRelics_subset`: the regions of an old term are among those of the new term which reads it.
* `Label.anchorRotations`: the rotations close to `1` at the anchors, with its three properties; `Label.anchorRotations_old`: their bound at the anchors of an old term.
-/

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes Blocks ConjAlgebra

variable {N : ℕ} {C : CubeSystem}

/-- **The anchors of a relic region lie in `X^+`.** -/
theorem CubeSystem.relicAnchors_subset_relicPlus {r : ℕ × Finset (Site C.size)} (hr : C.IsRelicBox r.1 r.2) : C.relicAnchors r ⊆ C.relicPlus r := by
  obtain ⟨hk, cb, l, -, hbox⟩ := hr
  intro y hy
  rw [CubeSystem.relicAnchors, dite_eq_left hk, mem_filter] at hy
  obtain ⟨-, -, x, hx, hyx⟩ := hy
  rw [CubeSystem.relicPlus, dite_eq_left hk, CubeGrid.mem_unionSites, mem_enlargeIter]
  refine ⟨(C.r r.1 hk).cubeOf x, CubeGrid.mem_inner.2 fun z hz => ?_, ?_⟩
  · rw [hbox] at hx ⊢
    rw [CubeGrid.mem_unionSites, CubeGrid.mem_sites.1 hz]
    exact CubeGrid.mem_unionSites.1 hx
  · refine CubeGrid.near_of_dinf_le ?_
    rw [dinf_comm, C.r_side]
    have h1 : 0 < C.M * C.R r.1 := Nat.pos_of_ne_zero fun h => by
      have := CubeSystem.one_le_M_mul_R_mul_pow (C := C) r.1
      rw [h, zero_mul] at this
      omega
    exact hyx.trans ((Nat.le_mul_of_pos_left _ h1).trans (Nat.le_mul_of_pos_left _ two_pos))

/-- The conjugate of an element close to `1` is close to `1`. -/
theorem AnchorBound.conj {w : (Matrix (Fin N) (Fin N) ℂ)ˣ} {c : ℝ} (hw : AnchorBound w c) : AnchorBound (conjU w) c := by
  have key : ∀ v : (Matrix (Fin N) (Fin N) ℂ)ˣ, ‖((conjU v : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ =
      ‖((v⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ := fun v => by
    have e : ((conjU v : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1 = star (((v⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) := by
      rw [star_sub, star_one, ← Units.coe_star, star_inv]
      rfl
    rw [e, norm_star]
  exact ⟨(key w).trans_le hw.2, by rw [← conjU_inv, key, inv_inv]; exact hw.1⟩

namespace Label

variable {m : ℕ} (ℓ : Label C m)

/-- **The anchors of a region near a set `S`** lie in the three layers of cubes of `π_j` about `X^+`, which belong to the support of a term with the set `S`. -/
theorem relicAnchors_subset {j : ℕ} {hj : j ≤ C.k} {S : Finset (Site C.size)} {r : ℕ × Finset (Site C.size)} (hr : r ∈ ℓ.nearRelics j S) (l : ℕ) :
    C.relicAnchors r ⊆ (C.pi j hj).unionSites (enlargeIter l (C.relicCubes j hj r)) := fun y hy =>
  CubeGrid.mem_unionSites.2 (subset_enlargeIter l _ (CubeGrid.mem_meeting_iff_exists_cubeOf_eq.2
    ⟨y, CubeSystem.relicAnchors_subset_relicPlus (ℓ.relic_box r (ℓ.mem_nearRelics.1 hr).1) hy, rfl⟩))

/-- The anchors of the regions near the set `X^{∼w}` of a boundary term lie in its support. -/
theorem relicAnchors_subset_boundarySupport {j : ℕ} {hj : j ≤ C.k} {w k : ℕ} {X : Finset (C.pi j hj).Idx} {r : ℕ × Finset (Site C.size)}
    (hr : r ∈ ℓ.nearRelics j ((C.pi j hj).unionSites (enlargeIter w X))) : C.relicAnchors r ⊆ ℓ.boundarySupport j hj w k X := fun _ hy =>
  mem_union_right _ (mem_biUnion.2 ⟨r, hr, ℓ.relicAnchors_subset hr (w + 3) hy⟩)

/-- **The regions near the set of a term are near every larger set**, for a label with the same relic regions and a scale which is not smaller: the regions on whose pending
variables an old term may depend are among those of the new term which reads it. -/
theorem nearRelics_subset {m' : ℕ} {ℓ' : Label C m'} (h : ℓ.relics ⊆ ℓ'.relics) {j j' : ℕ} (hjj : j ≤ j') {S S' : Finset (Site C.size)} (hS : S ⊆ S') :
    ℓ.nearRelics j S ⊆ ℓ'.nearRelics j' S' := fun r hr => by
  obtain ⟨h1, h2, h3⟩ := ℓ.mem_nearRelics.1 hr
  exact ℓ'.mem_nearRelics.2 ⟨h h1, h2.trans hjj, fun hd => h3 fun x hx y hy => hd x (hS hx) y hy⟩

/-- A relic region is near every set which has a site in common with it, in particular near its marked cube. -/
theorem mem_nearRelics_of_mem {r : ℕ × Finset (Site C.size)} (hr : r ∈ ℓ.relics) {j : ℕ} (hj : r.1 ≤ j) {S : Finset (Site C.size)} {x : Site C.size} (hx : x ∈ S)
    (hxr : x ∈ C.relicPlus r) : r ∈ ℓ.nearRelics j S :=
  ℓ.mem_nearRelics.2 ⟨hr, hj, fun hd => by
    have k := hd x hx x hxr
    rw [dinf_self] at k
    omega⟩

/-- **The rotations which are close to `1` at the anchors** of the regions near the set `S`, with a bound for each scale (`eq:anchor-rotation`). -/
def anchorRotations (N : ℕ) (j : ℕ) (S : Finset (Site C.size)) (b : ℕ → ℝ) : Set (Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) :=
  {r | ∀ i ∈ ℓ.nearRelics j S, ∀ y ∈ C.relicAnchors i, AnchorBound (r y) (b i.1)}

variable {ℓ} {j : ℕ} {S : Finset (Site C.size)} {b : ℕ → ℝ}

/-- For the set `X^{∼w}` of a boundary term they are read on its support. -/
theorem anchorRotations_congr {hj : j ≤ C.k} {w k : ℕ} {X : Finset (C.pi j hj).Idx} {r r' : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : ∀ x ∈ ℓ.boundarySupport j hj w k X, r x = r' x) (hr : r ∈ ℓ.anchorRotations N j ((C.pi j hj).unionSites (enlargeIter w X)) b) :
    r' ∈ ℓ.anchorRotations N j ((C.pi j hj).unionSites (enlargeIter w X)) b := fun i hi y hy => h y (ℓ.relicAnchors_subset_boundarySupport hi hy) ▸ hr i hi y hy

/-- **The rotations for a new term at the anchors of an old one**: the room of a factor two between two scales, with the margins `7/8` or `1`, leaves the factor `4/7`. -/
theorem anchorRotations_old {m' : ℕ} {ℓ' : Label C m'} (h : ℓ.relics ⊆ ℓ'.relics) {n : ℕ} (hjn : j ≤ n) {S' : Finset (Site C.size)} (hS : S ⊆ S') {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    {lam lam' : ℝ} (h1 : 7 / 8 ≤ lam) (h2 : lam' ≤ 1) {r : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hr : r ∈ ℓ'.anchorRotations N (n + 1) S' fun i => lam' * a i * 2⁻¹ ^ (n + 1 - i)) :
    ∀ i ∈ ℓ.nearRelics j S, ∀ y ∈ C.relicAnchors i, AnchorBound (r y) (4 / 7 * (lam * a i.1 * 2⁻¹ ^ (j - i.1))) := fun i hi y hy => by
  have hij := (ℓ.mem_nearRelics.1 hi).2.1
  refine (hr i (ℓ.nearRelics_subset h (hjn.trans (Nat.le_succ n)) hS hi) y hy).mono ?_
  have e1 : (2⁻¹ : ℝ) ^ (n + 1 - i.1) ≤ 1 / 2 * 2⁻¹ ^ (j - i.1) := by
    have e2 : n + 1 - i.1 = (n - j) + (j - i.1) + 1 := by omega
    rw [e2, pow_succ, pow_add]
    have e3 : (2⁻¹ : ℝ) ^ (n - j) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have e4 : (0 : ℝ) ≤ 2⁻¹ ^ (j - i.1) := by positivity
    have e5 := mul_le_mul_of_nonneg_right e3 e4
    linarith only [e5]
  have e6 : (0 : ℝ) ≤ a i.1 * 2⁻¹ ^ (j - i.1) := mul_nonneg (ha _) (by positivity)
  have e7 : a i.1 * 2⁻¹ ^ (n + 1 - i.1) ≤ a i.1 * (1 / 2 * 2⁻¹ ^ (j - i.1)) := mul_le_mul_of_nonneg_left e1 (ha _)
  have e8 : lam' * (a i.1 * 2⁻¹ ^ (n + 1 - i.1)) ≤ 1 * (a i.1 * 2⁻¹ ^ (n + 1 - i.1)) := mul_le_mul_of_nonneg_right h2 (mul_nonneg (ha _) (by positivity))
  have e9 := mul_le_mul_of_nonneg_right h1 e6
  change lam' * a i.1 * 2⁻¹ ^ (n + 1 - i.1) ≤ _
  linarith only [e7, e8, e9]

/-- They form a closed set. -/
theorem isClosed_anchorRotations : IsClosed (ℓ.anchorRotations N j S b) := by
  have e : ℓ.anchorRotations N j S b = ⋂ i ∈ ℓ.nearRelics j S, ⋂ y ∈ C.relicAnchors i,
      {r : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ | AnchorBound (r y) (b i.1)} := by
    ext r
    simp only [Set.mem_iInter]
    rfl
  rw [e]
  refine isClosed_biInter fun i _ => isClosed_biInter fun y _ => ?_
  have c1 : Continuous fun r : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ => ‖((r y : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ :=
    ((Units.continuous_val.comp (continuous_apply y)).sub continuous_const).norm
  have c2 : Continuous fun r : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ => ‖(((r y)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ :=
    ((Units.continuous_val.comp (continuous_apply y).inv).sub continuous_const).norm
  exact (isClosed_le c1 continuous_const).inter (isClosed_le c2 continuous_const)

/-- They contain the conjugates. -/
theorem conj_mem_anchorRotations {r : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hr : r ∈ ℓ.anchorRotations N j S b) :
    (fun y => conjU (r y)) ∈ ℓ.anchorRotations N j S b := fun i hi y hy => (hr i hi y hy).conj

end Label

end CoreLean.WilsonLoop

end
