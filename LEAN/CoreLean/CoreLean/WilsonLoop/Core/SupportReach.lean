module

public import CoreLean.WilsonLoop.Core.BoundaryGeometry
public import CoreLean.WilsonLoop.Core.CellCentreDistance

/-!
# The reach of a support

Core (`BALABAN_CORE.tex`) `lem:support-reach`: how far the support `X^♮` of a boundary term reaches
from the set `X^{∼w}` of the term, from the region of large fields, and from the relic regions.
Distances are `ℓ^∞`-distances in units of `a₀`, in which `a_j` is `L^j`.

* `CubeGrid.exists_cubeOf_eq_dinf_le`: a point has a point within `r` sides in every cube within `r`
  layers of its cube.
* `Label.exists_dinf_le_of_mem_largeLayers`: the set `(X^{∼w} ∩ Z_j^{[k]})^{[k]}`.
* `Label.exists_dinf_le_of_mem_relicLayers`: the sets `(X̂^+_{r,j})^{∼(w+3)}`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes Blocks

/-- A point `x` has a point within `r` sides of a cube in every cube within `r` layers of the cube of
`x`: the translate of `x` by the difference of the centres. -/
theorem CubeGrid.exists_cubeOf_eq_dinf_le {n : ℕ} [NeZero n] (g : CubeGrid n) {r : ℕ} {x : Site n}
    {c : g.Idx} (h : Near r (g.cubeOf x) c) : ∃ y, g.cubeOf y = c ∧ dinf x y ≤ r * g.side := by
  refine ⟨x + g.centre (c - g.cubeOf x), by rw [g.cubeOf_add_centre]; abel, ?_⟩
  have h1 : dinf x (x + g.centre (c - g.cubeOf x)) = dinf (g.centre (g.cubeOf x)) (g.centre c) := by
    have h2 : g.centre c = g.centre (c - g.cubeOf x) + g.centre (g.cubeOf x) := by
      rw [← g.centre_add, sub_add_cancel]
    unfold dinf
    refine sup_congr rfl fun μ _ ↦ ?_
    rw [h2, Pi.add_apply, Pi.add_apply, sub_add_cancel_left, sub_add_cancel_right]
  rw [h1, g.dinf_centre_centre, mul_comm]
  exact Nat.mul_le_mul_right _ (dinf_le_iff.2 (near_iff.1 h))

variable {C : CubeSystem}

namespace Label

variable {ord : ℕ} (ℓ : Label C ord) {j : ℕ} {hj : j ≤ C.k}

/-- **`lem:support-reach`, the layers of large fields**: every point of `(X^{∼w} ∩ Z_j^{[k]})^{[k]}`
has a distance of at most `k M a_j` from `X^{∼w}` and of at most `2 k M a_j` from `Z_j`. -/
theorem exists_dinf_le_of_mem_largeLayers {k : ℕ} {Y : Finset (C.pi j hj).Idx} {x : Site C.size}
    (hx : x ∈ (C.pi j hj).unionSites (ℓ.largeLayers j hj k Y)) :
    (∃ y ∈ (C.pi j hj).unionSites Y, dinf x y ≤ k * (C.M * C.L ^ j)) ∧
      ∃ z ∈ ℓ.Z j, dinf x z ≤ 2 * k * (C.M * C.L ^ j) := by
  obtain ⟨c, hc, hcx⟩ := mem_enlargeIter.1 (CubeGrid.mem_unionSites.1 hx)
  obtain ⟨hcY, hcZ⟩ := mem_inter.1 hc
  obtain ⟨d, hd, hdc⟩ := mem_enlargeIter.1 hcZ
  obtain ⟨y, hy, hxy⟩ := (C.pi j hj).exists_cubeOf_eq_dinf_le hcx.symm
  obtain ⟨z, hz, hyz⟩ := (C.pi j hj).exists_cubeOf_eq_dinf_le (x := y) (hy ▸ hdc.symm)
  rw [C.pi_side] at hxy hyz
  refine ⟨⟨y, CubeGrid.mem_unionSites.2 (hy ▸ hcY), hxy⟩, z, ?_, ?_⟩
  · exact ℓ.mem_largeCubes.1 hd (CubeGrid.mem_sites.2 hz)
  · refine (dinf_triangle x y z).trans ((add_le_add hxy hyz).trans_eq ?_)
    ring

/-- **`lem:support-reach`, the relic regions**: every point of a set `(X̂^+_{r,j})^{∼(w+3)}`, `w ≤ 3`,
of a relic region `(X_r, m_r)`, `m_r ≤ j`, has a distance of at most `(w + 4) M a_j ≤ 7 M a_j` from
`X_r^+`, and of at most `2 M R_{m_r} a_{m_r} + 7 M a_j ≤ (2 R_j + 7) M a_j` from `X_r`, a set in
`Z_{m_r} ⊆ Z_j`. -/
theorem exists_dinf_le_of_mem_relicLayers {w : ℕ} (hw : w ≤ 3) {r : ℕ × Finset (Site C.size)}
    (hr : r ∈ ℓ.relics) (hrj : r.1 ≤ j) {x : Site C.size}
    (hx : x ∈ (C.pi j hj).unionSites (enlargeIter (w + 3) (C.relicCubes j hj r))) :
    (∃ y ∈ C.relicPlus r, dinf x y ≤ (w + 4) * (C.M * C.L ^ j)) ∧
      (∃ z ∈ r.2, dinf x z ≤ 2 * (C.M * C.R r.1 * C.L ^ r.1) + 7 * (C.M * C.L ^ j) ∧
        dinf x z ≤ (2 * C.R j + 7) * (C.M * C.L ^ j)) ∧ r.2 ⊆ ℓ.Z r.1 ∧ ℓ.Z r.1 ⊆ ℓ.Z j := by
  have hrk : r.1 ≤ C.k := hrj.trans hj
  -- a point of `X_r^+` in the cube of `X̂^+` nearest to `x`
  obtain ⟨c, hc, hcx⟩ := mem_enlargeIter.1 (CubeGrid.mem_unionSites.1 hx)
  obtain ⟨y, hy, hyc⟩ := CubeGrid.mem_meeting_iff_exists_cubeOf_eq.1 hc
  obtain ⟨x', hx', hxx'⟩ := (C.pi j hj).exists_cubeOf_eq_dinf_le hcx.symm
  have hx'y : dinf x' y ≤ 1 * (C.pi j hj).side := by
    have hcell : ∀ u : Site C.size, (C.pi j hj).cubeOf u = c →
        dinf u ((C.pi j hj).centre c) ≤ ((C.pi j hj).side - 1) / 2 := fun u hu ↦ by
      simpa using CubeGrid.dinf_centre_le (g := C.pi j hj) (x := u) (c := c) (r := 0)
        fun μ ↦ by rw [hu, sub_self]; simp [cd]
    have h1 := hcell x' hx'
    have h2 := hcell y hyc
    rw [dinf_comm] at h2
    have := dinf_triangle x' ((C.pi j hj).centre c) y
    omega
  rw [C.pi_side] at hxx' hx'y
  have hxy : dinf x y ≤ (w + 4) * (C.M * C.L ^ j) :=
    (dinf_triangle x x' y).trans ((add_le_add hxx' hx'y).trans_eq (by ring))
  -- a point of `X_r` within two sides of `𝗋_{m_r}`
  have hyP := hy
  rw [CubeSystem.relicPlus, dite_eq_left hrk] at hyP
  obtain ⟨d, hd, hdy⟩ := mem_enlargeIter.1 (CubeGrid.mem_unionSites.1 hyP)
  obtain ⟨z, hz, hyz⟩ := (C.r r.1 hrk).exists_cubeOf_eq_dinf_le hdy.symm
  rw [C.r_side] at hyz
  have hzX : z ∈ r.2 := CubeGrid.mem_inner.1 hd (CubeGrid.mem_sites.2 hz)
  have h7 : (w + 4) * (C.M * C.L ^ j) ≤ 7 * (C.M * C.L ^ j) := Nat.mul_le_mul_right _ (by omega)
  have hxz : dinf x z ≤ 2 * (C.M * C.R r.1 * C.L ^ r.1) + 7 * (C.M * C.L ^ j) := by
    have := dinf_triangle x y z
    omega
  refine ⟨⟨y, hy, hxy⟩, ⟨z, hzX, hxz, hxz.trans ?_⟩, fun u hu ↦ ?_, ℓ.Z_mono hrj⟩
  · have := CubeSystem.M_mul_R_mul_pow_le (C := C) hrj hj
    calc _ ≤ 2 * (C.M * C.R j * C.L ^ j) + 7 * (C.M * C.L ^ j) := by omega
      _ = (2 * C.R j + 7) * (C.M * C.L ^ j) := by ring
  · exact mem_compl.2 (disjoint_left.1 (ℓ.relic_disjoint_Λ r hr) hu)

end Label

end CoreLean.WilsonLoop

end
