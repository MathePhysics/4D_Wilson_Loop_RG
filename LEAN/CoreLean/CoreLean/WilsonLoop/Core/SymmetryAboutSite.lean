module

public import CoreLean.WilsonLoop.Core.GridSymmetry
public import CoreLean.WilsonLoop.Core.LinfDist
public import CoreLean.WilsonLoop.Core.Scales

/-!
# The permutations of the coordinates about a site — Core `lem:cell-energy`

Core `lem:cell-energy` (`Continuum Limit Drafts/BALABAN_CORE.tex`) uses the permutations of the
coordinates about the centre `c` of a cell, which map the cell and the cube `Q_c` of the side
`½ ℓ_𝕋` about `c` onto themselves.  In the lattice both sets are balls of the distance `|·|_∞`, and
these are invariant under all the symmetries which fix their centre.

## Main definitions

* `LatticeSymm.permAbout σ p`: the permutation `x ↦ P(x − p) + p` of the coordinates about `p`.

## Main statements

* `LatticeSymm.dinf_site`, `LatticeSymm.image_siteBox`: the symmetries preserve the distance
  `|·|_∞` and map the balls onto balls.
* `CubeGrid.liftSymm_permAbout`, `CubeGrid.refineSymm_permAbout`: the permutation about a cube of a
  grid lifts to that about its centre; `CubeGrid.refineSymm_translation`, for the translations.
* `FitsHalfTorus.siteBox`, `Scales.fitsHalfTorus_siteBox`: the balls which fit in half the torus,
  among them that of the radius `Scales.halfRadius`.

## References

* Core `lem:cell-energy`, `def:grid-maps`, `def:regular-terms`(v).
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Finset

variable {n : ℕ}

namespace LatticeSymm

/-- **The permutation of the coordinates about the site `p`**, `x ↦ P(x − p) + p` with
`(P y)_{σμ} = y_μ` (Core `lem:cell-energy`, the proof, (Perm)). -/
def permAbout (σ : Equiv.Perm (Fin 4)) (p : Site n) : LatticeSymm n :=
  ⟨σ, fun _ ↦ true, p - p ∘ σ.symm⟩

variable (σ : Equiv.Perm (Fin 4)) (p : Site n)

@[simp] theorem permAbout_perm : (permAbout σ p).perm = σ := rfl

@[simp] theorem permAbout_sign (μ : Fin 4) : (permAbout σ p).sign μ = true := rfl

theorem permAbout_site (x : Site n) : (permAbout σ p).site x = (x - p) ∘ σ.symm + p := by
  funext ν
  simp only [permAbout, site, eps, ↓reduceIte, one_mul, Pi.sub_apply, Function.comp_apply,
    Pi.add_apply]
  ring

/-- The permutation about `p` fixes `p`. -/
@[simp]
theorem permAbout_site_self : (permAbout σ p).site p = p := by
  rw [permAbout_site, sub_self]
  exact zero_add p

variable [NeZero n] (h : LatticeSymm n)

/-- **The symmetries of the lattice preserve the distance `|·|_∞`** of the torus. -/
@[simp]
theorem dinf_site (x y : Site n) : Blocks.dinf (h.site x) (h.site y) = Blocks.dinf x y := by
  refine eq_of_forall_ge_iff fun d ↦ ?_
  rw [Blocks.dinf_le_iff, Blocks.dinf_le_iff, ← h.perm.forall_congr_right]
  refine forall_congr' fun μ ↦ ?_
  rw [h.site_apply_perm, h.site_apply_perm, add_sub_add_right_eq_sub, ← mul_sub, h.eps_eq]
  cases h.sign μ
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, Blocks.cd_neg]
  · simp only [↓reduceIte, one_mul]

/-- **The symmetries of the lattice map the balls onto the balls.** -/
theorem image_siteBox (c : Site n) (ρ : ℕ) :
    (siteBox c ρ).image h.site = siteBox (h.site c) ρ := by
  ext y
  rw [h.mem_image_site, mem_siteBox, mem_siteBox, ← h.dinf_site, h.site_invSite]

end LatticeSymm

/-- **The permutation about a cube lifts to the permutation about its centre.** -/
@[simp]
theorem CubeGrid.liftSymm_permAbout [NeZero n] (g : CubeGrid n) (σ : Equiv.Perm (Fin 4))
    (b : g.Idx) : g.liftSymm (.permAbout σ b) = .permAbout σ (g.centre b) := by
  ext μ
  · rfl
  · rfl
  · simp only [liftSymm_shift, LatticeSymm.permAbout, sub_eq_add_neg, centre, Pi.add_apply,
      Pi.neg_apply, Function.comp_apply, blockCtr_add g.side_mul_num, blockCtr_neg g.side_mul_num]

/-- The permutation about a cube of the coarser grid is, on the finer grid, the permutation about
the cube with the same centre. -/
theorem CubeGrid.refineSymm_permAbout [NeZero n] {g G : CubeGrid n} (hd : g.side ∣ G.side)
    (σ : Equiv.Perm (Fin 4)) (b : G.Idx) :
    refineSymm g G (.permAbout σ b) = .permAbout σ (g.cubeOf (G.centre b)) :=
  g.liftSymm_injective <| by
    rw [liftSymm_refineSymm _ hd, liftSymm_permAbout, liftSymm_permAbout, centre_cubeOf_centre hd]

/-- The translation by a cube of the coarser grid is, on the finer grid, the translation by the cube
with the same centre. -/
theorem CubeGrid.refineSymm_translation {n : ℕ} [NeZero n] {g G : CubeGrid n}
    (hd : g.side ∣ G.side) (u : G.Idx) :
    refineSymm g G (.translation u) = .translation (g.cubeOf (G.centre u)) :=
  g.liftSymm_injective <| by
    rw [liftSymm_refineSymm _ hd, liftSymm_translation, liftSymm_translation,
      centre_cubeOf_centre hd]

/-- **The ball of radius `ρ` fits in half the torus if `2(2ρ + 1) < n`**: its sites lie in a box of
`2ρ + 1` sites, whose closed cells lie in a cube of a side of less than half the period. -/
theorem FitsHalfTorus.siteBox [NeZero n] (c : Site n) {ρ : ℕ} (h : 4 * ρ + 2 < n) :
    FitsHalfTorus (siteBox c ρ) := by
  refine ⟨fun μ ↦ c μ - (ρ : ZMod n), 2 * ρ, by omega, fun y hy μ ↦ ?_⟩
  have h₁ : (y μ - c μ).valMinAbs.natAbs ≤ ρ := (Blocks.cd_le_dinf y c μ).trans (mem_siteBox.1 hy)
  set z := (y μ - c μ).valMinAbs with hz
  have h₂ : ((z + ρ).toNat : ℤ) = z + ρ := Int.toNat_of_nonneg (by omega)
  have h₃ : (y - fun μ ↦ c μ - (ρ : ZMod n)) μ = (((z + ρ).toNat : ℕ) : ZMod n) := by
    rw [← Int.cast_natCast (z + ρ).toNat, h₂, Int.cast_add, hz, ZMod.coe_valMinAbs, Pi.sub_apply,
      Int.cast_natCast]
    ring
  rw [h₃, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  omega

/-- **The radius of the largest ball which fits in half the torus.**  The cube `Q_c` of the side
`½ ℓ_𝕋` of Core `lem:cell-energy` is the ball of the radius `⌊n/4⌋`, `n = 2 L^{m_𝕋 + k}`; a domain
which fills it lies in no cube of a side of *less* than `½ ℓ_𝕋`, as `def:regular-terms`(v) asks, and
the covariance is used for the domains in the ball `Q'_c` of the radius `⌊n/4⌋ − 1`.  The others
are large, and are among the domains which contribute an error only (Core, the proof, (P)). -/
def Scales.halfRadius (S : Scales) : ℕ := S.size / 4 - 1

/-- In lattice steps the inner radius of Core `lem:cell-energy` falls one short
of a quarter of the torus side. -/
theorem Scales.halfRadius_eq (S : Scales) : S.halfRadius = S.size / 4 - 1 := rfl

/-- **The cube `Q'_c` fits in half the torus** (Core `lem:cell-energy`): the size `2 L^{m_𝕋 + k}`
of the torus is not divisible by `4`, so that the sites within `¼ ℓ_𝕋 - a₀` of `c`, the ball of the
radius `S.halfRadius`, lie in a cube of `½ ℓ_𝕋 - 2 a₀` sites.  The Core's cube `Q_c` of the side
`½ ℓ_𝕋`, the sites within `¼ ℓ_𝕋` of `c`, does not: its closed cells fill a cube of the side
`½ ℓ_𝕋`, and `def:regular-terms`(v) asks less. -/
theorem Scales.fitsHalfTorus_siteBox (S : Scales) (c : Site S.size) :
    FitsHalfTorus (siteBox c S.halfRadius) := by
  refine FitsHalfTorus.siteBox c ?_
  obtain ⟨a, ha⟩ := S.odd_L.pow (n := S.mT + S.k)
  have : S.size = 2 * S.L ^ (S.mT + S.k) := rfl
  have h4 : 4 < S.size := by simpa using S.four_mul_pow_lt_size (j := 0) (Nat.zero_le _)
  rw [halfRadius_eq]
  omega

end WilsonLoop

end CoreLean
