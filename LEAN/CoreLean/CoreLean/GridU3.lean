module

public import CoreLean.RetainedUnitCircSum
public import CoreLean.WilsonLoop.Core.SequenceAveragesCovariance
public import CoreLean.GridBox
public import CoreLean.GridHess

@[expose] public section

/-! # The grid map on the lattice of the level `n`

A site `z` of `T^{(n)}` sits at the fine site `upN z`, a point of the lattice of the scale `n`; a grid map carries
that lattice (`GridMap.inLat_map`), so `τₙ z = crd'ₙ(τ(upN z))` is the site of `T'^{(n)}` at `τ(upN z)`
(`upN_τn`), and `τₙ` carries the offsets of the sites of `T^{(n)}` as `τ` carries those of the fine sites, scaled by
`Lⁿ` (`upN_ofs`, `τn_ofs`).
* `upN_eq_upTo`, `ofs_eq_add_sum`, `upN_ofs`, `WGrid.inLat_upN`, `WGrid.τn`, `WGrid.upN_τn`, `WGrid.τn_ofs`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices LatticePaths MultiscaleAverages SequenceAverages Blocks

variable {N : ℕ}

/-- `upN` is the map `upTo` of the levels. -/
lemma upN_eq_upTo (hh m k : ℕ) : ∀ j (y : Site (nn hh m k j)), upN hh m k j y = RetainedUnit.upTo hh m k j y
  | 0, _ => rfl
  | j + 1, y => upN_eq_upTo hh m k j (up hh m k j y)

/-- An offset is the sum of the units with the coordinates as coefficients. -/
lemma ofs_eq_add_sum {n : ℕ} (z : Site n) (v : Fin 4 → ℤ) : ofs z v = z + ∑ σ, v σ • unit n σ := by
  unfold ofs
  congr 1
  funext ν
  rw [Finset.sum_apply, Finset.sum_eq_single ν]
  · simp [unit]
  · intro σ _ hσ
    simp [unit, Pi.single_eq_of_ne' hσ]
  · simp

/-- **`upN` carries the offsets, scaled by `Lʲ`.** -/
lemma upN_ofs (hh m k j : ℕ) (hj : j ≤ k) (z : Site (nn hh m k j)) (v : Fin 4 → ℤ) :
    upN hh m k j (ofs z v) = ofs (upN hh m k j z) (fun σ => ((2 * hh + 1) ^ j : ℕ) * v σ) := by
  rw [upN_eq_upTo, upN_eq_upTo, ofs_eq_add_sum, ofs_eq_add_sum]
  have e : ∀ a, RetainedUnit.upTo hh m k j a = RetainedUnit.upToHom hh m k j hj a := fun _ => rfl
  rw [e, map_add, map_sum, ← e]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_zsmul, ← e, RetainedUnit.upTo_unit hh m k j hj, ← natCast_zsmul, smul_smul, mul_comm]

namespace WGrid

variable (G : WGrid)

/-- The level `n` is at most the depth of the walk sequence. -/
lemma n_le_kT : G.n ≤ G.T.k := by have := G.hjk; show G.n ≤ G.S.k; omega

lemma n_le_kT' : G.n ≤ G.T'.k := by have := G.hjk; show G.n ≤ G.S'.k; rw [G.hk]; omega

/-- **`upN` of a site of the level `n` lies on the lattice of the scale `n`.** -/
lemma inLat_upN (z : Site (nn (hS G.T) G.T.mT G.T.k G.n)) :
    InLat G.T.L G.n (upN (hS G.T) G.T.mT G.T.k G.n z) := by
  rw [upN_eq_upTo, ← RetainedUnit.ups_eq_upTo]
  exact RetainedUnit.inLat_ups G.T G.n_le_kT z

/-- **The grid map on `T^{(n)}`**: the site of `T'^{(n)}` at the image of `upN z`. -/
def τn (z : Site (nn (hS G.T) G.T.mT G.T.k G.n)) : Site (nn (hS G.T') G.T'.mT G.T'.k G.n) :=
  crd G.T' G.n (G.T'.ef (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n z)))

/-- The scale `n` divides the sides of both tori and `L^{m_M + n + 1}`. -/
lemma dvd_sides : G.T.L ^ G.n ∣ G.T.L ^ (G.T.mM + G.n + 1) ∧ G.T.L ^ G.n ∣ SequenceAverages.N0 G.T ∧
    G.T.L ^ G.n ∣ SequenceAverages.N0 G.T' := by
  refine ⟨pow_dvd_pow _ (by omega), ?_, ?_⟩
  · rw [SequenceAverages.N0_eq]
    exact Dvd.dvd.mul_left (pow_dvd_pow _ (by have := G.n_le_kT; omega)) _
  · rw [SequenceAverages.N0_eq]
    have hL : G.T'.L = G.T.L := by show G.S'.L = G.S.L; exact G.hL
    rw [hL]
    exact Dvd.dvd.mul_left (pow_dvd_pow _ (by have := G.n_le_kT'; omega)) _

/-- **`upN` of the image site is the image of `upN`.** -/
lemma upN_τn {z : Site (nn (hS G.T) G.T.mT G.T.k G.n)} (hz : upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X) :
    upN (hS G.T') G.T'.mT G.T'.k G.n (G.τn z) = G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n z) := by
  obtain ⟨h1, h2, h3⟩ := G.dvd_sides
  have hL : G.T'.L = G.T.L := by show G.S'.L = G.S.L; exact G.hL
  exact upN_crd G.T' G.n G.n_le_kT' _ (G.τ.inLat_map rfl h1 h2 h3 hL hz (G.inLat_upN z))

/-- **`τₙ` carries the offsets** of a site of `T^{(n)}` whose fine sites are in `X`, for offsets small compared with
the sides of the tori. -/
lemma τn_ofs {z : Site (nn (hS G.T) G.T.mT G.T.k G.n)} (v : Fin 4 → ℤ)
    (hz : upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X) (hzv : upN (hS G.T) G.T.mT G.T.k G.n (ofs z v) ∈ G.X)
    (hs : ∀ i, 2 * |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| < (SequenceAverages.N0 G.T : ℤ))
    (hs' : ∀ i, 2 * |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| < (SequenceAverages.N0 G.T' : ℤ)) :
    G.τn (ofs z v) = ofs (G.τn z) (v ∘ G.τ.σ.symm) := by
  have hhh : hS G.T' = hS G.T := G.hS_eq
  apply RetainedUnit.ups_injective' (hS G.T') G.T'.mT G.T'.k G.n G.n_le_kT'
  rw [RetainedUnit.ups_eq_upTo, RetainedUnit.ups_eq_upTo, ← upN_eq_upTo, ← upN_eq_upTo, G.upN_τn hzv,
    upN_ofs _ _ _ _ G.n_le_kT', G.upN_τn hz]
  have hzv' := hzv
  rw [upN_ofs _ _ _ _ G.n_le_kT] at hzv' ⊢
  rw [G.τ.map_ofs hz hzv' hs hs']
  congr 1
  funext i
  show (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v (G.τ.σ.symm i) = (((2 * hS G.T' + 1) ^ G.n : ℕ) : ℤ) * v (G.τ.σ.symm i)
  rw [hhh]

end WGrid

end GridMaps
end CoreLean
