module

public import CoreLean.DomainSum
public import CoreLean.NearDerivDecay
public import CoreLean.LatticeExpCount
public import CoreLean.RetainedUnitLatticeInverse
public import CoreLean.LocalUnitsCubeGeom

@[expose] public section

/-! # `prop:polarisation`(i): the geometry of the decay

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `prop:polarisation`(i): "Since `|b₋ − b'₋|_∞ ⩽ dist(X, b) + diam X +
dist(X, b') + 2a_j` and `diam X ⩽ Ma_j(2d_j(X) + 4)` by `eq:cube-count`, the larger of the two distances is at least
`½(|b₋ − b'₋|_∞ − Ma_j(2d_j(X) + 4) − 2a_j)` … The cubes `□` with `kMa_j ⩽ dist(□, b) < (k + 1)Ma_j` are at most
`(2k + 5)⁴`".

The distance of a domain `X` from the support of a field, in the unit `a_j`, is `supportDist` (the `ℓ^∞` distance of the
fine sites of `X` from the first ends of the bonds of the support). We use, in the place of the count of the cubes at a
given distance from `b`, the sum over the points `y ∈ T^{(j)}` of `e^{−c|y − p|_∞/a_j}`, which is at most
`(2/(1 − e^{−c/4}))⁴` uniformly in the torus (`lattice_exp_sum`, `sum_exp_dinf_le`), and we bound the distance of `X`
from below by that of a point `y ∈ X` minus the diameter of `X` (`supportDist_ge_point`), and the larger of the
distances from two bonds by the distance of the bonds (`supportDist_max_ge`); the diameter is
`|z − z'|_∞ ⩽ Ma_j(d_j(X) + 2)` (`dist_le_linearSize`).
* `lattice_exp_sum`, `supportDist_ge`, `dist_fine_bond`, `supportDist_ge_point`, `supportDist_add_ge`. -/

open Set

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages BlockFormDirichlet.LayerBump

/-- **`Σ_{y ∈ T^{(j)}}e^{−c|y − p|_∞/a_j} ⩽ (2/(1 − e^{−c/4}))⁴`** for `p ∈ T^{(j)}`. -/
theorem lattice_exp_sum (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) {p : Tor (ellT S.L S.mT)} (hp : p ∈ S.TL j) {c : ℝ}
    (hc : 0 < c) :
    ∑ y : Site (nn (hS S) S.mT S.k j), Real.exp (-(c * (dist (levelPoint S j y) p / sp S.L S.k j))) ≤
      (2 / (1 - Real.exp (-(c / 4)))) ^ 4 := by
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  have e : ∀ y : Site (nn (hS S) S.mT S.k j),
      Real.exp (-(c * (dist (levelPoint S j y) p / sp S.L S.k j))) =
        Real.exp (-(c * Blocks.dinf (crd S j p) y)) := fun y => by
    have hd : dist (levelPoint S j y) p = dist (levelPoint S j y) (levelPoint S j (crd S j p)) := by
      rw [levelPoint_crd S hj hp]
    rw [hd, RetainedUnit.dist_levelPoint S hj, Blocks.dinf_comm, mul_div_cancel_right₀ _ hsp.ne']
  rw [Finset.sum_congr rfl fun y _ => e y]
  exact Blocks.sum_exp_dinf_le (crd S j p) hc

/-- A lower bound of `supportDist`: every fine site of `X` is at least `r` from the first end of every bond of the
support, in the unit `L^j` of the fine lattice. -/
theorem supportDist_ge {V : Type*} [Zero V] (T : SeqDom) (X : Set (Tor (ellT T.L T.mT))) (j : ℕ) (u : LBond T → V)
    {r : ℝ} (hne : ∃ x : Site (SequenceAverages.N0 T), ∃ cb : LBond T, T.ef x ∈ X ∧ u cb ≠ 0)
    (h : ∀ (x : Site (SequenceAverages.N0 T)) (cb : LBond T), T.ef x ∈ X → u cb ≠ 0 →
      r ≤ (Blocks.dinf x (initialFine T cb) : ℝ) / (T.L : ℝ) ^ j) :
    r ≤ supportDist T X j u := by
  obtain ⟨x, cb, hx, hu⟩ := hne
  refine le_csInf ⟨_, ⟨(x, cb), ⟨hx, hu⟩, rfl⟩⟩ ?_
  rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
  exact h q.1 q.2 hq1 hq2

/-- The fine distance of a site from the first end of a bond, in the unit `a_j`. -/
theorem dist_fine_bond (T : SeqDom) (j : ℕ) (x : Site (SequenceAverages.N0 T)) (cb : LBond T) :
    (Blocks.dinf x (initialFine T cb) : ℝ) / (T.L : ℝ) ^ j = dist (T.ef x) cb.val.2.1 / sp T.L T.k j := by
  rw [← ef_initialFine T cb, WalkFamilies.dist_ef_le_dinf]
  unfold sp
  have hL : (T.L : ℝ) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast T.Lpos.ne')
  have he : eta T.L T.k ≠ 0 := (eta_pos (k := T.k) T.Lpos).ne'
  field_simp

/-- **The distance of `X` from a bond is at least that of a point `y ∈ X` minus the diameter of `X`.** -/
theorem supportDist_ge_point {V : Type*} [Zero V] (T : SeqDom) (X : Set (Tor (ellT T.L T.mT))) (j : ℕ)
    (u : LBond T → V) {D : ℝ} (hD : ∀ z ∈ X, ∀ z' ∈ X, dist z z' ≤ D) {y : Tor (ellT T.L T.mT)} (hy : y ∈ X)
    (hne : ∃ x : Site (SequenceAverages.N0 T), ∃ cb : LBond T, T.ef x ∈ X ∧ u cb ≠ 0)
    {cb₀ : LBond T} (hsupp : ∀ cb, u cb ≠ 0 → cb = cb₀) :
    (dist y cb₀.val.2.1 - D) / sp T.L T.k j ≤ supportDist T X j u := by
  refine supportDist_ge T X j u hne fun x cb hx hu => ?_
  rw [hsupp cb hu, dist_fine_bond]
  have hsp := Lattices.sp_pos (k := T.k) T.Lpos j
  refine div_le_div_of_nonneg_right ?_ hsp.le
  have := dist_triangle y (T.ef x) cb₀.val.2.1
  have := hD y hy _ hx
  linarith

/-- **The distances of `X` from two bonds add up to at least the distance of the bonds minus the diameter of `X`.** -/
theorem supportDist_add_ge {V : Type*} [Zero V] (T : SeqDom) (X : Set (Tor (ellT T.L T.mT))) (j : ℕ)
    (u u' : LBond T → V) {D : ℝ} (hD : ∀ z ∈ X, ∀ z' ∈ X, dist z z' ≤ D)
    (hne : ∃ x : Site (SequenceAverages.N0 T), ∃ cb : LBond T, T.ef x ∈ X ∧ u cb ≠ 0)
    (hne' : ∃ x : Site (SequenceAverages.N0 T), ∃ cb : LBond T, T.ef x ∈ X ∧ u' cb ≠ 0)
    {cb₀ cb₀' : LBond T} (hsupp : ∀ cb, u cb ≠ 0 → cb = cb₀) (hsupp' : ∀ cb, u' cb ≠ 0 → cb = cb₀') :
    (dist cb₀.val.2.1 cb₀'.val.2.1 - D) / sp T.L T.k j ≤ supportDist T X j u + supportDist T X j u' := by
  have hsp := Lattices.sp_pos (k := T.k) T.Lpos j
  -- for a fixed site `x'` of `X`, the bound holds with `dist(x', cb₀')` in the place of `supportDist u'`
  have h1 : ∀ (x' : Site (SequenceAverages.N0 T)), T.ef x' ∈ X →
      (dist cb₀.val.2.1 cb₀'.val.2.1 - D) / sp T.L T.k j - dist (T.ef x') cb₀'.val.2.1 / sp T.L T.k j ≤
        supportDist T X j u := fun x' hx' => by
    refine supportDist_ge T X j u hne fun x cb hx hu => ?_
    rw [hsupp cb hu, dist_fine_bond, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ hsp.le
    have := dist_triangle cb₀.val.2.1 (T.ef x) cb₀'.val.2.1
    have := dist_triangle (T.ef x) (T.ef x') cb₀'.val.2.1
    have := hD _ hx _ hx'
    have := dist_comm (T.ef x) cb₀.val.2.1
    linarith
  have h2 : (dist cb₀.val.2.1 cb₀'.val.2.1 - D) / sp T.L T.k j - supportDist T X j u ≤ supportDist T X j u' := by
    refine supportDist_ge T X j u' hne' fun x' cb hx' hu => ?_
    rw [hsupp' cb hu, dist_fine_bond]
    linarith [h1 x' hx']
  linarith

end RetainedSmallField
end CoreLean

end
