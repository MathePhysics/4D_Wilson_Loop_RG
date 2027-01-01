module

public import CoreLean.WilsonLoop.Core.EnlargeCount
public import CoreLean.WilsonLoop.Core.SiteNeighbourhood
public import CoreLean.WilsonLoop.Core.DivergenceForm

/-!
# The domain partition for tensor divergences

## Main statements

* `abs_div_sum_sub_div_sum_le` controls the change of a normalised finite family.
* `CubeGrid.sum_tensorPartition` and `CubeGrid.abs_tensorPartition_sub_le` give the two
  estimates for the first cutoff on the one-site neighbourhood of a union of cells.

## Implementation notes

Distances are in fine sites. The distance from a cube is the excess over its radius
of the distance from its centre. Only cells touching the cell of either endpoint count.

## References

Supplement `lem:tensor-divergence` (iii), "The domain".
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop

open Blocks

variable {ι V : Type*} [SeminormedAddCommGroup V] {s t : Finset ι} {M δ : ℝ}

/-- A bound for a sum with at most `M` contributing indices (Supplement
`lem:tensor-divergence`). The set covering the support may extend beyond the index set. -/
theorem norm_sum_le_of_support_subset {f : ι → V} (ht : (t.card : ℝ) ≤ M) (hd : 0 ≤ δ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ δ) (hz : ∀ i ∈ s, i ∉ t → f i = 0) :
    ‖∑ i ∈ s, f i‖ ≤ M * δ := by
  classical
  rw [← sum_subset
    (show s ∩ t ⊆ s from inter_subset_left)
    (fun i hi h ↦ hz i hi fun hit ↦ h (mem_inter.2 ⟨hi, hit⟩))]
  refine (norm_sum_le_of_le _ fun i hi ↦ hf i (mem_inter.1 hi).1).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card inter_subset_right)).trans ht) hd

/-- Normalising by a sum bounded below by `1/2` costs a factor of `2 (1 + M)` if
at most `M` weights change (Supplement `lem:tensor-divergence`). -/
theorem abs_div_sum_sub_div_sum_le {a b : ι → ℝ} {q : ι} (hq : q ∈ s)
    (ha : 1 / 2 ≤ ∑ i ∈ s, a i) (hb : 0 < ∑ i ∈ s, b i) (hb₀ : ∀ i ∈ s, 0 ≤ b i)
    (ht : (t.card : ℝ) ≤ M) (hd : 0 ≤ δ) (hf : ∀ i ∈ s, |a i - b i| ≤ δ)
    (hz : ∀ i ∈ s, i ∉ t → a i = b i) :
    |a q / (∑ i ∈ s, a i) - b q / (∑ i ∈ s, b i)| ≤ 2 * (1 + M) * δ := by
  have ht' := norm_sum_le_of_support_subset (f := fun i ↦ a i - b i) ht hd
    (fun i hi ↦ (Real.norm_eq_abs _).trans_le (hf i hi)) fun i hi hit ↦ sub_eq_zero.2 (hz i hi hit)
  rw [Real.norm_eq_abs, sum_sub_distrib] at ht'
  have hq' := (div_le_one hb).2 (single_le_sum hb₀ hq)
  have h₀ := div_nonneg (hb₀ q hq) hb.le
  have ha' : 0 < ∑ i ∈ s, a i := by linarith
  have e : (a q / (∑ i ∈ s, a i) - b q / (∑ i ∈ s, b i)) * (∑ i ∈ s, a i) =
      (a q - b q) - b q / (∑ i ∈ s, b i) * ((∑ i ∈ s, a i) - ∑ i ∈ s, b i) := by
    rw [sub_mul, div_mul_cancel₀ _ ha'.ne', mul_sub, div_mul_cancel₀ _ hb.ne']
    ring
  have h := abs_sub _ _ |>.trans (add_le_add (hf q hq)
    ((abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _)
      ((abs_of_nonneg h₀).trans_le hq')).trans ht')))
  rw [← e, abs_mul, abs_of_pos ha'] at h
  nlinarith [mul_le_mul_of_nonneg_left ha (abs_nonneg (a q / (∑ i ∈ s, a i) -
    b q / (∑ i ∈ s, b i)))]

namespace CubeGrid

variable {n : ℕ} [NeZero n] (d : CubeGrid n) (X : Finset (Site n))

/-- Distance from a cell in fine steps (Supplement `lem:tensor-divergence`). -/
def cellDist (q : d.Idx) (x : Site n) : ℕ :=
  dinf x (d.centre q) - (d.side - 1) / 2

/-- The two affine cutoffs in Supplement `lem:tensor-divergence`, before truncation
at one or normalisation. The heights are one and two respectively. -/
def tensorRamp (c : ℝ) (q : d.Idx) (x : Site n) : ℝ :=
  max (c - 3 * d.cellDist q x / d.side) 0

/-- The normalised weights of Supplement `lem:tensor-divergence`, extended by zero. -/
def tensorPartition (q : d.Idx) (x : Site n) : ℝ :=
  if x ∈ siteNbhd X 1 then d.tensorRamp 1 q x / ∑ r ∈ d.inner X, d.tensorRamp 1 r x else 0

/-- The second cutoff of Supplement `lem:tensor-divergence`. -/
def tensorCutoff (q : d.Idx) (x : Site n) : ℝ := min 1 (d.tensorRamp 2 q x)

variable {d X} {x y : Site n} {q : d.Idx}

/-- The cells within one side of a site are exactly those touching its cell
(Supplement `lem:tensor-divergence`). -/
theorem cellDist_le_side_iff :
    d.cellDist q x ≤ d.side ↔ q ∈ Cubes.enlarge {d.cubeOf x} := by
  rw [← Cubes.enlargeIter_one, Cubes.mem_enlargeIter]
  simp only [mem_singleton, exists_eq_left, near_cubeOf_iff_dinf_centre_le, mul_one, cellDist]
  omega

/-- At most twice `3⁴` cells contribute at two sites (Supplement `lem:tensor-divergence`). -/
theorem card_enlarge_pair_le (d : CubeGrid n) (x y : Site n) :
    ((Cubes.enlarge {d.cubeOf x} ∪ Cubes.enlarge {d.cubeOf y}).card : ℝ) ≤ 162 := by
  have h (z : Site n) : #(Cubes.enlarge {d.cubeOf z}) ≤ 81 := by
    simpa using Cubes.card_enlargeIter_le_two_mul_add_one 1 {d.cubeOf z}
  exact_mod_cast (card_union_le _ _).trans (add_le_add (h x) (h y))

/-- Every ramp has slope at most three in coarse units (Supplement `lem:tensor-divergence`). -/
theorem abs_tensorRamp_sub_le (c : ℝ) (q : d.Idx) (h : dinf x y ≤ 1) :
    |d.tensorRamp c q x - d.tensorRamp c q y| ≤ 3 / (d.side : ℝ) := by
  have h₁ := dinf_triangle x y (d.centre q)
  have h₂ := dinf_triangle y x (d.centre q)
  rw [dinf_comm y x] at h₂
  have ha : d.cellDist q x ≤ d.cellDist q y + 1 := by unfold cellDist; omega
  have hb : d.cellDist q y ≤ d.cellDist q x + 1 := by unfold cellDist; omega
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, ← sub_div, ← mul_sub, abs_div, abs_mul,
    Nat.abs_cast, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  refine div_le_div_of_nonneg_right (mul_le_of_le_one_right (by norm_num) ?_) (by positivity)
  exact abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 (by exact_mod_cast hb),
    sub_le_iff_le_add'.2 (by exact_mod_cast ha)⟩

private theorem half_le_sum (hX : d.IsUnion X) (hs : 6 ≤ d.side) (hx : x ∈ siteNbhd X 1) :
    1 / 2 ≤ ∑ q ∈ d.inner X, d.tensorRamp 1 q x := by
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx
  have hq : d.cubeOf y ∈ d.inner X := mem_unionSites.1 (by rwa [hX.unionSites_inner])
  have h₁ := mem_siteBox.1 (d.mem_sites_cubeOf y)
  have h₂ := dinf_triangle x y (d.centre (d.cubeOf y))
  have h₃ : d.cellDist (d.cubeOf y) x ≤ 1 := by unfold cellDist; omega
  refine le_trans ?_ (single_le_sum (f := fun q ↦ d.tensorRamp 1 q x)
    (fun _ _ ↦ le_max_right _ _) hq)
  have h₄ : (6 : ℝ) ≤ d.side := by exact_mod_cast hs
  have h₅ : (d.cellDist (d.cubeOf y) x : ℝ) ≤ 1 := by exact_mod_cast h₃
  refine le_max_of_le_left (le_sub_comm.2 ((div_le_iff₀ (by linarith : 0 < (d.side : ℝ))).2 ?_))
  linarith

/-- The weights sum to one even on the outer layer (Supplement `lem:tensor-divergence`). -/
theorem sum_tensorPartition (hX : d.IsUnion X) (hs : 6 ≤ d.side) (hx : x ∈ siteNbhd X 1) :
    ∑ q ∈ d.inner X, d.tensorPartition X q x = 1 := by
  simp only [tensorPartition, ite_eq_left hx, ← sum_div]
  exact div_self (by linarith [half_le_sum hX hs hx])

/-- Each weight is bounded globally (Supplement `lem:tensor-divergence`). -/
theorem norm_tensorPartition_le (hq : q ∈ d.inner X) (x : Site n) :
    ‖d.tensorPartition X q x‖ ≤ 1 := by
  unfold tensorPartition
  split
  · have hn (i) : 0 ≤ d.tensorRamp 1 i x := le_max_right _ _
    have hs := single_le_sum (f := fun i ↦ d.tensorRamp 1 i x) (fun i _ ↦ hn i) hq
    rcases (hn q).trans hs |>.eq_or_lt with h | h
    · simp [← h]
    rw [Real.norm_of_nonneg (div_nonneg (hn q) h.le)]
    exact (div_le_one h).2 hs
  · simp

/-- The second cutoff preserves the weighted tensor (Supplement `lem:tensor-divergence`). -/
theorem tensorCutoff_eq_one (h : d.tensorPartition X q x ≠ 0) : d.tensorCutoff q x = 1 := by
  have hr : 0 < d.tensorRamp 1 q x := lt_of_le_of_ne (le_max_right _ _) fun e ↦
    h (by simp [tensorPartition, ← e])
  rw [tensorRamp, lt_max_iff] at hr
  exact min_eq_left (le_max_of_le_left (by rcases hr with h | h <;> linarith))

omit [NeZero n] in
/-- A site within one side of a cell lies within three halves of the side of its centre (Supplement
`lem:tensor-divergence`). -/
theorem two_mul_dinf_centre_le_of_cellDist_le (h : d.cellDist q x ≤ d.side) :
    2 * dinf x (d.centre q) ≤ 3 * d.side := by
  unfold cellDist at h
  omega

/-- The weight of a cell vanishes beyond a third of the side, that is beyond five sixths of the side
from its centre (Supplement `lem:tensor-divergence`). -/
theorem six_mul_dinf_centre_le_of_tensorPartition_ne_zero (h : d.tensorPartition X q x ≠ 0) :
    6 * dinf x (d.centre q) ≤ 5 * d.side := by
  have hq : 3 * d.cellDist q x < d.side := by
    by_contra! hq
    have hs : 0 < (d.side : ℝ) := by exact_mod_cast d.side_pos
    have hr : d.tensorRamp 1 q x = 0 :=
      max_eq_right (sub_nonpos.2 ((one_le_div hs).2 (by exact_mod_cast hq)))
    exact h (by simp [tensorPartition, hr])
  unfold cellDist at hq
  omega

omit [NeZero n] in
/-- The cutoff vanishes beyond two thirds of the side (Supplement `lem:tensor-divergence`). -/
theorem tensorCutoff_eq_zero (h : 2 * d.side ≤ 3 * d.cellDist q x) :
    d.tensorCutoff q x = 0 := by
  have hs : 0 < (d.side : ℝ) := by exact_mod_cast d.side_pos
  have h' : 2 ≤ 3 * (d.cellDist q x : ℝ) / d.side :=
    (le_div_iff₀ hs).2 (by exact_mod_cast h)
  rw [tensorCutoff, tensorRamp, max_eq_right (sub_nonpos.2 h'), min_eq_right zero_le_one]

/-- The first cutoff has bounded differences locally on the domain
(Supplement `lem:tensor-divergence`). -/
theorem abs_tensorPartition_sub_le (hX : d.IsUnion X) (hs : 6 ≤ d.side)
    (hq : q ∈ d.inner X) (hx : x ∈ siteNbhd X 1) (hy : y ∈ siteNbhd X 1) (h : dinf x y ≤ 1) :
    |d.tensorPartition X q x - d.tensorPartition X q y| ≤ 2 ^ 10 / (d.side : ℝ) := by
  have h₁ := half_le_sum hX hs hx
  have h₂ := half_le_sum hX hs hy
  simp only [tensorPartition, ite_eq_left hx, ite_eq_left hy]
  refine (abs_div_sum_sub_div_sum_le (b := fun i ↦ d.tensorRamp 1 i y)
    hq h₁ (by linarith only [h₂])
    (fun _ _ ↦ le_max_right _ _) (card_enlarge_pair_le d x y)
    (by positivity) (fun i _ ↦ abs_tensorRamp_sub_le 1 i h) ?_).trans ?_
  · intro r _ hr
    have hz (z : Site n) (h : r ∉ Cubes.enlarge {d.cubeOf z}) : d.tensorRamp 1 r z = 0 := by
      have hd : d.side < d.cellDist r z := lt_of_not_ge (mt cellDist_le_side_iff.mp h)
      refine max_eq_right (sub_nonpos.2 ((le_div_iff₀ ?_).2 ?_))
      · exact_mod_cast d.side_pos
      · rw [one_mul]
        exact_mod_cast (show d.side ≤ 3 * d.cellDist r z by omega)
    rw [hz x (fun h ↦ hr (mem_union_left _ h)), hz y (fun h ↦ hr (mem_union_right _ h))]
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

end CubeGrid

open scoped Matrix.Norms.L2Operator

variable {n N : ℕ} [NeZero n] {d : CubeGrid n} {X : Finset (Site n)} {γ β : ℝ}

/-- The sum of local Hölder bounds costs at most twice the overlap, counted at
the two endpoints. Every summand is tested on the same box hull in the domain
(Supplement `lem:tensor-divergence`, Core `eq:local-divergence-size`). -/
theorem HolderBoundOn.sum_of_cell_support {U : Config N n} {s : ℕ}
    {cell : ι → Set (Fin 4 → ℤ)} {f : d.Idx → ι → Form0 N n}
    (hg : 0 ≤ γ) (hf : ∀ q ∈ d.inner X, HolderBoundOn U X X s cell (f q) (γ / 162) β)
    (hz : ∀ q ∈ d.inner X, ∀ x ∈ X, q ∉ Cubes.enlarge {d.cubeOf x} → ∀ i, f q i x = 0) :
    HolderBoundOn U X X s cell (fun i x ↦ ∑ q ∈ d.inner X, f q i x) γ β := by
  intro i x y l hx hy hl hxy hs hb
  rw [Ad_sum, ← sum_sub_distrib]
  refine (norm_sum_le_of_support_subset (d.card_enlarge_pair_le x y) ?_
    (fun q hq ↦ hf q hq i x y l hx hy hl hxy hs hb) ?_).trans_eq (by ring)
  · positivity
  · intro q hq h
    rw [hz q hq x hx (fun h' ↦ h (mem_union_left _ h')) i,
      hz q hq y hy (fun h' ↦ h (mem_union_right _ h')) i]
    simp [Ad]

/-- Sum the pointwise bounds of a family supported on touching cells, in the
physical units of Core `eq:local-divergence-size` (Supplement `lem:tensor-divergence`). -/
theorem CubeGrid.mul_norm_sum_le_of_cell_support {a : ℝ} {f : d.Idx → V} (x : Site n)
    (ha : 0 < a) (hg : 0 ≤ γ)
    (hf : ∀ q ∈ d.inner X, a * ‖f q‖ ≤ γ / 162)
    (hz : ∀ q ∈ d.inner X, q ∉ Cubes.enlarge {d.cubeOf x} → f q = 0) :
    a * ‖∑ q ∈ d.inner X, f q‖ ≤ γ := by
  rw [mul_comm, ← le_div_iff₀ ha]
  refine (norm_sum_le_of_support_subset (d.card_enlarge_pair_le x x) (by positivity)
    (fun q hq ↦ (le_div_iff₀' ha).2 (hf q hq)) ?_).trans_eq (by ring)
  exact fun q hq h ↦ hz q hq fun h' ↦ h (mem_union_left _ h')

/-- The cutoff and hence both shifted forms vanish throughout a difference stencil
based outside the neighbouring cells (Supplement `lem:tensor-divergence`). -/
theorem CubeGrid.tensorCutoff_eq_zero_of_notMem {q : d.Idx} {x y : Site n}
    (hq : q ∉ Cubes.enlarge {d.cubeOf x}) (hy : dinf y x ≤ 1) : d.tensorCutoff q y = 0 := by
  have h := mt cellDist_le_side_iff.mp hq
  have := dinf_triangle x y (d.centre q)
  rw [dinf_comm y x] at hy
  apply tensorCutoff_eq_zero
  unfold cellDist at *
  omega

end CoreLean.WilsonLoop
