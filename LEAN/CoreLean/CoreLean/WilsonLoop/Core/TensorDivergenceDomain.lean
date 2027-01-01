module

public import CoreLean.WilsonLoop.Core.ArcIndex
public import CoreLean.WilsonLoop.Core.HessianStencil
public import CoreLean.WilsonLoop.Core.MeanTransportNearOne
public import CoreLean.WilsonLoop.Core.PairSpaceGauge
public import CoreLean.WilsonLoop.Core.TensorDivergence
public import CoreLean.WilsonLoop.Lattice.GaugeTransform
public import CoreLean.WilsonLoop.Lattice.SpacingHomogeneity

/-!
# Divergences of small tensors on a domain

## Main definitions

`TensorDivergence.CoverForms` records the equation on the cover, its support and bounds.
The componentwise additive monoid on `SecondEntryForms` lets us sum the descended forms.

## Main statements

* `TensorDivergence.exists_coverForms_of_tensorFrame` solves the equation in the frame of a cell.
* `TensorDivergence.exists_cellForms_of_tensorFrame` descends to the torus in physical units.
* `TensorDivergence.exists_forms_of_tensorFrames` sums the triples of some of the cells.
* `exists_forms_of_tensorDivergence` sums the triples of all cells, bounding the remainder
  at all first ends.

## Implementation notes

The centred lift respects every bond tested in the patch. The cutoff vanishes before the
lift can jump. For short pairs with one nonzero endpoint the entire path stays in the patch.

## References

Supplement `lem:tensor-divergence` (iii), `eq:tensor-form`, Core `eq:local-divergence-size`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator Pointwise

noncomputable section

namespace CoreLean.WilsonLoop

open LatticePaths CubeGrid Blocks Transports

local notation "Λ" => (Fin 4 → ℤ)

variable {B η α β : ℝ} {N n : ℕ} {ι : Type*}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Sums

/-- The adjoint difference commutes with summation (Supplement `lem:tensor-divergence`). -/
theorem Ds2_sum (a : ℂ) (U : Config N n) (s : Finset ι) (K : ι → Form2 N n) :
    Ds2 a U (∑ i ∈ s, K i) = ∑ i ∈ s, Ds2 a U (K i) :=
  map_sum (AddMonoidHom.mk' (Ds2 a U) (Ds2_add a U)) _ _

/-- The forward difference commutes with summation (Supplement `lem:tensor-divergence`). -/
theorem D0_sum (a : ℂ) (U : Config N n) (s : Finset ι) (ψ : ι → Form0 N n) :
    D0 a U (∑ i ∈ s, ψ i) = ∑ i ∈ s, D0 a U (ψ i) :=
  map_sum (AddMonoidHom.mk' (D0 a U) (D0_add a U)) _ _

namespace SecondEntryForms

instance : AddCommMonoid (SecondEntryForms N n) where
  add_assoc _ _ _ := by ext1 <;> simp [add_assoc]
  zero_add _ := by ext1 <;> simp
  add_zero _ := by ext1 <;> simp
  add_comm _ _ := by ext1 <;> simp [add_comm]
  nsmul := nsmulRec

variable (s : Finset ι) (F : ι → SecondEntryForms N n)

@[simp] theorem sum_K : (∑ i ∈ s, F i).K = ∑ i ∈ s, (F i).K :=
  map_sum (AddMonoidHom.mk' K add_K) _ _

@[simp] theorem sum_ψ : (∑ i ∈ s, F i).ψ = ∑ i ∈ s, (F i).ψ :=
  map_sum (AddMonoidHom.mk' ψ add_ψ) _ _

@[simp] theorem sum_p : (∑ i ∈ s, F i).p = ∑ i ∈ s, (F i).p :=
  map_sum (AddMonoidHom.mk' p add_p) _ _

end SecondEntryForms

end Sums

variable [NeZero n] {d : CubeGrid n} {X : Finset (Site n)} {q : d.Idx}

namespace SecondEntryForms

/-- Addition of the equations in Supplement `lem:tensor-divergence` on all bonds
starting in `X`, including bonds leaving `X`. -/
theorem IsFormFrom.sum {s : Finset ι} {a : ℂ} {V : Config N n}
    {g : ι → Form1 N n} {F : ι → SecondEntryForms N n} {S : Submodule ℝ Mat}
    (h : ∀ i ∈ s, (F i).IsFormFrom S a V X (g i)) :
    (∑ i ∈ s, F i).IsFormFrom S a V X (∑ i ∈ s, g i) := by
  refine {
    K_mem := fun x hx μ ν ↦ ?_
    K_antisymm := fun x hx μ ν ↦ ?_
    ψ_mem := fun x hx ↦ ?_
    p_mem := fun x hx μ ↦ ?_
    eq := fun x hx μ ↦ ?_ }
  · simp only [sum_K, Finset.sum_apply]
    exact S.sum_mem fun i hi ↦ (h i hi).K_mem x hx μ ν
  · simp only [sum_K, Finset.sum_apply, ← sum_neg_distrib]
    exact sum_congr rfl fun i hi ↦ (h i hi).K_antisymm x hx μ ν
  · simp only [sum_ψ, Finset.sum_apply]
    exact S.sum_mem fun i hi ↦ (h i hi).ψ_mem x hx
  · simp only [sum_p, Finset.sum_apply]
    exact S.sum_mem fun i hi ↦ (h i hi).p_mem x hx μ
  · simp only [sum_K, sum_ψ, sum_p, Ds2_sum, D0_sum, Finset.sum_apply, ← sum_add_distrib]
    exact sum_congr rfl fun i hi ↦ (h i hi).eq x hx μ

/-- Gauge covariance at all first ends (Core `lem:covariance`, Supplement
`lem:tensor-divergence`), for any invariant value space. -/
theorem IsFormFrom.gauge {a : ℂ} {V : Config N n} {F : SecondEntryForms N n}
    {g : Form1 N n} {E : Set Mat} (h : F.IsFormFrom E a V X g) (u : Site n → Matˣ)
    (hu : ∀ x ∈ siteNbhd X 1, ∀ Z ∈ E, Ad (u x) Z ∈ E) :
    (F.gauge u).IsFormFrom E a (V.gauge u) X (AdF1 u g) where
  K_mem x hx μ ν := hu x hx _ (h.K_mem x hx μ ν)
  K_antisymm x hx μ ν := by simp [AdF2, h.K_antisymm x hx μ ν, Ad_neg]
  ψ_mem x hx := hu x hx _ (h.ψ_mem x hx)
  p_mem x hx μ := hu x (subset_siteNbhd _ _ hx) _ (h.p_mem x hx μ)
  eq x hx μ := by
    rw [gauge_K, gauge_ψ, gauge_p, Ds2_gauge, D0_gauge]
    simp only [AdF1, h.eq x hx μ, Ad_add]

/-- The second cutoff vanishes on the entire stencil beyond the neighbouring cells
(Supplement `lem:tensor-divergence`). -/
private theorem stencil_eq_zero_of_notMem_enlarge {F : SecondEntryForms N n}
    (hz : ∀ y ∈ siteNbhd X 1, d.tensorCutoff q y = 0 → F.ψ y = 0 ∧ ∀ i μ, F.K i μ y = 0)
    {x : Site n} (hx : x ∈ X) (hq : q ∉ Cubes.enlarge {d.cubeOf x}) (a : ℂ) (V : Config N n) :
    F.ψ x = 0 ∧ (∀ i μ, F.K i μ x = 0) ∧ d.tensorPartition X q x = 0 ∧
      ∀ μ, Ds2 a V F.K μ x + D0 a V F.ψ μ x = 0 := by
  have h {y} (hy : dinf y x ≤ 1) := hz y (mem_siteNbhd.2 ⟨x, hx, hy⟩)
    (tensorCutoff_eq_zero_of_notMem hq hy)
  obtain ⟨hψ, hK⟩ := h (by simp : dinf x x ≤ 1)
  have hc : d.tensorPartition X q x = 0 := by
    by_contra hn
    have := tensorCutoff_eq_zero_of_notMem hq (by simp : dinf x x ≤ 1)
    rw [tensorCutoff_eq_one hn] at this
    exact one_ne_zero this
  have hb (i) := (h (dinf_sub_unit x i)).2 i
  refine ⟨hψ, hK, hc, fun μ ↦ ?_⟩
  simp [Ds2, D0, Dbw, Dfw, hψ, hK, hb, (h (dinf_add_unit x μ)).1, Ad]

/-- Outside the neighbouring cells the equation forces the remainder to vanish.
No claim on its support at the boundary of the cutoff is needed
(Supplement `lem:tensor-divergence`). -/
theorem IsFormFrom.eq_zero_of_notMem_enlarge {a : ℂ} {V : Config N n} {E : Set Mat} {g : Form1 N n}
    {F : SecondEntryForms N n}
    (hf : F.IsFormFrom E a V X (fun μ y ↦ d.tensorPartition X q y • g μ y))
    (hz : ∀ y ∈ siteNbhd X 1, d.tensorCutoff q y = 0 → F.ψ y = 0 ∧ ∀ i μ, F.K i μ y = 0)
    {x : Site n} (hx : x ∈ X) (hq : q ∉ Cubes.enlarge {d.cubeOf x}) :
    F.ψ x = 0 ∧ (∀ i μ, F.K i μ x = 0) ∧ ∀ μ, F.p μ x = 0 := by
  obtain ⟨hψ, hK, hc, he⟩ := stencil_eq_zero_of_notMem_enlarge hz hx hq a V
  exact ⟨hψ, hK, fun μ ↦ by simpa [hc, he] using (hf.eq x hx μ).symm⟩

/-- Sum the five estimates of Core `eq:local-divergence-size` and the remainder
bound at every first end (Supplement `lem:tensor-divergence`). -/
theorem IsOfSizeOn.sum_of_cell_support {S : Scales} {j : ℕ} {γ : ℝ} {d : CubeGrid S.size}
    {X : Finset (Site S.size)} {V : Config N S.size} {F : d.Idx → SecondEntryForms N S.size}
    (hγ : 0 ≤ γ) (hsize : ∀ q ∈ d.inner X, (F q).IsOfSizeOn V X X j β (γ / 162))
    (hp : ∀ q ∈ d.inner X, ∀ x ∈ X, ∀ μ, S.spacing j ^ 3 * ‖(F q).p μ x‖ ≤ γ / 162)
    (hzero : ∀ q ∈ d.inner X, ∀ x ∈ X, q ∉ Cubes.enlarge {d.cubeOf x} →
      (F q).ψ x = 0 ∧ (∀ i μ, (F q).K i μ x = 0) ∧ ∀ μ, (F q).p μ x = 0) :
    (∑ q ∈ d.inner X, F q).IsOfSizeOn V X X j β γ ∧
      ∀ x ∈ X, ∀ μ, S.spacing j ^ 3 * ‖(∑ q ∈ d.inner X, F q).p μ x‖ ≤ γ := by
  have ha := S.spacing_pos j
  have hγ' : 0 ≤ γ / S.spacing j ^ 2 := by positivity
  have hA (x) (hx : x ∈ X) (μ) : S.spacing j ^ 3 * ‖(∑ q ∈ d.inner X, F q).p μ x‖ ≤ γ := by
    rw [sum_p, Finset.sum_apply, Finset.sum_apply]
    exact mul_norm_sum_le_of_cell_support (d := d) (X := X) x (by positivity) hγ
      (fun q hq ↦ hp q hq x hx μ) (fun q hq h ↦ (hzero q hq x hx h).2.2 μ)
  refine ⟨{
    K_le := ?_
    ψ_le := ?_
    p_le := fun b _ hx ↦ hA b.2 hx b.1
    K_holder := ?_
    ψ_holder := ?_ }, hA⟩
  · intro x hx μ ν h
    simp only [sum_K, Finset.sum_apply]
    exact mul_norm_sum_le_of_cell_support (d := d) (X := X) x (by positivity) hγ
      (fun q hq ↦ (hsize q hq).K_le x hx μ ν h) (fun q hq h ↦ (hzero q hq x hx h).2.1 μ ν)
  · have h := HolderBoundOn.sum_of_cell_support (d := d) (X := X)
      (f := fun q (i : Fin 4 × Fin 4) ↦ (F q).K i.1 i.2) hγ'
      (fun q hq ↦ by rw [div_right_comm]; exact (hsize q hq).K_holder)
      (fun q hq x hx h i ↦ (hzero q hq x hx h).2.1 i.1 i.2)
    simpa only [HolderBoundOn, sum_K, Finset.sum_apply] using h
  · intro x hx h
    simp only [sum_ψ, Finset.sum_apply]
    exact mul_norm_sum_le_of_cell_support (d := d) (X := X) x (by positivity) hγ
      (fun q hq ↦ (hsize q hq).ψ_le x hx h) (fun q hq h ↦ (hzero q hq x hx h).1)
  · have h := HolderBoundOn.sum_of_cell_support (d := d) (X := X)
      (f := fun q (_ : Unit) ↦ (F q).ψ) hγ'
      (fun q hq ↦ by rw [div_right_comm]; exact (hsize q hq).ψ_holder)
      (fun q hq x hx h _ ↦ (hzero q hq x hx h).1)
    simpa only [HolderBoundOn, sum_ψ, Finset.sum_apply] using h

end SecondEntryForms

/-- The centred lift is isometric on cubes of diameter less than half the period
(Supplement `lem:tensor-divergence`, Core `eq:holder`). -/
theorem l1_sub_liftNear {x y c : Site n} (h : 2 * (dinf x c + dinf y c) < n) :
    l1 (liftNear c y - liftNear c x) = d1 x y := by
  rw [l1, d1, Nat.cast_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Pi.sub_apply, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, cd_sub_comm]
  have e : ((liftNear c y i - liftNear c x i : ℤ) : ZMod n) = y i - x i := by
    simp only [liftNear, Int.cast_sub, Int.cast_add, ZMod.coe_valMinAbs]
    ring
  rw [← e, cd_intCast_eq]
  have hx := (abs_liftNear_sub c x i).trans_le (Int.ofNat_le.mpr (cd_le_dinf x c i))
  have hy := (abs_liftNear_sub c y i).trans_le (Int.ofNat_le.mpr (cd_le_dinf y c i))
  rw [Int.abs_eq_natAbs] at hx hy
  omega

/-- The spacing and the torus period in fine units (Core `def:lattices`). -/
theorem Scales.six_mul_pow_le_size (S : Scales) {j : ℕ} (hj : j ≤ S.k) :
    6 * S.L ^ j ≤ S.size := by
  rw [Scales.size, show 6 = 2 * 3 by rfl, mul_assoc]
  apply Nat.mul_le_mul_left
  refine le_trans (Nat.mul_le_mul_right _ S.three_le_L) ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right S.L_pos (by have := S.one_le_mT; omega)

namespace TensorDivergence

/-- The patch keeps only cells inside the domain (Supplement `lem:tensor-divergence`). -/
theorem tensorPatch_subset : d.tensorPatch X q ⊆ X :=
  (unionSites_mono inter_subset_left).trans (unionSites_inner_subset X)

/-- A site of the domain at most a cell side from `q` belongs to its patch
(Supplement `lem:tensor-divergence`). -/
theorem mem_tensorPatch_iff (hX : d.IsUnion X) {x : Site n} (hx : x ∈ X) :
    x ∈ d.tensorPatch X q ↔ d.cellDist q x ≤ d.side := by
  have h : d.cubeOf x ∈ d.inner X := mem_unionSites.1 (by rwa [hX.unionSites_inner])
  rw [tensorPatch, mem_unionSites, mem_inter, and_iff_right h, ← Cubes.enlargeIter_one,
    Cubes.mem_enlargeIter]
  simp only [mem_singleton, exists_eq_left]
  rw [show Cubes.Near 1 q (d.cubeOf x) ↔ Cubes.Near 1 (d.cubeOf x) q from
    ⟨Cubes.Near.symm, Cubes.Near.symm⟩, near_cubeOf_iff_dinf_centre_le, cellDist]
  omega

/-- The sites next to the patch of a cell lie within seven quarters of the side of its centre
(Supplement `lem:tensor-divergence`). -/
theorem four_mul_dinf_centre_le_of_mem_siteNbhd_tensorPatch (hs : 2 ≤ d.side) {x : Site n}
    (hx : x ∈ siteNbhd (d.tensorPatch univ q) 1) : 4 * dinf x (d.centre q) ≤ 7 * d.side := by
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx
  have hy' := (mem_tensorPatch_iff isUnion_univ (mem_univ y)).1 hy
  have hd := dinf_triangle x y (d.centre q)
  unfold cellDist at hy'
  omega

/-- Pull the two domain cutoffs to the cover. The backward difference is read
only above the patch (Supplement `lem:tensor-divergence`). -/
def domainCutoffs (hX : d.IsUnion X) (hs : 6 ≤ d.side) (hq : q ∈ d.inner X) :
    CutoffPair (d.side : ℝ)⁻¹ {z | ofs 0 z ∈ d.tensorPatch X q} where
  χ z := d.tensorPartition X q (ofs 0 z)
  θ z := d.tensorCutoff q (ofs 0 z)
  κ := 2 ^ 10
  κ₁ := 3
  κ_nonneg := by positivity
  κ₁_nonneg := by norm_num
  norm_χ_le z := norm_tensorPartition_le hq _
  norm_dbw_le z hz i := by
    have hx : ofs 0 z ∈ X := tensorPatch_subset hz
    have hy := dinf_sub_unit (ofs 0 z : Site n) i
    rw [dbw, ofs_sub_e4, inv_inv, norm_smul, Real.norm_natCast, Real.norm_eq_abs]
    exact (le_div_iff₀' (by exact_mod_cast d.side_pos : 0 < (d.side : ℝ))).1
      (abs_tensorPartition_sub_le hX hs hq (mem_siteNbhd.2 ⟨_, hx, hy⟩)
        (subset_siteNbhd _ 1 hx) hy)
  norm_θ_le z := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_min (by norm_num) (le_max_of_le_right (by norm_num)), min_le_left _ _⟩
  θ_eq_one _ := tensorCutoff_eq_one
  norm_dfw_le i z := by
    rw [dfw, ofs_add_single_one, inv_inv, norm_smul, Real.norm_natCast, Real.norm_eq_abs]
    refine (le_div_iff₀' (by exact_mod_cast d.side_pos : 0 < (d.side : ℝ))).1 ?_
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le
      (by rw [sub_self, abs_zero]; positivity) (abs_tensorRamp_sub_le 2 q (dinf_add_unit _ i)))

/-- The sum can afford a factor six for pairs of separation at least a third
of a side, using the supremum at both ends (Supplement `lem:tensor-divergence`). -/
theorem six_mul_tensorDivConst_le {S : Scales} {j : ℕ} {hj : j ≤ S.k}
    {X : Finset (Site S.size)} {q : (S.cells j hj).Idx}
    (hX : (S.cells j hj).IsUnion X) (hs : 6 ≤ (S.cells j hj).side)
    (hq : q ∈ (S.cells j hj).inner X)
    (hβ : 0 < β) (hβ' : β < 1) (hα : 0 ≤ α) (hB : 0 ≤ B) (hη : 0 ≤ η) :
    6 * tensorDivConst (domainCutoffs hX hs hq) α β B η ≤
      tensorDivergenceSize S j β α B η / 162 := by
  have hc := LocalLaplacian.CS_pos hβ hβ'
  simp only [tensorDivConst, domainCutoffs, tensorDivergenceSize, S.spacing_div_spacing,
    Nat.cast_zero, zero_sub, zpow_neg, zpow_natCast, Scales.cells_side, Nat.cast_pow]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
  simp only [div_eq_mul_inv, mul_right_comm _ _ (162 : ℝ)⁻¹]
  gcongr ?_ * _ * _ * _
  linarith

/-- A short path from the support of the second cutoff remains in the patch
if it lies in the domain (Supplement `lem:tensor-divergence`). -/
theorem mem_tensorPatch_of_tensorCutoff_ne_zero (hX : d.IsUnion X) {x y : Site n}
    (hx : d.tensorCutoff q x ≠ 0) (hy : y ∈ X) (hl : 3 * dinf x y ≤ d.side) :
    y ∈ d.tensorPatch X q := by
  have h := mt tensorCutoff_eq_zero hx
  apply (mem_tensorPatch_iff hX hy).2
  have := dinf_triangle y x (d.centre q)
  rw [dinf_comm y x] at this
  unfold cellDist at *
  omega

/-- On paths inside the patch the cover estimate applies with the transported bonds
in either orientation (Supplement `lem:tensor-divergence`). -/
private theorem cellBound_liftNear {G : GaugeGroup N} {U : Config N n}
    {x y : Site n} {γ : List (Bond n)} {D : ℝ} {f : Λ → Mat}
    (hn : 6 * d.side ≤ n) (hX : d.IsUnion X)
    (hU : ∀ b ∈ bondsIn X, U b.1 b.2 ∈ G.carrier)
    (hu : ∀ b ∈ bondsIn (d.tensorPatch X q), ‖(U b.1 b.2 : Mat) - 1‖ ≤ α * (d.side : ℝ)⁻¹)
    (hf : CellBound (d.side : ℝ)⁻¹ β α D f)
    (hx : x ∈ d.tensorPatch X q) (hy : y ∈ d.tensorPatch X q)
    (hγ : IsShortest x y γ) (hd : d1 x y ≤ d.side)
    (hp : ∀ b ∈ γ, b.site ∈ d.tensorPatch X q ∧ b.plus ∈ d.tensorPatch X q) :
    ‖Ad (U.hol γ) (f (liftNear (d.centre q) y)) - f (liftNear (d.centre q) x)‖ ≤
      D * ((d1 x y : ℝ) / d.side) ^ β := by
  have hx' := (mem_tensorPatch_iff hX (tensorPatch_subset hx)).1 hx
  have hy' := (mem_tensorPatch_iff hX (tensorPatch_subset hy)).1 hy
  have hl := l1_sub_liftNear (x := x) (y := y) (c := d.centre q) (by
    have := d.side_pos
    unfold cellDist at hx' hy'
    omega)
  have hpos : 0 < (d.side : ℝ) := by exact_mod_cast d.side_pos
  have h := hf.2 (liftNear (d.centre q) x) _ (by
    rw [hl, inv_mul_eq_div]
    exact (div_le_one hpos).2 (by exact_mod_cast hd)) (γ.map U.val)
    (by rw [hl, List.length_map, hγ.2.2])
  rw [hl, inv_mul_eq_div, add_sub_cancel] at h
  apply h
  intro W hW
  obtain ⟨⟨w, i, s⟩, hb, rfl⟩ := List.mem_map.mp hW
  obtain ⟨hs, he⟩ := hp _ hb
  have step {z : Site n} (hz : z ∈ d.tensorPatch X q)
      (hz' : z + unit n i ∈ d.tensorPatch X q) :
      IsU (U i z) ∧ ‖(U i z : Mat) - 1‖ ≤ α * (d.side : ℝ)⁻¹ :=
    ⟨G.unitary _ (hU (i, z) (mem_bondsIn.2 ⟨tensorPatch_subset hz, tensorPatch_subset hz'⟩)),
      hu (i, z) (mem_bondsIn.2 ⟨hz, hz'⟩)⟩
  cases s
  · have hv := step (z := w - unit n i) he (by rw [sub_add_cancel]; exact hs)
    exact ⟨hv.1.inv, (norm_inv_sub_one' hv.1).trans_le hv.2⟩
  · exact step hs he

/-- Transported Hölder bound after descent and rescaling by `a⁻²`. In Supplement
`lem:tensor-divergence` the cell is either a site or a plaquette. -/
theorem holderBoundOn_liftNear {G : GaugeGroup N} {U : Config N n}
    {a D : ℝ} {cell : ι → Set Λ} {f : ι → Λ → Mat}
    (hn : 6 * d.side ≤ n) (hX : d.IsUnion X) (ha : 0 < a) (hβ : β ≤ 1)
    (hU : ∀ b ∈ bondsIn X, U b.1 b.2 ∈ G.carrier)
    (hu : ∀ b ∈ bondsIn (d.tensorPatch X q), ‖(U b.1 b.2 : Mat) - 1‖ ≤ α * (d.side : ℝ)⁻¹)
    (hc : ∀ i, 0 ∈ cell i)
    (hf : ∀ i, CellBound (d.side : ℝ)⁻¹ β α D (f i))
    (hz : ∀ i z, d.tensorCutoff q (ofs 0 z) = 0 → f i z = 0) :
    HolderBoundOn U X X d.side cell (fun i x ↦ (a ^ 2)⁻¹ • f i (liftNear (d.centre q) x))
      (6 * D / a ^ 2) β := by
  intro i x y γ hx hy hγ h0 hd hbox
  have hD := (norm_nonneg _).trans ((hf i).1 0)
  have hp := hγ.mem_of_forall_boxHull (by omega) (Or.inl (hc i))
    (Or.inr ⟨0, hc i, by simp⟩) hbox
  rw [InteriorSchauder.Ad_real_smul, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by positivity), ← mul_div_right_comm, div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases hfar : d.side ≤ 3 * d1 x y
  · have hhol := Config.hol_mem_subgroup (S := (· ∈ X))
      (fun σ w hw hw' ↦ hU (σ, w) (mem_bondsIn.2 ⟨hw, hw'⟩)) hp
    refine (norm_sub_le _ _).trans ?_
    rw [GaugeGroup.opNorm_Ad hhol]
    have hs : 0 < (d.side : ℝ) := by exact_mod_cast d.side_pos
    have ht : 1 / 3 ≤ ((d1 x y : ℝ) / d.side) ^ β := by
      refine le_trans ?_ (Real.self_le_rpow_of_le_one (by positivity)
        ((div_le_one hs).2 (by exact_mod_cast hd)) hβ)
      rw [div_le_div_iff₀ (by norm_num) hs, one_mul, mul_comm]
      exact_mod_cast hfar
    exact (add_le_add ((hf i).1 _) ((hf i).1 _)).trans
      (by nlinarith [mul_le_mul_of_nonneg_left ht hD])
  by_cases hzero : d.tensorCutoff q x = 0 ∧ d.tensorCutoff q y = 0
  · rw [hz i _ (by simpa using hzero.2), hz i _ (by simpa using hzero.1)]
    simp only [Ad, mul_zero, zero_mul, sub_zero, norm_zero]
    positivity
  have key {z : Site n} (hw : z ∈ X) (he : d1 x z + d1 z y = d1 x y) :
      z ∈ d.tensorPatch X q := by
    rcases not_and_or.mp hzero with h | h
    · exact mem_tensorPatch_of_tensorCutoff_ne_zero hX h hw (by have := dinf_le_d1 x z; omega)
    · exact mem_tensorPatch_of_tensorCutoff_ne_zero hX h hw (by
        rw [dinf_comm]; have := dinf_le_d1 z y; omega)
  refine (cellBound_liftNear hn hX hU hu (hf i) (key hx (by simp [d1_self]))
    (key hy (by simp [d1_self]))
    hγ hd (fun b hb ↦ ?_)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  exact ⟨key (hp b hb).1 (between_of_shortest hγ b hb).1,
    key (hp b hb).2 (between_of_shortest hγ b hb).2⟩

/-- The covariant triple of Supplement `lem:tensor-divergence` on the covering
lattice, in units of `a`. Only its equation and remainder are restricted to the patch. -/
structure CoverForms (E : Submodule ℝ Mat) (d : CubeGrid n) (X : Finset (Site n))
    (q : d.Idx) (U : Config N n) (g : Form1 N n) (a α β D : ℝ) where
  K : Fin 4 → Fin 4 → Λ → E
  ψ : Λ → E
  p : Fin 4 → Λ → E
  antisymm : ∀ i μ, K i μ = -K μ i
  support : ∀ z, d.tensorCutoff q (ofs 0 z) = 0 → ψ z = 0 ∧ ∀ i μ, K i μ z = 0
  K_bound : ∀ i μ, CellBound (N := N) (d.side : ℝ)⁻¹ β α D (fun z ↦ K i μ z)
  ψ_bound : CellBound (N := N) (d.side : ℝ)⁻¹ β α D (fun z ↦ ψ z)
  remainder : ∀ μ z, ofs 0 z ∈ d.tensorPatch X q → ‖p μ z‖ ≤ D ∧
    d.tensorPartition X q (ofs 0 z) • (a ^ 3 • g μ (ofs 0 z)) =
      (∑ i, if i ≠ μ then covDbw (d.side : ℝ)⁻¹ (fun j w ↦ U j (ofs 0 w)) i
        (fun w ↦ K i μ w) z else 0) +
      covDfw (d.side : ℝ)⁻¹ (fun j w ↦ U j (ofs 0 w)) μ (fun w ↦ ψ w) z + (p μ z : Mat)

/-- Solve the cutoff equation in the local frame in coarse units, before descending
to the torus (Supplement `lem:tensor-divergence`, `eq:tensor-form`). -/
theorem exists_coverForms_of_tensorFrame (G : GaugeGroup N) (E : Submodule ℝ Mat)
    (hE : ∀ W ∈ G.carrier, ∀ Z ∈ E, Ad W Z ∈ E) (C : Scales)
    (j : ℕ) (hj : j ≤ C.k) (X : Finset (Site C.size))
    (hX : (C.cells j hj).IsUnion X) (hs : 6 ≤ (C.cells j hj).side)
    (V : Config N C.size) (g : Form1 N C.size)
    (hV : ∀ b ∈ bondsIn (siteNbhd X 1), V b.1 b.2 ∈ G.carrier)
    (hβ : 0 < β) (hβ' : β < 1) (hα : 0 ≤ α) (hB : 0 ≤ B) (hη : 0 ≤ η)
    (q : (C.cells j hj).Idx) (hq : q ∈ (C.cells j hj).inner X)
    (hf : HasTensorFrame G E j V g ((C.cells j hj).tensorPatch X q) α B η) :
    ∃ u : Site C.size → Matˣ, (∀ x, u x ∈ G.carrier) ∧
      (∀ b ∈ bondsIn ((C.cells j hj).tensorPatch X q),
        ‖(V.gauge u b.1 b.2 : Mat) - 1‖ ≤ α * ((C.cells j hj).side : ℝ)⁻¹) ∧
      Nonempty (CoverForms E (C.cells j hj) X q (V.gauge u) (AdF1 u g) (C.spacing j)
        α β (tensorDivConst (domainCutoffs hX hs hq) α β B η)) := by
  obtain ⟨u, T, p, hu, hT, hp⟩ := hf
  let Y := (C.cells j hj).tensorPatch X q
  let a := C.spacing j
  let ε := ((C.cells j hj).side : ℝ)⁻¹
  have ha : 0 < a := C.spacing_pos j
  have hε : C.spacing 0 / a = ε := by
    simp [a, ε, C.spacing_div_spacing]
  have he : 0 < ε := hε ▸ div_pos (C.spacing_pos 0) ha
  have he' : ε ≤ 1 := hε ▸ (div_le_one ha).2 (C.spacing_monotone (Nat.zero_le j))
  let U := V.gauge (fun x ↦ u x)
  -- In coarse units the tensor has weight two. The source and remainder have weight three.
  let R (i μ z) : E := a ^ 2 • (⟨T i μ (ofs 0 z), (hT i μ _).1⟩ : E)
  let r (μ : Fin 4) (z : Λ) : E := if h : ofs 0 z ∈ Y then
    a ^ 3 • (⟨p μ (ofs 0 z), (hp _ h μ).1⟩ : E) else 0
  let f (μ : Fin 4) (z : Λ) := a ^ 3 • Ad (u (ofs 0 z)) (g μ (ofs 0 z))
  have hU (b) (hb : b ∈ bondsIn (siteNbhd Y 1)) :
      U b.1 b.2 ∈ G.carrier ∧ ‖(U b.1 b.2 : Mat) - 1‖ ≤ α * ε := by
    have hY : Y ⊆ X := tensorPatch_subset
    have hv := hV b (bondsIn_mono (siteNbhd_mono hY le_rfl) hb)
    refine ⟨G.carrier.mul_mem (G.carrier.mul_mem (u _).2 hv) (G.carrier.inv_mem (u _).2), ?_⟩
    rw [← hε, ← mul_div_assoc]
    exact hu b hb
  obtain ⟨K, ψ, P, hK, hz, hKβ, hψβ, hP⟩ := exists_covariantForms_of_tensor (ε := ε) E _
    (fun i z ↦ U i (ofs 0 z)) f R r (domainCutoffs hX hs hq) he he' hβ hβ' hα hB hη
    (by
      intro z hx i W hw
      have hm := subset_siteNbhd Y 1 hx
      rcases hw with rfl | hw
      · have h := hU (i, ofs 0 z) (mem_bondsIn.2
          ⟨hm, mem_siteNbhd.2 ⟨_, hx, dinf_add_unit _ _⟩⟩)
        exact ⟨G.unitary _ h.1, h.2, hE _ h.1⟩
      · rw [Set.mem_singleton_iff, ofs_sub_e4] at hw
        have h := hU (i, ofs 0 z - unit C.size i) (mem_bondsIn.2
          ⟨mem_siteNbhd.2 ⟨_, hx, dinf_sub_unit _ _⟩, by simpa using hm⟩)
        rw [hw, norm_inv_sub_one' (G.unitary _ h.1)]
        exact ⟨G.unitary _ (G.carrier.inv_mem h.1), h.2, hE _ (G.carrier.inv_mem h.1)⟩)
    (by
      intro i μ z
      rw [← hε, ← mul_div_assoc, le_div_iff₀ ha]
      dsimp only [R]
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), mul_comm, ← mul_assoc, ← pow_succ']
      exact (hT i μ _).2)
    (by
      intro μ z hz
      simp only [r, dite_eq_left (show ofs 0 z ∈ Y from hz), norm_smul,
        Real.norm_of_nonneg (pow_nonneg ha.le 3)]
      exact (hp _ hz μ).2.1)
    (by
      intro μ z hz _
      have hm : ofs 0 z ∈ Y := hz
      have hsum (A : Form1 N C.size) (x : Site C.size) :
          Ds1 (C.spacing 0) 1 A x =
            ∑ i, (C.spacing 0)⁻¹ • (A i (x - unit C.size i) - A i x) := by
        rw [Ds1_one_apply, scalarStencilOp_apply, Fintype.sum_option]
        simp [ds1Coeff, d0Coeff, intCast_unitShift_none, intCast_unitShift_some,
          sub_eq_add_neg, sum_add_distrib, add_comm]
      simp only [f, (hp _ hm μ).2.2, smul_add, r, dite_eq_left hm, Submodule.coe_add,
        Submodule.coe_smul, freeDiv, Submodule.coe_sum, hsum, smul_sum]
      congr 1
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [R, dbw, Submodule.coe_smul, Submodule.coe_sub, ofs_sub_e4, ← smul_sub, smul_smul]
      rw [← hε, inv_div]
      congr 1
      ring)
  refine ⟨fun x ↦ u x, fun x ↦ (u x).2, fun b hb ↦ ?_, ⟨{
    K := K, ψ := ψ, p := P, antisymm := hK, support := hz
    K_bound := hKβ, ψ_bound := hψβ, remainder := hP }⟩⟩
  exact (hU b (bondsIn_mono (subset_siteNbhd Y 1) hb)).2

variable {E : Submodule ℝ (Matrix (Fin N) (Fin N) ℂ)} {U : Config N n} {g : Form1 N n} {a D : ℝ}

/-- Read the equation on the torus through the centred lift
(Supplement `lem:tensor-divergence`, Core `def:differences`). -/
theorem CoverForms.eq_on_patch (F : CoverForms E d X q U g a α β D)
    (hn : 6 * d.side ≤ n) (hX : d.IsUnion X) {x : Site n} (hx : x ∈ d.tensorPatch X q)
    (μ : Fin 4) :
    d.tensorPartition X q x • (a ^ 3 • g μ x) =
      Ds2 (↑(d.side : ℝ)⁻¹) U (fun i j y ↦ F.K i j (liftNear (d.centre q) y)) μ x +
      D0 (↑(d.side : ℝ)⁻¹) U (fun y ↦ F.ψ (liftNear (d.centre q) y)) μ x +
      (F.p μ (liftNear (d.centre q) x) : Mat) := by
  let l := liftNear (d.centre q)
  have hy := (mem_tensorPatch_iff hX (tensorPatch_subset hx)).1 hx
  unfold cellDist at hy
  have hpos := d.side_pos
  have ha (i) : l (x + unit n i) = l x + e4 i :=
    liftNear_add_unit_of_dinf _ _ (by omega)
  have hb (i) : l (x - unit n i) = l x - e4 i := by
    have h := dinf_triangle (x - unit n i) x (d.centre q)
    have := dinf_sub_unit x i
    rw [eq_sub_iff_add_eq, ← show l (x - unit n i + unit n i) = _ from
      liftNear_add_unit_of_dinf (d.centre q) (x - unit n i) (μ := i) (by omega), sub_add_cancel]
  have hp : ofs 0 (l x) = x := ofs_zero_liftNear _ _
  have he := (F.remainder μ (l x) (by rwa [hp])).2
  rw [hp] at he
  rw [← Ds2_lift _ U (fun i j z ↦ F.K i j z) l x μ hp (fun i _ ↦ hb i),
    ← D0_lift _ U (fun z ↦ F.ψ z) l x μ hp (ha μ)] at he
  exact he

omit [NeZero n] in
/-- Restore the physical units of a divergence equation (Supplement
`lem:tensor-divergence`, Core `def:differences`). -/
private theorem eq_physical {K : Form2 N n} {ψ : Form0 N n} {μ : Fin 4} {x : Site n}
    {χ ε : ℝ} {p f : Mat} (ha : 0 < a)
    (he : χ • (a ^ 3 • f) = Ds2 ε U K μ x + D0 ε U ψ μ x + p) :
    χ • f = Ds2 (↑(a * ε)) U ((a ^ 2)⁻¹ • K) μ x +
      D0 (↑(a * ε)) U ((a ^ 2)⁻¹ • ψ) μ x + (a ^ 3)⁻¹ • p := by
  rw [Complex.ofReal_mul, ← Complex.coe_smul _ K, ← Complex.coe_smul _ ψ,
    Ds2_smul, D0_smul, Ds2_mul_spacing, D0_mul_spacing]
  have h : (a ^ 2)⁻¹ * a⁻¹ = (a ^ 3)⁻¹ := by rw [← mul_inv, ← pow_succ]
  simp only [Pi.smul_apply, ← Complex.ofReal_inv, Complex.coe_smul]
  simp only [smul_smul, h]
  rw [← smul_add, ← smul_add, ← he, smul_comm χ, inv_smul_smul₀ (by positivity)]

/-- Descend a cutoff triple to all first ends, still in the local frame
(Supplement `lem:tensor-divergence`). -/
theorem CoverForms.descend {S : Scales} {j : ℕ} {hj : j ≤ S.k}
    {E : Submodule ℝ Mat} {X : Finset (Site S.size)} {q : (S.cells j hj).Idx}
    {U : Config N S.size} {g : Form1 N S.size} {D : ℝ} {G : GaugeGroup N}
    (F : CoverForms E (S.cells j hj) X q U g (S.spacing j) α β D)
    (hX : (S.cells j hj).IsUnion X) (hβ : β ≤ 1)
    (hU : ∀ b ∈ bondsIn X, U b.1 b.2 ∈ G.carrier)
    (hu : ∀ b ∈ bondsIn ((S.cells j hj).tensorPatch X q),
      ‖(U b.1 b.2 : Mat) - 1‖ ≤ α * ((S.cells j hj).side : ℝ)⁻¹) :
    ∃ T : SecondEntryForms N S.size,
      T.IsFormFrom E (S.spacing 0) U X (fun μ x ↦ (S.cells j hj).tensorPartition X q x • g μ x) ∧
      T.IsOfSizeOn U X X j β (6 * D) ∧
      (∀ x ∈ X, ∀ μ, S.spacing j ^ 3 * ‖T.p μ x‖ ≤ 6 * D) ∧
      ∀ x ∈ siteNbhd X 1, (S.cells j hj).tensorCutoff q x = 0 →
        T.ψ x = 0 ∧ ∀ i μ, T.K i μ x = 0 := by
  let d := S.cells j hj
  let a := S.spacing j
  let l := liftNear (d.centre q)
  let T : SecondEntryForms N S.size := {
    K := fun i μ x ↦ (a ^ 2)⁻¹ • (F.K i μ (l x) : Mat)
    ψ := fun x ↦ (a ^ 2)⁻¹ • (F.ψ (l x) : Mat)
    p := fun μ x ↦ if x ∈ d.tensorPatch X q then (a ^ 3)⁻¹ • (F.p μ (l x) : Mat) else 0 }
  have ha : 0 < a := S.spacing_pos j
  have hn : 6 * d.side ≤ S.size := S.six_mul_pow_le_size hj
  have hD := (norm_nonneg _).trans (F.ψ_bound.1 0)
  have h6 : D ≤ 6 * D := by linarith
  have hz (x) (_ : x ∈ siteNbhd X 1) (hx : d.tensorCutoff q x = 0) :
      T.ψ x = 0 ∧ ∀ i μ, T.K i μ x = 0 := by
    obtain ⟨hψ, hK⟩ := F.support (l x) (by simpa [l] using hx)
    simp [T, hψ, hK]
  have hp (x) (_ : x ∈ X) (μ) : a ^ 3 * ‖T.p μ x‖ ≤ 6 * D := by
    by_cases hx : x ∈ d.tensorPatch X q
    · simp only [T, ite_eq_left hx, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (a ^ 3)⁻¹),
        mul_inv_cancel_left₀ (by positivity : a ^ 3 ≠ 0)]
      exact (F.remainder μ (l x) (by simpa [l] using hx)).1.trans h6
    · simp [T, hx, hD]
  refine ⟨T, ?_, ?_, hp, hz⟩
  · refine {
      K_mem := fun _ _ _ _ ↦ E.smul_mem _ (F.K _ _ _).property
      K_antisymm := fun x _ i μ ↦ by simp [T, F.antisymm μ i]
      ψ_mem := fun _ _ ↦ E.smul_mem _ (F.ψ _).property
      p_mem := fun x _ μ ↦ ?_
      eq := fun x hx μ ↦ ?_ }
    · dsimp only [T]
      split
      · exact E.smul_mem _ (F.p _ _).property
      · exact E.zero_mem
    by_cases hy : x ∈ d.tensorPatch X q
    · have he := eq_physical ha (F.eq_on_patch hn hX hy μ)
      have heps : a * ((S.cells j hj).side : ℝ)⁻¹ = S.spacing 0 := by
        rw [← show S.spacing 0 / a = ((S.cells j hj).side : ℝ)⁻¹ by
          simp [a, S.spacing_div_spacing],
          mul_div_cancel₀ _ ha.ne']
      rw [heps] at he
      simp only [T, ite_eq_left hy]
      exact he
    · have hq := mt cellDist_le_side_iff.mpr (mt (mem_tensorPatch_iff hX hx).mpr hy)
      obtain ⟨-, -, hc, he⟩ :=
        SecondEntryForms.stencil_eq_zero_of_notMem_enlarge hz hx hq (S.spacing 0) U
      rw [hc, zero_smul, he, zero_add]
      simp [T, hy]
  · have hk := holderBoundOn_liftNear (N := N)
      (cell := fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
      (f := fun i z ↦ (F.K i.1 i.2 z : Mat)) hn hX ha hβ hU hu
      (fun i ↦ zero_mem_plaqCell i.1 i.2) (fun i ↦ F.K_bound i.1 i.2)
      (fun i z h ↦ by simp [(F.support z h).2 i.1 i.2])
    have hψ := holderBoundOn_liftNear (N := N)
      (cell := fun _ : Unit ↦ siteCell)
      (f := fun _ z ↦ (F.ψ z : Mat)) hn hX ha hβ hU hu
      (fun _ ↦ zero_mem_siteCell) (fun _ ↦ F.ψ_bound)
      (fun _ z h ↦ by simp [(F.support z h).1])
    have hs {M : Mat} (h : ‖M‖ ≤ D) : a ^ 2 * ‖(a ^ 2)⁻¹ • M‖ ≤ 6 * D := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_inv_cancel_left₀ (by positivity)]
      exact h.trans h6
    refine {
      K_le := fun x _ i μ _ ↦ hs ((F.K_bound i μ).1 (l x))
      ψ_le := fun x _ _ ↦ hs (F.ψ_bound.1 (l x))
      p_le := fun b _ hx ↦ hp _ hx _
      K_holder := hk
      ψ_holder := hψ }

/-- Supplement `lem:tensor-divergence` (iii), one summand after undoing the frame.
Only the two differentiated forms have cutoff support. Short pairs require the
transport estimate in the patch, longer ones cost at most six suprema. The frame
equation already determines the source on the support of the partition. -/
theorem exists_cellForms_of_tensorFrame (G : GaugeGroup N) (E : Submodule ℝ Mat)
    (hE : ∀ W ∈ G.carrier, ∀ Z ∈ E, Ad W Z ∈ E) (C : Scales)
    (j : ℕ) (hj : j ≤ C.k) (X : Finset (Site C.size))
    (hX : (C.cells j hj).IsUnion X) (hs : 6 ≤ (C.cells j hj).side)
    (V : Config N C.size) (g : Form1 N C.size)
    (hV : ∀ b ∈ bondsIn (siteNbhd X 1), V b.1 b.2 ∈ G.carrier)
    (hβ : 0 < β) (hβ' : β < 1) (hα : 0 ≤ α) (hB : 0 ≤ B) (hη : 0 ≤ η)
    (q : (C.cells j hj).Idx) (hq : q ∈ (C.cells j hj).inner X)
    (hf : HasTensorFrame G E j V g ((C.cells j hj).tensorPatch X q) α B η) :
    ∃ F : SecondEntryForms N C.size,
      F.IsFormFrom E (C.spacing 0) V X (fun μ x ↦ (C.cells j hj).tensorPartition X q x • g μ x) ∧
      F.IsOfSizeOn V X X j β (6 * tensorDivConst (domainCutoffs hX hs hq) α β B η) ∧
      (∀ x ∈ X, ∀ μ, C.spacing j ^ 3 * ‖F.p μ x‖ ≤
        6 * tensorDivConst (domainCutoffs hX hs hq) α β B η) ∧
      ∀ x ∈ siteNbhd X 1, (C.cells j hj).tensorCutoff q x = 0 →
        F.ψ x = 0 ∧ ∀ i μ, F.K i μ x = 0 := by
  obtain ⟨u, hu, hsmall, ⟨F⟩⟩ := exists_coverForms_of_tensorFrame G E hE C j hj X hX hs
    V g hV hβ hβ' hα hB hη q hq hf
  have hU (b) (hb : b ∈ bondsIn X) : V.gauge u b.1 b.2 ∈ G.carrier := by
    have hv := hV b (bondsIn_mono (subset_siteNbhd X 1) hb)
    exact G.carrier.mul_mem (G.carrier.mul_mem (hu _) hv) (G.carrier.inv_mem (hu _))
  obtain ⟨T, he, hsize, hp, hz⟩ := F.descend hX hβ'.le hU hsmall
  have hi (x) : (u⁻¹) x ∈ G.carrier := G.carrier.inv_mem (hu x)
  refine ⟨T.gauge u⁻¹, ?_, ?_, ?_, ?_⟩
  · have h := he.gauge u⁻¹ (fun x _ ↦ hE _ (hi x))
    unfold AdF1 at h
    simpa only [Config.gauge_gauge_inv, Pi.inv_apply, InteriorSchauder.Ad_real_smul,
      Ad_inv_Ad] using h
  · simpa only [Config.gauge_gauge_inv] using
      hsize.gauge (u := u⁻¹) (fun x _ ↦ G.unitary _ (hi x))
  · intro x hx μ
    rw [SecondEntryForms.gauge_p, AdF1, GaugeGroup.opNorm_Ad (hi x)]
    exact hp x hx μ
  · intro x hx h
    obtain ⟨hψ, hK⟩ := hz x hx h
    simp [AdF0, AdF2, hψ, hK, Ad]

/-- Supplement `lem:tensor-divergence` (iii) for some of the cells of the domain: the sum of the
triples of the cells in `I` has the divergence of `∑_{q ∈ I} χ_q g`.  The tensor form is asked in
the patches of these cells only, and the forms vanish at the sites which are in none of these
patches.  With `I` all cells of the domain this is `exists_forms_of_tensorDivergence`. -/
theorem exists_forms_of_tensorFrames (G : GaugeGroup N) (E : Submodule ℝ Mat)
    (hE : ∀ W ∈ G.carrier, ∀ Z ∈ E, Ad W Z ∈ E) (C : Scales)
    (j : ℕ) (hj : j ≤ C.k) (X : Finset (Site C.size))
    (hX : (C.cells j hj).IsUnion X) (hs : 6 ≤ (C.cells j hj).side)
    (V : Config N C.size) (g : Form1 N C.size)
    (hV : ∀ b ∈ bondsIn (siteNbhd X 1), V b.1 b.2 ∈ G.carrier) (hβ : 0 < β) (hβ' : β < 1)
    (hα : 0 ≤ α) (hB : 0 ≤ B) (hη : 0 ≤ η)
    (I : Finset (C.cells j hj).Idx) (hI : I ⊆ (C.cells j hj).inner X)
    (hf : ∀ q ∈ I, HasTensorFrame G E j V g ((C.cells j hj).tensorPatch X q) α B η) :
    ∃ F : SecondEntryForms N C.size,
      F.IsFormFrom E (C.spacing 0) V X
        (fun μ x ↦ (∑ q ∈ I, (C.cells j hj).tensorPartition X q x) • g μ x) ∧
      F.IsOfSizeOn V X X j β (tensorDivergenceSize C j β α B η) ∧
      (∀ x ∈ X, ∀ μ, C.spacing j ^ 3 * ‖F.p μ x‖ ≤ tensorDivergenceSize C j β α B η) ∧
      ∀ x ∈ X, (∀ q ∈ I, (C.cells j hj).side < (C.cells j hj).cellDist q x) →
        F.ψ x = 0 ∧ (∀ i μ, F.K i μ x = 0) ∧ ∀ μ, F.p μ x = 0 := by
  classical
  let d := C.cells j hj
  let γ := tensorDivergenceSize C j β α B η
  have hγ : 0 ≤ γ := by
    have := C.spacing_pos 0
    have := C.spacing_pos j
    have := LocalLaplacian.CS_pos hβ hβ'
    unfold γ tensorDivergenceSize
    positivity
  choose! F hF hsize hp hz using fun q hq ↦ exists_cellForms_of_tensorFrame G E hE
    C j hj X hX hs V g hV hβ hβ' hα hB hη q (hI hq) (hf q hq)
  have hD (q) (hq : q ∈ I) := six_mul_tensorDivConst_le hX hs (hI hq) hβ hβ' hα hB hη
  have hzero (q) (hq : q ∈ I) (x) (hx : x ∈ X) :=
    (hF q hq).eq_zero_of_notMem_enlarge (hz q hq) hx
  -- The other cells of the domain contribute zero.
  let F' (q : d.Idx) : SecondEntryForms N C.size := if q ∈ I then F q else 0
  have hsum : ∑ q ∈ d.inner X, F' q = ∑ q ∈ I, F q := by
    rw [sum_ite_mem, inter_eq_right.2 hI]
  have hsizes := SecondEntryForms.IsOfSizeOn.sum_of_cell_support (d := d) (X := X) (F := F')
    (V := V) (j := j) (β := β) hγ (fun q _ ↦ ?_) (fun q _ x hx μ ↦ ?_) (fun q _ x hx h ↦ ?_)
  · rw [hsum] at hsizes
    refine ⟨∑ q ∈ I, F q, ?_, hsizes.1, hsizes.2, fun x hx h ↦ ?_⟩
    · have h := SecondEntryForms.IsFormFrom.sum hF
      refine { h with eq := fun x hx μ ↦ ?_ }
      rw [← h.eq x hx μ, Finset.sum_apply, Finset.sum_apply, sum_smul]
    · have h₀ (q) (hq : q ∈ I) :=
        hzero q hq x hx (mt cellDist_le_side_iff.2 (h q hq).not_ge)
      simp only [SecondEntryForms.sum_ψ, SecondEntryForms.sum_K, SecondEntryForms.sum_p,
        Finset.sum_apply]
      exact ⟨sum_eq_zero fun q hq ↦ (h₀ q hq).1,
        fun i μ ↦ sum_eq_zero fun q hq ↦ (h₀ q hq).2.1 i μ,
        fun μ ↦ sum_eq_zero fun q hq ↦ (h₀ q hq).2.2 μ⟩
  · by_cases hq : q ∈ I
    · simpa only [F', ite_eq_left hq] using (hsize q hq).mono_const (hD q hq)
    · simpa only [F', ite_eq_right hq] using
        SecondEntryForms.IsOfSizeOn.zero V X X j β (by positivity)
  · by_cases hq : q ∈ I
    · simpa only [F', ite_eq_left hq] using (hp q hq x hx μ).trans (hD q hq)
    · simp only [F', ite_eq_right hq, SecondEntryForms.zero_p, Pi.zero_apply, norm_zero, mul_zero]
      positivity
  · by_cases hq : q ∈ I
    · simpa only [F', ite_eq_left hq] using hzero q hq x hx h
    · simp [F', hq]

end TensorDivergence

open TensorDivergence

/-- Supplement `lem:tensor-divergence` (iii) on an arbitrary union of scale-`j` cubes.
The proof bounds `p` at every bond starting in `X`, including those outside the
interior bonds tested by `IsOfSizeOn.p_le`. The same constant works for all five sizes. Choose
`E = G.lie` for the real conclusion. The field outside the one-site neighbourhood and
the source at other first ends are arbitrary extensions. -/
theorem exists_forms_of_tensorDivergence (G : GaugeGroup N) (hG : G.LieInput)
    (E : Set Mat) (hE : E = G.lie ∨ E = G.lieC) (C : CubeSystem) (hL : 28 ≤ C.L)
    (j : ℕ) (hj : j ≤ C.k) (hj₀ : 1 ≤ j) (X : Finset (Site C.size))
    (hX : (C.pi j hj).IsUnion X) (V : Config N C.size) (g : Form1 N C.size)
    (hV : ∀ b ∈ bondsIn (siteNbhd X 1), V b.1 b.2 ∈ G.carrier)
    (_hg : ∀ x ∈ X, ∀ μ, g μ x ∈ E) (hβ : 0 < β) (hβ' : β < 1)
    (hα : 0 ≤ α) (hB : 0 ≤ B) (hη : 0 ≤ η)
    (hf : ∀ q ∈ (C.cells j hj).inner X,
      HasTensorFrame G E j V g ((C.cells j hj).tensorPatch X q) α B η) :
    ∃ F : SecondEntryForms N C.size, F.IsFormFrom E (C.spacing 0) V X g ∧
      F.IsOfSizeOn V X X j β (tensorDivergenceSize C.toScales j β α B η) ∧
      ∀ x ∈ X, ∀ μ, C.spacing j ^ 3 * ‖F.p μ x‖ ≤ tensorDivergenceSize C.toScales j β α B η := by
  let d := C.cells j hj
  have hd : d.IsUnion X := hX.of_dvd (C.cells_side_dvd_pi hj)
  have hs : 6 ≤ d.side := (show 6 ≤ C.L by omega).trans (Nat.le_self_pow (by omega) _)
  obtain ⟨S, rfl, hS⟩ : ∃ S : Submodule ℝ Mat, E = ↑S ∧
      ∀ W ∈ G.carrier, ∀ Z ∈ S, Ad W Z ∈ S := by
    rcases hE with e | e
    · exact ⟨G.lieSubmodule hG, e, fun _ hW _ ↦ GaugeGroup.Ad_mem_lie hW⟩
    · exact ⟨(G.lieCSubmodule hG).restrictScalars ℝ, e,
        fun _ hW _ ↦ GaugeGroup.Ad_mem_lieC_of_mem hW⟩
  obtain ⟨F, h, hsize, hp, -⟩ := exists_forms_of_tensorFrames G S hS C.toScales j hj X hd hs V g
    hV hβ hβ' hα hB hη (d.inner X) subset_rfl hf
  refine ⟨F, { h with eq := fun x hx μ ↦ ?_ }, hsize, hp⟩
  have he := h.eq x hx μ
  rw [CubeGrid.sum_tensorPartition hd hs (subset_siteNbhd X 1 hx), one_smul] at he
  exact he

end CoreLean.WilsonLoop
