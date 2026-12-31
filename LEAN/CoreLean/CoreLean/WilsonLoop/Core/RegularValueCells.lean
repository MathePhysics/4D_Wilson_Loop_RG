module

public import CoreLean.WilsonLoop.Core.GridCounts
public import CoreLean.WilsonLoop.Core.RegularValues
public import CoreLean.WilsonLoop.Core.StepLayerIncrement
public import CoreLean.WilsonLoop.Core.TreatedCoupling

/-!
# Cells in the layers of a regular sum

In Core `sec:regular-values`, the proof of `eq:theorem-two` for the first family sums over
the cubes of `π_j` in a region `Ω`, layer by layer. Each layer of `Ω` is both a union of these
cubes and a union of the cells of its own scale.

## Main statements

* `Label.IsValueRegion.card_inner_mul` counts the cubes by counting their base points twice.
* `Label.IsValueRegion.norm_sum_pointsIn_le` sums a cell estimate with the gain `h^(4+β')`.

## Implementation notes

We use `layerOf` also at the last layer, since `Ω_{n+1}` is empty. Separation is needed only
when the region is the whole of `Λ_j^{∼-1}`.

## References

Core `thm:inductive`(iii), `eq:theorem-two`, “The set Ω”, “The cells” and “The sum”.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open CubeGrid

/-- Group the base points of a union of cubes by their containing cube
(Core `sec:regular-values`, “The cells”). -/
theorem CubeGrid.IsUnion.sum_pointsIn {m : ℕ} [NeZero m] {g : CubeGrid m}
    {X : Finset (Site m)} (h : g.IsUnion X) {c : CubeGrid m}
    {A : Type*} [AddCommMonoid A] (f : c.Idx → A) :
    ∑ z ∈ c.pointsIn X, f z = ∑ b ∈ g.inner X, ∑ z ∈ c.pointsIn (g.sites b), f z := by
  have hm : ∀ z ∈ c.pointsIn X, g.cubeOf (c.centre z) ∈ g.inner X :=
    fun z hz ↦ mem_inner.2 (h _ (mem_pointsIn.1 hz))
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun b hb ↦ sum_congr ?_ fun _ _ ↦ rfl
  ext z
  rw [mem_filter, mem_pointsIn, mem_pointsIn, mem_sites]
  exact and_iff_right_of_imp fun he ↦ mem_inner.1 hb (mem_sites.2 he)

namespace Label

variable {C : CubeSystem} {n j i : ℕ} {ℓ : Label C n} {hj : j ≤ C.k}
  {Ω : Finset (Site C.size)}

/-- The layer of a region for a label, including the last layer (Core `eq:layers`). -/
theorem layerOf_eq (ℓ : Label C n) (hi : i ≤ n) (Ω : Finset (Site C.size)) :
    layerOf ℓ.Ω n Ω i = Ω ∩ (ℓ.Ω i \ ℓ.Ω (i + 1)) := by
  rcases hi.lt_or_eq with hi | rfl
  · exact layerOf_of_lt _ _ hi
  · rw [layerOf_self, ℓ.Ω_of_lt _ (Nat.lt_succ_self _), sdiff_empty]

/-- Each base point belongs to exactly one layer of index at least `j` if `Ω ⊆ Ω_j`
(Core `sec:regular-values`, “The cells”). -/
theorem sum_pointsIn_layerOf (hΩ : Ω ⊆ ℓ.Ω j) {c : CubeGrid C.size}
    {A : Type*} [AddCommMonoid A] (f : c.Idx → A) :
    ∑ z ∈ c.pointsIn Ω, f z =
      ∑ i ∈ univ.filter fun i : Fin (n + 1) ↦ j ≤ i,
        ∑ z ∈ c.pointsIn (layerOf ℓ.Ω n Ω i), f z := by
  let σ (z : c.Idx) : Fin (n + 1) :=
    ⟨ℓ.toDomainSeq.toDomSeq.sc (c.centre z), Nat.lt_succ_of_le (ℓ.sc_le _)⟩
  have hm : ∀ z ∈ c.pointsIn Ω, σ z ∈ univ.filter fun i : Fin (n + 1) ↦ j ≤ i :=
    fun z hz ↦ mem_filter.2 ⟨mem_univ _, ℓ.le_sc_iff.2 (hΩ (mem_pointsIn.1 hz))⟩
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun i _ ↦ sum_congr ?_ fun _ _ ↦ rfl
  ext z
  rw [mem_filter, mem_pointsIn, mem_pointsIn, ℓ.layerOf_eq (Nat.lt_succ_iff.1 i.2), mem_inter,
    Fin.ext_iff]
  rw [eq_comm (a := (σ z).val)]
  exact and_congr_right fun _ ↦ ℓ.toDomainSeq.mem_sdiff_iff_eq_sc.symm

/-- The part of a union of cubes of `π_i` in the layer `i` is a union of cubes of `π_i`
(Core `eq:layers`, `def:label`(i)). -/
theorem isUnion_layerOf (ℓ : Label C n) (hi : i ≤ n)
    (hΩ : (C.pi i (hi.trans ℓ.ord_le)).IsUnion Ω) :
    (C.pi i (hi.trans ℓ.ord_le)).IsUnion (layerOf ℓ.Ω n Ω i) := by
  rw [ℓ.layerOf_eq hi]
  refine hΩ.inter ((ℓ.isUnion_Ω i hi).sdiff ?_)
  rcases hi.lt_or_eq with hin | rfl
  · exact (ℓ.isUnion_Ω _ hin).of_dvd
      (CubeSystem.pi_side_dvd_pi_of_le i.le_succ (hin.trans_le ℓ.ord_le))
  · rw [ℓ.Ω_of_lt _ (Nat.lt_succ_self _)]
    exact isUnion_empty

/-- The exact count of the cubes of `π_j` in the layer `i ≥ j` of a region, if this layer is a
union of cubes of `π_i`, in the division-free form
`#cells · M⁴ = #(Γ_i ∩ Ω) · (L^(i-j))⁴` (Core `sec:regular-values`, “The cells”). -/
theorem card_inner_layerOf_mul (hi : i ≤ n)
    (hu : (C.pi i (hi.trans ℓ.ord_le)).IsUnion (layerOf ℓ.Ω n Ω i)) (hji : j ≤ i) :
    #((C.pi j hj).inner (layerOf ℓ.Ω n Ω i)) * C.M ^ 4 =
      ℓ.toDomainSeq.layerCount (hi.trans ℓ.ord_le) Ω * (C.L ^ (i - j)) ^ 4 := by
  have hd := CubeSystem.pi_side_dvd_pi_of_le hji (hi.trans ℓ.ord_le)
  have hc := hu.of_dvd (CubeSystem.cells_side_dvd_pi (hi.trans ℓ.ord_le))
  have he : (C.cells i (hi.trans ℓ.ord_le)).inner (layerOf ℓ.Ω n Ω i) =
      ℓ.toDomainSeq.layer i (hi.trans ℓ.ord_le) ∩ (C.cells i (hi.trans ℓ.ord_le)).pointsIn Ω := by
    ext y
    rw [mem_inner, mem_inter, mem_pointsIn, DomainSeq.mem_layer, ← hc.centre_mem_iff,
      ℓ.layerOf_eq hi, mem_inter, and_comm]
    rfl
  have hjd : (C.cells j hj).side ∣ (C.cells i (hi.trans ℓ.ord_le)).side :=
    pow_dvd_pow C.L hji
  have heq := ((hu.of_dvd hd).card_pointsIn (CubeSystem.cells_side_dvd_pi hj)).symm.trans
    (hc.card_pointsIn hjd)
  rw [he, CubeSystem.pi_side, Scales.cells_side, Scales.cells_side,
    Nat.mul_div_cancel _ (pow_pos C.L_pos _), Nat.pow_div hji C.L_pos] at heq
  exact heq

namespace IsValueRegion

theorem subset_innerΛ (h : ℓ.IsValueRegion j hj Ω) : Ω ⊆ ℓ.innerΛ j hj :=
  h.elim (fun e ↦ e.subset) And.right

theorem subset_Ω (h : ℓ.IsValueRegion j hj Ω) : Ω ⊆ ℓ.Ω j :=
  h.subset_innerΛ.trans ((shrinkSites_subset _ _).trans (ℓ.Λ_subset_Ω j))

/-- The region is a union of cubes of `π_j` (Core `sec:regular-values`, “The set Ω”). -/
theorem isUnion_pi (h : ℓ.IsValueRegion j hj Ω) (hjn : j ≤ n) : (C.pi j hj).IsUnion Ω := by
  rcases h with rfl | ⟨h, -⟩
  · exact (isUnion_shrinkSites _ _).of_dvd (CubeSystem.pi_side_dvd_r hj)
  · exact h.of_dvd (CubeSystem.pi_side_dvd_pi_of_le hjn ℓ.ord_le)

/-- The part of the region in layer `i` consists of whole cells of `π_i`, hence also of
`π_j` for `j ≤ i` (Core `sec:regular-values`, “The set Ω”). -/
theorem isUnion_layerOf (h : ℓ.IsValueRegion j hj Ω) (hs : ℓ.Separated) (hj₁ : 1 ≤ j)
    (hji : j ≤ i) (hi : i ≤ n) :
    (C.pi i (hi.trans ℓ.ord_le)).IsUnion (layerOf ℓ.Ω n Ω i) := by
  rcases hji.eq_or_lt with rfl | hji
  · exact ℓ.isUnion_layerOf hi (h.isUnion_pi hi)
  rcases h with rfl | ⟨h, -⟩
  · have hsub : ℓ.Ω i ⊆ ℓ.innerΛ j hj :=
      (ℓ.toDomainSeq.Ω_anti hji).trans (hs.Ω_succ_subset_innerΛ hj₁ (hji.trans_le hi))
    have hu := ℓ.isUnion_layerOf hi isUnion_univ
    rw [ℓ.layerOf_eq hi, univ_inter] at hu
    rwa [ℓ.layerOf_eq hi, inter_eq_right.2 (sdiff_subset.trans hsub)]
  · exact ℓ.isUnion_layerOf hi (h.of_dvd (CubeSystem.pi_side_dvd_pi_of_le hi ℓ.ord_le))

/-- The exact count of `π_j` cells in layer `i`, in the division-free form
`#cells · M⁴ = #(Γ_i ∩ Ω) · (L^(i-j))⁴` (Core `sec:regular-values`, “The cells”). -/
theorem card_inner_mul (h : ℓ.IsValueRegion j hj Ω) (hs : ℓ.Separated) (hj₁ : 1 ≤ j)
    (hji : j ≤ i) (hi : i ≤ n) :
    #((C.pi j hj).inner (layerOf ℓ.Ω n Ω i)) * C.M ^ 4 =
      ℓ.toDomainSeq.layerCount (hi.trans ℓ.ord_le) Ω * (C.L ^ (i - j)) ^ 4 :=
  card_inner_layerOf_mul hi (h.isUnion_layerOf hs hj₁ hji hi) hji

/-- **Sum the cell bounds** (Core `eq:theorem-two`, “The sum”). The factor `M⁴ h⁴` cancels
against the cell count. Only `h^β'` remains, with no restriction on the exponent here. -/
theorem norm_sum_pointsIn_le (h : ℓ.IsValueRegion j hj Ω) (hs : ℓ.Separated) (hj₁ : 1 ≤ j)
    {A : Type*} [SeminormedAddCommGroup A] (f : (C.cells j hj).Idx → A) {B β' : ℝ}
    (hb : ∀ i, j ≤ i → i ≤ n → ∀ b ∈ (C.pi j hj).inner (layerOf ℓ.Ω n Ω i),
      ‖∑ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites b), f z‖ ≤
        B * (C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ (i - j))⁻¹ ^ (4 + β')) :
    ‖∑ z ∈ (C.cells j hj).pointsIn Ω, f z‖ ≤ B *
      ∑ i ∈ univ.filter fun i : Fin (n + 1) ↦ j ≤ i,
        (C.L : ℝ) ^ (-(β' * ((i : ℕ) - j : ℝ))) *
          ℓ.toDomainSeq.layerCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le) Ω := by
  rw [sum_pointsIn_layerOf h.subset_Ω, mul_sum]
  refine norm_sum_le_of_le _ fun i hi ↦ ?_
  have hji := (mem_filter.1 hi).2
  have hin := Nat.lt_succ_iff.1 i.2
  have hu := (h.isUnion_layerOf hs hj₁ hji hin).of_dvd
    (CubeSystem.pi_side_dvd_pi_of_le hji (hin.trans ℓ.ord_le))
  rw [hu.sum_pointsIn f]
  refine (norm_sum_le_of_le _ (hb i hji hin)).trans_eq ?_
  have hc := congrArg (Nat.cast : ℕ → ℝ) (h.card_inner_mul hs hj₁ hji hin)
  push_cast at hc
  have hL : 0 < (C.L : ℝ) := by exact_mod_cast C.L_pos
  rw [sum_const, nsmul_eq_mul, Real.rpow_add (by positivity), Real.rpow_ofNat,
    ← Nat.cast_sub hji, mul_comm β', Real.rpow_neg hL.le, Real.rpow_natCast_mul hL.le,
    Real.inv_rpow (by positivity)]
  set r := (C.L : ℝ) ^ (i.val - j)
  have hr : r ≠ 0 := by positivity
  calc
    _ = B * (#((C.pi j hj).inner (layerOf ℓ.Ω n Ω i)) * (C.M : ℝ) ^ 4) *
        r⁻¹ ^ 4 * (r ^ β')⁻¹ := by ring
    _ = _ := by rw [hc, inv_pow]; field_simp

end IsValueRegion

end Label

end CoreLean.WilsonLoop
