module

public import CoreLean.WilsonLoop.Core.EnlargeSites
public import CoreLean.WilsonLoop.Core.LayerCounts
public import CoreLean.WilsonLoop.Core.OldTermsLink
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.Field.GeomSum

/-!
# The first family of regular terms summed over the layers at `Ω = Λ_j^{∼-1}`

The upper bound of [WL] `prop:large-field-weight` (before `eq:term-majorant`) applies Core
`eq:theorem-two` with `Ω = Λ_j^{∼-1}` at every scale `j` and sums the bounds over the scales.  The
right side of `eq:theorem-two` at the scale `p` is
`∑_{i=p}^n (L^{-β(i-p)} #(Γ_i ∩ Ω) + N_i(Ω^∼ ∖ Ω))`.  For a nested label (`Label.IsNested`) and
`Ω = Λ_p^{∼-1}` each of its terms is at most `L^{-β(i-p)} #Γ_i`:

* at `i = p` the points of `Γ_p` in `Ω` and those whose cells meet the collar `Ω^∼ ∖ Ω` are
  distinct, since `Ω` is a union of cells of the scale `p`;
* at `i > p` the cells of `Γ_i` lie in `Ω_i ⊂ Ω_{p+1} ⊂ Λ_p^{∼-1}` and miss the collar.

Summed over the scales `p = 1, …, n` with the geometric series this gives
`(1 - L^{-β})⁻¹ ∑_{i=1}^n #Γ_i`.

## Main statements

* `DomainSeq.layerCount_add_layerCellCount_le_card`: for a union `X` of cells of the scale `i` and
  a set `A` disjoint from it, `#(Γ_i ∩ X) + N_i(A) ≤ #Γ_i`.
* `DomainSeq.layerCount_add_layerCellCount_sdiff_le_layerCount`: for unions `X ⊆ Y` of cells of
  the scale `i`, `#(Γ_i ∩ X) + N_i(Y ∖ X) ≤ #(Γ_i ∩ Y)`.
* `DomainSeq.layerCellCount_eq_zero_of_disjoint`: `N_i(A) = 0` for `A` disjoint from `Ω_i`.
* `Label.IsNested.layer_term_le`: the bound of one term at `Ω = Λ_p^{∼-1}`.
* `Label.layerCount_innerΛ_add_layerCellCount_add_le_card`: at `i = p` the cells of `Γ_p` which
  meet a set `A` outside `Ω^∼` can be counted as well.
* `Label.IsNested.sum_innerΛ_layers_add_le`: the double sum over the scales and the layers, with
  the numbers `N_p(A_p)` of sets `A_p` outside `(Λ_p^{∼-1})^∼` added at no cost.
* `Label.IsNested.sum_innerΛ_layers_le`: the double sum over the scales and the layers.

## Implementation notes

[WL] charges the collar `Λ_j ∖ Λ_j^{∼-1}` to the components by `lem:regions`(ii), which puts it in
`Ω_{j+1}^c`.  Here the collar `Ω^∼ ∖ Ω` of `eq:theorem-two` is handled by the nesting
`Ω_{j+1} ⊂ Λ_j^{∼-1}` alone, and its cells of the layer `j` are paid once with the points of the
layer `j` in `Ω`: every layer `Γ_i`, `1 ≤ i ≤ n`, appears with the weight `(1 - L^{-β})⁻¹`.

## References

* [WL] `prop:large-field-weight`, `lem:regions`; Core `def:density`, `eq:theorem-two`,
  `def:relative-factor`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

namespace CubeGrid

variable {n : ℕ} [NeZero n]

/-- Every point of a lattice lies in the torus. -/
@[simp]
theorem pointsIn_univ (c : CubeGrid n) : c.pointsIn univ = univ :=
  eq_univ_of_forall fun _ ↦ mem_pointsIn.2 (mem_univ _)

end CubeGrid

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)
  {i : ℕ} (hi : i ≤ S.k) {X A : Finset (Site S.size)}

/-- `#(Γ_i ∩ 𝕋) = #Γ_i`. -/
@[simp]
theorem layerCount_univ : D.layerCount hi univ = #(D.layer i hi) := by
  rw [layerCount, CubeGrid.pointsIn_univ, inter_univ]

/-- `#(Γ_i ∩ X) ≤ #Γ_i`. -/
theorem layerCount_le_card : D.layerCount hi X ≤ #(D.layer i hi) :=
  card_le_card inter_subset_left

variable {D hi} in
/-- The cell of a point of the layer `Γ_i` lies in `Ω_i` (Core, the remark after
`def:sequence`). -/
theorem sites_subset_Ω_of_mem_layer {y : (S.cells i hi).Idx} (hy : y ∈ D.layer i hi) :
    (S.cells i hi).sites y ⊆ D.Ω i := fun x hx ↦ by
  have hx' : x ∈ (S.cells i hi).unionSites (D.layer i hi) := by
    rw [CubeGrid.mem_unionSites, CubeGrid.mem_sites.1 hx]
    exact hy
  rw [D.unionSites_layer] at hx'
  exact (mem_sdiff.1 hx').1

/-- **No cell of the layer `Γ_i` meets a set outside `Ω_i`**: `N_i(A) = 0` for `A` disjoint from
`Ω_i`. -/
theorem layerCellCount_eq_zero_of_disjoint (h : Disjoint A (D.Ω i)) :
    D.layerCellCount hi A = 0 := by
  refine card_eq_zero.2 (eq_empty_of_forall_notMem fun y hy ↦ ?_)
  obtain ⟨hy, hyA⟩ := mem_inter.1 hy
  exact CubeGrid.mem_meeting.1 hyA (h.symm.mono_left (sites_subset_Ω_of_mem_layer hy))

/-- **The points of `Γ_i` in a union `X` of cells of the scale `i` and those whose cells meet a set
`A` outside `X` are distinct**: `#(Γ_i ∩ X) + N_i(A) ≤ #Γ_i`. -/
theorem layerCount_add_layerCellCount_le_card (hX : (S.cells i hi).IsUnion X)
    (hA : Disjoint A X) : D.layerCount hi X + D.layerCellCount hi A ≤ #(D.layer i hi) := by
  rw [layerCount, layerCellCount, ← card_union_of_disjoint]
  · exact card_le_card (union_subset inter_subset_left inter_subset_left)
  refine disjoint_left.2 fun y hy hy' ↦ CubeGrid.mem_meeting.1 (mem_inter.1 hy').2 ?_
  exact hA.symm.mono_left ((hX.centre_mem_iff y).1 (CubeGrid.mem_pointsIn.1 (mem_inter.1 hy).2))

/-- **The points of `Γ_i` in `X` and those whose cells meet `Y ∖ X` are distinct points of `Y`**,
for unions `X ⊆ Y` of cells of the scale `i`: `#(Γ_i ∩ X) + N_i(Y ∖ X) ≤ #(Γ_i ∩ Y)`. -/
theorem layerCount_add_layerCellCount_sdiff_le_layerCount {Y : Finset (Site S.size)}
    (hX : (S.cells i hi).IsUnion X) (hY : (S.cells i hi).IsUnion Y) (hXY : X ⊆ Y) :
    D.layerCount hi X + D.layerCellCount hi (Y \ X) ≤ D.layerCount hi Y := by
  rw [D.layerCellCount_eq_layerCount hi (hY.sdiff hX), layerCount, layerCount,
    ← card_union_of_disjoint]
  · exact card_le_card (union_subset (inter_subset_inter_left (CubeGrid.pointsIn_mono hXY))
      (inter_subset_inter_left (CubeGrid.pointsIn_mono sdiff_subset)))
  · refine disjoint_left.2 fun y hy hy' ↦ ?_
    exact (mem_sdiff.1 (CubeGrid.mem_pointsIn.1 (mem_inter.1 hy').2)).2
      (CubeGrid.mem_pointsIn.1 (mem_inter.1 hy).2)

end DomainSeq

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n)

/-- `Λ_j^{∼-1}` is a union of cubes of `𝗋_j` (Core, `def:density`(i)). -/
theorem isUnion_innerΛ (j : ℕ) (hj : j ≤ C.k) : (C.r j hj).IsUnion (ℓ.innerΛ j hj) :=
  CubeGrid.isUnion_shrinkSites _ _

/-- `Λ_j^{∼-1}` is a union of cells of the scale `j`. -/
theorem isUnion_cells_innerΛ (j : ℕ) (hj : j ≤ C.k) : (C.cells j hj).IsUnion (ℓ.innerΛ j hj) :=
  (ℓ.isUnion_innerΛ j hj).of_dvd (C.cells_side_dvd_r hj)

variable {ℓ}

/-- **`Ω_{j+1} ⊂ Λ_j^{∼-1}` for every `j ≤ n`** for a nested label: for `j < n` by the nesting, and
`Ω_{n+1}` is empty. -/
theorem IsNested.Ω_succ_subset_innerΛ (h : ℓ.IsNested) {j : ℕ} (hj : j ≤ n) (hjk : j ≤ C.k) :
    ℓ.Ω (j + 1) ⊆ ℓ.innerΛ j hjk := by
  rcases hj.lt_or_eq with hj | rfl
  · exact h j hj
  · rw [ℓ.Ω_of_lt _ (Nat.lt_succ_self _)]
    exact empty_subset _

/-- **One term of Core `eq:theorem-two` at `Ω = Λ_p^{∼-1}`** for a nested label: for `p ≤ i ≤ n` and
`0 ≤ q`, `q^{i-p} #(Γ_i ∩ Ω) + N_i(Ω^∼ ∖ Ω) ≤ q^{i-p} #Γ_i`, the operation `∼` of `𝗋_p`.  At
`i = p` the points of `Γ_p` in `Ω` and at the collar are distinct; at `i > p` the cells of `Γ_i` lie
in `Ω_{p+1} ⊂ Ω` ([WL] `prop:large-field-weight`). -/
theorem IsNested.layer_term_le (h : ℓ.IsNested) {p i : ℕ} (hp : p ≤ C.k) (hpi : p ≤ i)
    (hi : i ≤ n) {q : ℝ} (hq : 0 ≤ q) :
    q ^ (i - p) * ℓ.toDomainSeq.layerCount (hi.trans ℓ.ord_le) (ℓ.innerΛ p hp) +
        ℓ.toDomainSeq.layerCellCount (hi.trans ℓ.ord_le)
          ((C.r p hp).enlargeSites 1 (ℓ.innerΛ p hp) \ ℓ.innerΛ p hp) ≤
      q ^ (i - p) * #(ℓ.toDomainSeq.layer i (hi.trans ℓ.ord_le)) := by
  rcases hpi.eq_or_lt with rfl | hlt
  · rw [Nat.sub_self, pow_zero, one_mul, one_mul]
    exact_mod_cast ℓ.toDomainSeq.layerCount_add_layerCellCount_le_card _
      (ℓ.isUnion_cells_innerΛ p hp) sdiff_disjoint
  · have hΩ : ℓ.toDomainSeq.Ω i ⊆ ℓ.innerΛ p hp :=
      (ℓ.toDomainSeq.Ω_anti hlt).trans (h.Ω_succ_subset_innerΛ (hlt.le.trans hi) hp)
    rw [ℓ.toDomainSeq.layerCellCount_eq_zero_of_disjoint _ (sdiff_disjoint.mono_right hΩ),
      Nat.cast_zero, add_zero]
    gcongr
    exact ℓ.toDomainSeq.layerCount_le_card _

/-- **The diagonal term of Core `eq:theorem-two` at `Ω = Λ_p^{∼-1}` with an outer set**: for a
set `A` outside `Ω^∼`, the operation `∼` of `𝗋_p`,
`#(Γ_p ∩ Ω) + N_p(Ω^∼ ∖ Ω) + N_p(A) ≤ #Γ_p`.  The set `Ω^∼` is a union of cells of the scale `p`,
so that no cell meets both `Ω^∼` and `A` ([WL] `prop:large-field-weight`). -/
theorem layerCount_innerΛ_add_layerCellCount_add_le_card {p : ℕ} (hp : p ≤ C.k)
    {A : Finset (Site C.size)}
    (hA : Disjoint A ((C.r p hp).enlargeSites 1 (ℓ.innerΛ p hp))) :
    ℓ.toDomainSeq.layerCount hp (ℓ.innerΛ p hp) +
        ℓ.toDomainSeq.layerCellCount hp
          ((C.r p hp).enlargeSites 1 (ℓ.innerΛ p hp) \ ℓ.innerΛ p hp) +
        ℓ.toDomainSeq.layerCellCount hp A ≤ #(ℓ.toDomainSeq.layer p hp) := by
  have hV := ((C.r p hp).isUnion_enlargeSites 1 (ℓ.innerΛ p hp)).of_dvd (C.cells_side_dvd_r hp)
  exact (Nat.add_le_add_right
    (ℓ.toDomainSeq.layerCount_add_layerCellCount_sdiff_le_layerCount hp
      (ℓ.isUnion_cells_innerΛ p hp) hV (CubeGrid.subset_enlargeSites _ _ _)) _).trans
    (ℓ.toDomainSeq.layerCount_add_layerCellCount_le_card hp hV hA)

/-- **The first family of regular terms summed over the scales and the layers, with outer sets**
([WL] `prop:large-field-weight`, the upper bound before `eq:term-majorant`): for a nested label,
`β > 0` and sets `A_p` outside `(Λ_p^{∼-1})^∼`, the double sum of the right sides of Core
`eq:theorem-two` at `Ω = Λ_p^{∼-1}`, `p = j + 1`, plus the numbers `N_p(A_p)`, over the scales
`1 ≤ p ≤ n`, is at most `(1 - L^{-β})⁻¹ ∑_{i=1}^n #Γ_i`.  The cells of `Γ_p` which meet `A_p` are
not counted by the diagonal term `i = p` of `eq:theorem-two`
(`layerCount_innerΛ_add_layerCellCount_add_le_card`), so they cost nothing more. -/
theorem IsNested.sum_innerΛ_layers_add_le (h : ℓ.IsNested) {β : ℝ} (hβ : 0 < β)
    {A : Fin n → Finset (Site C.size)}
    (hA : ∀ j : Fin n, Disjoint (A j) ((C.r (j + 1) (ℓ.succ_le_k j)).enlargeSites 1
      (ℓ.innerΛ (j + 1) (ℓ.succ_le_k j)))) :
    ∑ j : Fin n, (∑ i ∈ univ.filter (fun i : Fin (n + 1) ↦ (j : ℕ) + 1 ≤ i),
      ((C.L : ℝ) ^ (-(β * ((i : ℕ) - ((j : ℕ) + 1 : ℕ) : ℝ))) *
        ℓ.toDomainSeq.layerCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le)
          (ℓ.innerΛ (j + 1) (ℓ.succ_le_k j)) +
        ℓ.toDomainSeq.layerCellCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le)
          ((C.r (j + 1) (ℓ.succ_le_k j)).enlargeSites 1
            (ℓ.innerΛ (j + 1) (ℓ.succ_le_k j)) \ ℓ.innerΛ (j + 1) (ℓ.succ_le_k j))) +
        ℓ.toDomainSeq.layerCellCount (ℓ.succ_le_k j) (A j)) ≤
    (1 / (1 - (C.L : ℝ) ^ (-β))) *
      ∑ i : Fin n, (ℓ.toDomainSeq.layerCount (ℓ.succ_le_k i) univ : ℝ) := by
  set q := (C.L : ℝ) ^ (-β)
  have hL : (1 : ℝ) < C.L := by exact_mod_cast C.one_lt_L
  have hq : 0 ≤ q := Real.rpow_nonneg (by positivity) _
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hL (neg_neg_of_pos hβ)
  set g : Fin (n + 1) → ℝ := fun i ↦
    (ℓ.toDomainSeq.layerCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le) univ : ℝ) with hg
  calc _ ≤ ∑ j : Fin n, ∑ i ∈ univ.filter (fun i : Fin (n + 1) ↦ (j : ℕ) + 1 ≤ i),
          q ^ ((i : ℕ) - ((j : ℕ) + 1)) * g i := by
        refine sum_le_sum fun j _ ↦ ?_
        -- The number `N_p(A_p)` is added to the diagonal term `i = p = j + 1`.
        have hj : j.succ ∈ univ.filter fun i : Fin (n + 1) ↦ (j : ℕ) + 1 ≤ i := by simp
        rw [← add_sum_erase _ _ hj, ← add_sum_erase _ _ hj, add_right_comm]
        refine add_le_add ?_ (sum_le_sum fun i hi ↦ ?_)
        · simp only [hg, DomainSeq.layerCount_univ, Fin.val_succ, sub_self, mul_zero, neg_zero,
            Real.rpow_zero, Nat.sub_self, pow_zero, one_mul]
          exact_mod_cast layerCount_innerΛ_add_layerCellCount_add_le_card (ℓ.succ_le_k j) (hA j)
        · have hji : (j : ℕ) + 1 ≤ i := (mem_filter.1 (mem_of_mem_erase hi)).2
          rw [← Nat.cast_sub hji, neg_mul_eq_neg_mul, Real.rpow_mul_natCast (by positivity)]
          simp only [hg, DomainSeq.layerCount_univ]
          exact h.layer_term_le (ℓ.succ_le_k j) hji (Nat.lt_succ_iff.1 i.2) hq
    _ ≤ (1 - q)⁻¹ *
          ∑ i ∈ univ.filter fun i : Fin (n + 1) ↦ ∃ j ∈ (univ : Finset (Fin n)), (j : ℕ) + 1 ≤ i,
            g i :=
        sum_sum_pow_sub_mul_le hq hq₁ (a := fun j : Fin n ↦ (j : ℕ) + 1) (g := g)
          (fun _ _ _ _ e ↦ Fin.ext (Nat.succ_injective e)) (fun i : Fin (n + 1) ↦ (i : ℕ))
          fun _ _ ↦ Nat.cast_nonneg _
    _ = _ := by
        rw [one_div, sum_filter, Fin.sum_univ_succ, ite_eq_right (by simp), zero_add]
        exact congrArg _ (sum_congr rfl fun i _ ↦ ite_eq_left ⟨i, mem_univ _, le_rfl⟩)

/-- **The first family of regular terms summed over the scales and the layers** ([WL]
`prop:large-field-weight`, the upper bound before `eq:term-majorant`): for a nested label and
`β > 0`, the double sum of the right sides of Core `eq:theorem-two` at `Ω = Λ_p^{∼-1}`, `p = j + 1`,
over the scales `1 ≤ p ≤ n` is at most `(1 - L^{-β})⁻¹ ∑_{i=1}^n #Γ_i`.  The collar
`Ω^∼ ∖ Ω` is paid at the layer `p` together with the points in `Ω` (`IsNested.layer_term_le`). -/
theorem IsNested.sum_innerΛ_layers_le (h : ℓ.IsNested) {β : ℝ} (hβ : 0 < β) :
    ∑ j : Fin n, ∑ i ∈ univ.filter (fun i : Fin (n + 1) ↦ (j : ℕ) + 1 ≤ i),
      ((C.L : ℝ) ^ (-(β * ((i : ℕ) - ((j : ℕ) + 1 : ℕ) : ℝ))) *
        ℓ.toDomainSeq.layerCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le)
          (ℓ.innerΛ (j + 1) (ℓ.succ_le_k j)) +
        ℓ.toDomainSeq.layerCellCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le)
          ((C.r (j + 1) (ℓ.succ_le_k j)).enlargeSites 1
            (ℓ.innerΛ (j + 1) (ℓ.succ_le_k j)) \ ℓ.innerΛ (j + 1) (ℓ.succ_le_k j))) ≤
    (1 / (1 - (C.L : ℝ) ^ (-β))) *
      ∑ i : Fin n, (ℓ.toDomainSeq.layerCount (ℓ.succ_le_k i) univ : ℝ) := by
  refine le_trans (sum_le_sum fun j _ ↦ ?_)
    (h.sum_innerΛ_layers_add_le hβ (A := fun _ ↦ ∅) fun _ ↦ disjoint_empty_left _)
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

end Label

end CoreLean.WilsonLoop
