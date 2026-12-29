module

public import CoreLean.WilsonLoop.Core.AwayFromOldPlaquettes
public import CoreLean.WilsonLoop.Core.CollarLayers
public import CoreLean.WilsonLoop.Core.LumpedActionWeights
public import CoreLean.WilsonLoop.Core.WilsonLocalComplexReal

/-!
# The distance of the far plaquettes from the old region — `prop:wilson-local-complex`, (B0)

Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `prop:wilson-local-complex`, Step B,
(B0).  The plaquettes of the weight `χ'_h` are those of `X` which are not in `W_h^{∼3}`.  In the
sequence `{Ω^Y_i}` of the complement of the old region their weighted distance from the boundary
bonds in `W_h^{∼2} \ W_h^{∼1}` is at least `½ L M R_{h+1}`, and in the outer collar of `X` it is
also at least `¼ M R_n` with the gain of the layers.  So the sum of `(a₀/a_i)⁴ e^{-δd}` over their
base points is bounded uniformly in the order `n`, though the sum of `(a₀/a_i)⁴` is not.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsSmallOld.boxHoleDist`: the lower bound `d` of the distance.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.half_mul_le_boxHoleDist`: `d ≥ ½ L M R_{h+1}`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.boxHoleDist_le_siteDist`: `d` is a lower bound.
* `CoreLean.WilsonLoop.Label.IsSmallOld.sum_spacing_pow_mul_exp_boxHoleDist_le`: the sum.

## References

* Core, `prop:wilson-local-complex` (Step B, (B0)), `lem:last-tests-supports`(iii),
  `lem:layer-gain`, `lem:distance`(ii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.Label

open Blocks

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The corners of the plaquettes of `χ'_h`** (Core, `sec:component-complex`) are within the
distance `1` of the complement of `W_h^{∼2}`. -/
theorem plaqCorners_subset_of_farWeight_ne_zero {γ : Site C.size → ℝ}
    {p : Site C.size × Fin 4 × Fin 4} (hp : p.2.1 < p.2.2)
    (h : ℓ.farWeight P.toOperationParams X γ p ≠ 0) :
    plaqCorners p.1 p.2.1 p.2.2 ⊆ siteNbhd (ℓ.oldNbhd X (P.oldOrder n) 2)ᶜ 1 := by
  refine IsSmallOld.plaqCorners_subset_siteNbhd_compl_oldNbhd hp.ne fun h₂ ↦ h ?_
  exact ite_eq_left (mem_plaquettesIn.2 ⟨hp, h₂.trans (oldNbhd_mono (by norm_num))⟩)

namespace IsSmallOld

variable (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

open Classical in
/-- **The distance `d_x` of a far plaquette based at `x` from the old region** (Core,
`prop:wilson-local-complex`, Step B, (B0)), a lower bound: `½ L M R_{h+1}` at the inner sites of
`X`, and in the outer collar the maximum of this number and `¼ M R_n + (1 - L⁻¹) RM (n - i - 1)`,
`i` the layer of `x` in `{Ω^Y_i}`. -/
def boxHoleDist (x : Site C.size) : ℝ :=
  if x ∈ ℓ.wilsonInnerSites X then (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) / 2
  else max ((C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) / 2)
    ((C.M * C.R n : ℝ) / 4 + (1 - (C.L : ℝ)⁻¹) * (((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) *
      ((n - (hX.boxHoleSeq hL 𝔫).toDomSeq.sc x - 1 : ℕ) : ℝ)))

/-- The distance `d_x` is at least `½ L M R_{h+1}`, in the outer collar too. -/
theorem half_mul_le_boxHoleDist (x : Site C.size) :
    (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) / 2 ≤ hX.boxHoleDist hL 𝔫 x := by
  unfold boxHoleDist
  split_ifs
  exacts [le_rfl, le_max_left _ _]

/-- A site of `X` which is not an inner one lies in the outer collar. -/
theorem _root_.CoreLean.WilsonLoop.Label.exists_dinf_le_of_notMem_wilsonInnerSites
    {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X) (h : x ∉ ℓ.wilsonInnerSites X) :
    ∃ y ∉ (C.pi n ℓ.ord_le).unionSites X, 2 * dinf x y ≤ C.M * C.R n * C.L ^ n + 2 := by
  by_contra! h'
  exact h (mem_wilsonInnerSites.2 ⟨hx, fun y hy ↦ by have := h' y (mem_compl.1 hy); omega⟩)

/-- **The distance of a far plaquette from the boundary bonds** (Core,
`lem:last-tests-supports`(iii), `lem:layer-gain`): from the block of a site `x` of `X` within the
distance `1` of the complement of `W_h^{∼2}` to a boundary bond in `boxHoleRim`, the weighted
distance is at least `d_x`. -/
theorem boxHoleDist_le_siteDist {x : Site C.size} (hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X)
    (hx : x ∈ siteNbhd (ℓ.oldNbhd X (P.oldOrder n) 2)ᶜ 1) {i : ℕ} (hi : i ≤ C.k)
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
      (ℓ.boxHoleRim P.toOperationParams X 𝔫.cubeTest.eMc) hi b) :
    hX.boxHoleDist hL 𝔫 x ≤ (hX.boxHoleSeq hL 𝔫).siteDist
      (SmallFieldBlocks.bc (hX.boxHoleSeq hL 𝔫).toDomSeq x) ((C.cells i hi).centre b.2) := by
  unfold boxHoleDist
  have hhalf := hX.half_mul_le_siteDist_bc_boxHoleSeq hL 𝔫 hx hb (mem_bondEnds.2 (.inl rfl))
  split_ifs with h
  · exact hhalf
  refine max_le hhalf ?_
  have hn := hX.oldOrder_lt
  refine le_siteDist_of_collar (ℓ := ℓ) (X := X) hL ?_ ?_
    (exists_dinf_le_of_notMem_wilsonInnerSites hxX h) fun y hy ↦ ?_
  · rw [hX.boxHoleSeq_Ω_of_gt hL 𝔫 (by omega)]
    exact DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n)
  · rw [hX.boxHoleSeq_Ω_of_gt hL 𝔫 hn]
    exact hX.mem_stageLocalSeq_Ω_of_collar hL 𝔫 P.depth
  · have hu : (C.cells i hi).centre b.2 ∈ ℓ.componentInterior X :=
      hX.oldNbhd_oldOrder_three_subset_componentInterior (oldNbhd_mono (by norm_num)
        (mem_sdiff.1 (mem_inter.1 (Scales.mem_bondsWithin.1 hb.mem_bondsWithin).1).1).1)
    have := distGE_componentInterior X 1 _ hu y (mem_compl.2 hy)
    omega

/-- **The number of the far plaquettes with the gain of the distance** (Core,
`prop:wilson-local-complex`, the number `𝒩ˢ_X ω`, and `lem:layer-gain`): for `8 log L ≤ δ RM`, the
sum over the sites `x` of `X` within the distance `1` of the complement of `W_h^{∼2}`

`∑_x (a₀/a_{i(x)})⁴ e^{-δd_x} ≤ 2N(100T)⁴ e^{-½δT} + L⁸(100 L M R_n)⁴ e^{-¼δMR_n}`,
`T = L M R_{h+1}`, `i(x)` the layer of `x` in `{Ω^Y_i}`. -/
theorem sum_spacing_pow_mul_exp_boxHoleDist_le {δ : ℝ}
    (hδ : 8 * Real.log C.L ≤ δ * ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ))
    {T : Finset (Site C.size)} (hT : T ⊆ (C.pi n ℓ.ord_le).unionSites X ∩
      siteNbhd (ℓ.oldNbhd X (P.oldOrder n) 2)ᶜ 1) :
    ∑ x ∈ T, (C.spacing 0 / C.spacing ((hX.boxHoleSeq hL 𝔫).toDomSeq.sc x)) ^ 4 *
        Real.exp (-(δ * hX.boxHoleDist hL 𝔫 x)) ≤
      2 * P.depth * (100 * (C.L * C.M * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 *
          Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1) / 2))) +
        C.L ^ 8 * (100 * (C.L * C.M * C.R n)) ^ 4 * Real.exp (-(δ * (C.M * C.R n / 4))) := by
  classical
  have hδ₀ : 0 ≤ δ := by
    have hpos : (0 : ℝ) < (27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) := by
      exact_mod_cast Nat.mul_pos (by norm_num) (pow_pos C.L_pos _)
    have := Real.log_nonneg (show (1 : ℝ) ≤ C.L by exact_mod_cast C.L_pos)
    exact nonneg_of_mul_nonneg_left (by linarith) hpos
  have hn := hX.oldOrder_lt
  have hTX {x} (hx : x ∈ T) := (mem_inter.1 (hT hx)).1
  have hTW {x} (hx : x ∈ T) := (mem_inter.1 (hT hx)).2
  rw [← sum_filter_add_sum_filter_not T (· ∈ ℓ.wilsonInnerSites X)]
  refine add_le_add ?_ ?_
  · -- the inner sites
    have hsum : ∑ x ∈ T with x ∈ ℓ.wilsonInnerSites X,
        (C.spacing 0 / C.spacing ((hX.boxHoleSeq hL 𝔫).toDomSeq.sc x)) ^ 4 ≤
          2 * P.depth * (100 * (C.L * C.M * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 := by
      refine hX.sum_spacing_pow_le (fun x hx ↦ ?_) (fun x _ ↦ ?_) fun x hx i hi h ↦ ?_
      · obtain ⟨hx, -⟩ := mem_filter.1 hx
        exact mem_sdiff.2 ⟨hTX hx, fun h ↦ mem_compl.1 (hX.siteNbhd_compl_oldNbhd_two_subset
          (hTW hx)) (oldNbhd_mono zero_le_one h)⟩
      · refine DomainSeq.le_of_mem_Ω (D := hX.boxHoleSeq hL 𝔫) ?_
          (((hX.boxHoleSeq hL 𝔫).toDomSeq.mem_iff x _).2 le_rfl)
        rw [hX.boxHoleSeq_Ω_of_gt hL 𝔫 (by omega)]
        exact DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n)
      · obtain ⟨hx, hxi⟩ := mem_filter.1 hx
        exact ((hX.boxHoleSeq hL 𝔫).toDomSeq.mem_iff x i).1 ((hX.mem_boxHoleSeq_Ω_iff hL 𝔫
          (siteNbhd_mono Subset.rfl (Nat.one_le_pow _ _ C.L_pos) (hTW hx))).2
            (hX.mem_stageLocalSeq_Ω_of_mem_wilsonInnerSites hL 𝔫 hi hxi h))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le)
    rw [sum_mul]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [boxHoleDist, ite_eq_left (mem_filter.1 hx).2]
  · -- the outer collar
    have hterm (x) (hx : x ∉ ℓ.wilsonInnerSites X) :
        Real.exp (-(δ * hX.boxHoleDist hL 𝔫 x)) ≤
          ((C.L : ℝ) ^ (4 * (n - (hX.boxHoleSeq hL 𝔫).toDomSeq.sc x - 2)))⁻¹ *
            Real.exp (-(δ * (C.M * C.R n / 4))) := by
      set k := n - (hX.boxHoleSeq hL 𝔫).toDomSeq.sc x
      have hL₂ : (2 : ℝ) ≤ C.L := by exact_mod_cast (by omega : 2 ≤ C.L)
      have hinv : (C.L : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [one_div]
        exact inv_anti₀ two_pos hL₂
      have hlog : 0 ≤ Real.log C.L := Real.log_nonneg (by linarith)
      have hk : ((k - 2 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      have hk₀ : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hpow : ((C.L : ℝ) ^ (4 * (k - 2)))⁻¹ =
          Real.exp (-((4 * (k - 2) : ℕ) * Real.log C.L)) := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by linarith)]
      rw [boxHoleDist, ite_eq_right hx, hpow, ← Real.exp_add]
      refine (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (le_max_right _ _)
        hδ₀))).trans (Real.exp_le_exp.2 ?_)
      have h₁ : 4 * Real.log C.L * ((k - 1 : ℕ) : ℝ) ≤ δ * ((1 - (C.L : ℝ)⁻¹) *
          (((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ))) := by
        have h₂ : 4 * Real.log C.L ≤
            (1 - (C.L : ℝ)⁻¹) * (δ * ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ)) := by
          nlinarith
        calc _ ≤ (1 - (C.L : ℝ)⁻¹) * (δ * ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ)) *
              ((k - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right h₂ hk₀
          _ = _ := by ring
      have h₃ := mul_le_mul_of_nonneg_left hk (mul_nonneg (zero_le_four (α := ℝ)) hlog)
      push_cast at h₁ ⊢
      linarith
    refine le_trans (sum_le_sum fun x hx ↦ (mul_le_mul_of_nonneg_left
      (hterm x (mem_filter.1 hx).2) (pow_nonneg (div_nonneg (C.spacing_pos _).le
        (C.spacing_pos _).le) _)).trans_eq (mul_assoc _ _ _).symm) ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hX.sum_spacing_pow_mul_inv_le
      (fun x hx ↦ hTX (mem_filter.1 hx).1) _) (Real.exp_pos _).le

end IsSmallOld

end CoreLean.WilsonLoop.Label
