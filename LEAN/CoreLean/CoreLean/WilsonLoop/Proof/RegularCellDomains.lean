module

public import CoreLean.WilsonLoop.Core.LowerCells
public import CoreLean.WilsonLoop.Core.RegularCellSum
public import CoreLean.WilsonLoop.Proof.CellSmooth

/-!
# The domains of a cell in the first regular family

## Main definitions

* `RegularFamily.localCellSum` retains the near terms when the layer is at least two
  scales above the base points. In the first two layers it retains only the counterterm.

## Main statements

* `Label.nearDomains_eq_cellDomains` identifies the domains in Core `lem:cell-smooth`.
* `RegularFamily.localCellSum_eq_nearCellSum` changes to the gauge of the smooth pair.
* `RegularFamily.norm_cellSum_sub_localCellSum_le` bounds the discarded terms.

## Implementation notes

The domain estimate uses `polyExpSup` so that one can take `i₀ = 1`. The factor
`(8L)⁵` includes both the rounding of `D_*` and the loss `L⁵` in the crude bound.

## References

Core `sec:regular-values`, “Near scale j”, “Near and far domains”, “The near part”,
`eq:domain-sum`, `eq:cell-smooth`, `def:lower-cells`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open CubeGrid

variable {C : CubeSystem} {n i j N : ℕ} {ℓ : Label C n} {hj : j ≤ C.k}
  {b : (C.pi j hj).Idx}

namespace Label

/-- A cell included in a layer has that layer index (Core `def:lower-cells`). -/
theorem cellLayer_eq_of_mem_inner {Ω : Finset (Site C.size)} (hi : i ≤ n)
    (hb : b ∈ (C.pi j hj).inner (layerOf ℓ.Ω n Ω i)) : ℓ.cellLayer hj b = i := by
  rw [ℓ.layerOf_eq hi] at hb
  obtain ⟨hx, hx'⟩ := mem_sdiff.1 (mem_inter.1 (mem_inner.1 hb (centre_mem_sites b))).2
  exact le_antisymm (Nat.le_of_not_gt fun h ↦ hx' (ℓ.toDomainSeq.Ω_anti h centre_mem_Ω_cellLayer))
    (Nat.le_of_not_gt fun h ↦ centre_notMem_Ω h hx)

/-- For a cell at least two scales below its layer, the restriction to `Λ_j` removes
no near domain (Core `sec:regular-values`, “Near and far domains”). -/
theorem nearDomains_eq_cellDomains (hb : j + 2 ≤ ℓ.cellLayer hj b) {z : (C.cells j hj).Idx}
    (hz : z ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites b)) :
    ℓ.nearDomains hj b z = (C.pi j hj).cellDomains b (ℓ.cellReach hj b) := by
  ext X
  have he := mem_cellDomains (D := ℓ.cellReach hj b) (X := X) (mem_pointsIn.1 hz)
  rw [mem_nearDomains, he]
  exact ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.2⟩, fun h ↦
    ⟨h.1, h.2.1, (unionSites_subset_cellBox (he.mpr h)).trans (lowerCellCube_subset_Λ hb), h.2.2⟩⟩

/-- The exponential tail at the rounded reach is bounded by a multiple of `h⁵` for
`h = L^{-(i-j)}`. This includes the two scales with reach zero (Core `eq:theorem-two`). -/
theorem exp_neg_cellReach_le {δ : ℝ} (hδ : 0 < δ) (ℓ : Label C n) (hj : j ≤ C.k)
    (b : (C.pi j hj).Idx) :
    Real.exp (-(δ * ℓ.cellReach hj b)) ≤
      (8 * (C.L : ℝ)) ^ 5 * polyExpSup 5 δ * (((C.L : ℝ) ^ (ℓ.cellLayer hj b - j))⁻¹) ^ 5 := by
  have h : C.L ^ (ℓ.cellLayer hj b - j) ≤ 8 * C.L * (1 + ℓ.cellReach hj b) := by
    rw [cellReach]
    split_ifs with hi
    · have hD : C.L ^ (ℓ.cellLayer hj b - j - 1) ≤
          8 * (1 + C.L ^ (ℓ.cellLayer hj b - j - 1) / 8) := by omega
      rw [mul_comm 8 C.L, mul_assoc, ← pow_sub_one_mul (show ℓ.cellLayer hj b - j ≠ 0 by omega)]
      exact (mul_comm _ _).le.trans (Nat.mul_le_mul_left _ hD)
    · have ht := Nat.pow_le_pow_right C.L_pos (show ℓ.cellLayer hj b - j ≤ 1 by omega)
      rw [pow_one] at ht
      omega
  have h' : (C.L : ℝ) ^ (ℓ.cellLayer hj b - j) ≤ 8 * C.L * (1 + (ℓ.cellReach hj b : ℝ)) :=
    by exact_mod_cast h
  have hL : 0 < (C.L : ℝ) := by exact_mod_cast C.L_pos
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h' 5)
    (Real.exp_pos _).le).trans ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (one_add_pow_mul_exp_le_polyExpSup _ hδ (by positivity))
    (by positivity)

end Label

/-- Uniform coefficient of `M⁴ h⁵` from the domains of a cell (Core `eq:domain-sum`,
`sec:regular-values`), including both configurations. -/
noncomputable def regularTailBound (L : ℕ) (E₀ κ : ℝ) : ℝ :=
  2 * (E₀ * ((8 * (L : ℝ)) ^ 5 * polyExpSup 5 (κ - kappaC)) * PolymerGrid.D7)

theorem regularTailBound_nonneg {E₀ κ : ℝ} (L : ℕ) (h₀ : 0 ≤ E₀) (hκ : kappaC < κ) :
    0 ≤ regularTailBound L E₀ κ := by
  have := zero_le_one.trans (one_le_polyExpSup 5 (sub_pos.2 hκ))
  have := PolymerGrid.D7_pos
  unfold regularTailBound
  positivity

namespace RegularFamily

variable {G : GaugeGroup N} {a β : ℝ} {hG : G.LieInput} {U : Config N C.size}
  {E : RegularFamily N (C.pi j hj) (C.cells j hj)}

/-- The part of `Δ(□)` left after the domain bound (Core `sec:regular-values`). -/
noncomputable def localCellSum (E : RegularFamily N (C.pi j hj) (C.cells j hj))
    (a : ℝ) (hG : G.LieInput) (β : ℝ) (ℓ : Label C n) (b : (C.pi j hj).Idx)
    (U : Config N C.size) : ℂ :=
  ∑ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites b),
    ((if j + 2 ≤ ℓ.cellLayer hj b then
      ∑ X ∈ ℓ.nearDomains hj b z, (E X (PairOn.ofCurrent a hG _ U) z - E X .trivial z)
      else 0) - (β : ℂ) * weightedAction ((C.cells j hj).hat z) U)

/-- Near scale `j` only the counterterm remains (Core `sec:regular-values`, “Near scale j”). -/
theorem localCellSum_of_lt (hb : ℓ.cellLayer hj b < j + 2) :
    E.localCellSum a hG β ℓ b U =
      -((β : ℂ) * ∑ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites b),
        weightedAction ((C.cells j hj).hat z) U) := by
  simp only [localCellSum, ite_eq_right hb.not_ge, zero_sub, sum_neg_distrib, mul_sum]

/-- Read the near domains in the gauge of Core `lem:cell-smooth` when its two readings agree.
The action sees the same plaquettes in the restriction (Core `eq:cell-smooth`). -/
theorem localCellSum_eq_nearCellSum (hb : j + 2 ≤ ℓ.cellLayer hj b)
    (u : Site C.size → G.carrier)
    (he : ∀ X ∈ Cubes.domains (C.pi j hj).num, ∀ hX :
        (C.pi j hj).unionSites X ⊆ ℓ.lowerCellCube hj b,
      ∀ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites X),
        E X (((PairOn.ofCurrent a hG (ℓ.lowerCellCube hj b) U).gauge fun x ↦
            u x).interiorPart.restrict
          hX) z = E X (PairOn.ofCurrent a hG _ U) z) :
    E.localCellSum a hG β ℓ b U = E.nearCellSum β b (ℓ.cellReach hj b)
      (PairOn.ofCurrent a hG (ℓ.lowerCellCube hj b) U) u := by
  unfold localCellSum nearCellSum
  refine sum_congr rfl fun z hz ↦ ?_
  rw [ite_eq_left hb, Label.nearDomains_eq_cellDomains hb hz, ← sum_attach]
  refine congrArg₂ (· - ·) (sum_congr rfl fun X _ ↦ ?_) (congrArg _ ?_)
  · have h := (mem_cellDomains (mem_pointsIn.1 hz)).1 X.property
    exact congrArg (· - E X .trivial z) (he _ (Cubes.mem_domains.2 h.1)
      (unionSites_subset_cellBox X.property) z (mem_pointsIn.2 h.2.1)).symm
  · exact (weightedAction_congr_of_bondsIn (PairOn.toConfig_ofConfig U _)
      fun _ hx μ ν _ ↦ Label.plaqCorners_subset_lowerCellCube (mem_pointsIn.1 hz) hx μ ν).symm

variable {𝔘 : PairSets N (C.pi j hj)} {κ E₀ : ℝ}

/-- Core `eq:domain-sum` at a base point for any part of the sum with `d_j(X) ≥ D`.
Taking `D = 0` gives the crude bound. -/
theorem IsRegular.norm_sum_baseDomains_le (hE : E.IsRegular G 𝔘 E₀ κ)
    (hκ : kappaC ≤ κ) (h₀ : 0 ≤ E₀) {V : Config N C.size}
    (hV : ∀ X ∈ Cubes.domains (C.pi j hj).num, (C.pi j hj).unionSites X ⊆ ℓ.Λ j →
      PairOn.ofCurrent a hG _ V ∈ 𝔘 X)
    {z : (C.cells j hj).Idx} {s : Finset (Finset (C.pi j hj).Idx)} {D : ℝ}
    (hs : s ⊆ ℓ.baseDomains hj z) (hd : ∀ X ∈ s, D ≤ (C.pi j hj).linSize X) :
    ‖∑ X ∈ s, E X (PairOn.ofCurrent a hG _ V) z‖ ≤
      E₀ * Real.exp (-((κ - kappaC) * D)) * PolymerGrid.D7 := by
  let π := C.pi j hj
  have hsum : ∑ X ∈ s, Real.exp (-(kappaC * π.linSize X)) ≤ PolymerGrid.D7 := by
    refine le_trans ?_ (π.sum_exp_neg_linSize_le_D7 le_rfl (π.cubeOf ((C.cells j hj).centre z)))
    refine sum_le_sum_of_subset_of_nonneg (fun X hx ↦ ?_) fun _ _ _ ↦ (Real.exp_pos _).le
    obtain ⟨hX, hz, -⟩ := mem_filter.1 (hs hx)
    exact mem_filter.2 ⟨hX, mem_unionSites.1 (mem_pointsIn.1 hz)⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity :
    0 ≤ E₀ * Real.exp (-((κ - kappaC) * D))))
  rw [mul_sum]
  refine norm_sum_le_of_le _ fun X hx ↦ ?_
  obtain ⟨hX, hz, hΛ⟩ := mem_filter.1 (hs hx)
  refine (hE.norm_le _ hX _ hz _ (hV X hX hΛ)).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
    linarith [mul_le_mul_of_nonneg_left (hd X hx) (sub_nonneg.2 hκ)])) h₀

variable [NeZero N]

/-- **The discarded domains of a cell** (Core `sec:regular-values`, “Near scale j” and
“Near and far domains”). Their sum costs at most `2 E₀ c_dom M⁴ exp(-(κ-κ_c)D_*)`
including the value at the identity. -/
theorem IsRegular.norm_cellSum_sub_localCellSum_le (hE : E.IsRegular G 𝔘 E₀ κ)
    (hκ : kappaC ≤ κ) (h₀ : 0 ≤ E₀)
    (hU : ∀ X ∈ Cubes.domains (C.pi j hj).num, (C.pi j hj).unionSites X ⊆ ℓ.Λ j →
      ∀ V ∈ ({U, 1} : Set _), PairOn.ofCurrent a hG _ V ∈ 𝔘 X)
    (β : ℝ) (b : (C.pi j hj).Idx) :
    ‖E.cellSum a hG β (ℓ.Λ j) ((C.pi j hj).sites b) U -
      E.cellSum a hG β (ℓ.Λ j) ((C.pi j hj).sites b) 1 - E.localCellSum a hG β ℓ b U‖ ≤
      (C.M : ℝ) ^ 4 * (2 * (E₀ * Real.exp (-((κ - kappaC) * ℓ.cellReach hj b)) *
        PolymerGrid.D7)) := by
  have hcard : #((C.cells j hj).pointsIn ((C.pi j hj).sites b)) = C.M ^ 4 := by
    rw [← unionSites_singleton, card_pointsIn_unionSites (CubeSystem.cells_side_dvd_pi hj),
      card_singleton, one_mul, CubeSystem.pi_side, Scales.cells_side,
      Nat.mul_div_cancel _ (pow_pos C.L_pos _)]
  rw [cellSum_sub_cellSum_one, localCellSum, ← sum_sub_distrib,
    ← Nat.cast_pow, ← hcard, ← nsmul_eq_mul, ← sum_const]
  refine norm_sum_le_of_le _ fun z _ ↦ ?_
  rw [sub_sub_sub_cancel_right]
  let p (X : Finset (C.pi j hj).Idx) :=
    j + 2 ≤ ℓ.cellLayer hj b ∧ (C.pi j hj).linSize X ≤ ℓ.cellReach hj b
  let s := (ℓ.baseDomains hj z).filter (fun X ↦ ¬p X)
  have hd : ∀ X ∈ s, (ℓ.cellReach hj b : ℝ) ≤ (C.pi j hj).linSize X := by
    intro X hx
    by_cases hb : j + 2 ≤ ℓ.cellLayer hj b
    · exact (lt_of_not_ge fun h ↦ (mem_filter.1 hx).2 ⟨hb, h⟩).le
    · rw [Label.cellReach, ite_eq_right hb, Nat.cast_zero]
      exact linSize_nonneg _
  have hn : (ℓ.baseDomains hj z).filter p =
      if j + 2 ≤ ℓ.cellLayer hj b then ℓ.nearDomains hj b z else ∅ := by
    by_cases hb : j + 2 ≤ ℓ.cellLayer hj b <;> simp [p, hb, Label.nearDomains]
  have hsplit (V : Config N C.size) :=
    sum_filter_add_sum_filter_not (ℓ.baseDomains hj z) p
      (fun X ↦ E X (PairOn.ofCurrent a hG _ V) z)
  have hv (V) (hV : V ∈ ({U, 1} : Set _)) :=
    hE.norm_sum_baseDomains_le hκ h₀ (fun X hx hΛ ↦ hU X hx hΛ V hV) (filter_subset _ _) hd
  rw [two_mul]
  refine le_trans (le_of_eq (congrArg norm ?_))
    ((norm_sub_le _ _).trans (add_le_add (hv U (by simp)) (hv 1 (by simp))))
  unfold sumIn
  change (∑ X ∈ ℓ.baseDomains hj z, _) - (∑ X ∈ ℓ.baseDomains hj z, _) - _ = _
  rw [← hsplit U, ← hsplit 1, hn]
  split_ifs <;> simp only [sum_empty, PairOn.ofCurrent_one, sum_sub_distrib] <;> abel

/-- Add the far domains to the local part with no loss of the exponent `4 + β'`
(Core `sec:regular-values`, “The near part”). -/
theorem IsRegular.norm_cellSum_sub_le (hE : E.IsRegular G 𝔘 E₀ κ)
    (hκ : kappaC < κ) (h₀ : 0 ≤ E₀)
    (hU : ∀ X ∈ Cubes.domains (C.pi j hj).num, (C.pi j hj).unionSites X ⊆ ℓ.Λ j →
      ∀ V ∈ ({U, 1} : Set _), PairOn.ofCurrent a hG _ V ∈ 𝔘 X)
    {B β' : ℝ} (hβ : β' ≤ 1) (hb : ℓ.cellLayer hj b = i)
    (hl : ‖E.localCellSum a hG β ℓ b U‖ ≤
      B * (C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ (i - j))⁻¹ ^ (4 + β')) :
    ‖E.cellSum a hG β (ℓ.Λ j) ((C.pi j hj).sites b) U -
      E.cellSum a hG β (ℓ.Λ j) ((C.pi j hj).sites b) 1‖ ≤
      (regularTailBound C.L E₀ κ + B) * (C.M : ℝ) ^ 4 *
        ((C.L : ℝ) ^ (i - j))⁻¹ ^ (4 + β') := by
  have hL : 1 ≤ (C.L : ℝ) := by exact_mod_cast C.L_pos
  have hD := PolymerGrid.D7_pos
  have hd := ℓ.exp_neg_cellReach_le (sub_pos.2 hκ) hj b
  rw [hb] at hd
  have hh : (((C.L : ℝ) ^ (i - j))⁻¹) ^ 5 ≤ ((C.L : ℝ) ^ (i - j))⁻¹ ^ (4 + β') := by
    rw [← Real.rpow_ofNat]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ hL)) (by linarith)
  rw [add_mul, add_mul]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add
    ((hE.norm_cellSum_sub_localCellSum_le hκ.le h₀ hU β b).trans ?_) hl)
  have hδ := zero_le_one.trans (one_le_polyExpSup 5 (sub_pos.2 hκ))
  have htail := hd.trans (mul_le_mul_of_nonneg_left hh (by positivity))
  unfold regularTailBound
  calc
    _ ≤ (C.M : ℝ) ^ 4 * (2 * (E₀ * ((8 * (C.L : ℝ)) ^ 5 *
        polyExpSup 5 (κ - kappaC) * ((C.L : ℝ) ^ (i - j))⁻¹ ^ (4 + β')) * PolymerGrid.D7)) := by
      gcongr
    _ = _ := by ring

end RegularFamily

end CoreLean.WilsonLoop
