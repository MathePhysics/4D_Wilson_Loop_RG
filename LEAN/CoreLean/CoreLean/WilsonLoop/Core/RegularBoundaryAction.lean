module

public import CoreLean.WilsonLoop.Core.BoundaryWeight
public import CoreLean.WilsonLoop.Proof.FirstLayerAction

/-!
# The boundary part of the counterterm

## Main statements

* `Label.HasUnitPlaquetteBound.norm_boundaryAction_le` sums the plaquette estimates
  over the layers of the boundary strip and the outer collar of `Ω`.

## References

Core `sec:regular-values`, “The counterterm by base points”, `eq:theorem-two`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop.Label

variable {C : CubeSystem} {n i j : ℕ} {ℓ : Label C n} {hj : j ≤ C.k}
  {Ω : Finset (Site C.size)} {ψ : Site C.size → ℝ}

/-- Sum the squared deviation bounds of layer `i`. The factor `(a₀/a_i)⁴`
cancels the volume of a cell, leaving `a_j/a_i` on the inside of the boundary
(Core `sec:regular-values`, “The counterterm by base points”). -/
theorem IsValueRegion.sum_boundaryWeight_le (hΩ : ℓ.IsValueRegion j hj Ω)
    (hs : ℓ.Separated) (hj₁ : 1 ≤ j) (hji : j ≤ i) (hi : i ≤ n)
    (hψ : C.IsBoundaryWeight j hj Ω ψ) {X : Finset (Site C.size)}
    (hX : ∀ x ∈ X, ψ x ≠ 0 ∧ i = ℓ.toDomainSeq.toDomSeq.sc x) :
    ∑ x ∈ X, (((C.L : ℝ) ^ ℓ.toDomainSeq.toDomSeq.sc x)⁻¹ ^ 2) ^ 2 ≤
      8 * (((C.L : ℝ) ^ (i - j))⁻¹ * ℓ.toDomainSeq.layerCount (hi.trans ℓ.ord_le) Ω +
        ℓ.toDomainSeq.layerCellCount (hi.trans ℓ.ord_le) ((C.r j hj).enlargeSites 1 Ω \ Ω)) := by
  let a := ℓ.toDomainSeq.layerCount (hi.trans ℓ.ord_le) Ω
  let b := ℓ.toDomainSeq.layerCellCount (hi.trans ℓ.ord_le) ((C.r j hj).enlargeSites 1 Ω \ Ω)
  have hc : (#X : ℝ) ≤ 8 * (C.L : ℝ) ^ j * ((C.L : ℝ) ^ i) ^ 3 * a +
      ((C.L : ℝ) ^ i) ^ 4 * b := by
    exact_mod_cast hΩ.card_boundaryWeight_le hs hj₁ hji hi hψ hX
  have he : (C.L : ℝ) ^ i = (C.L : ℝ) ^ (i - j) * (C.L : ℝ) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hji]
  refine le_trans (sum_le_sum fun x hx ↦ le_of_eq (congrArg
    (fun k : ℕ ↦ (((C.L : ℝ) ^ k)⁻¹ ^ 2) ^ 2) (hX x hx).2.symm)) ?_
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans ?_
  refine le_trans (b := 8 * (((C.L : ℝ) ^ (i - j))⁻¹ * a) + b) ?_ ?_
  · have hL : 0 < (C.L : ℝ) := by exact_mod_cast C.L_pos
    rw [he]
    apply le_of_eq
    field_simp
  · rw [mul_add]
    exact add_le_add le_rfl (le_mul_of_one_le_left (Nat.cast_nonneg b) (by norm_num))

/-- **The boundary action** (Core `sec:regular-values`, “The counterterm by base points”).
The factor `24` comes from the eight faces and the six plaquettes at a site, each
contributing half the squared deviation. -/
theorem HasUnitPlaquetteBound.norm_boundaryAction_le {N : ℕ} [NeZero N] {G : GaugeGroup N}
    {U : GField G C.size} (h : ℓ.HasUnitPlaquetteBound U) (hs : ℓ.Separated)
    (hj₁ : 1 ≤ j) (hΩ : ℓ.IsValueRegion j hj Ω) (hψ : C.IsBoundaryWeight j hj Ω ψ) :
    ‖weightedAction ψ U.toConfig‖ ≤
      24 * ∑ i ∈ univ.filter fun i : Fin (n + 1) ↦ j ≤ i,
        (((C.L : ℝ) ^ (i.val - j))⁻¹ *
            ℓ.toDomainSeq.layerCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le) Ω +
          ℓ.toDomainSeq.layerCellCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le)
            ((C.r j hj).enlargeSites 1 Ω \ Ω)) := by
  classical
  let Y := univ.filter fun x ↦ ψ x ≠ 0
  have hm (x) (hx : ψ x ≠ 0) : x ∈ ℓ.Ω j :=
    enlargeSites_subset_Ω hΩ.subset_innerΛ (Classical.byContradiction fun hn ↦ hx (hψ.outside x hn))
  let σ (x : Site C.size) : Fin (n + 1) :=
    ⟨ℓ.toDomainSeq.toDomSeq.sc x, Nat.lt_succ_of_le (ℓ.sc_le x)⟩
  have hσ : ∀ x ∈ Y, σ x ∈ univ.filter fun i : Fin (n + 1) ↦ j ≤ i :=
    fun x hx ↦ mem_filter.2 ⟨mem_univ _, ℓ.le_sc_iff.2 (hm x (mem_filter.1 hx).2)⟩
  refine (norm_plaquetteAction_le_of_plaqDev_le (fun p ↦ ψ p.1) U Y
    (fun x ↦ ((C.L : ℝ) ^ ℓ.toDomainSeq.toDomSeq.sc x)⁻¹ ^ 2) zero_le_one ?_).trans ?_
  · exact fun p hp hx ↦ ⟨mem_filter.2 ⟨mem_univ _, hx⟩, hψ.abs_le _,
      h _ (ℓ.toDomainSeq.Ω_anti hj₁ (hm _ hx)) _ _ hp⟩
  rw [← sum_fiberwise_of_maps_to hσ, show (24 : ℝ) = 3 * 1 * 8 by norm_num, mul_assoc (3 * 1 : ℝ) 8,
    mul_sum (a := (8 : ℝ))]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi ↦
    hΩ.sum_boundaryWeight_le hs hj₁ (mem_filter.1 hi).2 (Nat.lt_succ_iff.1 i.2) hψ ?_) (by norm_num)
  intro x hx
  obtain ⟨hx, he⟩ := mem_filter.1 hx
  exact ⟨(mem_filter.1 hx).2, congrArg Fin.val he.symm⟩

end CoreLean.WilsonLoop.Label
