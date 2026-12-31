module

public import CoreLean.WilsonLoop.Proof.HistoryTermMajorant

/-!
# Boundary cost of a stopping term — [WL] `eq:term-majorant`

## Main statements

* `CoreTerm.IsDensityTerm.two_mul_norm_boundaryPart_le_sum` bounds twice the norm of the
  boundary part by the sum of the boundary costs of all final components.
* `StepFrame.Run.re_boundaryPart_le_sum` gives the boundary field of
  `StepFrame.HasComponentEstimates` on the last density.
* `StepFrame.Run.hasPointwiseMajorant_of_regular_action` leaves the regular and action
  estimates for the pointwise majorant.

## Implementation notes

For each nonvanishing boundary term, choose a site near its domain in the large-field
region at its own scale. Its final component supplies the cubes for the count at the
support layer. Different components can count the same domain. Positivity permits this
overlap, and there is no smallness or age restriction on the components.

## References

* [WL] `lem:regions`, upper bound in `prop:large-field-weight`, `eq:term-majorant`.
* Core `def:density`, `def:other-terms`, `eq:countable`, `def:relative-factor`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop

namespace CoreTerm

open Cubes CubeGrid

section

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {t : CoreTerm C G n}

/-- The cubes of `πᵢ` in the two-layer enlargement used in Core `def:relative-factor`.
The index `i : Fin n` represents scale `i + 1`. -/
private def boundaryCostCubes (t : CoreTerm C G n) (X : t.label.largeComponents) (i : Fin n) :
    Finset (C.pi (i + 1) (t.label.succ_le_k i)).Idx :=
  refine (C.pi (i + 1) (t.label.succ_le_k i)) (C.r (i + 1) (t.label.succ_le_k i))
    (enlargeIter 2 (rCubes (t.label.succ_le_k i) (t.label.Z (i + 1) ∩ t.componentSites X)))

/-- The multiplicity of the refinement in Core `def:relative-factor` is `Rᵢ⁴`. -/
private theorem card_boundaryCostCubes (X : t.label.largeComponents) (i : Fin n) :
    (#(t.boundaryCostCubes X i) : ℝ) =
      (C.R (i + 1) : ℝ) ^ 4 *
        #(enlargeIter 2 (rCubes (t.label.succ_le_k i)
          (t.label.Z (i + 1) ∩ t.componentSites X))) := by
  have hi := t.label.succ_le_k i
  have hside : (C.r (i + 1) hi).side =
      C.R (i + 1) * (C.pi (i + 1) hi).side := by
    rw [C.r_side, C.pi_side]
    ac_rfl
  rw [boundaryCostCubes, card_refine (C.pi_side_dvd_r hi), hside,
    Nat.mul_div_cancel _ (C.pi (i + 1) hi).side_pos, Nat.cast_mul, Nat.cast_pow, mul_comm]

/-- A boundary domain meets the one-layer enlargement of the large-field region
(Core `def:other-terms`). The nearby site need not be in any prescribed component. -/
private theorem exists_near_of_mem_boundaryDomains {ℓ : Label C n} {j : Fin n}
    {Y : Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx} (hY : Y ∈ ℓ.boundaryDomains j) :
    ∃ x ∈ (C.pi (j + 1) (ℓ.succ_le_k j)).unionSites Y, ∃ z ∈ ℓ.Z (j + 1),
      Near 1 ((C.r (j + 1) (ℓ.succ_le_k j)).cubeOf z)
        ((C.r (j + 1) (ℓ.succ_le_k j)).cubeOf x) := by
  obtain ⟨x, hx, hxZ⟩ := not_disjoint_iff.1 (Label.not_disjoint_of_mem_boundaryDomains hY)
  obtain ⟨Q, hQ, hQx⟩ := mem_enlargeIter.1 (mem_unionSites.1 hxZ)
  obtain ⟨z, hzQ, hz⟩ := not_subset.1 fun h ↦ mem_compl.1 hQ (mem_inner.2 h)
  rw [← mem_sites.1 hzQ] at hQx
  exact ⟨x, hx, z, mem_compl.2 hz, hQx⟩

/-- At the layer of Core `eq:countable`, the domain is counted at a cube charged to
a final component, by the nesting of the regions in [WL] `lem:regions`(i). -/
private theorem exists_countsBoundary {j : Fin n}
    {Y : Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx}
    (hY : Y ∈ t.label.boundaryDomains j) (hv : ¬ (t.bFamily j).VanishesAt Y) :
    ∃ (X : t.label.largeComponents) (i : Fin n), ∃ Δ ∈ t.boundaryCostCubes X i,
      (j : ℕ) + 1 ≤ i + 1 ∧ t.CountsBoundary (i + 1) (t.label.succ_le_k i) Δ j Y := by
  obtain ⟨x, hx, z, hz, hzx⟩ := exists_near_of_mem_boundaryDomains hY
  have hz' := t.label.Z_mono j.isLt hz
  let X : t.label.largeComponents := ⟨t.label.compAt z, Label.compAt_mem_largeComponents hz'⟩
  have hzX : z ∈ t.componentSites X := Label.mem_unionSites_compAt hz'
  -- The counting layer is positive, even if the support has no site in any Ω.
  let m := t.label.layerIndex ((t.bFamily j).support Y) (j + 1)
  have hjm : (j : ℕ) + 1 ≤ m := le_max_right _ _
  have hmn : m ≤ n := max_le (t.label.topLayer_le _) j.isLt
  obtain ⟨i, hm⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  rw [hm] at hjm hmn
  have hi : i + 1 ≤ C.k := hmn.trans t.label.ord_le
  have hcov := cubeOf_mem_cover (C.pi_side_dvd_pi_of_le hjm hi) hx
  refine ⟨X, ⟨i, hmn⟩, (C.pi (i + 1) hi).cubeOf x, ?_, hjm, hY, hv, hm, hcov⟩
  have hd := C.r_side_dvd_r_of_le hjm hi
  have hnear := Near.parent hd hzx
  rw [parent_cubeOf hd, parent_cubeOf hd] at hnear
  apply mem_refine.2
  rw [parent_cubeOf (C.pi_side_dvd_r hi)]
  refine mem_enlargeIter.2 ⟨(C.r (i + 1) hi).cubeOf z, ?_, hnear.mono one_le_two⟩
  exact mem_filter.2 ⟨mem_univ _, not_disjoint_iff.2
    ⟨z, mem_unionSites.2 (mem_singleton_self _), mem_inter.2 ⟨t.label.Z_mono hjm hz, hzX⟩⟩⟩

open Classical in
/-- Cover the nonvanishing domains by the counts of Core `eq:countable`.
Including relic domains can only increase these sums. -/
private theorem sum_boundary_le_sum_boundaryCount (t : CoreTerm C G n) :
    (∑ j : Fin n, ∑ Y ∈ t.label.boundaryDomains j with ¬ (t.bFamily j).VanishesAt Y,
      Real.exp (-(kappaC + 1) * (C.pi (j + 1) (t.label.succ_le_k j)).linSize Y)) ≤
    ∑ X : t.label.largeComponents, ∑ i : Fin n, ∑ Δ ∈ t.boundaryCostCubes X i,
      t.boundaryCount (i + 1) (t.label.succ_le_k i) Δ := by
  -- Group the covering triples before interchanging their sum with the sum over j.
  rw [sum_congr rfl (fun X _ ↦ sum_sigma' _ (t.boundaryCostCubes X)
    (fun i Δ ↦ t.boundaryCount (i + 1) (t.label.succ_le_k i) Δ))]
  conv_rhs =>
    rw [sum_sigma']
    unfold boundaryCount
    rw [sum_comm]
  refine sum_le_sum fun j _ ↦ sum_le_sum_sum_of_cover (fun _ ↦ (Real.exp_pos _).le) ?_
  intro Y hY
  obtain ⟨hY, hv⟩ := mem_filter.1 hY
  obtain ⟨X, i, Δ, hΔ, hji, hcount⟩ := exists_countsBoundary hY hv
  refine ⟨⟨X, i, Δ⟩, mem_sigma.2 ⟨mem_univ _, mem_sigma.2 ⟨mem_univ _, hΔ⟩⟩, ?_⟩
  exact mem_filter.2 ⟨(mem_filter.1 hY).1, hji, Or.inl hcount⟩

end

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
  {D : DensityCouplings N C} {Sp : DensitySpaces N C}

/-- The factor `104⁴` in Core `def:relative-factor` allows the bound of
`eq:countable` to be used twice on each cube. -/
private theorem sum_boundaryCount_le_boundaryCost (hc : t.HasCountableBoundaryTerms)
    (hB : 0 ≤ c.B₀) (X : t.label.largeComponents) :
    2 * (c.B₀ * ∑ i : Fin n, ∑ Δ ∈ t.boundaryCostCubes X i,
      t.boundaryCount (i + 1) (t.label.succ_le_k i) Δ) ≤
    t.boundaryCost c (t.componentSites X) := by
  have hcoeff : 2 * (c.B₀ * (2 * PolymerGrid.D7)) ≤
      2 * 104 ^ 4 * PolymerGrid.D7 * c.B₀ := by
    linarith only [mul_nonneg PolymerGrid.D7_pos.le hB]
  rw [boundaryCost, mul_sum, mul_sum, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← card_boundaryCostCubes X i]
  have hcount := sum_le_sum fun Δ (_ : Δ ∈ t.boundaryCostCubes X i) ↦ hc (i + 1) i.isLt Δ
  rw [sum_const, nsmul_eq_mul, mul_comm] at hcount
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcount hB) zero_le_two).trans ?_
  rw [← mul_assoc c.B₀, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)

open Classical in
/-- On the support of a density term, drop the vanishing domains and use the rate
of Core `eq:countable` in the bound of `def:other-terms`(ii). -/
private theorem IsDensityTerm.norm_boundaryPart_le_sum (ht : t.IsDensityTerm c D Sp)
    (hB : 0 ≤ c.B₀) (hκ : kappaC + 1 ≤ c.κ) (x : t.Field) (hx : t.integrand x ≠ 0) :
    ‖t.action.boundaryPart t.label (C.spacing 0) c.hG (t.backgroundConfig x)
      (t.fluct x) (t.pending x) (t.boundaryField x)‖ ≤
    c.B₀ * ∑ j : Fin n, ∑ Y ∈ t.label.boundaryDomains j with ¬ (t.bFamily j).VanishesAt Y,
      Real.exp (-(kappaC + 1) * (C.pi (j + 1) (t.label.succ_le_k j)).linSize Y) := by
  obtain ⟨hh, -, hχ⟩ := ht.integrand_ne_zero_iff.mp hx
  have hmem := (ht.backgroundIn x hh hχ).boundary
  simp_rw [mul_sum, sum_filter]
  refine TermAction.norm_boundaryPart_le ?_ hmem
  intro j Y hY F p u hu
  dsimp only
  split_ifs with hv
  case pos => exact (norm_eq_zero.mpr (hv F p u hu)).le
  obtain ⟨_, hb, -⟩ := ht.boundary j
  refine (hb.norm_le Y hY F p u hu).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB)
  exact mul_le_mul_of_nonneg_right (neg_le_neg hκ)
    ((C.pi (j + 1) (t.label.succ_le_k j)).linSize_nonneg Y)

/-- **Boundary cost on the whole label** ([WL] `prop:large-field-weight`,
`eq:term-majorant`). Core `eq:countable` charges twice the norm of the boundary part
to the sum of the costs of Core `def:relative-factor` over all final components. -/
theorem IsDensityTerm.two_mul_norm_boundaryPart_le_sum (ht : t.IsDensityTerm c D Sp)
    (hc : t.HasCountableBoundaryTerms) (hB : 0 ≤ c.B₀) (hκ : kappaC + 1 ≤ c.κ)
    (x : t.Field) (hx : t.integrand x ≠ 0) :
    2 * ‖t.action.boundaryPart t.label (C.spacing 0) c.hG (t.backgroundConfig x)
      (t.fluct x) (t.pending x) (t.boundaryField x)‖ ≤
    ∑ X : t.label.largeComponents, t.boundaryCost c (t.componentSites X) := by
  have h := (ht.norm_boundaryPart_le_sum hB hκ x hx).trans
    (mul_le_mul_of_nonneg_left t.sum_boundary_le_sum_boundaryCount hB)
  refine (mul_le_mul_of_nonneg_left h zero_le_two).trans ?_
  rw [mul_sum, mul_sum]
  exact sum_le_sum fun X _ ↦ sum_boundaryCount_le_boundaryCost hc hB X

end CoreTerm

namespace StepFrame.Run

open scoped ENNReal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  {n : ℕ} {Φ : StepFrame C G}
  {op : ℕ → ROperationParams} {hL : 28 ≤ C.L} {s₀ : LumpedNumbers} {K : StepConsts G}
  {hn : n ≤ C.k} (𝓡 : Φ.Run op hL s₀ K n hn) (i : 𝓡.last.density.Index)

/-- The boundary estimate in [WL] `eq:term-majorant` for the last density.
Its countability is part of Core `thm:step-density`. -/
theorem re_boundaryPart_le_sum (hB : 0 ≤ Φ.c.B₀) (hκ : kappaC + 1 ≤ Φ.c.κ) :
    ∀ x, (𝓡.last.density.term i).integrand x ≠ 0 →
      ((𝓡.last.density.term i).action.boundaryPart (𝓡.last.density.term i).label
        (C.spacing 0) Φ.c.hG ((𝓡.last.density.term i).backgroundConfig x)
        ((𝓡.last.density.term i).fluct x) ((𝓡.last.density.term i).pending x)
        ((𝓡.last.density.term i).boundaryField x)).re ≤
      ∑ X : (𝓡.last.density.term i).label.largeComponents,
        (𝓡.last.density.term i).boundaryCost Φ.c ((𝓡.last.density.term i).componentSites X) := by
  intro x hx
  have hs := (𝓡.after_isConstructed n le_rfl).isStepDensity
  have hb := (hs.isDensity.term i).two_mul_norm_boundaryPart_le_sum (hs.countable i) hB hκ x hx
  exact (Complex.re_le_norm _).trans
    ((le_mul_of_one_le_left (norm_nonneg _) one_le_two).trans hb)

/-- **Pointwise majorant from the regular and action estimates** ([WL] `eq:term-majorant`).
The last density provides the boundary estimate under the numerical bounds of
Core `eq:countable` and `def:other-terms`. -/
theorem hasPointwiseMajorant_of_regular_action {heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k}
    {E₁ β' A : ℝ} (hB : 0 ≤ Φ.c.B₀) (hκ : kappaC + 1 ≤ Φ.c.κ)
    (hreg : ∀ x, (𝓡.last.density.term i).integrand x ≠ 0 →
      ((𝓡.last.density.term i).action.regularPart 𝓡.last.density.couplings
        (𝓡.last.density.term i).label (C.spacing 0) Φ.c.hG
        ((𝓡.last.density.term i).backgroundConfig x)).re +
      ((𝓡.last.density.term i).action.rPart (𝓡.last.density.term i).label (C.spacing 0)
        Φ.c.hG ((𝓡.last.density.term i).backgroundConfig x)).re ≤
      A + ∑ X : (𝓡.last.density.term i).label.largeComponents,
        (𝓡.last.density.term i).cellCost Φ.c ((𝓡.last.density.term i).componentSites X)
          E₁ β' Φ.s.ĝ)
    (hact : ∀ x, (𝓡.last.density.term i).integrand x ≠ 0 →
      ((𝓡.last.form i).weightAt x : ℝ≥0∞) * ENNReal.ofReal (Real.exp
        (-(weightedAction (invCouplingSq 𝓡.last.density.couplings.coupling
          (𝓡.last.density.term i).action.cutoff n)
            ((𝓡.last.density.term i).backgroundConfig x)).re +
          ((𝓡.last.density.term i).action.relicPart (𝓡.last.density.term i).label
            (C.spacing 0) Φ.c.hG ((𝓡.last.density.term i).backgroundConfig x)
            ((𝓡.last.density.term i).fluct x) ((𝓡.last.density.term i).pending x)
            ((𝓡.last.density.term i).boundaryField x)).re)) ≤
      ∏ X : (𝓡.last.density.term i).label.largeComponents,
        (𝓡.last.density.term i).massDensity Φ.c Φ.Sp (𝓡.last.form i) heM₁
          (2 * (op n).aStar) Φ.s.g X x (((𝓡.last.form i).split x).2 X)) :
    Φ.HasPointwiseMajorant op heM₁ E₁ β' A (𝓡.last.density.term i) (𝓡.last.form i) := by
  exact 𝓡.hasPointwiseMajorant_of_estimates i {
    regular := hreg
    boundary := 𝓡.re_boundaryPart_le_sum i hB hκ
    action := hact }

end StepFrame.Run

end CoreLean.WilsonLoop
