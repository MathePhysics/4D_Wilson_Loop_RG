module

public import CoreLean.WilsonLoop.Proof.HistoryBoundaryCost
public import CoreLean.WilsonLoop.Proof.HistoryCutoffAction
public import CoreLean.WilsonLoop.Proof.HistoryRegularCost

/-!
# The cut-off functions of a term paid by the unused diagonal cells

The upper bound of [WL] `prop:large-field-weight` (before `eq:term-majorant`) applies Core
`eq:theorem-two` with `Ω = Λ_j^{∼-1}` and `φ = φ_j`, and charges the result to the numbers
`𝖤_n(X)` of Core `def:relative-factor`, whose coefficient is that of `eq:theorem-two`.  The
cut-off function `φ_j` may be nonzero outside `V_j = (Λ_j^{∼-1})^∼`, where `eq:theorem-two` does
not apply to it.  The part of `φ_j` outside `V_j` costs `|β_j| 6 (√N L² ε)²` for each cell of the
layer `Γ_j` which meets `Λ_j ∖ V_j`.  The diagonal term `i = j` of `eq:theorem-two` counts only
the points of `Γ_j` whose cells lie in `V_j`, so when `|β_j| 6 (√N L² ε)² ≤ E₁` these cells are
paid by the number `E₁` which `∑_j #Γ_j` contains for them already.  The first family then has the
bound `E₁ (1 - L^{-β'})⁻¹ ∑_j #Γ_j` of the source, with the constant `E₁` of `eq:theorem-two`.

## Main statements

* `DensityCouplings.HasRegularValues.norm_firstRegularPart_le_of_layer_budget`: the bound of the
  first family with the actual cut-off functions and the constant of `eq:theorem-two`.
* `CoreTerm.IsDensityTerm.re_regularPart_add_re_rPart_le_sum_cellCost`: the upper bound of the
  regular part and the `𝐑`-part of a term of a density by the numbers `𝖤_n(X)`, where its
  integrand does not vanish.
* `StepFrame.Run.re_regularPart_add_re_rPart_le_sum_cellCost`: the same for the terms of the last
  density of a run, the regular premise of `StepFrame.Run.hasPointwiseMajorant_of_regular_action`.

## Implementation notes

The condition `|β_j| 6 (√N L² ε)² ≤ E₁` holds for a fixed `E₁ > 0`, bounded `β_j` and small `ε`.
`DensityCouplings.HasRegularValues.norm_firstRegularPart_le_of_isNested` has no such condition and
a larger coefficient.

## References

* [WL] `eq:regular-part`, `prop:large-field-weight`, `eq:term-majorant`.
* Core `thm:inductive`(iii), `eq:theorem-two`, `def:density`, `def:relative-factor`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

variable {N n : ℕ} [NeZero N] {C : CubeSystem} {G : GaugeGroup N}

/-- **The first family of regular terms with the actual cut-off functions and the constant of Core
`eq:theorem-two`** ([WL] `prop:large-field-weight`, the upper bound before `eq:term-majorant`):
for a nested label, the plaquettes of the layers bounded by `ε` with `√N L² ε ≤ 1/2`, and
`|β_j| 6 (√N L² ε)² ≤ E₁` for `1 ≤ j ≤ n`,
`|first family| ≤ E₁ (1 - L^{-β'})⁻¹ ∑_{j=1}^n #Γ_j`.  The part of `φ_j` outside `(Λ_j^{∼-1})^∼`
is paid by the cells of `Γ_j` which the diagonal term of `eq:theorem-two` does not count
(`Label.IsNested.sum_innerΛ_layers_add_le`). -/
theorem DensityCouplings.HasRegularValues.norm_firstRegularPart_le_of_layer_budget
    {ℓ : Label C n} {P : Type*} {T : TermAction N C P} {D : DensityCouplings N C} {a : ℂ}
    {hG : G.LieInput} {U : GField G C.size} {E β ε : ℝ} (hn : ℓ.IsNested)
    (hφ : ℓ.AreCutoffs T.cutoff) (hE : 0 ≤ E) (hβ : 0 < β)
    (hsmall : Real.sqrt N * ((C.L : ℝ) ^ 2 * ε) ≤ 1 / 2)
    (hU : ℓ.LayerPlaquettesLE U fun _ ↦ ε)
    (hbudget : ∀ j, 1 ≤ j → j ≤ n →
      |D.β j| * (6 * (Real.sqrt N * ((C.L : ℝ) ^ 2 * ε)) ^ 2) ≤ E)
    (hv : D.HasRegularValues ℓ a hG E β U.toConfig) :
    ‖T.firstRegularPart D ℓ a hG U.toConfig‖ ≤
      E * (1 / (1 - (C.L : ℝ) ^ (-β))) *
        ∑ j : Fin n, (ℓ.toDomainSeq.layerCount (ℓ.succ_le_k j) univ : ℝ) := by
  rw [mul_assoc]
  refine (norm_sum_le _ _).trans <| le_trans (sum_le_sum fun j _ ↦ ?_) <|
    (mul_sum _ _ _).symm.trans_le <| mul_le_mul_of_nonneg_left
      (hn.sum_innerΛ_layers_add_le hβ (A := fun j ↦ ℓ.Λ (j + 1) \
        (C.r (j + 1) (ℓ.succ_le_k j)).enlargeSites 1 (ℓ.innerΛ (j + 1) (ℓ.succ_le_k j)))
        fun _ ↦ sdiff_disjoint) hE
  have hj₁ : 1 ≤ (j : ℕ) + 1 := Nat.succ_pos _
  have hc := hφ (j + 1) (ℓ.succ_le_k j) hj₁ j.isLt
  refine (hv.norm_sub_le_add (ℓ.succ_le_k j) hj₁ j.isLt hc.isRegionCutoff_indicator).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl ?_
  -- The action of `φ_j` outside `(Λ_j^{∼-1})^∼`, at most `E₁` for each cell which meets the set.
  refine (mul_le_mul_of_nonneg_left (hU.norm_weightedAction_sub_indicator_le_layerCellCount hsmall
    hn _ hj₁ j.isLt hc (CubeGrid.subset_enlargeSites _ _ _)) (abs_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hbudget _ hj₁ j.isLt) (Nat.cast_nonneg _)

variable [CompactSpace G.carrier]

/-- **The regular part and the `𝐑`-part of a term of a density are paid by the numbers `𝖤_n(X)`**
([WL] `prop:large-field-weight`, the upper bound before `eq:term-majorant`; Core
`def:relative-factor`), at the fields where the integrand of the term does not vanish.  The first
family is bounded by Core `eq:theorem-two` with its constant `E`, for the cut-off functions of the
term, when the plaquettes of the background in the layers are at most `ε` with
`|β_j| 6 (√N L² ε)² ≤ E`.  The bound `h₂` of the second family and the `𝐑`-part and the bound `A`
of the coefficients are those of `CoreTerm.re_regularPart_add_re_rPart_le_sum_cellCost`. -/
theorem CoreTerm.IsDensityTerm.re_regularPart_add_re_rPart_le_sum_cellCost {t : CoreTerm C G n}
    {c : DensityConstants C G} {D : DensityCouplings N C} {S : DensitySpaces N C}
    (ht : t.IsDensityTerm c D S) {ĝ : ℕ → ℝ} {E β ε A : ℝ} (hE : 0 ≤ E) (hβ : 0 < β)
    (hv : t.HasRegularValues c D E β)
    (hsmall : Real.sqrt N * ((C.L : ℝ) ^ 2 * ε) ≤ 1 / 2)
    (hbudget : ∀ j, 1 ≤ j → j ≤ n →
      |D.β j| * (6 * (Real.sqrt N * ((C.L : ℝ) ^ 2 * ε)) ^ 2) ≤ E)
    (hA : ∀ i ≤ n, 0 ≤ 1 / (1 - (C.L : ℝ) ^ (-β)) +
        ∑ l ∈ Icc 1 i, (ĝ l ^ 2)⁻¹ * (c.Ec l + c.ϱ l) ∧
      1 / (1 - (C.L : ℝ) ^ (-β)) + ∑ l ∈ Icc 1 i, (ĝ l ^ 2)⁻¹ * (c.Ec l + c.ϱ l) ≤ A)
    {x : t.Field} (hx : t.integrand x ≠ 0)
    (hU : t.label.LayerPlaquettesLE (t.backgroundField x) fun _ ↦ ε)
    (h₂ : ‖t.action.secondRegularPart D t.label (C.spacing 0) c.hG (t.backgroundConfig x) +
      t.action.rPart t.label (C.spacing 0) c.hG (t.backgroundConfig x)‖ ≤
      ∑ j : Fin n, (E * ((ĝ (j + 1) ^ 2)⁻¹ * (c.Ec (j + 1) + c.ϱ (j + 1)))) *
        ∑ i : Fin n with j ≤ i,
          (t.label.toDomainSeq.layerCount (t.label.succ_le_k i) univ : ℝ)) :
    (t.action.regularPart D t.label (C.spacing 0) c.hG (t.backgroundConfig x)).re +
      (t.action.rPart t.label (C.spacing 0) c.hG (t.backgroundConfig x)).re ≤
        E * A * (C.cellNum n : ℝ) ^ 4 +
          ∑ X : t.label.largeComponents, t.cellCost c (t.componentSites X) E β ĝ := by
  have hx' := ht.integrand_ne_zero_iff.1 hx
  refine t.re_regularPart_add_re_rPart_le_sum_cellCost c D _ ĝ hE le_rfl hA ?_ h₂
  exact DensityCouplings.HasRegularValues.norm_firstRegularPart_le_of_layer_budget
    t.formation.isNested ht.cutoff hE hβ hsmall hU hbudget (hv x hx'.1 hx'.2.2)

/-- **The regular premise of the pointwise majorant for the terms of the last density of a run**
([WL] `prop:large-field-weight`, `eq:term-majorant`): where the integrand of a term does not
vanish, its regular part and its `𝐑`-part at the background of the term are at most
`E A #T^{(n)}` plus the numbers `𝖤_n(X)` of its components, with the couplings `β_j` of the same
density.  This is the hypothesis `hreg` of `StepFrame.Run.hasPointwiseMajorant_of_regular_action`
with the exponent `β` and the allowance `E A #T^{(n)}`.  The plaquettes of the background in the
layers and the second family with the `𝐑`-part are assumed. -/
theorem StepFrame.Run.re_regularPart_add_re_rPart_le_sum_cellCost {Φ : StepFrame C G}
    {op : ℕ → ROperationParams} {hL : 28 ≤ C.L} {s₀ : LumpedNumbers} {K : StepConsts G}
    {hn : n ≤ C.k} (𝓡 : Φ.Run op hL s₀ K n hn) (i : 𝓡.last.density.Index)
    {E β ε A : ℝ} (hE : 0 ≤ E) (hβ : 0 < β)
    (hv : (𝓡.last.density.term i).HasRegularValues Φ.c 𝓡.last.density.couplings E β)
    (hsmall : Real.sqrt N * ((C.L : ℝ) ^ 2 * ε) ≤ 1 / 2)
    (hbudget : ∀ j, 1 ≤ j → j ≤ n →
      |𝓡.last.density.couplings.β j| * (6 * (Real.sqrt N * ((C.L : ℝ) ^ 2 * ε)) ^ 2) ≤ E)
    (hA : ∀ m ≤ n, 0 ≤ 1 / (1 - (C.L : ℝ) ^ (-β)) +
        ∑ l ∈ Icc 1 m, (Φ.s.ĝ l ^ 2)⁻¹ * (Φ.c.Ec l + Φ.c.ϱ l) ∧
      1 / (1 - (C.L : ℝ) ^ (-β)) +
        ∑ l ∈ Icc 1 m, (Φ.s.ĝ l ^ 2)⁻¹ * (Φ.c.Ec l + Φ.c.ϱ l) ≤ A)
    (hU : ∀ x, (𝓡.last.density.term i).integrand x ≠ 0 →
      (𝓡.last.density.term i).label.LayerPlaquettesLE
        ((𝓡.last.density.term i).backgroundField x) fun _ ↦ ε)
    (h₂ : ∀ x, (𝓡.last.density.term i).integrand x ≠ 0 →
      ‖(𝓡.last.density.term i).action.secondRegularPart 𝓡.last.density.couplings
          (𝓡.last.density.term i).label (C.spacing 0) Φ.c.hG
          ((𝓡.last.density.term i).backgroundConfig x) +
        (𝓡.last.density.term i).action.rPart (𝓡.last.density.term i).label (C.spacing 0)
          Φ.c.hG ((𝓡.last.density.term i).backgroundConfig x)‖ ≤
      ∑ j : Fin n, (E * ((Φ.s.ĝ (j + 1) ^ 2)⁻¹ * (Φ.c.Ec (j + 1) + Φ.c.ϱ (j + 1)))) *
        ∑ l : Fin n with j ≤ l, ((𝓡.last.density.term i).label.toDomainSeq.layerCount
          ((𝓡.last.density.term i).label.succ_le_k l) univ : ℝ)) :
    ∀ x, (𝓡.last.density.term i).integrand x ≠ 0 →
      ((𝓡.last.density.term i).action.regularPart 𝓡.last.density.couplings
        (𝓡.last.density.term i).label (C.spacing 0) Φ.c.hG
        ((𝓡.last.density.term i).backgroundConfig x)).re +
      ((𝓡.last.density.term i).action.rPart (𝓡.last.density.term i).label (C.spacing 0)
        Φ.c.hG ((𝓡.last.density.term i).backgroundConfig x)).re ≤
      E * A * (C.cellNum n : ℝ) ^ 4 +
        ∑ X : (𝓡.last.density.term i).label.largeComponents,
          (𝓡.last.density.term i).cellCost Φ.c ((𝓡.last.density.term i).componentSites X)
            E β Φ.s.ĝ := fun x hx ↦
  ((𝓡.after_isConstructed n le_rfl).isStepDensity.isDensity.term
    i).re_regularPart_add_re_rPart_le_sum_cellCost hE hβ hv hsmall hbudget hA hx (hU x hx) (h₂ x hx)

end CoreLean.WilsonLoop
