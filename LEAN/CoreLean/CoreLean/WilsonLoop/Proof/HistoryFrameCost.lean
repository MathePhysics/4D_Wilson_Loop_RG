module

public import CoreLean.WilsonLoop.Core.StepRelativeRate
public import CoreLean.WilsonLoop.Proof.HistoryBoundaryCost
public import CoreLean.WilsonLoop.Proof.HistoryRegularCost

/-!
# The regular part and the `𝐑`-part of a term at the cell constant of the frame

In the upper bound of the proof of [WL] `prop:large-field-weight` (before `eq:term-majorant`) the
three clauses of Core `eq:theorem-two` (read at `Ω = Λ_j^{∼-1}` in [WL] `thm:densities`,
`eq:balaban-theorem-two`) bound the regular part of [WL] `eq:regular-part` and the `𝐑`-part of a
term of the order `n`. Summed over the scales they are paid by the numbers `𝖤_n(X)` of the
components and by the allowance `E A #T^{(n)}` of the last layer, where `A` bounds the numbers
`(1 - L^{-β})^{-1} + ∑_{l ≤ i} ĝ_l^{-2}(E^c_l + ϱ_l)`, `i ≤ n`. For a frame belonging to an
admissible system of parameters these numbers are bounded uniformly in `n` by the cell constant
`cellConst L β c_g E^c₀ κ₀` of the remark after Core `def:admissible` (`StepFrame.IsFor.cell_le`),
which is the constant of [WL] `eq:final-scale-constant`.

## Main statements

* `StepFrame.IsFor.re_regularPart_add_re_rPart_le_cellConst`: the regular part and the `𝐑`-part
  of a term are at most `E cellConst #T^{(n)}` plus the numbers `𝖤_n(X)` of its components, from
  the three clauses of Core `eq:theorem-two` at each scale.
* `StepFrame.Run.hasPointwiseMajorant_of_cellConst`: the pointwise majorant of a term of the last
  density of a run ([WL] `eq:term-majorant`) with the allowance `C_f #T^{(n)}`, `E cellConst ≤ C_f`,
  from the three clauses on the support and the action estimate.

## Implementation notes

The first family enters through its bound `E (1 - L^{-β})^{-1} ∑_i #Γ_i`, the second family and
the `𝐑`-terms through their bounds at each scale `j + 1` on sets `S_j` and `S'_j` (at
`Ω = Λ_{j+1}^{∼-1}`: `S_j = Ω^∼`, `S'_j = Ω`). The coefficients of the second and the third
clause are `E ĝ_{j+1}^{-2} E^c_{j+1}` and `E ĝ_{j+1}^{-2} ϱ_{j+1}` with the numbers `E^c_j`, `ϱ_j`
of the frame. The thresholds `8 < κ₀` and `0 < β` are those of `StepFrame.IsFor.cell_le`: the sums
`∑_l ĝ_l^{κ₀-6}` and `∑_l ĝ_l^{κ₀-2}` converge and `L^{-β} < 1`.

## References

* [WL] `eq:regular-part`, `thm:densities`, `eq:balaban-theorem-two`, `prop:large-field-weight`,
  `eq:term-majorant`, `eq:final-scale-constant`.
* Core `eq:theorem-two`, `def:admissible`, `def:relative-factor`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop

variable {N n : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  {Φ : StepFrame C G} {s : StepNumbers} {D : ThresholdData} {κ κ₀ E₀c cθ ch E β : ℝ}

/-- **The regular part and the `𝐑`-part of a term at the cell constant of the frame** ([WL]
`prop:large-field-weight`, the upper bound before `eq:term-majorant`; [WL] `eq:regular-part`,
`eq:final-scale-constant`; Core `eq:theorem-two`, the remark after `def:admissible`). For a frame
belonging to an admissible system `s` of parameters with `γ ≤ 1`, `κ₀ > 8`, `E^c₀ ≥ 0`, `E ≥ 0`
and `β > 0`: if the first family of the regular part of a term of the order `n` is at most
`E (1 - L^{-β})^{-1} ∑_{i=1}^n #Γ_i`, and at each scale `j` the second family is at most
`E ĝ_j^{-2} E^c_j ∑_{i ≥ j} N_i(S_j)` and the `𝐑`-terms at most
`E ĝ_j^{-2} ϱ_j ∑_{i ≥ j} #(Γ_i ∩ S'_j)`, then the real part of the regular part plus that of the
`𝐑`-part is at most `E cellConst #T^{(n)}` plus the sum of the numbers `𝖤_n(X)` of the
components `X` of `Z_n`. The couplings `D'` of the regular terms are arbitrary. -/
theorem StepFrame.IsFor.re_regularPart_add_re_rPart_le_cellConst
    (hΦ : Φ.IsFor s κ κ₀ E₀c cθ ch) (hs : s.IsAdmissible D C) (hγ : D.γ ≤ 1) (hκ₀ : 8 < κ₀)
    (hE₀c : 0 ≤ E₀c) (hE : 0 ≤ E) (hβ : 0 < β) (t : CoreTerm C G n) (D' : DensityCouplings N C)
    (U : Config N C.size)
    (h₁ : ‖t.action.firstRegularPart D' t.label (C.spacing 0) Φ.c.hG U‖ ≤
      E * (1 / (1 - (C.L : ℝ) ^ (-β))) *
        ∑ i : Fin n, (t.label.toDomainSeq.layerCount (t.label.succ_le_k i) univ : ℝ))
    (S S' : Fin n → Finset (Site C.size))
    (h₂ : ∀ j, ‖t.action.secondRegularPartAt D' t.label (C.spacing 0) Φ.c.hG U j‖ ≤
      E * ((Φ.s.ĝ (j + 1) ^ 2)⁻¹ * Φ.c.Ec (j + 1)) * ∑ i : Fin n with j ≤ i,
        (t.label.toDomainSeq.layerCellCount (t.label.succ_le_k i) (S j) : ℝ))
    (hR : ∀ j, ‖t.action.rPartAt t.label (C.spacing 0) Φ.c.hG U j‖ ≤
      E * ((Φ.s.ĝ (j + 1) ^ 2)⁻¹ * Φ.c.ϱ (j + 1)) * ∑ i : Fin n with j ≤ i,
        (t.label.toDomainSeq.layerCount (t.label.succ_le_k i) (S' j) : ℝ)) :
    (t.action.regularPart D' t.label (C.spacing 0) Φ.c.hG U).re +
      (t.action.rPart t.label (C.spacing 0) Φ.c.hG U).re ≤
        E * cellConst C.L β D.cg E₀c κ₀ * (C.cellNum n : ℝ) ^ 4 +
          ∑ X : t.label.largeComponents, t.cellCost Φ.c (t.componentSites X) E β Φ.s.ĝ := by
  have hĝ (j : Fin n) : 0 ≤ s.ĝ (j + 1) := (hs.ĝ_pos _ (t.label.succ_le_k j)).le
  refine t.re_regularPart_add_re_rPart_le_sum_cellCost_of_scales Φ.c D' U Φ.s.ĝ hE le_rfl
    (fun i hi ↦ hΦ.cell_le hs hγ hκ₀ hE₀c hβ C.toScales.one_lt_L (hi.trans t.label.ord_le))
    (fun j ↦ ?_) (fun j ↦ ?_) h₁ S S' h₂ hR
  · rw [hΦ.Ec_eq _ (t.label.succ_le_k j)]
    exact mul_nonneg hE₀c (Real.rpow_nonneg (hĝ j) _)
  · rw [hΦ.ϱ_eq _ (t.label.succ_le_k j)]
    exact Real.rpow_nonneg (hĝ j) _

namespace StepFrame.Run

open scoped ENNReal

variable {op : ℕ → ROperationParams} {hL : 28 ≤ C.L} {s₀ : LumpedNumbers} {K : StepConsts G}
  {hn : n ≤ C.k}

/-- **The pointwise majorant of a term of the last density at the cell constant of the frame**
([WL] `eq:term-majorant`; the upper bound of [WL] `prop:large-field-weight`, with the constant of
[WL] `eq:final-scale-constant`). For a frame belonging to an admissible system of parameters, with
the thresholds of `StepFrame.IsFor.re_regularPart_add_re_rPart_le_cellConst`, `B₀ ≥ 0`,
`κ ≥ κ_c + 1` and `E cellConst ≤ C_f`: if where the integrand of the term does not vanish its
regular terms at the background satisfy the three clauses of Core `eq:theorem-two` at each scale,
on sets `S_j(x)`, `S'_j(x)`, and the action estimate of
`StepFrame.Run.hasPointwiseMajorant_of_regular_action` holds, the term has the pointwise majorant
with the costs `𝖤_n(X)` at `E`, `β` and the allowance `C_f #T^{(n)}` of the last layer. The
couplings of the regular terms are those of the last density. -/
theorem hasPointwiseMajorant_of_cellConst {Φ : StepFrame C G} (𝓡 : Φ.Run op hL s₀ K n hn)
    (i : 𝓡.last.density.Index) {heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k} {Cf : ℝ}
    (hΦ : Φ.IsFor s κ κ₀ E₀c cθ ch) (hs : s.IsAdmissible D C) (hγ : D.γ ≤ 1) (hκ₀ : 8 < κ₀)
    (hE₀c : 0 ≤ E₀c) (hE : 0 ≤ E) (hβ : 0 < β) (hCf : E * cellConst C.L β D.cg E₀c κ₀ ≤ Cf)
    (hB : 0 ≤ Φ.c.B₀) (hκ : kappaC + 1 ≤ Φ.c.κ)
    (h₁ : ∀ x, (𝓡.last.density.term i).integrand x ≠ 0 →
      ‖(𝓡.last.density.term i).action.firstRegularPart 𝓡.last.density.couplings
          (𝓡.last.density.term i).label (C.spacing 0) Φ.c.hG
          ((𝓡.last.density.term i).backgroundConfig x)‖ ≤
        E * (1 / (1 - (C.L : ℝ) ^ (-β))) * ∑ l : Fin n,
          ((𝓡.last.density.term i).label.toDomainSeq.layerCount
            ((𝓡.last.density.term i).label.succ_le_k l) univ : ℝ))
    (S S' : (𝓡.last.density.term i).Field → Fin n → Finset (Site C.size))
    (h₂ : ∀ x, (𝓡.last.density.term i).integrand x ≠ 0 → ∀ j,
      ‖(𝓡.last.density.term i).action.secondRegularPartAt 𝓡.last.density.couplings
          (𝓡.last.density.term i).label (C.spacing 0) Φ.c.hG
          ((𝓡.last.density.term i).backgroundConfig x) j‖ ≤
        E * ((Φ.s.ĝ (j + 1) ^ 2)⁻¹ * Φ.c.Ec (j + 1)) * ∑ l : Fin n with j ≤ l,
          ((𝓡.last.density.term i).label.toDomainSeq.layerCellCount
            ((𝓡.last.density.term i).label.succ_le_k l) (S x j) : ℝ))
    (hR : ∀ x, (𝓡.last.density.term i).integrand x ≠ 0 → ∀ j,
      ‖(𝓡.last.density.term i).action.rPartAt (𝓡.last.density.term i).label (C.spacing 0)
          Φ.c.hG ((𝓡.last.density.term i).backgroundConfig x) j‖ ≤
        E * ((Φ.s.ĝ (j + 1) ^ 2)⁻¹ * Φ.c.ϱ (j + 1)) * ∑ l : Fin n with j ≤ l,
          ((𝓡.last.density.term i).label.toDomainSeq.layerCount
            ((𝓡.last.density.term i).label.succ_le_k l) (S' x j) : ℝ))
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
    Φ.HasPointwiseMajorant op heM₁ E β (Cf * (C.cellNum n : ℝ) ^ 4) (𝓡.last.density.term i)
      (𝓡.last.form i) := by
  refine 𝓡.hasPointwiseMajorant_of_regular_action i hB hκ (fun x hx ↦ ?_) hact
  refine (hΦ.re_regularPart_add_re_rPart_le_cellConst hs hγ hκ₀ hE₀c hE hβ _ _ _ (h₁ x hx)
    (S x) (S' x) (h₂ x hx) (hR x hx)).trans (add_le_add_left ?_ _)
  exact mul_le_mul_of_nonneg_right hCf (by positivity)

end StepFrame.Run

end CoreLean.WilsonLoop
