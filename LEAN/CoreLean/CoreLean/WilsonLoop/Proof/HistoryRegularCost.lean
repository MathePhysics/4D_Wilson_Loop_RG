module

public import CoreLean.WilsonLoop.Core.BodyLayerSum
public import CoreLean.WilsonLoop.ForMathlib.Algebra.BigOperators.Triangle
public import CoreLean.WilsonLoop.Proof.InnerRegularLayers
public import CoreLean.WilsonLoop.Proof.LayerComponentCost
public import CoreLean.WilsonLoop.Proof.TrivialRegularSum

/-!
# The regular part and the `𝐑`-part of a term against the numbers `𝖤_n(X)`

In the upper bound of the proof of [WL] `prop:large-field-weight` (before `eq:term-majorant`) the
regular part of [WL] `eq:regular-part` and the `𝐑`-part of a term of the order `n` are bounded by
the three clauses of Core `eq:theorem-two` at `Ω = Λ_j^{∼-1}`, summed over the scales `j`. The
first family gives at most `(1 - L^{-β'})^{-1} #Γ_i` per layer, and the second family and the
`𝐑`-terms of the scale `j` at most `E₁ ĝ_j^{-2}(E^c_j + ϱ_j)` per point of each layer `Γ_i`,
`i ≥ j`. Exchanging the sums over `j` and `i` gives at each layer `Γ_i` the number
`(1 - L^{-β'})^{-1} + ∑_{l ≤ i} ĝ_l^{-2}(E^c_l + ϱ_l)` of Core `def:relative-factor`, and
`CoreTerm.sum_layerCount_le_sum_cellCost` charges the layers to the torus allowance of the last one
and to the numbers `𝖤_n(X)` of the components.

## Main definitions and statements

* `TermAction.secondRegularPartAt`, `TermAction.rPartAt`: the summands of the scale `j` of the
  second family with its counterterm and of the `𝐑`-part.
* `sum_scales_mul_sum_layers_eq`: the sum over the scales `j` and the layers `i ≥ j` in the order
  of the layers.
* `TermAction.norm_secondRegularPart_add_rPart_le`: the second family and the `𝐑`-part from
  bounds at each scale, by the full layers.
* `CoreTerm.re_regularPart_add_re_rPart_le_sum_cellCost`: the upper bound of
  [WL] `prop:large-field-weight` from a bound `B ∑ᵢ #Γ_i` of the first family and the summed bound
  of the second family and the `𝐑`-part.
* `CoreTerm.re_regularPart_add_re_rPart_le_sum_cellCost_of_scales`: the same from the two clauses
  of Core `eq:theorem-two` for the second family and the `𝐑`-terms at each scale.

## Implementation notes

The scale `j + 1` and the layer `Γ_{i+1}` are indexed by `j i : Fin n`; there is no layer `Γ_0`.
The first family enters through its total bound, with a coefficient `B ≤ E (1 - L^{-β})^{-1}`:
this is a budget condition on the coefficient of the first family, not a consequence of the other
hypotheses. The allowance of the last layer is taken once, by
`CoreTerm.sum_layerCount_le_sum_cellCost`.

## References

* [WL] `eq:regular-part`, `prop:large-field-weight`, `eq:term-majorant`; Core `eq:theorem-two`,
  `def:relative-factor`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop

variable {N n : ℕ} {C : CubeSystem} {G : GaugeGroup N}

namespace TermAction

variable {P : Type*} (T : TermAction N C P) (D : DensityCouplings N C) (ℓ : Label C n) (a : ℂ)
  (hG : G.LieInput) (U : Config N C.size)

/-- The summand of the scale `j + 1` of the second family of [WL] `eq:regular-part`
(`TermAction.secondRegularPart`): the sum over the points `z` of `Λ_{j+1}^{∼-1}` of the regular sums
of `𝖤^c_{j+1}` at `U` less those at `1`, with the counterterm `β^c_{j+1} A(φ_{j+1}, U)`. It is the
left side of the second clause of Core `eq:theorem-two` at `Ω = Λ_{j+1}^{∼-1}`. -/
def secondRegularPartAt (j : Fin n) : ℂ :=
  (∑ z ∈ (C.cells (j + 1) (ℓ.succ_le_k j)).pointsIn (ℓ.innerΛ (j + 1) (ℓ.succ_le_k j)),
    ((D.Ec (j + 1) (ℓ.succ_le_k j)).sumIn a hG (ℓ.Λ (j + 1)) U z -
      (D.Ec (j + 1) (ℓ.succ_le_k j)).sumIn a hG (ℓ.Λ (j + 1)) 1 z)) -
    (D.βc (j + 1) : ℂ) * weightedAction (T.cutoff (j + 1)) U

theorem secondRegularPart_eq_sum :
    T.secondRegularPart D ℓ a hG U = ∑ j, T.secondRegularPartAt D ℓ a hG U j :=
  rfl

/-- The summand of the scale `j + 1` of the `𝐑`-part ([WL] `eq:effective-action`(c),
`TermAction.rPart`): the sum over the domains `X ⊂ Λ_{j+1}^{∼-1}` which are not collected of
`𝐑^{(j+1)}(X, U) - 𝐑^{(j+1)}(X, 1)`. It is the left side of the third clause of Core
`eq:theorem-two` at `Ω = Λ_{j+1}^{∼-1}`. -/
def rPartAt (j : Fin n) : ℂ :=
  ∑ X ∈ T.rDomains ℓ j,
    (T.R (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ U) -
      T.R (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ 1))

theorem rPart_eq_sum : T.rPart ℓ a hG U = ∑ j, T.rPartAt ℓ a hG U j :=
  rfl

end TermAction

/-- **The sum over the scales and the layers in the order of the layers** ([WL]
`prop:large-field-weight`, the upper bound): for weights `w_l` of the scales `l ≥ 1` and numbers
`N_i` of the layers `Γ_{i+1}`, `∑_j w_{j+1} ∑_{i ≥ j} N_i = ∑_i (∑_{l=1}^{i+1} w_l) N_i`. -/
theorem sum_scales_mul_sum_layers_eq (w : ℕ → ℝ) (N : Fin n → ℝ) :
    ∑ j : Fin n, w (j + 1) * ∑ i : Fin n with j ≤ i, N i =
      ∑ i : Fin n, (∑ l ∈ Icc 1 ((i : ℕ) + 1), w l) * N i := by
  rw [sum_mul_sum_filter_le (fun j : Fin n ↦ w (j + 1))]
  exact sum_congr rfl fun i _ ↦ by rw [sum_scales_eq_sum_Icc]

namespace TermAction

variable {P : Type*} {T : TermAction N C P} {D : DensityCouplings N C} {ℓ : Label C n} {a : ℂ}
  {hG : G.LieInput} {U : Config N C.size}

/-- **The second family and the `𝐑`-part by the full layers** ([WL] `prop:large-field-weight`, the
upper bound; Core `eq:theorem-two`, the last two clauses). If at each scale `j + 1` the summand
of the second family is at most `a_j ∑_{i ≥ j} N_{i+1}(S_j)` and that of the `𝐑`-part at most
`b_j ∑_{i ≥ j} #(Γ_{i+1} ∩ S'_j)`, with `a_j, b_j ≥ 0`, then the sum of the two parts is at most
`∑_j (a_j + b_j) ∑_{i ≥ j} #Γ_{i+1}`. Core `eq:theorem-two` at `Ω = Λ_{j+1}^{∼-1}` has
`S_j = Ω^∼` and `S'_j = Ω`. -/
theorem norm_secondRegularPart_add_rPart_le {α β : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j)
    (hβ : ∀ j, 0 ≤ β j) (S S' : Fin n → Finset (Site C.size))
    (h₂ : ∀ j, ‖T.secondRegularPartAt D ℓ a hG U j‖ ≤
      α j * ∑ i : Fin n with j ≤ i,
        (ℓ.toDomainSeq.layerCellCount (ℓ.succ_le_k i) (S j) : ℝ))
    (hR : ∀ j, ‖T.rPartAt ℓ a hG U j‖ ≤
      β j * ∑ i : Fin n with j ≤ i, (ℓ.toDomainSeq.layerCount (ℓ.succ_le_k i) (S' j) : ℝ)) :
    ‖T.secondRegularPart D ℓ a hG U + T.rPart ℓ a hG U‖ ≤
      ∑ j : Fin n, (α j + β j) *
        ∑ i : Fin n with j ≤ i, (ℓ.toDomainSeq.layerCount (ℓ.succ_le_k i) univ : ℝ) := by
  rw [secondRegularPart_eq_sum, rPart_eq_sum, ← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ (norm_add_le _ _).trans ?_)
  rw [add_mul]
  refine add_le_add ((h₂ j).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_) (hα j)))
    ((hR j).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_) (hβ j)))
  · rw [DomainSeq.layerCount_univ]
    exact_mod_cast DomainSeq.layerCellCount_le_card _ _
  · rw [DomainSeq.layerCount_univ]
    exact_mod_cast DomainSeq.layerCount_le_card _ _

end TermAction

namespace CoreTerm

variable [NeZero N] [CompactSpace G.carrier] (t : CoreTerm C G n) (c : DensityConstants C G)
  (D : DensityCouplings N C) (U : Config N C.size) (ĝ : ℕ → ℝ) {β E A B : ℝ}

/-- **The regular part and the `𝐑`-part of a term are paid by the numbers `𝖤_n(X)`** ([WL]
`prop:large-field-weight`, the upper bound before `eq:term-majorant`; [WL] `eq:regular-part`;
Core `eq:theorem-two`, `def:relative-factor`). Let the first family of the regular part be at
most `B ∑_{i=1}^n #Γ_i` with `B ≤ E (1 - L^{-β})^{-1}`, and the second family with the `𝐑`-part at
most `∑_j E ĝ_j^{-2}(E^c_j + ϱ_j) ∑_{i ≥ j} #Γ_i`. If the numbers
`(1 - L^{-β})^{-1} + ∑_{l ≤ i} ĝ_l^{-2}(E^c_l + ϱ_l)` lie in `[0, A]` for `i ≤ n`, the real part of
the regular part plus that of the `𝐑`-part is at most the allowance `E A #T^{(n)}` of the last
layer plus the sum of the numbers `𝖤_n(X)` of the components `X` of `Z_n`. -/
theorem re_regularPart_add_re_rPart_le_sum_cellCost (hE : 0 ≤ E)
    (hB : B ≤ E * (1 / (1 - (C.L : ℝ) ^ (-β))))
    (hA : ∀ i ≤ n, 0 ≤ 1 / (1 - (C.L : ℝ) ^ (-β)) +
        ∑ l ∈ Icc 1 i, (ĝ l ^ 2)⁻¹ * (c.Ec l + c.ϱ l) ∧
      1 / (1 - (C.L : ℝ) ^ (-β)) + ∑ l ∈ Icc 1 i, (ĝ l ^ 2)⁻¹ * (c.Ec l + c.ϱ l) ≤ A)
    (h₁ : ‖t.action.firstRegularPart D t.label (C.spacing 0) c.hG U‖ ≤
      B * ∑ i : Fin n, (t.label.toDomainSeq.layerCount (t.label.succ_le_k i) univ : ℝ))
    (h₂ : ‖t.action.secondRegularPart D t.label (C.spacing 0) c.hG U +
      t.action.rPart t.label (C.spacing 0) c.hG U‖ ≤
      ∑ j : Fin n, (E * ((ĝ (j + 1) ^ 2)⁻¹ * (c.Ec (j + 1) + c.ϱ (j + 1)))) *
        ∑ i : Fin n with j ≤ i,
          (t.label.toDomainSeq.layerCount (t.label.succ_le_k i) univ : ℝ)) :
    (t.action.regularPart D t.label (C.spacing 0) c.hG U).re +
      (t.action.rPart t.label (C.spacing 0) c.hG U).re ≤
        E * A * (C.cellNum n : ℝ) ^ 4 +
          ∑ X : t.label.largeComponents, t.cellCost c (t.componentSites X) E β ĝ := by
  set q := 1 / (1 - (C.L : ℝ) ^ (-β))
  set Γ : Fin n → ℝ := fun i ↦ t.label.toDomainSeq.layerCount (t.label.succ_le_k i) univ
  have hΓ : 0 ≤ ∑ i, Γ i := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  -- the first family, at the coefficient `E (1 - L^{-β})^{-1}` of each layer
  have h₁' : (t.action.firstRegularPart D t.label (C.spacing 0) c.hG U).re ≤ E * ∑ i, q * Γ i :=
    (Complex.re_le_norm _).trans <| h₁.trans <| by
      rw [← mul_sum, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hB hΓ
  -- the second family and the `𝐑`-part, in the order of the layers
  have h₂' : (t.action.secondRegularPart D t.label (C.spacing 0) c.hG U +
      t.action.rPart t.label (C.spacing 0) c.hG U).re ≤
        E * ∑ i : Fin n, (∑ l ∈ Icc 1 ((i : ℕ) + 1), (ĝ l ^ 2)⁻¹ * (c.Ec l + c.ϱ l)) * Γ i := by
    refine (Complex.re_le_norm _).trans (h₂.trans_eq ?_)
    rw [← sum_scales_mul_sum_layers_eq, mul_sum]
    exact sum_congr rfl fun j _ ↦ by rw [mul_assoc]
  calc _ = (t.action.firstRegularPart D t.label (C.spacing 0) c.hG U).re +
        (t.action.secondRegularPart D t.label (C.spacing 0) c.hG U +
          t.action.rPart t.label (C.spacing 0) c.hG U).re := by
        rw [TermAction.regularPart_eq_firstRegularPart_add_secondRegularPart, Complex.add_re,
          Complex.add_re, add_assoc]
    _ ≤ E * ∑ i, q * Γ i +
        E * ∑ i : Fin n, (∑ l ∈ Icc 1 ((i : ℕ) + 1), (ĝ l ^ 2)⁻¹ * (c.Ec l + c.ϱ l)) * Γ i :=
        add_le_add h₁' h₂'
    _ = E * ∑ i : Fin n, (q + ∑ l ∈ Icc 1 ((i : ℕ) + 1), (ĝ l ^ 2)⁻¹ * (c.Ec l + c.ϱ l)) * Γ i := by
        rw [← mul_add, ← sum_add_distrib]
        simp only [add_mul]
    _ ≤ _ := t.sum_layerCount_le_sum_cellCost c E β A ĝ hE hA

/-- **The regular part and the `𝐑`-part of a term from the clauses of Core `eq:theorem-two` at
each scale** ([WL] `prop:large-field-weight`, the upper bound before `eq:term-majorant`). As
`re_regularPart_add_re_rPart_le_sum_cellCost`, with the bound of the second family and the
`𝐑`-part given at each scale `j + 1` by the two last clauses of Core `eq:theorem-two`, read at
sets `S_j` and `S'_j` (at `Ω = Λ_{j+1}^{∼-1}`: `S_j = Ω^∼`, `S'_j = Ω`), with the coefficients
`E ĝ_{j+1}^{-2} E^c_{j+1}` and `E ĝ_{j+1}^{-2} ϱ_{j+1}`. The counterterm `β^c_{j+1} A(φ_{j+1}, U)`
of the second family is that of the cut-off function of the term. -/
theorem re_regularPart_add_re_rPart_le_sum_cellCost_of_scales (hE : 0 ≤ E)
    (hB : B ≤ E * (1 / (1 - (C.L : ℝ) ^ (-β))))
    (hA : ∀ i ≤ n, 0 ≤ 1 / (1 - (C.L : ℝ) ^ (-β)) +
        ∑ l ∈ Icc 1 i, (ĝ l ^ 2)⁻¹ * (c.Ec l + c.ϱ l) ∧
      1 / (1 - (C.L : ℝ) ^ (-β)) + ∑ l ∈ Icc 1 i, (ĝ l ^ 2)⁻¹ * (c.Ec l + c.ϱ l) ≤ A)
    (hEc : ∀ j : Fin n, 0 ≤ c.Ec (j + 1)) (hϱ : ∀ j : Fin n, 0 ≤ c.ϱ (j + 1))
    (h₁ : ‖t.action.firstRegularPart D t.label (C.spacing 0) c.hG U‖ ≤
      B * ∑ i : Fin n, (t.label.toDomainSeq.layerCount (t.label.succ_le_k i) univ : ℝ))
    (S S' : Fin n → Finset (Site C.size))
    (h₂ : ∀ j, ‖t.action.secondRegularPartAt D t.label (C.spacing 0) c.hG U j‖ ≤
      E * ((ĝ (j + 1) ^ 2)⁻¹ * c.Ec (j + 1)) * ∑ i : Fin n with j ≤ i,
        (t.label.toDomainSeq.layerCellCount (t.label.succ_le_k i) (S j) : ℝ))
    (hR : ∀ j, ‖t.action.rPartAt t.label (C.spacing 0) c.hG U j‖ ≤
      E * ((ĝ (j + 1) ^ 2)⁻¹ * c.ϱ (j + 1)) * ∑ i : Fin n with j ≤ i,
        (t.label.toDomainSeq.layerCount (t.label.succ_le_k i) (S' j) : ℝ)) :
    (t.action.regularPart D t.label (C.spacing 0) c.hG U).re +
      (t.action.rPart t.label (C.spacing 0) c.hG U).re ≤
        E * A * (C.cellNum n : ℝ) ^ 4 +
          ∑ X : t.label.largeComponents, t.cellCost c (t.componentSites X) E β ĝ := by
  refine t.re_regularPart_add_re_rPart_le_sum_cellCost c D U ĝ hE hB hA h₁ <|
    (TermAction.norm_secondRegularPart_add_rPart_le (fun j ↦ ?_) (fun j ↦ ?_) S S' h₂ hR).trans_eq
      (sum_congr rfl fun j _ ↦ by rw [← mul_add, ← mul_add])
  · exact mul_nonneg hE (mul_nonneg (by positivity) (hEc j))
  · exact mul_nonneg hE (mul_nonneg (by positivity) (hϱ j))

end CoreTerm

end CoreLean.WilsonLoop
