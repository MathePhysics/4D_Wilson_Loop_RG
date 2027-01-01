module

public import CoreLean.WilsonLoop.Proof.FullyDressed
public import CoreLean.WilsonLoop.Proof.TransportFlatSubtraction
import CoreLean.WilsonLoop.Proof.ProductionFlatSubtraction

/-!
# Interval transports in the flat subtraction of the R-operation

## Main definitions

* `TermGroup.TraversalCountLE`: the bound `n/M ≤ u σ` of the number of traversals of a group.

## Main statements

* `TermGroup.traversalCountLE_of_geomSize_le` gives this bound from the joint count of cubes and
  traversals.
* `TermGroup.norm_tprod_transportC_le_of_div_le` bounds the tensor of the interval transports
  at the order of production by `exp (a r M u σ)`.
* `DressedLoopForm.subtraction_bound_of_transportC` gives the pointwise subtraction estimate
  for `DressedLoopForm.tsum_operationWeight_le_of_transport`, given a presentation at each
  point of the step space.
* `TermGroup.norm_tprod_extension_le_of_mem_productionNbhd` bounds the same transports read
  from the links of a pair on the production neighbourhood.

## Implementation notes

The size `σ` is assigned to the tagged group. Only the inequality `n/M ≤ u σ` is needed from the
joint count of cubes and traversals, which is `geomSize ≤ u σ`. A single move presents each pair in
the neighbourhood. On the larger space of construction points a presentation is assumed.

## References

Supplement `prop:operation-groups`(iv), `eq:operation-group-size`, `eq:operation-production`.
[WL] `def:dressed-loop`(iii), (vii), `eq:space-of-step`, `eq:production-space`,
`eq:production-clause`, `eq:species-production`, `cor:production-bound`,
`lem:cross-wrapping`(i), `app:constants`(b).
-/

public section

open Finset Matrix.GeneralLinearGroup
open scoped ENNReal Matrix.Norms.L2Operator TensorProduct

noncomputable section

namespace CoreLean.WilsonLoop

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k N : ℕ} {G : GaugeGroup N} {d : κ → ℕ}

namespace TermGroup

variable {hk : k ≤ C.k} (W : TermGroup C γ hk)

/-- **The traversal count in units of the assigned size**, `n(W)/M ≤ u σ(W)`: the half of the
clause `#_k(X_g) + n_k(g)/M ≤ u⋆ σ(g)` of Supplement `prop:operation-groups`(iv) which bounds the
transports. -/
@[expose] def TraversalCountLE (u : ℝ) : Prop :=
  (#(W.2.traversals C.M) : ℝ) / C.M ≤ u * W.2.size

variable {W} in
/-- The joint count `#X + n/M ≤ u σ` of Supplement `prop:operation-groups`(iv) bounds the
traversals. Its other half, `#X ≤ u σ`, follows by `TaggedGroup.card_domain_le_geomSize`. -/
theorem traversalCountLE_of_geomSize_le {u : ℝ} (h : W.2.geomSize C.M ≤ u * W.2.size) :
    W.TraversalCountLE u :=
  (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans h

/-- Conversion of a cost per traversal to a cost per unit of the assigned size in Supplement
`prop:operation-groups`(iv). The traversal count is assumed here (expected from the domain
estimate following `eq:operation-group-size`). -/
theorem exp_mul_card_traversals_le {τ u : ℝ} (hτ : 0 ≤ τ)
    (hcount : W.TraversalCountLE u) :
    Real.exp (τ * #(W.2.traversals C.M)) ≤ Real.exp (τ * C.M * u * W.2.size) := by
  have hM : (0 : ℝ) < C.M := Nat.cast_pos.mpr (pow_pos C.L_pos _)
  apply Real.exp_le_exp.mpr
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ((div_le_iff₀' hM).mp hcount) hτ

/-- The transports in the flat subtraction of Supplement `prop:operation-groups`(iv), for
a given presentation by moves whose operator norms on each bond of the intervals have sum at most
`r`, in units of the production scale. The traversal count is assumed here (expected from the
domain estimate following `eq:operation-group-size`). -/
theorem norm_tprod_transportC_le_of_div_le (π : ∀ i, UnitaryRep G (d i)) (hG : G.LieInput)
    (U : GField G C.size) (Bs : List (Form1 N C.size)) {a r u : ℝ}
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hπ : ∀ i, 2 * (π i).repConst ≤ a)
    (hcount : W.TraversalCountLE u)
    (hmove : W.2.IntervalMovesLE G Bs (r / termGroupScale W)) :
    ‖⨂ₜ[ℂ] I : W.2.intervals,
      (π I.1.1).transportC hG U Bs (CyclicArc.elems (γ I.1.1) I.1.2)‖ ≤
        Real.exp (a * r * C.M * u * W.2.size) := by
  have hj : (W.1 : ℕ) + 1 ≤ C.k := W.1.isLt.trans_le hk
  refine le_trans ?_ (W.exp_mul_card_traversals_le (mul_nonneg ha hr) hcount)
  refine W.2.toInsertionGroup.norm_tprod_transportC_intervals_le_of_intervalMovesLE hj π hG U Bs
    ha hr hπ ?_
  simpa only [termGroupScale, Nat.cast_pow] using hmove

end TermGroup

/-- The pointwise subtraction estimate for [WL] `lem:cross-wrapping`(i), at the transport
rate `a r M u` of Supplement `prop:operation-groups`(iv). Assumed here are the traversal
count, the reference bound and the split with a bounded unsplit insertion and bounded moves
at every point of the step space (expected from `prop:operation-groups`(iv),
[WL] `def:dressed-loop`(iii) and `cor:production-bound`). Both majorants may be infinite. -/
theorem DressedLoopForm.subtraction_bound_of_transportC {t : CoreTerm C G k}
    (F : DressedLoopForm t γ (d := d)) (π : ∀ i, UnitaryRep G (d i)) (hG : G.LieInput)
    (W : TermGroup C γ t.label.ord_le) (a r u : ℝ) (A R : ℝ≥0∞)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hπ : ∀ i, 2 * (π i).repConst ≤ a)
    (hcount : W.TraversalCountLE u)
    (href : ‖F.subtracted W‖ₑ ≤ R)
    (hsplit : ∀ x ∈ F.stepSpace, ∃ (Y : ⨂[ℂ] I : W.2.intervals,
        Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ)
      (U : GField G C.size) (Bs : List (Form1 N C.size)), ‖Y‖ₑ ≤ A ∧
      W.2.IntervalMovesLE G Bs (r / termGroupScale W) ∧
      F.insertion W (x.1.restrict (subset_univ _)) x.2 =
        Y - F.subtracted W • (⨂ₜ[ℂ] I : W.2.intervals,
          (π I.1.1).transportC hG U Bs (CyclicArc.elems (γ I.1.1) I.1.2))) :
    ∀ x ∈ F.stepSpace, ∃ Y T,
      F.insertion W (x.1.restrict (subset_univ _)) x.2 = Y - T ∧ ‖Y‖ₑ ≤ A ∧
      ‖T‖ₑ ≤ ENNReal.ofReal (Real.exp (a * r * C.M * u * W.2.size)) * R := by
  intro x hx
  obtain ⟨Y, U, Bs, hY, hmove, heq⟩ := hsplit x hx
  refine ⟨Y, _, heq, hY, ?_⟩
  rw [eNorm_smul, mul_comm]
  refine mul_le_mul' ?_ href
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (W.norm_tprod_transportC_le_of_div_le π hG U Bs ha hr hπ
    hcount hmove)

/-- The interval transports of the pair itself on [WL] `eq:production-space`, about a fixed
background, for any `r ≥ 𝖺_j` and `a ≥ 2 c_π`. The traversal count is assumed here (expected from
Supplement `prop:operation-groups`(iv)). The extension is read only on links in the Zariski
closure, including for reversed bonds ([WL] `eq:covariance-law`). -/
theorem TermGroup.norm_tprod_extension_le_of_mem_productionNbhd [CompactSpace G.carrier]
    {hk : k ≤ C.k} (W : TermGroup C γ hk) {Λ : ℝ} (c : DressedLoopConstants Λ)
    (bs : ℕ → DressedLoopBounds) (π : ∀ i, UnitaryRep G (d i)) (a r u : ℝ)
    (T : ∀ i, (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (har : (bs (W.1 + 1)).stepRadius ≤ r)
    (hπ : ∀ i, 2 * (π i).repConst ≤ a)
    (hT : ∀ i (g : zariskiClosure G.carrier), T i g = (π i).extension g)
    (hcount : W.TraversalCountLE u)
    (U : GField G C.size) (q : PairOn N (W.2.dependenceSet (8 * C.M)))
    (hq : q ∈ W.productionNbhd c bs U) :
    ‖⨂ₜ[ℂ] I : W.2.intervals,
      ((CyclicArc.elems (γ I.1.1) I.1.2).map (fun b ↦ T I.1.1 (q.toConfig.val b))).prod‖ ≤
        Real.exp (a * r * C.M * u * W.2.size) := by
  exact (W.norm_tprod_transport_le_of_mem_productionNbhd hT ha hr har hπ hq).2.trans
    (W.exp_mul_card_traversals_le (mul_nonneg ha hr) hcount)

end CoreLean.WilsonLoop
