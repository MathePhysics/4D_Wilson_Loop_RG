module

public import CoreLean.WilsonLoop.Proof.DressedLoopClass

/-!
# Production bounds for the reference gas

## Main definitions

* `DressedLoopForm.HasProductionBounds` collects the inputs to the Kotecký–Preiss estimate
  and the summability of insertion norms on a term without large fields.

## Main statements

* `DressedLoopForm.IsDressed.toHasProductionBounds` supplies these inputs from the class.

## Implementation notes

At a new step one needs the production estimates before proving absolute convergence
of the cluster series and of the dressed family sum. Neither series occurs in the inputs.

## References

[WL] `def:dressed-loop`, `eq:production-clause`, `lem:root-bound`, `eq:exact-factorisation`.
-/

public section

open scoped ENNReal Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.DressedLoopForm

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {k : ℕ} {t : CoreTerm C G k}
  {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {d : κ → ℕ}
  (F : DressedLoopForm t γ (d := d)) {Λ : ℝ}

/-- Inputs to [WL] `lem:root-bound` and `eq:exact-factorisation` from `def:dressed-loop`.
We use nonnegativity of `θ` from (i), the geometry and `eq:production-clause` of (vii),
and summability in `eq:insertion-bound` and `eq:cross-bound` of (ii). Without large fields
there are no attached groups. -/
structure HasProductionBounds (c : DressedLoopConstants Λ) (b : DressedLoopBounds) (a : ℂ)
    (hG : G.LieInput) : Prop where
  θ_nonneg : ∀ W ∈ F.groups, 0 ≤ F.θ W
  geomSize_le : ∀ W ∈ F.groups, W.2.geomSize C.M ≤ unitConstant Λ * W.2.size
  domains_meet : ∀ W ∈ F.groups, ∀ W' ∈ F.groups, F.Incompatible W W' →
    ¬Disjoint (siteNbhd ((C.groupGrid t.label.ord_le W.1).unionSites W.2.domain) 1)
      ((C.groupGrid t.label.ord_le W'.1).unionSites W'.2.domain)
  tsum_productionWeight_le : t.label.NoLargeFields → ∀ p,
    ∑' W, {W | W ∈ F.groups ∧ W.IsMadeAt p}.indicator (F.productionWeight c) W ≤
      ENNReal.ofReal b.productionBound
  attached_eq_empty : t.label.NoLargeFields → F.attached = ∅
  summable_insertionWeight : ∀ x, t.integrand x ≠ 0 → ∀ 𝔫 : κ × ℕ,
    Summable ((F.boundGroups 𝔫).indicator fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖)
  summable_crossWeight : ∀ x, t.integrand x ≠ 0 → ∀ j : ℕ,
    Summable ((F.crossGroups j).indicator (F.crossWeight c a hG x))

variable {F} [Fintype κ] {π : ∀ c, UnitaryRep G (d c)}
  {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}

/-- The inputs of [WL] `lem:root-bound` and `eq:exact-factorisation` in a dressed loop. -/
theorem IsDressed.toHasProductionBounds (h : F.IsDressed π c b a hG) :
    F.HasProductionBounds c b a hG where
  θ_nonneg := h.θ_nonneg
  geomSize_le := h.geomSize_le
  domains_meet := h.domains_meet
  tsum_productionWeight_le := h.tsum_productionWeight_le
  attached_eq_empty := h.attached_eq_empty
  summable_insertionWeight := h.summable_insertionWeight
  summable_crossWeight := h.summable_crossWeight

end CoreLean.WilsonLoop.DressedLoopForm
