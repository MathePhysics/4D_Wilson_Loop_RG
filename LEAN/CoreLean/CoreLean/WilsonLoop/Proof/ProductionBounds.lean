module

public import CoreLean.WilsonLoop.Proof.DressedLoopClass

/-!
# Production bounds for the reference gas

## Main definitions

* `DressedLoopForm.HasRootBoundInputs` collects the geometry and production estimates
  for Kotecký–Preiss on the reference gas.
* `DressedLoopForm.HasProductionBounds` also assumes summable insertion and cross weights
  on the support of the fixed term `t`, and no attached groups if `t` has no large fields.

## Main statements

* `IsDressedCore.toHasRootBoundInputs` and `IsDressedCore.toHasProductionBounds` extract the
  respective inputs from the core clauses of the class.

## Implementation notes

At a new step one needs the production estimates before proving absolute convergence
of the cluster series and of the dressed family sum. Neither series occurs in the inputs.
The reference gas does not depend on `θ`, so the root estimate can also be applied to
`F.withoutTheta` when the production clause is available at `θ = 0` as in [WL].

## References

[WL] `def:dressed-loop`, `eq:production-clause`, `lem:root-bound`, `eq:exact-factorisation`.
-/

public section

open scoped ENNReal Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.DressedLoopForm

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {k : ℕ} {t : CoreTerm C G k}
  {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {d : κ → ℕ}
  (F : DressedLoopForm t γ (d := d)) {Λ : ℝ}

/-- The inputs from [WL] `def:dressed-loop` used for `lem:root-bound`. These are assumed
here, before proving the cluster bound in clause (i). -/
structure HasRootBoundInputs (c : DressedLoopConstants Λ) (b : DressedLoopBounds) : Prop where
  /-- Nonnegativity of the interaction exponent in [WL] `def:dressed-loop`(i). -/
  θ_nonneg : ∀ W ∈ F.groups, 0 ≤ F.θ W
  /-- The size controls the cube and traversal counts as in [WL] `def:dressed-loop`(vii). -/
  geomSize_le : ∀ W ∈ F.groups, W.2.geomSize C.M ≤ unitConstant Λ * W.2.size
  /-- The one-site neighbourhood of a group's domain meets the domain of every
  incompatible group ([WL] `def:dressed-loop`(vii)). -/
  domains_meet : ∀ W ∈ F.groups, ∀ W' ∈ F.groups, F.Incompatible W W' →
    ¬Disjoint (siteNbhd ((C.groupGrid t.label.ord_le W.1).unionSites W.2.domain) 1)
      ((C.groupGrid t.label.ord_le W'.1).unionSites W'.2.domain)
  /-- [WL] `eq:production-clause` at each traversal or cube on a term without large fields. -/
  tsum_productionWeight_le : t.label.NoLargeFields → ∀ p,
    ∑' W, {W | W ∈ F.groups ∧ W.IsMadeAt p}.indicator (F.productionWeight c) W ≤
      ENNReal.ofReal b.productionBound

/-- Summability at each traversal in [WL] `eq:insertion-bound`, at the given field. -/
abbrev SummableInsertionWeight (a : ℂ) (hG : G.LieInput) (x : t.Field) : Prop :=
  ∀ 𝔫 : κ × ℕ, Summable ((F.boundGroups 𝔫).indicator fun W ↦
    Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖)

/-- Summability by step of production in [WL] `eq:cross-bound`, at the given field. -/
abbrev SummableCrossWeight (c : DressedLoopConstants Λ) (a : ℂ) (hG : G.LieInput)
    (x : t.Field) : Prop :=
  ∀ j : ℕ, Summable ((F.crossGroups j).indicator (F.crossWeight c a hG x))

/-- Inputs to [WL] `eq:exact-factorisation`. In addition to the inputs to `lem:root-bound`,
we assume summability of insertion and cross weights at each field `x` with `t.integrand x ≠ 0`.
If the fixed term `t` has no large fields, we also assume that `F` has no attached groups
(`def:dressed-loop`(ii)). -/
structure HasProductionBounds (c : DressedLoopConstants Λ) (b : DressedLoopBounds) (a : ℂ)
    (hG : G.LieInput) : Prop extends F.HasRootBoundInputs c b where
  /-- There are no attached groups without large fields ([WL] `def:dressed-loop`(ii)). -/
  attached_eq_empty : t.label.NoLargeFields → F.attached = ∅
  /-- The insertion weights of [WL] `eq:insertion-bound` are summable on the support. -/
  summable_insertionWeight : ∀ x, t.integrand x ≠ 0 → F.SummableInsertionWeight a hG x
  /-- The cross weights of [WL] `eq:cross-bound` are summable on the support. -/
  summable_crossWeight : ∀ x, t.integrand x ≠ 0 → F.SummableCrossWeight c a hG x

namespace HasProductionBounds

export HasRootBoundInputs (θ_nonneg geomSize_le domains_meet tsum_productionWeight_le)

end HasProductionBounds

variable {F} [Fintype κ] {π : ∀ c, UnitaryRep G (d c)}
  {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}

/-- The inputs of [WL] `lem:root-bound` in a dressed loop. -/
theorem IsDressedCore.toHasRootBoundInputs (h : F.IsDressedCore π c b a hG) :
    F.HasRootBoundInputs c b where
  θ_nonneg := h.θ_nonneg
  geomSize_le := h.geomSize_le
  domains_meet := h.domains_meet
  tsum_productionWeight_le := h.tsum_productionWeight_le

/-- The inputs of [WL] `lem:root-bound` and `eq:exact-factorisation` in a dressed loop. -/
theorem IsDressedCore.toHasProductionBounds (h : F.IsDressedCore π c b a hG) :
    F.HasProductionBounds c b a hG where
  toHasRootBoundInputs := h.toHasRootBoundInputs
  attached_eq_empty := h.attached_eq_empty
  summable_insertionWeight := h.summable_insertionWeight
  summable_crossWeight := h.summable_crossWeight

/-- The inputs of [WL] `lem:root-bound` for the full class. -/
theorem IsDressed.toHasRootBoundInputs (h : F.IsDressed π c b a hG) :
    F.HasRootBoundInputs c b :=
  h.toIsDressedCore.toHasRootBoundInputs

/-- The production inputs of [WL] `eq:exact-factorisation` for the full class. -/
theorem IsDressed.toHasProductionBounds (h : F.IsDressed π c b a hG) :
    F.HasProductionBounds c b a hG :=
  h.toIsDressedCore.toHasProductionBounds

end CoreLean.WilsonLoop.DressedLoopForm
