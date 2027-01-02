module

public import CoreLean.WilsonLoop.Cluster.RootMatch
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Periodic
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecificLimits.Normed

/-!
# The line and corner coefficients

The coefficients of the step factor ([WL] `def:step-factor`) are formed from the densities of the
line gas and of the bent-path gas (`CoreLean.WilsonLoop.ClusterGas.density`), gases of weighted
clusters on `ℤ`: the line coefficient `κ_v` is the sum of the density of the line gas over one
period (`eq:line-coefficient`), the coefficient `μ^𝐑` of an `𝐑`-step its mean over one period
(`eq:r-coefficients`), and the corner coefficient `ζ_{v,w}` (or `ζ^𝐑`) the sum over `ℤ` of the
excess of the density of the bent path over those of its two rays (`eq:corner-coefficient`).
This file defines them for arbitrary cluster gases on `ℤ` and proves the bounds of
`lem:coefficients` which follow from bounds on the densities.

## Main definitions

* `ClusterGas.lineCoeff`: `κ = Σ_{b=0}^{p-1} a(b)` (`eq:line-coefficient`).
* `ClusterGas.meanLineCoeff`: `μ = (1/p) Σ_{b=0}^{p-1} a(b)` (`eq:r-coefficients`).
* `ClusterGas.cornerExcess`, `ClusterGas.cornerCoeff`: `a_{v,w}(b) - k_{v,w}(b)` and
  `ζ = Σ_{b ∈ ℤ} (a_{v,w}(b) - k_{v,w}(b))` (`eq:corner-coefficient`, `eq:r-coefficients`).
* `ClusterGas.CrossingCost g D c`: the clusters with positions on both sides of `0` have weights
  `D ≥ c|b|` at their positions (`eq:network-diameter`).

## Main statements

* `ClusterGas.norm_lineCoeff_le`, `ClusterGas.norm_meanLineCoeff_le`: `|κ| ≤ pC` and `|μ| ≤ C` if
  `|a| ≤ C` (`lem:coefficients`(i)).
* `ClusterGas.lineCoeff_mul`, `ClusterGas.meanLineCoeff_mul`: for a `p`-periodic density the sum
  over `n p` traversals is `n κ`, and the mean `κ / p` does not depend on the multiple of the
  period over which it is taken.
* `ClusterGas.summable_norm_cornerExcess`, `ClusterGas.norm_cornerCoeff_le`: exponential decay of
  `a_{v,w} - k_{v,w}` gives the absolute convergence of `ζ` and `|ζ| ≤ C(1 + y)/(1 - y)`
  (`lem:coefficients`(ii), `eq:corner-coefficient-bound`).
* `ClusterGas.norm_cornerExcess_le_of_rootMatch`: `|a_{v,w}(b) - k_{v,w}(b)| ≤ 2C e^{-c|b|}` if the
  three gases have the root bound `C` and the bent path matches the line of each ray at its
  traversals `b`, up to clusters of cost at least `c|b|` (`lem:coefficients`(ii)).
* `ClusterGas.norm_cornerExcess_le`: the same bound if the bent path agrees with its rays on the
  two half-lines and crossing the corner costs `c|b|`.

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:coefficients`,
  `eq:line-coefficient`, `eq:corner-coefficient`, `lem:coefficients`, `def:r-coefficients`,
  `def:step-factor`, `lem:locality`, `eq:root-bound`, `eq:network-diameter`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

namespace ClusterGas

variable {K K₁ K₂ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The line coefficients -/

/-- **The line coefficient** ([WL] `eq:line-coefficient`): `κ = Σ_{b=0}^{p-1} a(b)`, the sum of
the density over one period. -/
def lineCoeff (g : ClusterGas K ℤ E) (p : ℕ) : E := ∑ b ∈ range p, g.density b

/-- **The line coefficient of an `𝐑`-step** ([WL] `eq:r-coefficients`):
`μ = (1/p) Σ_{b=0}^{p-1} a(b)`, the mean of the density over one period. The source has `p ≥ 1`;
here `p = 0` is allowed, with `meanLineCoeff g 0 = 0` (the empty sum, and `(0 : ℝ)⁻¹ = 0`). -/
def meanLineCoeff (g : ClusterGas K ℤ E) (p : ℕ) : E := (p : ℝ)⁻¹ • g.lineCoeff p

/-- **The line coefficient over several periods**: for a `p`-periodic density
(`lem:coefficients`(i)), the sum over `n p` traversals is `n` times the sum over `p` of them. -/
theorem lineCoeff_mul (g : ClusterGas K ℤ E) {p : ℕ} (h : Function.Periodic g.density (p : ℤ))
    (n : ℕ) : g.lineCoeff (n * p) = n • g.lineCoeff p :=
  h.sum_range_mul n

/-- **The mean over one period does not depend on the period**: for a `p`-periodic density, the
mean over `n p` traversals, `n ≠ 0`, is the mean over `p` of them. So the line term `κ_v / Π_j` of
[WL] `eq:step-factor` and the coefficient `μ^𝐑` of `eq:r-coefficients` are the same for every
multiple of a period of the density. -/
theorem meanLineCoeff_mul (g : ClusterGas K ℤ E) {p : ℕ} (h : Function.Periodic g.density (p : ℤ))
    {n : ℕ} (hn : n ≠ 0) : g.meanLineCoeff (n * p) = g.meanLineCoeff p := by
  rw [meanLineCoeff, meanLineCoeff, g.lineCoeff_mul h, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    Nat.cast_mul, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hn),
    one_mul]

/-- The bound on the line coefficient of [WL] `lem:coefficients`(i): `|κ| ≤ pC` if `|a| ≤ C`. -/
theorem norm_lineCoeff_le (g : ClusterGas K ℤ E) (p : ℕ) {C : ℝ}
    (hC : ∀ b, ‖g.density b‖ ≤ C) : ‖g.lineCoeff p‖ ≤ p * C := by
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_sum fun b (_ : b ∈ range p) => hC b

/-- The bound on the line coefficient of an `𝐑`-step: `|μ| ≤ C` if `|a| ≤ C`. -/
theorem norm_meanLineCoeff_le (g : ClusterGas K ℤ E) (p : ℕ) {C : ℝ}
    (hC : ∀ b, ‖g.density b‖ ≤ C) : ‖g.meanLineCoeff p‖ ≤ C := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simpa [meanLineCoeff] using (norm_nonneg _).trans (hC 0)
  rw [meanLineCoeff, norm_smul, norm_inv, Real.norm_natCast, inv_mul_le_iff₀ (by positivity)]
  exact g.norm_lineCoeff_le p hC

/-! ### The corner coefficients -/

/-- The excess of the bent path over its two rays at the position `b` ([WL]
`eq:corner-coefficient`): `a_{v,w}(b) - k_{v,w}(b)`, with `k_{v,w}(b)` the density of the
incoming line `gIn` for `b < 0` and of the outgoing line `gOut` for `b ≥ 0`. -/
def cornerExcess (gB : ClusterGas K ℤ E) (gIn : ClusterGas K₁ ℤ E) (gOut : ClusterGas K₂ ℤ E)
    (b : ℤ) : E :=
  gB.density b - if b < 0 then gIn.density b else gOut.density b

/-- **The corner coefficient** ([WL] `eq:corner-coefficient`):
`ζ = Σ_{b ∈ ℤ} (a_{v,w}(b) - k_{v,w}(b))`. -/
def cornerCoeff (gB : ClusterGas K ℤ E) (gIn : ClusterGas K₁ ℤ E) (gOut : ClusterGas K₂ ℤ E) :
    E :=
  ∑' b, cornerExcess gB gIn gOut b

/-- **Absolute convergence of the corner coefficient** ([WL] `lem:coefficients`(ii)): if
`|a_{v,w}(b) - k_{v,w}(b)| ≤ C y^{|b|}` with `|y| < 1`, the series of `ζ` converges
absolutely. -/
theorem summable_norm_cornerExcess (gB : ClusterGas K ℤ E) (gIn : ClusterGas K₁ ℤ E)
    (gOut : ClusterGas K₂ ℤ E) {C y : ℝ} (hy : |y| < 1)
    (h : ∀ b, ‖cornerExcess gB gIn gOut b‖ ≤ C * y ^ b.natAbs) :
    Summable fun b => ‖cornerExcess gB gIn gOut b‖ :=
  ((summable_pow_natAbs_of_abs_lt_one hy).mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) h

/-- **The bound on the corner coefficient** ([WL] `lem:coefficients`(ii),
`eq:corner-coefficient-bound`): if `|a_{v,w}(b) - k_{v,w}(b)| ≤ C y^{|b|}` with `|y| < 1`, then
`|ζ| ≤ C(1 + y)/(1 - y)`. -/
theorem norm_cornerCoeff_le (gB : ClusterGas K ℤ E) (gIn : ClusterGas K₁ ℤ E)
    (gOut : ClusterGas K₂ ℤ E) {C y : ℝ} (hy : |y| < 1)
    (h : ∀ b, ‖cornerExcess gB gIn gOut b‖ ≤ C * y ^ b.natAbs) :
    ‖cornerCoeff gB gIn gOut‖ ≤ C * ((1 + y) / (1 - y)) :=
  tsum_of_norm_bounded ((hasSum_pow_natAbs_of_abs_lt_one hy).mul_left C) h

/-! ### The decay of the excess of the bent path -/

/-- **Clusters which cross the corner are costly**. This consequence of [WL]
`eq:network-diameter` is used for gases which agree on the rays. The weight `D` is nonnegative,
and a cluster with positions `b' < 0 ≤ b` has `c|b| ≤ D(Γ)` and `c|b'| ≤ D(Γ)`.

In [WL] `D = a°` and `c = 2c^T_E`: the network of such a cluster, on the bent path or on a line,
contains the sites of the traversals `b` and `b'`, at distance at least `max(|b|, |b'|)` from
each other, and `a°(Γ) ≥ 2c^T_E diam N(Γ)` (`eq:network-diameter`). -/
structure CrossingCost (g : ClusterGas K ℤ E) (D : K → ℝ) (c : ℝ) : Prop where
  nonneg (Γ : K) : 0 ≤ D Γ
  le (Γ : K) {b b' : ℤ} : b ∈ g.positions Γ → b' ∈ g.positions Γ → b' < 0 → 0 ≤ b →
    c * b.natAbs ≤ D Γ ∧ c * b'.natAbs ≤ D Γ

omit [NormedSpace ℝ E] in
/-- Gases which agree on the incoming ray `{b < 0}` match at every `b < 0`, up to clusters of cost
`c|b|`, if the clusters which cross the corner cost `c|b|` in both. -/
lemma AgreeOn.nonempty_rootMatch_of_neg {g : ClusterGas K ℤ E} {g' : ClusterGas K₁ ℤ E}
    {D : K → ℝ} {D' : K₁ → ℝ} {c : ℝ} (h : g.AgreeOn g' (Set.Iio 0)) (hc : g.CrossingCost D c)
    (hc' : g'.CrossingCost D' c) {b : ℤ} (hb : b < 0) :
    Nonempty (g.RootMatch g' b b D D' (c * b.natAbs) 0) := by
  refine h.nonempty_rootMatch b (fun Γ hΓ hS => ?_) (fun Γ hΓ hS => ?_) <;>
    obtain ⟨b', hb', hb'S⟩ := Set.not_subset.1 hS
  · exact (hc.le Γ hb' hΓ hb (not_lt.1 hb'S)).2
  · exact (hc'.le Γ hb' hΓ hb (not_lt.1 hb'S)).2

omit [NormedSpace ℝ E] in
/-- Gases which agree on the outgoing ray `{b ≥ 0}` match at every `b ≥ 0`, up to clusters of cost
`c|b|`, if the clusters which cross the corner cost `c|b|` in both. -/
lemma AgreeOn.nonempty_rootMatch_of_nonneg {g : ClusterGas K ℤ E} {g' : ClusterGas K₁ ℤ E}
    {D : K → ℝ} {D' : K₁ → ℝ} {c : ℝ} (h : g.AgreeOn g' (Set.Ici 0)) (hc : g.CrossingCost D c)
    (hc' : g'.CrossingCost D' c) {b : ℤ} (hb : 0 ≤ b) :
    Nonempty (g.RootMatch g' b b D D' (c * b.natAbs) 0) := by
  refine h.nonempty_rootMatch b (fun Γ hΓ hS => ?_) (fun Γ hΓ hS => ?_) <;>
    obtain ⟨b', hb', hb'S⟩ := Set.not_subset.1 hS
  · exact (hc.le Γ hΓ hb' (not_le.1 hb'S) hb).1
  · exact (hc'.le Γ hΓ hb' (not_le.1 hb'S) hb).1

/-- **The excess of the bent path decays exponentially, from matches at the roots** ([WL]
`lem:coefficients`(ii)): let the bent path match the incoming line at every `b < 0` and the
outgoing line at every `b ≥ 0`, with equal weights, up to clusters of cost at least `c|b|` (assumed
here; expected from `lem:locality`(i) for the clusters whose network has diameter less than `|b|`,
and from `eq:network-diameter` for the others). Under the root bound `C` with nonnegative costs in
the three gases (`eq:root-bound`), `|a_{v,w}(b) - k_{v,w}(b)| ≤ 2C e^{-c|b|}`. -/
theorem norm_cornerExcess_le_of_rootMatch [CompleteSpace E] {gB : ClusterGas K ℤ E}
    {gIn : ClusterGas K₁ ℤ E} {gOut : ClusterGas K₂ ℤ E} {DB : K → ℝ} {D₁ : K₁ → ℝ}
    {D₂ : K₂ → ℝ} {c C : ℝ} (h0B : 0 ≤ DB) (h0₁ : 0 ≤ D₁) (h0₂ : 0 ≤ D₂)
    (hB : gB.RootBounded DB C) (h₁ : gIn.RootBounded D₁ C) (h₂ : gOut.RootBounded D₂ C)
    (hIn : ∀ b < 0, Nonempty (gB.RootMatch gIn b b DB D₁ (c * b.natAbs) 0))
    (hOut : ∀ b, 0 ≤ b → Nonempty (gB.RootMatch gOut b b DB D₂ (c * b.natAbs) 0)) (b : ℤ) :
    ‖cornerExcess gB gIn gOut b‖ ≤ 2 * C * Real.exp (-c) ^ b.natAbs := by
  have hfin : 0 + Real.exp (-(c * b.natAbs)) * (C + C) = 2 * C * Real.exp (-c) ^ b.natAbs := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [cornerExcess]
  split_ifs with hb
  · obtain ⟨m⟩ := hIn b hb
    exact (m.norm_density_sub_le h0B h0₁ hB h₁).trans_eq hfin
  · obtain ⟨m⟩ := hOut b (not_lt.1 hb)
    exact (m.norm_density_sub_le h0B h0₂ hB h₂).trans_eq hfin

/-- **The excess of the bent path decays exponentially, for gases which agree on the rays** ([WL]
`lem:coefficients`(ii)): if the clusters of the bent path within the incoming ray `{b < 0}` are
those of the incoming line, and those within the outgoing ray `{b ≥ 0}` those of the outgoing line,
with the same weights, and the three gases have the root bound `C` with weights `D`
(`eq:root-bound`) under which the clusters which cross the corner cost `c|b|`
(`eq:network-diameter`), then `|a_{v,w}(b) - k_{v,w}(b)| ≤ 2C e^{-c|b|}`.

The agreement of all clusters within a ray is stronger than `lem:locality`(i), which concerns the
clusters with a short network; `ClusterGas.norm_cornerExcess_le_of_rootMatch` asks only for
those. -/
theorem norm_cornerExcess_le [CompleteSpace E] {gB : ClusterGas K ℤ E}
    {gIn : ClusterGas K₁ ℤ E} {gOut : ClusterGas K₂ ℤ E} {DB : K → ℝ} {D₁ : K₁ → ℝ}
    {D₂ : K₂ → ℝ} {c C : ℝ} (hIn : gB.AgreeOn gIn (Set.Iio 0))
    (hOut : gB.AgreeOn gOut (Set.Ici 0)) (hB : gB.RootBounded DB C)
    (h₁ : gIn.RootBounded D₁ C) (h₂ : gOut.RootBounded D₂ C) (hcB : gB.CrossingCost DB c)
    (hc₁ : gIn.CrossingCost D₁ c) (hc₂ : gOut.CrossingCost D₂ c) (b : ℤ) :
    ‖cornerExcess gB gIn gOut b‖ ≤ 2 * C * Real.exp (-c) ^ b.natAbs :=
  norm_cornerExcess_le_of_rootMatch hcB.nonneg hc₁.nonneg hc₂.nonneg hB h₁ h₂
    (fun _ hb => hIn.nonempty_rootMatch_of_neg hcB hc₁ hb)
    (fun _ hb => hOut.nonempty_rootMatch_of_nonneg hcB hc₂ hb) b

end ClusterGas

end CoreLean.WilsonLoop
