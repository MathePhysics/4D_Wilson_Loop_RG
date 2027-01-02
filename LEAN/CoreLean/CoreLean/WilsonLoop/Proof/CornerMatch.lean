module

public import CoreLean.WilsonLoop.Cluster.RootMatch
public import CoreLean.WilsonLoop.Proof.ReferenceGas

/-!
# Matches of the short clusters of two limit gases — the corner coefficient

In the proof of [WL] `lem:coefficients`(ii) the density of the bent path at the traversal `b` is
compared with that of a line. The clusters at `b` whose network has diameter less than `|b|`
correspond in the two gases (`lem:locality`(i)). The others are costly (`eq:network-diameter`). This
file turns such a correspondence, given with equal weights on large tori, into a
`ClusterGas.RootMatch` of the limit gases, the hypothesis of
`StepReferenceGases.cornerCoefficient_spec_of_rootMatch`.

## Main statements

* `TorusGasSequence.nonempty_rootMatch_limitGas`: the match of the limit gases at two roots from a
  correspondence of the clusters of size less than `r`, with equal weights on large tori.
* `TorusGasSequence.nonempty_rootMatch_limitGas_of_limitWeight_eq`: the same from equal limit
  weights, whatever tori they are computed on.
* `TorusGasSequence.nonempty_rootMatch_limitGas_of_limitWeight_eq_on` allows the correspondence
  to omit short clusters of zero limit weight.

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `lem:coefficients`,
  `lem:locality`, `eq:network-diameter`, `eq:cluster-tail`, `def:r-coefficients`.
-/

public section

open Filter Finset

universe u u' v w

namespace CoreLean.WilsonLoop.TorusGasSequence

variable {K : Type v} {ι : Type w}

/-- **Matching on the support of the short clusters** ([WL] `lem:coefficients`(ii)).
The sets `X` and `Y` at the roots need only contain every cluster of size less than `r` with
nonzero limit weight. If partners have equal position counts and equal limit weights, the match
has zero error and every unmatched cluster of nonzero limit weight costs at least `c * r`.

The correspondence is assumed here (expected from `lem:locality`(i) and
`prop:torus-consistency`(ii)), as are the cost bounds for clusters with nonzero weight on
infinitely many tori (expected from `eq:network-diameter`). -/
theorem nonempty_rootMatch_limitGas_of_limitWeight_eq_on {K' ι' : Type*}
    (S : TorusGasSequence.{u} K ι) (T : TorusGasSequence.{u'} K' ι')
    {b : ι} {b' : ι'} {D : K → ℝ} {D' : K' → ℝ} (size : K → ℝ) (size' : K' → ℝ)
    {c r : ℝ} (hc : 0 ≤ c)
    (hD : ∀ Γ, b ∈ S.positions Γ → (∃ᶠ m in atTop, S.torusWeight m Γ ≠ 0) → c * size Γ ≤ D Γ)
    (hD' : ∀ Γ, b' ∈ T.positions Γ → (∃ᶠ m in atTop, T.torusWeight m Γ ≠ 0) →
      c * size' Γ ≤ D' Γ)
    {X : Set K} {Y : Set K'} (e : X ≃ Y)
    (hx : ∀ Γ ∈ X, b ∈ S.positions Γ) (hy : ∀ Γ ∈ Y, b' ∈ T.positions Γ)
    (hS : ∀ Γ, b ∈ S.positions Γ → S.limitWeight Γ ≠ 0 → size Γ < r → Γ ∈ X)
    (hT : ∀ Γ, b' ∈ T.positions Γ → T.limitWeight Γ ≠ 0 → size' Γ < r → Γ ∈ Y)
    (hcard : ∀ Γ : X, #(S.positions Γ) = #(T.positions (e Γ)))
    (hw : ∀ Γ : X, S.limitWeight Γ = T.limitWeight (e Γ)) :
    Nonempty (S.limitGas.RootMatch T.limitGas b b' D D' (c * r) 0) := by
  refine ⟨.ofWeightEq e hx hy hcard hw (fun Γ h hb h0 ↦ ?_) (fun Γ h hb h0 ↦ ?_)⟩
  · have hr : r ≤ size Γ := not_lt.1 fun hlt ↦ h (hS Γ hb h0 hlt)
    exact (mul_le_mul_of_nonneg_left hr hc).trans (hD Γ hb (S.frequently_torusWeight_ne_zero h0))
  · have hr : r ≤ size' Γ := not_lt.1 fun hlt ↦ h (hT Γ hb h0 hlt)
    exact (mul_le_mul_of_nonneg_left hr hc).trans (hD' Γ hb (T.frequently_torusWeight_ne_zero h0))

/-- **A match of two limit gases from their short clusters, with equal limit weights** ([WL]
`lem:coefficients`(ii)): let the clusters of size less than `r` at the roots `b` and `b'`
correspond, with the same number of positions and the same limit weights, and let `c · size ≤ D` for
every cluster at the root whose weight is nonzero on infinitely many tori. Then the limit gases
match at `b` and `b'` with the error `0`, up to clusters of cost at least `cr`.

The correspondence `e`, `hcard`, `hw` is assumed here (expected from `lem:locality`(i) and
`prop:torus-consistency`(ii)), and so are the costs `hD`, `hD'` (expected from
`eq:network-diameter`). -/
theorem nonempty_rootMatch_limitGas_of_limitWeight_eq {K' ι' : Type*} (S : TorusGasSequence.{u} K ι)
    (T : TorusGasSequence.{u'} K' ι') {b : ι} {b' : ι'} {D : K → ℝ} {D' : K' → ℝ}
    (size : K → ℝ) (size' : K' → ℝ) {c r : ℝ} (hc : 0 ≤ c)
    (hD : ∀ Γ, b ∈ S.positions Γ → (∃ᶠ m in atTop, S.torusWeight m Γ ≠ 0) → c * size Γ ≤ D Γ)
    (hD' : ∀ Γ, b' ∈ T.positions Γ → (∃ᶠ m in atTop, T.torusWeight m Γ ≠ 0) →
      c * size' Γ ≤ D' Γ)
    (e : {Γ | b ∈ S.positions Γ ∧ size Γ < r} ≃ {Γ | b' ∈ T.positions Γ ∧ size' Γ < r})
    (hcard : ∀ Γ : {Γ | b ∈ S.positions Γ ∧ size Γ < r},
      #(S.positions Γ) = #(T.positions (e Γ)))
    (hw : ∀ Γ : {Γ | b ∈ S.positions Γ ∧ size Γ < r}, S.limitWeight Γ = T.limitWeight (e Γ)) :
    Nonempty (S.limitGas.RootMatch T.limitGas b b' D D' (c * r) 0) :=
  S.nonempty_rootMatch_limitGas_of_limitWeight_eq_on T size size' hc hD hD' e
    (fun _ h ↦ h.1) (fun _ h ↦ h.1)
    (fun _ hb _ hlt ↦ ⟨hb, hlt⟩) (fun _ hb _ hlt ↦ ⟨hb, hlt⟩) hcard hw

/-- **A match of two limit gases from their short clusters** ([WL] `lem:coefficients`(ii)): let the
clusters of size less than `r` at the roots `b` and `b'` correspond, with the same number of
positions and, for each of them, the same weights on all large tori, and let `c · size ≤ D` for
every cluster at the root whose weight is nonzero on infinitely many tori. Then the limit gases
match at `b` and `b'` with the error `0`, up to clusters of cost at least `cr`.

In [WL] the size is the diameter of the network, `D = a°`, `c = 2c^T_E` and `r = |b|`. The
correspondence `e`, `hcard`, `hw` is assumed here (expected from `lem:locality`(i)), and so are the
costs `hD`, `hD'` (expected from `eq:network-diameter`). -/
theorem nonempty_rootMatch_limitGas {K' ι' : Type*} (S : TorusGasSequence.{u} K ι)
    (T : TorusGasSequence.{u'} K' ι') {b : ι} {b' : ι'} {D : K → ℝ} {D' : K' → ℝ}
    (size : K → ℝ) (size' : K' → ℝ) {c r : ℝ} (hc : 0 ≤ c)
    (hD : ∀ Γ, b ∈ S.positions Γ → (∃ᶠ m in atTop, S.torusWeight m Γ ≠ 0) → c * size Γ ≤ D Γ)
    (hD' : ∀ Γ, b' ∈ T.positions Γ → (∃ᶠ m in atTop, T.torusWeight m Γ ≠ 0) →
      c * size' Γ ≤ D' Γ)
    (e : {Γ | b ∈ S.positions Γ ∧ size Γ < r} ≃ {Γ | b' ∈ T.positions Γ ∧ size' Γ < r})
    (hcard : ∀ Γ : {Γ | b ∈ S.positions Γ ∧ size Γ < r},
      #(S.positions Γ) = #(T.positions (e Γ)))
    (hw : ∀ Γ : {Γ | b ∈ S.positions Γ ∧ size Γ < r},
      ∀ᶠ m in atTop, S.torusWeight m Γ = T.torusWeight m (e Γ)) :
    Nonempty (S.limitGas.RootMatch T.limitGas b b' D D' (c * r) 0) :=
  S.nonempty_rootMatch_limitGas_of_limitWeight_eq T size size' hc hD hD' e hcard fun Γ =>
    S.limitWeight_eq_of_eventuallyEq T (hw Γ)

end CoreLean.WilsonLoop.TorusGasSequence
