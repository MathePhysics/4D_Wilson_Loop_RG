module

public import CoreLean.WilsonLoop.Core.StepOperatorsTransport
public import CoreLean.WilsonLoop.Core.UnitFormCovariance

/-!
# Gauge covariance of the form of a step with an independent current

The form `Δ^{(k)}(U, j)` of a step with an independent current `j` (Supplement
`S-prop:current-terms`(b), `stepUnitForm`) is covariant under the gauge action as the form of the
unit lattice is (Core `thm:unit-lattice`(iv), `unitForm_gauge`): the operators `G₁(U, j)` and
`(Q G₁(U, j) Q^*)ᴰ - 𝖺` at the transformed pair and the current `Ad_u j`, and the operator
`H₁(U, J(U))` of the current term (frozen at the current of the pair), are the conjugates of those
at the pair and `j` (`Core/StepOperatorsTransport.lean`, along the transport
`UnitFormData.transport_gauge`), and the form for given operators and a current is covariant
(`unitFormWith_gauge`).

## Main statements

* `CoreLean.WilsonLoop.stepUnitForm_gauge`: `Δ^{(k)}` at `(U^u, Ad_u j)` and `(Ad_v B, Ad_v B')`
  is `Δ^{(k)}` at `(U, j)` and `(B, B')`, `v` the values of `u` at the sites of `T^{(n)}`.

## References

* Supplement `S-prop:current-terms`(b), `S-eq:step-form`, `S-eq:g-one-inverse`.
* Core `thm:unit-lattice`(iv) and its proof, `thm:propagators`(iii).
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open Lattices SequenceIndex SequenceAverages PairConcrete CompressedInverse ConcretePairing

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} [NeZero (L * m)]
  {d : UnitFormData N L m}
  {u : Site (SequenceAverages.N0 d.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

omit [NeZero (L * m)] in
/-- **`G₁(U, j)` is covariant** (Supplement `S-eq:g-one-inverse`; Core `thm:propagators`(iii)): at
a pair at which the transports read by the operators are means, for `u` with values in `G`,
`G₁(U^u, Ad_u j) = Ad_u G₁(U, j) Ad_u⁻¹`; the Hessian is covariant before compression
(`SFCov.hessOp_gauge_of_mem_lieCStabilizer`), so that `h` is
(`Data.Transport.gaugeInvariantHessian_map`). -/
theorem UnitFormData.stepG1_gauge (hd : d.pair.HasMeanTransports) (hu : ∀ x, u x ∈ G.carrier)
    (j : Form1 N (SequenceAverages.N0 d.S)) :
    (d.gauge u).pair.stepG1 hG (AdF1 u j) = (SFCov.AdL1LE d.S u).conj (d.pair.stepG1 hG j) := by
  have ht := UnitFormData.transport_gauge hG hd hu
  refine ht.stepG1_eq (ht.compress_gaugeInvariantHessian_map_of_map
    (ht.gaugeInvariantHessian_map fun A ↦ ?_)) j
  exact SFCov.hessOp_gauge_of_mem_lieCStabilizer _ hG (aC_ne d.S) A d.U u
    fun x ↦ GaugeGroup.carrier_le_lieCStabilizer (hu x)

/- The operators of the step are compared through their arguments, not unfolded: the unifier
otherwise unfolds them when it compares the data at the transformed pair with the transformed pair
of the data. -/
attribute [local irreducible] blockOperatorOf hdrazin in
/-- **`S-prop:current-terms`(b) under the gauge action**: at a pair at which the transports read
by the form are means (`UnitFormData.HasMeanTransports`), under a gauge transformation `u` of
`T^{(0)}` with values in `G`,
`Δ^{(k)}_{(U^u, Ad_u j)}(Ad_v B, Ad_v B') = Δ^{(k)}_{(U, j)}(B, B')`, `v` the values of `u` at the
sites of `T^{(n)}` (`UnitFormData.siteGauge`), for every current `j`. -/
theorem stepUnitForm_gauge (hd : d.HasMeanTransports) (hu : ∀ x, u x ∈ G.carrier)
    (hn : d.n ≤ d.S.k) (j : Form1 N (SequenceAverages.N0 d.S)) (B B' : Form1 N (L * m)) :
    stepUnitForm hG (d.gauge u) (AdF1 u j) (AdF1 (d.siteGauge u) B)
        (AdF1 (d.siteGauge u) B') =
      stepUnitForm hG d j B B' := by
  have ht := UnitFormData.transport_gauge hG hd.pair hu
  have hG₁ := UnitFormData.stepG1_gauge hG hd.pair hu j
  have hG₁J := UnitFormData.stepG1_gauge hG hd.pair hu d.J
  exact unitFormWith_gauge hd.gaugeSites hu hn (ht.blockOperatorOf_eq hG₁) (ht.hdrazin_eq hG₁J) j
    B B'

end WilsonLoop

end CoreLean
