module

public import CoreLean.RetainedSupportCovariance
public import CoreLean.WilsonLoop.Core.SupportedConfigBridge

@[expose] public section

/-!
# The gauge action on the fields on a support as upstream's `gaugeSupportedConfig`

Upstream transforms its supported configurations by a gauge transformation with
`CoreLean.RetainedVariational.gaugeSupportedConfig` (`CoreLean/RetainedSupportRestriction.lean`),
the restriction to the support of the gauge transform of the configuration continued by `1`.
This file identifies it with the gauge action on our fields on a support
(`CoreLean.WilsonLoop.SupportField.gauge`, Core `def:support`, `lem:problem-covariance`), through
`CoreLean.WilsonLoop.SupportField.toSupported`.  It is kept apart from
`Core/SupportedConfigBridge.lean` so that the lower layers of the Core do not import upstream's
covariance theory.

## Main statements

* `CoreLean.WilsonLoop.SupportField.toSupported_gauge`: the supported configuration of `U^u` is
  upstream's `gaugeSupportedConfig` of that of `U` by `u`.

## References

* Core, `def:support`, `lem:problem-covariance`.
-/

namespace CoreLean

variable {N n : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open RetainedVariational

namespace SupportField

variable [NeZero n] {G : GaugeGroup N} {D : Finset (Site n)} (S' : Lattices.SeqDom)
  (h : n = SequenceAverages.N0 S')

/-- **The gauge action is upstream's `gaugeSupportedConfig`**: the supported configuration of
`U^u` is upstream's gauge transform (`CoreLean.RetainedVariational.gaugeSupportedConfig`) of that
of `U` by `u`, transported along `h`. -/
theorem toSupported_gauge (U : SupportField G D) (u : Site n → G.carrier) :
    (U.gauge u).toSupported S' h =
      gaugeSupportedConfig S' (Site.cast h '' (D : Set (Site n)))
        (fun y ↦ (u (y.cast h.symm) : GLN)) (U.toSupported S' h) := by
  rw [gauge_eq_smul, toSupported_smul]
  rfl

end SupportField

end WilsonLoop

end CoreLean
