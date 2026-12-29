module

public import CoreLean.AverageHolo
public import CoreLean.WilsonLoop.GaugeGroup.Logarithm

/-!
# Connected gauge groups — `ConnectedSpace G.carrier`, connectedness, complexification

[WL] `sec:lattice-theory` takes the gauge group to be "a compact connected simple Lie group in a
fixed unitary realisation `G ⊂ U(N)`", and the Core (`sec:group`) "a compact connected Lie
subgroup of the unitary group `U(N)`".  Upstream's `CoreLean.GaugeGroup` records only the unitary
realisation; compactness is the typeclass
`[CompactSpace G.carrier]`, and this file sets up connectedness in the same way, as the typeclass
`[ConnectedSpace G.carrier]` on the subtype of the units in `G`.

## Main statements

* `CoreLean.GaugeGroup.connectedSpace_iff_isConnected`: `G` is a connected space if and only if its
  set of units is connected, the form `IsConnected (G.carrier : Set GLN)` of upstream's hypotheses
  `hconn`.
* `CoreLean.GaugeGroup.isConnected_carrier`: the direction `⇒`, the bridge from the typeclass to
  upstream's lemmas that take `hconn`.
* `CoreLean.GaugeGroup.carrier_le_complexified`: **a compact connected `G` lies in its
  complexification `G^c`**, upstream's `CoreLean.AverageHolo.carrier_le_complexified` with
  compactness and connectedness as typeclasses.

## Implementation notes

* **Why a typeclass.**  Connectedness is a property of the topological space `G.carrier`, used
  unchanged by every statement that needs it; as an explicit hypothesis
  `hconn : IsConnected (G.carrier : Set GLN)` it is threaded by hand through every signature
  between its uses and the main theorem.  The use which our statements reach, through upstream's
  lemmas, is `G ⊂ G^c` (`lem:logarithm`(ii), `CoreLean.GaugeGroup.carrier_le_complexified`).
  The Core also uses connectedness for `det Ad_u = 1`, in the proof of
  `thm:fluctuation-coordinates` (`eq:central-jacobian`) and in `lem:jacobian-factor`(ii); no Lean
  statement reaches that use yet, and `lem:jacobian-factor`(ii) will take
  `[ConnectedSpace G.carrier]`.
  This is Mathlib's unbundled style, parallel to `[CompactSpace G.carrier]`.  For `SU(N)` the
  instance comes from
  `CoreLean.GaugeGroup.pathConnectedSpace_specialUnitary` through
  `PathConnectedSpace.connectedSpace`.
* **Why not a field of `CoreLean.GaugeGroup`.**  That structure is upstream's, and a field would
  exclude the disconnected groups (`ℤ_N`, `O(N)`) from every statement, including the many that
  do not use connectedness; compactness is not a field either.
* **The bridge.**  Upstream's lemmas take `hconn` explicitly and stay unchanged; a statement with
  `[ConnectedSpace G.carrier]` calls them with `G.isConnected_carrier`.  Conversely, a caller that
  holds `hconn` gets the instance from `G.connectedSpace_iff_isConnected.2 hconn` or from Mathlib's
  `Subtype.connectedSpace hconn`, since the subtype of `G.carrier` and that of its set of units
  agree by `rfl`.
* **Closedness.**  Upstream's hypothesis `(hGc : IsClosed G.mats)` is equivalent to
  `[CompactSpace G.carrier]` (`CoreLean.GaugeGroup.compactSpace_iff_isClosed`); our statements
  take the typeclass, and call upstream's lemmas with `CoreLean.GaugeGroup.isClosed_mats`, as the
  wrapper below does.
* **Convention.**  A statement that uses connectedness takes `[ConnectedSpace G.carrier]` and
  reaches upstream's lemmas through `CoreLean.GaugeGroup.isConnected_carrier`; the explicit
  `hconn` remains only in upstream's files.

## References

* [WL] `sec:lattice-theory`; the Core `sec:group`, `lem:logarithm`(ii), `def:group`(i) (for
  `G^c`).
-/

@[expose] public section

namespace CoreLean

namespace GaugeGroup

variable {N : ℕ} (G : GaugeGroup N)

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **A gauge group is a connected space if and only if its set of units is connected**: the
typeclass form `ConnectedSpace G.carrier` and the set form `IsConnected (G.carrier : Set GLN)` of
upstream's hypotheses `hconn` agree (`isConnected_iff_connectedSpace`). -/
theorem connectedSpace_iff_isConnected :
    ConnectedSpace G.carrier ↔ IsConnected (G.carrier : Set GLN) :=
  isConnected_iff_connectedSpace.symm

/-- **The set of units of a connected gauge group is connected**: the bridge from the typeclass
`[ConnectedSpace G.carrier]` to upstream's lemmas that take
`hconn : IsConnected (G.carrier : Set GLN)`. -/
theorem isConnected_carrier [ConnectedSpace G.carrier] : IsConnected (G.carrier : Set GLN) :=
  G.connectedSpace_iff_isConnected.1 ‹_›

/-- **A compact connected gauge group lies in its complexification**, `G ⊆ G^c` (Core
`lem:logarithm`(ii), "in particular `G ⊂ G^c`"): upstream's
`CoreLean.AverageHolo.carrier_le_complexified`, with compactness and connectedness as
typeclasses; the closedness of the set of matrices is `CoreLean.GaugeGroup.isClosed_mats`. -/
theorem carrier_le_complexified [CompactSpace G.carrier] [ConnectedSpace G.carrier] :
    G.carrier ≤ G.complexified :=
  AverageHolo.carrier_le_complexified G G.isClosed_mats G.isConnected_carrier

end GaugeGroup

end CoreLean
