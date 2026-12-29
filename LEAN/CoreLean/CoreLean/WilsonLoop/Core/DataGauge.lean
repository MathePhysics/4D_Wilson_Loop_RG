module

public import CoreLean.WilsonLoop.Core.VariationalCovariance

/-!
# The gauge action on data: compositions

The gauge transform `Data.gauge` of data by a gauge transformation of the fine lattice
(`Core/VariationalCovariance.lean`, Core `lem:average`(iii)) commutes with the constructions of
data from fields: the averages of all orders of a field (`Data.averages`) and the data pieced
together from two data (`Data.piecewise`).  This file proves these commutations and the
measurability of the gauge transform as a composition lemma.

## Main results

* `Measurable.data_gauge`: the gauge transform `f(a)^{u(a)}` of data is a Borel function of `a`
  if the data `f` and the transformation `u` are.
* `CoreLean.WilsonLoop.Data.averages_gauge`: `M^i(V^u) = M^i(V)^{u_i}` for all orders `i`, the
  Core's `lem:average`(iii) for the averages of all orders.
* `CoreLean.WilsonLoop.Data.piecewise_gauge`: the gauge transform of pieced data is pieced from
  the gauge transforms.

## Implementation notes

These lemmas belong next to `Data.gauge` and `Data.measurable_gauge` in
`Core/VariationalCovariance.lean`; they are in a file of their own while that file is being
changed elsewhere.

## References

* Core, `lem:average`(iii), `lem:problem-covariance`.
-/

@[expose] public section

open MeasureTheory

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {S : Scales}

/-- **The gauge transform of data is a Borel function** of the data and the transformation
(`Data.measurable_gauge`). -/
@[fun_prop]
theorem _root_.Measurable.data_gauge {α : Type*} [MeasurableSpace α] {f : α → Data G S}
    {u : α → Site S.size → G.carrier} (hf : Measurable f) (hu : Measurable u) :
    Measurable fun a ↦ (f a).gauge (u a) := by
  -- elaborated without the expected type: unifying with it unfolds `Data.gauge`
  have h := Data.measurable_gauge.comp (hu.prodMk hf)
  exact h

namespace Data

/-- **The gauge transform of pieced data is pieced from the gauge transforms**: a gauge
transformation acts bond by bond. -/
theorem piecewise_gauge (B : ∀ i, i ≤ S.k → Finset (Fin 4 × Site (S.cellNum i)))
    (W W' : Data G S) (u : Site S.size → G.carrier) :
    (piecewise B W W').gauge u = piecewise B (W.gauge u) (W'.gauge u) := by
  funext i
  by_cases hi : i ≤ S.k
  · funext μ y
    rw [gauge_apply_of_le _ _ hi]
    by_cases h : (μ, y) ∈ B i hi
    · simp only [GField.gauge, piecewise_apply_of_mem hi h, gauge_apply_of_le _ _ hi]
    · simp only [GField.gauge, piecewise_apply_of_notMem hi h, gauge_apply_of_le _ _ hi]
  · rw [gauge_apply_of_not_le _ _ hi, piecewise_apply_of_not_le _ _ hi,
      piecewise_apply_of_not_le _ _ hi, gauge_apply_of_not_le _ _ hi]

variable [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)

/-- **The averages of all orders are gauge covariant**: `M^i(V^u) = M^i(V)^{u_i}`, with
`u_i(y) = u(y)` at the centre `y` of the cell (Core, `lem:average`(iii); `fieldAverage_gauge`). -/
theorem averages_gauge (V : GField G S.size) (u : Site S.size → G.carrier) :
    averages hr (V.gauge u) = (averages hr V).gauge u := by
  funext i
  by_cases hi : i ≤ S.k
  · rw [gauge_apply_of_le _ _ hi, averages_apply_of_le hr _ hi, averages_apply_of_le hr _ hi,
      fieldAverage_gauge]
  · rw [gauge_apply_of_not_le _ _ hi, averages_apply_of_not_le hr _ hi,
      averages_apply_of_not_le hr _ hi]

end Data

end WilsonLoop

end CoreLean
