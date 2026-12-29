module

public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.Sequences

/-!
# Continuity along parameter spaces in `Type` — sequential spaces, universes

In a sequential space continuity is a property of the convergent sequences, and a convergent
sequence with its limit is a continuous map from `ℕ∞`, a metrizable space in `Type`.  So a
statement on continuous dependence on a parameter, proved for the metric spaces in `Type`, holds
for the sequential spaces, in particular the metric spaces, of every universe.

## Main statements

* `continuous_of_forall_comp_metricSpace`: a function on a sequential space is continuous if its
  compositions with the continuous maps from the metric spaces in `Type` are.
-/

public section

open Filter Topology

/-- **Continuity along metric spaces in `Type`**: a function `f` on a sequential space, in any
universe, is continuous if `f ∘ φ` is continuous for every continuous map `φ` from a metric space
in `Type`. -/
theorem continuous_of_forall_comp_metricSpace {X Y : Type*} [TopologicalSpace X] [SequentialSpace X]
    [TopologicalSpace Y] {f : X → Y}
    (h : ∀ {Q : Type} [MetricSpace Q] (φ : Q → X), Continuous φ → Continuous (f ∘ φ)) :
    Continuous f := by
  refine SeqContinuous.continuous fun x a hx ↦ ?_
  -- the sequence with its limit, as a map from `ℕ∞`
  let φ : ℕ∞ → X := fun n ↦ n.recTopCoe a x
  have hφ : Continuous φ := by
    refine continuous_iff_continuousAt.2 fun n ↦ ?_
    induction n using ENat.recTopCoe with
    | top =>
      refine fun s hs ↦ mem_map.2 ?_
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hx hs)
      filter_upwards [Ici_mem_nhds (ENat.natCast_lt_top N)] with m hm
      induction m using ENat.recTopCoe with
      | top => exact mem_of_mem_nhds (x := a) hs
      | coe m => exact hN m (Nat.cast_le.1 (Set.mem_Ici.1 hm))
    | coe n => simpa only [ContinuousAt, ENat.nhds_natCast] using tendsto_pure_nhds φ _
  let := TopologicalSpace.metrizableSpaceMetric ℕ∞
  exact ((h φ hφ).tendsto ⊤).comp ENat.tendsto_natCast_nhds_top

end
