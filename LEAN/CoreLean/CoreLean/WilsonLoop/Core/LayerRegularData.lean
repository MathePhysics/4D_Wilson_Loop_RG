module

public import CoreLean.WilsonLoop.Core.LayerLocality
public import CoreLean.WilsonLoop.Core.StepSeqLayers

/-!
# Data regular in the layers with constants depending on the layer

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) calls data *regular with the constant `ε₁`*
when the plaquettes of the data of every layer are at most `ε₁` (`def:regular-data`,
`IsRegularData`).  `prop:history-regular`(i) bounds the plaquettes of the data of the layer `j` by a
constant `δ̄_j` of that layer: the data are regular *in the layers* with the constants `δ̄_j`.  This
file defines that notion for any sequence of domains, with its basic API, and proves that a step
keeps it, the three-way split of `Core/StepSeqLayers.lean` (the argument of the proof of
`lem:old-tests`(ii), "The data", with one constant per layer).

## Main definitions

* `CoreLean.WilsonLoop.IsLayerRegularData hr D W V δ`: the plaquettes of the data of the layer `j`
  with their corners in `W` are at most `δ j`, for every `j`.

## Main statements

* `CoreLean.WilsonLoop.isLayerRegularData_const_iff`: with a constant `δ j = ε₁` it is
  `IsRegularData`.
* `IsLayerRegularData.mono`, `IsLayerRegularData.mono_set`, `IsLayerRegularData.isRegularData`,
  `IsRegularData.isLayerRegularData`: monotonicity and the passage to one constant and back.
* `CoreLean.WilsonLoop.isLayerRegularData_congr_on`: the notion reads the data on the plaquettes of
  the layers with their corners in `W` only;
  `CoreLean.WilsonLoop.Data.EqOnLayers.isLayerRegularData_iff_of_univ`: so it reads the data on the
  bonds of the layers only.
* `CoreLean.WilsonLoop.Label.isLayerRegularData_stepSeq_afterStep`: the data after a step are
  regular in the layers of the sequence of the step, if the data of the label with `V_n` are, and
  the plaquettes of `M(V_n)` of the layer `n + 1` are at most `δ (n + 1)`.

## References

* Core, `def:regular-data`, `prop:history-regular`(i), the proof of `lem:old-tests`(ii).
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ}

section Defs

variable (hr : G.IsLogRadius r) (D : DomainSeq S e he R) (W : Finset (Site S.size))

/-- **Data regular in the layers with the constants `δ j`** (Core, `def:regular-data` with one
constant per layer, as in `prop:history-regular`(i): "the plaquettes of the data of the layer `j`
are at most `δ̄_j`"): `|V(∂p') - 1| ≤ δ j` for the plaquettes `p'` of the data of every layer `j`
whose corners lie in `W`, with the averages `M(V)` on the bonds of `p'` with no end in `Ω_j`.  With
a constant `δ` it is `IsRegularData` (`isLayerRegularData_const_iff`). -/
def IsLayerRegularData (V : Data G S) (δ : ℕ → ℝ) : Prop :=
  ∀ j (hj : j ≤ S.k), ∀ p ∈ D.layerPlaquettes j hj, DomainSeq.plaqCornerSites j hj p ⊆ W →
    (plaqDev (dataPlaqField hr D V j hj) p : ℝ) ≤ δ j

/-- **With one constant for all the layers, regularity in the layers is `IsRegularData`.** -/
theorem isLayerRegularData_const_iff (V : Data G S) (ε₁ : ℝ) :
    IsLayerRegularData hr D W V (fun _ ↦ ε₁) ↔ IsRegularData hr D W V ε₁ :=
  Iff.rfl

end Defs

variable {hr : G.IsLogRadius r} {D : DomainSeq S e he R} {W W' : Finset (Site S.size)}
  {V V' : Data G S} {δ δ' : ℕ → ℝ}

namespace IsLayerRegularData

/-- Regularity in the layers with the constants `δ` gives it with larger constants. -/
theorem mono (h : IsLayerRegularData hr D W V δ) (hδ : ∀ j, δ j ≤ δ' j) :
    IsLayerRegularData hr D W V δ' :=
  fun j hj p hp hpW ↦ (h j hj p hp hpW).trans (hδ j)

/-- Regularity in the layers on `W` gives it on every `W' ⊆ W`. -/
theorem mono_set (h : IsLayerRegularData hr D W V δ) (hW : W' ⊆ W) :
    IsLayerRegularData hr D W' V δ :=
  fun j hj p hp hpW ↦ h j hj p hp (hpW.trans hW)

/-- **Regularity in the layers gives regularity with one constant** `ε₁` which bounds the
constants `δ j` of the layers which have a plaquette, those with `Ω_j ≠ ∅` (Core,
`prop:history-regular`(i): "so that the data is regular with the constant `δ̄_m`"). -/
theorem isRegularData (h : IsLayerRegularData hr D W V δ) {ε₁ : ℝ}
    (hδ : ∀ j ≤ S.k, (D.Ω j).Nonempty → δ j ≤ ε₁) : IsRegularData hr D W V ε₁ := by
  intro j hj p hp hpW
  obtain ⟨x, -, hx⟩ := (D.mem_layerPlaquettes.1 hp).2.1
  exact (h j hj p hp hpW).trans (hδ j hj ⟨x, hx⟩)

end IsLayerRegularData

/-- **Regular data are regular in the layers** with all constants `δ j` which are at least the
constant `ε₁` on the layers which have a plaquette, those with `Ω_j ≠ ∅`. -/
theorem IsRegularData.isLayerRegularData {ε₁ : ℝ} (h : IsRegularData hr D W V ε₁)
    (hδ : ∀ j ≤ S.k, (D.Ω j).Nonempty → ε₁ ≤ δ j) : IsLayerRegularData hr D W V δ := by
  intro j hj p hp hpW
  obtain ⟨x, -, hx⟩ := (D.mem_layerPlaquettes.1 hp).2.1
  exact (h j hj p hp hpW).trans (hδ j hj ⟨x, hx⟩)

/-- **Regularity in the layers on `W` reads the data on the plaquettes of the layers with their
corners in `W` only** (`plaqDev_congr`); the counterpart of `isRegularData_congr_on`. -/
theorem isLayerRegularData_congr_on
    (h : ∀ j (hj : j ≤ S.k), ∀ p ∈ D.layerPlaquettes j hj, DomainSeq.plaqCornerSites j hj p ⊆ W →
      EqOnBondsIn (plaqCorners p.1 p.2.1 p.2.2) (dataPlaqField hr D V j hj)
        (dataPlaqField hr D V' j hj)) :
    IsLayerRegularData hr D W V δ ↔ IsLayerRegularData hr D W V' δ :=
  forall₂_congr fun j hj ↦ forall₂_congr fun p hp ↦ imp_congr_right fun hpW ↦ by
    rw [plaqDev_congr (eqOnBondsIn_toConfig_iff.2 (h j hj p hp hpW))]

/-- **Data which agree on the bonds of all the layers are regular in the layers together** (Core,
`def:regular-data`), if `2L ≤ RM`: the counterpart of `Data.EqOnLayers.isRegularData_iff_of_univ`
(`Data.EqOnLayers.eqOnBondsIn_dataPlaqField_of_containsPlaquetteBlocks`). -/
theorem Data.EqOnLayers.isLayerRegularData_iff_of_univ (h : V.EqOnLayers D univ V')
    (hRM : 2 * S.L ≤ R * S.L ^ e) :
    IsLayerRegularData hr D W V δ ↔ IsLayerRegularData hr D W V' δ :=
  isLayerRegularData_congr_on fun _ hj _ hp _ ↦
    h.eqOnBondsIn_dataPlaqField_of_containsPlaquetteBlocks hRM
      (DomainSeq.hasCollar_univ.containsPlaquetteBlocks hRM) hj hp (subset_univ _)

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  {hLR : 27 < 8 * C.L * C.R (n + 1)}

/-- **The data after a step are regular in the layers of the sequence of the step** (Core, the
proof of `lem:old-tests`(ii), "The data", and of `prop:history-regular`(i), "A step"): on a set
`W`, if the data of the label with `V_n` are regular in its layers with the constants `δ`, and the
plaquettes of the data of the layer `n + 1` of the sequence of the step are at most `δ (n + 1)` for
the field `V_{n+1} = M(V_n)`, then the data after the step (`Data.afterStep`) are regular in the
layers of the sequence of the step with the constants `δ`.  The layers below `n + 1` are those of
the label with the same data (`layerPlaquettes_stepSeq_subset`); on the layer `n + 1` the data read
`M(V_n)` (`Data.dataPlaqField_afterStep_succ`); and there are no layers above. -/
theorem isLayerRegularData_stepSeq_afterStep (Ω : ℓ.newRegions hk) {hr : G.IsLogRadius r}
    {W : Finset (Site C.size)} {V : Data G C.toScales} {Vn : GField G (C.cellNum n)}
    {δ : ℕ → ℝ} (hold : IsLayerRegularData hr ℓ.toDomainSeq W (Function.update V n Vn) δ)
    (hnew : ∀ p ∈ (ℓ.stepSeq hLR Ω).layerPlaquettes (n + 1) hk,
      DomainSeq.plaqCornerSites (n + 1) hk p ⊆ W →
        (plaqDev (stepAverage C.toScales hr n hk Vn) p : ℝ) ≤ δ (n + 1)) :
    IsLayerRegularData hr (ℓ.stepSeq hLR Ω) W (Data.afterStep hr n hk V Vn) δ := by
  intro j hj p hp hpW
  rcases lt_trichotomy j (n + 1) with hjn | rfl | hjn
  · rw [Data.dataPlaqField_afterStep_of_le hr _ (Nat.le_of_lt_succ hjn),
      Label.dataPlaqField_stepSeq_of_le Ω hr _ (Nat.le_of_lt_succ hjn)]
    exact hold j hj p (layerPlaquettes_stepSeq_subset Ω (Nat.le_of_lt_succ hjn) hj hp) hpW
  · rw [Data.dataPlaqField_afterStep_succ]
    exact hnew p hp hpW
  · rw [layerPlaquettes_stepSeq_eq_empty Ω hjn] at hp
    exact absurd hp (notMem_empty p)

end Label

end WilsonLoop

end CoreLean
