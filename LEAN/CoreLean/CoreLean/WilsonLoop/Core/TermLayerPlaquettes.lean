module

public import CoreLean.WilsonLoop.Core.DensityAxialBackground
public import CoreLean.WilsonLoop.Core.HistoryLayerPlaquettes
public import CoreLean.WilsonLoop.Core.LabelNoLargeFields
public import CoreLean.WilsonLoop.Core.StepLayerIncrement
public import CoreLean.WilsonLoop.Core.TermFibre
public import CoreLean.WilsonLoop.Core.TopLayerScale

/-!
# The plaquettes of the background of a term in the layers of its label

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:history-regular`(ii)) bounds the
plaquettes of the background `U` of data with a history layer by layer, `A_j(U) ≤ K_b ε̄_j`
(`HistoryNumbers.HistoryLayerPlaquettes`).  A term of a density carries such data: at the fields of
its history set its data have a history (`def:density`(iv), `CoreTerm.HasHistories`), and at the
orders `n ≥ 1` its background is the background of its label at its data (`def:density`(i),
`CoreTerm.HasAxialBackground`).  This file reads the bound on the background of the term, and on
a label without large-field regions, whose layers below `n` are empty, at every plaquette of the
torus.

## Main statements

* `CoreLean.WilsonLoop.CoreTerm.layerPlaquettesLE_backgroundField`: the background of a term has
  the bound of the plaquettes in the layers of its label, at the fields of its history set at which
  `χ_n(Ω_n)` does not vanish.
* `CoreLean.WilsonLoop.Label.NoLargeFields.sc_eq`: without large-field regions every site lies in
  the layer `n` of a label of the order `n`.
* `CoreLean.WilsonLoop.Label.LayerPlaquettesLE.plaqDev_le_of_noLargeFields`: so the bound of the
  layer `n` holds at every plaquette, `(a_n/a_0)² |U(∂p) - 1| ≤ β_n`.

## References

* Core, `prop:history-regular`(ii), `eq:layer-plaquettes-all`, `def:density`(i),(iv).
* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `sec:carried-complex`(b).
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ}

namespace Label

variable {ℓ : Label C n}

/-- **Without large-field regions every site lies in the layer `n`** of a label of the order `n`:
`Ω_n` is the torus (`NoLargeFields.Ω_eq_univ`) and `Ω_{n+1}` is empty (`Label.sc_le`). -/
theorem NoLargeFields.sc_eq (h : ℓ.NoLargeFields) (z : Site C.size) :
    ℓ.toDomainSeq.toDomSeq.sc z = n := by
  apply ℓ.toDomainSeq.toDomSeq.sc_eq_of_mem_of_succ_eq_empty
  · change z ∈ ℓ.Ω n
    rw [h.Ω_eq_univ le_rfl]
    exact Finset.mem_univ z
  · change (ℓ.Ω (n + 1) : Set (Site C.size)) = ∅
    rw [ℓ.Ω_of_lt _ n.lt_succ_self, Finset.coe_empty]

/-- **Without large-field regions the bound of the layer `n` holds at every plaquette** (Core,
`prop:history-regular`(ii)): every plaquette of the torus lies in `W⁺`, which is the torus
(`NoLargeFields.supportPlus_eq_univ`), and in the layer `n` (`NoLargeFields.sc_eq`), so that
`A_n(U) ≤ β_n` reads `(a_n/a_0)² |U(∂p) - 1| ≤ β_n` at every plaquette `p`. -/
theorem LayerPlaquettesLE.plaqDev_le_of_noLargeFields {U : GField G C.size} {β : ℕ → ℝ}
    (h : ℓ.LayerPlaquettesLE U β) (hℓ : ℓ.NoLargeFields) (x : Site C.size) {μ ν : Fin 4}
    (hμν : μ ≠ ν) : ((C.L : ℝ) ^ n) ^ 2 * plaqDev U (x, μ, ν) ≤ β n :=
  h n le_rfl x μ ν hμν (hℓ.supportPlus_eq_univ ▸ Finset.subset_univ _)
    (fun z _ ↦ (hℓ.sc_eq z).ge) ⟨x, mem_plaqCorners_self x μ ν, hℓ.sc_eq x⟩

end Label

namespace CoreTerm

variable [CompactSpace G.carrier] [NeZero N] {t : CoreTerm C G n} {c : DensityConstants C G}

/-- **The plaquettes of the background of a term in the layers of its label** (Core,
`prop:history-regular`(ii), with `def:density`(i),(iv)): if the backgrounds of the labels at data
with a history have the bound `A_j(U) ≤ β_j` (`HistoryNumbers.HistoryLayerPlaquettes`), then at an
order `n ≥ 1`, at every field of the history set of a term whose data have histories
(`HasHistories`), whose background is that of its label (`HasAxialBackground`) and whose state
off the Haar block reads the fields of the components only (`StateLocal`), at which `χ_n(Ω_n)`
does not vanish, the background of the term has the bound in the layers of its label. -/
theorem layerPlaquettesLE_backgroundField {f : t.ComponentForm} (hf : f.StateLocal)
    (hhist : t.HasHistories c) (hax : t.HasAxialBackground c c.𝔱) {β : ℕ → ℝ}
    (h : c.historyNumbers.HistoryLayerPlaquettes β) (hn : 1 ≤ n) {x : t.Field}
    (hx : x ∈ t.history) (hχ : t.testFunction c x ≠ 0) :
    t.label.LayerPlaquettesLE (t.backgroundField x) β := by
  have H := h t.label t.formation (t.data x) hn (hhist x hx) (by rwa [hf.data_self x])
  rw [backgroundField_eq, hax hn x]
  exact H

end CoreTerm

end WilsonLoop

end CoreLean
