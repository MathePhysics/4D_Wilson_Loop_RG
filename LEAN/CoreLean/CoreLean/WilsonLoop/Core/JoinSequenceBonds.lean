module

public import CoreLean.WilsonLoop.Core.JoinSequence
public import CoreLean.WilsonLoop.Core.LayerCongr
public import CoreLean.WilsonLoop.Core.OuterLayerBonds

/-!
# The bonds of the layers of the sequence of `lem:join-plaquettes`

The proof of `lem:join-plaquettes` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, "The data")
compares the data of the layers of the sequence `Ω^𝖸_i = Ω_i ∩ Ω_{min{i, i₀}}(𝖸)`
(`CoreLean.WilsonLoop.DomainSeq.joinSeq`) with those of the given sequence: a bond of a layer `l`
of `Ω^𝖸` with both ends in `𝖸` is a bond of the layer `l` of the given sequence, unless it has an
end in `Ω_{l+1}` which is not in `Ω^𝖸_{l+1}`; then `l < i₀`, and this end lies outside
`Ω_{l+1}(𝖸)`, within the depth `t_{i₀}` of `Ω_{i₀}(𝖸)` from the complement of `𝖸`.  These bonds
form the set `S₂` of the Core, on which the two data may differ. The block comparison uses
the bound on the distance of both ends to `𝖸ᶜ` for these exceptional bonds.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.mem_joinSeq_layerBonds_iff`: a bond with both ends in
  `Ω_{i₀}(𝖸)` is a bond of a layer of `Ω^𝖸` if and only if it is one of the given sequence.
* `CoreLean.WilsonLoop.DomainSeq.exists_end_of_notMem_layerBonds_joinSeq`: a bond of a layer `l` of
  `Ω^𝖸` with both ends in `𝖸` which is not a bond of the layer `l` of the given sequence has
  `l < i₀` and an end in `Ω_{l+1} \ Ω_{l+1}(𝖸)`.
* `CoreLean.WilsonLoop.DomainSeq.mem_bondsWithin_siteNbhd_of_notMem_layerBonds_joinSeq`: both
  ends of such a bond lie within `t_{i₀} + a_{i₀}` of the complement of `𝖸`.

## Implementation notes

The localised sequences of a sequence of the order `n` (`Ω_{n+1} = ∅`) are the case `i₀ = n` of
`Ω^𝖸`; `Core/ChainDomains.lean` has the same statements for them (the paragraph before
`prop:chain-domains`).

## References

* Core, `lem:join-plaquettes` and its proof ("The data"); the paragraph before
  `prop:chain-domains`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {eMc M₁ : ℕ}
  {Y : Finset (Site S.size)} {i₀ : ℕ} {heMc : eMc ≤ S.mT} {heMc_le : eMc ≤ e}
  {hR : 27 * S.L ^ eMc ≤ R * S.L ^ e} {hi₀ : 1 ≤ i₀} {hK : D.JoinCollar eMc M₁ Y i₀}
  {j : ℕ} {hj : j ≤ S.k} {b : Fin 4 × Site (S.cellNum j)}

/-- **A bond with both ends in `Ω_{i₀}(𝖸)` is a bond of the layer `j` of `Ω^𝖸` if and only if it
is one of the given sequence** (Core, `lem:join-plaquettes`, "The data"). On this inner
domain the sequences agree at both ends, so `mem_layerBonds_congr` applies. -/
theorem mem_joinSeq_layerBonds_iff
    (h : b ∈ S.bondsWithin j hj (minimalDomain S eMc M₁ Y i₀)) :
    b ∈ (D.joinSeq eMc M₁ Y i₀ heMc heMc_le hR hi₀ hK).layerBonds j hj ↔
      b ∈ D.layerBonds j hj :=
  mem_layerBonds_congr fun i x _ hx ↦ mem_joinSeq_Ω_iff_of_mem_minimalDomain (by
    rcases hx with rfl | rfl
    exacts [(Scales.mem_bondsWithin.1 h).1, (Scales.mem_bondsWithin.1 h).2]) i

/-- **A bond of `S₂` has an end in `Ω_{j+1} \ Ω_{j+1}(𝖸)`, and `j < i₀`** (Core, the proof of
`lem:join-plaquettes`, "The data"): a bond of the layer `j` of `Ω^𝖸` with both ends in `𝖸` which
is not a bond of the layer `j` of the given sequence has an end in `Ω_{j+1}`, which is not in
`Ω^𝖸_{j+1}`; for `j ≥ i₀`, `Ω^𝖸_{j+1} = Ω_{j+1} ∩ 𝖸` would contain it. -/
theorem exists_end_of_notMem_layerBonds_joinSeq
    (hb : b ∈ (D.joinSeq eMc M₁ Y i₀ heMc heMc_le hR hi₀ hK).layerBonds j hj)
    (hbY : b ∈ S.bondsWithin j hj Y) (hbD : b ∉ D.layerBonds j hj) :
    j < i₀ ∧ ∃ y, (y = b.2 ∨ y = b.2 + unit _ b.1) ∧ (S.cells j hj).centre y ∈ D.Ω (j + 1) ∧
      (S.cells j hj).centre y ∉ minimalDomain S eMc M₁ Y (j + 1) := by
  obtain ⟨y, hy, hyΩ, hyJ⟩ := exists_end_mem_sdiff_of_notMem_layerBonds (joinSeq_Ω_subset j) hb hbD
  have hyY : (S.cells j hj).centre y ∈ Y := by
    rcases hy with rfl | rfl
    exacts [(Scales.mem_bondsWithin.1 hbY).1, (Scales.mem_bondsWithin.1 hbY).2]
  have hji : j < i₀ := by
    by_contra! h
    rw [joinSeq_Ω_of_lt (by omega)] at hyJ
    exact hyJ (mem_inter.2 ⟨hyΩ, hyY⟩)
  refine ⟨hji, y, hy, hyΩ, fun h ↦ hyJ ?_⟩
  rw [joinSeq_Ω_of_le hji]
  exact mem_inter.2 ⟨hyΩ, h⟩

/-- **Both ends of a bond of `S₂` lie near the complement of `𝖸`** (Core, the proof of
`lem:join-plaquettes`, "The data": "this end lies outside `Ω_{l+1}(𝖸)`, within the distance
`4 M_c a_{i₀}` of the complement of `𝖸`"): within `t_{i₀} + a_{i₀}`, with the depth `t_{i₀}` of
`Ω_{i₀}(𝖸)` (`minimalDepth`; at most `4 M_c a_{i₀}` for `M₁ ≤ M_c` and `L ≥ 11`,
`CoreLean.WilsonLoop.minimalDepth_le_four_mul`).  The other end is within the side `a_j ≤ a_{i₀}`
of the first (`Scales.mem_bondsWithin_siteNbhd_of_end`). -/
theorem mem_bondsWithin_siteNbhd_of_notMem_layerBonds_joinSeq (hi₀k : i₀ ≤ S.k)
    (hb : b ∈ (D.joinSeq eMc M₁ Y i₀ heMc heMc_le hR hi₀ hK).layerBonds j hj)
    (hbY : b ∈ S.bondsWithin j hj Y) (hbD : b ∉ D.layerBonds j hj) :
    b ∈ S.bondsWithin j hj (siteNbhd Yᶜ (minimalDepth S eMc M₁ i₀ + S.L ^ i₀)) := by
  obtain ⟨hji, y, hy, -, hyn⟩ := exists_end_of_notMem_layerBonds_joinSeq hb hbY hbD
  exact Scales.mem_bondsWithin_siteNbhd_of_end hy (mem_siteNbhd_of_notMem_minimalDomain
    (by omega) fun h ↦ hyn (minimalDomain_anti (by omega : j + 1 ≤ i₀) h)) hji.le

end DomainSeq

end WilsonLoop

end CoreLean
