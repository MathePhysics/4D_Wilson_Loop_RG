module

public import CoreLean.WilsonLoop.Core.HistoryRegularOperation
public import CoreLean.WilsonLoop.Core.StepLayerIncrement

/-!
# The lower layers of the label after an operation — `lem:join-plaquettes`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) bounds, in the proof of
`prop:history-regular`(ii), "an operation of an order `n`: the background", the plaquettes of the
background after an operation in the layers `j < h(n)` by `lem:join-plaquettes`, which compares the
new background with the old one on the old support.  The bound is asked at the plaquettes of the
support `W⁺` of the new label, with the layers of the new label, while the bound of the old
background holds at the plaquettes of the old support, with the old layers.  The Core passes from
one to the other silently.  For a single operation the new domains are `Ω_j ∪ 𝒵`, `𝒵` lies in
the layer `n` of the new label, and the corners of a plaquette are in neighbouring layers
(`Blocks.DomSeq.sc_le_succ_of_mem_plaqCorners`), so a plaquette with a corner in a layer of an index
`j` with `j + 1 < n` has no corner in `𝒵`; off `𝒵^{∼-2}` the new domains, and the new support, are
the old ones (`Label.RChoice.TreatsSmallOld.mem_rLabel_Ω_iff`,
`Label.RChoice.TreatsSmallOld.supportPlus_rLabel_sdiff_subset`).

For a whole block, `Label.Formation.exists_join_region` in `Core/JoinPlaquettesBlock.lean`
gives agreement with the start of the block on a common region containing every site of the
new support below layer `n`. The proof along the runs applies this to all four corners at once.

## Main statements

* `Label.RChoice.TreatsSmallOld.sc_rLabel_eq`: off `𝒵^{∼-2}` the layers of the new label are those
  of the old one.
* `Label.RChoice.notMem_shrunkRegion_of_sc_rLabel_lt`: a site of a layer of the new label of an
  index below `n` is not in `𝒵^{∼-2}`.
* `Label.RChoice.TreatsSmallOld.plaqCorners_rLabel`: a plaquette of the new support with a corner
  in a layer of an index `j`, `j + 1 < n`, of the new label lies in the old support, and its corners
  lie in the same layers of the two labels.

## References

* Core, `lem:join-plaquettes`, `prop:history-regular`(ii) and its proof, the new label after
  `lem:r-integrals`, `def:density`(i).
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

namespace Label.RChoice

variable {ρ : ℓ.RChoice} (hLR : 27 < C.L * C.R n)

/-- **`𝒵^{∼-2}` lies in the layer `n` of the new label**: a site of a layer of an index below `n`
is not in it, as `𝒵^{∼-2} ⊆ 𝒵` and the new `Ω_n` is `Ω_n ∪ 𝒵`. -/
theorem notMem_shrunkRegion_of_sc_rLabel_lt {z : Site C.size}
    (hz : (ℓ.rLabel ρ hLR).toDomainSeq.toDomSeq.sc z < n) : z ∉ ρ.shrunkRegion := fun hzS ↦
  hz.not_ge <| (ℓ.rLabel ρ hLR).le_sc_iff.2 <| by
    rw [rLabel_Ω_of_le ρ hLR le_rfl]
    exact mem_union_right _ (ρ.shrunkRegion_subset_region hzS)

namespace TreatsSmallOld

variable {P : OperationParams} (hρ : ρ.TreatsSmallOld P)
include hρ

/-- **Off `𝒵^{∼-2}` the layers of the new label are those of the old one**, for treated components
which are small and old: the domains `Ω_j`, `j ≤ n`, agree there (`mem_rLabel_Ω_iff`). -/
theorem sc_rLabel_eq {z : Site C.size} (hz : z ∉ ρ.shrunkRegion) :
    (ℓ.rLabel ρ hLR).toDomainSeq.toDomSeq.sc z = ℓ.toDomainSeq.toDomSeq.sc z :=
  (ℓ.rLabel ρ hLR).sc_eq_of_forall_mem_Ω_iff (ℓ.sc_le z) fun _ hj ↦
    (hρ.mem_rLabel_Ω_iff hLR hj hz).symm

/-- **A single operation preserves the layers of a low plaquette of the new support**
(Core, the proof of `prop:history-regular`(ii), "an operation of an order `n`: the background").
Suppose the treated components are small and old. If a corner `y` of a plaquette lies in
layer `j` of the new label with `j + 1 < n`, then every corner has layer index at most
`j + 1 < n` (`Blocks.DomSeq.sc_le_succ_of_mem_plaqCorners`), hence off `𝒵^{∼-2}`
(`notMem_shrunkRegion_of_sc_rLabel_lt`), where the layers (`sc_rLabel_eq`) and the support
(`supportPlus_rLabel_sdiff_subset`) of the new label are those of the old one. -/
theorem plaqCorners_rLabel {x : Site C.size} {μ ν : Fin 4} (hμν : μ ≠ ν) {y : Site C.size}
    (hy : y ∈ plaqCorners x μ ν) (hyn : (ℓ.rLabel ρ hLR).toDomainSeq.toDomSeq.sc y + 1 < n)
    (hW : plaqCorners x μ ν ⊆ (ℓ.rLabel ρ hLR).supportPlus) :
    plaqCorners x μ ν ⊆ ℓ.supportPlus ∧ ∀ z ∈ plaqCorners x μ ν,
      ℓ.toDomainSeq.toDomSeq.sc z = (ℓ.rLabel ρ hLR).toDomainSeq.toDomSeq.sc z := by
  have hS : ∀ z ∈ plaqCorners x μ ν, z ∉ ρ.shrunkRegion := fun z hz ↦
    notMem_shrunkRegion_of_sc_rLabel_lt hLR <|
      ((ℓ.rLabel ρ hLR).toDomainSeq.toDomSeq.sc_le_succ_of_mem_plaqCorners
        (ℓ.rLabel ρ hLR).one_le_toDomSeq_RM hμν hy hz).trans_lt hyn
  exact ⟨fun z hz ↦ hρ.supportPlus_rLabel_sdiff_subset hLR (mem_sdiff.2 ⟨hW hz, hS z hz⟩),
    fun z hz ↦ (hρ.sc_rLabel_eq hLR (hS z hz)).symm⟩

end TreatsSmallOld

end Label.RChoice

end WilsonLoop

end CoreLean
