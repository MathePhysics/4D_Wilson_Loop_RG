module

public import CoreLean.WilsonLoop.Core.BodyConfigMove
public import CoreLean.WilsonLoop.Core.ChainSettingSupport
public import CoreLean.WilsonLoop.Core.ThirdConfigDomains

/-!
# The set `W'` as the support of the links

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:support`, `def:chain-pair`(iv), (v): the pair is given on the bonds of `X ∩ W'`, `W = Ω₁^∼` (`def:label`), so that the second and the third configuration are minimisers on `Y₂ ∩ 𝒴 ∩ W'` and on `Y₁ ∩ W'`.

* `BoundaryParams.IsOfMinimiser.exists_support_labelSeqOn_linkSupport`, `.exists_support_outerSeqOn_linkSupport`: these sets are supports of the sequences of the two links.
* `Label.AreSmallOld.hasCollar_chainOuterInterSupport`: the set `𝒴 ∩ W'` has the collar of `def:support` for the outer part of the cut sequence.
* `Label.bondCells_subset_linkSupport_of_mem_layerBonds`, `Label.bondCells_subset_linkSupport_of_mem_layerBonds_labelSeqOn`: the blocks of the bonds of the layers lie in `W'`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace BoundaryParams.IsOfMinimiser

variable {C : CubeSystem} {𝔟 : BoundaryParams C G} {K : MinimiserConstants G 𝔟.r C.L} (h : 𝔟.IsOfMinimiser K) {n : ℕ} {ℓ : Label C n}
include h

/-- The support `Y ∩ W'` of the label localised to `Y` at the third link (Core, `def:chain-pair`(v), `def:support`). -/
theorem exists_support_labelSeqOn_linkSupport {Y : Finset (Site C.size)} {hg : 𝔟.eMc + 1 ≤ C.mT + C.k} (hY : (C.grid (𝔟.eMc + 1) hg).IsUnion Y) :
    ∃ W : (ℓ.labelSeqOn 𝔟 Y).Support K.eM₁ h.eM₁_le K.R₂, W.sites = Y ∩ ℓ.linkSupport := by
  obtain ⟨W, hW⟩ := h.exists_support_toDomainSeq_eq_linkSupport ℓ
  exact ⟨DomainSeq.Support.localisedInter (D := ℓ.toDomainSeq) W hY (h.eM₁_le_eMc.trans (Nat.le_succ _)) (h.M₁_eq.symm ▸ K.M₁_pos) h.R₂_mul_M₁_le, congrArg (Y ∩ ·) hW⟩

variable {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) {Y : Finset (Site C.size)}

/-- The support `Y ∩ (𝒴 ∩ W)` of the outer part of the cut sequence localised to `Y` (Core, `def:chain-pair`(iv), `def:support`). -/
theorem exists_support_outerSeqOn_linkSupport (hY : (C.pi n ℓ.ord_le).IsUnion Y) :
    ∃ W : (h𝒳.outerSeqOn 𝔟 hL Y).Support K.eM₁ h.eM₁_le K.R₂, W.sites = Y ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) := by
  obtain ⟨W, hW⟩ := h.exists_support_toDomainSeq_eq_linkSupport ℓ
  exact ⟨(h𝒳.chainOuterInterSupport hL 𝔟.M₁_le 𝔟.eMc_add_two_le (h.M₁_eq.symm ▸ K.M₁_pos) h.eM₁_le_eM h.R₂_mul_M₁_le W).localisedInter (𝔟.isUnion_grid_of_isUnion_pi hY)
    (h.eM₁_le_eMc.trans (Nat.le_succ _)) (h.M₁_eq.symm ▸ K.M₁_pos) h.R₂_mul_M₁_le, congrArg (fun W ↦ Y ∩ (ℓ.chainOuterRegion P 𝒳 ∩ W)) hW⟩

/-- **The set `𝒴 ∩ W'` has the collar of `def:support`** for the outer part of the cut sequence (Core, `def:support`, `lem:chain-sequences`(iii)). -/
theorem _root_.CoreLean.WilsonLoop.Label.AreSmallOld.hasCollar_chainOuterInterSupport :
    (h𝒳.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).HasCollar (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) := by
  obtain ⟨W, hW⟩ := h.exists_support_toDomainSeq_eq_linkSupport ℓ
  have hc : (h𝒳.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).HasCollar (ℓ.chainOuterRegion P 𝒳 ∩ W.sites) :=
    (h𝒳.chainOuterInterSupport hL 𝔟.M₁_le 𝔟.eMc_add_two_le (h.M₁_eq.symm ▸ K.M₁_pos) h.eM₁_le_eM h.R₂_mul_M₁_le W).hasCollar K.two_le_R₂_mul_M₁
  rwa [hW] at hc

end BoundaryParams.IsOfMinimiser

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}

/-- `W` has the collar of `def:support` for the sequence of the label. -/
theorem hasCollar_linkSupport (ℓ : Label C n) (hL : 28 ≤ C.L) : ℓ.toDomainSeq.HasCollar ℓ.linkSupport :=
  ℓ.hasCollar_linkSupport_of_Ω_subset ℓ.toDomainSeq (by norm_num) subset_rfl hL

/-- **The blocks of a bond of the label in `W'`** (Core, `def:density`(i)): for a positive scale `W` contains a collar of the first domain, and the blocks of the scale zero are single sites. -/
theorem bondCells_subset_linkSupport_of_mem_layerBonds (hL : 28 ≤ C.L) (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi) (hbW : b ∈ C.bondsWithin i hi ℓ.linkSupport) : C.bondCells hi b ⊆ ℓ.linkSupport := by
  rcases Nat.eq_zero_or_pos i with rfl | hi₀
  · exact C.bondCells_subset hi (CubeGrid.isUnion_of_side_eq_one (by rw [C.cells_side, pow_zero]) ℓ.linkSupport) (Scales.mem_bondsWithin.1 hbW).1 (Scales.mem_bondsWithin.1 hbW).2
  · exact (ℓ.hasCollar_linkSupport hL).bondCells_subset C.two_mul_L_le_mul_pow_eM hi hi₀ le_rfl (Scales.mem_bondsMeeting.2 ((DomainSeq.mem_layerBonds _).1 hb).1)

/-- **The blocks of an outer bond of the third link lie in `W'`** (Core, `def:chain-pair`(v), the proof of `prop:chain-real`): the bond has an end in `Ω_{i+1}`, and `W` contains a collar of it. -/
theorem bondCells_subset_linkSupport_of_mem_layerBonds_labelSeqOn {𝔟 : BoundaryParams C G} {Y₁ : Finset (Site C.size)} (hL : 28 ≤ C.L)
    (hb : b ∈ (ℓ.labelSeqOn 𝔟 Y₁).layerBonds i hi) (hbℓ : b ∉ ℓ.toDomainSeq.layerBonds i hi) : C.bondCells hi b ⊆ ℓ.linkSupport := by
  obtain ⟨-, y, hy, hyΩ, -⟩ := DomainSeq.exists_end_mem_Ω_succ_of_notMem_layerBonds (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) hb hbℓ
  refine (ℓ.hasCollar_linkSupport hL).bondCells_subset C.two_mul_L_le_mul_pow_eM hi (Nat.succ_pos i) (Nat.le_succ i) (Scales.mem_bondsMeeting.2 ?_)
  rcases hy with rfl | rfl
  exacts [Or.inl hyΩ, Or.inr hyΩ]

end Label

end CoreLean.WilsonLoop

end
