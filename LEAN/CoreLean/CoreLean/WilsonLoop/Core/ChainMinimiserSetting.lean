module

public import CoreLean.WilsonLoop.Core.ChainAtPair
public import CoreLean.WilsonLoop.Core.ChainSupports
public import CoreLean.WilsonLoop.Core.MinimiserBoundaryParams
public import CoreLean.WilsonLoop.Core.MinimiserSetting

/-!
# The sequences of the chain at the numbers of `thm:minimiser`

The members of the chain (`def:chain-members` of the Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) are minimal configurations on supports: the cut sequence
on `W⁺`, and the new sequence on `W⁺ ∪ 𝒵`.  The identities of the chain (`prop:chain-identities`)
compare them on the smaller supports `𝒴 ∩ W`, for the outer part of the cut sequence, and `W ∪ 𝒵`.
On a domain `Y'` (`prop:chain-domains`) the sequences are localised to `Y'`, and the supports are
the intersections with `Y'`, and with `𝒴` for the outer part.  The statements on the members take
hypotheses of `thm:minimiser` on these supports, all of them parts of `DomainSeq.MinimiserHyp` (its
uniqueness, its collar).  This file derives the hypotheses, from the supports of
`Core/ChainSupports.lean`, when the numbers `𝔟` are those of `thm:minimiser`
(`BoundaryParams.IsOfMinimiser`, a field of the hypotheses `Label.RChoice.ChainHyp` of the chain)
and `thm:minimiser` holds at them (`MinimiserConstants.IsMinimalOrbit`).

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.Support.localisedInter`: `Y ∩ W` as a support of the sequence
  localised to `Y`, for a support `W` of the sequence.

## Main statements

In the namespace `CoreLean.WilsonLoop.BoundaryParams.IsOfMinimiser`:
* `minimiserHyp`: the hypotheses on every support of a sequence with a block size at least `M_c`;
* `minimiserHyp_chainCutSeq`, `minimiserHyp_chainNewSeq`: the hypotheses for the members;
* `minimiserHyp_chainOuterSeq`, `minimiserHyp_chainNewSeq_union`: the hypotheses on the supports of
  the identities of the chain;
* `minimiserHyp_outerSeqOn`, `minimiserHyp_newSeqOn`: the hypotheses for the members on a domain;
  `prop:chain-domains`(i) takes the uniqueness and the collar of them
  (`Label.RChoice.ChainHyp.isMinimal_restrict_chainCutField`, `.isMinimal_restrict_chainBoxField`);
* `exists_support_labelSeqOn_chainNewSupport`: the support `Y ∩ (W⁺ ∪ 𝒵)` of the label on `Y`;
* `minimiserHyp_labelSeqOn`, `minimiserHyp_labelSeqOn_chainNewSupport`: the hypotheses for the
  sequence of the label localised to `Y₁`, on `Y₁ ∩ W⁺` and on `Y₁ ∩ (W⁺ ∪ 𝒵)`, the support of the
  third configuration of the chain; `prop:chain-real` takes both.

## References

* Core `thm:minimiser`, `thm:support`, `def:support`, `def:localised-sequence`,
  `def:chain-members` and the remark after it, `lem:reduced-regions`(ii),
  `lem:chain-sequences`(iii), `prop:chain-domains`.
-/

@[expose] public section

open Finset

open scoped CoreLean.WilsonLoop.Label

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The supports -/

/-- **The part in `Y` of a support is a support of the sequence localised to `Y`** (Core,
`def:support`, `def:localised-sequence`): the intersection of `Y`, a support of the localised
sequence (`DomainSeq.localisedSeqSupport`, under its conditions), with a support `W` of the given
sequence, whose domains contain those of the localised one. -/
def DomainSeq.Support.localisedInter {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    {D : DomainSeq S e he R} {eM₁ : ℕ} {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ}
    (W : D.Support eM₁ heM₁ R₂) {eMc M₁ : ℕ} {Y : Finset (Site S.size)} {heMc : eMc ≤ S.mT}
    {heMc_le : eMc ≤ e} {hR : 27 ≤ R} {p : ℕ} {hp : p ≤ S.k} {hg : eMc + 1 ≤ S.mT + S.k}
    (hY : (S.grid (eMc + 1) hg).IsUnion Y) (he₁ : eM₁ ≤ eMc + 1) (hM₁ : 0 < M₁)
    (hR₂ : R₂ * S.L ^ eM₁ ≤ S.L ^ eMc) :
    (D.localisedSeq eMc M₁ Y heMc heMc_le hR p hp).Support eM₁ heM₁ R₂ :=
  (D.localisedSeqSupport (hY.of_dvd (Scales.grid_side_dvd _ _ he₁)) (fun _ ↦ hY) hM₁ hR₂).inter
    (W.ofΩOneSubset (localisedSeq_Ω_subset 1))

/-- The scale `L M_c a_n`, `n ≤ k`, of the grid of `Y₁` in `def:chain-pair` is one of the torus, by
`M ≥ L² M_c`. -/
theorem BoundaryParams.eMc_add_one_add_le {N : ℕ} {G : GaugeGroup N} {C : CubeSystem}
    (𝔟 : BoundaryParams C G) {n : ℕ} (hn : n ≤ C.k) : 𝔟.eMc + 1 + n ≤ C.mT + C.k := by
  have := 𝔟.eMc_add_two_le
  have := C.eM_le_mT
  omega

/-- A union of cubes of `π_n` is one of cubes of the side `L M_c`, by `M ≥ L² M_c`. -/
theorem BoundaryParams.isUnion_grid_of_isUnion_pi {N : ℕ} {G : GaugeGroup N} {C : CubeSystem}
    (𝔟 : BoundaryParams C G) {n : ℕ} {hn : n ≤ C.k} {Y : Finset (Site C.size)}
    (hY : (C.pi n hn).IsUnion Y) :
    (C.grid (𝔟.eMc + 1) (by have := 𝔟.eMc_add_two_le; have := C.eM_le_mT; omega)).IsUnion Y :=
  hY.of_dvd (Scales.grid_side_dvd _ _ (by have := 𝔟.eMc_add_two_le; omega))

/-! ### The hypotheses of `thm:minimiser` -/

namespace BoundaryParams.IsOfMinimiser

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem}
  {𝔟 : BoundaryParams C G} {K : MinimiserConstants G 𝔟.r C.L} (h : 𝔟.IsOfMinimiser K)
  (hK : K.IsMinimalOrbit 𝔟.hr 𝔟.hG)
include h hK

/-- **The hypotheses of `thm:minimiser` hold on the supports of the sequences with a block size at
least `M_c`** (`MinimiserConstants.IsMinimalOrbit.minimiserHyp`), in the numbers `𝔟`: such sequences
fit `K` (`MinimiserConstants.fits_of_le`). -/
theorem minimiserHyp {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R] (hle : 𝔟.eMc ≤ e)
    (D : DomainSeq C.toScales e he R) {heM₁ : K.eM₁ ≤ C.mT + C.k} (W : D.Support K.eM₁ heM₁ K.R₂) :
    D.MinimiserHyp 𝔟.hr W.sites 𝔟.hG 𝔟.a₀v 𝔟.a₁v K.B₃ := by
  rw [h.a₀v_eq, h.a₁v_eq]
  exact hK.minimiserHyp (K.fits_of_le rfl 𝔟.heMc h.R₂_mul_M₁_le
    (Nat.pos_of_ne_zero (NeZero.ne R)) hle D) W

/-- **The hypotheses of `thm:minimiser` hold for a sequence localised to `Y` on the part in `Y` of a
support** (Core, `thm:support`, `def:localised-sequence`), with the block size and the distance of
the numbers `𝔟`: for a union `Y` of cubes of the side `L M_c`, such as a domain of `𝐃_n`. -/
theorem minimiserHyp_localisedSeq_inter {e : ℕ} {he : e ≤ C.mT} {D : DomainSeq C.toScales e he 27}
    {heM₁ : K.eM₁ ≤ C.mT + C.k} (W : D.Support K.eM₁ heM₁ K.R₂) (hle : 𝔟.eMc ≤ e) {n : ℕ}
    (hn : n ≤ C.k) {Y : Finset (Site C.size)} {hg : 𝔟.eMc + 1 ≤ C.mT + C.k}
    (hY : (C.grid (𝔟.eMc + 1) hg).IsUnion Y) :
    (D.localisedSeq 𝔟.eMc 𝔟.M₁ Y 𝔟.heMc hle le_rfl n hn).MinimiserHyp 𝔟.hr (Y ∩ W.sites) 𝔟.hG
      𝔟.a₀v 𝔟.a₁v K.B₃ :=
  h.minimiserHyp hK le_rfl _ (W.localisedInter hY (h.eM₁_le_eMc.trans (Nat.le_succ _))
    (h.M₁_eq.symm ▸ K.M₁_pos) h.R₂_mul_M₁_le)

variable {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
  {Y : Finset (Site C.size)}

/-- **The hypotheses of `thm:minimiser` hold for the cut sequence on `W⁺`** (Core,
`def:chain-members`(i) and the remark after it). -/
theorem minimiserHyp_chainCutSeq :
    cutSeq[h𝒳, hL, 𝔟].MinimiserHyp 𝔟.hr ℓ.supportPlus 𝔟.hG 𝔟.a₀v
      𝔟.a₁v K.B₃ := by
  obtain ⟨W, hW⟩ := h.exists_support_toDomainSeq_eq_supportPlus ℓ
  rw [← hW]
  exact h.minimiserHyp hK le_rfl _ (h𝒳.chainCutSupport hL 𝔟.M₁_le 𝔟.eMc_add_two_le W)

/-- The part of these hypotheses which gives the minimiser and its uniqueness. -/
theorem minimiserUniquenessHyp_chainCutSeq :
    cutSeq[h𝒳, hL, 𝔟].MinimiserUniquenessHyp 𝔟.hr ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v K.B₃ :=
  (h.minimiserHyp_chainCutSeq hK h𝒳 hL).toMinimiserUniquenessHyp

/-- **The hypotheses of `thm:minimiser` hold for the outer part of the cut sequence on `𝒴 ∩ W`**
(Core, the remark after `def:chain-members`), the Dirichlet domain of the identity (i) of
`prop:chain-identities`. -/
theorem minimiserHyp_chainOuterSeq :
    outerSeq[h𝒳, hL, 𝔟].MinimiserHyp 𝔟.hr
      (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.support) 𝔟.hG 𝔟.a₀v 𝔟.a₁v K.B₃ := by
  obtain ⟨W, hW⟩ := h.exists_support_toDomainSeq_eq_support ℓ
  rw [← hW]
  exact h.minimiserHyp hK le_rfl _ (h𝒳.chainOuterInterSupport hL 𝔟.M₁_le 𝔟.eMc_add_two_le
    (h.M₁_eq.symm ▸ K.M₁_pos) h.eM₁_le_eM h.R₂_mul_M₁_le W)

omit hK in
/-- **The support `W⁺ ∪ 𝒵` of the new sequence** at the numbers of `thm:minimiser`
(`Label.AreSmallOld.chainNewUnionSupport`). -/
theorem exists_support_chainNewSeq_eq_chainNewSupport :
    ∃ W : (h𝒳.chainNewSeq hL).Support K.eM₁ h.eM₁_le K.R₂, W.sites = ℓ.chainNewSupport 𝒳 := by
  obtain ⟨W, hW⟩ := h.exists_support_toDomainSeq_eq_supportPlus ℓ
  refine ⟨h𝒳.chainNewUnionSupport hL h.eM₁_le_eM
    (h.R₂_mul_M₁_le.trans (Nat.pow_le_pow_right C.L_pos 𝔟.eMc_le_eM)) W, ?_⟩
  exact congrArg (· ∪ ℓ.treatedRegion 𝒳) hW

/-- **The hypotheses of `thm:minimiser` hold for the new sequence on `W⁺ ∪ 𝒵`** (Core,
`def:chain-members`(ii), (iii)). -/
theorem minimiserHyp_chainNewSeq :
    (h𝒳.chainNewSeq hL).MinimiserHyp 𝔟.hr (ℓ.chainNewSupport 𝒳) 𝔟.hG 𝔟.a₀v 𝔟.a₁v K.B₃ := by
  obtain ⟨W, hW⟩ := h.exists_support_chainNewSeq_eq_chainNewSupport h𝒳 hL
  rw [← hW]
  exact h.minimiserHyp hK 𝔟.eMc_le_eM _ W

/-- **The hypotheses of `thm:minimiser` hold for the new sequence on `W ∪ 𝒵`** (Core,
`thm:support`), the Dirichlet domain of the identity (ii) of `prop:chain-identities`. -/
theorem minimiserHyp_chainNewSeq_union :
    (h𝒳.chainNewSeq hL).MinimiserHyp 𝔟.hr (ℓ.support ∪ ℓ.treatedRegion 𝒳) 𝔟.hG 𝔟.a₀v 𝔟.a₁v
      K.B₃ := by
  obtain ⟨W, hW⟩ := h.exists_support_toDomainSeq_eq_support ℓ
  rw [← hW]
  exact h.minimiserHyp hK 𝔟.eMc_le_eM _ (h𝒳.chainNewUnionSupport hL h.eM₁_le_eM
    (h.R₂_mul_M₁_le.trans (Nat.pow_le_pow_right C.L_pos 𝔟.eMc_le_eM)) W)

/-- **The hypotheses of `thm:minimiser` hold for the outer part of the cut sequence on a domain**,
on the support `Y ∩ (𝒴 ∩ W⁺)` (Core, `prop:chain-domains`(i), the remark after
`def:chain-members`); its uniqueness and its collar are hypotheses of
`Label.RChoice.ChainHyp.isMinimal_restrict_chainCutField`. -/
theorem minimiserHyp_outerSeqOn (hY : (C.pi n ℓ.ord_le).IsUnion Y) :
    (h𝒳.outerSeqOn 𝔟 hL Y).MinimiserHyp 𝔟.hr (Y ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) 𝔟.hG
      𝔟.a₀v 𝔟.a₁v K.B₃ := by
  obtain ⟨W, hW⟩ := h.exists_support_toDomainSeq_eq_supportPlus ℓ
  rw [← hW]
  exact h.minimiserHyp_localisedSeq_inter hK (h𝒳.chainOuterInterSupport hL 𝔟.M₁_le
    𝔟.eMc_add_two_le (h.M₁_eq.symm ▸ K.M₁_pos) h.eM₁_le_eM h.R₂_mul_M₁_le W) le_rfl ℓ.ord_le
    (𝔟.isUnion_grid_of_isUnion_pi hY)

/-- **The hypotheses of `thm:minimiser` hold for the new sequence on a domain**, on the support
`Y ∩ (W⁺ ∪ 𝒵)` (Core, `prop:chain-domains`(i)); its uniqueness and its collar are hypotheses of
`Label.RChoice.ChainHyp.isMinimal_restrict_chainBoxField`. -/
theorem minimiserHyp_newSeqOn (hY : (C.pi n ℓ.ord_le).IsUnion Y) :
    (h𝒳.newSeqOn 𝔟 hL Y).MinimiserHyp 𝔟.hr (Y ∩ ℓ.chainNewSupport 𝒳) 𝔟.hG 𝔟.a₀v 𝔟.a₁v K.B₃ := by
  obtain ⟨W, hW⟩ := h.exists_support_chainNewSeq_eq_chainNewSupport h𝒳 hL
  rw [← hW]
  exact h.minimiserHyp_localisedSeq_inter hK W 𝔟.eMc_le_eM ℓ.ord_le
    (𝔟.isUnion_grid_of_isUnion_pi hY)

/-- **The hypotheses of `thm:minimiser` hold for the sequence of the label on a domain**, on the
support `Y ∩ W⁺` (Core, `def:chain-pair`(v)): for a union `Y` of cubes of the side `L M_c`, such as
a union of cubes of `π_n` or of the grid of the side `(M/L)a_n`, by `M ≥ L² M_c`.  With them the
collar of `def:support` holds on this set (`DomainSeq.MinimiserHyp.hasCollar`). -/
theorem minimiserHyp_labelSeqOn {hg : 𝔟.eMc + 1 ≤ C.mT + C.k}
    (hY : (C.grid (𝔟.eMc + 1) hg).IsUnion Y) :
    (ℓ.labelSeqOn 𝔟 Y).MinimiserHyp 𝔟.hr (Y ∩ ℓ.supportPlus) 𝔟.hG 𝔟.a₀v 𝔟.a₁v K.B₃ := by
  obtain ⟨W, hW⟩ := h.exists_support_toDomainSeq_eq_supportPlus ℓ
  rw [← hW]
  exact h.minimiserHyp_localisedSeq_inter hK W 𝔟.eMc_le_eM ℓ.ord_le hY

omit hK in
include h𝒳 hL in
/-- **The support `Y ∩ (W⁺ ∪ 𝒵)` of the sequence of the label localised to a domain `Y`** (Core,
`def:chain-pair`(v), `def:support`): the support `W⁺ ∪ 𝒵` of the new sequence is one of the label,
whose domains lie in those of the new sequence. -/
theorem exists_support_labelSeqOn_chainNewSupport {hg : 𝔟.eMc + 1 ≤ C.mT + C.k}
    (hY : (C.grid (𝔟.eMc + 1) hg).IsUnion Y) :
    ∃ W : (ℓ.labelSeqOn 𝔟 Y).Support K.eM₁ h.eM₁_le K.R₂, W.sites = Y ∩ ℓ.chainNewSupport 𝒳 := by
  obtain ⟨W, hW⟩ := h.exists_support_chainNewSeq_eq_chainNewSupport h𝒳 hL
  exact ⟨DomainSeq.Support.localisedInter (D := ℓ.toDomainSeq) (W.ofΩOneSubset
    ((h𝒳.Ω_subset_chainOldΩ 1).trans (Label.chainOldΩ_subset_chainNewΩ 1))) hY
    (h.eM₁_le_eMc.trans (Nat.le_succ _)) (h.M₁_eq.symm ▸ K.M₁_pos) h.R₂_mul_M₁_le,
    congrArg (Y ∩ ·) hW⟩

include h𝒳 hL in
/-- **The hypotheses of `thm:minimiser` hold for the sequence of the label on a domain**, on the
support `Y ∩ (W⁺ ∪ 𝒵)` of the third configuration of the chain (Core, `def:chain-pair`(v)). -/
theorem minimiserHyp_labelSeqOn_chainNewSupport {hg : 𝔟.eMc + 1 ≤ C.mT + C.k}
    (hY : (C.grid (𝔟.eMc + 1) hg).IsUnion Y) :
    (ℓ.labelSeqOn 𝔟 Y).MinimiserHyp 𝔟.hr (Y ∩ ℓ.chainNewSupport 𝒳) 𝔟.hG 𝔟.a₀v 𝔟.a₁v K.B₃ := by
  obtain ⟨W, hW⟩ := h.exists_support_labelSeqOn_chainNewSupport h𝒳 hL hY
  rw [← hW]
  exact h.minimiserHyp hK le_rfl _ W

end BoundaryParams.IsOfMinimiser

end CoreLean.WilsonLoop
