module

public import CoreLean.WilsonLoop.Core.ChainAtPair
public import CoreLean.WilsonLoop.Core.ChainSecondSetting
public import CoreLean.WilsonLoop.Core.WilsonBodyOuterData

/-!
# The common sequence of the second and the third configuration

Core, `lem:third-sequence`: the refinement of the sequence of the label on `Y₁ ∖ 𝒲₂` has its domains in those of the sequence of the label localised to `Y₁`, and in those of the outer part of the cut sequence localised to a domain `Y₂ ⊇ Y₁`.  These are
the sequences of the third and of the second configuration of the chain.  On its support `Y₁ ∩ (𝒴 ∩ W')`, which lies in the supports of both, the two configurations are therefore minimisers of one sequence.

* `Label.AreSmallOld.commonSeqOn`: the refinement as a sequence;
* `Label.AreSmallOld.commonSeqOn_Ω_subset_labelSeqOn`, `Label.AreSmallOld.commonSeqOn_Ω_subset_outerSeqOn`: the two inclusions;
* `BoundaryParams.IsOfMinimiser.exists_support_commonSeqOn`: the support.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label

variable {N : ℕ} {G : GaugeGroup N}

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) {Y Y' : Finset (Site C.size)}

/-- **The refinement of the sequence of the label on `Y ∖ 𝒲₂`** (Core, `eq:third-sequence`), the sequence of `thirdSetting`. -/
def commonSeqOn (Y : Finset (Site C.size)) : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27 :=
  (h𝒳.thirdSetting 𝔟 hL Y).D'

/-- The domains of the refinement lie in those of the sequence of the label localised to `Y`. -/
theorem commonSeqOn_Ω_subset_labelSeqOn (i : ℕ) : (h𝒳.commonSeqOn 𝔟 hL Y).Ω i ⊆ (ℓ.labelSeqOn 𝔟 Y).Ω i :=
  DomainSeq.localisedSeq_Ω_mono (hle := le_rfl) (hR := le_rfl) (fun j ↦ cutΩ_subset j) subset_rfl i

/-- The domains of the refinement lie in those of the outer part of the cut sequence localised to a larger domain. -/
theorem commonSeqOn_Ω_subset_outerSeqOn (hY : Y ⊆ Y') (i : ℕ) : (h𝒳.commonSeqOn 𝔟 hL Y).Ω i ⊆ (h𝒳.outerSeqOn 𝔟 hL Y').Ω i := by
  refine DomainSeq.localisedSeq_Ω_mono (hle := le_rfl) (hR := le_rfl) (fun j ↦ ?_) hY i
  change cutΩ _ _ _ _ _ _ _ j ⊆ cutΩ _ _ _ _ _ _ _ j
  unfold cutΩ
  split_ifs
  · exact inter_subset_inter_right (h𝒳.Ω_subset_chainOldΩ j)
  · exact h𝒳.Ω_subset_chainOldΩ j

/-- **The bonds of the refinement which are not bonds of the label** (Core, `lem:third-sequence`): such a bond of the layer `i` has an end within `4M_c a_n` of the complement of `Y₁`, or `i < h` and it lies within `(4M_c + 1)a_h` of `𝒲₂`.  The set `Y₁` is arbitrary. -/
theorem exists_end_or_mem_bondsWithin_commonSeqOn {Y₁ : Finset (Site C.size)} {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (h𝒳.commonSeqOn 𝔟 hL Y₁).layerBonds i hi) (hbD : b ∉ ℓ.toDomainSeq.layerBonds i hi) :
    (∃ y, (y = b.2 ∨ y = b.2 + unit _ b.1) ∧ (C.cells i hi).centre y ∈ siteNbhd Y₁ᶜ (4 * C.L ^ 𝔟.eMc * C.L ^ n)) ∨
      i < P.oldOrder n ∧ b ∈ C.bondsWithin i hi (siteNbhd (ℓ.chainNbhd P 𝒳 2) ((4 * C.L ^ 𝔟.eMc + 1) * C.L ^ P.oldOrder n)) := by
  have hsub (j) : (h𝒳.commonSeqOn 𝔟 hL Y₁).Ω j ⊆ ℓ.Ω j := fun x hx ↦ DomainSeq.localisedSeq_Ω_subset _ (h𝒳.commonSeqOn_Ω_subset_labelSeqOn 𝔟 hL j hx)
  rw [DomainSeq.mem_layerBonds] at hb hbD
  obtain ⟨y, hy, hyΩ, hyΩ'⟩ : ∃ y, (y = b.2 ∨ y = b.2 + unit _ b.1) ∧ (C.cells i hi).centre y ∈ ℓ.Ω (i + 1) ∧ (C.cells i hi).centre y ∉ (h𝒳.commonSeqOn 𝔟 hL Y₁).Ω (i + 1) := by
    by_contra! h'
    exact hbD ⟨hb.1.imp (hsub i ·) (hsub i ·), fun h₁ ↦ hb.2.1 (h' _ (.inl rfl) h₁), fun h₁ ↦ hb.2.2 (h' _ (.inr rfl) h₁)⟩
  have hin : i + 1 ≤ n := by
    by_contra! hin
    rw [ℓ.Ω_of_lt _ hin] at hyΩ
    exact notMem_empty _ hyΩ
  have heM := C.eM_le_mT
  have heMc := 𝔟.eMc_add_two_le
  have hnk := ℓ.ord_le
  have hh := P.oldOrder_le n
  obtain ⟨z, hz⟩ : ∃ z, z = (C.cells i hi).centre y := ⟨_, rfl⟩
  rw [← hz] at hyΩ hyΩ'
  by_cases hm : z ∈ minimalΩ C.toScales 𝔟.eMc 𝔟.M₁ Y₁ n (i + 1)
  · have hcut : z ∉ cutΩ C.toScales 𝔟.eMc 𝔟.M₁ ℓ.Ω (ℓ.chainOuterRegion P 𝒳) ∅ (P.oldOrder n) (i + 1) := fun h ↦ hyΩ' (mem_inter.2 ⟨h, hm⟩)
    rcases le_or_gt (i + 1) (P.oldOrder n) with hih | hih
    · rw [cutΩ_of_le hih, mem_inter, not_and] at hcut
      obtain ⟨w, hw, hwz⟩ := exists_dinf_le_four_mul_of_notMem_minimalDomain (by omega) 𝔟.M₁_le hih (by omega) fun h ↦ hcut hyΩ (mem_union_left _ h)
      rw [chainOuterRegion, compl_compl] at hw
      refine .inr ⟨hih, ?_⟩
      have hd := (C.cells i hi).dinf_centre_add_unit_le b.2 b.1
      have hside : (C.cells i hi).side ≤ C.L ^ P.oldOrder n := Nat.pow_le_pow_right C.L_pos (by omega)
      have key : ∀ x, dinf x z ≤ C.L ^ P.oldOrder n → x ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) ((4 * C.L ^ 𝔟.eMc + 1) * C.L ^ P.oldOrder n) := fun x hx ↦
        mem_siteNbhd.2 ⟨w, hw, (dinf_triangle _ _ _).trans ((add_le_add hx ((dinf_comm _ _).trans_le hwz)).trans_eq (by ring))⟩
      refine Scales.mem_bondsWithin.2 ⟨key _ ?_, key _ ?_⟩ <;> rw [hz] <;> rcases hy with rfl | rfl
      · exact (dinf_self _).trans_le (Nat.zero_le _)
      · exact hd.trans hside
      · rw [dinf_comm]
        exact hd.trans hside
      · exact (dinf_self _).trans_le (Nat.zero_le _)
    · rw [cutΩ_of_gt hih] at hcut
      exact absurd hyΩ hcut
  · rw [minimalΩ_of_le hin] at hm
    obtain ⟨w, hw, hwz⟩ := exists_dinf_le_four_mul_of_notMem_minimalDomain (by omega) 𝔟.M₁_le hin (by omega) hm
    exact .inl ⟨y, hy, hz ▸ mem_siteNbhd.2 ⟨w, hw, (dinf_comm _ _).trans_le hwz⟩⟩

end Label.AreSmallOld

/-- **The support of the refinement** (Core, `lem:third-sequence`, `def:support`): the part of `Y` in `𝒴 ∩ W'`, that is `(Y ∩ W') ∖ 𝒲₂`. -/
theorem BoundaryParams.IsOfMinimiser.exists_support_commonSeqOn [CompactSpace G.carrier] [NeZero N] {C : CubeSystem} {𝔟 : BoundaryParams C G} {K : MinimiserConstants G 𝔟.r C.L} (h : 𝔟.IsOfMinimiser K) {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) {Y : Finset (Site C.size)} {hg : 𝔟.eMc + 1 ≤ C.mT + C.k} (hY : (C.grid (𝔟.eMc + 1) hg).IsUnion Y) :
    ∃ W : (h𝒳.commonSeqOn 𝔟 hL Y).Support K.eM₁ h.eM₁_le K.R₂, W.sites = Y ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) := by
  obtain ⟨W₀, hW₀⟩ := h.exists_support_toDomainSeq_eq_linkSupport ℓ
  let W : (h𝒳.outerSeqOn 𝔟 hL Y).Support K.eM₁ h.eM₁_le K.R₂ :=
    (h𝒳.chainOuterInterSupport hL 𝔟.M₁_le 𝔟.eMc_add_two_le (h.M₁_eq.symm ▸ K.M₁_pos) h.eM₁_le_eM h.R₂_mul_M₁_le W₀).localisedInter hY (h.eM₁_le_eMc.trans (Nat.le_succ _)) (h.M₁_eq.symm ▸ K.M₁_pos) h.R₂_mul_M₁_le
  exact ⟨W.ofΩOneSubset (h𝒳.commonSeqOn_Ω_subset_outerSeqOn 𝔟 hL subset_rfl 1), congrArg (fun W ↦ Y ∩ (ℓ.chainOuterRegion P 𝒳 ∩ W)) hW₀⟩

end CoreLean.WilsonLoop

end
