module

public import CoreLean.WilsonLoop.Core.ChainCutSource
public import CoreLean.WilsonLoop.Core.ChainCutTrivial
public import CoreLean.WilsonLoop.Core.ChainFirstSetting
public import CoreLean.WilsonLoop.Core.ChainOuterDomain
public import CoreLean.WilsonLoop.Core.ChainPairDomains
public import CoreLean.WilsonLoop.Core.HoleSetting

/-!
# The sequences of the second and of the third link

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:second-sequence`: the outer part of the cut
sequence of a chain, localised to a domain `Y₂` which contains the components which it meets, is the
refinement of the old sequence on `Y₂ ∖ 𝒲₂` of the example after (G2) in `sec:chain-estimates`.
The proof uses three facts on the old sequence, and `lem:third-sequence` has the same proof for the
sequence of the label.  So the statement is proved here for every sequence of domains inside the old
one which agrees with it up to the order `h` (`Label.AreSmallOld.isHoleRefinement`).

## Main definitions

* `Label.AreSmallOld.outerSetting`: the setting of `sec:chain-estimates` for such a sequence, made
  minimal on `𝒴 = 𝒲₂ᶜ` up to the order `h` and localised to a domain.
* `Label.AreSmallOld.secondSetting`, `Label.AreSmallOld.thirdSetting`: those of the second and of
  the third link.

## Main statements

* `Label.AreSmallOld.mem_sdiff_of_mem_siteNbhd_chainNbhd`: the sites outside `𝒲₂` within
  `M R_{h+1} a_{h+1}` of `𝒲₂` lie in `Ω''_h ∖ Ω''_{h+1}`.
* `Label.AreSmallOld.isHoleRefinement`: the conditions of the example.
* `Label.AreSmallOld.isSupport_outerSetting`: the support.
* `Label.AreSmallOld.isHoleRefinement_secondSetting`,
  `Label.AreSmallOld.isRefinement_secondSetting`,
  `Label.AreSmallOld.mem_boundaryBonds_secondSetting`,
  `Label.AreSmallOld.exists_end_or_mem_bondsWithin_secondSetting`: `lem:second-sequence`.
* `Label.AreSmallOld.isHoleRefinement_thirdSetting`: `lem:third-sequence`.

## Implementation notes

* The Core has the grid of the cubes of `𝗋_{h+1}`, of side `σ_𝒲 = M R_{h+1} a_{h+1}`, in the
  example, and shows `σ_𝒲 ≤ M a_n` from the 21 cubes in a row of `W_h^{∼10}`.  We use the grid
  `π_{h+1}`, of side `M a_{h+1}`, of which `𝒲₂` is a union of cubes too: the example asks only for a
  side of at least `L M a_h`, and `M a_{h+1} ≤ M a_n` needs no component.  The width
  `M R_{h+1} a_{h+1}` is kept in `mem_sdiff_of_mem_siteNbhd_chainNbhd`.

## References

* Core, `lem:second-sequence`, `lem:third-sequence`, `eq:second-sequence`, `eq:third-sequence`,
  `def:chain-sequences`, `lem:reduced-regions`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open CubeGrid Label

variable {N : ℕ}

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}

/-! ### The three facts of the proof -/

/-- **The sites of `𝒴` next to `𝒲₂` lie in the layer `h` of the old sequence** (Core, the proof of
`lem:second-sequence`, the first proviso): those within `σ_𝒲 = M R_{h+1} a_{h+1}` lie in
`Ω''_h ∖ Ω''_{h+1}`. -/
theorem mem_sdiff_of_mem_siteNbhd_chainNbhd (h𝒳 : ℓ.AreSmallOld P 𝒳) {x : Site C.size}
    (hx : x ∉ ℓ.chainNbhd P 𝒳 2) (hxW : x ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (chainWidth C n P)) :
    x ∈ ℓ.chainOldΩ P 𝒳 (P.oldOrder n) \ ℓ.chainOldΩ P 𝒳 (P.oldOrder n + 1) := by
  obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hxW
  have hxc : x ∈ ℓ.chainCollar P 𝒳 := mem_chainCollar.2 ⟨by
    by_contra h
    have := h𝒳.chainWidth_lt_dinf hw h
    rw [Blocks.dinf_comm] at this
    omega, fun h ↦ hx (chainNbhd_mono (by norm_num) h)⟩
  exact mem_sdiff.2 ⟨h𝒳.chainCollar_subset_chainOldΩ hxc,
    disjoint_left.1 h𝒳.disjoint_chainCollar_chainOldΩ hxc⟩

/-- **The old sequence above the order `h` is far from `𝒲₂`** (Core, the proof of
`lem:second-sequence`, the second proviso): `Ω''_{i+1}` lies at a distance greater than
`(4 + 27L^{i-h}) M_c a_h` from `𝒲₂`, for `h ≤ i`. -/
theorem distGE_chainOldΩ_chainNbhd (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) {eMc : ℕ}
    (heMc : eMc + 2 ≤ C.eM) {i : ℕ} (hi : P.oldOrder n ≤ i) :
    DistGE ((4 + 27 * C.L ^ (i - P.oldOrder n)) * C.L ^ eMc * C.L ^ P.oldOrder n + 1)
      (ℓ.chainOldΩ P 𝒳 (i + 1)) (ℓ.chainNbhd P 𝒳 2) := by
  refine (h𝒳.distGE_chainNbhd_chainOldΩ_of_lt hL (Nat.lt_succ_of_le hi)).symm.mono ?_
    subset_rfl subset_rfl
  have h₁ : C.L ^ (i - P.oldOrder n) * C.L ^ P.oldOrder n = C.L ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  have h₂ : C.L ^ P.oldOrder n ≤ C.L ^ i := Nat.pow_le_pow_right C.L_pos hi
  have h₃ : 1 ≤ C.L ^ eMc * C.L ^ i := Nat.one_le_iff_ne_zero.2
    (mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)).ne'
  have h₄ : 32 ≤ C.L ^ 2 := by nlinarith
  calc (4 + 27 * C.L ^ (i - P.oldOrder n)) * C.L ^ eMc * C.L ^ P.oldOrder n + 1
      = 4 * C.L ^ eMc * C.L ^ P.oldOrder n +
          27 * C.L ^ eMc * (C.L ^ (i - P.oldOrder n) * C.L ^ P.oldOrder n) + 1 := by ring
    _ ≤ 4 * C.L ^ eMc * C.L ^ i + 27 * C.L ^ eMc * C.L ^ i + C.L ^ eMc * C.L ^ i := by
        rw [h₁]; gcongr
    _ = 32 * (C.L ^ eMc * C.L ^ i) := by ring
    _ ≤ C.L ^ 2 * (C.L ^ eMc * C.L ^ i) := by gcongr
    _ = C.L ^ (eMc + 2) * C.L ^ i := by ring
    _ ≤ C.M * C.L ^ i := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right C.L_pos heMc)

/-- **The cubes of `𝒲₂` are far from the boundary of a domain** (Core, the proof of
`lem:second-sequence`) which contains the components which it meets: a set of `𝒲_q`, `q ≤ 10`, in
one component lies in the domain at a distance of `M a_n` from its complement, or at this distance
from the domain. -/
theorem subset_and_distGE_or_distGE (h𝒳 : ℓ.AreSmallOld P 𝒳) {Y X : Finset (C.pi n ℓ.ord_le).Idx}
    (hY : Cubes.IsUnionOfComponents 𝒳 Y) (hX : X ∈ 𝒳) {q : ℕ} (hq : q ≤ 10)
    {A : Finset (Site C.size)} (hA : A ⊆ ℓ.oldNbhd X (P.oldOrder n) q) :
    A ⊆ (C.pi n ℓ.ord_le).unionSites Y ∧
        DistGE (C.pi n ℓ.ord_le).side A ((C.pi n ℓ.ord_le).unionSites Y)ᶜ ∨
      DistGE (C.pi n ℓ.ord_le).side A ((C.pi n ℓ.ord_le).unionSites Y) := by
  have hX' := h𝒳 X hX
  have h₁ := hX'.isActive.oldOrder_lt_baseOrder
  have h₂ := hX'.isActive.baseOrder_add_one_lt
  have hbox : A ⊆ ℓ.treatedBox P X := hA.trans
    ((hX'.oldNbhd_subset_oldNbhd le_rfl h₁ (by omega) hq).trans (oldNbhd_mono (by norm_num)))
  have hd : DistGE (C.pi n ℓ.ord_le).side A ((C.pi n ℓ.ord_le).unionSites X)ᶜ := by
    refine hX'.distGE_treatedBox_compl_inter_Z.mono ?_ hbox
      (compl_subset_compl.2 inter_subset_right)
    rw [CubeSystem.pi_side]
    omega
  by_cases hXY : (X ∩ Y).Nonempty
  · have hsub := unionSites_mono (g := C.pi n ℓ.ord_le) (hY X hX hXY)
    exact .inl ⟨hbox.trans (hX'.treatedBox_subset_unionSites.trans hsub),
      hd.mono le_rfl subset_rfl (compl_subset_compl.2 hsub)⟩
  · refine .inr (hd.mono le_rfl subset_rfl fun x hx ↦ mem_compl.2 fun hxX ↦ hXY ?_)
    exact ⟨_, mem_inter.2 ⟨mem_unionSites.1 hxX, mem_unionSites.1 hx⟩⟩

/-! ### The setting -/

/-- **A sequence made minimal on `𝒴` up to the order `h` and localised to a domain** (Core,
`eq:second-sequence` and `eq:third-sequence`): the setting of `sec:chain-estimates` on
`(Y₀ ∖ 𝒲₂) ∩ W'`, with the support `W` of the label, and with fields on `Y₀^∼ ∩ (W⁺ ∪ 𝒵)`, for a
sequence of domains inside the old sequence. -/
def outerSetting (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L)
    (D : DomainSeq C.toScales C.eM C.eM_le_mT 27) (hD : ∀ i, D.Ω i ⊆ ℓ.chainOldΩ P 𝒳 i)
    (Y₀ : Finset (Site C.size)) : LocalisedSetting C.eM_le_mT 27 𝔟.heMc 27 :=
  (D.holeSetting 𝔟.eMc 𝔟.M₁ (P.oldOrder n) Y₀ (ℓ.chainNbhd P 𝒳 2)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos 𝔟.eMc_le_eM)) 𝔟.M₁_le 𝔟.eMc_le_eM
    ((P.oldOrder_le n).trans ℓ.ord_le)
    ((h𝒳.distGE_compl_chainOuterRegion hL 𝔟.eMc_add_two_le).mono le_rfl subset_rfl (hD _)) n
    ℓ.ord_le (subset_empty.1 ((hD _).trans_eq (chainOldΩ_of_gt n.lt_succ_self)))
    (C.pi n ℓ.ord_le) (𝔟.two_mul_le_pi_side hL ℓ.ord_le)).withSets
      ((Y₀ \ ℓ.chainNbhd P 𝒳 2) ∩ ℓ.linkSupport)
      ((C.pi n ℓ.ord_le).enlargeSites 1 Y₀ ∩ ℓ.chainNewSupport 𝒳) fun x hx ↦
        h𝒳.unitCube_subset_linkRegion 𝔟 hL D
          (subset_empty.1 ((hD _).trans_eq (chainOldΩ_of_gt n.lt_succ_self)))
          (fun _ hi hik _ hxi _ hyx ↦ mem_union_left _ (mem_linkSupport_of_mem_Ω D (by norm_num)
            ((hD 1).trans h𝒳.chainOldΩ_one.subset) 𝔟.eMc_add_two_le hi hik hxi hyx))
          (mem_inter.2 ⟨(mem_sdiff.1 (mem_inter.1 hx).1).1, mem_union_left _ (mem_inter.1 hx).2⟩)

variable {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}
  {Y : Finset (C.pi n ℓ.ord_le).Idx}

section General

/-- The side `M a_n` of the cubes of `π_n` is at least `12 M_c a_n`. -/
theorem _root_.CoreLean.WilsonLoop.BoundaryParams.twelve_mul_le_pi_side (𝔟 : BoundaryParams C G)
    (hL : 28 ≤ C.L) (hn : n ≤ C.k) : 12 * C.L ^ 𝔟.eMc * C.L ^ n ≤ (C.pi n hn).side :=
  le_trans (by gcongr; norm_num) (𝔟.sq_mul_le_pi_side hL hn)

variable {D : DomainSeq C.toScales C.eM C.eM_le_mT 27} {hD : ∀ i, D.Ω i ⊆ ℓ.chainOldΩ P 𝒳 i}

/-- The support of the setting contains the sites of `Y₀ ∖ 𝒲₂` within `M_c a_i` of `Ω_i`, `i ≥ 1`. -/
theorem mem_outerSetting_Y {Y₀ : Finset (Site C.size)} {i : ℕ} (hi : 1 ≤ i) (hik : i ≤ C.k)
    {x : Site C.size} (hx : x ∈ D.Ω i) {y : Site C.size} (hy : y ∈ Y₀ \ ℓ.chainNbhd P 𝒳 2)
    (hyx : Blocks.dinf y x ≤ C.L ^ 𝔟.eMc * C.L ^ i) :
    y ∈ (h𝒳.outerSetting 𝔟 hL D hD Y₀).Y :=
  mem_inter.2 ⟨hy, mem_linkSupport_of_mem_Ω D (by norm_num) ((hD 1).trans h𝒳.chainOldΩ_one.subset)
    𝔟.eMc_lt_eM hi hik hx hyx⟩

/-- **(G2) for the setting**: the sites within `M_c a_i` of a site of its support in `Ω_i` carry the
fields. -/
theorem mem_outerSetting_X {Y₀ : Finset (Site C.size)} {i : ℕ} {x : Site C.size}
    (hx : x ∈ (h𝒳.outerSetting 𝔟 hL D hD Y₀).Y) (hxi : x ∈ D.Ω i) {y : Site C.size}
    (hyx : Blocks.dinf y x ≤ C.L ^ 𝔟.eMc * C.L ^ i) :
    y ∈ (h𝒳.outerSetting 𝔟 hL D hD Y₀).X :=
  h𝒳.mem_linkRegion D (subset_empty.1 ((hD _).trans_eq (chainOldΩ_of_gt n.lt_succ_self)))
    𝔟.eMc_le_eM (fun _ hj hjk _ hz _ hwz ↦ mem_union_left _ (mem_linkSupport_of_mem_Ω D (by norm_num)
      ((hD 1).trans h𝒳.chainOldΩ_one.subset) 𝔟.eMc_lt_eM hj hjk hz hwz))
    (mem_inter.2 ⟨(mem_sdiff.1 (mem_inter.1 hx).1).1, mem_union_left _ (mem_inter.1 hx).2⟩) hxi hyx

/-- **The conditions of the example after (G2)** (Core, `lem:second-sequence` and
`lem:third-sequence`): for `1 ≤ h < n`, a domain of `𝐃_n` which contains the components of `𝒳`
which it meets, and a sequence of domains inside the old sequence, with the same domain of the order
`h`, the sequence made minimal on `𝒴` and localised is the refinement of the example, with
`Y° = Y`, `𝒲 = 𝒲₂`. -/
theorem isHoleRefinement_holeSetting (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hYc : Y.Nonempty) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    (hDh : D.Ω (P.oldOrder n) = ℓ.chainOldΩ P 𝒳 (P.oldOrder n)) :
    (D.holeSetting 𝔟.eMc 𝔟.M₁ (P.oldOrder n) ((C.pi n ℓ.ord_le).unionSites Y)
      (ℓ.chainNbhd P 𝒳 2)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos 𝔟.eMc_le_eM)) 𝔟.M₁_le 𝔟.eMc_le_eM
      ((P.oldOrder_le n).trans ℓ.ord_le)
      ((h𝒳.distGE_compl_chainOuterRegion hL 𝔟.eMc_add_two_le).mono le_rfl subset_rfl (hD _)) n
      ℓ.ord_le (subset_empty.1 ((hD _).trans_eq (chainOldΩ_of_gt n.lt_succ_self)))
      (C.pi n ℓ.ord_le) (𝔟.two_mul_le_pi_side hL ℓ.ord_le)).IsHoleRefinement 𝔟.M₁ n
      (C.pi n ℓ.ord_le) ((C.pi n ℓ.ord_le).unionSites Y) (P.oldOrder n) (ℓ.chainNbhd P 𝒳 2) := by
  have hk : P.oldOrder n + 1 ≤ C.k := by have := ℓ.ord_le; omega
  have hu : ∀ X ∈ 𝒳, (C.pi (P.oldOrder n + 1) hk).IsUnion (ℓ.oldNbhd X (P.oldOrder n) 2) :=
    fun X hX ↦ (isUnion_oldNbhd (h𝒳 X hX).oldOrder_lt 2).of_dvd (C.pi_side_dvd_r _)
  refine DomainSeq.isHoleRefinement_holeSetting h1 hn (unionSites_mem_nonemptyUnions hYc)
    ((Nat.le_mul_of_pos_left _ (by norm_num : 0 < 12)).trans
      ((mul_assoc 12 _ _).symm.trans_le (𝔟.twelve_mul_le_pi_side hL ℓ.ord_le))) ?_ fun i hi _ ↦
      (h𝒳.distGE_chainOldΩ_chainNbhd hL 𝔟.eMc_add_two_le hi).mono le_rfl (hD _) subset_rfl
  refine ⟨C.pi (P.oldOrder n + 1) hk, ?_, ?_, ?_, ?_, fun x hx hxW ↦ ?_⟩
  · rw [CubeSystem.pi_side]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ 𝔟.eMc_le_eM) (pow_dvd_pow _ (Nat.le_succ _))
  · rw [CubeSystem.pi_side, CubeSystem.pi_side]
    exact le_of_eq (by ring)
  · rw [CubeSystem.pi_side, CubeSystem.pi_side]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos hn)
  · obtain ⟨Q, hQ⟩ := isUnion_iff_exists.1 (IsUnion.biUnion hu)
    refine ⟨Q, hQ, fun q hq ↦ ?_⟩
    obtain ⟨w, hw⟩ := unionSites_nonempty.2 (singleton_nonempty q)
    have hwW : w ∈ ℓ.chainNbhd P 𝒳 2 :=
      hQ.subset (unionSites_mono (singleton_subset_iff.2 hq) hw)
    obtain ⟨X, hX, hwX⟩ := mem_chainNbhd.1 hwW
    refine h𝒳.subset_and_distGE_or_distGE hY hX (by norm_num : 2 ≤ 10) ?_
    rw [unionSites_singleton, ← mem_singleton.1 (mem_unionSites.1 hw)]
    exact hu X hX w hwX
  · obtain ⟨-, hxW₂⟩ := mem_sdiff.1 hx
    have h := mem_sdiff.1 (h𝒳.mem_sdiff_of_mem_siteNbhd_chainNbhd hxW₂
      (siteNbhd_mono subset_rfl (by
        rw [CubeSystem.pi_side, chainWidth]
        exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))) hxW))
    exact mem_sdiff.2 ⟨hDh ▸ h.1, fun h' ↦ h.2 (hD _ h')⟩

/-- **The conditions of the example after (G2) on the support `W`** (Core, `lem:second-sequence` and
`lem:third-sequence`): the refinement of `isHoleRefinement_holeSetting` on `(Y ∖ 𝒲₂) ∩ W'`. -/
theorem isHoleRefinement (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n) (hYc : Y.Nonempty)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    (hDh : D.Ω (P.oldOrder n) = ℓ.chainOldΩ P 𝒳 (P.oldOrder n)) :
    (h𝒳.outerSetting 𝔟 hL D hD ((C.pi n ℓ.ord_le).unionSites Y)).IsHoleRefinement 𝔟.M₁ n
      (C.pi n ℓ.ord_le) ((C.pi n ℓ.ord_le).unionSites Y) (P.oldOrder n) (ℓ.chainNbhd P 𝒳 2) :=
  (isHoleRefinement_holeSetting (h𝒳 := h𝒳) (𝔟 := 𝔟) (hL := hL) (hD := hD) h1 hn hYc hY
    hDh).withSets inter_subset_left
    (fun i hi x hx y hy hyx ↦ mem_outerSetting_Y (h𝒳 := h𝒳) (𝔟 := 𝔟) (hL := hL) (hD := hD) hi
      (by_contra fun hik ↦ notMem_empty x (D.Ω_eq_empty i (not_le.1 hik) ▸ hx)) hx hy hyx)
    fun i x hx hxi y hyx ↦ mem_outerSetting_X (h𝒳 := h𝒳) (𝔟 := 𝔟) (hL := hL) (hD := hD) hx hxi
      hyx

/-- **`(Y ∖ 𝒲₂) ∩ W'` is a support** (Core, `lem:second-sequence`, by the example after (G2)), for the
grid `π^{M₁}_0` and the number `R₂` with `R₂ M₁ ≤ M_c`. -/
theorem isSupport_outerSetting
    (H : (h𝒳.outerSetting 𝔟 hL D hD ((C.pi n ℓ.ord_le).unionSites Y)).IsHoleRefinement 𝔟.M₁ n
      (C.pi n ℓ.ord_le) ((C.pi n ℓ.ord_le).unionSites Y) (P.oldOrder n) (ℓ.chainNbhd P 𝒳 2))
    (hM₁ : 0 < 𝔟.M₁) {eM₁ : ℕ} (heM₁ : eM₁ ≤ C.eM) {R₂ : ℕ}
    (hR₂ : R₂ * C.L ^ eM₁ ≤ C.L ^ 𝔟.eMc) :
    (h𝒳.outerSetting 𝔟 hL D hD ((C.pi n ℓ.ord_le).unionSites Y)).IsSupport eM₁
      (heM₁.trans (C.eM_le_mT.trans (Nat.le_add_right _ _))) R₂ := by
  have hu : ∀ {e : ℕ} (he : e ≤ C.eM), (C.grid e (he.trans (C.eM_le_mT.trans
      (Nat.le_add_right _ _)))).IsUnion ((C.pi n ℓ.ord_le).unionSites Y) := fun he ↦
    (isUnion_unionSites Y).of_dvd (Scales.grid_side_dvd _ _ (by omega))
  have he : 𝔟.eMc + 1 ≤ C.eM := by have := 𝔟.eMc_add_two_le; omega
  exact H.isSupport ℓ.ord_le (((hu heM₁).sdiff (h𝒳.isUnion_chainNbhd heM₁ 2)).inter
    (ℓ.isUnion_linkSupport heM₁)) (hu heM₁) (hu he) (h𝒳.isUnion_chainNbhd heM₁ 2)
    (h𝒳.isUnion_chainNbhd he 2) hM₁ hR₂

end General

/-! ### `lem:second-sequence` -/

variable (h𝒳 𝔟 hL) in
/-- **The setting of the second link** (Core, `lem:second-sequence`, `eq:second-sequence`): the
refinement of the old sequence on `Y₂ ∖ 𝒲₂`, for the domain `Y₂`.  Its sequence is the outer part of
the cut sequence, localised to `Y₂` (`secondSetting_D'`). -/
def secondSetting (Y₂ : Finset (Site C.size)) : LocalisedSetting C.eM_le_mT 27 𝔟.heMc 27 :=
  h𝒳.outerSetting 𝔟 hL (h𝒳.chainOldSeq hL) (fun _ ↦ subset_rfl) Y₂

/-- The given sequence of the second link is the old sequence. -/
theorem secondSetting_D (Y₂ : Finset (Site C.size)) :
    (h𝒳.secondSetting 𝔟 hL Y₂).D = h𝒳.chainOldSeq hL := rfl

/-- **The outer part of the cut sequence, localised to `Y₂`, is the sequence of the second link**
(Core, `lem:second-sequence`, "The domains"). -/
theorem secondSetting_D' (Y₂ : Finset (Site C.size)) :
    (h𝒳.secondSetting 𝔟 hL Y₂).D' = h𝒳.outerSeqOn 𝔟 hL Y₂ := rfl

/-- The support of the second link is `(Y₂ ∖ 𝒲₂) ∩ W'`. -/
theorem secondSetting_Y (Y₂ : Finset (Site C.size)) :
    (h𝒳.secondSetting 𝔟 hL Y₂).Y = (Y₂ \ ℓ.chainNbhd P 𝒳 2) ∩ ℓ.linkSupport := rfl

/-- The region of the second link is `Y₂^∼ ∩ (W⁺ ∪ 𝒵)`. -/
theorem secondSetting_X (Y₂ : Finset (Site C.size)) : (h𝒳.secondSetting 𝔟 hL Y₂).X =
    (C.pi n ℓ.ord_le).enlargeSites 1 Y₂ ∩ ℓ.chainNewSupport 𝒳 := rfl

section Second

variable (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n) (hYc : Y.Nonempty)
  (hY : Cubes.IsUnionOfComponents 𝒳 Y)
include h1 hn hYc hY

/-- **The sequence of the second link is the example after (G2)** (Core, `lem:second-sequence`),
with `Y° = Y₂` and `𝒲 = 𝒲₂`; its domains are those of `eq:second-sequence`
(`LocalisedSetting.IsHoleRefinement.Ω_eq`). -/
theorem isHoleRefinement_secondSetting :
    (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).IsHoleRefinement 𝔟.M₁ n
      (C.pi n ℓ.ord_le) ((C.pi n ℓ.ord_le).unionSites Y) (P.oldOrder n) (ℓ.chainNbhd P 𝒳 2) :=
  isHoleRefinement h1 hn hYc hY rfl

/-- **The sequence of the second link is a refinement of the old sequence on `Y₂ ∖ 𝒲₂`** (Core,
`lem:second-sequence`). -/
theorem isRefinement_secondSetting :
    (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).IsRefinement 𝔟.M₁ n
      (C.pi n ℓ.ord_le) ((C.pi n ℓ.ord_le).unionSites Y) :=
  (isHoleRefinement_secondSetting h1 hn hYc hY).isRefinement (by omega) 𝔟.M₁_le
    ℓ.ord_le (𝔟.twelve_mul_le_pi_side hL ℓ.ord_le)
    (by rw [CubeSystem.pi_side]; exact Nat.dvd_mul_left _ _)

/-- **The boundary bonds of the second link are the outer bonds of the localisation** (Core,
`lem:second-sequence`, the last statement). -/
theorem mem_boundaryBonds_secondSetting {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).layerBonds i hi)
    (hbY : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites Y)) :
    b ∈ (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).boundaryBonds n
        ((C.pi n ℓ.ord_le).unionSites Y) i hi ↔
      b ∉ (outerSeq[h𝒳, hL, 𝔟]).layerBonds i hi :=
  DomainSeq.mem_boundaryBonds_holeSetting (hD := chainOldΩ_of_gt n.lt_succ_self)
    (hg := 𝔟.two_mul_le_pi_side hL ℓ.ord_le) (by omega)
    (isHoleRefinement_secondSetting h1 hn hYc hY) (𝔟.twelve_mul_le_pi_side hL ℓ.ord_le) hb hbY

/-- **The bonds of the second link which are not bonds of the old sequence** (Core,
`lem:second-sequence`, the last statement): a bond of a layer in `Y₂` which is not a bond of the
same layer of the old sequence is an outer bond of the localisation, with an end in the boundary
layer of `Y₂`, or it has an index below `h` and both ends within `(4M_c + 1)a_h` of `𝒲₂`. -/
theorem exists_end_or_mem_bondsWithin_secondSetting {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).layerBonds i hi)
    (hbY : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites Y))
    (hbD : b ∉ (h𝒳.chainOldSeq hL).layerBonds i hi) :
    (b ∉ (outerSeq[h𝒳, hL, 𝔟]).layerBonds i hi ∧ b ∈ C.bondsMeeting i hi
        ((C.pi n ℓ.ord_le).unionSites Y \
          minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ ((C.pi n ℓ.ord_le).unionSites Y) n)) ∨
      i < P.oldOrder n ∧ b ∈ C.bondsWithin i hi
        (siteNbhd (ℓ.chainNbhd P 𝒳 2) ((4 * C.L ^ 𝔟.eMc + 1) * C.L ^ P.oldOrder n)) := by
  have H := isHoleRefinement_secondSetting (h𝒳 := h𝒳) (𝔟 := 𝔟) (hL := hL) h1 hn hYc hY
  have hbY' := Scales.mem_bondsWithin.1 hbY
  refine (H.exists_end_or_mem_bondsWithin (by omega) 𝔟.M₁_le ℓ.ord_le hb hbD).imp_left
    fun ⟨y, hy, hyΩ, hyn, hyY⟩ ↦ ?_
  have hyY' : (C.cells i hi).centre y ∈ (C.pi n ℓ.ord_le).unionSites Y := by
    rcases hy with rfl | rfl
    exacts [hbY'.1, hbY'.2]
  -- the end is close to the complement of `Y₂`, so that it is not in `𝒲₂`
  have hyW : (C.cells i hi).centre y ∉ ℓ.chainNbhd P 𝒳 2 := fun hyW ↦ by
    obtain ⟨z, hz, hyz⟩ := mem_siteNbhd.1 hyY
    have h₁ := H.lt_add_of_mem (x := (C.cells i hi).centre y) hyW hz hyY'
    have h₂ := 𝔟.twelve_mul_le_pi_side hL ℓ.ord_le
    have h₃ := (C.pi n ℓ.ord_le).side_pos
    rw [Blocks.dinf_self, Blocks.dinf_comm z] at h₁
    simp only [mul_assoc] at *
    omega
  have hyY₂ : (C.cells i hi).centre y ∈
      (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).Y :=
    H.mem_Y (i + 1) (Nat.succ_pos i) _ hyΩ _ (mem_sdiff.2 ⟨hyY', hyW⟩)
      ((Blocks.dinf_self _).trans_le (Nat.zero_le _))
  refine ⟨(mem_boundaryBonds_secondSetting h1 hn hYc hY hb hbY).1 (mem_inter.2
    ⟨mem_sdiff.2 ⟨hb, hbD⟩, ?_⟩), ?_⟩
  · have key : (C.cells i hi).centre y ∈
        (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).boundarySites n
          ((C.pi n ℓ.ord_le).unionSites Y) :=
      mem_inter.2 ⟨LocalisedSetting.Y_subset_plusSites _ hyY₂, siteNbhd_mono subset_rfl (by gcongr; norm_num) hyY⟩
    rcases hy with rfl | rfl
    exacts [Scales.mem_bondsMeeting.2 (.inl key), Scales.mem_bondsMeeting.2 (.inr key)]
  · have key := mem_sdiff.2 ⟨hyY', hyn⟩
    rcases hy with rfl | rfl
    exacts [Scales.mem_bondsMeeting.2 (.inl key), Scales.mem_bondsMeeting.2 (.inr key)]

end Second

/-! ### `lem:third-sequence` -/

variable (h𝒳 𝔟 hL) in
/-- **The setting of the third link away from `𝒲₂`** (Core, `lem:third-sequence`,
`eq:third-sequence`): the refinement of the sequence of the label on `Y₁ ∖ 𝒲₂`. -/
def thirdSetting (Y₁ : Finset (Site C.size)) : LocalisedSetting C.eM_le_mT 27 𝔟.heMc 27 :=
  h𝒳.outerSetting 𝔟 hL ℓ.toDomainSeq h𝒳.Ω_subset_chainOldΩ Y₁

/-- **The sequence of the third link away from `𝒲₂` is the example after (G2)** (Core,
`lem:third-sequence`), with `Y° = Y₁` and `𝒲 = 𝒲₂`.  That it is a refinement, and the statement on
the bonds, are `LocalisedSetting.IsHoleRefinement.isRefinement` and
`LocalisedSetting.IsHoleRefinement.exists_end_or_mem_bondsWithin`. -/
theorem isHoleRefinement_thirdSetting (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hYc : Y.Nonempty) (hY : Cubes.IsUnionOfComponents 𝒳 Y) :
    (h𝒳.thirdSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).IsHoleRefinement 𝔟.M₁ n
      (C.pi n ℓ.ord_le) ((C.pi n ℓ.ord_le).unionSites Y) (P.oldOrder n) (ℓ.chainNbhd P 𝒳 2) :=
  isHoleRefinement h1 hn hYc hY (chainOldΩ_of_le_oldOrder le_rfl).symm

end Label.AreSmallOld

end CoreLean.WilsonLoop
