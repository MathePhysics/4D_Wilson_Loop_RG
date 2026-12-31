module

public import CoreLean.WilsonLoop.Core.ChainFirstSetting
public import CoreLean.WilsonLoop.Core.ChainOuterBound
public import CoreLean.WilsonLoop.Core.ChainSecondSetting

/-!
# The bonds of the second link of the chain

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `prop:second-configuration`, "The
form of the data": the bonds of the layers of the refinement of the second link, which are not outer
bonds of the localisation, are of three kinds.  They are told apart by the set `𝒵''`, the union of
the reduced regions `Z''_n` of the components (`Label.chainReducedRegion`), and by their layer:

* a bond with no end in `𝒵''` is a bond of the same layer of the new sequence localised to `Y₃`, so
  that the average of the first configuration on it is the datum of that link;
* a bond of a layer `i < n` with an end in `𝒵''` has both ends in `𝒵''`, its blocks lie in one box,
  and the datum of the second link on it is `1`;
* a bond of the layer `n` with an end in `𝒵''` has the other end outside `𝒵''`; its blocks lie in
  one box, and it is a bond of the layer `n` of the new sequence.

The blocks of a bond which does not have both ends in `𝒵''` lie at a distance of more than
`8M_c a_h` from `𝒲₂`, where the form `𝒜°` of the second link vanishes.

## Main statements

* `Label.AreSmallOld.distGE_chainNbhd_two_compl_chainReducedRegion`: `𝒲₂` is at the distance
  `3M a_n` from the complement of `𝒵''`.
* `Label.AreSmallOld.notMem_siteNbhd_of_notMem_bondsWithin_chainReducedRegion`: the blocks of a
  bond which leaves `𝒵''`.
* `Label.AreSmallOld.exists_bondCells_subset_treatedBox`: the blocks of a bond which meets `𝒵''`.
* `Label.AreSmallOld.mem_bondsWithin_chainReducedRegion_of_lt`,
  `Label.AreSmallOld.notMem_bondsWithin_chainReducedRegion_self`: the ends of the bonds of a layer
  of the outer part of the cut sequence which meet `𝒵''`.
* `Label.AreSmallOld.mem_newSeqOn_Ω_iff`: in `Y₂` the sequence localised to `Y₃` is the new one.
* `Label.AreSmallOld.mem_layerBonds_newSeqOn_of_chainOuterSeq`: the bonds which are bonds of the
  first link.
* `Label.AreSmallOld.notMem_boundarySites_of_dinf_le`,
  `Label.AreSmallOld.notMem_bondsMeeting_treatedBoxRegion_of_mem_boundaryBonds`: the boxes are far
  from the boundary of the domain, and no box is near a boundary bond.
* `Label.AreSmallOld.mem_layerBonds_chainOuterSeq_of_mem_bondsMeeting`: a bond which meets `𝒵''` is
  a bond of the outer part of the cut sequence.

## References

* Core, `prop:second-configuration` (the proof), `lem:reduced-regions`, `def:chain-sequences`,
  `def:chain-pair`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open CubeGrid Label

namespace Label.AreSmallOld

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}

section Region

variable (h𝒳 : ℓ.AreSmallOld P 𝒳)
include h𝒳

/-- **`𝒲₂` is at the distance `3M a_n` from the complement of `𝒵''`** (Core, the proof of
`lem:reduced-regions`(i)): `W_h^{∼2} ⊂ W_{n₀}`, and three layers of cubes of `π_n` separate `W_{n₀}`
from the complement of `Z''_n = W_{n₀}^{∼3}`. -/
theorem distGE_chainNbhd_two_compl_chainReducedRegion :
    DistGE (3 * (C.M * C.L ^ n)) (ℓ.chainNbhd P 𝒳 2) (ℓ.chainReducedRegion P 𝒳)ᶜ := by
  intro w hw z hz
  obtain ⟨X, hX, hwX⟩ := mem_chainNbhd.1 hw
  have hX' := h𝒳 X hX
  have h₁ := hX'.isActive.oldOrder_lt_baseOrder
  have h₂ := hX'.isActive.baseOrder_add_one_lt
  have key := distGE_oldNbhd (ℓ := ℓ) (X := X) (j := P.baseOrder C n) (by omega) 0 3
  rw [hX'.M_mul_R_mul_pow_baseOrder_succ_eq, zero_add, ← hX'.reducedRegion_self] at key
  exact key w (hX'.oldNbhd_subset_oldNbhd le_rfl h₁ (by omega) (by norm_num) hwX) z
    (mem_compl.2 fun h ↦ mem_compl.1 hz (mem_chainReducedRegion.2 ⟨X, hX, h⟩))

/-- **In a component `𝒵''` is the complement of the domain `Ω''_n` of the old sequence** (Core,
`eq:reduced-domains`). -/
theorem notMem_chainOldΩ_self_of_mem_chainReducedRegion {x : Site C.size}
    (hx : x ∈ ℓ.chainReducedRegion P 𝒳) : x ∉ ℓ.chainOldΩ P 𝒳 n := by
  obtain ⟨X, hX, hxX⟩ := mem_chainReducedRegion.1 hx
  have hxu := (h𝒳 X hX).reducedRegion_subset_unionSites n hxX
  rw [h𝒳.mem_chainOldΩ_iff hX hxu, mem_reducedΩ_iff_of_mem_unionSites (h𝒳 X hX).oldOrder_lt hxu]
  exact not_not.2 hxX

/-- **The blocks of a bond which does not have both ends in `𝒵''` are beyond `8M_c a_h` of `𝒲₂`**
(Core, the proof of `prop:second-configuration`: "where `𝒜° = 0`"). -/
theorem notMem_siteNbhd_of_notMem_bondsWithin_chainReducedRegion (hL : 28 ≤ C.L) {eMc : ℕ}
    (heMc : eMc + 2 ≤ C.eM) {i : ℕ} {hi : i ≤ C.k} (hin : i ≤ n) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∉ C.bondsWithin i hi (ℓ.chainReducedRegion P 𝒳)) {x : Site C.size}
    (hx : x ∈ C.bondCells hi b) :
    x ∉ siteNbhd (ℓ.chainNbhd P 𝒳 2) (8 * C.L ^ eMc * C.L ^ P.oldOrder n) := by
  intro hx'
  obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hx'
  obtain ⟨y, hy, hyZ⟩ : ∃ y, (y = b.2 ∨ y = b.2 + unit _ b.1) ∧
      (C.cells i hi).centre y ∉ ℓ.chainReducedRegion P 𝒳 := by
    by_contra! h
    exact hb (Scales.mem_bondsWithin.2 ⟨h _ (.inl rfl), h _ (.inr rfl)⟩)
  have h₁ := h𝒳.distGE_chainNbhd_two_compl_chainReducedRegion w hw _ (mem_compl.2 hyZ)
  have h₂ := Blocks.dinf_triangle w x ((C.cells i hi).centre y)
  rw [Blocks.dinf_comm w x] at h₂
  have h₃ := (C.dinf_centre_le_of_mem_bondCells hx hy).trans (by omega : _ ≤ 2 * C.L ^ i)
  have hL₀ := C.L_pos
  have h₄ : C.L ^ i ≤ C.L ^ n := Nat.pow_le_pow_right hL₀ hin
  have h₅ : C.L ^ eMc * C.L ^ P.oldOrder n ≤ C.L ^ eMc * C.L ^ n :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL₀ (P.oldOrder_le n))
  have h₆ : 28 * 28 * (C.L ^ eMc * C.L ^ n) ≤ C.M * C.L ^ n := by
    rw [← mul_assoc]
    refine Nat.mul_le_mul_right _ ?_
    calc 28 * 28 * C.L ^ eMc ≤ C.L * C.L * C.L ^ eMc := by gcongr
      _ = C.L ^ (eMc + 2) := by ring
      _ ≤ C.M := Nat.pow_le_pow_right hL₀ heMc
  have h₇ : C.L ^ n ≤ C.L ^ eMc * C.L ^ n := Nat.le_mul_of_pos_left _ (pow_pos hL₀ _)
  have h₈ : 0 < C.L ^ n := pow_pos hL₀ _
  rw [mul_assoc] at hxw
  omega

/-- **The blocks of a bond of `T^{(i)}`, `i ≤ n`, with an end in `𝒵''` lie in one box** (Core, the
proof of `prop:second-configuration`: "the blocks of its ends lie in a box"). -/
theorem exists_bondCells_subset_treatedBox {i : ℕ} {hi : i ≤ C.k} (hin : i ≤ n)
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsMeeting i hi (ℓ.chainReducedRegion P 𝒳)) :
    ∃ X ∈ 𝒳, b ∈ C.bondsWithin i hi (ℓ.treatedBox P X) ∧
      C.bondCells hi b ⊆ ℓ.treatedBox P X := by
  rw [chainReducedRegion, Scales.bondsMeeting_biUnion, mem_biUnion] at hb
  obtain ⟨X, hX, hbX⟩ := hb
  have h := Scales.bondsMeeting_subset_bondsWithin hi
    (h𝒳 X hX).reducedRegion_self_subset_treatedBox (h𝒳 X hX).distGE_reducedRegion_self
    ((Nat.pow_le_pow_right C.L_pos hin).trans (Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _))) hbX
  have hU : (C.cells i hi).IsUnion (ℓ.treatedBox P X) :=
    (h𝒳 X hX).isUnion_treatedBox.of_dvd (Scales.grid_side_dvd _ _ (by omega))
  exact ⟨X, hX, h, C.bondCells_subset hi hU (Scales.mem_bondsWithin.1 h).1
    (Scales.mem_bondsWithin.1 h).2⟩

end Region

/-! ### The bonds of the layers -/

variable {h𝒳 : ℓ.AreSmallOld P 𝒳} [CompactSpace G.carrier] {𝔟 : BoundaryParams C G}
  {hL : 28 ≤ C.L} {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}

/-- **A bond of a layer `i < n` of the outer part of the cut sequence with an end in `𝒵''` has both
ends in `𝒵''`, and the datum `𝖵^c` is trivial on it** (Core, the proof of
`prop:second-configuration`): the other end lies in the box, and it does not lie in the domain of
the order `n`, which is the complement of `𝒵''` there. -/
theorem mem_bondsWithin_chainReducedRegion_of_lt (hin : i < n)
    (hb : b ∈ outerSeq[h𝒳, hL, 𝔟].layerBonds i hi)
    (hbO : b ∈ C.bondsWithin i hi (ℓ.chainOuterRegion P 𝒳))
    (hbZ : b ∈ C.bondsMeeting i hi (ℓ.chainReducedRegion P 𝒳)) :
    b ∈ C.bondsWithin i hi (ℓ.chainReducedRegion P 𝒳) ∧ b ∈ ℓ.chainCutTrivialBonds P 𝒳 i hi := by
  obtain ⟨X, hX, hbX, -⟩ := h𝒳.exists_bondCells_subset_treatedBox hin.le hbZ
  have hbX := Scales.mem_bondsWithin.1 hbX
  have hbO := Scales.mem_bondsWithin.1 hbO
  have hlay := (DomainSeq.mem_layerBonds _).1 hb
  have hX' := h𝒳 X hX
  have hend {x : Site C.size} (hx : x ∈ ℓ.treatedBox P X) (hxO : x ∈ ℓ.chainOuterRegion P 𝒳)
      (hxΩ : x ∉ outerSeq[h𝒳, hL, 𝔟].Ω (i + 1)) : x ∈ ℓ.chainReducedRegion P 𝒳 := by
    by_contra hxZ
    have hxu := hX'.treatedBox_subset_unionSites hx
    refine hxΩ (DomainSeq.Ω_anti _ (show i + 1 ≤ n by omega) ?_)
    rw [h𝒳.chainOuterSeq_Ω hL 𝔟.M₁_le 𝔟.eMc_add_two_le (by omega), mem_inter,
      h𝒳.mem_chainCutΩ_iff hL 𝔟.M₁_le 𝔟.eMc_add_two_le
        (.inr fun h ↦ hxZ (h𝒳.chainNbhd_three_subset_chainReducedRegion h)),
      h𝒳.mem_chainOldΩ_iff hX hxu, mem_reducedΩ_iff_of_mem_unionSites hX'.oldOrder_lt hxu]
    exact ⟨fun h ↦ hxZ (mem_chainReducedRegion.2 ⟨X, hX, h⟩), hxO⟩
  refine ⟨Scales.mem_bondsWithin.2 ⟨hend hbX.1 hbO.1 hlay.2.1, hend hbX.2 hbO.2 hlay.2.2⟩, ?_⟩
  exact ((h𝒳.eq_or_mem_chainCutTrivialBonds_of_chainOuterSeq 𝔟 hL hb
    (Scales.mem_bondsWithin.2 hbO) (Scales.mem_bondsMeeting.2 (.inl
      (mem_treatedBoxRegion.2 ⟨X, hX, hbX.1⟩)))).resolve_left hin.ne).2.1

omit [CompactSpace G.carrier] in
/-- **A bond of the layer `n` of the outer part of the cut sequence leaves `𝒵''`** (Core, the proof
of `prop:second-configuration`): one of its ends lies in the domain of the order `n`. -/
theorem notMem_bondsWithin_chainReducedRegion_self {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ outerSeq[h𝒳, hL, 𝔟].layerBonds n ℓ.ord_le) :
    b ∉ C.bondsWithin n ℓ.ord_le (ℓ.chainReducedRegion P 𝒳) := fun h ↦ by
  have hsub := (h𝒳.chainOuterSeq_Ω_subset_chainCutSeq_Ω hL 𝔟.M₁_le 𝔟.eMc_add_two_le n).trans
    (chainCutΩ_subset_chainOldΩ n)
  exact ((DomainSeq.mem_layerBonds _).1 hb).1.elim
    (fun h' ↦ h𝒳.notMem_chainOldΩ_self_of_mem_chainReducedRegion
      (Scales.mem_bondsWithin.1 h).1 (hsub h'))
    fun h' ↦ h𝒳.notMem_chainOldΩ_self_of_mem_chainReducedRegion
      (Scales.mem_bondsWithin.1 h).2 (hsub h')

omit [CompactSpace G.carrier] in
/-- **In `Y₂` the localisation of the new sequence to `Y₃` does not change the domains** (Core, the
proof of `prop:second-configuration`: "So on `Y₂^∼` the sequence localised to `Y₃` is the new
sequence"), and neither does it at the sites within `2a_n` of `Y₂`, for `Y₂^∼ ⊂ Y₃`. -/
theorem mem_newSeqOn_Ω_iff {Y₂ Y₃ : Finset (Site C.size)}
    (hY : (C.pi n ℓ.ord_le).enlargeSites 1 Y₂ ⊆ Y₃) {x y : Site C.size} (hy : y ∈ Y₂)
    (hxy : Blocks.dinf x y ≤ 2 * C.L ^ n) {j : ℕ} :
    x ∈ (h𝒳.newSeqOn 𝔟 hL Y₃).Ω j ↔ x ∈ (h𝒳.chainNewSeq hL).Ω j := by
  rcases le_or_gt j n with hj | hj
  · rw [newSeqOn, DomainSeq.localisedSeq_Ω_of_le hj, mem_inter]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, CubeSystem.mem_minimalDomain_of_enlargeSites_subset (by omega)
      𝔟.M₁_le 𝔟.eMc_add_two_le hY hy hxy hj⟩⟩
  · rw [newSeqOn, DomainSeq.localisedSeq_Ω_of_lt hj, subset_empty.1
      (((h𝒳.chainNewSeq hL).Ω_anti (Nat.succ_le_of_lt hj)).trans_eq chainNewSeq_Ω_succ)]

/-- **The bonds of the second link which are bonds of the first one** (Core, the proof of
`prop:second-configuration`): a bond in `Y₂ ∩ 𝒴` of a layer `i` of the outer part of the cut
sequence, with no end in `𝒵''` if `i < n`, is a bond of the same layer of the new sequence localised
to `Y₃`, for `Y_2^∼ ⊂ Y₃`. -/
theorem mem_layerBonds_newSeqOn_of_chainOuterSeq {Y₂ Y₃ : Finset (Site C.size)}
    (hY : (C.pi n ℓ.ord_le).enlargeSites 1 Y₂ ⊆ Y₃)
    (hb : b ∈ outerSeq[h𝒳, hL, 𝔟].layerBonds i hi)
    (hbO : b ∈ C.bondsWithin i hi (ℓ.chainOuterRegion P 𝒳)) (hbY : b ∈ C.bondsWithin i hi Y₂)
    (hbZ : i = n ∨ b ∉ C.bondsMeeting i hi (ℓ.chainReducedRegion P 𝒳)) :
    b ∈ (h𝒳.newSeqOn 𝔟 hL Y₃).layerBonds i hi := by
  have hΩ : (h𝒳.chainNewSeq hL).Ω (n + 1) = ∅ := chainNewSeq_Ω_succ
  have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (chainOuterSeq_Ω_succ _ _) hb
  -- it is a bond of the same layer of the new sequence
  have hnew : b ∈ (h𝒳.chainNewSeq hL).layerBonds i hi := by
    by_cases hbΛ : b ∈ C.bondsMeeting i hi (ℓ.treatedBoxRegion P 𝒳)
    · obtain rfl : i = n := by
        refine hbZ.elim id fun hbZ ↦ ?_
        rcases h𝒳.eq_or_mem_chainCutTrivialBonds_of_chainOuterSeq 𝔟 hL hb hbO hbΛ with h | h
        exacts [h, absurd (mem_chainCutTrivialBonds.1 h.2.1).2.1 hbZ]
      refine (DomainSeq.mem_layerBonds _).2 ⟨(Scales.mem_bondsMeeting.1 hbΛ).imp
        (fun h ↦ h𝒳.treatedBoxRegion_subset_chainNewSeq_Ω hL h)
          fun h ↦ h𝒳.treatedBoxRegion_subset_chainNewSeq_Ω hL h, ?_, ?_⟩ <;> simp [hΩ]
    · exact h𝒳.mem_layerBonds_chainNewSeq_of_chainOuterSeq hL 𝔟.M₁_le 𝔟.eMc_add_two_le hb hbΛ
  refine (DomainSeq.mem_layerBonds_congr fun j x _ hx ↦ ?_).1 hnew
  have hxY : x ∈ Y₂ := by
    have := Scales.mem_bondsWithin.1 hbY
    rcases hx with rfl | rfl
    exacts [this.1, this.2]
  exact (mem_newSeqOn_Ω_iff hY hxY (by simp)).symm

/-! ### The bonds next to the surface and the boundary bonds -/

omit [CompactSpace G.carrier] in
/-- **The blocks of a bond of a layer `i ≤ h` with both ends within `(4M_c + 1)a_h` of `𝒲₂` lie
within `6M_c a_h` of `𝒲₂`** (Core, the proof of `prop:second-configuration`), where the cut-off
`θ_∂` is one. -/
theorem _root_.CoreLean.WilsonLoop.CubeSystem.bondCells_subset_siteNbhd_six (hL : 28 ≤ C.L)
    {eMc h : ℕ} (he : 1 ≤ eMc) (hih : i ≤ h) {W : Finset (Site C.size)}
    (hb : b ∈ C.bondsWithin i hi (siteNbhd W ((4 * C.L ^ eMc + 1) * C.L ^ h))) :
    C.bondCells hi b ⊆ siteNbhd W (6 * C.L ^ eMc * C.L ^ h) := fun x hx ↦ by
  obtain ⟨w, hw, hyw⟩ := mem_siteNbhd.1 (Scales.mem_bondsWithin.1 hb).1
  have h₁ := (C.dinf_centre_le_of_mem_bondCells hx (.inl rfl)).trans (by omega : _ ≤ 2 * C.L ^ i)
  have h₂ : C.L ^ i ≤ C.L ^ h := Nat.pow_le_pow_right C.L_pos hih
  have h₃ : 28 * C.L ^ h ≤ C.L ^ eMc * C.L ^ h :=
    Nat.mul_le_mul_right _ (hL.trans (Nat.le_self_pow (by omega) _))
  refine mem_siteNbhd.2 ⟨w, hw, (Blocks.dinf_triangle x _ w).trans ((add_le_add h₁ hyw).trans ?_)⟩
  rw [add_mul, one_mul, mul_assoc, mul_assoc]
  omega

variable {Y : Finset (C.pi n ℓ.ord_le).Idx}

omit [CompactSpace G.carrier] in
/-- **The boxes in the domain are far from its complement** (Core, the proof of
`prop:second-configuration`: "The boxes lie at a distance of at least `6Ma_n` from the complement of
`Y₂`"). -/
theorem notMem_siteNbhd_compl_of_dinf_le (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
    (𝔟 : BoundaryParams C G) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    {x z : Site C.size} (hx : x ∈ ℓ.treatedBoxRegion P 𝒳)
    (hxY : x ∈ (C.pi n ℓ.ord_le).unionSites Y) (hxz : Blocks.dinf x z ≤ 2 * C.L ^ n) :
    z ∉ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y)ᶜ (6 * C.L ^ 𝔟.eMc * C.L ^ n) := fun hz ↦ by
  obtain ⟨X, hX, hxX⟩ := mem_treatedBoxRegion.1 hx
  have hxu := (h𝒳 X hX).treatedBox_subset_unionSites hxX
  have hXY := unionSites_mono (g := C.pi n ℓ.ord_le)
    (hY.subset_of_mem_unionSites hX hxu hxY)
  obtain ⟨y, hy, hzy⟩ := mem_siteNbhd.1 hz
  have h₁ := (h𝒳 X hX).distGE_treatedBox_compl_inter_Z x hxX y
    (mem_compl.2 fun h ↦ mem_compl.1 hy (hXY (mem_inter.1 h).2))
  have h₂ := 𝔟.sq_mul_le_pi_side hL ℓ.ord_le
  rw [CubeSystem.pi_side, mul_assoc] at h₂
  have h₃ := (Blocks.dinf_triangle x z y).trans (add_le_add hxz hzy)
  have h₄ : C.L ^ n ≤ C.L ^ 𝔟.eMc * C.L ^ n := Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
  have h₅ : 0 < C.L ^ n := pow_pos C.L_pos _
  rw [mul_assoc] at h₃
  change 6 * (C.M * C.L ^ n) ≤ _ at h₁
  omega

omit [CompactSpace G.carrier] in
/-- The boxes in the domain are far from the sites `S_∂` of its boundary. -/
theorem notMem_boundarySites_of_dinf_le (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    {x z : Site C.size} (hx : x ∈ ℓ.treatedBoxRegion P 𝒳)
    (hxY : x ∈ (C.pi n ℓ.ord_le).unionSites Y) (hxz : Blocks.dinf x z ≤ 2 * C.L ^ n) :
    z ∉ (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).boundarySites n
      ((C.pi n ℓ.ord_le).unionSites Y) := fun hz ↦
  h𝒳.notMem_siteNbhd_compl_of_dinf_le hL 𝔟 hY hx hxY hxz (mem_inter.1 hz).2

omit [CompactSpace G.carrier] in
/-- **The boundary bonds of the second link have no end in a box** (Core, the proof of
`prop:second-configuration`, "Outer bonds": "No box is near"). -/
theorem notMem_bondsMeeting_treatedBoxRegion_of_mem_boundaryBonds
    (hY : Cubes.IsUnionOfComponents 𝒳 Y) (hin : i ≤ n)
    (hb : b ∈ (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).boundaryBonds n
      ((C.pi n ℓ.ord_le).unionSites Y) i hi)
    (hbY : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites Y)) :
    b ∉ C.bondsMeeting i hi (ℓ.treatedBoxRegion P 𝒳) := fun h ↦ by
  have hbY := Scales.mem_bondsWithin.1 hbY
  have hle := Nat.pow_le_pow_right C.L_pos hin
  have hd {y y' : Site (C.cellNum i)} (hy : y = b.2 ∨ y = b.2 + unit _ b.1)
      (hy' : y' = b.2 ∨ y' = b.2 + unit _ b.1) :
      Blocks.dinf ((C.cells i hi).centre y) ((C.cells i hi).centre y') ≤ 2 * C.L ^ n := by
    refine ((C.dinf_centre_le_of_mem_bondCells (hi := hi) (b := b) ?_ hy').trans
      (by omega : _ ≤ 2 * C.L ^ i)).trans (by omega)
    rcases hy with rfl | rfl
    exacts [C.centre_mem_bondCells_left hi b, C.centre_mem_bondCells_right hi b]
  rcases Scales.mem_bondsMeeting.1 h with hx | hx <;>
    rcases Scales.mem_bondsMeeting.1 (mem_inter.1 hb).2 with hz | hz
  exacts [notMem_boundarySites_of_dinf_le hY hx hbY.1 (hd (.inl rfl) (.inl rfl)) hz,
    notMem_boundarySites_of_dinf_le hY hx hbY.1 (hd (.inl rfl) (.inr rfl)) hz,
    notMem_boundarySites_of_dinf_le hY hx hbY.2 (hd (.inr rfl) (.inl rfl)) hz,
    notMem_boundarySites_of_dinf_le hY hx hbY.2 (hd (.inr rfl) (.inr rfl)) hz]

omit [CompactSpace G.carrier] in
/-- **A bond of the second link with an end in `𝒵''` is a bond of the outer part of the cut
sequence** (Core, the proof of `prop:second-configuration`): it has an end in a box, and no box is
near a boundary bond. -/
theorem mem_layerBonds_chainOuterSeq_of_mem_bondsMeeting (h1 : 1 ≤ P.oldOrder n)
    (hn : P.oldOrder n < n) (hYc : Y.Nonempty) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    (hin : i ≤ n) (hb : b ∈ (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).layerBonds i hi)
    (hbY : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites Y))
    (hbZ : b ∈ C.bondsMeeting i hi (ℓ.chainReducedRegion P 𝒳)) :
    b ∈ outerSeq[h𝒳, hL, 𝔟].layerBonds i hi := by
  by_contra h
  obtain ⟨X, hX, hbX, -⟩ := h𝒳.exists_bondCells_subset_treatedBox hin hbZ
  exact notMem_bondsMeeting_treatedBoxRegion_of_mem_boundaryBonds hY hin
    ((mem_boundaryBonds_secondSetting h1 hn hYc hY hb hbY).2 h) hbY (Scales.mem_bondsMeeting.2
      (.inl (mem_treatedBoxRegion.2 ⟨X, hX, (Scales.mem_bondsWithin.1 hbX).1⟩)))

omit [CompactSpace G.carrier] in
/-- **The blocks of a boundary bond of the second link are beyond `4M_c a_h` of `𝒲₂`** (Core, the
proof of `prop:second-configuration`, "Outer bonds"): they are near the boundary of `Y₂`, and a
component of `𝒲₂` is at a distance of at least `Ma_n` from it. -/
theorem notMem_siteNbhd_of_mem_boundaryBonds (hY : Cubes.IsUnionOfComponents 𝒳 Y) (hin : i ≤ n)
    (hb : b ∈ (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).boundaryBonds n
      ((C.pi n ℓ.ord_le).unionSites Y) i hi)
    (hbY : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites Y)) {x : Site C.size}
    (hx : x ∈ C.bondCells hi b) :
    x ∉ siteNbhd (ℓ.chainNbhd P 𝒳 2) (4 * (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)) := fun hx' ↦ by
  obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hx'
  obtain ⟨X, hX, hwX⟩ := mem_chainNbhd.1 hw
  have hbY := Scales.mem_bondsWithin.1 hbY
  obtain ⟨y, hy, hyS⟩ : ∃ y, (y = b.2 ∨ y = b.2 + unit _ b.1) ∧ (C.cells i hi).centre y ∈
      (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).boundarySites n
        ((C.pi n ℓ.ord_le).unionSites Y) :=
    (Scales.mem_bondsMeeting.1 (mem_inter.1 hb).2).elim (fun h ↦ ⟨_, .inl rfl, h⟩)
      fun h ↦ ⟨_, .inr rfl, h⟩
  have hyY : (C.cells i hi).centre y ∈ (C.pi n ℓ.ord_le).unionSites Y := by
    rcases hy with rfl | rfl
    exacts [hbY.1, hbY.2]
  obtain ⟨z, hz, hyz⟩ := mem_siteNbhd.1 (mem_inter.1 hyS).2
  have h₁ := (C.dinf_centre_le_of_mem_bondCells hx hy).trans (by omega : _ ≤ 2 * C.L ^ i)
  have h₂ := Blocks.dinf_triangle w x ((C.cells i hi).centre y)
  rw [Blocks.dinf_comm w x] at h₂
  have h₃ := Blocks.dinf_triangle w ((C.cells i hi).centre y) z
  have hM := 𝔟.sq_mul_le_pi_side hL ℓ.ord_le
  rw [mul_assoc] at hM
  have hL₀ := C.L_pos
  have h₄ : C.L ^ i ≤ C.L ^ n := Nat.pow_le_pow_right hL₀ hin
  have h₅ : C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n ≤ C.L ^ 𝔟.eMc * C.L ^ n :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL₀ (P.oldOrder_le n))
  have h₆ : C.L ^ n ≤ C.L ^ 𝔟.eMc * C.L ^ n := Nat.le_mul_of_pos_left _ (pow_pos hL₀ _)
  have h₇ : 0 < C.L ^ n := pow_pos hL₀ _
  rw [mul_assoc] at hyz
  change Blocks.dinf _ z ≤ 6 * (C.L ^ 𝔟.eMc * C.L ^ n) at hyz
  rcases h𝒳.subset_and_distGE_or_distGE hY hX (by norm_num : 2 ≤ 10) subset_rfl with h | h
  · have := h.2 w hwX z hz
    omega
  · have := h w hwX _ hyY
    omega

omit [CompactSpace G.carrier] in
/-- **The outer part of the cut sequence and the old sequence have the same layers on the blocks of
the boundary bonds of the second link** (Core, the proof of `prop:second-configuration`, "Outer
bonds"). -/
theorem sc_chainOuterSeq_eq_of_mem_boundaryBonds (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    (hin : i ≤ n) (hb : b ∈ (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).boundaryBonds n
      ((C.pi n ℓ.ord_le).unionSites Y) i hi)
    (hbY : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites Y)) {x : Site C.size}
    (hx : x ∈ C.bondCells hi b) :
    outerSeq[h𝒳, hL, 𝔟].toDomSeq.sc x = (h𝒳.chainOldSeq hL).toDomSeq.sc x :=
  RetainedSmallField.sc_eq_of_iff outerSeq[h𝒳, hL, 𝔟].toDomSeq
      (h𝒳.chainOldSeq hL).toDomSeq rfl x fun j ↦
    h𝒳.mem_chainOuterSeq_Ω_iff_of_notMem_siteNbhd hL 𝔟.M₁_le 𝔟.eMc_add_two_le
      (notMem_siteNbhd_of_mem_boundaryBonds hY hin hb hbY hx) j

end Label.AreSmallOld

end CoreLean.WilsonLoop
