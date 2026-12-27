module

public import CoreLean.WilsonLoop.Core.ChainDomains
public import CoreLean.WilsonLoop.Core.ChainMinimiserSetting
public import CoreLean.WilsonLoop.Core.StageCovariance
public import CoreLean.WilsonLoop.Core.BoxTests
public import CoreLean.WilsonLoop.Core.LabelBackgroundLocality
public import CoreLean.WilsonLoop.Core.MinimalSequenceCollar

/-!
# The bonds of the third link of the chain

The third configuration of the chain at a pair (`def:chain-pair`(v) of the Core, `Continuum Limit
Drafts/BALABAN_CORE.tex`) is formed with the sequence of the label localised to a domain `Y₁`.  Its
data are the data `𝖵^{(0)}` of the label on the inner bonds, those of the layers of the label, and
the averages of a gauged move of `U_{1,2}` on the outer bonds.  This file proves the geometry of
the two kinds of bonds which `prop:chain-real` uses.  `Y₁` contains the treated components which it
meets, as in `def:chain-pair`.

## Main statements

* In `CoreLean.WilsonLoop.Label`, `bondCells_subset_supportPlus_of_mem_layerBonds_labelSeqOn` and
  `AreSmallOld.bondCells_subset_compl_chainNbhd_of_mem_layerBonds_labelSeqOn`:
  the blocks of an outer bond of `Y₁` lie in `W⁺`, and outside `𝒲₃` if they lie in `Y₁`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.isBlockUnion_chainNbhd`: the sets `𝒲_q`, `q ≤ 8`, are
  unions of blocks of the label, on which a gauged move of the label is local.
* `CoreLean.WilsonLoop.Label.IsSmallOld.mem_Ω_of_notMem_bondsWithin_componentInterior`: an end in a
  component of a bond which is not one of `X^{∼-1}` lies in `Ω_n`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.mem_layerBonds_chainOldSeq_of_mem_Ω`,
  `.mem_layerBonds_chainNewSeq_of_mem_Ω`, `.notMem_bondsMeeting_treatedBoxRegion_of_mem_Ω`: a bond
  of a layer of the label whose ends in the components lie in `Ω_n` is one of the same layer of the
  old and of the new sequence, with no end in `Λ_𝒳`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.mem_componentInterior_of_dinf_lt`: the sites nearer than
  `M a_n` to a site of a component `X` off `Ω_n` lie in `X^{∼-1}`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.mem_layerBonds_of_notMem_componentInterior`: the inner
  bonds of `Y₁` in no `X^{∼-1}` are bonds of the old and of the new sequence off `Λ_𝒳`, in `W⁺`.

## References

* Core, `prop:chain-real`, `def:chain-pair`(i), (v), `def:label-data`, `def:chain-sequences`,
  `def:treated-components`(iii), `def:localised-sequence`, `prop:chain-domains`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

namespace Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N}
  {P : OperationParams} {𝔟 : BoundaryParams C G} {Y₁ : Finset (Site C.size)}

/-- **The blocks of an outer bond of the third link miss `W_h^{∼3}`** (Core, the proof of
`prop:chain-real`: "the outer bonds of `Y₁`, which do not meet `𝒲₂`"), for a component `X ⊆ Y₁`.
Let a block of a bond of the layer `i` of the sequence of the label localised to `Y₁`, which is not
one of the label, meet `W_h^{∼3}`.  The bond has an end in `Ω_{i+1}` which is not in `Ω_{i+1}(Y₁)`.
If `i ≤ h`, this end lies in `W_h^{∼4}`, which is in `Ω_{i+1}(Y₁)`, as `W_h^{∼5} ⊆ X ⊆ Y₁`.  If `i
> h`, the block lies in `Ω_i ⊆ Ω_{h+1}`, which `W_h^{∼3} ⊆ X \ Ω_{h+1}` does not meet. -/
theorem IsSmallOld.notMem_oldNbhd_three_of_mem_bondCells {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (hXY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) {i : ℕ}
    {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (ℓ.labelSeqOn 𝔟 Y₁).layerBonds i hi) (hbℓ : b ∉ ℓ.toDomainSeq.layerBonds i hi)
    {z : Site C.size} (hz : z ∈ C.bondCells hi b) : z ∉ ℓ.oldNbhd X (P.oldOrder n) 3 := by
  intro hzW
  obtain ⟨hin, y, hy, hyΩ, hymin⟩ :=
    DomainSeq.exists_end_mem_Ω_succ_of_notMem_layerBonds (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) hb hbℓ
  have hdist := C.dinf_centre_le_of_mem_bondCells hz hy
  have hh := hX.oldOrder_lt
  have hLi := pow_pos C.L_pos i
  rcases le_or_gt i (P.oldOrder n) with hih | hih
  · refine hymin (oldNbhd_subset_minimalDomain_of_subset hL 𝔟.M₁_le 𝔟.eMc_add_two_le hh hih
      ((hX.oldNbhd_subset_unionSites le_rfl hh (k := 5) (by norm_num)).trans hXY) ?_)
    by_contra hy4
    have key := distGE_oldNbhd (ℓ := ℓ) (X := X) hh 3 1 z hzW _ (mem_compl.2 hy4)
    have h1 : 2 * C.L ^ i ≤ 1 * (C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1)) := by
      rw [one_mul, pow_succ', ← mul_assoc]
      refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right C.L_pos hih)
      exact (by omega : 2 ≤ C.L).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos C.L_pos _)
        (pow_pos C.L_pos _)))
    omega
  · have hzi : z ∈ ℓ.Ω i := by
      by_contra hzi
      have hsep := ℓ.toDomainSeq.sep i (by omega) (by have := ℓ.ord_le; omega) z
        (mem_compl.2 hzi) _ hyΩ
      have h1 : 2 * C.L ^ i ≤ 27 * C.L ^ C.eM * C.L ^ i := Nat.mul_le_mul_right _
        (by have := pow_pos C.L_pos C.eM; omega)
      omega
    have h8 := oldNbhd_mono (by norm_num : 3 ≤ 8) hzW
    rw [← hX.sdiff_Ω _ le_rfl hh] at h8
    exact (mem_sdiff.1 h8).2 (ℓ.toDomainSeq.Ω_anti (Nat.succ_le_of_lt hih) hzi)

/-- **The points within `M a_n` of `X \ Ω_n` lie in `X^{∼-1}`** (Core, `def:label-data`,
`def:successive-sequences`): `X \ Ω_n = W_{n-1}^{∼8}`, and two layers of cubes of `𝗋_n` separate it
from the complement of `X = W_{n-1}^{∼10}`. -/
theorem IsSmallOld.mem_componentInterior_of_dinf_lt {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P X) {x y : Site C.size} (hy : y ∈ (C.pi n ℓ.ord_le).unionSites X)
    (hyΩ : y ∉ ℓ.Ω n) (hxy : Blocks.dinf y x < C.M * C.L ^ n) : x ∈ ℓ.componentInterior X := by
  have hh := hX.oldOrder_lt
  have hy8 : y ∈ ℓ.oldNbhd X (n - 1) 8 := by
    rw [← hX.unionSites_sdiff_Ω_eq_oldNbhd]
    exact mem_sdiff.2 ⟨hy, hyΩ⟩
  have key := distGE_oldNbhd (ℓ := ℓ) (X := X) (show n - 1 < n by omega) 8 2
  rw [← hX.unionSites_eq_oldNbhd, show n - 1 + 1 = n by omega] at key
  have hside : (C.pi n ℓ.ord_le).side = C.M * C.L ^ n := C.pi_side ℓ.ord_le
  have hMR : C.M * C.L ^ n ≤ C.M * C.R n * C.L ^ n :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))
  have hd : DistGE ((C.pi n ℓ.ord_le).side + 1) ((C.pi n ℓ.ord_le).unionSites X)ᶜ {x} := by
    intro w hw x' hx'
    rw [mem_singleton.1 hx', hside]
    have h1 := key _ hy8 w hw
    have h2 := Blocks.dinf_triangle y x w
    rw [Blocks.dinf_comm x w] at h2
    omega
  have h := hd.compl_unionSites_shrink_inner (CubeGrid.isUnion_unionSites X)
  rw [CubeGrid.inner_unionSites] at h
  by_contra hx'
  have := h x (mem_compl.2 hx') x (mem_singleton_self x)
  simp at this

/-- **An end in a treated component of a bond with an end off `X^{∼-1}` lies in `Ω_n`** (Core,
`def:label-data`, `def:chain-pair`(i)): `X \ Ω_n = W_{n-1}^{∼8}`, and two layers of cubes of `𝗋_n`
separate it from the complement of `X = W_{n-1}^{∼10}`. -/
theorem IsSmallOld.mem_Ω_of_notMem_bondsWithin_componentInterior
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) {i : ℕ} {hi : i ≤ C.k} (hin : i ≤ n)
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∉ C.bondsWithin i hi (ℓ.componentInterior X))
    {y : Site (C.cellNum i)} (hy : y = b.2 ∨ y = b.2 + unit _ b.1)
    (hyX : (C.cells i hi).centre y ∈ (C.pi n ℓ.ord_le).unionSites X) :
    (C.cells i hi).centre y ∈ ℓ.Ω n := by
  by_contra hyΩ
  have hML : C.L ^ n < C.M * C.L ^ n := by
    have h1 := pow_pos C.L_pos n
    have h2 : 2 * C.L ^ n ≤ C.M * C.L ^ n := Nat.mul_le_mul_right _
      ((show 2 ≤ C.L by have := C.three_le_L; omega).trans
        (Nat.le_self_pow (by have := C.eM₂_add_two_le; omega) _))
    omega
  have hsi : (C.cells i hi).side ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos hin
  -- the points within `a_n` of `y` lie in `X^{∼-1}`
  have hmem (x) (hx : Blocks.dinf ((C.cells i hi).centre y) x ≤ C.L ^ n) :
      x ∈ ℓ.componentInterior X := hX.mem_componentInterior_of_dinf_lt hyX hyΩ (hx.trans_lt hML)
  have h0 : ∀ z : Site C.size, Blocks.dinf z z ≤ C.L ^ n := fun z ↦ by simp
  have hd : Blocks.dinf ((C.cells i hi).centre b.2) ((C.cells i hi).centre (b.2 + unit _ b.1)) ≤
      C.L ^ n := ((C.cells i hi).dinf_centre_add_unit_le b.2 b.1).trans hsi
  refine hb (Scales.mem_bondsWithin.2 ?_)
  rcases hy with rfl | rfl
  · exact ⟨hmem _ (h0 _), hmem _ hd⟩
  · exact ⟨hmem _ ((Blocks.dinf_comm _ _).trans_le hd), hmem _ (h0 _)⟩

/-- **The blocks of an outer bond of the third link lie in `W⁺`** (Core, `def:chain-pair`(v), the
proof of `prop:chain-real`): the bond has an end in `Ω_{i+1}`, and `W⁺` contains a collar of it. -/
theorem bondCells_subset_supportPlus_of_mem_layerBonds_labelSeqOn {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (ℓ.labelSeqOn 𝔟 Y₁).layerBonds i hi)
    (hbℓ : b ∉ ℓ.toDomainSeq.layerBonds i hi) : C.bondCells hi b ⊆ ℓ.supportPlus := by
  obtain ⟨-, y, hy, hyΩ, -⟩ := DomainSeq.exists_end_mem_Ω_succ_of_notMem_layerBonds
    (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) hb hbℓ
  refine ℓ.hasCollar_supportPlus.bondCells_subset C.two_mul_L_le_mul_pow_eM hi
    (Nat.succ_pos i) (Nat.le_succ i) (Scales.mem_bondsMeeting.2 ?_)
  rcases hy with rfl | rfl
  exacts [Or.inl hyΩ, Or.inr hyΩ]

namespace AreSmallOld

variable {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳)
include h𝒳

/-- **`Λ_𝒳 ∩ X = Λ_X`** (Core, `eq:chain-regions`): the boxes of the other components lie in these,
which are disjoint from `X`. -/
theorem treatedBoxRegion_inter_unionSites {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) :
    ℓ.treatedBoxRegion P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X = ℓ.treatedBox P X := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ mem_inter.2 ⟨mem_treatedBoxRegion.2 ⟨X, hX, hx⟩,
    (h𝒳 X hX).treatedBox_subset_unionSites hx⟩⟩
  obtain ⟨h, hxX⟩ := mem_inter.1 hx
  obtain ⟨X', hX', hxX'⟩ := mem_treatedBoxRegion.1 h
  by_cases hXX : X' = X
  · exact hXX ▸ hxX'
  · exact (disjoint_left.1 ((h𝒳 X' hX').disjoint_unionSites (h𝒳 X hX) hXX)
      ((h𝒳 X' hX').treatedBox_subset_unionSites hxX') hxX).elim

/-- **An outer bond of a component has no end in `Λ_𝒳`** (Core, `def:box-pair`): it has none in
`Λ_X`, which is the part of `Λ_𝒳` in `X`. -/
theorem notMem_bondsMeeting_treatedBoxRegion {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
    {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P X)) :
    b ∉ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P 𝒳) := by
  intro h
  obtain ⟨h₀, h₁⟩ := Scales.mem_bondsWithin.1 (Scales.mem_outerBonds.1 hb).1
  refine disjoint_left.1 (Scales.disjoint_outerBonds_bondsMeeting _ _) hb
    (Scales.mem_bondsMeeting.2 ?_)
  rw [← h𝒳.treatedBoxRegion_inter_unionSites hX]
  exact (Scales.mem_bondsMeeting.1 h).imp (mem_inter.2 ⟨·, h₀⟩) (mem_inter.2 ⟨·, h₁⟩)

/-! ### The bonds of the label off the boxes

A bond of a layer of the label whose ends in the treated components lie in `Ω_n` is a bond of the
same layer of the old and of the new sequence, and has no end in `Λ_𝒳`. -/

section Ends

variable {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}

/-- **The layers of the label and of the old sequence agree off the boxes** (Core,
`def:chain-sequences`(i), `def:chain-pair`(i)). -/
theorem mem_layerBonds_chainOldSeq_of_mem_Ω (hL : 28 ≤ C.L)
    (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi)
    (hΩ : ∀ y, (y = b.2 ∨ y = b.2 + unit _ b.1) →
      (C.cells i hi).centre y ∈ ℓ.treatedRegion 𝒳 → (C.cells i hi).centre y ∈ ℓ.Ω n) :
    b ∈ (h𝒳.chainOldSeq hL).layerBonds i hi := by
  refine h𝒳.mem_layerBonds_chainOldSeq_of_label hL hb fun X hX h ↦ ?_
  -- an end in `D_i` lies in a component, hence in `Ω_n`, but not in `Ω_{i+1}`
  have key : ∀ y, (y = b.2 ∨ y = b.2 + unit _ b.1) →
      (C.cells i hi).centre y ∉ ℓ.stageDomain P X i := by
    intro y hy hyD
    obtain ⟨hyX, hy'⟩ := mem_inter.1 hyD
    obtain ⟨hyr, hyi⟩ := mem_sdiff.1 hy'
    rcases Nat.lt_or_ge i n with hin | hin
    · exact hyi (ℓ.toDomainSeq.Ω_anti hin (hΩ y hy (mem_treatedRegion.2 ⟨X, hX, hyX⟩)))
    · rw [reducedΩ_of_gt (Nat.lt_succ_of_le hin)] at hyr
      exact notMem_empty _ hyr
  exact (Scales.mem_bondsMeeting.1 h).elim (key _ (Or.inl rfl)) (key _ (Or.inr rfl))

/-- **The layers of the label and of the new sequence agree off the boxes** (Core,
`def:chain-sequences`(i), `def:chain-pair`(i)). -/
theorem mem_layerBonds_chainNewSeq_of_mem_Ω (hL : 28 ≤ C.L)
    (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi)
    (hΩ : ∀ y, (y = b.2 ∨ y = b.2 + unit _ b.1) →
      (C.cells i hi).centre y ∈ ℓ.treatedRegion 𝒳 → (C.cells i hi).centre y ∈ ℓ.Ω n) :
    b ∈ (h𝒳.chainNewSeq hL).layerBonds i hi := by
  rw [DomainSeq.mem_layerBonds] at hb ⊢
  rw [chainNewSeq_Ω]
  have key : ∀ y, (y = b.2 ∨ y = b.2 + unit _ b.1) →
      (C.cells i hi).centre y ∉ ℓ.Ω (i + 1) →
        (C.cells i hi).centre y ∉ ℓ.chainNewΩ P 𝒳 (i + 1) := by
    intro y hy hyi
    rw [chainNewΩ]
    split_ifs with hin
    · have hyZ : (C.cells i hi).centre y ∉ ℓ.treatedRegion 𝒳 := fun h ↦
        hyi (ℓ.toDomainSeq.Ω_anti hin (hΩ y hy h))
      rw [mem_union, mem_chainOldΩ_of_notMem_treatedRegion hyZ]
      exact not_or.2 ⟨hyi, hyZ⟩
    · exact notMem_empty _
  have hsub := (h𝒳.Ω_subset_chainOldΩ i).trans (chainOldΩ_subset_chainNewΩ (P := P) (𝒳 := 𝒳) i)
  exact ⟨hb.1.imp (hsub ·) (hsub ·), key _ (Or.inl rfl) hb.2.1, key _ (Or.inr rfl) hb.2.2⟩

/-- **A bond whose ends in the treated components lie in `Ω_n` has no end in `Λ_𝒳`** (Core,
`def:chain-pair`(i)): `Λ_X ⊆ W_{n-1}^{∼8} = X \ Ω_n`. -/
theorem notMem_bondsMeeting_treatedBoxRegion_of_mem_Ω
    (hΩ : ∀ y, (y = b.2 ∨ y = b.2 + unit _ b.1) →
      (C.cells i hi).centre y ∈ ℓ.treatedRegion 𝒳 → (C.cells i hi).centre y ∈ ℓ.Ω n) :
    b ∉ C.bondsMeeting i hi (ℓ.treatedBoxRegion P 𝒳) := by
  have key : ∀ y, (y = b.2 ∨ y = b.2 + unit _ b.1) →
      (C.cells i hi).centre y ∉ ℓ.treatedBoxRegion P 𝒳 := by
    intro y hy hyΛ
    obtain ⟨X, hX, hyX⟩ := mem_treatedBoxRegion.1 hyΛ
    have h8 := oldNbhd_mono (Nat.zero_le 8) ((h𝒳 X hX).treatedBox_subset_oldNbhd hyX)
    rw [← (h𝒳 X hX).unionSites_sdiff_Ω_eq_oldNbhd] at h8
    exact (mem_sdiff.1 h8).2 (hΩ y hy (h𝒳.treatedBoxRegion_subset_treatedRegion hyΛ))
  exact fun h ↦ (Scales.mem_bondsMeeting.1 h).elim (key _ (Or.inl rfl)) (key _ (Or.inr rfl))

/-- **Off the components the label, the old and the new sequence have the same layers** (Core, the
proof of `prop:chain-real`), at the bonds in `Y₁ ∩ (W⁺ ∪ 𝒵)`, for a set `Y₁` which contains the
treated components which it meets: the ends in the components lie in `Ω_n`
(`IsSmallOld.mem_Ω_of_notMem_bondsWithin_componentInterior`), so that the bond lies in `W⁺` and has
no end in `Λ_𝒳`. -/
theorem mem_layerBonds_of_notMem_componentInterior (hL : 28 ≤ C.L)
    (hY : ∀ X ∈ 𝒳, ((C.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty →
      (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁)
    (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi)
    (hbY : b ∈ C.bondsWithin i hi (Y₁ ∩ ℓ.chainNewSupport 𝒳))
    (h : ∀ X ∈ ℓ.componentsIn 𝒳 Y₁, b ∉ C.bondsWithin i hi (ℓ.componentInterior X)) :
    b ∈ (h𝒳.chainOldSeq hL).layerBonds i hi ∧ b ∈ (h𝒳.chainNewSeq hL).layerBonds i hi ∧
      b ∉ C.bondsMeeting i hi (ℓ.treatedBoxRegion P 𝒳) ∧ b ∈ C.bondsWithin i hi ℓ.supportPlus := by
  have hbY' := Scales.mem_bondsWithin.1 hbY
  have hends : ∀ y, (y = b.2 ∨ y = b.2 + unit _ b.1) →
      (C.cells i hi).centre y ∈ Y₁ ∩ ℓ.chainNewSupport 𝒳 := by
    rintro y (rfl | rfl)
    exacts [hbY'.1, hbY'.2]
  have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (D := ℓ.toDomainSeq)
    (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) hb
  -- the ends in the components lie in `Ω_n`
  have hΩ : ∀ y, (y = b.2 ∨ y = b.2 + unit _ b.1) →
      (C.cells i hi).centre y ∈ ℓ.treatedRegion 𝒳 → (C.cells i hi).centre y ∈ ℓ.Ω n := by
    intro y hy hyZ
    obtain ⟨X, hX, hyX⟩ := mem_treatedRegion.1 hyZ
    exact (h𝒳 X hX).mem_Ω_of_notMem_bondsWithin_componentInterior hin
      (h X (mem_componentsIn.2 ⟨hX, hY X hX ⟨_, mem_inter.2 ⟨hyX, (mem_inter.1 (hends y hy)).1⟩⟩⟩))
      hy hyX
  have hplus : ∀ y, (y = b.2 ∨ y = b.2 + unit _ b.1) →
      (C.cells i hi).centre y ∈ ℓ.supportPlus := by
    intro y hy
    rcases mem_union.1 (mem_inter.1 (hends y hy)).2 with h | h
    · exact h
    · have h1 : 1 ≤ n := by
        obtain ⟨X, hX, -⟩ := mem_treatedRegion.1 h
        exact (Nat.zero_le _).trans_lt (h𝒳 X hX).oldOrder_lt
      exact ℓ.hasCollar_supportPlus.Ω_one_subset (ℓ.toDomainSeq.Ω_anti h1 (hΩ y hy h))
  exact ⟨h𝒳.mem_layerBonds_chainOldSeq_of_mem_Ω hL hb hΩ,
    h𝒳.mem_layerBonds_chainNewSeq_of_mem_Ω hL hb hΩ,
    h𝒳.notMem_bondsMeeting_treatedBoxRegion_of_mem_Ω hΩ,
    Scales.mem_bondsWithin.2 ⟨hplus _ (Or.inl rfl), hplus _ (Or.inr rfl)⟩⟩

end Ends

/-- **The set `𝒲_q`, `q ≤ 8`, is a union of blocks of the sequence of the label** (Core,
`def:chain-sequences`): `W_h^{∼q}` is a union of cubes of `𝗋_{h+1}` and lies in `X \ Ω_{h+1}`. -/
theorem isBlockUnion_chainNbhd {q : ℕ} (hq : q ≤ 8) :
    ℓ.toDomainSeq.IsBlockUnion (ℓ.chainNbhd P 𝒳 q) := by
  intro x hx
  obtain ⟨X, hX, hxX⟩ := mem_chainNbhd.1 hx
  have hh := (h𝒳 X hX).oldOrder_lt
  have hhk : P.oldOrder n + 1 ≤ C.k := hh.trans_le ℓ.ord_le
  refine (DomainSeq.isBlockUnion_of_isUnion (Nat.le_of_succ_le hhk)
    ((isUnion_oldNbhd hh q).of_dvd ((C.cells_side_dvd_pi_succ hhk).trans (C.pi_side_dvd_r hhk)))
    (fun z hz ↦ DomainSeq.sc_le_of_notMem ?_) x hxX).trans
      fun z hz ↦ mem_chainNbhd.2 ⟨X, hX, hz⟩
  have h8 := oldNbhd_mono hq hz
  rw [← (h𝒳 X hX).sdiff_Ω _ le_rfl hh] at h8
  exact (mem_sdiff.1 h8).2

/-- **The blocks of an outer bond of the third link lie outside `𝒲₃`** (Core, `def:chain-pair`(v),
the proof of `prop:chain-real`: "the outer bonds of `Y₁`, which do not meet `𝒲₂`"), if they lie in
`Y₁` and `Y₁` contains the treated components which it meets. -/
theorem bondCells_subset_compl_chainNbhd_of_mem_layerBonds_labelSeqOn (hL : 28 ≤ C.L)
    (hY : ∀ X ∈ 𝒳, ((C.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty →
      (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (ℓ.labelSeqOn 𝔟 Y₁).layerBonds i hi)
    (hbℓ : b ∉ ℓ.toDomainSeq.layerBonds i hi) (hbY : C.bondCells hi b ⊆ Y₁) :
    C.bondCells hi b ⊆ (ℓ.chainNbhd P 𝒳 3)ᶜ := by
  refine fun z hz ↦ mem_compl.2 fun h ↦ ?_
  obtain ⟨X, hX, hzX⟩ := mem_chainNbhd.1 h
  exact (h𝒳 X hX).notMem_oldNbhd_three_of_mem_bondCells hL (hY X hX ⟨z, mem_inter.2
    ⟨(h𝒳 X hX).oldNbhd_subset_unionSites le_rfl (h𝒳 X hX).oldOrder_lt (by norm_num) hzX,
      hbY hz⟩⟩) hb hbℓ hz hzX

end AreSmallOld

end Label

end CoreLean.WilsonLoop
