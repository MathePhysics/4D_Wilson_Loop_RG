module

public import CoreLean.WilsonLoop.Core.ChainMembers
public import CoreLean.WilsonLoop.Core.ChainOuterDomain
public import CoreLean.WilsonLoop.Core.EnlargeSitesDistance
public import CoreLean.WilsonLoop.Core.MinimiserBoundaryParams
public import CoreLean.WilsonLoop.Core.StepSupportSets
public import CoreLean.WilsonLoop.Core.SupportPlusNeighbourhood

/-! # The supports of the links of the chain

A pair on a domain `Y` is given on the bonds of `Y ∩ W` only, with the support `W = Ω₁^∼` of the
label (Core, `def:label`), while its gauge field is given on `W⁺`.  The conditions of a class at a
site next to `∂W` read the sites within a few spacings of it.  So the links are formed on a set `W'`
between `W` and `W⁺`, one layer of cubes of the side `M a₀` about `W`, where the pair is continued by
its gauge field with the form `0`: the first link on `Y₃ ∩ (W' ∪ 𝒵)`, and the second and the third one
on the parts of `Y₂` and `Y₁` in `W'` off the old regions.  All sites of `W' \ W` lie in the layer `0`.
The reference fields are given on `Y^∼ ∩ (W⁺ ∪ 𝒵)`.  This file has the distances which (G1), (G2) of
`sec:chain-estimates` ask of these sets.

## Main statements

* `Label.linkSupport`: the set `W'`; `Label.mem_linkSupport_of_dinf_le_of_mem_support`,
  `Label.mem_supportPlus_of_mem_linkSupport_of_dinf_le`: `W'` contains the sites within `M a₀` of `W`,
  and `W⁺` those within `M a₁ - 2 M a₀` of `W'`.
* `DomainSeq.mem_of_dinf_le_of_mem_Ω`: a set which contains `Ω₁` and the sites within `M a₁` of it
  contains the sites within `M_c a_i` of `Ω_i`, `i ≥ 1`.
* `Label.AreSmallOld.mem_linkSupport_union_of_mem_chainNewSeq`: this for the new sequence and `W' ∪ 𝒵`.
* `Label.mem_linkSupport_of_mem_Ω`: this for `W'` and a sequence with `Ω'_1 ⊆ Ω₁`.
* `Label.AreSmallOld.mem_linkRegion`: the sites within `M_c a_i` of a site of `Y ∩ (W' ∪ 𝒵) ∩ Ω_i` lie
  in `Y^∼ ∩ (W⁺ ∪ 𝒵)`.

## References

* Core, `def:label`, `def:chain-members`, `def:chain-pair`, `sec:chain-estimates`, (G1), (G2).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticePaths

/-- **The sites within `M_c a_i` of `Ω_i` lie in a support**, for `i ≥ 1` and `L M_c ≤ M`: for `i = 1`
by the hypothesis, and for `i ≥ 2` they lie in `Ω_{i-1} ⊆ Ω₁` by `eq:separation`. -/
theorem DomainSeq.mem_of_dinf_le_of_mem_Ω {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    (D : DomainSeq S e he R) (hR : 1 ≤ R) {e' : ℕ} (he' : e' + 1 ≤ e) {Z : Finset (Site S.size)}
    (hZ : ∀ x y : Site S.size, y ∈ D.Ω 1 → dinf x y ≤ S.L ^ e * S.L → x ∈ Z) {i : ℕ} (hi : 1 ≤ i)
    (hik : i ≤ S.k) {x : Site S.size} (hx : x ∈ D.Ω i) {y : Site S.size}
    (hyx : dinf y x ≤ S.L ^ e' * S.L ^ i) : y ∈ Z := by
  have hM : S.L ^ e' * S.L ≤ S.L ^ e := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right S.L_pos he'
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · refine hZ y x hx (hyx.trans ?_)
    rw [zero_add, pow_one]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right S.L_pos (by omega))
  · have hy : y ∈ D.Ω j := by
      by_contra hy
      have h₁ : R * S.L ^ e * S.L ^ j + 1 ≤ dinf y x - 1 :=
        D.sep j hj (by omega) y (mem_compl.2 hy) x hx
      have h₂ : S.L ^ e' * S.L ^ (j + 1) ≤ R * S.L ^ e * S.L ^ j := by
        calc S.L ^ e' * S.L ^ (j + 1) = S.L ^ e' * S.L * S.L ^ j := by ring
          _ ≤ S.L ^ e * S.L ^ j := Nat.mul_le_mul_right _ hM
          _ ≤ R * S.L ^ e * S.L ^ j :=
            Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hR)
      omega
    exact hZ y y (D.Ω_anti hj hy) ((dinf_self y).trans_le (Nat.zero_le _))

/-- **The blocks of a bond of a layer lie in a support**, for a sequence inside a sequence with the
collar: for a layer `i ≥ 1` an end lies in `Ω_i ⊆ Ω₁`, and the cells of the layer `0` are the
sites. -/
theorem DomainSeq.HasCollar.bondCells_subset_of_mem_layerBonds {S : Scales} {e e' : ℕ} {he : e ≤ S.mT}
    {he' : e' ≤ S.mT} {R R' : ℕ} {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'}
    {W : Finset (Site S.size)} (hW : D.HasCollar W) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hΩ : ∀ i, D'.Ω i ⊆ D.Ω i) {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)}
    (hb : b ∈ D'.layerBonds i hi) (hbW : b ∈ S.bondsWithin i hi W) : S.bondCells hi b ⊆ W := by
  rcases Nat.eq_zero_or_pos i with rfl | hi₀
  · exact S.bondCells_subset hi (CubeGrid.isUnion_of_side_eq_one (by simp) W)
      (Scales.mem_bondsWithin.1 hbW).1 (Scales.mem_bondsWithin.1 hbW).2
  · exact hW.bondCells_subset hRM hi hi₀ le_rfl (Scales.mem_bondsMeeting.2
      ((D'.mem_layerBonds.1 hb).1.imp (hΩ i ·) (hΩ i ·)))

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-! ### The set `W'` -/

/-- **The support `W'` of the links of the chain**: the support `W` of the label with one layer of
cubes of the side `M a₀` about it, so that `W ⊆ W' ⊆ W⁺`. -/
def linkSupport (ℓ : Label C n) : Finset (Site C.size) :=
  (C.grid C.eM (C.eM_le_mT.trans (Nat.le_add_right _ _))).enlargeSites 1 ℓ.support

theorem support_subset_linkSupport (ℓ : Label C n) : ℓ.support ⊆ ℓ.linkSupport :=
  CubeGrid.subset_enlargeSites _ 1 _

theorem linkSupport_of_ord_eq_zero (ℓ : Label C n) (h : n = 0) : ℓ.linkSupport = univ :=
  univ_subset_iff.1 ((ℓ.support_of_ord_eq_zero h).symm.subset.trans ℓ.support_subset_linkSupport)

/-- **`W'` contains the sites within `M a₀` of `W`.** -/
theorem mem_linkSupport_of_dinf_le_of_mem_support (ℓ : Label C n) {x y : Site C.size}
    (hy : y ∈ ℓ.support) (hxy : dinf x y ≤ C.M) : x ∈ ℓ.linkSupport :=
  CubeGrid.siteNbhd_subset_enlargeSites _ 1 _ (mem_siteNbhd.2 ⟨y, hy, hxy.trans_eq (mul_one _).symm⟩)

/-- **`W⁺` contains the sites within `M a₁ - 2 M a₀` of `W'`.** -/
theorem mem_supportPlus_of_mem_linkSupport_of_dinf_le (ℓ : Label C n) {x y : Site C.size}
    (hy : y ∈ ℓ.linkSupport) (hxy : dinf x y + 2 * C.M ≤ C.M * C.L) : x ∈ ℓ.supportPlus := by
  obtain ⟨z, hz, hyz⟩ := mem_siteNbhd.1 (CubeGrid.enlargeSites_subset_siteNbhd _ 1 _ hy)
  refine ℓ.mem_supportPlus_of_mem_support_of_dinf_le hz ((dinf_triangle x y z).trans ?_)
  have hs : (C.grid C.eM (C.eM_le_mT.trans (Nat.le_add_right _ _))).side = C.M := rfl
  rw [hs] at hyz
  omega

theorem linkSupport_subset_supportPlus (ℓ : Label C n) : ℓ.linkSupport ⊆ ℓ.supportPlus :=
  fun x hx ↦ ℓ.mem_supportPlus_of_mem_linkSupport_of_dinf_le hx (by
    rw [dinf_self, zero_add, mul_comm]
    exact Nat.mul_le_mul_left _ (by have := C.three_le_L; omega))

/-- `W'` is a union of cubes of every side at most `M a₀`. -/
theorem isUnion_linkSupport (ℓ : Label C n) {e : ℕ} (he : e ≤ C.eM) :
    (C.grid e (he.trans (C.eM_le_mT.trans (Nat.le_add_right _ _)))).IsUnion ℓ.linkSupport :=
  (CubeGrid.isUnion_enlargeSites _ 1 _).of_dvd (Scales.grid_side_dvd _ _ he)

theorem mem_linkSupport_of_dinf_le (ℓ : Label C n) (hn : 1 ≤ n) {x y : Site C.size} (hy : y ∈ ℓ.Ω 1)
    (hxy : dinf x y ≤ C.L ^ C.eM * C.L) : x ∈ ℓ.linkSupport :=
  ℓ.support_subset_linkSupport (ℓ.mem_support_of_dinf_le hn hy hxy)

theorem Ω_one_subset_linkSupport (ℓ : Label C n) (hn : 1 ≤ n) : ℓ.Ω 1 ⊆ ℓ.linkSupport :=
  (ℓ.Ω_one_subset_support hn).trans ℓ.support_subset_linkSupport

/-- **`W'` is a support of the sequence of the label** (Core, `def:support`), as it contains `W`. -/
theorem _root_.CoreLean.WilsonLoop.BoundaryParams.IsOfMinimiser.exists_support_toDomainSeq_eq_linkSupport
    {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {𝔟 : BoundaryParams C G}
    {K : MinimiserConstants G 𝔟.r C.L} (h : 𝔟.IsOfMinimiser K) (ℓ : Label C n) :
    ∃ W : ℓ.toDomainSeq.Support K.eM₁ h.eM₁_le K.R₂, W.sites = ℓ.linkSupport := by
  obtain ⟨W, hW⟩ := h.exists_support_toDomainSeq_eq_support ℓ
  exact ⟨⟨ℓ.linkSupport, ℓ.isUnion_linkSupport h.eM₁_le_eM, fun x y hy hxy ↦
    ℓ.support_subset_linkSupport (hW ▸ W.mem_of_dinf_le x y hy hxy)⟩, rfl⟩

/-! ### The distances -/

/-- **The sites within `M_c a_i` of `Ω'_i`, `i ≥ 1`, lie in `W'`**, for a sequence with
`Ω'_1 ⊆ Ω₁`. -/
theorem mem_linkSupport_of_mem_Ω {R : ℕ} (D : DomainSeq C.toScales C.eM C.eM_le_mT R)
    (hR : 1 ≤ R) (hD : D.Ω 1 ⊆ ℓ.Ω 1) {e' : ℕ} (he' : e' + 1 ≤ C.eM) {i : ℕ} (hi : 1 ≤ i)
    (hik : i ≤ C.k) {x : Site C.size} (hx : x ∈ D.Ω i) {y : Site C.size}
    (hyx : dinf y x ≤ C.L ^ e' * C.L ^ i) : y ∈ ℓ.linkSupport := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · rw [ℓ.linkSupport_of_ord_eq_zero h0]
    exact mem_univ y
  exact D.mem_of_dinf_le_of_mem_Ω hR he' (Z := ℓ.linkSupport)
    (fun _ _ hz hxz ↦ ℓ.mem_linkSupport_of_dinf_le hn (hD hz) hxz) hi hik hx hyx

/-- **The sites near a site of a layer `m ≥ 1` lie in `W'`**, for a sequence with `Ω'_1 ⊆ Ω₁`: those
within the distance `a_m + 1`. -/
theorem mem_linkSupport_of_sc_ne_zero {R : ℕ} [NeZero R]
    (D : DomainSeq C.toScales C.eM C.eM_le_mT R) (hD : D.Ω 1 ⊆ ℓ.Ω 1) (hL : 2 ≤ C.L)
    (heM : 2 ≤ C.eM) {y x : Site C.size} (h₀ : D.toDomSeq.sc y ≠ 0)
    (hx : dinf y x ≤ C.L ^ D.toDomSeq.sc y + 1) : x ∈ ℓ.linkSupport := by
  have hpos : 0 < C.L ^ D.toDomSeq.sc y := Nat.pow_pos C.L_pos
  refine ℓ.mem_linkSupport_of_mem_Ω (R := R) D NeZero.one_le hD (e' := 1) heM
    (Nat.one_le_iff_ne_zero.2 h₀) (D.toDomSeq.sc_le y)
    (D.mem_toDomSeq_Ω.1 (D.toDomSeq.mem_sc y)) ?_
  rw [dinf_comm, pow_one]
  exact hx.trans (by nlinarith only [hpos, hL])

/-- `W'` has the collar of `def:support` for a sequence with `Ω'_1 ⊆ Ω₁`. -/
theorem hasCollar_linkSupport_of_Ω_subset {R : ℕ} (D : DomainSeq C.toScales C.eM C.eM_le_mT R)
    (hR : 1 ≤ R) (hD : D.Ω 1 ⊆ ℓ.Ω 1) (hL : 28 ≤ C.L) : D.HasCollar ℓ.linkSupport := fun x y hy hxy ↦
  mem_linkSupport_of_mem_Ω D hR hD (e' := 1) (by have := C.eM₂_add_two_le; omega) le_rfl
    (by_contra fun h ↦ notMem_empty y (D.Ω_eq_empty 1 (not_le.1 h) ▸ hy)) hy
    (hxy.trans (by rw [pow_one]; exact Nat.mul_le_mul_right _ ((by norm_num : 2 ≤ 28).trans hL)))

namespace AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
include h𝒳

/-- **The sites within `M_c a_i` of `Ω^n_i`, `i ≥ 1`, lie in `W' ∪ 𝒵`**, for the new sequence. -/
theorem mem_linkSupport_union_of_mem_chainNewSeq {e' : ℕ} (he' : e' + 1 ≤ C.eM) {i : ℕ}
    (hi : 1 ≤ i) (hik : i ≤ C.k) {x : Site C.size} (hx : x ∈ (h𝒳.chainNewSeq hL).Ω i)
    {y : Site C.size} (hyx : dinf y x ≤ C.L ^ e' * C.L ^ i) :
    y ∈ ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳 := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · rw [ℓ.linkSupport_of_ord_eq_zero h0]
    exact mem_union_left _ (mem_univ y)
  refine (h𝒳.chainNewSeq hL).mem_of_dinf_le_of_mem_Ω (by norm_num) he'
    (Z := ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) (fun z w hw hzw ↦ ?_) hi hik hx hyx
  rcases mem_union.1 (h𝒳.chainNewSeq_Ω_one_subset hL hw) with h | h
  · exact mem_union_left _ (ℓ.mem_linkSupport_of_dinf_le hn h hzw)
  · rcases h𝒳.mem_treatedRegion_or_mem_Λ_of_le h hzw with h' | h'
    · exact mem_union_right _ h'
    · exact mem_union_left _ (ℓ.Ω_one_subset_linkSupport hn
        (ℓ.toDomainSeq.Ω_anti hn (ℓ.Λ_subset_Ω n h')))

/-- `W' ∪ 𝒵` has the collar of `def:support` for the new sequence. -/
theorem hasCollar_linkSupport_union :
    (h𝒳.chainNewSeq hL).HasCollar (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) := fun x y hy hxy ↦
  h𝒳.mem_linkSupport_union_of_mem_chainNewSeq hL (e' := 1) (by have := C.eM₂_add_two_le; omega) le_rfl
    (by_contra fun h ↦ notMem_empty y ((h𝒳.chainNewSeq hL).Ω_eq_empty 1 (not_le.1 h) ▸ hy)) hy
    (hxy.trans (by rw [pow_one]; exact Nat.mul_le_mul_right _ ((by norm_num : 2 ≤ 28).trans hL)))

omit hL in
/-- **The sites within `M a₁ - 2 M a₀` of `W' ∪ 𝒵` lie in `W⁺ ∪ 𝒵`**. -/
theorem mem_chainNewSupport_of_dinf_le {x : Site C.size} (hx : x ∈ ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)
    {y : Site C.size} (hyx : dinf y x + 2 * C.M ≤ C.M * C.L) : y ∈ ℓ.chainNewSupport 𝒳 := by
  rcases mem_union.1 hx with h | h
  · exact mem_union_left _ (ℓ.mem_supportPlus_of_mem_linkSupport_of_dinf_le h hyx)
  · obtain ⟨X, hX, -⟩ := mem_treatedRegion.1 h
    have hn : 1 ≤ n := Nat.one_le_of_lt (h𝒳 X hX).oldOrder_lt
    rcases h𝒳.mem_treatedRegion_or_mem_Λ_of_le h ((Nat.le_add_right _ _).trans hyx) with h' | h'
    · exact mem_union_right _ h'
    · exact mem_union_left _ (ℓ.support_subset_supportPlus
        (ℓ.Ω_one_subset_support hn (ℓ.toDomainSeq.Ω_anti hn (ℓ.Λ_subset_Ω n h'))))

/-- **The sites within `M_c a_i` of a site of `Y ∩ (W' ∪ 𝒵) ∩ Ω_i` lie in `Y^∼ ∩ (W⁺ ∪ 𝒵)`** (Core,
(G2)), for a sequence for which the sites within `M_c a_i` of `Ω_i`, `i ≥ 1`, lie in `W' ∪ 𝒵`, and
whose domains above `n` are empty. -/
theorem mem_linkRegion {R : ℕ} (D : DomainSeq C.toScales C.eM C.eM_le_mT R)
    (hDn : D.Ω (n + 1) = ∅) {e' : ℕ} (he' : e' ≤ C.eM)
    (hD : ∀ i, 1 ≤ i → i ≤ C.k → ∀ x ∈ D.Ω i, ∀ y, dinf y x ≤ C.L ^ e' * C.L ^ i →
      y ∈ ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)
    {Y : Finset (Site C.size)} {i : ℕ} {x : Site C.size}
    (hx : x ∈ Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) (hxi : x ∈ D.Ω i) {y : Site C.size}
    (hyx : dinf y x ≤ C.L ^ e' * C.L ^ i) :
    y ∈ (C.pi n ℓ.ord_le).enlargeSites 1 Y ∩ ℓ.chainNewSupport 𝒳 := by
  obtain ⟨hxY, hxW⟩ := mem_inter.1 hx
  have hin : i ≤ n := by
    by_contra! hin
    exact notMem_empty x (hDn ▸ D.Ω_anti (Nat.succ_le_of_lt hin) hxi)
  have hM : C.L ^ e' ≤ C.L ^ C.eM := Nat.pow_le_pow_right C.L_pos he'
  refine mem_inter.2 ⟨(siteNbhd_mono subset_rfl ?_).trans
    ((C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 Y) (mem_siteNbhd.2 ⟨x, hxY, hyx⟩), ?_⟩
  · rw [mul_one, CubeSystem.pi_side]
    exact Nat.mul_le_mul hM (Nat.pow_le_pow_right C.L_pos hin)
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · refine h𝒳.mem_chainNewSupport_of_dinf_le hxW ((Nat.add_le_add_right hyx _).trans ?_)
    rw [pow_zero, mul_one]
    calc C.L ^ e' + 2 * C.M ≤ C.M + 2 * C.M := Nat.add_le_add_right hM _
      _ = C.M * 3 := by ring
      _ ≤ C.M * C.L := Nat.mul_le_mul_left _ C.three_le_L
  · exact union_subset_union_left ℓ.linkSupport_subset_supportPlus
      (hD i hi (hin.trans ℓ.ord_le) x hxi y hyx)

end AreSmallOld

end Label

end CoreLean.WilsonLoop
