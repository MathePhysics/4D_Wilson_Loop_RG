module

public import CoreLean.WilsonLoop.Core.ChainDomains
public import CoreLean.WilsonLoop.Core.CollarFlow

/-!
# The refinement of a sequence on a domain with a hole

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:chain-estimates`), the example after (G2): a
sequence `{Ω_i}_{i ≤ n}` made minimal on the complement of a set `𝒲` up to an order `h < n`, and
localised to a domain `Y°`, is a refinement of the given sequence on `Y° ∖ 𝒲`.  The sequences of the
second and of the third link of a chain are of this form (`lem:second-sequence`,
`lem:third-sequence`).

## Main definitions

* `DomainSeq.holeSetting`: the setting of `sec:chain-estimates` for this refinement.

## Main statements

* `LocalisedSetting.IsHoleRefinement.isRefinement`: the example is a refinement, with (G1) and (G2).
* `LocalisedSetting.IsHoleRefinement.isSupport`: `Y° ∖ 𝒲` is a support of it.
* `LocalisedSetting.IsHoleRefinement.exists_end_or_mem_bondsWithin`: a bond of one of its layers
  which is not a bond of the same layer of the given sequence has an end next to the complement of
  `Y°`, or lies next to `𝒲`.
* `DomainSeq.isHoleRefinement_holeSetting`: the conditions of the example, for `holeSetting`.
* `DomainSeq.mem_boundaryBonds_holeSetting`: the boundary bonds of `lem:chain-link` are the outer
  bonds of the localisation of the sequence made minimal on the complement of `𝒲`.

## References

* Core, `sec:chain-estimates`, (G1), (G2) and the example after them, `def:minimal-sequence`,
  `def:localised-sequence`, `lem:second-sequence`, `lem:chain-link`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticePaths

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}

/-- A site which is not in the domain `Ω_m(X)`, `m ≤ p`, of a minimal sequence is within `4M_c a_p`
of the complement of `X` (Core, the remark after `def:minimal-sequence`). -/
theorem exists_dinf_le_four_mul_of_notMem_minimalDomain {eMc M₁ m p : ℕ} {X : Finset (Site S.size)}
    (hL : 11 ≤ S.L) (hM₁ : M₁ ≤ S.L ^ eMc) (hmp : m ≤ p) (hfit : eMc + m ≤ S.mT + S.k)
    {x : Site S.size} (hx : x ∉ minimalDomain S eMc M₁ X m) :
    ∃ z ∈ Xᶜ, dinf z x ≤ 4 * S.L ^ eMc * S.L ^ p := by
  obtain ⟨z, hz, hzx⟩ := exists_dinf_le_of_notMem_minimalDomain hfit hx
  exact ⟨z, hz, (hzx.trans (minimalDepth_le_four_mul hL hM₁ m)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right S.L_pos hmp))⟩

/-! ### The example is a refinement -/

namespace LocalisedSetting.IsHoleRefinement

variable {𝔖 : LocalisedSetting he R he' R'} {M₁ n h : ℕ} {g : CubeGrid S.size}
  {Y₀ W : Finset (Site S.size)}

/-- The side `σ_𝒲` is at least `12M_c a_h`, if the side of `g` is at least `12M_c a_n`. -/
theorem exists_grid_of_le (H : 𝔖.IsHoleRefinement M₁ n g Y₀ h W)
    (hg : 12 * S.L ^ e' * S.L ^ n ≤ g.side) :
    ∃ gW : CubeGrid S.size, 12 * S.L ^ e' * S.L ^ h ≤ gW.side ∧ gW.IsUnion W ∧
      (∀ w ∈ W, DistGE g.side {w} Y₀ᶜ ∨ DistGE g.side {w} Y₀) ∧
      gW.side ≤ g.side ∧ ∀ x ∈ 𝔖.Y, x ∈ siteNbhd W gW.side → x ∈ 𝔖.D.Ω h \ 𝔖.D.Ω (h + 1) := by
  obtain ⟨gW, -, h₁, h₂, ⟨Q, rfl, hQ⟩, h₃⟩ := H.exists_grid
  refine ⟨gW, ?_, gW.isUnion_unionSites Q, fun w hw ↦ ?_, h₂, h₃⟩
  · have hLn : 0 < S.L ^ n := pow_pos S.L_pos _
    refine Nat.le_of_mul_le_mul_right (le_trans ?_ h₁) hLn
    calc 12 * S.L ^ e' * S.L ^ h * S.L ^ n = 12 * S.L ^ e' * S.L ^ n * S.L ^ h := by ring
      _ ≤ g.side * S.L ^ h := Nat.mul_le_mul_right _ hg
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ S.L_pos)
  · have hw' : {w} ⊆ gW.unionSites {gW.cubeOf w} :=
      singleton_subset_iff.2 (CubeGrid.mem_unionSites.2 (mem_singleton_self _))
    exact (hQ _ (CubeGrid.mem_unionSites.1 hw)).imp (fun h ↦ h.2.mono le_rfl hw' subset_rfl)
      fun h ↦ h.mono le_rfl hw' subset_rfl

/-- **No site of `Y°` is close both to `𝒲` and to the complement of `Y°`**, nor is a site near `Y°`
close to a cube of `𝒲` outside `Y°`. -/
theorem lt_add_of_mem (H : 𝔖.IsHoleRefinement M₁ n g Y₀ h W) {x w z : Site S.size}
    (hw : w ∈ W) (hz : z ∈ Y₀ᶜ) {y : Site S.size} (hy : y ∈ Y₀) :
    g.side < dinf w x + dinf z x ∨ g.side < dinf w x + dinf y x := by
  obtain ⟨gW, -, -, -, ⟨Q, rfl, hQ⟩, -⟩ := H.exists_grid
  have hw' : w ∈ gW.unionSites {gW.cubeOf w} := CubeGrid.mem_unionSites.2 (mem_singleton_self _)
  have hpos := g.side_pos
  rcases hQ _ (CubeGrid.mem_unionSites.1 hw) with hq | hq
  · have h₁ := hq.2 w hw' z hz
    have h₂ := dinf_triangle w x z
    rw [dinf_comm x z] at h₂
    omega
  · have h₁ := hq w hw' y hy
    have h₂ := dinf_triangle w x y
    rw [dinf_comm x y] at h₂
    omega

/-- **Where the refinement differs from the given sequence** (Core, the example after (G2)): a site
of `Ω_i` which is not in `Ω'_i` is within `4M_c a_n` of the complement of `Y°`, or it is within
`4M_c a_h` of `𝒲`, and then `i ≤ h`. -/
theorem exists_dinf_le_of_notMem (H : 𝔖.IsHoleRefinement M₁ n g Y₀ h W) (hL : 11 ≤ S.L)
    (hM₁ : M₁ ≤ S.L ^ e') (hn : n ≤ S.k) {i : ℕ} {x : Site S.size} (hx : x ∈ 𝔖.D.Ω i)
    (hx' : x ∉ 𝔖.D'.Ω i) :
    (x ∉ minimalDomain S e' M₁ Y₀ n ∧ ∃ z ∈ Y₀ᶜ, dinf z x ≤ 4 * S.L ^ e' * S.L ^ n) ∨
      i ≤ h ∧ ∃ w ∈ W, dinf w x ≤ 4 * S.L ^ e' * S.L ^ h := by
  have hin : i ≤ n := by
    by_contra! hin
    exact notMem_empty x (H.Ω_succ ▸ 𝔖.D.Ω_anti (Nat.succ_le_of_lt hin) hx)
  have hlt := H.lt
  rw [H.Ω_eq, mem_inter, mem_inter, not_and_or, not_and_or, minimalΩ_of_le hin,
    minimalΩ_of_le (min_le_right _ _)] at hx'
  rcases hx' with (hx' | hx') | hx'
  · exact absurd hx hx'
  · exact .inl ⟨fun h' ↦ hx' (minimalDomain_anti hin h'),
      exists_dinf_le_four_mul_of_notMem_minimalDomain hL hM₁ hin (by omega) hx'⟩
  · obtain ⟨w, hw, hwx⟩ := exists_dinf_le_four_mul_of_notMem_minimalDomain hL hM₁ (min_le_right i h)
      (by omega) hx'
    rw [compl_compl] at hw
    refine .inr ⟨?_, w, hw, hwx⟩
    by_contra! hih
    have h₁ := H.distGE h le_rfl hlt x (𝔖.D.Ω_anti (Nat.succ_le_of_lt hih) hx) w hw
    rw [dinf_comm, Nat.sub_self, pow_zero, mul_one] at h₁
    have h₂ : 4 * S.L ^ e' * S.L ^ h ≤ (4 + 27) * S.L ^ e' * S.L ^ h := by gcongr; norm_num
    omega

/-- **The example after (G2) is a refinement** (Core, `sec:chain-estimates`): the sequence
`Ω'_i = Ω_i ∩ Ω_i(Y°) ∩ Ω_{min{i,h}}(𝒲^c)` satisfies (G1), if `M ≥ 12M_c`.  Here `σ = a(x)`: a site
with `b(x) < a(x)/L` lies in `Ω_1`, so that `Y'` is `Y° ∖ 𝒲` near it; next to `𝒲` the unit is at
most `a_h`, and next to the complement of `Y°` the set `𝒲` is farther than `¼a(x)`. -/
theorem isRefinement (H : 𝔖.IsHoleRefinement M₁ n g Y₀ h W) (hL : 11 ≤ S.L)
    (hM₁ : M₁ ≤ S.L ^ e') (hn : n ≤ S.k) (hg : 12 * S.L ^ e' * S.L ^ n ≤ g.side)
    (hgn : S.L ^ n ∣ g.side) :
    𝔖.IsRefinement M₁ n g Y₀ where
  Ω_succ := H.Ω_succ
  mem_unions := H.mem_unions
  Y_subset := H.Y_subset.trans sdiff_subset
  Ω_subset_minimalΩ i := by
    rw [H.Ω_eq]
    exact inter_subset_left.trans inter_subset_right
  mem_X := H.mem_X
  exists_grid x hx hlt := by
    have hY₀ : g.IsUnion Y₀ := by
      obtain ⟨Y, -, rfl⟩ := CubeGrid.mem_nonemptyUnions.1 H.mem_unions
      exact g.isUnion_unionSites Y
    obtain ⟨hx₀, hxW⟩ := mem_sdiff.1 (H.Y_subset hx)
    have hpos : 0 < S.L ^ e' := pow_pos S.L_pos _
    -- the layer of the site in the refinement is lower
    have hsc : 𝔖.D'.toDomSeq.sc x < 𝔖.D.toDomSeq.sc x := by
      refine lt_of_le_of_ne (𝔖.sc_le x) fun hsc ↦ hlt.not_ge ?_
      rw [DomainSeq.spacingAt, DomainSeq.spacingAt, hsc]
      exact div_le_self (S.spacing_pos _).le (by exact_mod_cast S.L_pos)
    have hxΩ : x ∈ 𝔖.D.Ω (𝔖.D.toDomSeq.sc x) := 𝔖.D.toDomSeq.mem_sc x
    have hxΩ' : x ∉ 𝔖.D'.Ω (𝔖.D.toDomSeq.sc x) := fun h' ↦
      hsc.not_ge ((𝔖.D'.toDomSeq.mem_iff x _).1 h')
    obtain ⟨j, hj⟩ : ∃ j, j = 𝔖.D.toDomSeq.sc x := ⟨_, rfl⟩
    rw [← hj] at hsc hxΩ hxΩ' ⊢
    have hj₁ : 1 ≤ j := (Nat.zero_le _).trans_lt hsc
    have hjn : j ≤ n := by
      by_contra! hin
      exact notMem_empty x (H.Ω_succ ▸ 𝔖.D.Ω_anti (Nat.succ_le_of_lt hin) hxΩ)
    have hjk : j ≤ S.mT + S.k := hjn.trans (hn.trans (Nat.le_add_left _ _))
    have hside : (S.grid j hjk).side = S.L ^ j := S.grid_side j hjk
    have hY₁ : (S.grid j hjk).IsUnion Y₀ :=
      hY₀.of_dvd (hside ▸ (pow_dvd_pow S.L hjn).trans hgn)
    have hmem : ∀ p, 4 * dinf p x ≤ (S.grid j hjk).side → p ∈ Y₀ → p ∉ W → p ∈ 𝔖.Y :=
      fun p hp hp₀ hpW ↦ H.mem_Y j hj₁ x hxΩ p (mem_sdiff.2 ⟨hp₀, hpW⟩) (by
        have h₁ : S.L ^ j ≤ S.L ^ e' * S.L ^ j := Nat.le_mul_of_pos_left _ hpos
        rw [hside] at hp
        omega)
    refine ⟨S.grid j hjk, by rw [hside]; omega, ?_⟩
    rcases H.exists_dinf_le_of_notMem hL hM₁ hn hxΩ hxΩ' with ⟨-, z, hz, hzx⟩ | ⟨hjh, -⟩
    · -- next to the complement of `Y°`
      refine ⟨Y₀, hY₁, fun p hp ↦ ⟨fun hpY ↦ (mem_sdiff.1 (H.Y_subset hpY)).1, fun hp₀ ↦
        hmem p hp hp₀ fun hpW ↦ ?_⟩⟩
      have h₁ := H.lt_add_of_mem (x := x) hpW hz hx₀
      have h₂ : 3 * (4 * S.L ^ e' * S.L ^ n) ≤ g.side := le_trans (by ring_nf; rfl) hg
      have h₃ : S.L ^ j ≤ S.L ^ e' * S.L ^ n :=
        (Nat.pow_le_pow_right S.L_pos hjn).trans (Nat.le_mul_of_pos_left _ hpos)
      have h₄ := g.side_pos
      rw [hside] at hp
      rw [dinf_self] at h₁
      rw [mul_assoc] at h₂ hzx
      omega
    · -- next to `𝒲`
      obtain ⟨gW, h₁, -, -, ⟨Q, rfl, -⟩, -⟩ := H.exists_grid
      have hW₁ : (S.grid j hjk).IsUnion (gW.unionSites Q) :=
        (gW.isUnion_unionSites Q).of_dvd
          (hside ▸ (pow_dvd_pow S.L hjh).trans ((Nat.dvd_mul_left _ _).trans h₁))
      exact ⟨Y₀ \ gW.unionSites Q, hY₁.sdiff hW₁, fun p hp ↦ ⟨fun hpY ↦ H.Y_subset hpY,
        fun h' ↦ hmem p hp (mem_sdiff.1 h').1 (mem_sdiff.1 h').2⟩⟩

/-- **`Y'` is a support of the refinement** (Core, the example after (G2)): `Ω'_1` lies in
`Ω_1(Y°) ∩ Ω_1(𝒲^c)`, at a distance of at least `M_c a_1 ≥ R₂M₁a₁` from the complements of `Y°` and
of `𝒲^c`, and `Y'` contains the sites of `Y° ∖ 𝒲` within `M_c a_1` of `Ω_1`.  The sets `Y°` and `𝒲`
are unions of cubes of the grid of side `M_c a_1`, and `Y'` is one of cubes of `π^{M₁}_0`. -/
theorem isSupport (H : 𝔖.IsHoleRefinement M₁ n g Y₀ h W) (hn : n ≤ S.k) {eM₁ : ℕ}
    {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ} {hg' : e' + 1 ≤ S.mT + S.k}
    (hY : (S.grid eM₁ heM₁).IsUnion 𝔖.Y)
    (hY₀ : (S.grid eM₁ heM₁).IsUnion Y₀) (hY₁ : (S.grid (e' + 1) hg').IsUnion Y₀)
    (hW₀ : (S.grid eM₁ heM₁).IsUnion W) (hW₁ : (S.grid (e' + 1) hg').IsUnion W) (hM₁ : 0 < M₁)
    (hR₂ : R₂ * S.L ^ eM₁ ≤ S.L ^ e') : 𝔖.IsSupport eM₁ heM₁ R₂ := by
  have hlt := H.lt
  have hΩ := H.Ω_eq 1
  rw [min_eq_left H.one_le] at hΩ
  refine LocalisedSetting.isSupport_iff.2 ⟨hY, fun x y hy hxy ↦ ?_⟩
  have h₁ : x ∈ Y₀ := (minimalSeqSupport (heMc := he') (hn := hn) hY₀ (fun _ ↦ hY₁) hM₁
    hR₂).mem_of_dinf_le x y ((hΩ.trans_subset (inter_subset_left.trans inter_subset_right)) hy) hxy
  have h₂ : x ∈ Wᶜ := (minimalSeqSupport (heMc := he') (hn := (by omega : h ≤ S.k)) hW₀.compl
    (fun _ ↦ hW₁.compl) hM₁ hR₂).mem_of_dinf_le x y ((hΩ.trans_subset inter_subset_right) hy) hxy
  refine H.mem_Y 1 le_rfl y (𝔖.Ω_subset 1 hy) x (mem_sdiff.2 ⟨h₁, mem_compl.1 h₂⟩) (hxy.trans ?_)
  rw [pow_one]
  exact Nat.mul_le_mul_right _ hR₂

/-- **The refinement on a part of its domain**: for a part `Y₂` of `Y'` which contains the sites of
`Y'` within `M_c a_i` of `Ω_i`, `i ≥ 1`, and a set `X₂` which contains the sites within `M_c a_i` of
`Y₂ ∩ Ω_i`. -/
theorem withSets (H : 𝔖.IsHoleRefinement M₁ n g Y₀ h W) {Y₂ X₂ : Finset (Site S.size)}
    {hQ : ∀ x ∈ Y₂, 𝔖.D.unitCube x ⊆ X₂} (hY : Y₂ ⊆ 𝔖.Y)
    (hmem : ∀ i, 1 ≤ i → ∀ x ∈ 𝔖.D.Ω i, ∀ y ∈ 𝔖.Y, dinf y x ≤ S.L ^ e' * S.L ^ i → y ∈ Y₂)
    (hX : ∀ i, ∀ x ∈ Y₂, x ∈ 𝔖.D.Ω i → ∀ y, dinf y x ≤ S.L ^ e' * S.L ^ i → y ∈ X₂) :
    (𝔖.withSets Y₂ X₂ hQ).IsHoleRefinement M₁ n g Y₀ h W where
  one_le := H.one_le
  lt := H.lt
  Ω_succ := H.Ω_succ
  mem_unions := H.mem_unions
  mem_X := hX
  Y_subset := hY.trans H.Y_subset
  mem_Y i hi x hx y hy hyx := hmem i hi x hx y (H.mem_Y i hi x hx y hy hyx) hyx
  Ω_eq := H.Ω_eq
  exists_grid := by
    obtain ⟨gW, h₁, h₂, h₃, h₄, h₅⟩ := H.exists_grid
    exact ⟨gW, h₁, h₂, h₃, h₄, fun x hx ↦ h₅ x (hY hx)⟩
  distGE := H.distGE

/-- **The bonds of the refinement which are not bonds of the given sequence** (Core, the proof of
`lem:second-sequence`, "The bonds"): a bond of a layer `i` of the refinement which is not a bond of
the same layer of the given sequence has an end in `Ω_{i+1}` outside `Ω_n(Y°)`, within `4M_c a_n` of
the complement of `Y°`; or `i < h`, and both its ends are within `(4M_c + 1)a_h` of `𝒲`. -/
theorem exists_end_or_mem_bondsWithin (H : 𝔖.IsHoleRefinement M₁ n g Y₀ h W) (hL : 11 ≤ S.L)
    (hM₁ : M₁ ≤ S.L ^ e') (hn : n ≤ S.k) {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)}
    (hb : b ∈ 𝔖.D'.layerBonds i hi) (hbD : b ∉ 𝔖.D.layerBonds i hi) :
    (∃ y, (y = b.2 ∨ y = b.2 + unit _ b.1) ∧ (S.cells i hi).centre y ∈ 𝔖.D.Ω (i + 1) ∧
      (S.cells i hi).centre y ∉ minimalDomain S e' M₁ Y₀ n ∧
      (S.cells i hi).centre y ∈ siteNbhd Y₀ᶜ (4 * S.L ^ e' * S.L ^ n)) ∨
    i < h ∧ b ∈ S.bondsWithin i hi (siteNbhd W ((4 * S.L ^ e' + 1) * S.L ^ h)) := by
  rw [DomainSeq.mem_layerBonds] at hb hbD
  obtain ⟨y, hy, hyΩ, hyΩ'⟩ : ∃ y, (y = b.2 ∨ y = b.2 + unit _ b.1) ∧
      (S.cells i hi).centre y ∈ 𝔖.D.Ω (i + 1) ∧ (S.cells i hi).centre y ∉ 𝔖.D'.Ω (i + 1) := by
    by_contra! h'
    exact hbD ⟨hb.1.imp (𝔖.Ω_subset i ·) (𝔖.Ω_subset i ·),
      fun h₁ ↦ hb.2.1 (h' _ (.inl rfl) h₁), fun h₁ ↦ hb.2.2 (h' _ (.inr rfl) h₁)⟩
  rcases H.exists_dinf_le_of_notMem hL hM₁ hn hyΩ hyΩ' with ⟨h₁, z, hz, hzy⟩ | ⟨hih, w, hw, hwy⟩
  · exact .inl ⟨y, hy, hyΩ, h₁, mem_siteNbhd.2 ⟨z, hz, (dinf_comm _ _).trans_le hzy⟩⟩
  · refine .inr ⟨hih, ?_⟩
    have hd := (S.cells i hi).dinf_centre_add_unit_le b.2 b.1
    have hside : (S.cells i hi).side ≤ S.L ^ h := Nat.pow_le_pow_right S.L_pos (by omega)
    have key : ∀ x, dinf x ((S.cells i hi).centre y) ≤ S.L ^ h →
        x ∈ siteNbhd W ((4 * S.L ^ e' + 1) * S.L ^ h) := fun x hx ↦
      mem_siteNbhd.2 ⟨w, hw, (dinf_triangle _ _ _).trans
        ((add_le_add hx ((dinf_comm _ _).trans_le hwy)).trans_eq (by ring))⟩
    refine Scales.mem_bondsWithin.2 ⟨key _ ?_, key _ ?_⟩ <;> rcases hy with rfl | rfl
    · exact (dinf_self _).trans_le (Nat.zero_le _)
    · exact hd.trans hside
    · rw [dinf_comm]
      exact hd.trans hside
    · exact (dinf_self _).trans_le (Nat.zero_le _)

end LocalisedSetting.IsHoleRefinement

/-! ### The setting -/

namespace DomainSeq

variable (D : DomainSeq S e he R) {eMc M₁ h n : ℕ} {Y₀ W : Finset (Site S.size)}

/-- **The setting of the refinement on `Y° ∖ 𝒲`** (Core, the example after (G2)): the given sequence
made minimal on the complement of `𝒲` up to the order `h` (`DomainSeq.cutSeq`), localised to `Y°`;
the support is `Y° ∖ 𝒲`, and the fields are given on `Y°^∼`, for the grid `g`. -/
@[simps]
def holeSetting (eMc M₁ h : ℕ) (Y₀ W : Finset (Site S.size)) (hR : 27 * S.L ^ eMc ≤ R * S.L ^ e)
    (hM₁ : M₁ ≤ S.L ^ eMc) (heMc : eMc ≤ e) (hh : h ≤ S.k)
    (hA : DistGE (S.minimalDepthBound eMc h + (27 * S.L ^ eMc * S.L ^ h + 1)) Wᶜᶜ (D.Ω (h + 1)))
    (n : ℕ) (hn : n ≤ S.k) (hD : D.Ω (n + 1) = ∅) (g : CubeGrid S.size)
    (hg : 2 * S.L ^ n ≤ g.side) : LocalisedSetting he R (heMc.trans he) 27 where
  D := D
  D' := (D.cutSeq M₁ Wᶜ ∅ h hR hM₁ heMc hh hA).localisedSeq eMc M₁ Y₀ (heMc.trans he) le_rfl le_rfl
    n hn
  Y := Y₀ \ W
  X := g.enlargeSites 1 Y₀
  Ω_subset i := (localisedSeq_Ω_subset i).trans (cutΩ_subset i)
  unitCube_subset _ hx := unitCube_subset_enlargeSites hD g hg (mem_sdiff.1 hx).1

variable {D} {hR : 27 * S.L ^ eMc ≤ R * S.L ^ e} {hM₁ : M₁ ≤ S.L ^ eMc} {heMc : eMc ≤ e}
  {hh : h ≤ S.k}
  {hA : DistGE (S.minimalDepthBound eMc h + (27 * S.L ^ eMc * S.L ^ h + 1)) Wᶜᶜ (D.Ω (h + 1))}
  {hn : n ≤ S.k} {hD : D.Ω (n + 1) = ∅} {g : CubeGrid S.size} {hg : 2 * S.L ^ n ≤ g.side}

/-- **The setting is that of the example after (G2)** (Core, `sec:chain-estimates`), under the
conditions of the example on `Y°`, on the cubes of `𝒲` and on the layers of the given sequence. -/
theorem isHoleRefinement_holeSetting (h1 : 1 ≤ h) (hhn : h < n) (hY₀ : Y₀ ∈ g.nonemptyUnions)
    (hgM : S.L ^ eMc * S.L ^ n ≤ g.side)
    (hgrid : ∃ gW : CubeGrid S.size, S.L ^ eMc * S.L ^ h ∣ gW.side ∧
      S.L * g.side * S.L ^ h ≤ gW.side * S.L ^ n ∧ gW.side ≤ g.side ∧
      (∃ Q : Finset gW.Idx, gW.unionSites Q = W ∧ ∀ q ∈ Q,
        gW.unionSites {q} ⊆ Y₀ ∧ DistGE g.side (gW.unionSites {q}) Y₀ᶜ ∨
          DistGE g.side (gW.unionSites {q}) Y₀) ∧
      ∀ x ∈ Y₀ \ W, x ∈ siteNbhd W gW.side → x ∈ D.Ω h \ D.Ω (h + 1))
    (hdist : ∀ i, h ≤ i → i < n →
      DistGE ((4 + 27 * S.L ^ (i - h)) * S.L ^ eMc * S.L ^ h + 1) (D.Ω (i + 1)) W) :
    (D.holeSetting eMc M₁ h Y₀ W hR hM₁ heMc hh hA n hn hD g hg).IsHoleRefinement M₁ n g Y₀ h
      W where
  one_le := h1
  lt := hhn
  Ω_succ := hD
  mem_unions := hY₀
  mem_X i x hx hxi y hyx := by
    have hin : i ≤ n := by
      by_contra! hin
      exact notMem_empty x (hD ▸ D.Ω_anti (Nat.succ_le_of_lt hin) hxi)
    refine (siteNbhd_mono subset_rfl ?_).trans (g.siteNbhd_subset_enlargeSites 1 Y₀)
      (mem_siteNbhd.2 ⟨x, (mem_sdiff.1 hx).1, hyx⟩)
    rw [mul_one]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right S.L_pos hin)).trans hgM
  Y_subset := subset_rfl
  mem_Y _ _ _ _ _ hy _ := hy
  Ω_eq i := by
    rw [holeSetting_D', localisedSeq_Ω, cutSeq_Ω, holeSetting_D, inter_right_comm]
    congr 1
    rw [minimalΩ_of_le (min_le_right _ _)]
    rcases le_or_gt i h with hih | hih
    · rw [cutΩ_of_le hih, min_eq_left hih,
        union_eq_left.2 (minimalDomain_mono (empty_subset _) i)]
    · rw [cutΩ_of_gt hih, min_eq_right hih.le, eq_comm, inter_eq_left]
      exact (D.Ω_anti (Nat.succ_le_of_lt hih)).trans (subset_minimalDomain_of_distGE_two_mul hM₁
        (by omega) (hA.mono (Nat.le_add_right _ _) subset_rfl subset_rfl))
  exists_grid := hgrid
  distGE := hdist

/-- **The boundary bonds of the refinement** (Core, `lem:second-sequence`, the last statement, with
`lem:chain-link`): a bond of a layer of the refinement with both ends in its support is a boundary
bond of `lem:chain-link` if and only if it is an outer bond of the localisation, that is, not a bond
of the same layer of the sequence made minimal on the complement of `𝒲`.  Here `M ≥ 12M_c`, and the
support is a part `Y₂` of `Y° ∖ 𝒲` as in `IsHoleRefinement`. -/
theorem mem_boundaryBonds_holeSetting (hL : 11 ≤ S.L)
    {Y₂ X₂ : Finset (Site S.size)} {hQ : ∀ x ∈ Y₂, D.unitCube x ⊆ X₂}
    (H : ((D.holeSetting eMc M₁ h Y₀ W hR hM₁ heMc hh hA n hn hD g hg).withSets Y₂ X₂
      hQ).IsHoleRefinement M₁ n g Y₀ h W)
    (hg' : 12 * S.L ^ eMc * S.L ^ n ≤ g.side) {i : ℕ} {hi : i ≤ S.k}
    {b : Fin 4 × Site (S.cellNum i)}
    (hb : b ∈ (D.holeSetting eMc M₁ h Y₀ W hR hM₁ heMc hh hA n hn hD g hg).D'.layerBonds i hi)
    (hbY : b ∈ S.bondsWithin i hi Y₀) :
    b ∈ ((D.holeSetting eMc M₁ h Y₀ W hR hM₁ heMc hh hA n hn hD g hg).withSets Y₂ X₂
        hQ).boundaryBonds n Y₀ i hi ↔
      b ∉ (D.cutSeq M₁ Wᶜ ∅ h hR hM₁ heMc hh hA).layerBonds i hi := by
  have hbY' := Scales.mem_bondsWithin.1 hbY
  have hcD : (D.cutSeq M₁ Wᶜ ∅ h hR hM₁ heMc hh hA).Ω (n + 1) = ∅ := by
    rw [cutSeq_Ω, cutΩ_of_gt (by have := H.lt; omega), hD]
  constructor
  · intro hbS hbc
    obtain ⟨hbS, hbm⟩ := mem_inter.1 hbS
    have hbD := (mem_sdiff.1 hbS).2
    rw [DomainSeq.mem_layerBonds] at hbc hbD
    -- an end at which the two sequences differ, next to `𝒲`
    obtain ⟨y, hy, hyΩ, hyc⟩ : ∃ y, (y = b.2 ∨ y = b.2 + unit _ b.1) ∧
        (S.cells i hi).centre y ∈ D.Ω (i + 1) ∧
        (S.cells i hi).centre y ∉ cutΩ S eMc M₁ D.Ω Wᶜ ∅ h (i + 1) := by
      by_contra! h'
      exact hbD ⟨hbc.1.imp (cutΩ_subset i ·) (cutΩ_subset i ·),
        fun h₁ ↦ hbc.2.1 (h' _ (.inl rfl) h₁), fun h₁ ↦ hbc.2.2 (h' _ (.inr rfl) h₁)⟩
    have hyY : (S.cells i hi).centre y ∈ Y₀ := by
      rcases hy with rfl | rfl
      exacts [hbY'.1, hbY'.2]
    have hih : i + 1 ≤ h := by
      by_contra! hih
      exact hyc (cutΩ_of_gt hih ▸ hyΩ)
    rw [cutΩ_of_le hih, mem_inter, mem_union, not_and_or, not_or] at hyc
    obtain ⟨w, hw, hwy⟩ := exists_dinf_le_four_mul_of_notMem_minimalDomain hL hM₁ hih (by omega)
      (hyc.resolve_left (not_not_intro hyΩ)).1
    rw [compl_compl] at hw
    -- an end in `S_∂`
    obtain ⟨p, hp, hpS⟩ : ∃ p, (p = b.2 ∨ p = b.2 + unit _ b.1) ∧ (S.cells i hi).centre p ∈
        siteNbhd Y₀ᶜ (6 * S.L ^ eMc * S.L ^ n) :=
      (Scales.mem_bondsMeeting.1 hbm).elim (fun h' ↦ ⟨_, .inl rfl, (mem_inter.1 h').2⟩)
        fun h' ↦ ⟨_, .inr rfl, (mem_inter.1 h').2⟩
    obtain ⟨z, hz, hpz⟩ := mem_siteNbhd.1 hpS
    have hd := (S.cells i hi).dinf_centre_add_unit_le b.2 b.1
    have hhn := H.lt.le
    have hpy : dinf ((S.cells i hi).centre p) ((S.cells i hi).centre y) ≤ S.L ^ n := by
      have hside : (S.cells i hi).side ≤ S.L ^ n := Nat.pow_le_pow_right S.L_pos (by omega)
      rcases hp with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (dinf_self _).trans_le (Nat.zero_le _)
      · exact hd.trans hside
      · rw [dinf_comm]
        exact hd.trans hside
      · exact (dinf_self _).trans_le (Nat.zero_le _)
    have h₁ := H.lt_add_of_mem (x := (S.cells i hi).centre y) hw hz hyY
    have h₂ := dinf_triangle z ((S.cells i hi).centre p) ((S.cells i hi).centre y)
    rw [dinf_comm z ((S.cells i hi).centre p)] at h₂
    have h₃ : 4 * S.L ^ eMc * S.L ^ h ≤ 4 * S.L ^ eMc * S.L ^ n :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right S.L_pos hhn)
    have h₄ : S.L ^ n ≤ S.L ^ eMc * S.L ^ n := Nat.le_mul_of_pos_left _ (pow_pos S.L_pos _)
    rw [dinf_self] at h₁
    simp only [mul_assoc] at *
    omega
  · intro hbc
    obtain ⟨-, y, hy, hyΩ, hyn⟩ := exists_end_mem_Ω_succ_of_notMem_layerBonds (heMc_le := le_rfl)
      (hR := le_rfl) hcD hb hbc
    have hin : i ≤ n := le_of_mem_layerBonds
      (localisedSeq_Ω_of_lt (heMc_le := le_rfl) (hR := le_rfl) n.lt_succ_self) hb
    have hi1 : i + 1 ≤ n := by
      by_contra! hin'
      exact notMem_empty _ (hcD ▸ DomainSeq.Ω_anti _ (Nat.succ_le_of_lt hin') hyΩ)
    obtain ⟨z, hz, hzy⟩ := exists_dinf_le_four_mul_of_notMem_minimalDomain hL hM₁ hi1 (by omega)
      hyn
    have hyY₀ : (S.cells i hi).centre y ∈ Y₀ := by
      rcases hy with rfl | rfl
      exacts [hbY'.1, hbY'.2]
    -- the end is close to the complement of `Y°`, so that it is not in `𝒲`
    have hyW : (S.cells i hi).centre y ∉ W := fun hyW ↦ by
      have h₁ := H.lt_add_of_mem (x := (S.cells i hi).centre y) hyW hz hyY₀
      have h₂ := g.side_pos
      rw [dinf_self] at h₁
      simp only [mul_assoc] at *
      omega
    have hyY : (S.cells i hi).centre y ∈ Y₂ :=
      H.mem_Y (i + 1) (Nat.succ_pos i) _ (cutΩ_subset _ hyΩ) _ (mem_sdiff.2 ⟨hyY₀, hyW⟩)
        ((dinf_self _).trans_le (Nat.zero_le _))
    have key : (S.cells i hi).centre y ∈
        ((D.holeSetting eMc M₁ h Y₀ W hR hM₁ heMc hh hA n hn hD g hg).withSets Y₂ X₂
          hQ).boundarySites n Y₀ :=
      mem_inter.2 ⟨LocalisedSetting.Y_subset_plusSites _ hyY,
        mem_siteNbhd.2 ⟨z, hz, ((dinf_comm _ _).trans_le hzy).trans (by gcongr; norm_num)⟩⟩
    refine mem_inter.2 ⟨mem_sdiff.2 ⟨hb, fun hbD ↦ ?_⟩, Scales.mem_bondsMeeting.2 ?_⟩
    · have hbD := ((DomainSeq.mem_layerBonds _).1 hbD).2
      rcases hy with rfl | rfl
      exacts [hbD.1 (cutΩ_subset _ hyΩ), hbD.2 (cutΩ_subset _ hyΩ)]
    · rcases hy with rfl | rfl
      exacts [.inl key, .inr key]

end DomainSeq

end CoreLean.WilsonLoop
