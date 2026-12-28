module

public import CoreLean.SA2b
public import CoreLean.WilsonLoop.Core.CrossingBonds

/-!
# A region with a collar in one layer, and the bonds of the layers near it

A set `I` of fine sites has a *layer collar* for a sequence `{Ω_i}` if the sites outside `I` within
`5 a_{j+1}` of `I` belong to one layer `j`, and the sites of `I` to the layers `i ≤ j`.  The bonds
of the layers whose blocks come near such a region have a scale of at most `j`; those whose blocks
do not meet `I` have the scale `j`, and there are at most four of them for every block of the side
`a_j` near `I`.

In `prop:wilson-local-complex` the region is the first neighbourhood of the old region: it contains
the old region with its layers, and no plaquette with a corner in it is tested.

## Main definitions

* `CoreLean.RetainedVariational.HasLayerCollar`: the condition on the set.
* `CoreLean.RetainedVariational.nearSites`: the sites within `r a_j` of a set.
* `CoreLean.RetainedVariational.collarSites`: those outside the set.
* `CoreLean.RetainedVariational.regionCutoff`: the function which is `1` within `3 a_j` of the set
  and `0` outside the distance `6 a_j`.

## Main statements

* `HasLayerCollar.scale_le`, `HasLayerCollar.scale_eq`: the scale of a bond of the layers near the
  region, and of one whose blocks do not meet it.
* `HasLayerCollar.exists_mem_of_uses`: the averages at a bond whose blocks meet the region read the
  data at such bonds only.
* `HasLayerCollar.card_mul_le`: the number of the bonds near the region whose blocks do not meet it.

## References

* Core, `def:sequence`, `lem:layer-bonds`, `prop:wilson-local-complex` (Step A).
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.RetainedVariational

open Lattices SeqDom Blocks SmallFieldBlocks SFBounds SFComponents SequenceIndex SequenceAverages
  BlockFormDirichlet BlockFormDirichlet.LayerBump PairConcrete

variable {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)

/-- **A layer collar** of a set `I` of fine sites of `W`: the sites of `I` belong to the layers
`i ≤ j`, and the sites outside `I` within `5 a_{j+1}` of `I` lie in `W` and belong to the layer
`j ≥ 1`. -/
structure HasLayerCollar (S : SeqDom) (W : Set (Site (SequenceAverages.N0 S))) (j : ℕ)
    (I : Set (Site (SequenceAverages.N0 S))) : Prop where
  /-- The layer has a positive scale. -/
  one_le : 1 ≤ j
  subset : I ⊆ W
  sc_le : ∀ x ∈ I, S.toDomSeq.sc x ≤ j
  /-- The collar lies in the support and in the layer. -/
  mem_and_sc_eq : ∀ x ∈ I, ∀ y ∉ I, dist (S.ef x) (S.ef y) ≤ 5 * sp S.L S.k (j + 1) →
    y ∈ W ∧ S.toDomSeq.sc y = j

/-- The distance on the torus against that in lattice units. -/
theorem dist_ef_le_mul_sp_iff {x y : Fine} {r : ℝ} {j : ℕ} :
    dist (S.ef x) (S.ef y) ≤ r * sp S.L S.k j ↔ (dinf x y : ℝ) ≤ r * (S.L : ℝ) ^ j := by
  rw [dist_eq_norm, norm_emb_sub S.Lpos (N0_eq S),
    show sp S.L S.k j = (S.L : ℝ) ^ j * a0 S from rfl, ← mul_assoc,
    mul_le_mul_iff_left₀ (a0_pos S)]

/-- **A layer collar in lattice units**: the width is `5 L^{j+1}` lattice steps. -/
theorem hasLayerCollar_iff {W : Set Fine} {j : ℕ} {I : Set Fine} :
    HasLayerCollar S W j I ↔ 1 ≤ j ∧ I ⊆ W ∧ (∀ x ∈ I, S.toDomSeq.sc x ≤ j) ∧
      ∀ x ∈ I, ∀ y ∉ I, dinf x y ≤ 5 * S.L ^ (j + 1) → y ∈ W ∧ S.toDomSeq.sc y = j := by
  have h (x y : Fine) : dist (S.ef x) (S.ef y) ≤ 5 * sp S.L S.k (j + 1) ↔
      dinf x y ≤ 5 * S.L ^ (j + 1) := by
    rw [dist_ef_le_mul_sp_iff]
    exact_mod_cast Iff.rfl
  simp only [← h]
  exact ⟨fun h ↦ ⟨h.one_le, h.subset, h.sc_le, h.mem_and_sc_eq⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

open Classical in
/-- The sites within `r a_j` of the set `I`. -/
def nearSites (S : SeqDom) (j : ℕ) (I : Set (Site (SequenceAverages.N0 S))) (r : ℝ) :
    Finset (Site (SequenceAverages.N0 S)) :=
  {y | ∃ x ∈ I, dist (S.ef x) (S.ef y) ≤ r * sp S.L S.k j}

theorem mem_nearSites {j : ℕ} {I : Set Fine} {r : ℝ} {y : Fine} :
    y ∈ nearSites S j I r ↔ ∃ x ∈ I, dist (S.ef x) (S.ef y) ≤ r * sp S.L S.k j := by
  simp [nearSites]

/-- The sites within `r a_j` of a set, in lattice units. -/
theorem mem_nearSites_natCast_iff {j : ℕ} {I : Set Fine} {r : ℕ} {y : Fine} :
    y ∈ nearSites S j I r ↔ ∃ x ∈ I, dinf x y ≤ r * S.L ^ j := by
  simp only [mem_nearSites, dist_ef_le_mul_sp_iff]
  exact_mod_cast Iff.rfl

open Classical in
/-- The sites outside the set `I` within `r a_j` of it. -/
def collarSites (S : SeqDom) (j : ℕ) (I : Set (Site (SequenceAverages.N0 S))) (r : ℝ) :
    Finset (Site (SequenceAverages.N0 S)) :=
  {y ∈ nearSites S j I r | y ∉ I}

theorem mem_collarSites {j : ℕ} {I : Set Fine} {r : ℝ} {y : Fine} :
    y ∈ collarSites S j I r ↔ y ∈ nearSites S j I r ∧ y ∉ I := by
  simp [collarSites]

/-- The function which is `1` within the distance `3 a_j` of the set `I`, vanishes outside the
distance `6 a_j`, and is linear in the distance between.  For `I = ∅` it is `1` everywhere, as
`Metric.infDist` is `0` there. -/
def regionCutoff (S : SeqDom) (j : ℕ) (I : Set (Site (SequenceAverages.N0 S)))
    (y : Site (SequenceAverages.N0 S)) : ℝ :=
  max 0 (min 1 (2 - Metric.infDist (S.ef y) (S.ef '' I) / (3 * sp S.L S.k j)))

theorem regionCutoff_mem_Icc (j : ℕ) (I : Set Fine) (y : Fine) :
    regionCutoff S j I y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem regionCutoff_eq_one {j : ℕ} {I : Set Fine} {y : Fine} (hy : y ∈ nearSites S j I 3) :
    regionCutoff S j I y = 1 := by
  obtain ⟨x, hx, hd⟩ := mem_nearSites.1 hy
  have hs : 0 < sp S.L S.k j := Lattices.sp_pos S.Lpos _
  have h1 : Metric.infDist (S.ef y) (S.ef '' I) ≤ 3 * sp S.L S.k j :=
    (Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem S.ef hx)).trans
      ((dist_comm _ _).trans_le hd)
  have h2 : Metric.infDist (S.ef y) (S.ef '' I) / (3 * sp S.L S.k j) ≤ 1 :=
    (div_le_one (by positivity)).2 h1
  rw [regionCutoff, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem mem_nearSites_of_regionCutoff_ne_zero {j : ℕ} {I : Set Fine} (hI : I.Nonempty) {y : Fine}
    (hy : regionCutoff S j I y ≠ 0) : y ∈ nearSites S j I 6 := by
  have hs : 0 < sp S.L S.k j := Lattices.sp_pos S.Lpos _
  have h1 : Metric.infDist (S.ef y) (S.ef '' I) < 6 * sp S.L S.k j := by
    by_contra h
    refine hy (max_eq_left ((min_le_right _ _).trans ?_))
    have : 2 ≤ Metric.infDist (S.ef y) (S.ef '' I) / (3 * sp S.L S.k j) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [not_lt.1 h]
    linarith
  obtain ⟨_, ⟨x, hx, rfl⟩, hd⟩ := (Metric.infDist_lt_iff (hI.image _)).1 h1
  exact mem_nearSites.2 ⟨x, hx, (dist_comm _ _).trans_le hd.le⟩

theorem abs_regionCutoff_add_unit_sub_le (j : ℕ) (I : Set Fine) (y : Fine) (i : Fin 4) :
    |regionCutoff S j I (y + unit _ i) - regionCutoff S j I y| ≤ a0 S / sp S.L S.k j := by
  have hs : 0 < sp S.L S.k j := Lattices.sp_pos S.Lpos _
  have h1 := (Metric.lipschitz_infDist_pt (S.ef '' I)).dist_le_mul (S.ef (y + unit _ i)) (S.ef y)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_comm] at h1
  have h2 := h1.trans (WalkFamilies.dist_ef_add_unit' y i)
  rw [regionCutoff, regionCutoff, max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ (0 : ℝ)).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos (by positivity : 0 <
    3 * sp S.L S.k j), abs_sub_comm, div_le_div_iff₀ (by positivity) hs]
  nlinarith [a0_pos S]

namespace HasLayerCollar

variable {W : Set (Site (SequenceAverages.N0 S))} {j : ℕ} {I : Set (Site (SequenceAverages.N0 S))}

theorem mem_and_sc_eq_of_mem_collarSites (h : HasLayerCollar S W j I) {y : Fine} {r : ℝ}
    (hr : r ≤ 15) (hy : y ∈ collarSites S j I r) : y ∈ W ∧ S.toDomSeq.sc y = j := by
  obtain ⟨hy, hyI⟩ := mem_collarSites.1 hy
  obtain ⟨x, hx, hd⟩ := mem_nearSites.1 hy
  have hs : 0 < sp S.L S.k j := Lattices.sp_pos S.Lpos _
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  refine h.mem_and_sc_eq x hx y hyI (hd.trans ?_)
  rw [SeqDom.sp_succ]
  nlinarith

theorem mem_and_sc_le_of_mem_nearSites (h : HasLayerCollar S W j I) {y : Fine} {r : ℝ}
    (hr : r ≤ 15) (hy : y ∈ nearSites S j I r) : y ∈ W ∧ S.toDomSeq.sc y ≤ j := by
  by_cases hyI : y ∈ I
  · exact ⟨h.subset hyI, h.sc_le y hyI⟩
  · exact (h.mem_and_sc_eq_of_mem_collarSites hr (mem_collarSites.2 ⟨hy, hyI⟩)).imp_right Eq.le

/-- The two ends of a bond of the layers are at most `3a_c/2` from every site of its blocks. -/
theorem _root_.CoreLean.RetainedVariational.dist_ends_le (c : LBond S) {x : Fine}
    (hx : S.ef x ∈ S.blocks c.1.1 c.1.2.1 c.1.2.2) :
    dist (S.ef x) c.1.2.1 ≤ 3 / 2 * c.ac ∧
      dist (S.ef x) (S.bend c.1.1 c.1.2.1 c.1.2.2) ≤ 3 / 2 * c.ac := by
  have hb := S.dist_bend c.1.1 c.1.2.1 c.1.2.2
  have hs := c.ac_pos
  change dist _ _ ≤ c.ac at hb
  obtain hx | hx := hx
  · have h1 : _ ≤ c.ac / 2 := S.mem_Δ_dist hx
    exact ⟨by linarith, (dist_triangle _ c.1.2.1 _).trans (by linarith)⟩
  · have h1 : _ ≤ c.ac / 2 := S.mem_Δ_dist hx
    rw [dist_comm] at hb
    exact ⟨(dist_triangle _ (S.bend c.1.1 c.1.2.1 c.1.2.2) _).trans (by linarith), by linarith⟩

/-- The first end of a bond of the layers lies in its blocks. -/
theorem _root_.CoreLean.RetainedVariational.ef_initialFine_mem_blocks (c : LBond S) :
    S.ef (initialFine S c) ∈ S.blocks c.1.1 c.1.2.1 c.1.2.2 := by
  refine Or.inl (S.mem_Δy.2 ?_)
  rw [ef_initialFine]
  refine ⟨?_, T_zero_of_mem S c.2.2.1⟩
  rw [Δ, mem_cell, sub_self, norm_zero]
  exact div_nonneg (Lattices.sp_pos S.Lpos _).le (by norm_num)

/-- **The bonds of the layers near a region with a layer collar** (Core `lem:layer-bonds`(ii)): a
bond of the layers whose blocks contain a site within `8 a_j` of the region has a scale of at most
`j`. -/
theorem scale_le (h : HasLayerCollar S W j I) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (c : LBond S)
    {x : Fine} (hx : x ∈ nearSites S j I 8) (hxc : S.ef x ∈ S.blocks c.1.1 c.1.2.1 c.1.2.2) :
    c.1.1 ≤ j := by
  obtain ⟨x₀, hx₀, hd⟩ := mem_nearSites.1 hx
  have hs : 0 < sp S.L S.k j := Lattices.sp_pos S.Lpos _
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hsc := (h.mem_and_sc_le_of_mem_nearSites (by norm_num) hx).2
  have hends := dist_ends_le c hxc
  have hcL : S.IsLayerBond c.1.1 c.1.2.1 c.1.2.2 := by
    simpa only [SeqDom.IsLayerBond, bend_eq_step] using c.2.2
  have hle' : c.1.1 ≤ j + 1 := by
    have h1 := (S.layer_bonds_ii_scale hRM hcL hxc (j' := j) fun h2 ↦
      absurd ((S.toDomSeq.mem_iff x (j + 1)).1 (S.mem_toDomSeq_Ω.2 h2)) (by omega)).1
    omega
  -- the points of the fine lattice near `x` do not lie in `Ω_{j+1}`
  have key : ∀ p ∈ S.TL 0, dist (S.ef x) p ≤ 3 / 2 * c.ac → p ∉ S.Ω (j + 1) := by
    intro p hp hxp hpΩ
    have h2 := S.toDomSeq.mem_iff (crd S 0 p) (j + 1)
    rw [S.mem_toDomSeq_Ω, ef_crd0 S hp] at h2
    have h3 := h2.1 hpΩ
    by_cases hpI : crd S 0 p ∈ I
    · have := h.sc_le _ hpI
      omega
    · have h1 := (h.mem_and_sc_eq x₀ hx₀ _ hpI (by
        rw [ef_crd0 S hp]
        have h4 := S.sp_mono hle'
        rw [LBond.ac] at hxp
        refine (dist_triangle _ (S.ef x) _).trans ((add_le_add hd hxp).trans ?_)
        rw [SeqDom.sp_succ] at h4 ⊢
        nlinarith)).2
      omega
  by_contra hne
  have h3 : c.1.1 = j + 1 := by omega
  obtain h4 | h4 := hcL.2.1
  · exact key _ (T_zero_of_mem S c.2.2.1) hends.1 (h3 ▸ h4)
  · exact key _ (T_zero_of_mem S (S.bend_mem c.2.2.1 _)) hends.2 (by rwa [← h3])

/-- **The ends of a bond of a scale `i < j` near the region lie in the region**, as they belong to
the layers of at most `i`. -/
theorem crd_mem_of_scale_lt (h : HasLayerCollar S W j I) (c : LBond S) (hc : c.1.1 < j) {x : Fine}
    (hx : x ∈ I) : (dist (S.ef x) c.1.2.1 ≤ 5 * sp S.L S.k (j + 1) → initialFine S c ∈ I) ∧
      (dist (S.ef x) (S.bend c.1.1 c.1.2.1 c.1.2.2) ≤ 5 * sp S.L S.k (j + 1) →
        crd S 0 (S.bend c.1.1 c.1.2.1 c.1.2.2) ∈ I) := by
  have hcL : S.IsLayerBond c.1.1 c.1.2.1 c.1.2.2 := by
    simpa only [SeqDom.IsLayerBond, bend_eq_step] using c.2.2
  have key : ∀ p ∈ S.TL 0, p ∉ S.Ω (c.1.1 + 1) → dist (S.ef x) p ≤ 5 * sp S.L S.k (j + 1) →
      crd S 0 p ∈ I := by
    intro p hp hpΩ hd
    by_contra hpI
    have h1 := (h.mem_and_sc_eq x hx _ hpI (by rwa [ef_crd0 S hp])).2
    refine hpΩ ?_
    rw [← ef_crd0 S hp, ← S.mem_toDomSeq_Ω, S.toDomSeq.mem_iff]
    omega
  exact ⟨key _ (T_zero_of_mem S c.2.2.1) hcL.2.2.1,
    key _ (T_zero_of_mem S (S.bend_mem c.2.2.1 _)) hcL.2.2.2⟩

/-- **The averages at a bond whose blocks meet the region read the data at such bonds only** (Core
`eq:constraint-field`): the bonds of a finer layer which they read lie in the region. -/
theorem exists_mem_of_uses (h : HasLayerCollar S W j I) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    {c c' : LBond S} (hc : ∃ x ∈ I, S.ef x ∈ S.blocks c.1.1 c.1.2.1 c.1.2.2)
    (hcc' : criticalRegularConstraintUses S c c') :
    ∃ x ∈ I, S.ef x ∈ S.blocks c'.1.1 c'.1.2.1 c'.1.2.2 := by
  obtain ⟨x, hx, hxc⟩ := hc
  have hs : 0 < sp S.L S.k j := Lattices.sp_pos S.Lpos _
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have h1 := h.scale_le hRM c (mem_nearSites.2 ⟨x, hx, by rw [dist_self]; positivity⟩) hxc
  have h2 := (critical_regular_constraint_use_distance S c c' hcc').1
  have h3 := (dist_ends_le c hxc).1
  have h4 : sp S.L S.k c.1.1 ≤ sp S.L S.k j := S.sp_mono h1
  obtain rfl | ⟨n, hn, hn', -⟩ := hcc'
  · exact ⟨x, hx, hxc⟩
  · rw [LBond.scale] at hn hn' h2
    rw [LBond.ac] at h3
    refine ⟨_, (h.crd_mem_of_scale_lt c' (by omega) hx).1 ?_, ef_initialFine_mem_blocks c'⟩
    rw [SeqDom.sp_succ]
    rw [dist_comm] at h2
    nlinarith [dist_triangle (S.ef x) c.1.2.1 c'.1.2.1]

/-- **The bonds of the layers in the collar** (Core `lem:layer-bonds`(ii)): a bond of the layers
whose blocks contain a site within `8 a_j` of the region and no site of the region has the scale
`j`. -/
theorem scale_eq (h : HasLayerCollar S W j I) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (c : LBond S)
    {x : Fine} (hx : x ∈ nearSites S j I 8) (hxc : S.ef x ∈ S.blocks c.1.1 c.1.2.1 c.1.2.2)
    (hcI : ∀ x ∈ I, S.ef x ∉ S.blocks c.1.1 c.1.2.1 c.1.2.2) : c.1.1 = j := by
  have hle := h.scale_le hRM c hx hxc
  refine hle.antisymm (not_lt.1 fun hlt ↦ ?_)
  obtain ⟨x₀, hx₀, hd⟩ := mem_nearSites.1 hx
  have hs : 0 < sp S.L S.k j := Lattices.sp_pos S.Lpos _
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  refine hcI _ ((h.crd_mem_of_scale_lt c hlt hx₀).1 ?_) (ef_initialFine_mem_blocks c)
  have h3 := (dist_ends_le c hxc).1
  have h4 : sp S.L S.k c.1.1 ≤ sp S.L S.k j := S.sp_mono hle
  rw [LBond.ac] at h3
  rw [SeqDom.sp_succ]
  nlinarith [dist_triangle (S.ef x₀) (S.ef x) c.1.2.1]

/-- **The number of the bonds of the layers in the collar**: at most four for every block of the
side `a_j` near the region and outside it. -/
theorem card_mul_le (h : HasLayerCollar S W j I) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    {s : Finset (LBond S)}
    (hs : ∀ c ∈ s, (∃ x ∈ nearSites S j I 6, S.ef x ∈ S.blocks c.1.1 c.1.2.1 c.1.2.2) ∧
      ∀ x ∈ I, S.ef x ∉ S.blocks c.1.1 c.1.2.1 c.1.2.2) :
    #s * (S.L ^ j) ^ 4 ≤ #(collarSites S j I 8) * 4 := by
  classical
  have hsj : ∀ c ∈ s, c.1.1 = j := fun c hc ↦ by
    obtain ⟨⟨x, hx, hxc⟩, hcI⟩ := hs c hc
    obtain ⟨x₀, hx₀, hd⟩ := mem_nearSites.1 hx
    refine h.scale_eq hRM c (mem_nearSites.2 ⟨x₀, hx₀, hd.trans ?_⟩) hxc hcI
    have : 0 < sp S.L S.k j := Lattices.sp_pos S.Lpos _
    linarith
  refine card_mul_le_card_mul (fun c x ↦ x ∈ Blk S.toDomSeq j (initialFine S c)) (fun c hc ↦ ?_)
    fun x _ ↦ ?_
  · have hcj := hsj c hc
    have hlat : InLat S.L j (initialFine S c) := hcj ▸ initialFine_inLat S c
    have hjk : j ≤ S.k := hcj ▸ c.2.1
    rw [← card_Blk_j S hjk hlat]
    refine card_le_card fun y hy ↦ (mem_bipartiteAbove _).2 ⟨?_, hy⟩
    obtain ⟨⟨x, hx, hxc⟩, hcI⟩ := hs c hc
    obtain ⟨x₀, hx₀, hd⟩ := mem_nearSites.1 hx
    have h1 := (dist_ends_le c hxc).1
    have h2 := S.mem_Δ_dist ((mem_Blk_iff S hjk hlat y).1 hy)
    rw [ef_initialFine, dist_comm] at h2
    have h3 : c.ac = sp S.L S.k j := by rw [LBond.ac, hcj]
    rw [h3] at h1
    refine mem_collarSites.2 ⟨mem_nearSites.2 ⟨x₀, hx₀, ?_⟩, fun hyI ↦ hcI y hyI ?_⟩
    swap
    · have h4 := (mem_Blk_iff S hjk hlat y).1 hy
      rw [ef_initialFine, ← hcj] at h4
      exact Or.inl h4
    linarith [dist_triangle (S.ef x₀) (S.ef x) (S.ef y),
      dist_triangle (S.ef x) c.1.2.1 (S.ef y)]
  · refine (card_le_card_of_injOn (t := (univ : Finset (Fin 4))) (fun c ↦ c.1.2.2)
      (fun _ _ ↦ mem_coe.2 (mem_univ _)) ?_).trans_eq (by simp)
    intro c hc c' hc' hcc
    obtain ⟨hc1, hc2⟩ := (mem_bipartiteBelow _).1 hc
    obtain ⟨hc1', hc2'⟩ := (mem_bipartiteBelow _).1 hc'
    have h1 : initialFine S c = initialFine S c' :=
      ((mem_filter.1 hc2).2).symm.trans (mem_filter.1 hc2').2
    have h2 : c.1.2.1 = c'.1.2.1 := by rw [← ef_initialFine, h1, ef_initialFine]
    exact Subtype.ext (Prod.ext ((hsj c hc1).trans (hsj c' hc1').symm) (Prod.ext h2 hcc))

end HasLayerCollar

end CoreLean.RetainedVariational
