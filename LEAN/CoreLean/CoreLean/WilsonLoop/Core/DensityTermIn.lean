module

public import CoreLean.WilsonLoop.Core.DensityTermStep
public import CoreLean.WilsonLoop.Core.RelicLayer

@[expose] public section

/-!
# The old terms of a density satisfy the conditions of a step

Core, `prop:boundary-potentials-pairs`, `cor:boundary-membership`. The sets of an old boundary or relic term lie in the sets of the arguments of a step, and its radii and anchors are
those which `OldTerm.isGoodAt` asks for. The numbers of the step enter through `StepMoveNums`.

* `StepMoveNums`: the numbers of the moves against the radii of the density, for all scales `j ≤ n`.
* `CoreTerm.anchorSites`: the sites at which the anchor condition of a region is read.
* `CoreTerm.IsDensityTerm.oldTerm_anchor_block`: the block at an anchor of a region of the scale `m` has the order `m` and lies near the region of the large fields.
* `CoreTerm.IsDensityTerm.oldTerm_inStep`: the conditions of a step.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

/-- **The numbers of the moves of a step against the radii of a density** (Core, `prop:boundary-potentials-pairs`, `eq:boundary-membership-anchors`): the forms have numbers less than `t_*`,
and less than `t_*E` near the region of the large fields; `c₀`, `C₀` are the numbers of the moves, and `θ^mv_m` is the number of the anchor condition at the scale `m`. -/
structure StepMoveNums (c : DensityConstants C G) (n : ℕ) (c₀ C₀ ts E : ℝ) (θmv : ℕ → ℝ) : Prop where
  C_nonneg : 0 ≤ C₀
  ts_nonneg : 0 ≤ ts
  ts_le : ts ≤ c₀
  E_pos : 0 < E
  E_le_half : E ≤ 1 / 2
  field_le : ∀ i, c.boundaryFieldRadius i ≤ 1 / 16
  rotation_pos : ∀ i, 1 ≤ i → i ≤ n + 1 → 0 < c.rotationRadius i
  rotation_le : ∀ i, 1 ≤ i → i ≤ n → 16 * (C₀ * (ts / (C.L : ℝ) ^ (n - i))) ≤ c.rotationRadius i * 2⁻¹ ^ (n - i)
  move_le : ∀ i, i + 1 ≤ n → 8 * (C₀ * (ts * E / (C.L : ℝ) ^ (n - (i + 1)))) ≤ 3 * (c.boundaryFieldRadius (i + 1) * 2⁻¹ ^ (n + 1 - (i + 1)))
  anchor_move_le : ∀ m, 1 ≤ m → m ≤ n → 8 * (ts * E) * (4 / (C.L : ℝ)) ^ (n - m) ≤ θmv m
  anchor_pos : ∀ m, 1 ≤ m → m ≤ n → 0 < C.anchorConst * c.collection.ρ₂ m
  anchor_le_one : ∀ m, 1 ≤ m → m ≤ n → C.anchorConst * c.collection.ρ₂ m ≤ 1
  anchor_rotation_le : ∀ m, 1 ≤ m → m ≤ n → 4 * (C₀ * (ts * E / (C.L : ℝ) ^ (n - m))) ≤ 7 / 8 * (C.anchorConst * c.collection.ρ₂ m) * 2⁻¹ ^ (n - m)

variable {R₀ : ℕ} [NeZero R₀]

namespace CoreTerm

variable {t : CoreTerm C G n} {c : DensityConstants C G} {D : DomainSeq C.toScales C.eM C.eM_le_mT R₀} {hn1 : n + 1 ≤ C.k}
  {Dc : DensityCouplings N C} {Sp : DensitySpaces N C} {lam : ℝ} {Ωb : ℕ → Finset (Site (SequenceAverages.N0 D.toSeqDom))}
  {i : FinerIdx (S := D.toSeqDom) (Nat.le_of_succ_le hn1) ⊕ {r // r ∈ t.label.relics}}

/-- **The sites at which the anchor condition of a region `(X, m)` is read**: those at a distance of at most `D_aa_m` from an anchor. -/
def anchorSites (D : DomainSeq C.toScales C.eM C.eM_le_mT R₀) (Da : ℕ) (q : ℕ × Finset (Site C.size)) : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT)) :=
  {z | ∃ y ∈ C.relicAnchors q, dist z (D.toSeqDom.ef (y.cast D.size_eq_N0)) ≤ ((Da * C.L ^ q.1 : ℕ) : ℝ) * a0 D.toSeqDom}

/-- The anchors of a region `q` in the support of the label, on the lattice of the sequence. -/
def oldAnchors (t : CoreTerm C G n) (D : DomainSeq C.toScales C.eM C.eM_le_mT R₀) (q : ℕ × Finset (Site C.size)) : Finset (Site (SequenceAverages.N0 D.toSeqDom)) :=
  (C.relicAnchors q ∩ t.label.support).image (Site.cast D.size_eq_N0)

/-- The regions of an old term are relic regions of the label, and their scales are at most that of the term. -/
theorem mem_oldRegions_relics {q : ℕ × Finset (Site C.size)} (hq : q ∈ t.oldRegions D (Nat.le_of_succ_le hn1) i) :
    q ∈ t.label.relics ∧ q.1 ≤ (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).j := by
  rcases i with i | r
  · have h1 := t.label.mem_nearRelics.1 hq
    exact ⟨h1.1, h1.2.1⟩
  · obtain rfl := Finset.mem_singleton.1 hq
    exact ⟨r.2, le_rfl⟩

omit [NeZero N] [CompactSpace G.carrier] in
/-- An anchor of a region of the scale `m` has a distance of at most `a_m` from the region of the large fields. -/
theorem exists_Z_near_anchor {q : ℕ × Finset (Site C.size)} (hq : q ∈ t.label.relics) {y : Site C.size} (hy : y ∈ C.relicAnchors q) :
    ∃ z ∈ t.label.Z n, dinf y z ≤ C.L ^ q.1 := by
  rw [CubeSystem.relicAnchors, dite_eq_left (t.label.relic_scale_le_k hq)] at hy
  obtain ⟨-, -, x, hx, hyx⟩ := Finset.mem_filter.1 hy
  exact ⟨x, t.label.Z_mono (t.label.relic_scale q hq).2 (Finset.mem_compl.2 (Finset.disjoint_left.1 (t.label.relic_disjoint_Λ q hq) hx)), hyx⟩

/-- **The block at an anchor of a region of the scale `m`** has the order `m`, and it lies in the part of the blocks of the term near the region of the large fields. -/
theorem IsDensityTerm.oldTerm_anchor_block (h : t.IsDensityTerm c Dc Sp) (hT : oldSeq D.toSeqDom n = t.label.toDomainSeq.toSeqDom) {hL : 15 ≤ C.L}
    {hR : 11 ≤ C.R (n + 1)} {hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) (D.Ω (n + 1)) (t.label.Z n)} (hi : i ∈ TermAction.bdSet t.label D (Nat.le_of_succ_le hn1))
    {q : ℕ × Finset (Site C.size)} (hq : q ∈ t.label.relics) {y : Site C.size} (hy : y ∈ C.relicAnchors q)
    (hys : y.cast D.size_eq_N0 ∈ (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).B.support (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).X) :
    ∃ p : BPt (oldSeq D.toSeqDom n), p.val.1 = q.1 ∧ (oldSeq D.toSeqDom n).ef (y.cast D.size_eq_N0) ∈ (oldSeq D.toSeqDom n).Δy p.val ∧
      ∀ z : Site (SequenceAverages.N0 D.toSeqDom), D.toSeqDom.ef z ∈ (oldSeq D.toSeqDom n).Δy p.val → z ∈ fineSet D.toSeqDom (h.bdTerm hn1 hL hR hΩ i).inner := by
  have hmem := mem_determiningBlockOfFine (oldSeq D.toSeqDom n) (y.cast D.size_eq_N0)
  refine ⟨determiningBlockOfFine (oldSeq D.toSeqDom n) (y.cast D.size_eq_N0), ?_, hmem, fun z hz => ?_⟩
  · obtain ⟨h1, h2⟩ := t.formation.anchor_layer hq hy
    have key : ∀ (T : SeqDom) (_ : T = t.label.toDomainSeq.toSeqDom) (e₀ : C.size = SequenceAverages.N0 T), (determiningBlockOfFine T (y.cast e₀)).val.1 = q.1 := by
      rintro T rfl e₀
      rw [t.label.toDomainSeq.determiningBlockOfFine_scale y]
      refine le_antisymm (not_lt.1 fun h3 => h2 ?_) ((t.label.toDomainSeq.toDomSeq.mem_iff y q.1).1 (Finset.mem_coe.2 h1))
      exact Finset.mem_coe.1 ((t.label.toDomainSeq.toDomSeq.mem_iff y (q.1 + 1)).2 h3)
    exact key _ hT D.size_eq_N0
  · obtain ⟨z, rfl⟩ := exists_cast_eq D z
    have hp : determiningBlockOfFine (oldSeq D.toSeqDom n) (y.cast D.size_eq_N0) ∈ (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).𝔅 := ⟨_, hys, hmem⟩
    have b1 := h.mem_bdTerm_dom (hn1 := hn1) (hL := hL) (hR := hR) (hΩ := hΩ) (c := c) (lam := lam) (Ωb := Ωb) hi (y := z) (mem_blockSet hp hz)
    obtain ⟨y', hy', b2⟩ := DomainSeq.dinf_le_of_mem_blockHull (DomainSeq.mem_blockHull_of_mem_Δy _ (Finset.mem_singleton_self y) hmem hz)
    obtain rfl := Finset.mem_singleton.1 hy'
    obtain ⟨x, hx, hyx⟩ := exists_Z_near_anchor hq hy
    change D.toSeqDom.ef (z.cast D.size_eq_N0) ∈ (h.bdTerm hn1 hL hR hΩ i).inner
    rw [h.bdTerm_eq hi] at b1 ⊢
    rw [DomainSeq.ef_cast_eq_emb] at b1 ⊢
    have h3 : C.L ^ q.1 ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos (t.label.relic_scale q hq).2
    have h4 := Label.pow_le_reach (C := C) (n := n)
    exact Scales.emb_mem_toTorus.2 (Finset.mem_filter.2 ⟨Scales.emb_mem_toTorus.1 b1, y', ⟨x, hx, by omega⟩, b2⟩)

/-- **The sites of the domain of an old term near the sites at which an anchor condition is read** lie in the part of its blocks near the region of the large fields. -/
theorem IsDensityTerm.mem_inner_of_near_anchorSites (h : t.IsDensityTerm c Dc Sp) {hL : 15 ≤ C.L} {hR : 11 ≤ C.R (n + 1)}
    {hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) (D.Ω (n + 1)) (t.label.Z n)} (hi : i ∈ TermAction.bdSet t.label D (Nat.le_of_succ_le hn1))
    {Da : ℕ} (hDa : (Da + 3) * C.L ^ n ≤ 3 * Label.reach C n) {q : ℕ × Finset (Site C.size)} (hq : q ∈ t.label.relics) {z w : Tor (ellT D.toSeqDom.L D.toSeqDom.mT)}
    (hz : z ∈ anchorSites D Da q) (hw : w ∈ C.toScales.toTorus (t.oldSupport D (Nat.le_of_succ_le hn1) i ∩ t.label.support)) (hwz : dist w z ≤ 2 * a0 D.toSeqDom) :
    w ∈ (h.bdTerm hn1 hL hR hΩ i).inner := by
  obtain ⟨y, hy, hzy⟩ := hz
  obtain ⟨x, hx, hwx⟩ := Scales.mem_toTorus.1 hw
  have ha : 0 < a0 D.toSeqDom := a0_pos _
  have h1 : dist w (C.toScales.emb x) ≤ a0 D.toSeqDom / 2 := by
    have h : dist w (C.toScales.emb x) ≤ sp C.L C.k 0 / 2 := dist_le_of_mem_Δ (S := D.toSeqDom) hwx
    have hsp : sp C.L C.k 0 = a0 D.toSeqDom := by
      show (C.L : ℝ) ^ 0 * _ = _
      rw [pow_zero, one_mul]
      rfl
    rwa [hsp] at h
  have h2 : dist (D.toSeqDom.ef (x.cast D.size_eq_N0)) (D.toSeqDom.ef (y.cast D.size_eq_N0)) = (dinf x y : ℝ) * a0 D.toSeqDom := by
    rw [dist_ef_eq, dinf_cast]
  have h3 : dist (D.toSeqDom.ef (x.cast D.size_eq_N0)) (D.toSeqDom.ef (y.cast D.size_eq_N0)) ≤ a0 D.toSeqDom / 2 + 2 * a0 D.toSeqDom + ((Da * C.L ^ q.1 : ℕ) : ℝ) * a0 D.toSeqDom := by
    refine (dist_triangle4 _ w z _).trans (add_le_add_three ?_ hwz hzy)
    rw [dist_comm, DomainSeq.ef_cast_eq_emb]
    exact h1
  rw [h2] at h3
  have h4 : (dinf x y : ℝ) < ((Da * C.L ^ q.1 + 3 : ℕ) : ℝ) := by
    refine lt_of_mul_lt_mul_right (h3.trans_lt ?_) ha.le
    push_cast
    linarith only [ha]
  have h5 : dinf x y < Da * C.L ^ q.1 + 3 := by exact_mod_cast h4
  obtain ⟨u, hu, hyu⟩ := exists_Z_near_anchor hq hy
  have h6 : C.L ^ q.1 ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos (t.label.relic_scale q hq).2
  have h7 : Da * C.L ^ q.1 ≤ Da * C.L ^ n := Nat.mul_le_mul_left _ h6
  have h8 := dinf_triangle x y u
  have h9 : 1 ≤ C.L ^ n := Nat.pow_pos C.L_pos
  rw [h.bdTerm_eq hi]
  refine Scales.mem_toTorus.2 ⟨x, Finset.mem_filter.2 ⟨?_, x, ⟨u, hu, by rw [add_mul] at hDa; omega⟩, by rw [dinf_self]; exact Nat.zero_le _⟩, hwx⟩
  change x ∈ D.blockHull n ((h.termData hn1 hi).supp ∩ t.label.support)
  rw [h.termData_supp hi]
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, rfl⟩

/-- **An old term of a density satisfies the conditions of a step** (`prop:boundary-potentials-pairs`), with the radii of the density, the margin `λ` of its family, and the regions on whose
pending variables it depends. -/
theorem IsDensityTerm.oldTerm_inStep (h : t.IsDensityTerm c Dc Sp) (hM : (C.L + 9) * C.M₂ ≤ C.M) (hT : oldSeq D.toSeqDom n = t.label.toDomainSeq.toSeqDom) {hL : 15 ≤ C.L}
    {hR : 11 ≤ C.R (n + 1)} {hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) (D.Ω (n + 1)) (t.label.Z n)} (hi : i ∈ TermAction.bdSet t.label D (Nat.le_of_succ_le hn1))
    (hΩb : ∀ l ≤ n + 1, ∀ x : Site C.size, x.cast D.size_eq_N0 ∈ Ωb l ↔ x ∈ D.Ω l) (hlam : lam = 7 / 8 ∨ lam = 1)
    (hsh : (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).B.HasShapeAt G (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).X Ωb ⟨c.rotationRadius, lam, c.boundaryFieldRadius⟩
      (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).geo (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).Sd (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).ad
      (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).An)
    {c₀ C₀ ts E : ℝ} {θmv : ℕ → ℝ} (P : StepMoveNums c n c₀ C₀ ts E θmv) {Da : ℕ} (hDa : (Da + 3) * C.L ^ n ≤ 3 * Label.reach C n) :
    (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).InStep c₀ C₀ (C.toScales.toTorus (t.oldSupport D (Nat.le_of_succ_le hn1) i ∩ t.label.support)) (h.bdTerm hn1 hL hR hΩ i).dom
      (h.bdTerm hn1 hL hR hΩ i).inner ts E ⟨c.rotationRadius, lam, c.boundaryFieldRadius⟩ Ωb (fun q : {q // q ∈ t.oldRegions D (Nat.le_of_succ_le hn1) i} => t.oldAnchors D q.1)
      (fun q => q.1.1) (fun q => anchorSites D Da q.1) (fun q => θmv q.1.1)
      (fun q => lam * (C.anchorConst * c.collection.ρ₂ q.1.1) * 2⁻¹ ^ ((t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).j - q.1.1)) := by
  have hj : (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).j ≤ n := Nat.lt_succ_iff.1 (t.action.bdIdx t.label D (Nat.le_of_succ_le hn1) i).1.2
  have hrel : ∀ q : {q // q ∈ t.oldRegions D (Nat.le_of_succ_le hn1) i}, q.1 ∈ t.label.relics ∧ q.1.1 ≤ (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).j := fun q => mem_oldRegions_relics (hn1 := hn1) q.2
  have hq1 : ∀ q : {q // q ∈ t.oldRegions D (Nat.le_of_succ_le hn1) i}, 1 ≤ q.1.1 ∧ q.1.1 ≤ n := fun q => t.label.relic_scale _ (hrel q).1
  have hlam0 : 7 / 8 ≤ lam := by rcases hlam with rfl | rfl <;> norm_num
  have hlam1 : lam ≤ 1 := by rcases hlam with rfl | rfl <;> norm_num
  have hanc : ∀ q : {q // q ∈ t.oldRegions D (Nat.le_of_succ_le hn1) i}, t.oldAnchors D q.1 ⊆ (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).An := fun q =>
    Finset.image_subset_image (Finset.inter_subset_inter_right (Finset.subset_biUnion_of_mem C.relicAnchors q.2))
  exact {
    j_le := hj
    ts_le := P.ts_le
    E_pos := P.E_pos
    E_le_half := P.E_le_half
    radii := by
      obtain ⟨_, _, _, _, h1, -⟩ := hsh.shape
      exact h1.radii_valid
    field_le := P.field_le
    rotation_pos := P.rotation_pos
    domains := fun l hl y => by
      obtain ⟨x, rfl⟩ := exists_cast_eq D y
      have e : D.toSeqDom.ef (x.cast D.size_eq_N0) ∈ D.toSeqDom.Ω l ↔ x ∈ D.Ω l := by
        rw [D.ef_mem_toSeqDom_Ω, Site.cast_cast_symm]
      exact (hΩb l hl x).trans e.symm
    support_blocks := oldTerm_support_blocks (hn1 := hn1)
    bonds := fun l μ y hy => (h.oldTerm_bondBlocks (hn1 := hn1) hM hT (hL := hL) (hR := hR) (hΩ := hΩ) hi l.2 hy).1
    rotation_le := fun l l1 l2 => P.rotation_le l l1 (l2.trans hj)
    move_le := fun l hl => P.move_le l (hl.trans hj)
    one_le := fun q => (hq1 q).1
    le := fun q => (hq1 q).2
    near := fun q z hz w hw hd => h.mem_inner_of_near_anchorSites (hn1 := hn1) hi hDa (hrel q).1 hz hw hd
    anchor_move_le := fun q => P.anchor_move_le _ (hq1 q).1 (hq1 q).2
    anchor_mem := fun q y hy => hsh.anchors_subset (hanc q hy)
    anchors_subset := hanc
    block := fun q y hy => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact h.oldTerm_anchor_block (hn1 := hn1) hT hi (hrel q).1 (Finset.mem_inter.1 hx).1 (hsh.anchors_subset (hanc q hy))
    radius_pos := fun q => mul_pos (mul_pos (by linarith only [hlam0]) (P.anchor_pos _ (hq1 q).1 (hq1 q).2)) (by positivity)
    radius_le := fun q => by
      have h1 := P.anchor_pos _ (hq1 q).1 (hq1 q).2
      exact mul_le_one₀ (mul_le_one₀ hlam1 h1.le (P.anchor_le_one _ (hq1 q).1 (hq1 q).2)) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    anchor_rotation_le := fun q => by
      have h1 := P.anchor_pos _ (hq1 q).1 (hq1 q).2
      refine (P.anchor_rotation_le _ (hq1 q).1 (hq1 q).2).trans (mul_le_mul (mul_le_mul_of_nonneg_right hlam0 h1.le) ?_ (by positivity) (mul_nonneg (by linarith only [hlam0]) h1.le))
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le_sub_right hj _)
    admissible := fun r' hr' q hq y hy hyW => hr' ⟨q, hq⟩ _ (Finset.mem_image_of_mem _ (Finset.mem_inter.2 ⟨hy, hyW⟩)) }

end CoreTerm

end CoreLean.WilsonLoop

end
