module

public import CoreLean.RetainedVectorCommutator
public import CoreLean.SFVectorN
public import CoreLean.WalkConstrLocal2
public import CoreLean.WalkAsLocal

@[expose] public section

/-! Local geometry of the averaging boxes in the vector commutator. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SFBounds SmallFieldBlocks WalkBridge Set Finset

noncomputable section

variable {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Rphys" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

private theorem retained_vector_fine_cell_in_layer {i : ℕ} (hi : i + 1 ≤ S.k)
    {x : Fine} (hx : S.ef x ∈ S.Ω (i + 1)) {y : Tor (ellT S.L S.mT)} (hy : y ∈ S.TL i)
    (hxy : S.ef x ∈ Δ S.L S.k S.mT i y) : y ∈ S.Ω (i + 1) := by
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (S.Ω_eq_cells hi ▸ hx)
  have hsp : sp S.L S.k (i + 1) = (S.L : ℝ) * sp S.L S.k i := by
    simp only [sp, pow_succ', mul_assoc]
  have hz' : z ∈ Lat (ellT S.L S.mT) ((S.L : ℝ) * sp S.L S.k i) := by
    rw [← hsp]
    exact hz.1
  have hxz' : S.ef x ∈ cell ((S.L : ℝ) * sp S.L S.k i) z := by
    rw [← hsp]
    exact hxz
  have hy' : y ∈ Lat (ellT S.L S.mT) (sp S.L S.k i) := hy
  have hxy' : S.ef x ∈ cell (sp S.L S.k i) y := hxy
  have hsub := own_cell_subset S (m := 0) (d := 1) (n := i) (by omega) x
    (by simpa only [zero_add, pow_one] using hz')
    (by simpa only [zero_add, pow_one] using hxz')
    (by simpa only [pow_zero, Nat.cast_one, one_mul] using hy')
    (by simpa only [pow_zero, Nat.cast_one, one_mul] using hxy')
  have hcell : y ∈ Δ S.L S.k S.mT (i + 1) z := by
    unfold Δ
    rw [hsp]
    apply (show cell (sp S.L S.k i) y ⊆ cell ((S.L : ℝ) * sp S.L S.k i) z by
      simpa only [pow_zero, Nat.cast_one, one_mul, zero_add, pow_one] using hsub)
    exact Metric.mem_closedBall.mpr (by
      rw [dist_self]
      exact div_nonneg (Lattices.sp_pos S.Lpos i).le (by norm_num))
  rw [S.Ω_eq_cells hi]
  exact mem_iUnion₂.mpr ⟨z, hz, hcell⟩

private theorem retained_vector_constraint_box_data
    {q : ℕ × Fine × Fin 4} (hq : q ∈ QB S) {x : Fine} {κ : Fin 4}
    (hx : (x, κ) ∈ Bq S q.1 q.2.1 q.2.2) :
    S.IsLayerBond q.1 (S.ef q.2.1) q.2.2 ∧
      (S.ef x, κ) ∈ S.Bc q.1 (S.ef q.2.1) q.2.2 := by
  obtain ⟨i, y, ν⟩ := q
  have hq' := hq
  simp only [QB, mem_filter, mem_product, Finset.mem_range, Finset.mem_univ, true_and] at hq'
  obtain ⟨hi, hy, hLayer⟩ := hq'
  simp only [Bq, mem_filter, mem_product, Finset.mem_univ, true_and] at hx
  refine ⟨hLayer, (mem_Xc_iff S (by omega) hy ν x).1 hx.1, ?_⟩
  show S.bend 0 (S.ef x) κ ∈ _
  rw [← ef_add_unit]
  exact (mem_Xc_iff S (by omega) hy ν _).1 hx.2

/-- Fine-grid alignment excludes the smaller scale in the count of
averaging boxes through a bond. -/
theorem retained_vector_constraint_box_scale
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) {q : ℕ × Fine × Fin 4} (hq : q ∈ QB S)
    {x : Fine} {κ : Fin 4} (hx : (x, κ) ∈ Bq S q.1 q.2.1 q.2.2) :
    S.toDomSeq.sc x ≤ q.1 ∧ q.1 ≤ S.toDomSeq.sc x + 1 := by
  obtain ⟨hc, hbc⟩ := retained_vector_constraint_box_data hq hx
  have hsc : S.toDomSeq.sc x ≤ S.k := S.toDomSeq.sc_le x
  have hΩ := S.ef_mem_sc x
  have hxnot : S.ef x ∉ S.Ω (S.toDomSeq.sc x + 1) := by
    intro h
    have h' := (S.toDomSeq.mem_iff x _).1 (S.mem_toDomSeq_Ω.2 h)
    omega
  refine ⟨?_, (S.layer_bonds_iii_index hRM hsc hΩ hxnot hc hbc).2⟩
  by_contra! h
  have hi : q.1 + 1 ≤ S.k := by omega
  have hxΩ : S.ef x ∈ S.Ω (q.1 + 1) := S.Ω_anti (by omega) hΩ
  rcases hbc.1 with hxCell | hxCell
  · exact hc.2.2.1
      (retained_vector_fine_cell_in_layer hi hxΩ hc.1 ((S.mem_Δy).1 hxCell).1)
  · exact hc.2.2.2
      (retained_vector_fine_cell_in_layer hi hxΩ (S.bend_mem hc.1 _) ((S.mem_Δy).1 hxCell).1)

open scoped Classical in
/-- At most sixteen averaging boxes contain the fine bond. There are eight
choices for the direction and end at each of its two possible scales. -/
theorem retained_vector_constraint_box_count (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (x : Fine) (κ : Fin 4) :
    ((QB S).filter fun q => (x, κ) ∈ Bq S q.1 q.2.1 q.2.2).card ≤ 16 := by
  let i := S.toDomSeq.sc x
  let sh : ℕ → Fin 4 → Tor (ellT S.L S.mT) := fun j v =>
    Pi.single v ((sp S.L S.k j : ℝ) : AddCircle (ellT S.L S.mT))
  let f : Fin 2 × Fin 4 × Bool → ℕ × Tor (ellT S.L S.mT) × Fin 4 := fun q =>
    (i + q.1, if q.2.2 then S.cellPt (i + q.1) (S.ef x) - sh (i + q.1) q.2.1
      else S.cellPt (i + q.1) (S.ef x), q.2.1)
  let E := (QB S).filter fun q => (x, κ) ∈ Bq S q.1 q.2.1 q.2.2
  let embRow : ℕ × Fine × Fin 4 → ℕ × Tor (ellT S.L S.mT) × Fin 4 :=
    fun q => (q.1, S.ef q.2.1, q.2.2)
  have hinj : Set.InjOn embRow E := by
    intro q _ q' _ h
    simp only [embRow, Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext (emb_injective S.Lpos (N0_eq S) h.2.1) h.2.2)
  change E.card ≤ 16
  rw [← card_image_of_injOn hinj]
  apply (Finset.card_le_card (t := Finset.univ.image f) ?_).trans
    (Finset.card_image_le.trans (by simp))
  intro p hp
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
  obtain ⟨hq, hx⟩ := mem_filter.mp hq
  obtain ⟨hc, hbc⟩ := retained_vector_constraint_box_data hq hx
  obtain ⟨hlo, hhi⟩ := retained_vector_constraint_box_scale hRM hq hx
  have hn : q.1 - i < 2 := by dsimp only [i]; omega
  have he : i + (q.1 - i) = q.1 := by dsimp only [i]; omega
  have hki := hc.le_k
  rcases hbc.1 with hxCell | hxCell
  · refine mem_image.mpr ⟨(⟨q.1 - i, hn⟩, q.2.2, false), mem_univ _, ?_⟩
    simp only [f, he, Bool.false_eq_true, ite_false, embRow]
    rw [S.cellPt_eq hki (S.ef_mem_TL0 x) hc.1 ((S.mem_Δy).1 hxCell).1]
  · refine mem_image.mpr ⟨(⟨q.1 - i, hn⟩, q.2.2, true), mem_univ _, ?_⟩
    simp only [f, he, ite_true, embRow]
    rw [S.cellPt_eq hki (S.ef_mem_TL0 x) (S.bend_mem hc.1 _) ((S.mem_Δy).1 hxCell).1]
    simp [SeqDom.bend, sh]

/-- An averaging box that meets the support lies at a scale at most one
above the walk cube. All pairs of its sites lie in the two-spacing stencil. -/
theorem retained_vector_active_box_scale
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {q : (WalkBridge.toScales S hM hR).Idx}
    (hq : (WalkBridge.toDomains S hM hR).InD q)
    (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM) (hRM : 2 * (S.L : ℝ) ≤ Rphys)
    {w : ℕ × Fine × Fin 4} (hw : w ∈ QB S) {z : Fine}
    (hz : z ∈ Xc S w.1 w.2.1 w.2.2)
    (hNear : dist (S.ef z) (cubeC hM hR (q := q)) ≤ sM S q.1) :
    w.1 ≤ (q.1 : ℕ) + 1 := by
  let j := (q.1 : ℕ)
  let c := cubeC hM hR (q := q)
  have hs : 0 < sM S j := sM_pos j
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hSc := sc_le_of_near hM hR hq (show dist (S.ef z) c ≤ 10 * sM S j from by
    linarith only [hNear, hs])
  have hRow : w.1 ≤ j + 2 := by
    have hx := Xc_scale S hRM hw hz
    change S.toDomSeq.sc z ≤ j + 1 at hSc
    omega
  have hRoom : 2 * (S.L : ℝ)^w.1 * a0 S ≤ sM S j := by
    have hM' : 12 * (S.L : ℝ)^2 ≤ (S.L : ℝ)^S.mM := by exact_mod_cast hML
    have hStep : 2 * (S.L : ℝ)^2 ≤ (S.L : ℝ)^S.mM :=
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)).trans hM'
    have hη : 0 ≤ a0 S := (a0_pos S).le
    calc
      _ ≤ 2 * (S.L : ℝ)^(j + 2) * a0 S := by gcongr
      _ = 2 * (S.L : ℝ)^2 * ((S.L : ℝ)^j * a0 S) := by rw [pow_add]; ring
      _ ≤ (S.L : ℝ)^S.mM * ((S.L : ℝ)^j * a0 S) :=
        mul_le_mul_of_nonneg_right hStep (mul_nonneg (pow_nonneg (by linarith) _) hη)
      _ = _ := by simp only [sM, sp, Nat.cast_pow]
  have hEnd (w' : Fine) (hDom : S.ef w' ∈ S.Ω w.1)
      (hDist : Blocks.dinf z w' ≤ 2 * S.L ^ w.1) : w.1 ≤ j + 1 := by
    have hdz : dist (S.ef w') (S.ef z) = (Blocks.dinf z w' : ℝ) * a0 S := by
      rw [dist_comm, dist_eq_norm]
      exact norm_emb_sub S.Lpos (N0_eq S) z w'
    have hh : (Blocks.dinf z w' : ℝ) ≤ 2 * (S.L : ℝ)^w.1 := by exact_mod_cast hDist
    have hdc : dist (S.ef w') c ≤ 10 * sM S j := by
      have H := dist_triangle (S.ef w') (S.ef z) c
      rw [hdz] at H
      linarith only [H, hNear, hRoom, hs, mul_le_mul_of_nonneg_right hh (a0_pos S).le]
    have hb := sc_le_of_near hM hR hq hdc
    exact ((S.toDomSeq.mem_iff w' _).1 (S.mem_toDomSeq_Ω.2 hDom)).trans hb
  have hw' := hw
  simp only [QB, mem_filter, mem_product, Finset.mem_range, Finset.mem_univ, true_and] at hw'
  obtain ⟨_, _, hLayer⟩ := hw'
  obtain ⟨hLeft, hRight⟩ := dinf_Xc S hz
  rcases hLayer.2.1 with hMem | hMem
  · exact hEnd _ hMem hLeft
  · exact hEnd _ (by rwa [ef_ynext]) hRight

variable {N : ℕ} [NeZero N]
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-- A site with nonzero cutoff lies within two thirds of the cube radius. -/
theorem retained_vector_cutoff_active {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    {q : (WalkBridge.toScales S hM hR).Idx} {z : Fine}
    (hz : hWDir S hM hR hD q z ≠ 0) :
    dist (S.ef z) (cubeC hM hR (q := q)) < 2 / 3 * sM S q.1 := by
  by_contra! hfar
  apply hz (hWDir_support S hM hR hD q ?_)
  have he : PartitionUnity.dT (WalkBridge.toScales S hM hR).hℓ (WalkBridge.lift S z)
      (PartitionUnity.cen ((WalkBridge.toScales S hM hR).s q.1) q.2) =
      dist (S.ef z) (cubeC hM hR (q := q)) := by
    rw [dT_eq, dist_eq_norm]
    rfl
  rwa [he]

omit [NeZero N] in
/-- A box through a site that meets the cutoff support is entirely within
the commutator stencil at that site. -/
theorem retained_vector_active_box_stencil
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    {q : (WalkBridge.toScales S hM hR).Idx} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM) (hRM : 2 * (S.L : ℝ) ≤ Rphys)
    {w : ℕ × Fine × Fin 4} (hw : w ∈ QB S) {x z : Fine}
    (hx : x ∈ Xc S w.1 w.2.1 w.2.2) (hz : z ∈ Xc S w.1 w.2.1 w.2.2)
    (hCut : hWDir S hM hR hD q z ≠ 0) {v : Fine} (hv : v ∈ Xc S w.1 w.2.1 w.2.2) :
    v ∈ retainedVectorStencil q.1 x := by
  have hNear := retained_vector_cutoff_active hD hCut
  have hdb : dist (S.ef z) (cubeC hM hR (q := q)) ≤ sM S q.1 := by
    linarith only [hNear, sM_pos (S := S) q.1]
  have hSc := retained_vector_active_box_scale hM hR (inD_of_inDdir S hM hR hD hq)
    hML hRM hw hz hdb
  have hPow := Nat.pow_le_pow_right S.Lpos hSc
  rw [pow_succ'] at hPow
  change Blocks.dinf v x ≤ 2 * S.L * S.L ^ (q.1 : ℕ)
  exact (dinf_Xc_pair S hv hx).trans ((Nat.mul_le_mul_left 2 hPow).trans_eq (by ring))

/-- The commutator vanishes if the cutoff vanishes on the full physical
stencil. Only a box meeting the cutoff support can contribute. -/
theorem retained_vector_commutator_stencil_zero {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    {q : (WalkBridge.toScales S hM hR).Idx} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM) (hRM : 2 * (S.L : ℝ) ≤ Rphys)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (A : Forms) (μ : Fin 4) (x : Fine)
    (hZero : ∀ z ∈ retainedVectorStencil q.1 x, hWDir S hM hR hD q z = 0) :
    retainedVectorCommutator hG U (hWDir S hM hR hD q) A μ x = 0 := by
  let h := hWDir S hM hR hD q
  have hR2 : 2 ≤ 2 * S.L * S.L ^ (q.1 : ℕ) := by
    have hpow := Nat.one_le_pow (q.1 : ℕ) S.L S.Lpos
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 S.Lpos) hpow
  have hx : h x = 0 := hZero x (by
    change Blocks.dinf x x ≤ _
    rw [dinf_self'']; omega)
  have hbox (w : ℕ × Fine × Fin 4) (hw : w ∈ QB S)
      (hxw : (x, μ) ∈ Bq S w.1 w.2.1 w.2.2)
      (b : Fine × Fin 4) (hb : b ∈ Bq S w.1 w.2.1 w.2.2) : h b.1 = 0 := by
    by_contra hNz
    have hxX : x ∈ Xc S w.1 w.2.1 w.2.2 := (mem_filter.mp hxw).2.1
    have hbX : b.1 ∈ Xc S w.1 w.2.1 w.2.2 := (mem_filter.mp hb).2.1
    exact hNz (hZero _ (retained_vector_active_box_stencil hM hR hD hq hML hRM hw hxX hbX hNz hbX))
  change ((h x : ℝ) : ℂ) • Asop S hG U A μ x - Asop S hG U (HL h A) μ x = 0
  rw [hx, Complex.ofReal_zero, zero_smul, zero_sub, neg_eq_zero]
  refine Asop_zero_near S hG hn U _ x μ (fun ν z hz => ?_) (fun w hw hxw b hb => ?_)
  · have ht : h z = 0 := hZero z (hz.trans hR2)
    change ((h z : ℝ) : ℂ) • A ν z = 0
    rw [ht, Complex.ofReal_zero, zero_smul]
  · change ((h b.1 : ℝ) : ℂ) • A b.2 b.1 = 0
    rw [hbox w hw hxw b hb, Complex.ofReal_zero, zero_smul]

/-- The values of the physical commutator only depend on its stencil. -/
theorem retained_vector_commutator_stencil_congr {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    {q : (WalkBridge.toScales S hM hR).Idx} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM) (hRM : 2 * (S.L : ℝ) ≤ Rphys)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (A A' : Forms) (μ : Fin 4) (x : Fine)
    (hEq : ∀ ν z, z ∈ retainedVectorStencil q.1 x → A ν z = A' ν z) :
    retainedVectorCommutator hG U (hWDir S hM hR hD q) A μ x =
      retainedVectorCommutator hG U (hWDir S hM hR hD q) A' μ x := by
  let h := hWDir S hM hR hD q
  let K := retainedVectorCommutator hG U h
  let W := A - A'
  suffices e : K W μ x = 0 by
    simpa only [W, K, h, map_sub, Pi.sub_apply, sub_eq_zero] using e
  have hR2 : 2 ≤ 2 * S.L * S.L ^ (q.1 : ℕ) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 S.Lpos) (Nat.one_le_pow _ _ S.Lpos)
  have hW (ν : Fin 4) (z : Fine) (hz : z ∈ retainedVectorStencil q.1 x) : W ν z = 0 :=
    sub_eq_zero.mpr (hEq ν z hz)
  have hbox (w : ℕ × Fine × Fin 4) (hw : w ∈ QB S)
      (hxw : (x, μ) ∈ Bq S w.1 w.2.1 w.2.2) {b z : Fine}
      (hb : b ∈ Xc S w.1 w.2.1 w.2.2) (hz : z ∈ Xc S w.1 w.2.1 w.2.2)
      (hCut : h z ≠ 0) : b ∈ retainedVectorStencil q.1 x :=
    retained_vector_active_box_stencil hM hR hD hq hML hRM hw (mem_filter.mp hxw).2.1 hz hCut hb
  have hRight : Asop S hG U (HL h W) μ x = 0 := by
    apply Asop_zero_near S hG hn U
    · intro ν z hz
      change (h z : ℂ) • W ν z = 0
      rw [hW ν z (hz.trans hR2), smul_zero]
    · intro w hw hxw b hb
      change (h b.1 : ℂ) • W b.2 b.1 = 0
      by_cases hh : h b.1 = 0
      · rw [hh, Complex.ofReal_zero, zero_smul]
      · have hbX := (mem_filter.mp hb).2.1
        rw [hW b.2 _ (hbox w hw hxw hbX hbX hh), smul_zero]
  change (h x : ℂ) • Asop S hG U W μ x - Asop S hG U (HL h W) μ x = 0
  rw [hRight, sub_zero]
  by_cases hx : h x = 0
  · rw [hx, Complex.ofReal_zero, zero_smul]
  · have hLeft : Asop S hG U W μ x = 0 := by
      apply Asop_zero_near S hG hn U
      · exact fun ν z hz => hW ν z (hz.trans hR2)
      · intro w hw hxw b hb
        exact hW b.2 b.1 (hbox w hw hxw (mem_filter.mp hb).2.1 (mem_filter.mp hxw).2.1 hx)
    rw [hLeft, smul_zero]

end

end CoreLean.WalkLocal
