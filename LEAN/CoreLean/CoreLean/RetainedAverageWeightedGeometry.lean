import CoreLean.RetainedAverageWeightedStatement

/-! The two support scales and the distance across one layer-average box. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SmallFieldBlocks SFBounds Blocks
  BlockFormDirichlet BlockFormDirichlet.LayerBump Transports
open scoped Classical

noncomputable section

variable {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

private theorem retainedAverage_xc_bounds
    (hRM : 2 * (S.L : ℝ) ≤ RM) (c : LBond S) {x : Fine}
    (hx : x ∈ Xc S c.scale (initialFine S c) c.val.2.2) :
    S.toDomSeq.sc x ≤ c.scale ∧ c.scale ≤ S.toDomSeq.sc x + 1 := by
  let j := c.scale
  let z := initialFine S c
  let z' := ynext S j z c.val.2.2
  have hz : S.ef z ∉ S.Ω (j + 1) := by
    rw [ef_initialFine]
    exact c.property.2.2.2.1
  have hz' : S.ef z' ∉ S.Ω (j + 1) := by
    dsimp only [z']
    rw [ef_ynext, ef_initialFine]
    change S.bend j c.val.2.1 c.val.2.2 ∉ S.Ω (j + 1)
    rw [SFBounds.bend_eq_step]
    exact c.property.2.2.2.2
  have hOutside : x ∉ S.toDomSeq.Ω (j + 1) := by
    intro hm
    by_cases hj : j + 1 ≤ S.k
    · have hc := (S.toDomSeq.cells_succ hj x).1 hm
      change cen S.L j x ∈ S.toDomSeq.Ω (j + 1) at hc
      rcases Finset.mem_union.1 hx with h | h
      · have he : cen S.L j x = z := (Finset.mem_filter.1 h).2
        rw [he] at hc
        exact hz (S.mem_toDomSeq_Ω.1 hc)
      · have he : cen S.L j x = z' := (Finset.mem_filter.1 h).2
        rw [he] at hc
        exact hz' (S.mem_toDomSeq_Ω.1 hc)
    · rw [S.toDomSeq.Ω_empty (by simpa only [S.toDomSeq_k] using Nat.lt_of_not_ge hj)] at hm
      exact hm
  have hs : ¬ j + 1 ≤ S.toDomSeq.sc x :=
    fun h => hOutside ((S.toDomSeq.mem_iff x (j + 1)).2 h)
  exact ⟨by omega, Xc_scale S hRM (rowIndex_mem S c) hx⟩

/-- Fine first ends in a layer row are at the row's scale or the preceding scale. -/
theorem retainedAverage_support_scales
    (hRM : 2 * (S.L : ℝ) ≤ RM) (c : LBond S) {b : Fine × Fin 4}
    (hb : b ∈ layerAverageSupport S c) :
    S.toDomSeq.sc b.1 ≤ c.scale ∧ c.scale ≤ S.toDomSeq.sc b.1 + 1 :=
  retainedAverage_xc_bounds hRM c (Finset.mem_filter.1 hb).2.1

set_option maxHeartbeats 900000 in
/-- A fine bond belongs to at most eight support boxes at each of its
two possible layer scales. -/
theorem retainedAverage_support_card (hRM : 2 * (S.L : ℝ) ≤ RM) (x : Fine) (i : Fin 4) :
    (layerAveragesThrough S x i).card ≤ 16 := by
  classical
  let j := S.toDomSeq.sc x
  let f (q : Fin 2 × Fin 4 × Bool) : ℕ × Fine × Fin 4 :=
    let k := j + q.1
    let z := cen S.L k x
    (k, if q.2.2 then z - ((S.L ^ k : ℕ) : ZMod (SequenceAverages.N0 S)) •
      unit (SequenceAverages.N0 S) q.2.1 else z, q.2.1)
  let T : Finset (ℕ × Fine × Fin 4) := Finset.univ.image f
  have hRowInj : Function.Injective (rowIndex S) := by
    intro c p h
    apply Subtype.ext
    refine Prod.ext (congrArg (fun q : ℕ × Fine × Fin 4 => q.1) h) (Prod.ext ?_ ?_)
    · have he := congrArg (fun q : ℕ × Fine × Fin 4 => S.ef q.2.1) h
      simpa only [rowIndex, ef_initialFine] using he
    · exact congrArg (fun q : ℕ × Fine × Fin 4 => q.2.2) h
  rw [← Finset.card_image_of_injective _ hRowInj]
  refine (Finset.card_le_card (t := T) ?_).trans (Finset.card_image_le.trans (by simp))
  intro q hq
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hq
  have hb : (x,i) ∈ layerAverageSupport S c := (Finset.mem_filter.1 hc).2
  obtain ⟨h₁, h₂⟩ := retainedAverage_support_scales hRM c hb
  have h₁' : j ≤ c.scale := h₁
  have h₂' : c.scale ≤ j + 1 := h₂
  have hK : j + (c.scale - j) = c.scale := by omega
  have hFin : c.scale - j < 2 := by omega
  have hx : x ∈ Xc S c.scale (initialFine S c) c.val.2.2 := (Finset.mem_filter.1 hb).2.1
  rcases Finset.mem_union.1 hx with h | h
  · have he : cen S.L c.scale x = initialFine S c := (Finset.mem_filter.1 h).2
    refine Finset.mem_image.2 ⟨(⟨c.scale - j, hFin⟩, c.val.2.2, false), Finset.mem_univ _, ?_⟩
    simp [f, hK, he, rowIndex]
  · have he : cen S.L c.scale x = ynext S c.scale (initialFine S c) c.val.2.2 :=
      (Finset.mem_filter.1 h).2
    refine Finset.mem_image.2 ⟨(⟨c.scale - j, hFin⟩, c.val.2.2, true), Finset.mem_univ _, ?_⟩
    simp [f, hK, he, rowIndex, ynext]

private theorem retainedAverage_ynext_d1 (j : ℕ) (z : Fine) (i : Fin 4) :
    d1 (ynext S j z i) z ≤ S.L ^ j := by
  unfold d1
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · have h := cd_intCast_le (N := SequenceAverages.N0 S) ((S.L ^ j : ℕ) : ℤ)
    simpa [ynext, unit, smul_eq_mul] using h
  · intro k _ hk
    simp [ynext, unit, hk, smul_eq_mul, cd_zero]

set_option maxHeartbeats 1300000 in
/-- The physical block center of a support bond is within weighted
distance 8L of the initial end of its layer bond. -/
theorem retainedAverage_support_distance
    (hRM : 4 * (S.L : ℝ) ≤ RM) (c : LBond S) {b : Fine × Fin 4}
    (hb : b ∈ layerAverageSupport S c) :
    dB S ⟨bc S.toDomSeq b.1, bc_mem_detB S b.1⟩ (layerInitialCenter c) ≤ 8 * S.L := by
  let j := c.scale
  let z := initialFine S c
  let z' := ynext S j z c.val.2.2
  let x := b.1
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hLp : (0 : ℝ) < S.L := by positivity
  have hRML : S.L ≤ S.R * S.L ^ S.mM := by
    exact_mod_cast (show (S.L : ℝ) ≤ RM by linarith)
  have hz' : S.ef z' = c.val.2.1 + SequenceIndex.step S j c.val.2.2 := by
    dsimp only [z']
    rw [ef_ynext, ef_initialFine]
    change S.bend j c.val.2.1 c.val.2.2 = _
    exact SFBounds.bend_eq_step S j _ _
  have hz : S.ef z = c.val.2.1 := ef_initialFine S c
  have hAnchor : ∃ p : Fine, (p = z ∨ p = z') ∧ S.toDomSeq.sc p = j := by
    have hsc (p : Fine) (h₁ : S.ef p ∈ S.Ω j) (h₂ : S.ef p ∉ S.Ω (j + 1)) :
        S.toDomSeq.sc p = j := by
      have hi := (S.toDomSeq.mem_iff p j).1 (S.mem_toDomSeq_Ω.2 h₁)
      have ho : ¬ j + 1 ≤ S.toDomSeq.sc p :=
        fun h => h₂ (S.mem_toDomSeq_Ω.1 ((S.toDomSeq.mem_iff p (j + 1)).2 h))
      omega
    rcases c.property.2.2.1 with h | h
    · exact ⟨z, Or.inl rfl, hsc z (by simpa only [hz, j, LBond.scale] using h)
        (by simpa only [hz, j, LBond.scale] using c.property.2.2.2.1)⟩
    · exact ⟨z', Or.inr rfl, hsc z' (by simpa only [hz', j, LBond.scale] using h)
        (by simpa only [hz', j, LBond.scale] using c.property.2.2.2.2)⟩
  obtain ⟨p, hp, hpSc⟩ := hAnchor
  have hEnds (u v : Fine) (hu : u = z ∨ u = z') (hv : v = z ∨ v = z') :
      d1 u v ≤ S.L ^ j := by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · simp [d1, cd_zero]
    · rw [d1_comm]
      exact retainedAverage_ynext_d1 j z c.val.2.2
    · exact retainedAverage_ynext_d1 j z c.val.2.2
    · simp [d1, cd_zero]
  have hx : x ∈ Xc S j z c.val.2.2 := (Finset.mem_filter.1 hb).2.1
  have hpd (v : Fine) (hv : v = z ∨ v = z') (h : x ∈ Blk S.toDomSeq j v) :
      d1 p x ≤ 3 * S.L ^ j := by
    have hn := (S.d1_le_four_dinf x v).trans (Nat.mul_le_mul_left _ (dinf_le_half_j S h))
    have hh := two_half_add_one S.L_odd j
    have ht := d1_triangle p v x
    rw [d1_comm v x] at ht
    have h₀ := hEnds p v hp hv
    omega
  have hxNear : d1 p x ≤ 3 * S.L ^ j := by
    rcases Finset.mem_union.1 hx with h | h
    · exact hpd z (Or.inl rfl) h
    · exact hpd z' (Or.inr rfl) h
  have hzNear := hEnds p z hp (Or.inl rfl)
  have hDiv : (S.L : ℝ) ^ j / (S.L : ℝ) ^ (j - 1) ≤ S.L := by
    rw [div_le_iff₀ (pow_pos hLp _), ← pow_succ']
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have hNear (v : Fine) (K : ℝ) (hK : K < 4) (hn : (d1 p v : ℝ) ≤ K * (S.L : ℝ) ^ j) :
      S.dF p v ≤ K * S.L := by
    have hv : (dinf p v : ℝ) ≤ d1 p v := by exact_mod_cast dinf_le_d1 p v
    have hlt : (dinf p v : ℝ) < 4 * (S.L : ℝ) ^ S.toDomSeq.sc p := by
      rw [hpSc]
      exact (hv.trans hn).trans_lt (mul_lt_mul_of_pos_right hK (pow_pos hLp _))
    have h := S.dF_le_near hRM p v hlt
    rw [hpSc] at h
    have hK₀ : 0 ≤ K := by
      by_contra! hh
      have hneg := mul_neg_of_neg_of_pos hh (pow_pos hLp j)
      exact (not_lt_of_ge (Nat.cast_nonneg _)) (hn.trans_lt hneg)
    exact h.trans (((div_le_div_of_nonneg_right hn (pow_nonneg hLp.le _)).trans_eq
      (by rw [mul_div_assoc])).trans (mul_le_mul_of_nonneg_left hDiv hK₀))
  have hpx := hNear x 3 (by norm_num) (by exact_mod_cast hxNear)
  have hpz := hNear z 1 (by norm_num) (by simpa only [one_mul] using (show (d1 p z : ℝ) ≤
    (S.L : ℝ) ^ j by exact_mod_cast hzNear))
  have hcb : (layerInitialCenter c).val = z := (retainedKernel_first_endpoint hRML c).1
  change S.dF (bc S.toDomSeq x) (layerInitialCenter c).val ≤ _
  rw [hcb]
  have hbx : S.dF (bc S.toDomSeq x) x ≤ 2 := by rw [S.dF_comm]; exact dF_bc_le S x
  have hxp := S.dF_comm x p
  linarith only [S.dF_triangle (bc S.toDomSeq x) x z, S.dF_triangle x p z, hxp, hpx, hpz, hbx, hL]

end

end CoreLean.WalkLocal