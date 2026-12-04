import CoreLean.RetainedKernelInverseStatement

/-! First endpoints and their multiplicity in the positive layer bonds. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SmallFieldBlocks SFBounds
  BlockFormDirichlet BlockFormDirichlet.LayerBump

noncomputable section

variable {S : SeqDom}

private theorem layer_first_end_layer (hRM : S.L ≤ S.R * S.L ^ S.mM) (c : LBond S) :
    c.val.2.1 ∈ S.Γ c.scale ∨ c.val.2.1 ∈ S.Γ (c.scale - 1) := by
  let j := c.scale
  let y := c.val.2.1
  let i := c.val.2.2
  have hjk : j ≤ S.k := c.property.1
  have hy : y ∈ S.TL j := c.property.2.1
  have hout : y ∉ S.Ω (j + 1) := c.property.2.2.2.1
  rcases Nat.eq_zero_or_pos j with hzero | hpos
  · have hΩ : y ∈ S.Ω j := by rw [hzero, S.Ω_zero]; exact Set.mem_univ _
    exact Or.inl ⟨⟨hΩ, hy⟩, hout⟩
  have hstep : y + SequenceIndex.step S j i = S.bend j y i := by
    rw [SFBounds.bend_eq_step]
  have hin : y ∈ S.Ω j ∨ S.bend j y i ∈ S.Ω j := by
    rw [← hstep]
    exact c.property.2.2.1
  have hout' : S.bend j y i ∉ S.Ω (j + 1) := by
    rw [← hstep]
    exact c.property.2.2.2.2
  have hdist : ‖y - S.bend j y i‖ ≤ sp S.L S.k j := by
    rw [← dist_eq_norm]
    exact S.dist_bend j y i
  exact S.layer_bond_ends hRM hpos hjk hy (S.bend_mem hy i) hdist hin hout hout' y
    (Set.mem_insert _ _)

/-- The fine representative of the initial endpoint is a determining
point. The bond is either in its layer or in the next coarser layer. -/
theorem retainedKernel_first_endpoint (hRM : S.L ≤ S.R * S.L ^ S.mM) (c : LBond S) :
    (layerInitialCenter c).val = initialFine S c ∧
      ((S.toDomSeq.sc (initialFine S c) = c.scale) ∨
        (S.toDomSeq.sc (initialFine S c) + 1 = c.scale)) := by
  let z := initialFine S c
  have hjk := c.property.1
  have hLoc : ∃ j ≤ S.k, S.ef z ∈ S.Γ j ∧ (j = c.scale ∨ j + 1 = c.scale) := by
    have hz : S.ef z = c.val.2.1 := ef_initialFine S c
    rw [hz]
    rcases layer_first_end_layer hRM c with h | h
    · exact ⟨c.scale, hjk, h, Or.inl rfl⟩
    · by_cases hzero : c.scale = 0
      · rw [hzero, Nat.zero_sub] at h
        exact ⟨0, Nat.zero_le _, h, Or.inl hzero.symm⟩
      · exact ⟨c.scale - 1, (Nat.sub_le _ _).trans hjk, h, Or.inr (by omega)⟩
  obtain ⟨j, hj, hγ, hgap⟩ := hLoc
  have hzMem : z ∈ detB S.toDomSeq := (S.mem_detB_iff z).2 ((S.mem_BF).2 ⟨j, hj, hγ⟩)
  have hsc : S.toDomSeq.sc z = j := by
    have h₁ := (S.toDomSeq.mem_iff z j).1 (S.mem_toDomSeq_Ω.2 hγ.1.1)
    have h₂ : ¬ (j + 1 ≤ S.toDomSeq.sc z) :=
      fun h => hγ.2 (S.mem_toDomSeq_Ω.1 ((S.toDomSeq.mem_iff z (j + 1)).2 h))
    omega
  have hlat := (S.mem_detB_iff_inLat z).1 hzMem
  constructor
  · change SmallFieldBlocks.bc S.toDomSeq z = z
    funext i
    exact (Blocks.eq_cen1 S.L_odd (S.toDomSeq.dvd_N (S.toDomSeq.sc_le z)) (hlat i)
      (by rw [sub_self, Blocks.cd_zero]; exact Nat.zero_le _)).symm
  · change S.toDomSeq.sc z = c.scale ∨ S.toDomSeq.sc z + 1 = c.scale
    rwa [hsc]

open Classical in
private def firstEndTag (c : LBond S) : Bp S × Bool × Fin 4 :=
  (layerInitialCenter c, decide (S.toDomSeq.sc (initialFine S c) = c.scale), c.val.2.2)

set_option maxHeartbeats 2700000 in
-- The direction and the two possible bond scales distinguish a common start.
private theorem firstEndTag_injective (hRM : S.L ≤ S.R * S.L ^ S.mM) :
    Function.Injective (firstEndTag (S := S)) := by
  classical
  intro c p h
  obtain ⟨hc, hcScale⟩ := retainedKernel_first_endpoint hRM c
  obtain ⟨hp, hpScale⟩ := retainedKernel_first_endpoint hRM p
  have hStart0 := congrArg (fun q : Bp S × Bool × Fin 4 => q.1.val) h
  change (layerInitialCenter c).val = (layerInitialCenter p).val at hStart0
  have hStart : initialFine S c = initialFine S p := hc.symm.trans (hStart0.trans hp)
  have hSc := congrArg S.toDomSeq.sc hStart
  have hSide := congrArg (fun q : Bp S × Bool × Fin 4 => q.2.1) h
  change decide (S.toDomSeq.sc (initialFine S c) = c.scale) =
    decide (S.toDomSeq.sc (initialFine S p) = p.scale) at hSide
  have hScale : c.scale = p.scale := by
    rcases hcScale with hc | hc <;> rcases hpScale with hp | hp
    · omega
    · have hh : ¬ S.toDomSeq.sc (initialFine S p) = p.scale := by omega
      simp [hc, hh] at hSide
    · have hh : ¬ S.toDomSeq.sc (initialFine S c) = c.scale := by omega
      simp [hh, hp] at hSide
    · omega
  have hPt := congrArg S.ef hStart
  rw [ef_initialFine, ef_initialFine] at hPt
  have hDir := congrArg (fun q : Bp S × Bool × Fin 4 => q.2.2) h
  change c.val.2.2 = p.val.2.2 at hDir
  exact Subtype.ext (Prod.ext hScale (Prod.ext hPt hDir))

set_option maxHeartbeats 2500000 in
/-- The first endpoints of all retained positive layer bonds are counted
with multiplicity at most eight in a sum over determining points. -/
theorem retainedKernel_sum_layer_first_end {ΩD : Set (Tor (ellT S.L S.mT))}
    (hRM : S.L ≤ S.R * S.L ^ S.mM) (f : Bp S → ℝ) (hf : ∀ z, 0 ≤ f z) :
    (∑ c : retainedLayerBonds S ΩD, f (layerInitialCenter c.val)) ≤ 8 * ∑ z : Bp S, f z := by
  classical
  let tag (c : retainedLayerBonds S ΩD) := firstEndTag c.val
  let F (q : Bp S × Bool × Fin 4) := f q.1
  have hInj : Function.Injective tag := fun _ _ h => Subtype.ext (firstEndTag_injective hRM h)
  have h : (∑ c : retainedLayerBonds S ΩD, f (layerInitialCenter c.val)) ≤
      ∑ q : Bp S × Bool × Fin 4, F q :=
    Finset.sum_le_sum_of_injOn tag hInj.injOn (fun _ _ => Finset.mem_univ _)
      (fun _ _ => le_rfl) (fun q _ _ => hf q.1)
  have hAll : (∑ q : Bp S × Bool × Fin 4, F q) = 8 * ∑ z : Bp S, f z := by
    rw [Fintype.sum_prod_type]
    simp only [F, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    rw [Finset.mul_sum]
    norm_num
  exact h.trans_eq hAll

end

end CoreLean.WalkLocal
