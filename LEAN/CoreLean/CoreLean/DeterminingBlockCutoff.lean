module

public import CoreLean.PropagatorsCorPhysicalAssembly

@[expose] public section

/-! The determining-block partition in the interface of the physical propagator. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds
open Finset

noncomputable section

variable {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- The determining-block partition, indexed by the actual block centers. -/
def determiningCutoff (y : Bp S) : Fine → ℝ := S.toDomSeq.zeta y.1

/-- Reindex the partition of unity by the determining-site subtype. -/
theorem determiningCutoff_sum (x : Fine) : ∑ p : Bp S, determiningCutoff p x = 1 := by
  classical
  have h := S.toDomSeq.sum_zeta x
  rw [B_eq_detB] at h
  let f (p : Fine) := S.toDomSeq.zeta p x
  change (∑ p : {y : Fine // y ∈ detB S.toDomSeq}, f p.1) = _
  rw [← Finset.subtype_univ, Finset.sum_subtype_eq_sum_filter]
  simpa [f] using h

/-- The enlarged determining cubes that contain a fine site. -/
def determiningCubesAt (x : Fine) : Finset (Bp S) :=
  Finset.univ.filter fun p => Blocks.dinf x p.1 < S.L ^ S.toDomSeq.sc p.1

theorem determiningCubesAt_card (hRM : (S.L : ℝ) ≤ RM) (x : Fine) :
    (determiningCubesAt (S := S) x).card ≤ 48 := by
  classical
  have hDom : ((S.toDomSeq).L : ℝ) ≤ (S.toDomSeq).RM := by
    simpa only [toDomSeq_L, toDomSeq_RM]
  have h := S.toDomSeq.card_near hDom x
  rw [B_eq_detB] at h
  rw [← Finset.card_image_of_injective (determiningCubesAt (S := S) x) Subtype.val_injective]
  refine (Finset.card_le_card ?_).trans h
  intro p hp
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  exact Finset.mem_filter.mpr ⟨q.2, (Finset.mem_filter.mp hq).2⟩

/-- The partition cutoff satisfies the dimensionless cutoff premise of
the physical propagator estimates for each exponent from zero to one. -/
theorem determiningCutoff_holder (hRM : 8 * (S.L : ℝ) ^ 2 ≤ RM)
    (y : Bp S) {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    BlockHolderCutoff S y β (determiningCutoff y) 1 (2 ^ 15 * (S.L : ℝ) ^ 2) := by
  obtain ⟨hz, hs, _, hm⟩ := zeta_props S hRM
  refine ⟨hs y.1, fun x => ?_, fun x x' hxx' => ?_⟩
  · rw [determiningCutoff, abs_of_nonneg (hz y.1 y.2 x).1]
    exact (hz y.1 y.2 x).2
  · let c := 2 ^ 15 * (S.L : ℝ) ^ 2
    let t := (Blocks.d1 x x' : ℝ) / aB S y
    have ht : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) (aB_pos S y).le
    have ht₁ : t ≤ 1 := (div_le_one (aB_pos S y)).mpr (by dsimp only [aB]; exact_mod_cast hxx')
    have hpow : t ≤ t ^ β := by
      rcases hβ.eq_or_lt with h0 | hpos
      · rw [← h0, Real.rpow_zero]
        exact ht₁
      · exact LocalLaplacian.rpow_ge_self ht ht₁ hpos hβ₁
    rw [abs_sub_comm]
    change |S.toDomSeq.zeta y.1 x - S.toDomSeq.zeta y.1 x'| ≤ c * t ^ β
    refine (hm y.1 y.2 x x' hxx').trans ?_
    calc
      _ = c * t := by dsimp only [c, t, aB]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by dsimp only [c]; positivity)

/-- On its own block the partition cutoff has a uniform positive lower
bound. This extracts the pointwise value from a cutoff uniform norm. -/
theorem determiningCutoff_lower (hRM : 8 * (S.L : ℝ) ^ 2 ≤ RM)
    (y : Bp S) (x : Fine) (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) :
    (1 : ℝ) / 768 ≤ determiningCutoff y x := by
  have hRM' : ((S.toDomSeq).L : ℝ) ≤ S.toDomSeq.RM := by
    simp only [toDomSeq_L, toDomSeq_RM]
    have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    nlinarith
  have hT := S.toDomSeq.T_le hRM' x
  have hT₀ := S.toDomSeq.T_pos x
  have hlev (ν : Fin 4) : (Blocks.cd (x ν - y.1 ν) : ℝ) ≤ Blocks.half S.L (S.toDomSeq.sc y.1) := by
    exact_mod_cast (Blocks.cd_le_dinf x y.1 ν).trans (dinf_le_half S hx)
  have htwo : (2 * Blocks.half S.L (S.toDomSeq.sc y.1) + 1 : ℝ) = aB S y := by
    dsimp only [aB]
    exact_mod_cast Blocks.two_half_add_one S.L_odd (S.toDomSeq.sc y.1)
  have htau : (1 : ℝ) / 16 ≤ S.toDomSeq.tau y.1 x := by
    change (1 : ℝ) / 16 ≤ ∏ ν, max 0 (1 - (Blocks.cd (x ν - y.1 ν) : ℝ) / aB S y)
    calc
      _ = ∏ _ν : Fin 4, (1 : ℝ) / 2 := by norm_num
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun ν _ => by
        refine le_max_of_le_right ?_
        have hh : (Blocks.cd (x ν - y.1 ν) : ℝ) / aB S y ≤ 1 / 2 :=
          (div_le_iff₀ (aB_pos S y)).mpr (by linarith only [hlev ν, htwo])
        linarith
  change (1 : ℝ) / 768 ≤ S.toDomSeq.tau y.1 x / S.toDomSeq.T x
  exact (le_div_iff₀ hT₀).mpr (by linarith only [hT, htau])

end

end CoreLean.WalkLocal
