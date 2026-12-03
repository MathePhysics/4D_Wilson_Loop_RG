import CoreLean.WalkDirichletRegularity
import CoreLean.WalkLocalValue
import CoreLean.WalkTransportsC

/-! Coverage of the boxes used to estimate the boundary transports. -/

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SFBox PartitionUnity RegularAverages

variable {S : SeqDom} {ΩD : Set (Tor (ellT S.L S.mT))}
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- A fine site adjacent to a wide Dirichlet domain can use its own
determining point to place a regularity ball in the prescribed region. -/
theorem dirichlet_regular_ball_of_near (hwide : WideDom S (S.ef ⁻¹' ΩD))
    {x z : Fine} (hx : x ∈ nearD S (S.ef ⁻¹' ΩD))
    (hz : (Blocks.dinf z x : ℝ) ≤ 10 * (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ S.toDomSeq.sc x) :
    z ∈ dirichletRegularSites S ΩD := by
  let y := bc S.toDomSeq x
  let j := S.toDomSeq.sc x
  have hsc : S.toDomSeq.sc y = j := sc_bc S.toDomSeq x
  obtain ⟨_, hjk, hTL, hΩ, hn⟩ := detB_facts S (bc_mem_detB S x)
  change S.toDomSeq.sc y ≤ S.k at hjk
  rw [hsc] at hjk hTL hΩ hn
  have hy : S.ef y ∈ S.Γ j := ⟨⟨hΩ, hTL⟩, hn⟩
  have hη := eta_pos (k := S.k) S.Lpos
  have hdist (a b : Fine) :
      dist (S.ef a) (S.ef b) = (Blocks.dinf a b : ℝ) * eta S.L S.k := by
    rw [dist_eq_norm, norm_emb_sub S.Lpos (SequenceAverages.N0_eq S)]
  have hyD : ∃ v ∈ ΩD, dist (S.ef y) v ≤ 4 * sp S.L S.k 0 := by
    by_cases hj : j = 0
    · have he : y = x := by
        change Blocks.cen S.L (S.toDomSeq.sc x) x = x
        rw [show S.toDomSeq.sc x = 0 from hj]
        exact cen_zero S x
      obtain ⟨v, hv, hd⟩ := hx
      refine ⟨S.ef v, hv, ?_⟩
      rw [he, hdist]
      have hd' : (Blocks.dinf x v : ℝ) ≤ 1 := by exact_mod_cast hd
      simp only [sp, pow_zero, one_mul]
      nlinarith only [mul_le_mul_of_nonneg_right hd' hη.le, hη.le]
    · have hret : S.ef y ∈ ΩD :=
        hwide y y (S.Ω_anti (by omega) hΩ) (by rw [dinf_self'' S]; omega)
      exact ⟨S.ef y, hret, by rw [dist_self]; exact mul_nonneg (by norm_num) (sp_pos S.Lpos 0).le⟩
  refine ⟨j, hjk, S.ef y, hy, hyD, ?_⟩
  have hxy := dist_blk_le (S := S) (mem_blk_bc S x)
  change dist (S.ef x) (S.ef y) ≤ (S.L : ℝ) ^ S.toDomSeq.sc y * eta S.L S.k at hxy
  rw [hsc] at hxy
  have hzx := mul_le_mul_of_nonneg_right hz hη.le
  have hM : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM :=
    one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hscale : 0 ≤ (S.L : ℝ) ^ j * eta S.L S.k := by positivity
  calc
    dist (S.ef z) (S.ef y) ≤ dist (S.ef z) (S.ef x) + dist (S.ef x) (S.ef y) :=
      dist_triangle _ _ _
    _ ≤ (10 * (S.L : ℝ) ^ S.mM + 1) * ((S.L : ℝ) ^ j * eta S.L S.k) := by
      rw [hdist z x]
      change (Blocks.dinf z x : ℝ) * eta S.L S.k ≤ _ at hzx
      nlinarith only [hzx, hxy]
    _ ≤ 20 * (S.L : ℝ) ^ S.mM * ((S.L : ℝ) ^ j * eta S.L S.k) :=
      mul_le_mul_of_nonneg_right (by linarith) hscale
    _ = _ := by unfold sM sp; push_cast; ring

/-- The actual lifted wide box fits in the boundary regularity region. -/
theorem dirichlet_regular_box_of_near (hwide : WideDom S (S.ef ⁻¹' ΩD))
    {w : Blocks.Zp} (hw : Blocks.proj (N := SequenceAverages.N0 S) w ∈ nearD S (S.ef ⁻¹' ΩD)) :
    let j := S.toDomSeq.sc (Blocks.proj w)
    ∀ z ∈ Blocks.Box (S.toDomSeq.boxCorner (j + S.mM) w) (10 * S.L ^ (j + S.mM)),
      Blocks.proj z ∈ dirichletRegularSites S ΩD := by
  dsimp only
  let j := S.toDomSeq.sc (Blocks.proj w)
  intro z hz
  have hw' : w ∈ Blocks.Box (S.toDomSeq.boxCorner (j + S.mM) w) (10 * S.L ^ (j + S.mM)) :=
    S.toDomSeq.mem_box_of_near w w (r := 0) (Nat.zero_le _) (fun ν => by simp)
  have hp : 0 < 10 * S.L ^ (j + S.mM) := by have := S.Lpos; positivity
  have hd := (Blocks.dinf_proj_le (N := SequenceAverages.N0 S) z w).trans
    (Blocks.supZ_lt_of_box hz hw' hp).le
  refine dirichlet_regular_ball_of_near hwide hw ?_
  refine (Nat.cast_le.mpr hd).trans (le_of_eq ?_)
  push_cast
  rw [pow_add]
  ring

private theorem region_fine_distance_le {j : ℕ} (y : Fine) {μ : Fin 4} (x : Fin 4 → ℤ)
    (hx : RelativeAverage.Rg (SequenceAverages.hS S) j μ 0 x) :
    Blocks.dinf (y + fun σ => ((x σ : ℤ) : ZMod (SequenceAverages.N0 S))) y ≤ 2 * S.L ^ j := by
  let p : Fine := y + fun σ => ((x σ : ℤ) : ZMod (SequenceAverages.N0 S))
  change Blocks.dinf p y ≤ _
  unfold Blocks.dinf
  refine Finset.sup_le fun ν _ => ?_
  have he : p ν - y ν = ((x ν : ℤ) : ZMod (SequenceAverages.N0 S)) := by
    simp only [p, Pi.add_apply]
    ring
  rw [he]
  refine (Blocks.cd_intCast_le (x ν)).trans ?_
  have h := hx ν
  rw [Hw_zero, Lz_hS] at h
  simp only [or_self] at h
  have hL : (0 : ℤ) ≤ (S.L : ℤ) ^ j := by positivity
  have hH : ((Blocks.half S.L j : ℕ) : ℤ) ≤ ((S.L ^ j : ℕ) : ℤ) := by
    exact_mod_cast half_le_pow S j
  push_cast at hH
  have habs : |x ν| ≤ 2 * (S.L : ℤ) ^ j := by
    rw [abs_le]
    split_ifs at h <;> constructor <;> linarith [h.1, h.2]
  have hc : ((x ν).natAbs : ℤ) ≤ ((2 * S.L ^ j : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]
    push_cast
    exact habs
  exact_mod_cast hc

/-- All fine sites of an averaging region of positive scale are retained.
At scale one the width of the domain is used. At larger scales the
averaging region lies inside the first positive layer. -/
theorem positive_average_region_retained (hwide : WideDom S (S.ef ⁻¹' ΩD))
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {j : ℕ}
    (hj : 0 < j) {y : Fine} (hy : y ∈ S.toDomSeq.Ω j)
    {μ : Fin 4} (x : Fin 4 → ℤ) (hx : RelativeAverage.Rg (SequenceAverages.hS S) j μ 0 x) :
    y + (fun σ => ((x σ : ℤ) : ZMod (SequenceAverages.N0 S))) ∈ S.ef ⁻¹' ΩD := by
  let p : Fine := y + fun σ => ((x σ : ℤ) : ZMod (SequenceAverages.N0 S))
  change p ∈ S.ef ⁻¹' ΩD
  by_cases h1 : j = 1
  · subst j
    apply hwide p y (S.mem_toDomSeq_Ω.mp hy)
    exact (region_fine_distance_le y x hx).trans (by rw [pow_one]; omega)
  · have hs : j ≤ S.toDomSeq.sc p + 1 := region_scale_gen hRM hy x hx
    have hm : p ∈ S.toDomSeq.Ω 1 := (S.toDomSeq.mem_iff p _).2 (by omega)
    exact hwide p p (S.mem_toDomSeq_Ω.mp hm) (by rw [dinf_self'']; omega)

end WalkLocal
end CoreLean
