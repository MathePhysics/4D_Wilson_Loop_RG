module

public import CoreLean.PairTerms6
public import CoreLean.StepActLAGeo
public import CoreLean.StepActLoc
public import CoreLean.WilsonLoop.Core.BallCubes
public import CoreLean.WilsonLoop.Core.JacobianPolymer
public import CoreLean.WilsonLoop.Core.UnitFormBridge

@[expose] public section

/-!
# The polymers `X_c` of the bonds in the two layers

Core, `lem:pair-terms`: `X_c` is the union of the cubes of `π_{n+1}` which contain a point within the distance `Ma_n` of `c_-`. `PairTerms.Xc` is this set of points of
the torus, `CubeGrid.jacobianCubes` the set of the cubes with a site of `T^{(n)}` within `M` of `c_-`. Both are described by the distances of the coordinates of the
centres from those of `c_-`, which are at most `(LM - 1)/2 + M` in units of `a_n`; since the distances are integers and `LM` is odd, the two sets are the same.

* `CubeGrid.mem_ballCubes_iff_cd`: the cubes which meet a ball, by their centres.
* `gctr_mem_nearCentres_iff`: the cubes with a real point near a site, by their centres.
* `Xc_eq_gset_iff`, `ballCubes_eq_iff`: the two sets of cubes have the same description.
-/

open Finset
open scoped Classical

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge RetainedUnit RetainedSmallField WalkFamilies Blocks

/-- An integer `t` with `|t| ≤ h + ρ` is moved into `[-ρ, ρ]` by an integer of `[-h, h]`. -/
theorem exists_natAbs_add_le {t : ℤ} {h ρ : ℕ} (ht : t.natAbs ≤ h + ρ) : ∃ u : ℤ, u.natAbs ≤ h ∧ (t + u).natAbs ≤ ρ := by
  rcases le_or_gt 0 t with h0 | h0
  · exact ⟨-min t h, by omega, by omega⟩
  · exact ⟨min (-t) h, by omega, by omega⟩

/-- **The cubes which meet a ball** are those whose centre is within `(s - 1)/2 + ρ` of its centre, in each coordinate. -/
theorem CubeGrid.mem_ballCubes_iff_cd {n : ℕ} [NeZero n] {g : CubeGrid n} {c : g.Idx} {x : Site n} {ρ : ℕ} :
    c ∈ g.ballCubes x ρ ↔ ∀ μ, cd ((blockCtr g.side (c μ) : ZMod n) - x μ) ≤ (g.side - 1) / 2 + ρ := by
  rw [CubeGrid.mem_ballCubes]
  refine forall_congr' fun μ => ⟨?_, fun h => ?_⟩
  · rintro ⟨v, hv, hvc⟩
    have h1 := cd_sub_blockCtr_blockIdx_le g.side_mul_num g.odd_side v
    rw [hvc, cd_sub_comm] at h1
    exact (cd_sub_le _ v _).trans (Nat.add_le_add h1 hv)
  · obtain ⟨u, hu, hu'⟩ := exists_natAbs_add_le (t := ((blockCtr g.side (c μ) : ZMod n) - x μ).valMinAbs) h
    refine ⟨blockCtr g.side (c μ) + (u : ZMod n), ?_, blockIdx_blockCtr_add_intCast g.side_mul_num g.odd_side (c μ) hu⟩
    have e : (blockCtr g.side (c μ) + (u : ZMod n) - x μ : ZMod n) = ((((blockCtr g.side (c μ) : ZMod n) - x μ).valMinAbs + u : ℤ) : ZMod n) := by
      rw [Int.cast_add, ZMod.coe_valMinAbs]
      ring
    rw [e]
    exact (cd_intCast_le _).trans hu'

variable {S : SeqDom} {n : ℕ}

/-- The coordinate of the point of `T^{(n)}` with the residue class of an integer. -/
theorem levelPoint_natCast (hn : n ≤ S.k) (a : Fin 4 → ℕ) (ν : Fin 4) :
    levelPoint S n (fun μ => ((a μ : ℕ) : ZMod (nn (hS S) S.mT S.k n))) ν = (((a ν : ℝ) * sp S.L S.k n : ℝ) : AddCircle (ellT S.L S.mT)) := by
  have hN : nn (hS S) S.mT S.k n = 2 * S.L ^ (S.mT + (S.k - n)) := by rw [MultiscaleAverages.nn, ← SequenceAverages.L_eq]
  have hs : sp S.L S.k n = eta S.L (S.k - n) := by
    have hL : (S.L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.Lpos.ne'
    unfold sp eta
    rw [show (S.L : ℝ) ^ S.k = (S.L : ℝ) ^ n * (S.L : ℝ) ^ (S.k - n) by rw [← pow_add, Nat.add_sub_cancel' hn]]
    field_simp
  rw [hs]
  change ((((((a ν : ℕ) : ZMod (nn (hS S) S.mT S.k n)).val : ℝ) * eta S.L (S.k - n) : ℝ)) : AddCircle (ellT S.L S.mT)) = _
  rw [← sub_eq_zero, ← AddCircle.coe_sub, ← sub_mul,
    show ((((a ν : ℕ) : ZMod (nn (hS S) S.mT S.k n)).val : ℝ) - (a ν : ℝ)) = ((((((a ν : ℕ) : ZMod (nn (hS S) S.mT S.k n)).val : ℤ) - (a ν : ℤ) : ℤ)) : ℝ) by push_cast; rfl,
    coe_mul_eq_zero_iff (eta_pos S.Lpos) (ellT_eq_N S.Lpos hN), ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp

/-- The distance of two points of `T^{(n)}` in a coordinate. -/
theorem norm_levelPoint_sub (hn : n ≤ S.k) (x y : Site (nn (hS S) S.mT S.k n)) (ν : Fin 4) :
    ‖levelPoint S n x ν - levelPoint S n y ν‖ = cd (x ν - y ν) * sp S.L S.k n := by
  have hN : nn (hS S) S.mT S.k n = 2 * S.L ^ (S.mT + (S.k - n)) := by rw [MultiscaleAverages.nn, ← SequenceAverages.L_eq]
  have hs : sp S.L S.k n = eta S.L (S.k - n) := by
    have hL : (S.L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.Lpos.ne'
    unfold sp eta
    rw [show (S.L : ℝ) ^ S.k = (S.L : ℝ) ^ n * (S.L : ℝ) ^ (S.k - n) by rw [← pow_add, Nat.add_sub_cancel' hn]]
    field_simp
  rw [hs]
  exact norm_emb_coord S.Lpos hN (x ν) (y ν)

/-- The number `LM`, the side of the cubes of `π_{n+1}` in units of `a_n`. -/
abbrev upperSide (S : SeqDom) : ℕ := S.L * S.L ^ S.mM

/-- The centres of the cubes of `π_{n+1}` as points of `T^{(n)}`. -/
theorem gctr_eq_levelPoint (hn : n ≤ S.k) (c : (scaleGrid S (n + 1)).Idx) :
    gctr S (n + 1) c = levelPoint S n (fun ν => ((upperSide S * (c ν).val : ℕ) : ZMod (nn (hS S) S.mT S.k n))) := by
  funext ν
  rw [levelPoint_natCast hn]
  unfold gctr gridSide sp upperSide
  push_cast
  congr 1
  ring

/-- **The cubes with a real point near a site** are those whose centre is within `(LM - 1)/2 + M` of it, in each coordinate. -/
theorem gctr_mem_nearCentres_iff (hn : n + 1 ≤ S.k) (c : (scaleGrid S (n + 1)).Idx) (y : Site (nn (hS S) S.mT S.k n)) :
    gctr S (n + 1) c ∈ PairTerms.nearCentres (ellT S.L S.mT) (gridSide S (S.L ^ S.mM) (n + 1)) (gridSide S (S.L ^ S.mM) n) (levelPoint S n y) ↔
      ∀ ν, cd (((upperSide S * (c ν).val : ℕ) : ZMod (nn (hS S) S.mT S.k n)) - y ν) ≤ (upperSide S - 1) / 2 + S.L ^ S.mM := by
  have hsp : 0 < sp S.L S.k n := mul_pos (pow_pos (Nat.cast_pos.2 S.Lpos) n) (eta_pos S.Lpos)
  have hodd : Odd (upperSide S) := by
    have h : Odd S.L := ⟨hS S, SequenceAverages.L_eq S⟩
    exact h.mul h.pow
  have h1 : gridSide S (S.L ^ S.mM) (n + 1) / 2 + gridSide S (S.L ^ S.mM) n = ((upperSide S : ℝ) / 2 + (S.L ^ S.mM : ℕ)) * sp S.L S.k n := by
    unfold gridSide sp upperSide
    push_cast
    ring
  rw [PairTerms.mem_near_iff (gridSide_pos S S.mM (n + 1)).le (gridSide_pos S S.mM n).le, h1, gctr_eq_levelPoint (Nat.le_of_succ_le hn), and_iff_right]
  · refine forall_congr' fun ν => ?_
    rw [norm_levelPoint_sub (Nat.le_of_succ_le hn), mul_le_mul_iff_left₀ hsp]
    obtain ⟨m, hm⟩ := hodd
    rw [hm]
    generalize cd _ = t
    generalize S.L ^ S.mM = M
    constructor
    · intro h
      have h2 : ((2 * t : ℕ) : ℝ) ≤ ((2 * m + 1 + 2 * M : ℕ) : ℝ) := by push_cast at h ⊢; linarith only [h]
      have h3 := Nat.cast_le.1 h2
      omega
    · intro h
      have h2 : ((2 * t : ℕ) : ℝ) ≤ ((2 * m + 1 + 2 * M : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
      push_cast at h2 ⊢
      linarith only [h2]
  · rw [← gctr_eq_levelPoint (Nat.le_of_succ_le hn)]
    exact gctr_lat S hn c

/-- **The set `X_c` of the torus** is the union of the cubes whose centres are within `(LM - 1)/2 + M` of `c_-`. -/
theorem Xc_eq_gset_iff (hn : n + 1 ≤ S.k) (y : Site (nn (hS S) S.mT S.k n)) (W : Finset (scaleGrid S (n + 1)).Idx) :
    PairTerms.Xc S n (levelPoint S n y) = gset S (n + 1) W ↔
      ∀ c, c ∈ W ↔ ∀ ν, cd (((upperSide S * (c ν).val : ℕ) : ZMod (nn (hS S) S.mT S.k n)) - y ν) ≤ (upperSide S - 1) / 2 + S.L ^ S.mM := by
  have h1 : PairTerms.Xc S n (levelPoint S n y) = gset S (n + 1)
      (univ.filter fun c => ∀ ν, cd (((upperSide S * (c ν).val : ℕ) : ZMod (nn (hS S) S.mT S.k n)) - y ν) ≤ (upperSide S - 1) / 2 + S.L ^ S.mM) := by
    unfold PairTerms.Xc gset cubesOf
    ext z
    simp only [Set.mem_iUnion, exists_prop, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨d, hd, hz⟩
      obtain ⟨c, rfl⟩ := exists_gctr S hn hd.1
      exact ⟨c, (gctr_mem_nearCentres_iff hn c y).1 hd, hz⟩
    · rintro ⟨c, hc, hz⟩
      exact ⟨_, (gctr_mem_nearCentres_iff hn c y).2 hc, hz⟩
  rw [h1]
  refine ⟨fun h c => ?_, fun h => congrArg _ (Finset.ext fun c => ?_)⟩
  · have h2 := Finset.Subset.antisymm ((gset_subset_iff hn).1 h.subset) ((gset_subset_iff hn).1 h.symm.subset)
    rw [← h2, mem_filter, and_iff_right (mem_univ c)]
  · rw [mem_filter, and_iff_right (mem_univ c), h c]

/-- **The cubes with a site near `c_-`** have the same description. -/
theorem ballCubes_eq_iff {m : ℕ} [NeZero m] {g : CubeGrid m} (x : Site m) (ρ : ℕ) (W : Finset g.Idx) :
    g.ballCubes x ρ = W ↔ ∀ c, c ∈ W ↔ ∀ ν, cd (((g.side * (c ν).val : ℕ) : ZMod m) - x ν) ≤ (g.side - 1) / 2 + ρ :=
  ⟨fun h c => h ▸ CubeGrid.mem_ballCubes_iff_cd, fun h => Finset.ext fun c => CubeGrid.mem_ballCubes_iff_cd.trans (h c).symm⟩

end WilsonLoop

end CoreLean

end
