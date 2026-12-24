module

public import CoreLean.CubeGaugeStatement
public import CoreLean.LP4b

@[expose] public section

/-! # The sites of a cube of the step

The base site `x_□` lies `½a₀` above the corner in every coordinate: `ef(x_□) = y_□ + ½a₀(1, 1, 1, 1)`
(`ef_baseSite`), with `Ma_n = L^{m_M+n}a₀` (`stepSide_eq`).
* `stepSide_eq`, `ef_baseSite`, `ef_mem_cell_iff`, `valMinAbs_range_iff`, `mem_fineSet_cube0_iff`,
  `cube0_isCubeUnion_fine`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes

variable (S : SeqDom)

/-- `Ma_n = L^{m_M+n}a₀`. -/
theorem stepSide_eq (n : ℕ) : stepSide S n = ((S.L ^ (S.mM + n) : ℕ) : ℝ) * a0 S := by
  unfold stepSide sp a0
  push_cast
  ring

/-- **`ef(x_□) = y_□ + ½a₀(1, 1, 1, 1)`.** -/
theorem ef_baseSite (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (ν : Fin 4) :
    S.ef (baseSite S n k) ν = cornerPt S n k ν + ((a0 S / 2 : ℝ) : AddCircle (ellT S.L S.mT)) := by
  have hodd : Odd (S.L ^ (S.mM + n)) := S.L_odd.pow
  obtain ⟨r, hr⟩ := hodd
  show ((((baseSite S n k ν).val : ℝ) * eta S.L S.k : ℝ) : AddCircle (ellT S.L S.mT)) = _
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = S.L ^ (S.mM + n) * (k ν : ℕ) + (S.L ^ (S.mM + n) + 1) / 2 := ⟨_, rfl⟩
  have hval : (baseSite S n k ν).val = A % SequenceAverages.N0 S := by
    show (((S.L ^ (S.mM + n) * (k ν : ℕ) + (S.L ^ (S.mM + n) + 1) / 2 : ℕ) : ZMod (SequenceAverages.N0 S))).val = _
    rw [ZMod.val_natCast, hA]
  have hdiv := Nat.mod_add_div A (SequenceAverages.N0 S)
  have hA' : A = S.L ^ (S.mM + n) * (k ν : ℕ) + (r + 1) := by rw [hA, hr]; congr 1; omega
  have hvalR : ((baseSite S n k ν).val : ℝ) =
      ((S.L ^ (S.mM + n) : ℕ) : ℝ) * (k ν : ℕ) + (r + 1) -
        (SequenceAverages.N0 S : ℝ) * ((A / SequenceAverages.N0 S : ℕ) : ℝ) := by
    have h1 : ((A % SequenceAverages.N0 S : ℕ) : ℝ) + (SequenceAverages.N0 S : ℝ) *
        ((A / SequenceAverages.N0 S : ℕ) : ℝ) = (A : ℝ) := by exact_mod_cast hdiv
    have hAR : (A : ℝ) = ((S.L ^ (S.mM + n) : ℕ) : ℝ) * (k ν : ℕ) + (r + 1) := by
      rw [hA']; push_cast; ring
    rw [hval]
    linarith only [h1, hAR]
  have hell : ellT S.L S.mT = (SequenceAverages.N0 S : ℝ) * eta S.L S.k :=
    ellT_eq_N S.Lpos (SequenceAverages.N0_eq S)
  rw [hvalR]
  show _ = ((stepSide S n * (((k ν : ℕ) : ℝ) + 1 / 2) : ℝ) : AddCircle (ellT S.L S.mT)) +
    ((a0 S / 2 : ℝ) : AddCircle (ellT S.L S.mT))
  rw [← AddCircle.coe_add, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨-((A / SequenceAverages.N0 S : ℕ) : ℤ), ?_⟩
  rw [zsmul_eq_mul, hell, stepSide_eq]
  have e1 : ((S.L ^ (S.mM + n) : ℕ) : ℝ) = 2 * r + 1 := by rw [hr]; push_cast; ring
  rw [e1]
  unfold a0
  simp only [Int.cast_neg, Int.cast_natCast]
  ring

/-- **The sites of the cube of half-side `Rs` about the corner**: `ef(x)` lies in it iff
`−RP ≤ valMinAbs(x_ν − x_{□,ν}) ≤ RP − 1` in every coordinate, `P = L^{m_M+n}`, when `2RP + 2 ≤ N₀`. -/
theorem ef_mem_cell_iff {n : ℕ} (k : Fin 4 → Fin (stepQ S n)) (R : ℕ)
    (hRP : 2 * (R * S.L ^ (S.mM + n)) + 2 ≤ SequenceAverages.N0 S) (x : Site (SequenceAverages.N0 S)) :
    S.ef x ∈ cell (2 * ((R : ℝ) * stepSide S n)) (cornerPt S n k) ↔
      ∀ ν, -((R * S.L ^ (S.mM + n) : ℕ) : ℤ) ≤ (x ν - baseSite S n k ν).valMinAbs ∧
        (x ν - baseSite S n k ν).valMinAbs ≤ ((R * S.L ^ (S.mM + n) : ℕ) : ℤ) - 1 := by
  have ha := a0_pos S
  have hN := SequenceAverages.N0_eq S
  have hell : ellT S.L S.mT = (SequenceAverages.N0 S : ℝ) * a0 S := ellT_eq_N S.Lpos hN
  have hp0 : 0 < ellT S.L S.mT := by rw [hell]; exact mul_pos (Nat.cast_pos.2 (NeZero.pos _)) ha
  -- the coordinates of `ef x − y_□`
  have hcoord : ∀ ν, (S.ef x - cornerPt S n k) ν =
      (((((x ν - baseSite S n k ν).valMinAbs : ℝ) + 1 / 2) * a0 S : ℝ) : AddCircle (ellT S.L S.mT)) := fun ν => by
    have h1 : (S.ef x - S.ef (baseSite S n k)) ν =
        ((((x ν - baseSite S n k ν).valMinAbs : ℝ) * a0 S : ℝ) : AddCircle (ellT S.L S.mT)) :=
      emb_coord_sub S.Lpos hN (x ν) (baseSite S n k ν)
    have h2 := ef_baseSite S n k ν
    have e : (S.ef x - cornerPt S n k) ν = (S.ef x - S.ef (baseSite S n k)) ν + ((a0 S / 2 : ℝ) : AddCircle _) := by
      simp only [Pi.sub_apply]; rw [h2]; abel
    rw [e, h1, ← AddCircle.coe_add]; congr 1; ring
  -- the norm of a coordinate
  have hnorm : ∀ ν, (x ν - baseSite S n k ν).valMinAbs * 2 < SequenceAverages.N0 S →
      ‖(S.ef x - cornerPt S n k) ν‖ = |((x ν - baseSite S n k ν).valMinAbs : ℝ) + 1 / 2| * a0 S := fun ν hlt => by
    rw [hcoord ν, (AddCircle.norm_coe_eq_abs_iff _ hp0.ne').2, abs_mul, abs_of_pos ha]
    rw [abs_mul, abs_of_pos ha, abs_of_pos hp0, hell]
    have hmem := ZMod.valMinAbs_mem_Ioc (x ν - baseSite S n k ν)
    have hlo : (-(SequenceAverages.N0 S : ℤ)) < (x ν - baseSite S n k ν).valMinAbs * 2 := hmem.1
    have hlo' : (-(SequenceAverages.N0 S : ℝ)) < ((x ν - baseSite S n k ν).valMinAbs : ℝ) * 2 := by
      exact_mod_cast hlo
    have hhi' : ((x ν - baseSite S n k ν).valMinAbs : ℝ) * 2 + 1 ≤ SequenceAverages.N0 S := by
      have : (x ν - baseSite S n k ν).valMinAbs * 2 + 1 ≤ SequenceAverages.N0 S := hlt
      exact_mod_cast this
    have : |((x ν - baseSite S n k ν).valMinAbs : ℝ) + 1 / 2| ≤ (SequenceAverages.N0 S : ℝ) / 2 :=
      abs_le.2 ⟨by linarith only [hlo'], by linarith only [hhi']⟩
    nlinarith only [this, ha]
  have hside : (R : ℝ) * stepSide S n = ((R * S.L ^ (S.mM + n) : ℕ) : ℝ) * a0 S := by
    rw [stepSide_eq]; push_cast; ring
  have hRPr : (2 : ℝ) * ((R * S.L ^ (S.mM + n) : ℕ) : ℝ) + 2 ≤ SequenceAverages.N0 S := by exact_mod_cast hRP
  rw [mem_cell, show 2 * ((R : ℝ) * stepSide S n) / 2 = (R : ℝ) * stepSide S n by ring, hside]
  constructor
  · intro h ν
    have hν := (coord_le _ ν).trans h
    -- the case `valMinAbs = N₀/2` is excluded by the bound
    by_cases hlt : (x ν - baseSite S n k ν).valMinAbs * 2 < SequenceAverages.N0 S
    · rw [hnorm ν hlt] at hν
      have hb := le_of_mul_le_mul_right hν ha
      obtain ⟨h1, h2⟩ := abs_le.1 hb
      constructor
      · have h3 : -((R * S.L ^ (S.mM + n) : ℕ) : ℤ) - 1 < (x ν - baseSite S n k ν).valMinAbs := by
          have : (-((R * S.L ^ (S.mM + n) : ℕ) : ℝ)) - 1 < (x ν - baseSite S n k ν).valMinAbs := by
            linarith only [h1]
          exact_mod_cast this
        omega
      · have h3 : (x ν - baseSite S n k ν).valMinAbs < ((R * S.L ^ (S.mM + n) : ℕ) : ℤ) := by
          have : ((x ν - baseSite S n k ν).valMinAbs : ℝ) < ((R * S.L ^ (S.mM + n) : ℕ) : ℝ) := by
            linarith only [h2]
          exact_mod_cast this
        omega
    · exfalso
      push Not at hlt
      have hmem := (ZMod.valMinAbs_mem_Ioc (x ν - baseSite S n k ν)).2
      have heq : (x ν - baseSite S n k ν).valMinAbs * 2 = SequenceAverages.N0 S := le_antisymm hmem hlt
      have hd : ((x ν - baseSite S n k ν).valMinAbs : ℝ) = (SequenceAverages.N0 S : ℝ) / 2 := by
        have : ((x ν - baseSite S n k ν).valMinAbs : ℝ) * 2 = SequenceAverages.N0 S := by exact_mod_cast heq
        linarith only [this]
      -- the coordinate is `−(N₀/2 − ½)a₀` on the circle
      rw [hcoord ν] at hν
      have hN2 : (2 : ℝ) ≤ SequenceAverages.N0 S := by
        have : (0 : ℝ) ≤ ((R * S.L ^ (S.mM + n) : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith only [hRPr, this]
      have e2 : ((((x ν - baseSite S n k ν).valMinAbs : ℝ) + 1 / 2) * a0 S : ℝ) =
          -(((SequenceAverages.N0 S : ℝ) / 2 - 1 / 2) * a0 S) + ellT S.L S.mT := by
        rw [hd, hell]; ring
      have hnn : 0 ≤ ((SequenceAverages.N0 S : ℝ) / 2 - 1 / 2) * a0 S := by nlinarith only [hN2, ha]
      have hbd : |((SequenceAverages.N0 S : ℝ) / 2 - 1 / 2) * a0 S| ≤ |ellT S.L S.mT| / 2 := by
        rw [abs_of_nonneg hnn, abs_of_pos hp0, hell]; nlinarith only [ha]
      rw [e2, AddCircle.coe_add, AddCircle.coe_period, add_zero, AddCircle.coe_neg, norm_neg,
        (AddCircle.norm_coe_eq_abs_iff _ hp0.ne').2 hbd, abs_of_nonneg hnn] at hν
      have := le_of_mul_le_mul_right hν ha
      linarith only [this, hRPr]
  · intro h
    have h0 : 0 ≤ ((R * S.L ^ (S.mM + n) : ℕ) : ℝ) * a0 S := by positivity
    refine (pi_norm_le_iff_of_nonneg h0).2 fun ν => ?_
    obtain ⟨h1, h2⟩ := h ν
    have hlt : (x ν - baseSite S n k ν).valMinAbs * 2 < SequenceAverages.N0 S := by
      have : ((R * S.L ^ (S.mM + n) : ℕ) : ℤ) * 2 + 2 ≤ SequenceAverages.N0 S := by exact_mod_cast (by omega :
        R * S.L ^ (S.mM + n) * 2 + 2 ≤ SequenceAverages.N0 S)
      omega
    rw [hnorm ν hlt]
    refine mul_le_mul_of_nonneg_right ?_ ha.le
    have h1' : (-((R * S.L ^ (S.mM + n) : ℕ) : ℝ)) ≤ (x ν - baseSite S n k ν).valMinAbs := by exact_mod_cast h1
    have h2' : ((x ν - baseSite S n k ν).valMinAbs : ℝ) ≤ ((R * S.L ^ (S.mM + n) : ℕ) : ℝ) - 1 := by
      exact_mod_cast h2
    exact abs_le.2 ⟨by linarith only [h1'], by linarith only [h2']⟩

/-- **The range of `valMinAbs` as a range of values**: `−A ≤ z.valMinAbs ≤ A − 1 ↔ (z + A).val < 2A`, for
`2A + 2 ≤ N`. -/
theorem valMinAbs_range_iff {n : ℕ} [NeZero n] (z : ZMod n) {A : ℕ} (hA : 2 * A + 2 ≤ n) :
    (-(A : ℤ) ≤ z.valMinAbs ∧ z.valMinAbs ≤ (A : ℤ) - 1) ↔ (z + A).val < 2 * A := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) = z.valMinAbs + A := ⟨(z.valMinAbs + A).toNat, by omega⟩
    have hz : z + A = (t : ZMod n) := by
      have : ((t : ℤ) : ZMod n) = ((z.valMinAbs + A : ℤ) : ZMod n) := by rw [ht]
      push_cast at this
      exact this.symm
    rw [hz, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro h
    obtain ⟨v, hv⟩ : ∃ v, v = (z + A).val := ⟨_, rfl⟩
    have hzv : z = ((((v : ℤ) - A : ℤ)) : ZMod n) := by
      push_cast
      rw [hv, ZMod.natCast_zmod_val]; ring
    have hspec := (ZMod.valMinAbs_spec z ((v : ℤ) - A)).2 ⟨hzv, by
      constructor <;> push_cast <;> omega⟩
    rw [hspec]
    omega

variable {S}

/-- **The sites of `□₀` form the box `x₀ + m`, `0 ≤ m_ν < 12L^{m_M+n}`**, `x₀ = x_□ − 6L^{m_M+n}(1, 1, 1, 1)`. -/
theorem mem_fineSet_cube0_iff {n : ℕ} (hn : n + 1 ≤ S.k) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (k : Fin 4 → Fin (stepQ S n)) (x : Site (SequenceAverages.N0 S)) :
    x ∈ fineSet S (cube0 S n k) ↔
      ∀ ν, (x ν - (baseSite S n k ν - ((6 * S.L ^ (S.mM + n) : ℕ) : ZMod (SequenceAverages.N0 S)))).val <
        2 * (6 * S.L ^ (S.mM + n)) := by
  have hsize : 2 * (6 * S.L ^ (S.mM + n)) + 2 ≤ SequenceAverages.N0 S := by
    rw [SequenceAverages.N0_eq S]
    have h1 : S.L ^ (S.mM + n) * S.L ^ (S.k - n) = S.L ^ S.mM * S.L ^ S.k := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have h2 : 1 ≤ S.L ^ (S.k - n) := Nat.one_le_pow _ _ S.Lpos
    have hP : S.L ^ (S.mM + n) ≤ S.L ^ S.mM * S.L ^ S.k := by
      rw [← h1]; exact Nat.le_mul_of_pos_right _ h2
    have h5 : (10 * S.L ^ S.mM + 1) * S.L ^ S.k ≤ S.L ^ S.mT * S.L ^ S.k := Nat.mul_le_mul_right _ h10
    have h3 : S.L ^ (S.mT + S.k) = S.L ^ S.mT * S.L ^ S.k := pow_add _ _ _
    have h4 : 1 ≤ S.L ^ S.k := Nat.one_le_pow _ _ S.Lpos
    rw [h3]
    have e : (10 * S.L ^ S.mM + 1) * S.L ^ S.k = 10 * (S.L ^ S.mM * S.L ^ S.k) + S.L ^ S.k := by ring
    rw [e] at h5
    omega
  show S.ef x ∈ cube0 S n k ↔ _
  rw [cube0_eq_cell S (by omega) k]
  have e : (2 * (6 * stepSide S n) : ℝ) = 2 * (((6 : ℕ) : ℝ) * stepSide S n) := by push_cast; ring
  rw [e, ef_mem_cell_iff S k 6 hsize x]
  refine forall_congr' fun ν => ?_
  rw [valMinAbs_range_iff _ hsize]
  congr! 2
  ring

/-- **`□₀` is a union of cubes of `π^{M_c}_{n+1}`**: the cubes of `π_n` have the side `L^{m_M}a_n`, an odd multiple
`L^{m_M−m_c−1}` of the side `L^{m_c}a_{n+1}`. -/
theorem cube0_isCubeUnion_fine {n : ℕ} (hn : n + 1 ≤ S.k) {mc : ℕ} (hmc : mc + 1 ≤ S.mM)
    (k : Fin 4 → Fin (stepQ S n)) : IsCubeUnion S (gridSide S (S.L ^ mc) (n + 1)) (cube0 S n k) := by
  have hs : 0 < gridSide S (S.L ^ mc) (n + 1) := gridSide_pos S mc (n + 1)
  -- `ℓ_𝕋 = 2L^{m_𝕋+k−mc−n−1} · L^{mc}a_{n+1}`
  have hp : ellT S.L S.mT = ((2 * S.L ^ (S.mT + S.k - mc - (n + 1)) : ℕ) : ℝ) * gridSide S (S.L ^ mc) (n + 1) := by
    have hmM := S.mM_le
    have hL : (S.L : ℝ) ≠ 0 := by have := S.Lpos; positivity
    unfold ellT gridSide sp eta
    push_cast
    have e : (S.L : ℝ) ^ S.mT * (S.L : ℝ) ^ S.k =
        (S.L : ℝ) ^ (S.mT + S.k - mc - (n + 1)) * (S.L : ℝ) ^ mc * (S.L : ℝ) ^ (n + 1) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    field_simp
    linear_combination e
  have hM : 0 < 2 * S.L ^ (S.mT + S.k - mc - (n + 1)) := by have := S.Lpos; positivity
  -- the side of `π_n` is an odd multiple of it
  obtain ⟨H, hH⟩ : Odd (S.L ^ (S.mM - mc - 1)) := S.L_odd.pow
  have hss' : gridSide S (S.L ^ S.mM) n = ((2 * H + 1 : ℕ) : ℝ) * gridSide S (S.L ^ mc) (n + 1) := by
    rw [show 2 * H + 1 = S.L ^ (S.mM - mc - 1) by omega]
    unfold gridSide sp
    push_cast
    have e : (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ n = (S.L : ℝ) ^ (S.mM - mc - 1) * ((S.L : ℝ) ^ mc * (S.L : ℝ) ^ (n + 1)) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    rw [show (S.L : ℝ) ^ S.mM * ((S.L : ℝ) ^ n * eta S.L S.k) =
      ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ n) * eta S.L S.k by ring, e]
    ring
  -- `□₀` is a union of cubes of `π_n`
  have hstep : IsCubeUnion S (gridSide S (S.L ^ S.mM) n) (stepCube S n k) := by
    have hcorner : (cornerPt S n k + fun _ => ((gridSide S (S.L ^ S.mM) n / 2 : ℝ) : AddCircle (ellT S.L S.mT))) ∈
        Lat (ellT S.L S.mT) (gridSide S (S.L ^ S.mM) n) := by
      rw [gridSide_eq_stepSide]
      exact fun ν => cornerPt_isCorner S n k ν
    have := isCubeUnion_scaleCube S (gridSide_pos S S.mM n) (cornerPt S n k) hcorner
    unfold stepCube
    rw [gridSide_eq_stepSide] at this ⊢
    exact this
  have h0 := isCubeUnion_tildeIter S hstep 5
  exact isCubeUnion_refine S hs hM hp hss' h0

end RetainedSmallField
end CoreLean

end
