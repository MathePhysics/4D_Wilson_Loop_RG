module

public import CoreLean.WalkFamilies
public import CoreLean.SA1d

@[expose] public section

/-! # `lem:space-admissible`, SA2c: the boxes of the pairs of sites of `□̃^m` lie in `Z`

For two sites `x, x'` of `□̃^m` (with `2(m + 1)L^{m_M + j} ≤ L^{m_𝕋 + k}`, so that the difference of their lifts is
the representative of `x' - x` of least norm) and offsets in `{0, 1}⁴`, every point of the box `pairBox` of the pair
is within `a₀` of a site of `□̃^m` (a site between the lifts of `x` and `x'`), so the box lies in `Z` if the closed
`a₀`-cubes about the sites of `□̃^m` do.
* `int_near`, `valMinAbs_lift`, `pairBox_sub_of_enl`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages RetainedGauge RetainedSmallField WalkBridge WalkLocal PartitionUnity Set

/-- An integer between `a` and `b` within `1` of a real number of `[a, b + 1]`. -/
lemma int_near {u : ℝ} {a b : ℤ} (hab : a ≤ b) (h1 : (a : ℝ) ≤ u) (h2 : u ≤ b + 1) :
    ∃ Y : ℤ, a ≤ Y ∧ Y ≤ b ∧ |u - Y| ≤ 1 := by
  refine ⟨min ⌊u⌋ b, le_min (Int.le_floor.2 h1) hab, min_le_right _ _, ?_⟩
  rcases le_total ⌊u⌋ b with h | h
  · rw [min_eq_left h, abs_le]
    constructor <;> linarith [Int.floor_le u, Int.lt_floor_add_one u]
  · rw [min_eq_right h, abs_le]
    have : (b : ℝ) ≤ ⌊u⌋ := by exact_mod_cast h
    constructor <;> linarith [Int.floor_le u]

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

/-- **The difference of the lifts of two sites of `□̃^m` is the representative of least norm.** -/
lemma valMinAbs_lift {q : Cube S hM hR} {m : ℕ}
    (h2 : 2 * (m + 1) * S.L ^ (S.mM + (q.1 : ℕ)) ≤ S.L ^ (S.mT + S.k))
    {x x' : Site (SequenceAverages.N0 S)} (hx : x ∈ enl q m) (hx' : x' ∈ enl q m) (ν : Fin 4) :
    (x' ν - x ν).valMinAbs = liftZ (cubeCI hM hR q) x' ν - liftZ (cubeCI hM hR q) x ν := by
  rw [ZMod.valMinAbs_spec]
  constructor
  · have e1 := congrFun (projZ_liftZ (cubeCI hM hR q) x) ν
    have e2 := congrFun (projZ_liftZ (cubeCI hM hR q) x') ν
    simp only [projZ] at e1 e2
    push_cast
    rw [e1, e2]
  · have hX := lift_mem_box (m := m) hx ν
    have hX' := lift_mem_box (m := m) hx' ν
    simp only [cubeLo, cubeHi] at hX hX'
    have hN : (SequenceAverages.N0 S : ℤ) = 2 * ((S.L ^ (S.mT + S.k) : ℕ) : ℤ) := by
      rw [SequenceAverages.N0_eq S]; push_cast; ring
    have h2Z : 2 * ((m + 1 : ℕ) : ℤ) * ((S.L ^ (S.mM + (q.1 : ℕ)) : ℕ) : ℤ) ≤ ((S.L ^ (S.mT + S.k) : ℕ) : ℤ) := by
      exact_mod_cast h2
    rw [hN]
    constructor <;> linarith [hX.1, hX.2, hX'.1, hX'.2]

/-- **The box of a pair of sites of `□̃^m` lies in `Z`** if the closed `a₀`-cubes about the sites of `□̃^m` do. -/
theorem pairBox_sub_of_enl (q : Cube S hM hR) (m : ℕ)
    (hT : (m + 1) * S.L ^ (S.mM + (q.1 : ℕ)) + 1 ≤ S.L ^ (S.mT + S.k))
    (h2 : 2 * (m + 1) * S.L ^ (S.mM + (q.1 : ℕ)) ≤ S.L ^ (S.mT + S.k))
    {Z : Set (Tor (ellT S.L S.mT))}
    (hball : ∀ y ∈ enl q m, ∀ z, dist (S.ef y) z ≤ SequenceAverages.a0 S → z ∈ Z)
    {x x' : Site (SequenceAverages.N0 S)} (hx : x ∈ enl q m) (hx' : x' ∈ enl q m)
    (O : Finset (Fin 4 → ℤ)) (hO : O.Nonempty) (hO0 : ∀ o ∈ O, ∀ ν, 0 ≤ o ν) (hO1 : ∀ o ∈ O, ∀ ν, o ν ≤ 1) :
    pairBox S O hO x x' ⊆ Z := by
  intro z hz
  simp only [pairBox, Set.mem_ofPred_eq] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  set c := cubeCI hM hR q with hc
  have heta := a0_pos S
  have hsel : ∀ ν, ∃ Y : ℤ, min 0 (liftZ c x' ν - liftZ c x ν) ≤ Y ∧ Y ≤ max 0 (liftZ c x' ν - liftZ c x ν) ∧
      |t ν / SequenceAverages.a0 S - ((x ν).val : ℝ) - Y| ≤ 1 := by
    intro ν
    have hinf : 0 ≤ O.inf' hO (fun o => o ν) := Finset.le_inf' hO _ fun o ho => hO0 o ho ν
    have hsup : O.sup' hO (fun o => o ν) ≤ 1 := Finset.sup'_le hO _ fun o ho => hO1 o ho ν
    have hinfR : (0 : ℝ) ≤ (O.inf' hO (fun o => o ν) : ℤ) := by exact_mod_cast hinf
    have hsupR : ((O.sup' hO (fun o => o ν) : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hsup
    obtain ⟨hl, hh⟩ := ht ν
    rw [valMinAbs_lift h2 hx hx' ν] at hl hh
    push_cast at hl hh
    have h1' : ((min 0 (liftZ c x' ν - liftZ c x ν) : ℤ) : ℝ) ≤ t ν / SequenceAverages.a0 S - ((x ν).val : ℝ) := by
      rw [le_sub_iff_add_le, le_div_iff₀ heta]
      push_cast
      nlinarith
    have h2' : t ν / SequenceAverages.a0 S - ((x ν).val : ℝ) ≤ ((max 0 (liftZ c x' ν - liftZ c x ν) : ℤ) : ℝ) + 1 := by
      rw [sub_le_iff_le_add, div_le_iff₀ heta]
      push_cast
      nlinarith
    exact int_near (min_le_max) h1' h2'
  choose Yo hYo1 hYo2 hYo3 using hsel
  have hY : ∀ ν, cubeLo hM hR q m ν ≤ liftZ c x ν + Yo ν ∧ liftZ c x ν + Yo ν ≤ cubeHi hM hR q m ν := by
    intro ν
    have hX := lift_mem_box (m := m) hx ν
    have hX' := lift_mem_box (m := m) hx' ν
    have a1 := hYo1 ν
    have a2 := hYo2 ν
    rcases le_total 0 (liftZ c x' ν - liftZ c x ν) with h | h
    · rw [min_eq_left h] at a1; rw [max_eq_right h] at a2
      constructor <;> linarith [hX.1, hX'.2]
    · rw [min_eq_right h] at a1; rw [max_eq_left h] at a2
      constructor <;> linarith [hX'.1, hX.2]
  have hy := projZ_mem_tcube (m := m) hT hY
  have e : projZ S (fun ν => liftZ c x ν + Yo ν) = projZ S (fun ν => ((x ν).val : ℤ) + Yo ν) := by
    funext ν
    have e1 := congrFun (projZ_liftZ c x) ν
    simp only [projZ] at e1 ⊢
    push_cast
    rw [e1, ZMod.natCast_zmod_val]
  refine hball _ hy _ ?_
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg heta.le).2 fun ν => ?_
  rw [Pi.sub_apply, e, ef_proj, ← AddCircle.coe_sub]
  refine (norm_coe_le_abs _ _).trans ?_
  have e2 : ((((x ν).val : ℤ) + Yo ν : ℤ) : ℝ) * eta S.L S.k - t ν =
      -(SequenceAverages.a0 S * (t ν / SequenceAverages.a0 S - ((x ν).val : ℝ) - Yo ν)) := by
    simp only [SequenceAverages.a0]
    field_simp
    push_cast
    ring
  rw [e2, abs_neg, abs_mul, abs_of_pos heta]
  calc SequenceAverages.a0 S * |t ν / SequenceAverages.a0 S - ((x ν).val : ℝ) - Yo ν| ≤
      SequenceAverages.a0 S * 1 := mul_le_mul_of_nonneg_left (hYo3 ν) heta.le
    _ = SequenceAverages.a0 S := mul_one _

end WalkFamilies
end CoreLean

end
