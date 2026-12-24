/-
`lem:walk-small` of BALABAN_CORE.tex, the covering box of a cube `□̃ⁿ` of the walks: the sites of `□̃ⁿ` lift to a box of
`ℤ⁴` (`WideClassCover.Box`) by the representatives of minimal absolute value around the centre, and two sites of a bond
of `□̃ⁿ` lift to the two ends of a bond of the box, when the torus is larger than the box.

* `liftZ`: the lift `z_ν = c_ν + vma(x_ν - c_ν)` around an integer point `c`;
* `proj_liftZ`, `vma_add_of`, `liftZ_add_unit`.
-/
module

public import CoreLean.WalkSmallSite

@[expose] public section

open Set

noncomputable section

namespace CoreLean
namespace WalkLocal

open Blocks

variable {N0 : ℕ} [NeZero N0]

/-- **The lift of a site around an integer point** `c`: the representative of `x_ν - c_ν` of minimal absolute value. -/
def liftZ (c : Zp) (x : Pt N0) : Zp := fun ν => c ν + (x ν - (c ν : ZMod N0)).valMinAbs

lemma proj_liftZ (c : Zp) (x : Pt N0) : proj (liftZ c x) = x := by
  funext ν
  simp only [proj, liftZ]
  push_cast
  ring

/-- `vma(a + t) = vma(a) + t` when the right side is a representative of minimal absolute value. -/
lemma vma_add_of (a : ZMod N0) (t : ℤ) (h1 : -(N0 : ℤ) < 2 * (a.valMinAbs + t)) (h2 : 2 * (a.valMinAbs + t) ≤ N0) :
    (a + (t : ZMod N0)).valMinAbs = a.valMinAbs + t := by
  rw [ZMod.valMinAbs_spec]
  refine ⟨by push_cast; ring, ?_⟩
  rw [Set.mem_Ioc]
  constructor <;> linarith

/-- **Two sites of a bond lift to the two ends of a bond** when the lift of the first is well inside the torus. -/
lemma liftZ_add_unit (c : Zp) (x : Pt N0) (μ : Fin 4)
    (h : ∀ ν, -(N0 : ℤ) < 2 * ((x ν - (c ν : ZMod N0)).valMinAbs + 1) ∧
      2 * ((x ν - (c ν : ZMod N0)).valMinAbs + 1) ≤ N0) :
    liftZ c (x + unit N0 μ) = liftZ c x + DomSeq.ez μ := by
  funext ν
  simp only [liftZ, Pi.add_apply, DomSeq.ez, unit]
  by_cases hν : ν = μ
  · subst hν
    simp only [Pi.single_eq_same]
    have e : x ν + 1 - (c ν : ZMod N0) = (x ν - (c ν : ZMod N0)) + ((1 : ℤ) : ZMod N0) := by push_cast; ring
    rw [e, vma_add_of _ 1 (by have := (h ν).1; linarith) (h ν).2]
    ring
  · simp [Pi.single_eq_of_ne hν]

/-- **The distance of a site to a half-integer point of the torus**: `‖(x_ν + ½ ... )‖`: for an integer `c`,
`‖(x_ν - c - ½)a₀‖ = |vma(x_ν - c) - ½|a₀`. -/
lemma norm_site_sub_half (S : Lattices.SeqDom) (x : Site (SequenceAverages.N0 S)) (cI : Zp) (ν : Fin 4) :
    ‖S.ef x ν - (((((cI ν : ℝ) + 1 / 2) * Lattices.eta S.L S.k : ℝ)) : AddCircle (Lattices.ellT S.L S.mT))‖ =
      |((x ν - (cI ν : ZMod (SequenceAverages.N0 S))).valMinAbs : ℝ) - 1 / 2| * Lattices.eta S.L S.k := by
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = (x ν - (cI ν : ZMod (SequenceAverages.N0 S))).valMinAbs := ⟨_, rfl⟩
  rw [← hd]
  have heta := Lattices.eta_pos (k := S.k) S.Lpos
  have hN := Lattices.ellT_eq_N (k := S.k) (m := S.mT) S.Lpos (SequenceAverages.N0_eq S)
  have hNpos : 0 < SequenceAverages.N0 S := Nat.pos_of_ne_zero (NeZero.ne _)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ((x ν).val : ℤ) - cI ν = d + k * SequenceAverages.N0 S := by
    have h1 : ((((x ν).val : ℤ) - cI ν : ℤ) : ZMod (SequenceAverages.N0 S)) = ((d : ℤ) : ZMod (SequenceAverages.N0 S)) := by
      rw [hd, ZMod.coe_valMinAbs]; push_cast; rw [ZMod.natCast_zmod_val]
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
    exact ⟨-k, by linarith⟩
  have he : S.ef x ν - (((((cI ν : ℝ) + 1 / 2) * Lattices.eta S.L S.k : ℝ)) : AddCircle (Lattices.ellT S.L S.mT)) =
      (((((d : ℝ) - 1 / 2) * Lattices.eta S.L S.k : ℝ)) : AddCircle (Lattices.ellT S.L S.mT)) := by
    show ((((x ν).val : ℝ) * Lattices.eta S.L S.k : ℝ) : AddCircle (Lattices.ellT S.L S.mT)) - _ = _
    rw [← AddCircle.coe_sub]
    have : ((x ν).val : ℝ) * Lattices.eta S.L S.k - ((cI ν : ℝ) + 1 / 2) * Lattices.eta S.L S.k =
        ((d : ℝ) - 1 / 2) * Lattices.eta S.L S.k + (k : ℝ) * Lattices.ellT S.L S.mT := by
      have hk' : ((x ν).val : ℝ) - cI ν = d + k * SequenceAverages.N0 S := by exact_mod_cast hk
      rw [hN]; linear_combination Lattices.eta S.L S.k * hk'
    rw [this, AddCircle.coe_add, Lattices.coe_int_mul_period, add_zero]
  rw [he, (AddCircle.norm_coe_eq_abs_iff _ (by rw [hN]; positivity)).2]
  · rw [abs_mul, abs_of_pos heta]
  · have hdm := ZMod.valMinAbs_mem_Ioc (x ν - (cI ν : ZMod (SequenceAverages.N0 S)))
    rw [← hd, Set.mem_Ioc] at hdm
    have h2 : (d : ℝ) * 2 ≤ SequenceAverages.N0 S := by exact_mod_cast hdm.2
    have hdi : -(SequenceAverages.N0 S : ℤ) + 2 ≤ 2 * d := by
      have := hdm.1
      have hev := SequenceAverages.N0_eq S
      omega
    have h1' : (-(SequenceAverages.N0 S : ℝ)) + 2 ≤ 2 * d := by exact_mod_cast hdi
    rw [abs_mul, abs_of_pos heta, hN, abs_of_pos (by positivity : (0 : ℝ) < SequenceAverages.N0 S * Lattices.eta S.L S.k)]
    have hab : |(d : ℝ) - 1 / 2| ≤ (SequenceAverages.N0 S : ℝ) / 2 := by
      rw [abs_le]; constructor <;> linarith
    calc |(d : ℝ) - 1 / 2| * Lattices.eta S.L S.k ≤ (SequenceAverages.N0 S : ℝ) / 2 * Lattices.eta S.L S.k :=
          mul_le_mul_of_nonneg_right hab heta.le
      _ = _ := by ring

section Cube

open Lattices WalkBridge PartitionUnity

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) (q : (WalkBridge.toScales S hM hR).Idx)

/-- The integer point below the centre of the cube `q` (the centre is `cI + ½`, in the unit `a₀`). -/
def cubeCI : Zp := fun ν => ((S.L ^ (S.mM + (q.1 : ℕ)) : ℕ) : ℤ) * ((q.2 ν).val : ℤ) + Blocks.half S.L (S.mM + (q.1 : ℕ))

lemma cubeC_eq (ν : Fin 4) :
    cubeC hM hR (q := q) ν = (((((cubeCI hM hR q ν : ℝ) + 1 / 2) * eta S.L S.k : ℝ)) : AddCircle (ellT S.L S.mT)) := by
  show ((cen ((WalkBridge.toScales S hM hR).s q.1) q.2 ν : ℝ) : AddCircle (ellT S.L S.mT)) = _
  congr 1
  have hh : (2 * Blocks.half S.L (S.mM + (q.1 : ℕ)) + 1 : ℝ) = (S.L : ℝ) ^ (S.mM + (q.1 : ℕ)) := by
    exact_mod_cast Blocks.two_half_add_one S.L_odd _
  show sM S q.1 * (((q.2 ν).val : ℝ) + 1 / 2) = _
  simp only [sM, sp, cubeCI]
  push_cast
  rw [pow_add] at hh
  linear_combination (-(eta S.L S.k) / 2) * hh

/-- **The sites of `□̃ⁿ` are those whose lifts lie in the box** of side `2(n + 1)L^{m_M + j}` around the centre. -/
lemma mem_tcube_iff (n : ℕ) (x : Site (SequenceAverages.N0 S)) :
    x ∈ tcube S q.1 (cubeC hM hR (q := q)) n ↔
      liftZ (cubeCI hM hR q) x ∈ Blocks.Box (fun ν => cubeCI hM hR q ν - ((n + 1 : ℕ) : ℤ) * ((S.L ^ (S.mM + (q.1 : ℕ)) : ℕ) : ℤ) + 1)
        (2 * (n + 1) * S.L ^ (S.mM + (q.1 : ℕ))) := by
  have heta := eta_pos (k := S.k) S.Lpos
  have hR' : ∀ ν, ‖(S.ef x - cubeC hM hR (q := q)) ν‖ =
      |(((x ν - (cubeCI hM hR q ν : ZMod (SequenceAverages.N0 S))).valMinAbs : ℤ) : ℝ) - 1 / 2| * eta S.L S.k := by
    intro ν
    rw [Pi.sub_apply, cubeC_eq hM hR q ν]
    exact norm_site_sub_half S x _ ν
  have hsM : ((n : ℝ) + 1) * sM S q.1 = (((n + 1 : ℕ) : ℝ) * ((S.L ^ (S.mM + (q.1 : ℕ)) : ℕ) : ℝ)) * eta S.L S.k := by
    simp only [sM, sp]; push_cast; ring
  show dist (S.ef x) (cubeC hM hR (q := q)) ≤ ((n : ℝ) + 1) * sM S q.1 ↔ _
  rw [dist_eq_norm, hsM, pi_norm_le_iff_of_nonneg (by positivity)]
  simp only [hR', Blocks.Box, Set.mem_setOf_eq, liftZ]
  refine forall_congr' fun ν => ?_
  set d := (x ν - (cubeCI hM hR q ν : ZMod (SequenceAverages.N0 S))).valMinAbs
  set A : ℤ := ((n + 1 : ℕ) : ℤ) * ((S.L ^ (S.mM + (q.1 : ℕ)) : ℕ) : ℤ)
  have hA : (((n + 1 : ℕ) : ℝ) * ((S.L ^ (S.mM + (q.1 : ℕ)) : ℕ) : ℝ)) = (A : ℝ) := by simp [A]
  rw [hA, mul_le_mul_iff_of_pos_right heta, abs_le]
  have e2 : ((2 * (n + 1) * S.L ^ (S.mM + (q.1 : ℕ)) : ℕ) : ℤ) = 2 * A := by simp [A]; ring
  rw [e2]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : -A + 1 ≤ d := by
      have : ((-A + 1 : ℤ) : ℝ) - 1 < d := by push_cast; linarith
      have : -A + 1 - 1 < d := by exact_mod_cast this
      omega
    have h2' : d ≤ A := by
      have : (d : ℝ) < A + 1 := by linarith
      have : d < A + 1 := by exact_mod_cast this
      omega
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    have h1' : (-A + 1 : ℝ) ≤ d := by exact_mod_cast (show -A + 1 ≤ d by omega)
    have h2' : (d : ℝ) ≤ A := by exact_mod_cast (show d ≤ A by omega)
    constructor <;> linarith

end Cube

section Bond

open Lattices WalkBridge PartitionUnity

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) (q : (WalkBridge.toScales S hM hR).Idx)

/-- The corner of the box of `□̃⁹`. -/
def cubeC0 : Zp := fun ν => cubeCI hM hR q ν - ((9 + 1 : ℕ) : ℤ) * ((S.L ^ (S.mM + (q.1 : ℕ)) : ℕ) : ℤ) + 1

/-- **The box of `□̃⁹` is aligned to the grid of side `Ma_j`.** -/
lemma cubeC0_aligned (ν : Fin 4) :
    (cubeC0 hM hR q ν + Blocks.half S.L ((q.1 : ℕ) + S.mM)) % ((S.L ^ ((q.1 : ℕ) + S.mM) : ℕ) : ℤ) = 0 := by
  have hh : (2 * Blocks.half S.L (S.mM + (q.1 : ℕ)) + 1 : ℤ) = ((S.L ^ (S.mM + (q.1 : ℕ)) : ℕ) : ℤ) := by
    exact_mod_cast Blocks.two_half_add_one S.L_odd _
  have e : (q.1 : ℕ) + S.mM = S.mM + (q.1 : ℕ) := by omega
  rw [e]
  apply Int.emod_eq_zero_of_dvd
  refine ⟨((q.2 ν).val : ℤ) - 9, ?_⟩
  simp only [cubeC0, cubeCI]
  push_cast at hh ⊢
  linear_combination hh

/-- **The sites of a bond of `□̃⁹` lift to a bond of the box** (`20Ma_k < ℓ_𝕋`, that is `10L^{m_M} < L^{m_𝕋}`). -/
lemma lift_bond (hT : 10 * S.L ^ S.mM < S.L ^ S.mT) {x : Site (SequenceAverages.N0 S)} (μ : Fin 4)
    (hx : x ∈ tcube S q.1 (cubeC hM hR (q := q)) 9) :
    liftZ (cubeCI hM hR q) (x + unit _ μ) = liftZ (cubeCI hM hR q) x + Blocks.DomSeq.ez μ := by
  refine liftZ_add_unit _ x μ fun ν => ?_
  have hb := ((mem_tcube_iff hM hR q 9 x).1 hx) ν
  simp only [liftZ] at hb
  set A : ℤ := ((S.L ^ (S.mM + (q.1 : ℕ)) : ℕ) : ℤ)
  have hN : (SequenceAverages.N0 S : ℤ) = 2 * ((S.L ^ (S.mT + S.k) : ℕ) : ℤ) := by
    rw [SequenceAverages.N0_eq S]; push_cast; ring
  have hjk : (q.1 : ℕ) ≤ S.k := Nat.lt_succ_iff.1 q.1.2
  have hLk : 1 ≤ S.L ^ S.k := Nat.one_le_pow _ _ S.Lpos
  have hpow : 10 * S.L ^ (S.mM + (q.1 : ℕ)) + 1 ≤ S.L ^ (S.mT + S.k) := by
    have h1 : S.L ^ (S.mM + (q.1 : ℕ)) ≤ S.L ^ (S.mM + S.k) :=
      Nat.pow_le_pow_right (by have := S.three_le_L; omega) (by omega)
    have h2 : (10 * S.L ^ S.mM + 1) * S.L ^ S.k ≤ S.L ^ S.mT * S.L ^ S.k := Nat.mul_le_mul_right _ hT
    have e1 : S.L ^ (S.mM + S.k) = S.L ^ S.mM * S.L ^ S.k := pow_add _ _ _
    have e2 : S.L ^ (S.mT + S.k) = S.L ^ S.mT * S.L ^ S.k := pow_add _ _ _
    nlinarith
  have hpowZ : 10 * A + 1 ≤ ((S.L ^ (S.mT + S.k) : ℕ) : ℤ) := by simp only [A]; exact_mod_cast hpow
  have hA1 : 1 ≤ A := by
    have : 1 ≤ S.L ^ (S.mM + (q.1 : ℕ)) := Nat.one_le_pow _ _ S.Lpos
    simp only [A]; exact_mod_cast this
  have e2 : ((2 * (9 + 1) * S.L ^ (S.mM + (q.1 : ℕ)) : ℕ) : ℤ) = 20 * A := by simp only [A]; push_cast; ring
  rw [e2] at hb
  push_cast at hb
  constructor <;> omega

end Bond

end WalkLocal
end CoreLean

end
