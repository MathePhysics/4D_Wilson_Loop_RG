module

public import CoreLean.SA1c

@[expose] public section

/-! # `lem:space-admissible`, SA1d: the lift of a cube `□̃^m` of the walks to a box of `ℤ⁴`

For a cube `q` of the walks of a sequence and `m ≥ 0`, with `A = L^{m_M + j}` (`j` the scale of `q`) and `cI` the integer
point below the centre (`cubeCI`), the sites of `□̃^m` are the reductions of the sites of the box
`[cI - (m + 1)A + 1, cI + (m + 1)A]` of `ℤ⁴`, and when `(m + 1)A + 1 ≤ L^{m_𝕋 + k}` (half the fine period) the lift
`liftZ cI` maps `□̃^m` onto this box and the two ends of a bond of `□̃^m` to the two ends of a bond of the box.
* `cubeLo`, `cubeHi`, `liftZ_projZ`, `lift_mem_box`, `projZ_mem_tcube`, `lift_bond_m`, `projZ_liftZ`. -/

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages RetainedGauge WalkLocal WalkBridge PartitionUnity Set

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) (q : (WalkBridge.toScales S hM hR).Idx) (m : ℕ)

/-- The lower corner of the box of `□̃^m`. -/
def cubeLo : Fin 4 → ℤ := fun ν => cubeCI hM hR q ν - ((m + 1 : ℕ) : ℤ) * ((S.L ^ (S.mM + (q.1 : ℕ)) : ℕ) : ℤ) + 1

/-- The upper corner of the box of `□̃^m`. -/
def cubeHi : Fin 4 → ℤ := fun ν => cubeCI hM hR q ν + ((m + 1 : ℕ) : ℤ) * ((S.L ^ (S.mM + (q.1 : ℕ)) : ℕ) : ℤ)

lemma cubeLo_le_hi (ν : Fin 4) : cubeLo hM hR q m ν ≤ cubeHi hM hR q m ν := by
  have : 1 ≤ S.L ^ (S.mM + (q.1 : ℕ)) := Nat.one_le_pow _ _ S.Lpos
  simp only [cubeLo, cubeHi]
  push_cast
  nlinarith

lemma cubeHi_sub_lo (ν : Fin 4) :
    cubeHi hM hR q m ν - cubeLo hM hR q m ν = 2 * ((m + 1 : ℕ) : ℤ) * ((S.L ^ (S.mM + (q.1 : ℕ)) : ℕ) : ℤ) - 1 := by
  simp only [cubeLo, cubeHi]; ring

variable {hM hR q m}

/-- The lift of the reduction of a site of `ℤ⁴` close to `c` is the site. -/
lemma liftZ_projZ {c Y : Fin 4 → ℤ}
    (h : ∀ ν, -(SequenceAverages.N0 S : ℤ) < 2 * (Y ν - c ν) ∧ 2 * (Y ν - c ν) ≤ SequenceAverages.N0 S) :
    liftZ c (projZ S Y) = Y := by
  funext ν
  simp only [liftZ, projZ]
  have e : ((Y ν : ZMod (SequenceAverages.N0 S)) - (c ν : ZMod (SequenceAverages.N0 S))) =
      (0 : ZMod (SequenceAverages.N0 S)) + (((Y ν - c ν : ℤ)) : ZMod (SequenceAverages.N0 S)) := by push_cast; ring
  rw [e, vma_add_of _ _ (by simpa using (h ν).1) (by simpa using (h ν).2)]
  simp

/-- `(m + 1)A + 1 ≤ L^{m_𝕋 + k}` bounds the distance of the box of `□̃^m` to `cI` by half the fine period. -/
lemma box_half {Y : Fin 4 → ℤ}
    (hT : (m + 1) * S.L ^ (S.mM + (q.1 : ℕ)) + 1 ≤ S.L ^ (S.mT + S.k))
    (hY : ∀ ν, cubeLo hM hR q m ν ≤ Y ν ∧ Y ν ≤ cubeHi hM hR q m ν) (ν : Fin 4) :
    -(SequenceAverages.N0 S : ℤ) < 2 * (Y ν - cubeCI hM hR q ν) ∧
      2 * (Y ν - cubeCI hM hR q ν) ≤ SequenceAverages.N0 S := by
  have hN : (SequenceAverages.N0 S : ℤ) = 2 * ((S.L ^ (S.mT + S.k) : ℕ) : ℤ) := by
    rw [SequenceAverages.N0_eq S]; push_cast; ring
  have hTZ : ((m + 1 : ℕ) : ℤ) * ((S.L ^ (S.mM + (q.1 : ℕ)) : ℕ) : ℤ) + 1 ≤ ((S.L ^ (S.mT + S.k) : ℕ) : ℤ) := by
    exact_mod_cast hT
  have h1 := (hY ν).1
  have h2 := (hY ν).2
  simp only [cubeLo, cubeHi] at h1 h2
  rw [hN]
  constructor <;> linarith

/-- **The reduction of a site of the box of `□̃^m` lies in `□̃^m`.** -/
lemma projZ_mem_tcube (hT : (m + 1) * S.L ^ (S.mM + (q.1 : ℕ)) + 1 ≤ S.L ^ (S.mT + S.k)) {Y : Fin 4 → ℤ}
    (hY : ∀ ν, cubeLo hM hR q m ν ≤ Y ν ∧ Y ν ≤ cubeHi hM hR q m ν) :
    projZ S Y ∈ tcube S q.1 (cubeC hM hR (q := q)) m := by
  rw [mem_tcube_iff hM hR q m, liftZ_projZ (box_half hT hY)]
  intro ν
  have h1 := (hY ν).1
  have h2 := (hY ν).2
  simp only [cubeLo, cubeHi] at h1 h2
  push_cast at h1 h2 ⊢
  constructor <;> linarith

/-- **The lift of a site of `□̃^m` lies in the box of `□̃^m`.** -/
lemma lift_mem_box {x : Site (SequenceAverages.N0 S)} (hx : x ∈ tcube S q.1 (cubeC hM hR (q := q)) m) (ν : Fin 4) :
    cubeLo hM hR q m ν ≤ liftZ (cubeCI hM hR q) x ν ∧ liftZ (cubeCI hM hR q) x ν ≤ cubeHi hM hR q m ν := by
  have hb := ((mem_tcube_iff hM hR q m x).1 hx) ν
  simp only [cubeLo, cubeHi]
  push_cast at hb ⊢
  constructor <;> linarith [hb.1, hb.2]

/-- **The two ends of a bond of `□̃^m` lift to the two ends of a bond of the box.** -/
lemma lift_bond_m (hT : (m + 1) * S.L ^ (S.mM + (q.1 : ℕ)) + 1 ≤ S.L ^ (S.mT + S.k))
    {x : Site (SequenceAverages.N0 S)} (μ : Fin 4) (hx : x ∈ tcube S q.1 (cubeC hM hR (q := q)) m) :
    liftZ (cubeCI hM hR q) (x + unit _ μ) = liftZ (cubeCI hM hR q) x + Blocks.DomSeq.ez μ := by
  refine liftZ_add_unit _ x μ fun ν => ?_
  have hb := lift_mem_box hx ν
  have hh := box_half (Y := liftZ (cubeCI hM hR q) x) hT (lift_mem_box hx) ν
  simp only [liftZ] at hb hh
  have hN : (SequenceAverages.N0 S : ℤ) = 2 * ((S.L ^ (S.mT + S.k) : ℕ) : ℤ) := by
    rw [SequenceAverages.N0_eq S]; push_cast; ring
  have hTZ : ((m + 1 : ℕ) : ℤ) * ((S.L ^ (S.mM + (q.1 : ℕ)) : ℕ) : ℤ) + 1 ≤ ((S.L ^ (S.mT + S.k) : ℕ) : ℤ) := by
    exact_mod_cast hT
  simp only [cubeLo, cubeHi] at hb
  rw [hN] at hh ⊢
  constructor <;> linarith [hb.1, hb.2]

/-- The reduction of the lift is the site. -/
lemma projZ_liftZ (c : Fin 4 → ℤ) (x : Site (SequenceAverages.N0 S)) : projZ S (liftZ c x) = x :=
  proj_liftZ c x

end WalkFamilies
end CoreLean

end
