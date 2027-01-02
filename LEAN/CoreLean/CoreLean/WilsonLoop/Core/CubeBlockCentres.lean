module

public import CoreLean.ParamLocR
public import CoreLean.WilsonLoop.Core.CellBalls
public import CoreLean.WilsonLoop.Core.TwoRunWalkSetting

/-!
# The blocks of the cubes of the walks, and linked walks

The enlarged cubes `□̃^r` of the scale `n` are unions of the blocks of the scale `n`.  So two
enlarged cubes which meet in a site meet in a point of `𝐁`, if all layers have the scale `n`.  The
walks of the products are linked by points of `𝐁`, those of the error terms of the parametrix by
sites.

## Main statements

* `SeqDom.IsCellBall.dist_le_of_site`: a union of cells contains the open cells of its sites.
* `bc_mem_enl`: with a site of its scale a cube `□̃^r` contains the centre of the block of the site.
* `SeqDom.IsFull.linked_iff`: two walks are linked if and only if the enlarged cubes meet.

## References

* Core `def:walk-cubes`(i), `def:walk-expansion`, `lem:walk-expansion-product`,
  `lem:parametrix-walks`(i).
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies
  SmallFieldBlocks Blocks

/-! ### The cells of a union of cells -/

/-- A point of the grid `aℤ` on the circle in the interval of the radius `ρ` lies at least `a/2`
inside it, when the interval ends midway between points of the grid. -/
theorem AddCircle.norm_coe_add_half_le {p a ρ t : ℝ} (ha : 0 < a) {M : ℕ} (hp : p = M * a)
    (h₁ : ∃ w : ℤ, 2 * ρ = w * a) (h₂ : ∃ z : ℤ, t = ρ + a / 2 + z * a)
    (h : ‖(t : AddCircle p)‖ ≤ ρ) : ‖(t : AddCircle p)‖ + a / 2 ≤ ρ := by
  obtain ⟨w, hw⟩ := h₁
  obtain ⟨z, hz⟩ := h₂
  rw [AddCircle.norm_eq] at h ⊢
  set r : ℤ := round (p⁻¹ * t)
  have e : t - r * p = ρ + a / 2 + ((z - r * M : ℤ) : ℝ) * a := by rw [hz, hp]; push_cast; ring
  rw [e] at h ⊢
  set k : ℤ := z - r * M
  obtain ⟨h₃, h₄⟩ := abs_le.1 h
  have hk : (k : ℝ) ≤ -1 := by
    have : (k : ℝ) < 0 := by by_contra hk; push Not at hk; nlinarith
    exact_mod_cast Int.le_sub_one_of_lt (by exact_mod_cast this : k < 0)
  have hk' : (0 : ℝ) ≤ w + k := by
    have : (0 : ℝ) < (w + k + 1 : ℤ) := by
      push_cast
      by_contra hc
      push Not at hc
      nlinarith
    exact_mod_cast Int.lt_add_one_iff.1 (by exact_mod_cast this : 0 < w + k + 1)
  rw [← le_sub_iff_add_le]
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

namespace Lattices.SeqDom

/-- **A union of cells contains the open cells of its sites.** -/
theorem IsCellBall.dist_le_of_site {A : SeqDom} {c z : Tor (ellT A.L A.mT)} {ρ : ℝ}
    (h : A.IsCellBall c ρ) {x : Site (SequenceAverages.N0 A)} (hx : dist (A.ef x) z < a0 A / 2)
    (hxc : dist (A.ef x) c ≤ ρ) : dist z c ≤ ρ := by
  rw [dist_eq_norm] at hx hxc ⊢
  refine (pi_norm_le_iff_of_nonneg h.nonneg).2 fun i ↦ ?_
  have hi := (norm_le_pi_norm (A.ef x - c) i).trans hxc
  have hzi := (norm_le_pi_norm (A.ef x - z) i).trans_lt hx
  obtain ⟨u, hu, k, hk⟩ := h.face i
  have e : (A.ef x - c) i = (((x i).val * a0 A - u : ℝ) : AddCircle (ellT A.L A.mT)) := by
    rw [Pi.sub_apply, hu, AddCircle.coe_sub]
    rfl
  rw [e] at hi
  have hlt := AddCircle.norm_coe_add_half_le (a0_pos A) (ellT_eq_eta (S := A)) h.side
    ⟨(x i).val + k, by push_cast; linear_combination hk⟩ hi
  rw [← e] at hlt
  have htri : ‖(z - c) i‖ ≤ ‖(A.ef x - c) i‖ + ‖(A.ef x - z) i‖ := by
    refine (congrArg norm (show (z - c) i = (A.ef x - c) i - (A.ef x - z) i by
      simp only [Pi.sub_apply]; abel)).trans_le (norm_sub_le _ _)
  linarith

end Lattices.SeqDom

namespace WilsonLoop

/-! ### The blocks of the cubes -/

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

/-- **The cubes `□̃^r` are unions of blocks of their scale** (Core `def:walk-cubes`(i)): with a site
of the scale of `□` they contain the centre of its block. -/
theorem bc_mem_enl {q : Cube S hM hR} {r : ℕ} {x : Site (SequenceAverages.N0 S)}
    (hs : S.toDomSeq.sc x = q.1) (hx : x ∈ enl q r) : bc S.toDomSeq x ∈ enl q r := by
  set n := (q.1 : ℕ) with hn
  have ha := a0_pos S
  have hk : n ≤ S.k := Nat.lt_succ_iff.1 q.1.2
  have hLn : (0 : ℝ) < (S.L : ℝ) ^ n := pow_pos (by exact_mod_cast S.Lpos) n
  have hsM : sM S q.1 = (S.L : ℝ) ^ S.mM * ((S.L : ℝ) ^ n * a0 S) := by
    simp only [sM, sp]; push_cast; rfl
  have hhalf : 2 * (half S.L S.mM : ℝ) + 1 = (S.L : ℝ) ^ S.mM := by
    exact_mod_cast two_half_add_one S.L_odd S.mM
  have hd : dist (S.ef (bc S.toDomSeq x)) (S.ef x) < (S.L : ℝ) ^ n * a0 S / 2 := by
    have h := WalkFamilies.dinf_bc_le x
    rw [hs, dinf_comm] at h
    have h' := two_half_add_one S.L_odd n
    have h2 : 2 * (dinf (bc S.toDomSeq x) x : ℝ) < (S.L : ℝ) ^ n := by
      exact_mod_cast (show 2 * dinf (bc S.toDomSeq x) x < S.L ^ n by
        change dinf (bc S.toDomSeq x) x ≤ half S.L n at h
        omega)
    rw [dist_ef_eq]
    nlinarith
  have hx' : dist (S.ef x) (cubeC hM hR (q := q)) ≤ ((r : ℝ) + 1) * sM S q.1 := hx
  change dist (S.ef (bc S.toDomSeq x)) (cubeC hM hR (q := q)) ≤ ((r : ℝ) + 1) * sM S q.1
  have hlt := (dist_triangle (S.ef (bc S.toDomSeq x)) (S.ef x) (cubeC hM hR (q := q))).trans_lt
    (add_lt_add_of_lt_of_le hd hx')
  rw [dist_eq_norm] at hlt ⊢
  refine (pi_norm_le_iff_of_nonneg (by rw [hsM]; positivity)).2 fun i ↦ ?_
  have hi := (norm_le_pi_norm (S.ef (bc S.toDomSeq x) - cubeC hM hR (q := q)) i).trans_lt hlt
  -- the coordinates of the centre of the block are multiples of `Lⁿ`
  obtain ⟨z, hz⟩ : ((S.L ^ n : ℕ) : ℤ) ∣ ((bc S.toDomSeq x i).val : ℤ) := by
    have hin := inLat_bc (S := S.toDomSeq) x i
    rw [sc_bc, hs] at hin
    obtain ⟨t, ht⟩ := hin
    rw [ht, ZMod.val_intCast]
    refine (EuclideanDomain.dvd_mod_iff ?_).2 (Dvd.intro _ rfl)
    rw [N0_eq]
    exact_mod_cast (pow_dvd_pow S.L (hk.trans (Nat.le_add_left _ _))).mul_left 2
  have hz' : ((bc S.toDomSeq x i).val : ℝ) = (S.L : ℝ) ^ n * z := by exact_mod_cast hz
  have e : (S.ef (bc S.toDomSeq x) - cubeC hM hR (q := q)) i =
      (((bc S.toDomSeq x i).val * a0 S - sM S q.1 * (((q.2 i).val : ℝ) + 1 / 2) : ℝ) :
        AddCircle (ellT S.L S.mT)) := by
    rw [Pi.sub_apply, AddCircle.coe_sub]; rfl
  rw [e] at hi ⊢
  have hp : ellT S.L S.mT = ((2 * S.L ^ (S.mT + S.k - n) : ℕ) : ℝ) * ((S.L : ℝ) ^ n * a0 S) := by
    have h := ellT_eq_eta (S := S)
    rw [h, show S.mT + S.k = (S.mT + S.k - n) + n by omega]
    push_cast [Nat.add_sub_cancel]
    ring
  refine AddCircle.norm_coe_le_of_lt_add_half (mul_pos hLn ha) hp
    ⟨2 * (r + 1) * (S.L ^ S.mM : ℕ), by rw [hsM]; push_cast; ring⟩
    ⟨z - (S.L ^ S.mM : ℕ) * (q.2 i).val - half S.L S.mM - 1 - (r + 1) * (S.L ^ S.mM : ℕ), ?_⟩
    (hi.trans_eq (add_comm _ _))
  rw [hz', hsM]
  push_cast
  linear_combination ((S.L : ℝ) ^ n * a0 S / 2) * hhalf

/-- **Two walks are linked if their enlarged cubes meet** (Core `def:walk-expansion` and
`lem:parametrix-walks`(i)), where all layers have one scale. -/
theorem _root_.CoreLean.Lattices.SeqDom.IsFull.linked_iff {n RW : ℕ} (h : S.IsFull n)
    {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {ω ω' : RWalk hD RW} :
    ω.Linked ω' ↔
      (enl ω.last.1 (ω.last.2 + 4) ∩ enl ω'.first.1 (ω'.first.2 + 4)).Nonempty := by
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y.1, hy⟩, fun ⟨x, hx, hx'⟩ ↦ ?_⟩
  have hq := h.cube_scale_eq hD (ω.mem _ (List.getLast_mem ω.ne)).1
  have hq' := h.cube_scale_eq hD (ω'.mem _ (List.head_mem ω'.ne)).1
  exact ⟨⟨bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩, bc_mem_enl ((h.sc_eq x).trans hq.symm) hx,
    bc_mem_enl ((h.sc_eq x).trans hq'.symm) hx'⟩

end WilsonLoop

end CoreLean
