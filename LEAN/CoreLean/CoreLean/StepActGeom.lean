module

public import CoreLean.XPlus
public import CoreLean.DomainSum
public import CoreLean.ContractedCoarse
public import CoreLean.SFShellDecay
public import CoreLean.RetainedUnitForm

@[expose] public section

/-! # The cubes of an activity at a step (`def:fluctuation-activities`(iii), step A of `lem:activity-term`)

The unions of cubes of the grids `π_j` of a step are given by the finite sets of the indices of their cubes.
* `gctr`, `gset`: the centre of a cube of `π_j` and the union of the cubes of a set of indices, on the torus of the step;
* `coarseSet`: the indices of `Z'_0`, the smallest union of cubes of `π_{j+1}` which contains `Z_0^{∼3}`;
* `gset_far`: every point of a cube of `π_{j+1}` outside `Z'_0` has a distance of at least `Ma_j` from `Z_0`;
* `walk_far`: the points of a cube `□̃'^{r+9}` of a walk of the old sequence, `r ≤ R_W`, whose points within `a_n` meet
  a cube of `π_{n+1}` outside `Z'_0`, have a weighted distance of at least `½M` from every point of `Z_0`. -/

open Set

noncomputable section

namespace CoreLean

namespace Contracted.Grid

variable {g : Grid} {h n' : ℕ} {hn : g.n = (2 * h + 1) * n'}

lemma Kz_eq_zero {i : ℤ} (hi : |i| ≤ (h : ℤ)) : Kz h i = 0 := by
  unfold Kz
  have h1 := abs_le.1 hi
  exact Int.ediv_eq_zero_of_lt (by omega) (by push_cast; omega)

/-- **A cube of the coarser grid is the union of its fine cubes.** -/
theorem exists_fine_of_mem_coarse {C : (coarse g h n' hn).Idx} {x : g.T} (hx : x ∈ (coarse g h n' hn).cube C) :
    ∃ c : g.Idx, x ∈ g.cube c ∧ K hn c = C := by
  have ha := g.ha
  have : NeZero n' := (coarse g h n' hn).hn
  obtain ⟨z, hz, hzc⟩ := (coarse g h n' hn).lift_of_mem_cube hx
  -- the nearest fine cube in each direction
  have hi : ∀ ν, ∃ i : ℤ, |i| ≤ (h : ℤ) ∧
      |z ν - g.a * (((((2 * h + 1 : ℕ) : ℤ) * ((C ν).val : ℤ) + i : ℤ)) : ℝ)| ≤ g.a / 2 := by
    intro ν
    have h1 : |z ν - ((2 * h + 1 : ℕ) : ℝ) * g.a * ((C ν).val : ℝ)| ≤ ((2 * h + 1 : ℕ) : ℝ) * g.a / 2 := by
      have := (norm_le_pi_norm (z - (coarse g h n' hn).lift C) ν).trans hzc
      rwa [Real.norm_eq_abs] at this
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (z ν - ((2 * h + 1 : ℕ) : ℝ) * g.a * ((C ν).val : ℝ)) / g.a := ⟨_, rfl⟩
    have hta : z ν - ((2 * h + 1 : ℕ) : ℝ) * g.a * ((C ν).val : ℝ) = g.a * t := by rw [ht]; field_simp
    have htb : |t| ≤ h + 1 / 2 := by
      rw [hta, abs_mul, abs_of_pos ha] at h1
      have h2 : g.a * |t| ≤ g.a * (h + 1 / 2) := h1.trans (le_of_eq (by push_cast; ring))
      exact le_of_mul_le_mul_left h2 ha
    obtain ⟨htl, htu⟩ := abs_le.1 htb
    have hr := abs_le.1 (abs_sub_round t)
    refine ⟨max (-(h : ℤ)) (min h (round t)), abs_le.2 ⟨le_max_left _ _, max_le (by omega) (min_le_left _ _)⟩, ?_⟩
    have key : |t - ((max (-(h : ℤ)) (min h (round t)) : ℤ) : ℝ)| ≤ 1 / 2 := by
      rcases le_total (round t) (h : ℤ) with h3 | h3
      · rw [min_eq_right h3]
        rcases le_total (-(h : ℤ)) (round t) with h4 | h4
        · rw [max_eq_right h4]; exact abs_sub_round t
        · rw [max_eq_left h4]
          have h5 : ((round t : ℤ) : ℝ) ≤ ((-(h : ℤ) : ℤ) : ℝ) := by exact_mod_cast h4
          push_cast at h5 ⊢
          exact abs_le.2 ⟨by linarith only [htl], by linarith only [h5, hr.2]⟩
      · rw [min_eq_left h3, max_eq_right (by omega)]
        have h5 : (((h : ℤ) : ℤ) : ℝ) ≤ ((round t : ℤ) : ℝ) := by exact_mod_cast h3
        push_cast at h5 ⊢
        exact abs_le.2 ⟨by linarith only [h5, hr.1], by linarith only [htu]⟩
    have e : z ν - g.a * (((((2 * h + 1 : ℕ) : ℤ) * ((C ν).val : ℤ) + max (-(h : ℤ)) (min h (round t)) : ℤ)) : ℝ) =
        g.a * (t - ((max (-(h : ℤ)) (min h (round t)) : ℤ) : ℝ)) := by
      rw [mul_sub, ← hta, Int.cast_add]
      push_cast
      ring
    rw [e, abs_mul, abs_of_pos ha]
    linarith only [mul_le_mul_of_nonneg_left key ha.le]
  choose i hi1 hi2 using hi
  refine ⟨fun ν => (((((2 * h + 1 : ℕ) : ℤ) * ((C ν).val : ℤ) + i ν : ℤ)) : ZMod g.n), ?_, ?_⟩
  · refine Metric.mem_closedBall.2 ?_
    rw [← proj_int, ← hz]
    refine (dist_proj_le _ _).trans ?_
    rw [dist_eq_norm]
    exact norm_le_of_coord (by linarith only [ha]) hi2
  · funext ν
    rw [K_int (hn := hn) (v := ((2 * h + 1 : ℕ) : ℤ) * ((C ν).val : ℤ) + i ν) rfl, add_comm, Kz_add_mul,
      Kz_eq_zero (hi1 ν), zero_add, Int.cast_natCast]
    exact ZMod.natCast_zmod_val _

/-- **The coarser cubes outside `Z'_0`** are at a distance `≥ a` from `Z_0`. -/
theorem far_of_not_mem_prime {Z : Finset g.Idx} {C : (coarse g h n' hn).Idx} (hC : C ∉ prime hn (tilde (tilde Z)))
    {x z : g.T} (hx : x ∈ (coarse g h n' hn).cube C) (hz : z ∈ g.cubes Z) : g.a ≤ dist x z := by
  obtain ⟨c, hxc, rfl⟩ := exists_fine_of_mem_coarse hx
  obtain ⟨d, hd, hzd⟩ := mem_iUnion₂.1 hz
  refine far_of_not_touch (fun ht => hC (K_mem_prime (subset_tilde _ ?_))) hxc hzd
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, d, hd, touch_symm ht⟩

end Contracted.Grid

namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity RetainedSmallField Contracted Contracted.Grid
  RetainedUnit

/-- The centre of the cube of `π_j` with the index `c`. -/
def gctr (S : SeqDom) (j : ℕ) (c : (scaleGrid S j).Idx) : Tor (ellT S.L S.mT) :=
  fun ν => ((gridSide S (S.L ^ S.mM) j * ((c ν).val : ℝ) : ℝ) : AddCircle (ellT S.L S.mT))

/-- The union of the cubes of `π_j` with the indices in `X`. -/
def gset (S : SeqDom) (j : ℕ) (X : Finset (scaleGrid S j).Idx) : Set (Tor (ellT S.L S.mT)) :=
  ⋃ c ∈ X, cell (gridSide S (S.L ^ S.mM) j) (gctr S j c)

/-- The number of the cubes of `π_j` is `L` times that of `π_{j+1}` in each direction. -/
lemma scaleCells_succ (S : SeqDom) {j : ℕ} (hj : j + 1 ≤ S.k) :
    (scaleGrid S j).n = (2 * hS S + 1) * scaleCells S (j + 1) := by
  show scaleCells S j = _
  have := S.mM_le
  unfold scaleCells
  rw [← SequenceAverages.L_eq S, show S.mT + S.k - (S.mM + j) = S.mT + S.k - (S.mM + (j + 1)) + 1 by omega, pow_succ]
  ring

/-- The indices of **`Z'_0`**, the smallest union of cubes of `π_{j+1}` which contains `Z_0^{∼3}`. -/
def coarseSet (S : SeqDom) {j : ℕ} (hj : j + 1 ≤ S.k) (Z : Finset (scaleGrid S j).Idx) :
    Finset (scaleGrid S (j + 1)).Idx :=
  prime (scaleCells_succ S hj) (tilde (tilde Z))

lemma gridSide_succ (S : SeqDom) (j : ℕ) :
    gridSide S (S.L ^ S.mM) (j + 1) = ((2 * hS S + 1 : ℕ) : ℝ) * gridSide S (S.L ^ S.mM) j := by
  rw [← SequenceAverages.L_eq S]
  unfold gridSide sp
  rw [pow_succ]; ring

/-- The cubes of a torus with any description of its period. -/
lemma far_of_not_mem_prime' (g : Grid) {h n' : ℕ} (hn : g.n = (2 * h + 1) * n') {p : ℝ} (hp : g.s * g.N = p)
    {Z : Finset g.Idx} {C : (coarse g h n' hn).Idx} (hC : C ∉ prime hn (tilde (tilde Z))) {x z : Tor p}
    (hx : x ∈ cell (((2 * h + 1 : ℕ) : ℝ) * g.a)
      (fun ν => ((((2 * h + 1 : ℕ) : ℝ) * g.a * ((C ν).val : ℝ) : ℝ) : AddCircle p)))
    (hz : z ∈ ⋃ c ∈ Z, cell g.a (fun ν => ((g.a * ((c ν).val : ℝ) : ℝ) : AddCircle p))) : g.a ≤ dist x z := by
  subst hp
  exact far_of_not_mem_prime hC hx hz

/-- **Every point of a cube of `π_{j+1}` outside `Z'_0` has a distance of at least `Ma_j` from `Z_0`.** -/
theorem gset_far (S : SeqDom) {j : ℕ} (hj : j + 1 ≤ S.k) {Z : Finset (scaleGrid S j).Idx}
    {C : (scaleGrid S (j + 1)).Idx} (hC : C ∉ coarseSet S hj Z) {x z : Tor (ellT S.L S.mT)}
    (hx : x ∈ cell (gridSide S (S.L ^ S.mM) (j + 1)) (gctr S (j + 1) C)) (hz : z ∈ gset S j Z) :
    gridSide S (S.L ^ S.mM) j ≤ dist x z := by
  refine far_of_not_mem_prime' (scaleGrid S j) (scaleCells_succ S hj) (scaleGrid_period S (by omega)) hC ?_ hz
  unfold gctr at hx
  rw [gridSide_succ] at hx
  exact hx

/-- The lattice of the centres is the set of the centres of the indices. -/
lemma exists_gctr (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) {c : Tor (ellT S.L S.mT)}
    (hc : c ∈ Lat (ellT S.L S.mT) (gridSide S (S.L ^ S.mM) j)) : ∃ C, gctr S j C = c := by
  have key : ∀ (p : ℝ) (_ : gridSide S (S.L ^ S.mM) j * (scaleCells S j : ℝ) = p) (c : Tor p),
      c ∈ Lat p (gridSide S (S.L ^ S.mM) j) → ∃ C : (scaleGrid S j).Idx,
        (fun ν => ((gridSide S (S.L ^ S.mM) j * ((C ν).val : ℝ) : ℝ) : AddCircle p)) = c := by
    rintro p rfl c hc
    exact DomainGrid.exists_centre_eq hc
  exact key _ (scale_period S hj) c hc

/-- **The weighted distance of a sequence with `Ω_{n+1} = ∅`** is at least the distance divided by `a_n`. -/
lemma dF_ge_dist (T : SeqDom) {n : ℕ} (hn : T.Ω (n + 1) = ∅) (x x' : Site (SequenceAverages.N0 T)) :
    dist (T.ef x) (T.ef x') ≤ sp T.L T.k n * T.dF x x' := by
  have h := T.dF_ge_dinf hn x x'
  have hL := T.Lpos
  have hd : ‖T.ef x - T.ef x'‖ = Blocks.dinf x x' * eta T.L T.k :=
    norm_emb_sub hL (SequenceAverages.N0_eq T) x x'
  have he : 0 < eta T.L T.k := eta_pos hL
  rw [div_le_iff₀ (by positivity)] at h
  rw [dist_eq_norm, hd]
  unfold sp
  calc (Blocks.dinf x x' : ℝ) * eta T.L T.k ≤ T.dF x x' * (T.L : ℝ) ^ n * eta T.L T.k :=
        mul_le_mul_of_nonneg_right h he.le
    _ = _ := by ring

/-- **The distance of the walks which meet a cube outside `Z'_0`** (step A of the proof of `lem:activity-term`). -/
theorem walk_far (S : SeqDom) {n mw : ℕ} (hnk : n + 1 ≤ S.k) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    {RW : ℕ} (h28 : 28 ≤ S.L) (hMw : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM) (hM12 : 12 ≤ S.L ^ S.mM)
    {Z : Finset (scaleGrid S n).Idx} {q : Cube (walkSeq S n mw hmw hC) hM hR}
    (hq : (toDomainsDirichlet (walkSeq S n mw hmw hC) hM hR hD).InD q) {r : ℕ} (hr : r ≤ RW)
    {y : Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)}
    (hy : y ∈ Metric.closedBall (cubeC (S := walkSeq S n mw hmw hC) hM hR (q := q)) (((r : ℝ) + 10) * sM (walkSeq S n mw hmw hC) q.1 + sp S.L S.k n))
    {C : (scaleGrid S (n + 1)).Idx} (hCZ : C ∉ coarseSet S hnk Z)
    (hyC : y ∈ cell (gridSide S (S.L ^ S.mM) (n + 1)) (gctr S (n + 1) C))
    {x z : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))} (hx : (walkSeq S n mw hmw hC).ef x ∈ gset S n Z)
    (hz : z ∈ enl q (r + 9)) : 1 / 2 * (S.L : ℝ) ^ S.mM ≤ (walkSeq S n mw hmw hC).dF x z := by
  have hn1 : (walkSeq S n mw hmw hC).Ω (n + 1) = ∅ := by
    show (if n + 1 ≤ n then S.Ω (n + 1) else ∅) = ∅
    simp
  have han : 0 < sp S.L S.k n := Lattices.sp_pos (k := S.k) S.Lpos n
  have h1 := gset_far S hnk hCZ hyC hx
  have h2 : dist ((walkSeq S n mw hmw hC).ef z) (cubeC hM hR (q := q)) ≤
      (((r + 9 : ℕ) : ℝ) + 1) * sM (walkSeq S n mw hmw hC) q.1 := hz
  have h3 : dist y (cubeC (S := walkSeq S n mw hmw hC) hM hR (q := q)) ≤ ((r : ℝ) + 10) * sM (walkSeq S n mw hmw hC) q.1 + sp S.L S.k n := hy
  have h4 : sM (walkSeq S n mw hmw hC) q.1 ≤ sM (walkSeq S n mw hmw hC) n := sM_mono (cube_scale_le hD hn1 hq)
  have h5 : sM (walkSeq S n mw hmw hC) n = (S.L : ℝ) ^ mw * sp S.L S.k n := by
    show ((S.L ^ mw : ℕ) : ℝ) * sp S.L S.k n = _
    push_cast; ring
  have hs0 : 0 < sM (walkSeq S n mw hmw hC) q.1 := sM_pos _
  have h6 := dF_ge_dist (walkSeq S n mw hmw hC) hn1 x z
  have h6' : dist ((walkSeq S n mw hmw hC).ef x) ((walkSeq S n mw hmw hC).ef z) ≤
      sp S.L S.k n * (walkSeq S n mw hmw hC).dF x z := h6
  have hrW : (r : ℝ) ≤ RW := by exact_mod_cast hr
  -- the diameter of the enlarged cube
  have h7 : dist y ((walkSeq S n mw hmw hC).ef z) ≤ (20 + 2 * (RW : ℝ)) * ((S.L : ℝ) ^ mw * sp S.L S.k n) +
      sp S.L S.k n := by
    have t := dist_triangle y (cubeC hM hR (q := q)) ((walkSeq S n mw hmw hC).ef z)
    rw [dist_comm (cubeC hM hR (q := q))] at t
    push_cast at h2
    have h8 : (20 + 2 * (r : ℝ)) * sM (walkSeq S n mw hmw hC) q.1 ≤
        (20 + 2 * (RW : ℝ)) * ((S.L : ℝ) ^ mw * sp S.L S.k n) :=
      mul_le_mul (by linarith only [hrW]) (h5 ▸ h4) hs0.le (by positivity)
    linarith only [t, h2, h3, h8]
  have h8 : dist y ((walkSeq S n mw hmw hC).ef x) ≤ dist y ((walkSeq S n mw hmw hC).ef z) +
      dist ((walkSeq S n mw hmw hC).ef x) ((walkSeq S n mw hmw hC).ef z) := by
    rw [dist_comm ((walkSeq S n mw hmw hC).ef x)]; exact dist_triangle _ _ _
  have h9 : (20 + 2 * (RW : ℝ)) * (S.L : ℝ) * (S.L : ℝ) ^ mw ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hMw
  have h10 : (12 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hM12
  have h11 : (28 : ℝ) ≤ S.L := by exact_mod_cast h28
  have h12 : 28 * ((20 + 2 * (RW : ℝ)) * (S.L : ℝ) ^ mw) ≤ (S.L : ℝ) ^ S.mM :=
    (mul_le_mul_of_nonneg_right h11 (by positivity)).trans (le_of_eq_of_le (by ring) h9)
  have h1' : (S.L : ℝ) ^ S.mM * sp S.L S.k n ≤ dist y ((walkSeq S n mw hmw hC).ef x) := by
    refine le_of_eq_of_le ?_ h1
    unfold gridSide; push_cast; ring
  have h13 : sp S.L S.k n * ((S.L : ℝ) ^ S.mM - (20 + 2 * (RW : ℝ)) * (S.L : ℝ) ^ mw - 1) ≤
      sp S.L S.k n * (walkSeq S n mw hmw hC).dF x z := by
    linarith only [h1', h7, h8, h6']
  have h14 := le_of_mul_le_mul_left h13 han
  linarith only [h14, h12, h10]

end WalkFamilies
end CoreLean

end
