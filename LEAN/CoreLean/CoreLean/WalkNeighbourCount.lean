module

public import CoreLean.WalkCount

@[expose] public section

/-! The degree of the scalar walk graph. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom PartitionUnity WalkBridge

/-- An interval of width strictly less than `K` grid spacings contains
at most `K` distinct grid corners on the circle. -/
theorem card_grid_corners_le {ℓ s r t : ℝ} (hℓ : 0 < ℓ) (hs : 0 < s)
    {P K : ℕ} [NeZero P] (hP : ℓ = P * s) (hWidth : 2 * r / s < K) :
    (Finset.univ.filter fun m : ZMod P => |rep hℓ (t - corner s m)| ≤ r).card ≤ K := by
  classical
  let u := t / s - 1 / 2
  let lo : ℤ := ⌈u - r / s⌉
  let I := Finset.Icc lo (lo + (K : ℤ) - 1)
  have hsub : (Finset.univ.filter fun m : ZMod P => |rep hℓ (t - corner s m)| ≤ r) ⊆
      I.image (fun n : ℤ => (n : ZMod P)) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    obtain ⟨n, hn⟩ := rep_eq_sub hℓ (t - corner s m)
    rw [hn, hP] at hm
    let j : ℤ := (m.val : ℤ) + n * P
    have hEq : u - (j : ℝ) = (t - corner s m - n * (P * s)) / s := by
      dsimp only [u, j, corner]
      push_cast
      field_simp [hs.ne']
      ring
    have hNear : |u - (j : ℝ)| ≤ r / s := by
      rw [hEq, abs_div, abs_of_pos hs]
      exact div_le_div_of_nonneg_right hm hs.le
    have hB := abs_le.mp hNear
    have hjlo : lo ≤ j := Int.ceil_le.mpr (by linarith only [hB.2])
    have hLo : u - r / s ≤ (lo : ℝ) := Int.le_ceil _
    have hjhi : j < lo + (K : ℤ) := by
      exact_mod_cast (show (j : ℝ) < (lo : ℝ) + K by
        have hw : 2 * (r / s) < K := by simpa only [mul_div_assoc] using hWidth
        linarith only [hB.1, hLo, hw])
    have hj : (j : ZMod P) = m := by
      dsimp only [j]
      push_cast
      rw [ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hjlo, by omega⟩, hj⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Int.card_Icc]
  omega

/-- Meeting walk cubes cannot differ in scale by two or more. -/
theorem walk_cube_scales_of_near {S : SeqDom}
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {q q' : (WalkBridge.toScales S hM hR).Idx}
    (hq : (WalkBridge.toDomains S hM hR).InD q) (hq' : (WalkBridge.toDomains S hM hR).InD q')
    (hDist : dist (cubeC hM hR (q := q)) (cubeC hM hR (q := q')) ≤
      sM S q.1 + sM S q'.1) :
    (q.1 : ℕ) ≤ (q'.1 : ℕ) + 1 ∧ (q'.1 : ℕ) ≤ (q.1 : ℕ) + 1 := by
  have noGap {b c : (WalkBridge.toScales S hM hR).Idx}
      (hb : (WalkBridge.toDomains S hM hR).InD b) (hc : (WalkBridge.toDomains S hM hR).InD c)
      (hbc : dist (cubeC hM hR (q := b)) (cubeC hM hR (q := c)) ≤ sM S b.1 + sM S c.1)
      (hgap : (b.1 : ℕ) + 2 ≤ (c.1 : ℕ)) : False := by
    obtain ⟨G, _, hG, _, hMiss⟩ := (isWalkCube_of_InD hM hR hb).cellb
    obtain ⟨z, hz, hOut⟩ := Set.not_subset.mp hMiss
    have hzB : dist z (cubeC hM hR (q := b)) ≤ sM S b.1 := Metric.mem_closedBall.mp (hG hz)
    have hs : sM S b.1 ≤ sM S c.1 := (WalkBridge.toScales S hM hR).s_mono (by omega)
    have hcPos := sM_pos (S := S) c.1
    have hzC : dist z (cubeC hM hR (q := c)) ≤ 10 * sM S c.1 :=
      (dist_triangle z _ _).trans ((add_le_add hzB hbc).trans (by linarith only [hs, hcPos]))
    have hIn := near_mem_prev hR (isWalkCube_of_InD hM hR hc) (by omega) hzC
    exact hOut (S.Ω_anti (show (b.1 : ℕ) + 1 ≤ (c.1 : ℕ) - 1 by omega) hIn)
  constructor
  · by_contra h
    exact noGap hq' hq (by rwa [dist_comm, add_comm]) (by omega)
  · by_contra h
    exact noGap hq hq' hDist (by omega)

open Classical in
-- The count combines three dependent grids with different periods.
/-- The number of active cubes whose centre distance allows them to
meet a given active cube is at most the manuscript's `N'`. -/
theorem card_walk_cube_neighbours_le {S : SeqDom}
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q) :
    (Finset.univ.filter fun p : (WalkBridge.toScales S hM hR).Idx =>
      (WalkBridge.toDomains S hM hR).InD p ∧
        dist (cubeC hM hR (q := q)) (cubeC hM hR (q := p)) ≤ sM S q.1 + sM S p.1).card ≤
      5 ^ 4 + 3 ^ 4 + (2 * S.L + 3) ^ 4 := by
  classical
  let T := WalkBridge.toScales S hM hR
  let j := (q.1 : ℕ)
  let A := Finset.univ.filter fun i : Fin (T.k + 1) => (i : ℕ) ≤ j + 1 ∧ j ≤ (i : ℕ) + 1
  let u := cen (T.s j) q.2
  let F (i : Fin (T.k + 1)) := Fintype.piFinset fun μ : Fin 4 =>
    Finset.univ.filter fun m : ZMod (T.P i) =>
      |rep T.hℓ (u μ - corner (T.s i) m)| ≤ T.s j + T.s i
  have hsub : (Finset.univ.filter fun p : T.Idx =>
      (WalkBridge.toDomains S hM hR).InD p ∧
        dist (cubeC hM hR (q := q)) (cubeC hM hR (q := p)) ≤ sM S q.1 + sM S p.1) ⊆ A.sigma F := by
    intro p hp
    obtain ⟨_, hp, hd⟩ := Finset.mem_filter.mp hp
    have hs := walk_cube_scales_of_near hM hR hq hp hd
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2, hs.1⟩, ?_⟩
    dsimp only [F]
    rw [Fintype.mem_piFinset]
    intro μ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hd' : dT T.hℓ u (cen (T.s p.1) p.2) ≤ T.s j + T.s p.1 := by
      rw [dT_eq, ← dist_eq_norm]
      exact hd
    exact (le_dT T.hℓ u (cen (T.s p.1) p.2) μ).trans hd'
  let tag (i : Fin (T.k + 1)) : Fin 3 := if (i : ℕ) < j then 0 else if (i : ℕ) = j then 1 else 2
  let cap : Fin 3 → ℕ := ![2 * S.L + 3, 5, 3]
  have hTag (i : Fin (T.k + 1)) (hi : i ∈ A) : (tag i : ℕ) + j = (i : ℕ) + 1 := by
    have hh := (Finset.mem_filter.mp hi).2
    by_cases hlt : (i : ℕ) < j
    · simp only [tag, ite_eq_left hlt, Fin.val_zero, zero_add]
      omega
    by_cases he : (i : ℕ) = j
    · simp only [tag, ite_eq_right hlt, ite_eq_left he, Fin.val_one]
      omega
    · simp only [tag, ite_eq_right hlt, ite_eq_right he]
      omega
  have hInj : Set.InjOn tag (A : Set (Fin (T.k + 1))) := by
    intro i hi i' hi' h
    apply Fin.ext
    have e := hTag i hi
    rw [h] at e
    have e' := hTag i' hi'
    omega
  have hWidth (i : Fin (T.k + 1)) (hi : i ∈ A) :
      2 * (T.s j + T.s i) / T.s i < (cap (tag i) : ℝ) := by
    have hp := T.s_pos i
    have hh := (Finset.mem_filter.mp hi).2
    rw [div_lt_iff₀ hp]
    by_cases hlt : (i : ℕ) < j
    · have hs : T.s j = (S.L : ℝ) * T.s i := by
        rw [show j = (i : ℕ) + 1 by omega, T.hsL]
        rfl
      simp only [tag, ite_eq_left hlt, cap, Matrix.cons_val_zero]
      rw [hs]
      push_cast
      linarith only [hp]
    by_cases he : (i : ℕ) = j
    · simpa [tag, hlt, he, cap] using
        (show 2 * (T.s j + T.s j) < 5 * T.s j by linarith only [T.s_pos j])
    · have hs : T.s i = (S.L : ℝ) * T.s j := by
        rw [show (i : ℕ) = j + 1 by omega, T.hsL]
        rfl
      change 2 * (T.s j + T.s i) < (cap (tag i) : ℝ) * T.s i
      have hc : cap (tag i) = 3 := by simp [tag, hlt, he, cap]
      rw [hc, Nat.cast_ofNat]
      rw [hs]
      have hL : (2 : ℝ) < S.L := by
        exact_mod_cast (show 2 < S.L from S.three_le_L)
      nlinarith only [mul_pos (sub_pos.mpr hL) (T.s_pos j)]
  have hF (i : Fin (T.k + 1)) (hi : i ∈ A) : (F i).card ≤ (cap (tag i)) ^ 4 := by
    dsimp only [F]
    rw [Fintype.card_piFinset]
    have : NeZero (T.P i) := ⟨by have := T.hP2 i; omega⟩
    calc
      ∏ μ : Fin 4, _ ≤ ∏ _μ : Fin 4, cap (tag i) :=
        Finset.prod_le_prod fun _ _ =>
          card_grid_corners_le T.hℓ (T.s_pos i) (T.hP' i) (hWidth i hi)
      _ = _ := by simp
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_sigma]
  calc
    ∑ i ∈ A, (F i).card ≤ ∑ k : Fin 3, (cap k) ^ 4 :=
      Finset.sum_le_sum_of_injOn tag hInj (Finset.subset_univ _) hF (fun _ _ _ => Nat.zero_le _)
    _ = _ := by simp [Fin.sum_univ_three, cap, Nat.add_comm, Nat.add_left_comm]

open Classical in
/-- If each vertex has at most `B` choices for its successor, there are
at most `B ^ n` chains of length `n` from one vertex. -/
theorem card_chains_from_le {D : Type*} [Fintype D] (rel : D → D → Prop) {B : ℕ}
    (hB : ∀ q, (Finset.univ.filter (rel q)).card ≤ B) (n : ℕ) (q : D) :
    Fintype.card {f : Fin n → D // List.IsChain rel (q :: List.ofFn f)} ≤ B ^ n := by
  classical
  let Paths (k : ℕ) (v : D) := {f : Fin k → D // List.IsChain rel (v :: List.ofFn f)}
  change Fintype.card (Paths n q) ≤ B ^ n
  induction n generalizing q with
  | zero =>
    rw [pow_zero, Fintype.card_le_one_iff_subsingleton]
    exact ⟨fun f g => Subtype.ext (funext fun i => Fin.elim0 i)⟩
  | succ n ih =>
    let Next := {p : D // rel q p}
    have hPath (f : Paths (n + 1) q) :
        rel q (f.1 0) ∧ List.IsChain rel (f.1 0 :: List.ofFn (fun i : Fin n => f.1 i.succ)) := by
      have hf := f.2
      rwa [List.ofFn_succ, List.isChain_cons_cons] at hf
    let split (f : Paths (n + 1) q) : Σ p : Next, Paths n p.1 :=
      ⟨⟨f.1 0, (hPath f).1⟩, ⟨fun i => f.1 i.succ, (hPath f).2⟩⟩
    have hSplit : Function.Injective split := by
      intro f g h
      apply Subtype.ext
      funext i
      refine Fin.cases ?_ (fun k => ?_) i
      · exact congrArg (fun a : Σ p : Next, Paths n p.1 => a.1.1) h
      · exact congrArg (fun a : Σ p : Next, Paths n p.1 => a.2.1 k) h
    have hc : Fintype.card Next ≤ B := by
      simpa only [Next, Fintype.card_subtype] using hB q
    calc
      Fintype.card (Paths (n + 1) q) ≤ Fintype.card (Σ p : Next, Paths n p.1) :=
        Fintype.card_le_of_injective split hSplit
      _ = ∑ p : Next, Fintype.card (Paths n p.1) := Fintype.card_sigma
      _ ≤ ∑ _p : Next, B ^ n := Finset.sum_le_sum fun p _ => ih p.1
      _ = Fintype.card Next * B ^ n := by
        simp [Finset.sum_const]
      _ ≤ B ^ (n + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hc

end CoreLean.WalkLocal
