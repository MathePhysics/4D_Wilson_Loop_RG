module

public import CoreLean.WilsonLoop.Core.FinerSum

/-!
# The counts of the boundary terms

`lem:boundary-geometry`(iv) (Core, `BALABAN_CORE.tex`), as statements on finite families of terms `τ` with domains
`X_τ ∈ 𝐃_j`, `j ≤ n`, layers `i(τ) ≤ n`, and weights `w_τ ≥ 0`.

* `sum_boundary_count_le` (`eq:boundary-geometry`): if for every cube `Δ` of `π_i` the weights of the terms with
  `max{i(τ), j} = i` and `Δ ⊂ X^{(i)}` have a sum of at most `N_i`, then
  `Σ_{X̂ ⊂ Y} ω^{max{0, n - i(τ) - 1}} w_τ ≤ #(Y) Σ_i L^{4(n-i)} ω^{max{0, n - i - 1}} N_i`.
* `sum_far_count_le` (`eq:boundary-geometry-far`): the sum of `e^{-κd_j(X)}` over the pairs `(j, X)` with
  `d_j(X) ≥ 6L^{n+1-j}` and `X̂ ⊂ Y` is at most `D₇ #(Y)`.
-/

@[expose] public section

open Finset Real
open scoped Classical

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages RetainedSmallField

section Grids

variable {m n : ℕ} [NeZero m] {gr : Fin (n + 1) → CubeGrid m} {G : CubeGrid m}


/-- **`eq:boundary-geometry`** for nested grids. -/
theorem sum_grid_count_le (hgr : ∀ i j : Fin (n + 1), i ≤ j → (gr i).side ∣ (gr j).side) (hG : ∀ i, (gr i).side ∣ G.side)
    {ι : Type*} {T : Finset ι} {idx : ι → Σ a, Finset (gr a).Idx} (hT : ∀ τ ∈ T, Cubes.IsConn (idx τ).2)
    {lay : ι → ℕ} (hlay : ∀ τ ∈ T, lay τ ≤ n) {w : ι → ℝ} (hw : ∀ τ ∈ T, 0 ≤ w τ) {Nc : Fin (n + 1) → ℝ}
    (hN : ∀ (i : Fin (n + 1)) (Δ : (gr i).Idx),
      ∑ τ ∈ T with max (lay τ) (idx τ).1 = (i : ℕ) ∧
        Δ ∈ CubeGrid.cover (gr (idx τ).1) (gr i) (idx τ).2, w τ ≤ Nc i)
    {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (Y : Finset G.Idx) :
    ∑ τ ∈ T with CubeGrid.cover (gr (idx τ).1) G (idx τ).2 ⊆ Y, ω ^ (n - lay τ - 1) * w τ ≤
      #Y * ∑ i : Fin (n + 1), ((G.side / (gr i).side : ℕ) : ℝ) ^ 4 * ω ^ (n - (i : ℕ) - 1) * Nc i := by
  -- the pairs of a layer and a cube of its grid in `Y`
  have hcube : ∀ τ ∈ T, CubeGrid.cover (gr (idx τ).1) G (idx τ).2 ⊆ Y → ∃ i : Fin (n + 1), max (lay τ) (idx τ).1 = (i : ℕ) ∧
      ∃ Δ ∈ CubeGrid.refine (gr i) G Y,
        Δ ∈ CubeGrid.cover (gr (idx τ).1) (gr i) (idx τ).2 := fun τ hτ hY => by
    have hj := (idx τ).1.2
    have hl := hlay τ hτ
    have hi : max (lay τ) ((idx τ).1 : ℕ) < n + 1 := max_lt (by omega) hj
    refine ⟨⟨_, hi⟩, rfl, ?_⟩
    obtain ⟨q, hq⟩ := (hT τ hτ).nonempty
    refine ⟨_, ?_, Finset.mem_image_of_mem _ hq⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have hd1 : (gr (idx τ).1).side ∣ (gr ⟨_, hi⟩).side :=
      hgr _ _ (Fin.le_def.2 (le_max_right _ _))
    set x := (gr (idx τ).1).centre q with hx
    have e1 := CubeGrid.cubeOf_centre_eq_parent hd1 q
    have e2 := CubeGrid.parent_cubeOf (hG ⟨_, hi⟩) x
    have e3 := CubeGrid.cubeOf_centre_eq_parent (hG (idx τ).1) q
    rw [← e1, e2, e3]
    exact hY (Finset.mem_image_of_mem _ hq)
  calc ∑ τ ∈ T with CubeGrid.cover (gr (idx τ).1) G (idx τ).2 ⊆ Y, ω ^ (n - lay τ - 1) * w τ
      ≤ ∑ τ ∈ T with CubeGrid.cover (gr (idx τ).1) G (idx τ).2 ⊆ Y, ∑ i : Fin (n + 1), ∑ Δ ∈ CubeGrid.refine (gr i) G Y,
          if max (lay τ) (idx τ).1 = (i : ℕ) ∧
            Δ ∈ CubeGrid.cover (gr (idx τ).1) (gr i) (idx τ).2 then
              ω ^ (n - (i : ℕ) - 1) * w τ else 0 := by
        refine Finset.sum_le_sum fun τ hτ => ?_
        obtain ⟨hτ, hY⟩ := Finset.mem_filter.1 hτ
        obtain ⟨i, hi, Δ, hΔ, hΔX⟩ := hcube τ hτ hY
        have hnn : ∀ (i : Fin (n + 1)) Δ, 0 ≤ if max (lay τ) (idx τ).1 = (i : ℕ) ∧
            Δ ∈ CubeGrid.cover (gr (idx τ).1) (gr i) (idx τ).2 then
              ω ^ (n - (i : ℕ) - 1) * w τ else 0 := fun i Δ => by
          split_ifs
          · exact mul_nonneg (pow_nonneg hω0 _) (hw τ hτ)
          · exact le_rfl
        refine le_trans ?_ (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun Δ _ => hnn i Δ) (Finset.mem_univ i))
        refine le_trans ?_ (Finset.single_le_sum (fun Δ _ => hnn i Δ) hΔ)
        rw [ite_eq_left ⟨hi, hΔX⟩]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hω0 hω1 ?_) (hw τ hτ)
        have := le_max_left (lay τ) ((idx τ).1 : ℕ)
        omega
    _ ≤ ∑ τ ∈ T, ∑ i : Fin (n + 1), ∑ Δ ∈ CubeGrid.refine (gr i) G Y,
          if max (lay τ) (idx τ).1 = (i : ℕ) ∧
            Δ ∈ CubeGrid.cover (gr (idx τ).1) (gr i) (idx τ).2 then
              ω ^ (n - (i : ℕ) - 1) * w τ else 0 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun τ hτ _ =>
          Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun Δ _ => ?_
        split_ifs
        · exact mul_nonneg (pow_nonneg hω0 _) (hw τ hτ)
        · exact le_rfl
    _ = ∑ i : Fin (n + 1), ∑ Δ ∈ CubeGrid.refine (gr i) G Y, ω ^ (n - (i : ℕ) - 1) *
          ∑ τ ∈ T with max (lay τ) (idx τ).1 = (i : ℕ) ∧
            Δ ∈ CubeGrid.cover (gr (idx τ).1) (gr i) (idx τ).2, w τ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Δ _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
    _ ≤ ∑ i : Fin (n + 1), ∑ _Δ ∈ CubeGrid.refine (gr i) G Y, ω ^ (n - (i : ℕ) - 1) * Nc i :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun Δ _ => mul_le_mul_of_nonneg_left (hN i Δ) (pow_nonneg hω0 _)
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul, CubeGrid.card_refine (hG i)]
        push_cast
        ring

/-- **`eq:boundary-geometry-far`** for nested grids: the pairs `(j, X)` with `d_j(X) ≥ n + 1 - j`. -/
theorem sum_grid_far_le (hG : ∀ i, (gr i).side ∣ G.side) {T : Finset (Σ a, Finset (gr a).Idx)} (hT : ∀ i ∈ T, Cubes.IsConn i.2)
    (hfar : ∀ i ∈ T, (n : ℝ) + 1 - (i.1 : ℕ) ≤ (gr i.1).linSize i.2) {κ : ℝ} (hκ : kappaC + 5 ≤ κ)
    (hbig : ∀ i ∈ T, ((G.side / (gr i.1).side : ℕ) : ℝ) ≤ 1 + (gr i.1).linSize i.2) (Y : Finset G.Idx) :
    ∑ i ∈ T with CubeGrid.cover (gr i.1) G i.2 ⊆ Y, exp (-(κ * (gr i.1).linSize i.2)) ≤ #Y * PolymerGrid.D7 := by
  have hD7 : (0 : ℝ) < PolymerGrid.D7 := PolymerGrid.D7_pos
  -- one scale
  have hscale : ∀ a : Fin (n + 1), ∑ X : Finset (gr a).Idx with (⟨a, X⟩ : Σ a, Finset (gr a).Idx) ∈ T ∧
      CubeGrid.cover (gr a) G X ⊆ Y, exp (-(κ * (gr a).linSize X)) ≤ (1 / 2 : ℝ) ^ (n + 1 - (a : ℕ)) * (#Y * PolymerGrid.D7) :=
    fun a => by
    have h1 := sum_cover_subset_le (hG a) (κ := κ - 1) (by linarith only [hκ]) Y
      (𝒳 := univ.filter fun X => (⟨a, X⟩ : Σ a, Finset (gr a).Idx) ∈ T ∧ CubeGrid.cover (gr a) G X ⊆ Y) fun X hX =>
        ⟨hT _ (Finset.mem_filter.1 hX).2.1, (Finset.mem_filter.1 hX).2.2⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun X hX => ?_
    have h2 := (Finset.mem_filter.1 hX).2.1
    have h4 : (n : ℝ) + 1 - (a : ℕ) ≤ (gr a).linSize X := hfar _ h2
    have h5 : ((G.side / (gr a).side : ℕ) : ℝ) ≤ 1 + (gr a).linSize X := hbig _ h2
    set d := (gr a).linSize X with hd
    have ha := Nat.lt_succ_iff.1 a.2
    have ht : (0 : ℝ) < ((G.side / (gr a).side : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_pos (Nat.le_of_dvd G.side_pos (hG a)) (gr a).side_pos
    have h6 : exp (-d) ≤ (1 / 2 : ℝ) ^ (n + 1 - (a : ℕ)) := by
      have h7 : (((n + 1 - (a : ℕ) : ℕ)) : ℝ) ≤ d := by
        rw [Nat.cast_sub (by omega)]; push_cast; exact h4
      calc exp (-d) ≤ exp (-((n + 1 - (a : ℕ) : ℕ) : ℝ)) := exp_le_exp.2 (by linarith only [h7])
        _ = (exp (-1)) ^ (n + 1 - (a : ℕ)) := by rw [← exp_nat_mul]; congr 1; ring
        _ ≤ (1 / 2 : ℝ) ^ (n + 1 - (a : ℕ)) := by
          refine pow_le_pow_left₀ (exp_pos _).le ?_ _
          rw [exp_neg, one_div]
          exact inv_anti₀ two_pos (by linarith only [add_one_le_exp (1 : ℝ)])
    have h8 : 1 ≤ (1 + d) ^ 4 / ((G.side / (gr a).side : ℕ) : ℝ) ^ 4 := by
      rw [← div_pow]
      exact one_le_pow₀ ((one_le_div ht).2 h5)
    have h9 : exp (-(κ * d)) = exp (-d) * exp (-((κ - 1) * d)) := by rw [← exp_add]; congr 1; ring
    rw [h9]
    exact mul_le_mul h6 (le_mul_of_one_le_right (exp_pos _).le h8) (exp_pos _).le (by positivity)
  have hsplit : ∑ i ∈ T with CubeGrid.cover (gr i.1) G i.2 ⊆ Y, exp (-(κ * (gr i.1).linSize i.2)) = ∑ a : Fin (n + 1),
      ∑ X : Finset (gr a).Idx with (⟨a, X⟩ : Σ a, Finset (gr a).Idx) ∈ T ∧ CubeGrid.cover (gr a) G X ⊆ Y,
        exp (-(κ * (gr a).linSize X)) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun i _ => i) (fun i hi => ?_) (fun _ _ _ _ h => h) (fun i hi => ?_) fun _ _ => rfl
    · exact Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_filter.1 hi⟩⟩
    · exact ⟨i, Finset.mem_filter.2 (Finset.mem_filter.1 (Finset.mem_sigma.1 hi).2).2, rfl⟩
  rw [hsplit]
  refine (Finset.sum_le_sum fun a _ => hscale a).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_of_le_one_left (by positivity) ?_
  have h1 : ∑ a : Fin (n + 1), (1 / 2 : ℝ) ^ (n + 1 - (a : ℕ)) = ∑ a ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (a + 1) := by
    rw [← Fin.sum_univ_eq_sum_range (fun a => (1 / 2 : ℝ) ^ (a + 1)) (n + 1), ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
    have := a.2
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  rw [h1]
  have h2 : ∀ K : ℕ, ∑ a ∈ Finset.range K, (1 / 2 : ℝ) ^ (a + 1) = 1 - (1 / 2) ^ K := fun K => by
    induction K with
    | zero => norm_num
    | succ K ih => rw [Finset.sum_range_succ, ih]; ring
  rw [h2]
  have : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
  linarith only [this]

end Grids

variable {S : SeqDom} {n : ℕ} {hn : n ≤ S.k}

/-- **`eq:boundary-geometry`** (`lem:boundary-geometry`(iv)). -/
theorem sum_boundary_count_le {ι : Type*} {T : Finset ι} {idx : ι → FinerIdx hn} (hT : ∀ τ ∈ T, Cubes.IsConn (idx τ).2)
    {lay : ι → ℕ} (hlay : ∀ τ ∈ T, lay τ ≤ n) {w : ι → ℝ} (hw : ∀ τ ∈ T, 0 ≤ w τ) {Nc : Fin (n + 1) → ℝ}
    (hN : ∀ (i : Fin (n + 1)) (Δ : (FinerIdx.grid hn i).Idx),
      ∑ τ ∈ T with max (lay τ) (idx τ).1 = (i : ℕ) ∧
        Δ ∈ CubeGrid.cover (FinerIdx.grid hn (idx τ).1) (FinerIdx.grid hn i) (idx τ).2, w τ ≤ Nc i)
    {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (Y : Finset (scaleGrid S n).Idx) :
    ∑ τ ∈ T with (idx τ).hat ⊆ Y, ω ^ (n - lay τ - 1) * w τ ≤
      #Y * ∑ i : Fin (n + 1), (S.L : ℝ) ^ (4 * (n - (i : ℕ))) * ω ^ (n - (i : ℕ) - 1) * Nc i := by
  refine (sum_grid_count_le (gr := FinerIdx.grid hn) (G := stepGrid S hn)
    (fun i j hij => pow_dvd_pow _ (Nat.add_le_add_left hij _)) (fun i => side_dvd i) hT hlay hw hN hω0 hω1 Y).trans_eq ?_
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [side_div, pow_mul']
  push_cast
  rfl

/-- **`eq:boundary-geometry-far`** (`lem:boundary-geometry`(iv)): the pairs `(j, X)` with `d_j(X) ≥ 6L^{n+1-j}`. -/
theorem sum_far_count_le {T : Finset (FinerIdx hn)} (hT : ∀ i ∈ T, Cubes.IsConn i.2)
    (hfar : ∀ i ∈ T, 6 * (S.L : ℝ) ^ (n + 1 - (i.1 : ℕ)) ≤ i.size) {κ : ℝ} (hκ : kappaC + 5 ≤ κ)
    (Y : Finset (scaleGrid S n).Idx) :
    ∑ i ∈ T with i.hat ⊆ Y, exp (-(κ * i.size)) ≤ #Y * PolymerGrid.D7 := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL2 : (2 : ℝ) ≤ S.L := by exact_mod_cast (by have := S.three_le_L; omega : 2 ≤ S.L)
  refine sum_grid_far_le (gr := FinerIdx.grid hn) (G := stepGrid S hn) (fun i => side_dvd i) hT (fun i hi => ?_) hκ
    (fun i hi => ?_) Y
  · refine le_trans ?_ (hfar i hi)
    have hi1 := Nat.lt_succ_iff.1 i.1.2
    have h1 : ((n + 1 - (i.1 : ℕ) : ℕ) : ℝ) ≤ (S.L : ℝ) ^ (n + 1 - (i.1 : ℕ)) :=
      (by exact_mod_cast Nat.lt_two_pow_self.le : ((n + 1 - (i.1 : ℕ) : ℕ) : ℝ) ≤ 2 ^ (n + 1 - (i.1 : ℕ))).trans
        (pow_le_pow_left₀ (by norm_num) hL2 _)
    rw [Nat.cast_sub (by omega)] at h1
    push_cast at h1
    have h2 : (0 : ℝ) ≤ (S.L : ℝ) ^ (n + 1 - (i.1 : ℕ)) := by positivity
    linarith only [h1, h2]
  · rw [side_div]
    push_cast
    have h1 := hfar i hi
    have h2 : (S.L : ℝ) ^ (n - (i.1 : ℕ)) ≤ (S.L : ℝ) ^ (n + 1 - (i.1 : ℕ)) := pow_le_pow_right₀ hL1 (by omega)
    have h3 : (0 : ℝ) ≤ (S.L : ℝ) ^ (n + 1 - (i.1 : ℕ)) := by positivity
    change (S.L : ℝ) ^ (n - (i.1 : ℕ)) ≤ 1 + FinerIdx.size i
    linarith only [h1, h2, h3]

end CoreLean.WilsonLoop

end
