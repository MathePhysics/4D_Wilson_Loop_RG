module

public import CoreLean.WilsonLoop.Core.CauchyPot
public import CoreLean.WilsonLoop.Core.DomainSum
public import CoreLean.WilsonLoop.Core.LinearSizeBounds
public import CoreLean.WilsonLoop.Core.StepGrid

/-!
# The sum over the domains of the finer scales

* `finerConst`, `le_of_finer_conditions`: the bounds of `lem:finer-sum` (Core, `BALABAN_CORE.tex`) in one form, the
  conditions read as lower bounds of the linear size.
* `sum_cover_subset_le`: `lem:finer-sum` for the domains of a finer grid whose cover lies in a set `Y` of cubes.
* `FinerIdx`: the pairs `(j, X)` of a scale `j ≤ n` and a set of cubes of `π_j`.
* `sum_finer_le`: the sum in the proof of `prop:r-potentials`(iii).
-/

@[expose] public section

open Finset Real
open scoped Classical

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths PairConcrete WalkFamilies WalkBridge RetainedSmallField

/-! ### The conditions as lower bounds of the linear size -/

/-- The number `2((4096λT)⁴ + (8ΛλT)² + (λ/c)⁴)`. -/
def finerConst (Λ lam T c : ℝ) : ℝ := 2 * ((4096 * lam * T) ^ 4 + (8 * Λ * lam * T) ^ 2 + (lam / c) ^ 4)

theorem finerConst_nonneg {Λ lam T c : ℝ} : 0 ≤ finerConst Λ lam T c := by unfold finerConst; positivity

/-- **The dichotomy in the proof of `lem:finer-sum`**: with `δ = λ(1 + d)`, a number `b ≤ 2e` with
`b ≤ 32e(ΛδT)²t⁻⁴` under the three conditions is at most `e(1 + d)⁴t⁻⁴` times the constant. -/
theorem le_of_finer_conditions {Λ lam T c d t e b : ℝ} (hΛ : 0 ≤ Λ) (hlam : 0 ≤ lam) (hT : 0 ≤ T) (hc : 0 < c) (hd : 0 ≤ d)
    (ht : 1 ≤ t) (he : 0 ≤ e) (hb : b ≤ 2 * e)
    (hbc : lam * (1 + d) * (T / t) ≤ 1 / 4096 → 2 * Λ * (lam * (1 + d)) * (T / t ^ 2) ≤ 1 / 4 → lam * (1 + d) ≤ c * t →
      b ≤ 32 * e * (Λ * (lam * (1 + d)) * T) ^ 2 / t ^ 4) :
    b ≤ e * ((1 + d) ^ 4 / t ^ 4 * finerConst Λ lam T c) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hd1 : 1 ≤ 1 + d := by linarith only [hd]
  have hd0 : 0 ≤ 1 + d := zero_le_one.trans hd1
  set u := 4096 * lam * T * ((1 + d) / t) with hu
  set v := 8 * Λ * lam * T * ((1 + d) / t ^ 2) with hv
  set w := lam / c * ((1 + d) / t) with hw
  have hu0 : 0 ≤ u := by positivity
  have hv0 : 0 ≤ v := by positivity
  have hw0 : 0 ≤ w := by positivity
  have e1 : (1 + d) ^ 4 / t ^ 4 * finerConst Λ lam T c = 2 * (u ^ 4 + (8 * Λ * lam * T) ^ 2 * ((1 + d) ^ 4 / t ^ 4) + w ^ 4) := by
    rw [hu, hw, finerConst, mul_pow, mul_pow (lam / c), div_pow]; ring
  have hv2 : v ^ 2 ≤ (8 * Λ * lam * T) ^ 2 * ((1 + d) ^ 4 / t ^ 4) := by
    rw [hv, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [div_pow, ← pow_mul]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hd1 (by norm_num)) (by positivity)
  rw [e1]
  have hu4 : 0 ≤ u ^ 4 := by positivity
  have hw4 : 0 ≤ w ^ 4 := by positivity
  have hvv : 0 ≤ v ^ 2 := sq_nonneg v
  by_cases h1 : u ≤ 1
  · by_cases h2 : v ≤ 1
    · by_cases h3 : w ≤ 1
      · have c1 : lam * (1 + d) * (T / t) ≤ 1 / 4096 := by
          have : lam * (1 + d) * (T / t) = u / 4096 := by rw [hu]; ring
          rw [this]; linarith only [h1]
        have c2 : 2 * Λ * (lam * (1 + d)) * (T / t ^ 2) ≤ 1 / 4 := by
          have : 2 * Λ * (lam * (1 + d)) * (T / t ^ 2) = v / 4 := by rw [hv]; ring
          rw [this]; linarith only [h2]
        have c3 : lam * (1 + d) ≤ c * t := by
          have : lam * (1 + d) = w * (c * t) := by rw [hw]; field_simp
          rw [this]; exact mul_le_of_le_one_left (by positivity) h3
        have h4 := hbc c1 c2 c3
        have e2 : 32 * e * (Λ * (lam * (1 + d)) * T) ^ 2 / t ^ 4 = e * (1 / 2 * v ^ 2) := by rw [hv]; field_simp; ring
        rw [e2] at h4
        exact h4.trans (mul_le_mul_of_nonneg_left (by linarith only [hv2, hu4, hw4, hvv]) he)
      · have : 1 ≤ w ^ 4 := one_le_pow₀ (not_le.1 h3).le
        exact hb.trans (le_of_eq_of_le (mul_comm _ _) (mul_le_mul_of_nonneg_left (by linarith only [hv2, hu4, hvv, this]) he))
    · have : 1 ≤ v ^ 2 := one_le_pow₀ (not_le.1 h2).le
      exact hb.trans (le_of_eq_of_le (mul_comm _ _) (mul_le_mul_of_nonneg_left (by linarith only [hv2, hu4, hw4, this]) he))
  · have : 1 ≤ u ^ 4 := one_le_pow₀ (not_le.1 h1).le
    exact hb.trans (le_of_eq_of_le (mul_comm _ _) (mul_le_mul_of_nonneg_left (by linarith only [hv2, hw4, hvv, this]) he))

/-! ### The sum -/

/-- **`lem:finer-sum`**, for the domains of the grid `g` whose cover in the coarser grid `G` lies in `Y`: the number of the
cubes of `g` in a cube of `G` is cancelled by `t⁻⁴`, `t` the quotient of the sides. -/
theorem sum_cover_subset_le {n : ℕ} [NeZero n] {g G : CubeGrid n} (h : g.side ∣ G.side) {κ : ℝ} (hκ : kappaC + 4 ≤ κ)
    (Y : Finset G.Idx) {𝒳 : Finset (Finset g.Idx)} (h𝒳 : ∀ X ∈ 𝒳, Cubes.IsConn X ∧ CubeGrid.cover g G X ⊆ Y) :
    ∑ X ∈ 𝒳, exp (-(κ * g.linSize X)) * ((1 + g.linSize X) ^ 4 / ((G.side / g.side : ℕ) : ℝ) ^ 4) ≤
      #Y * PolymerGrid.D7 := by
  have ht : (0 : ℝ) < ((G.side / g.side : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd G.side_pos h) g.side_pos
  set t : ℝ := ((G.side / g.side : ℕ) : ℝ) with ht'
  have hterm : ∀ X, exp (-(κ * g.linSize X)) * ((1 + g.linSize X) ^ 4 / t ^ 4) ≤
      (t ^ 4)⁻¹ * exp (-((κ - 4) * g.linSize X)) := fun X => by
    have h0 := g.linSize_nonneg X
    have h1 : (1 + g.linSize X) ^ 4 ≤ exp (4 * g.linSize X) := by
      have h2 : 1 + g.linSize X ≤ exp (g.linSize X) := by rw [add_comm]; exact add_one_le_exp _
      refine (pow_le_pow_left₀ (by positivity) h2 4).trans_eq ?_
      rw [← exp_nat_mul]; norm_num
    have h3 : exp (-((κ - 4) * g.linSize X)) = exp (-(κ * g.linSize X)) * exp (4 * g.linSize X) := by
      rw [← exp_add]; congr 1; ring
    rw [h3, div_eq_mul_inv]
    have h4 := mul_le_mul_of_nonneg_left h1 (exp_pos (-(κ * g.linSize X))).le
    have h5 := mul_le_mul_of_nonneg_right h4 (inv_nonneg.2 (pow_pos ht 4).le)
    refine le_trans (le_of_eq ?_) (h5.trans_eq ?_) <;> ring
  have hq : ∀ X ∈ 𝒳, ∃ q ∈ CubeGrid.refine g G Y, q ∈ X := fun X hX => by
    obtain ⟨h1, h2⟩ := h𝒳 X hX
    obtain ⟨q, hq⟩ := h1.nonempty
    exact ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2 (Finset.mem_image_of_mem _ hq)⟩, hq⟩
  calc ∑ X ∈ 𝒳, exp (-(κ * g.linSize X)) * ((1 + g.linSize X) ^ 4 / t ^ 4)
      ≤ ∑ X ∈ 𝒳, (t ^ 4)⁻¹ * exp (-((κ - 4) * g.linSize X)) := Finset.sum_le_sum fun X _ => hterm X
    _ ≤ ∑ X ∈ 𝒳, ∑ q ∈ CubeGrid.refine g G Y, if q ∈ X then (t ^ 4)⁻¹ * exp (-((κ - 4) * g.linSize X)) else 0 := by
        refine Finset.sum_le_sum fun X hX => ?_
        obtain ⟨q, hq1, hq2⟩ := hq X hX
        refine le_trans (le_of_eq (ite_eq_left hq2).symm)
          (Finset.single_le_sum (f := fun q => if q ∈ X then (t ^ 4)⁻¹ * exp (-((κ - 4) * g.linSize X)) else 0)
            (fun q _ => ?_) hq1)
        show 0 ≤ if q ∈ X then _ else _
        split_ifs
        · positivity
        · exact le_rfl
    _ = ∑ q ∈ CubeGrid.refine g G Y, ∑ X ∈ 𝒳 with q ∈ X, (t ^ 4)⁻¹ * exp (-((κ - 4) * g.linSize X)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => (Finset.sum_filter _ _).symm
    _ ≤ ∑ _q ∈ CubeGrid.refine g G Y, (t ^ 4)⁻¹ * PolymerGrid.D7 := by
        refine Finset.sum_le_sum fun q _ => ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun X hX => ?_) fun _ _ _ => (exp_pos _).le)
          (CubeGrid.sum_exp_neg_linSize_le_D7 (g := g) (by linarith only [hκ] : kappaC ≤ κ - 4) q)
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hX
        exact Finset.mem_filter.2 ⟨Cubes.mem_domains.2 (h𝒳 X h1).1, h2⟩
    _ = #Y * PolymerGrid.D7 := by
        rw [Finset.sum_const, nsmul_eq_mul, CubeGrid.card_refine h]
        push_cast
        rw [← ht']; field_simp

/-! ### The potentials -/

section Potentials

variable {S : SeqDom} {n : ℕ} (hn : n ≤ S.k)

/-- **The pairs `(j, X)`** of a scale `j ≤ n` and a set `X` of cubes of `π_j`. -/
abbrev FinerIdx : Type :=
  Σ j : Fin (n + 1), Finset (stepGrid S ((Nat.lt_succ_iff.1 j.2).trans hn)).Idx

/-- The grid of the scale of a pair. -/
abbrev FinerIdx.grid (a : Fin (n + 1)) : CubeGrid (SequenceAverages.N0 S) := stepGrid S ((Nat.lt_succ_iff.1 a.2).trans hn)

variable {hn}

theorem side_dvd (a : Fin (n + 1)) : (FinerIdx.grid hn a).side ∣ (stepGrid S hn).side :=
  pow_dvd_pow _ (Nat.add_le_add_left (Nat.lt_succ_iff.1 a.2) _)

theorem side_div (a : Fin (n + 1)) : (stepGrid S hn).side / (FinerIdx.grid hn a).side = S.L ^ (n - a) := by
  have h1 := Nat.lt_succ_iff.1 a.2
  show S.L ^ (S.mM + n) / S.L ^ (S.mM + a) = _
  rw [Nat.pow_div (Nat.add_le_add_left h1 _) S.Lpos]
  congr 1
  omega

/-- The union `X̂` of the cubes of `π_n` which contain a cube of `X`. -/
def FinerIdx.hat (i : FinerIdx hn) : Finset (scaleGrid S n).Idx := CubeGrid.cover (FinerIdx.grid hn i.1) (stepGrid S hn) i.2

/-- The linear size `d_j(X)`. -/
def FinerIdx.size (i : FinerIdx hn) : ℝ := (FinerIdx.grid hn i.1).linSize i.2

theorem FinerIdx.size_nonneg (i : FinerIdx hn) : 0 ≤ i.size := CubeGrid.linSize_nonneg _

/-- `d_n(X̂) ≤ d_j(X)`. -/
theorem FinerIdx.linSize_hat_le (i : FinerIdx hn) (hi : Cubes.IsConn i.2) :
    linearSize S n (gset S n i.hat) ≤ i.size := by
  have hd := side_dvd (S := S) (hn := hn) i.1
  have ht : 1 ≤ (stepGrid S hn).side / (FinerIdx.grid hn i.1).side :=
    Nat.div_pos (Nat.le_of_dvd (stepGrid S hn).side_pos hd) (FinerIdx.grid hn i.1).side_pos
  have h := CubeGrid.linSize_cover_enlargeIter_le hd (l := 0) (by omega) hi
  have hc : Cubes.IsConn i.hat := CubeGrid.IsConn.cover hd hi
  rw [← linSize_stepGrid hn hc]
  have e : Cubes.enlargeIter 0 i.2 = i.2 := rfl
  rw [e] at h
  simp only [Nat.cast_zero, mul_zero, zero_div, add_zero, one_mul] at h
  exact (le_mul_of_one_le_left (CubeGrid.linSize_nonneg _) (by exact_mod_cast ht)).trans h

/-- **The sum in the proof of `prop:r-potentials`(iii)**: the sum over the terms `(j, X)` with `X̂ ⊂ Y`. -/
theorem sum_finer_le {T : Finset (FinerIdx hn)} (hT : ∀ i ∈ T, Cubes.IsConn i.2) {Y : Finset (scaleGrid S n).Idx}
    (hY : Cubes.IsConn Y) {κ₀ κ' : ℝ} (hκ' : 0 ≤ κ') (hκ : kappaC + 5 + κ' ≤ κ₀) {cG c₀ M₀ : ℝ} (hcG : 0 ≤ cG) (hc₀ : 0 ≤ c₀)
    (hM₀ : 0 ≤ M₀) {ϱ : Fin (n + 1) → ℝ} (hϱ : ∀ j, 0 ≤ ϱ j) {m : FinerIdx hn → ℝ} (hm0 : ∀ i ∈ T, 0 ≤ m i)
    (hm : ∀ i ∈ T, m i ≤ cG * exp i.size) {Bd : FinerIdx hn → ℝ}
    (hBd : ∀ i ∈ T, i.hat ⊆ Y → Bd i ≤ c₀ * (ϱ i.1 * exp (-(κ₀ * i.size)) *
      ((1 + i.size) ^ 4 / ((S.L : ℝ) ^ (n - i.1)) ^ 4 * M₀))) :
    exp (-(κ' * linearSize S n (gset S n Y))) *
        ∑ i ∈ T with i.hat ⊆ Y, m i * Bd i * exp (κ' * linearSize S n (gset S n i.hat)) ≤
      2 ^ 9 * PolymerGrid.D7 * cG * c₀ * M₀ * (∑ j ∈ T.image Sigma.fst, ϱ j) *
        exp (-((κ' - 1) * linearSize S n (gset S n Y))) := by
  have hD7 : (0 : ℝ) ≤ PolymerGrid.D7 := PolymerGrid.D7_pos.le
  -- one term
  have h1 : ∀ i ∈ T, i.hat ⊆ Y → m i * Bd i * exp (κ' * linearSize S n (gset S n i.hat)) ≤
      cG * c₀ * M₀ * (ϱ i.1 * (exp (-((κ₀ - κ' - 1) * i.size)) * ((1 + i.size) ^ 4 / ((S.L : ℝ) ^ (n - i.1)) ^ 4))) :=
    fun i hi hiY => by
      have hs := i.size_nonneg
      have hR : 0 ≤ c₀ * (ϱ i.1 * exp (-(κ₀ * i.size)) * ((1 + i.size) ^ 4 / ((S.L : ℝ) ^ (n - i.1)) ^ 4 * M₀)) := by
        have := hϱ i.1; positivity
      have k1 := mul_le_mul_of_nonneg_left (hBd i hi hiY) (hm0 i hi)
      have k2 := k1.trans (mul_le_mul_of_nonneg_right (hm i hi) hR)
      have k3 : exp (κ' * linearSize S n (gset S n i.hat)) ≤ exp (κ' * i.size) :=
        exp_le_exp.2 (mul_le_mul_of_nonneg_left (i.linSize_hat_le (hT i hi)) hκ')
      refine (mul_le_mul k2 k3 (exp_pos _).le (mul_nonneg (mul_nonneg hcG (exp_pos _).le) hR)).trans_eq ?_
      have e : exp (-((κ₀ - κ' - 1) * i.size)) = exp i.size * exp (-(κ₀ * i.size)) * exp (κ' * i.size) := by
        rw [← exp_add, ← exp_add]; congr 1; ring
      rw [e]; ring
  -- the sum over the domains of one scale
  have h2 : ∑ i ∈ T with i.hat ⊆ Y, m i * Bd i * exp (κ' * linearSize S n (gset S n i.hat)) ≤
      cG * c₀ * M₀ * ((#Y : ℝ) * PolymerGrid.D7 * ∑ j ∈ T.image Sigma.fst, ϱ j) := by
    refine (Finset.sum_le_sum fun i hi => h1 i (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hi).2).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (s := T.filter fun i => i.hat ⊆ Y) (t := T.image Sigma.fst)
      (g := Sigma.fst) fun i hi => Finset.mem_image_of_mem _ (Finset.mem_filter.1 hi).1]
    refine Finset.sum_le_sum fun a _ => ?_
    set 𝒳 : Finset (Finset (FinerIdx.grid hn a).Idx) := Finset.univ.filter fun X => (⟨a, X⟩ : FinerIdx hn) ∈ T ∧
      FinerIdx.hat (S := S) (hn := hn) ⟨a, X⟩ ⊆ Y with h𝒳
    have e1 : (T.filter fun i => i.hat ⊆ Y).filter (fun i => i.1 = a) = 𝒳.map ⟨fun X => (⟨a, X⟩ : FinerIdx hn),
        fun X X' h => eq_of_heq (Sigma.mk.inj h).2⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_map, h𝒳, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h3, rfl⟩
        exact ⟨i.2, h3, rfl⟩
      · rintro ⟨X, h3, rfl⟩
        exact ⟨h3, rfl⟩
    rw [e1, Finset.sum_map]
    have h3 := sum_cover_subset_le (side_dvd (S := S) (hn := hn) a) (κ := κ₀ - κ' - 1) (by linarith only [hκ]) Y
      (𝒳 := 𝒳) fun X hX => ⟨hT _ (Finset.mem_filter.1 hX).2.1, (Finset.mem_filter.1 hX).2.2⟩
    rw [side_div (S := S) (hn := hn) a] at h3
    push_cast at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (hϱ a)
    rw [Finset.mul_sum] at h4
    exact h4.trans_eq (mul_comm _ _)
  -- the number of the cubes of `Y`
  have h3 : (#Y : ℝ) ≤ 2 ^ 9 * exp (linearSize S n (gset S n Y)) := by
    have h4 := CubeGrid.card_le_two_pow_nine_mul (stepGrid S hn) hY
    rw [linSize_stepGrid hn hY] at h4
    refine h4.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [add_comm]; exact add_one_le_exp _
  have hsum : 0 ≤ ∑ j ∈ T.image Sigma.fst, ϱ j := Finset.sum_nonneg fun j _ => hϱ j
  refine (mul_le_mul_of_nonneg_left h2 (exp_pos _).le).trans ?_
  have h5 : cG * c₀ * M₀ * ((#Y : ℝ) * PolymerGrid.D7 * ∑ j ∈ T.image Sigma.fst, ϱ j) ≤
      cG * c₀ * M₀ * (2 ^ 9 * exp (linearSize S n (gset S n Y)) * PolymerGrid.D7 * ∑ j ∈ T.image Sigma.fst, ϱ j) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hD7) hsum) (by positivity)
  refine (mul_le_mul_of_nonneg_left h5 (exp_pos _).le).trans_eq ?_
  have e : exp (-((κ' - 1) * linearSize S n (gset S n Y))) =
      exp (-(κ' * linearSize S n (gset S n Y))) * exp (linearSize S n (gset S n Y)) := by
    rw [← exp_add]; congr 1; ring
  rw [e]; ring

end Potentials

end CoreLean.WilsonLoop

end
