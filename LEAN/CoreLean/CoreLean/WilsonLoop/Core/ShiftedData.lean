module

public import CoreLean.StepActMeanW

@[expose] public section

/-!
# The constants of the shifted potentials

`prop:mean-integral` (Core, `BALABAN_CORE.tex`) is formulated for data whose potentials `𝐕(Y; A - μ)`, shifted by a function `μ` with `‖μ‖ ≤ t/3`, have the
decomposition into a quadratic form and a remainder with a constant `ε'_V`. The decomposition of `𝐕(Y; ·)` at `A - μ` gives it: the quadratic form is the same,
and the terms with a factor `μ` belong to the remainder. The number of the bonds of `Y` is at most `8M⁴#(Y)`, and the decay of the form in `#(Y)` compensates it.

* `FluctData.shiftBd_of_isPot`: the shifted data have the constant `ε'` if the potentials have the bounds `ε₁` of the form and `E₁ε₁` of the remainder with `ε₁ ≤ ε'` and
  `(E₁ + 32M⁸t²)ε₁ ≤ E₀ε'`. So only the part with an operator, the potentials of the action, is multiplied by `t²` (Core, `lem:data-mean`(i), the second statement, and the proof of
  `thm:step-density`, "The condition of the shifted data").
* `FluctData.shiftBd`: the case `E₁ = E₀`, `ε₁ = ε_V`.
-/

open Set
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField Contracted Contracted.Grid ActStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {n : ℕ} {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)}
  {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
  {Gm : Type*} {κ E₀ εV t : ℝ}

omit [NeZero N] in
/-- **The shifted potentials** `𝐕(Y; A - μ)` with `‖μ‖ ≤ t/3` have the constant `ε'`, by the separate bounds of the form and of the remainder. -/
theorem FluctData.shiftBd_of_isPot (hG : G.LieInput) (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV (5 / 3 * t)) {E₁ ε₁ : ℝ} (hd : IsPot G Λ Sb 𝓛 κ E₁ ε₁ (5 / 3 * t) d.V)
    (hn : n ≤ S.k) (hM : 6 ≤ (S.L : ℝ) ^ S.mM) (hκ : 1 ≤ κ)
    (hεV : 0 ≤ ε₁) {ε' : ℝ} (h1 : ε₁ ≤ ε') (h2 : (E₁ + 32 * ((S.L : ℝ) ^ S.mM) ^ (8 : ℕ) * t ^ 2) * ε₁ ≤ E₀ * ε') {μ : Fd N S n}
    (hμ : ∀ ν y, μ ν y ∈ G.lie) (hμt : ∀ ν y, ‖μ ν y‖ ≤ 1 / 3 * t) : d.ShiftBd μ ε' := by
  intro Y hY l hl A hA
  obtain ⟨M, hMd⟩ : ∃ M, M = (S.L : ℝ) ^ S.mM := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = S₀ S n Sb Y := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = cut R μ := ⟨_, rfl⟩
  rw [← hR] at hA ⊢
  rw [← hm]
  rw [← hMd] at h2 hM
  have m0 : ∀ ν y, (ν, y) ∉ R → m ν y = 0 := fun ν y h => by rw [hm]; exact ite_eq_right h
  have m1 : ∀ ν y, ‖m ν y‖ ≤ 1 / 3 * t := fun ν y => by
    by_cases h : (ν, y) ∈ R
    · rw [hm]; exact (congrArg norm (ite_eq_left h)).le.trans (hμt ν y)
    · rw [m0 ν y h, norm_zero]; exact (norm_nonneg _).trans (hμt ν y)
  have m2 : ∀ ν y, m ν y ∈ G.lie := fun ν y => by
    by_cases h : (ν, y) ∈ R
    · have e : m ν y = μ ν y := by rw [hm]; exact ite_eq_left h
      rw [e]; exact hμ ν y
    · rw [m0 ν y h]; exact G.zero_mem_lie
  have hB : A - m ∈ SmallFd G R (5 / 3 * t) := by
    refine ⟨fun ν y => ?_, fun ν y h => ?_, fun ν y => ?_⟩
    · show A ν y - m ν y ∈ G.lie
      rw [sub_eq_add_neg]; exact hG.add_mem _ (hA.1 ν y) _ (G.neg_mem_lie (m2 ν y))
    · show A ν y - m ν y = 0
      rw [hA.2.1 ν y h, m0 ν y h, sub_zero]
    · refine (norm_sub_le _ _).trans_lt ?_
      linarith only [hA.2.2 ν y, m1 ν y]
  obtain ⟨Qf, V'', e, hQ, hV⟩ := hd.bd Y hY l hl _ (hR ▸ hB)
  -- the terms with a factor `μ`
  obtain ⟨D, hD⟩ : ∃ D : Bd S n → Bd S n → ℂ, ∀ b b', D b b' = Qf b b' ((A - m) b.1 b.2) ((A - m) b'.1 b'.2) - Qf b b' (A b.1 b.2) (A b'.1 b'.2) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = ε₁ * Real.exp (-2 * κ * (dn Y + Y.card)) * t ^ 2 := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have D0 : ∀ b b', b ∉ R → D b b' = 0 := fun b b' h => by
    have e1 : A b.1 b.2 = 0 := hA.2.1 b.1 b.2 h
    have e2 : (A - m) b.1 b.2 = 0 := hB.2.1 b.1 b.2 h
    rw [hD, e1, e2, map_zero, zero_apply, zero_apply, sub_zero]
  have D0' : ∀ b b', b' ∉ R → D b b' = 0 := fun b b' h => by
    have e1 : A b'.1 b'.2 = 0 := hA.2.1 b'.1 b'.2 h
    have e2 : (A - m) b'.1 b'.2 = 0 := hB.2.1 b'.1 b'.2 h
    rw [hD, e1, e2, map_zero, map_zero, sub_zero]
  have Dle : ∀ b b', ‖D b b'‖ ≤ c := fun b b' => by
    have e3 : D b b' = Qf b b' (m b.1 b.2) (m b'.1 b'.2) - Qf b b' (A b.1 b.2) (m b'.1 b'.2) - Qf b b' (m b.1 b.2) (A b'.1 b'.2) := by
      rw [hD]
      show Qf b b' (A b.1 b.2 - m b.1 b.2) (A b'.1 b'.2 - m b'.1 b'.2) - _ = _
      simp only [map_sub, sub_apply]
      ring
    have hq : ∀ (X X' : Matrix (Fin N) (Fin N) ℂ) (s s' : ℝ), ‖X‖ ≤ s → ‖X'‖ ≤ s' → 0 ≤ s →
        ‖Qf b b' X X'‖ ≤ ε₁ * Real.exp (-2 * κ * (dn Y + Y.card)) * (s * s') := fun X X' s s' h h' hs => by
      refine ((Qf b b').le_opNorm₂ X X').trans ?_
      rw [mul_assoc]
      exact mul_le_mul (hQ b b') (mul_le_mul h h' (norm_nonneg _) hs) (by positivity) (by positivity)
    have ht : 0 ≤ 1 / 3 * t := (norm_nonneg _).trans (m1 b.1 b.2)
    have ht' : 0 ≤ 4 / 3 * t := by linarith only [ht]
    have q1 := hq _ _ _ _ (m1 b.1 b.2) (m1 b'.1 b'.2) ht
    have q2 := hq _ _ _ _ (hA.2.2 b.1 b.2).le (m1 b'.1 b'.2) ht'
    have q3 := hq _ _ _ _ (m1 b.1 b.2) (hA.2.2 b'.1 b'.2).le ht
    rw [e3]
    refine (norm_sub_le _ _).trans ((add_le_add_left ((norm_sub_le _ _).trans (add_le_add q1 q2)) _ |>.trans (add_le_add_right q3 _)).trans (le_of_eq ?_))
    rw [hc]; ring
  obtain ⟨Fs, hFs⟩ : ∃ Fs : Finset (Bd S n), Fs = Finset.univ.filter fun b : Bd S n => b ∈ R := ⟨_, rfl⟩
  have hF : ∀ b, b ∉ Fs → b ∉ R := fun b h h' => h (by rw [hFs]; exact Finset.mem_filter.2 ⟨Finset.mem_univ b, h'⟩)
  have hsum : ∑ b, ∑ b', D b b' = ∑ b ∈ Fs, ∑ b' ∈ Fs, D b b' := by
    refine (Finset.sum_subset (Finset.subset_univ Fs) fun b _ h => Finset.sum_eq_zero fun b' _ => D0 b b' (hF b h)).symm.trans ?_
    exact Finset.sum_congr rfl fun b _ => (Finset.sum_subset (Finset.subset_univ Fs) fun b' _ h => D0' b b' (hF b' h)).symm
  have hcard : (Fs.card : ℝ) ≤ 8 * M ^ (4 : ℕ) * Y.card := by
    have h3 := card_S₀_le S hn (by rw [← hMd]; exact hM) Sb Y
    rw [hFs, hR, hMd]
    exact h3
  have hnorm : ‖∑ b, ∑ b', D b b'‖ ≤ (8 * M ^ (4 : ℕ) * Y.card) ^ 2 * c := by
    rw [hsum]
    refine (norm_sum_le_of_le Fs fun b _ => norm_sum_le_of_le Fs fun b' _ => Dle b b').trans ?_
    rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) hc0
  have hd : 0 ≤ dn Y := Contracted.Grid.d_nonneg _ _
  -- the decay in the number of the cubes
  have hexp : (Y.card : ℝ) ^ 2 * Real.exp (-2 * κ * (dn Y + Y.card)) ≤ Real.exp (-(4 / 5) * κ * dn Y) := by
    have hy : (0 : ℝ) ≤ Y.card := Nat.cast_nonneg _
    have h3 : (Y.card : ℝ) ≤ Real.exp (κ * Y.card) := by
      have h4 := Real.add_one_le_exp (κ * Y.card)
      have h5 := mul_le_mul_of_nonneg_right hκ hy
      linarith only [h4, h5]
    have h6 : (Y.card : ℝ) ^ 2 ≤ Real.exp (2 * κ * Y.card) := by
      refine (pow_le_pow_left₀ hy h3 2).trans (le_of_eq ?_)
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    refine (mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h7 : 0 ≤ κ * dn Y := mul_nonneg (zero_le_one.trans hκ) hd
    linarith only [h7]
  refine ⟨Qf, V'' + 1 / 2 * ∑ b, ∑ b', D b b', ?_, fun b b' => (hQ b b').trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le), ?_⟩
  · rw [e]
    have e4 : ∑ b, ∑ b', D b b' = ∑ b, ∑ b', Qf b b' ((A - m) b.1 b.2) ((A - m) b'.1 b'.2) - ∑ b, ∑ b', Qf b b' (A b.1 b.2) (A b'.1 b'.2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b' _ => hD b b'
    rw [e4]; ring
  · refine (norm_add_le _ _).trans ?_
    have h3 : ‖(1 / 2 : ℂ) * ∑ b, ∑ b', D b b'‖ ≤ 32 * M ^ (8 : ℕ) * t ^ 2 * ε₁ * Real.exp (-(4 / 5) * κ * dn Y) := by
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      refine (mul_le_mul_of_nonneg_left hnorm (by norm_num)).trans ?_
      have h4 : 1 / 2 * ((8 * M ^ (4 : ℕ) * Y.card) ^ 2 * c) =
          32 * M ^ (8 : ℕ) * t ^ 2 * ε₁ * ((Y.card : ℝ) ^ 2 * Real.exp (-2 * κ * (dn Y + Y.card))) := by rw [hc]; ring
      rw [h4]
      have hM0 : 0 ≤ M := by linarith only [hM]
      exact mul_le_mul_of_nonneg_left hexp (by positivity)
    refine (add_le_add hV h3).trans ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    linarith only [h2]

omit [NeZero N] in
/-- **The shifted potentials** `𝐕(Y; A - μ)` with `‖μ‖ ≤ t/3` have the constant `ε'`. -/
theorem FluctData.shiftBd (hG : G.LieInput) (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV (5 / 3 * t)) (hn : n ≤ S.k) (hM : 6 ≤ (S.L : ℝ) ^ S.mM) (hκ : 1 ≤ κ)
    (hεV : 0 ≤ εV) {ε' : ℝ} (h1 : εV ≤ ε') (h2 : (E₀ + 32 * ((S.L : ℝ) ^ S.mM) ^ (8 : ℕ) * t ^ 2) * εV ≤ E₀ * ε') {μ : Fd N S n}
    (hμ : ∀ ν y, μ ν y ∈ G.lie) (hμt : ∀ ν y, ‖μ ν y‖ ≤ 1 / 3 * t) : d.ShiftBd μ ε' :=
  d.shiftBd_of_isPot hG ⟨d.V_meas, d.V_holo, d.V_bd⟩ hn hM hκ hεV h1 h2 hμ hμt

end WalkFamilies
end CoreLean

end
