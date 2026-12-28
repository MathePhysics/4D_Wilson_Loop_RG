module

public import CoreLean.NearDerivComp
public import CoreLean.ScaleZetaFactors

@[expose] public section

/-! # `lem:scale-partition`(iv)

BALABAN_CORE.tex (`959793639893`), `lem:scale-partition`(iv), `eq:partition-lipschitz`, with the number `c_ζ` in the
place of `120` and `2^{14}` (FINDINGS, `def:step-cubes`, 11 Dec 2026: the bound `5` of `ζ₀''` is impossible, and the
constants of `eq:partition-lipschitz` are numbers fixed with the derivative bounds `K₁`, `K₂` of `ζ₀`).

For every index `□ ∈ 𝒢` of the partition of the sequence, with `s = s_□`:
`|ζ_□(y') − ζ_□(y)| ⩽ c_ζ|y' − y|₁/s` for points of the torus, `|(∂_μζ_□)(x)| ⩽ c_ζ/s` and
`|(∂_μζ_□)(x') − (∂_μζ_□)(x)| ⩽ c_ζ|x' − x|₁/s²` for sites, `∂_μζ(x) = a₀⁻¹(ζ(x + a₀e_μ) − ζ(x))`.

The function `ζ_□` is the product of `ζ^{(m)}_□` and the `b_{m'+1}`, `m < m' ⩽ n` (`ζ_∅` of the `b_{m'+1}`,
`m' ⩽ n`), each with the steps `A₀/s_{m'}` and the mixed differences `B₀/s_{m'}²` (`FwP_bounds`), `A₀ = 2K₁ + 6`,
`B₀ = max{2K₂ + 24K₁ + 72, A₀²}`, for `|ε| ⩽ s_{m'}/6`, which holds for `ε = a₀` by `M ⩾ 6`. The product has the
steps `Σ_iA_i ⩽ (3/2)A₀/s` and the mixed differences `Σ_iB_i + (Σ_iA_i)² ⩽ ((9/8)B₀ + (9/4)A₀²)/s²`
(`factors_bound`, `side_sums`). -/

open scoped BigOperators

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex StepCubes

variable {S : SeqDom}

/-- `ef(x + e_μ) = ef(x) + a₀e_μ`. -/
lemma ef_add_unit_shift (x : Site (SequenceAverages.N0 S)) (μ : Fin 4) :
    S.ef (x + unit (SequenceAverages.N0 S) μ) = shiftG (S.ef x) μ (a0 S) := by
  have h1 := SFBounds.ef_smul_unit S 1 μ
  rw [Nat.cast_one, one_smul, Nat.cast_one, one_mul] at h1
  rw [SFBounds.ef_add, h1]
  funext ν
  unfold shiftG
  by_cases h : ν = μ
  · subst h; simp [a0]
  · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]

/-- `|a₀e_μ|₁ ⩽ a₀`. -/
lemma l1T_shift_le {p : ℝ} [Fact (0 < p)] (y : Fin 4 → AddCircle p) (μ : Fin 4) {u : ℝ} (hu0 : 0 ≤ u)
    (hu : u < p / 2) : l1T (shiftG y μ u - y) ≤ u := by
  unfold l1T
  rw [Finset.sum_eq_single μ]
  · unfold shiftG
    simp only [Pi.sub_apply, Function.update_self, add_sub_cancel_left]
    rw [norm_eq_abs_rep, CoreLean.RetainedSmallField.rep_eq_self (by linarith) hu, abs_of_nonneg hu0]
  · intro ν _ h
    unfold shiftG
    simp [Function.update_of_ne h]
  · simp

/-- **`lem:scale-partition`(iv)** (see the module documentation). -/
theorem scale_partition_iv : ∃ cζ : ℝ, 0 < cζ ∧ ∀ (S : SeqDom) (n : ℕ), n ≤ S.k → 6 ≤ S.L ^ S.mM →
    ∀ i : GIdx S n,
      (∀ y y' : Tor (ellT S.L S.mT), |seqZeta S n i y' - seqZeta S n i y| ≤ cζ * l1T (y' - y) / seqSide S n i) ∧
      (∀ (x : Site (SequenceAverages.N0 S)) (μ : Fin 4),
        |(a0 S)⁻¹ * (seqZeta S n i (S.ef (x + unit _ μ)) - seqZeta S n i (S.ef x))| ≤ cζ / seqSide S n i) ∧
      ∀ (x x' : Site (SequenceAverages.N0 S)) (μ : Fin 4),
        |(a0 S)⁻¹ * (seqZeta S n i (S.ef (x' + unit _ μ)) - seqZeta S n i (S.ef x')) -
          (a0 S)⁻¹ * (seqZeta S n i (S.ef (x + unit _ μ)) - seqZeta S n i (S.ef x))| ≤
          cζ * l1T (S.ef x' - S.ef x) / seqSide S n i ^ 2 := by
  classical
  obtain ⟨K₁, K₂, hK₁0, hK₂0, hK₁, hK₂⟩ := zeta0_diff_bounds
  set A₀ : ℝ := 2 * K₁ + 6 with hA₀
  set B₀ : ℝ := max (2 * K₂ + 24 * K₁ + 72) ((2 * K₁ + 6) ^ 2) with hB₀
  have hA₀0 : 0 < A₀ := by rw [hA₀]; linarith
  have hB₀0 : 0 ≤ B₀ := le_trans (by positivity) (le_max_right _ _)
  refine ⟨3 / 2 * A₀ + 9 / 8 * B₀ + 9 / 4 * A₀ ^ 2, by positivity, ?_⟩
  intro S n hn hM i
  have hM6 : (6 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hM
  have ha0 := a0_pos S
  -- the bounds of a factor at scale `m'`
  have hfac : ∀ m', m' ≤ n → ∀ (w : (Fin 4 → Fin (stepQ S m')) → ℝ), (∀ k, 0 ≤ w k) → (∀ k, w k ≤ 1) →
      (∀ y ν u, |FwP (ellT S.L S.mT) (stepSide S m') w (shiftG y ν u) - FwP (ellT S.L S.mT) (stepSide S m') w y| ≤
        A₀ / stepSide S m' * |u|) ∧
      ∀ μ ε, |ε| ≤ stepSide S m' / 6 → ∀ y ν δ,
        |FwP (ellT S.L S.mT) (stepSide S m') w (shiftG (shiftG y ν δ) μ ε) -
          FwP (ellT S.L S.mT) (stepSide S m') w (shiftG y ν δ) -
          (FwP (ellT S.L S.mT) (stepSide S m') w (shiftG y μ ε) - FwP (ellT S.L S.mT) (stepSide S m') w y)| ≤
          B₀ / stepSide S m' ^ 2 * |ε| * |δ| := fun m' hm' w hw0 hw1 =>
    FwP_bounds (two_le_stepQ S m') (stepSide_pos S m') (ellT_eq_stepQ S (hm'.trans hn)) hK₁0 hK₂0 hK₁ hK₂ w hw0 hw1
  -- `a₀ ⩽ s_{m'}/6`
  have ha0s : ∀ m', a0 S ≤ stepSide S m' / 6 := fun m' => by
    have h0 : stepSide S 0 ≤ stepSide S m' := by
      have := stepSide_add (S := S) 0 m'
      rw [zero_add] at this
      rw [this]
      have : (1 : ℝ) ≤ (S.L : ℝ) ^ m' := one_le_pow₀ (by exact_mod_cast S.Lpos)
      have := stepSide_pos S 0
      nlinarith
    have e : stepSide S 0 = (S.L : ℝ) ^ S.mM * a0 S := by unfold stepSide; rw [WalkFamilies.sp_eq_a0]; ring
    rw [e] at h0
    nlinarith
  -- the factors `b_{m'+1}`
  have hbad : ∀ m', m' ≤ n →
      (∀ y, 0 ≤ badFn S m' y ∧ badFn S m' y ≤ 1) ∧
      (∀ y ν u, |badFn S m' (shiftG y ν u) - badFn S m' y| ≤ A₀ / stepSide S m' * |u|) ∧
      ∀ μ, ∀ y ν δ, |badFn S m' (shiftG (shiftG y ν δ) μ (a0 S)) - badFn S m' (shiftG y ν δ) -
          (badFn S m' (shiftG y μ (a0 S)) - badFn S m' y)| ≤ B₀ / stepSide S m' ^ 2 * |a0 S| * |δ| := by
    intro m' hm'
    obtain ⟨h1, h2⟩ := hfac m' hm' (fun k => if IsGood S m' k then 1 else 0) (fun k => by split_ifs <;> norm_num)
      (fun k => by split_ifs <;> norm_num)
    refine ⟨fun y => badFn_mem (hm'.trans hn) y, fun y ν u => ?_, fun μ y ν δ => ?_⟩
    · simp only [badFn_eq']
      rw [show 1 - FwP (ellT S.L S.mT) (stepSide S m') (fun k => if IsGood S m' k then (1 : ℝ) else 0)
          (shiftG y ν u) - (1 - FwP (ellT S.L S.mT) (stepSide S m') (fun k => if IsGood S m' k then (1 : ℝ) else 0) y) =
        -(FwP (ellT S.L S.mT) (stepSide S m') (fun k => if IsGood S m' k then (1 : ℝ) else 0) (shiftG y ν u) -
          FwP (ellT S.L S.mT) (stepSide S m') (fun k => if IsGood S m' k then (1 : ℝ) else 0) y) by ring, abs_neg]
      exact h1 y ν u
    · simp only [badFn_eq']
      have h := h2 μ (a0 S) (by rw [abs_of_pos ha0]; exact ha0s m') y ν δ
      refine le_trans (le_of_eq ?_) h
      rw [← abs_neg]; congr 1; ring
  -- the factor `ζ^{(m)}_□`
  have hcube : ∀ m : ℕ, m ≤ n → ∀ k : Fin 4 → Fin (stepQ S m),
      (∀ y, 0 ≤ scaleZeta S m k y ∧ scaleZeta S m k y ≤ 1) ∧
      (∀ y ν u, |scaleZeta S m k (shiftG y ν u) - scaleZeta S m k y| ≤ A₀ / stepSide S m * |u|) ∧
      ∀ μ, ∀ y ν δ, |scaleZeta S m k (shiftG (shiftG y ν δ) μ (a0 S)) - scaleZeta S m k (shiftG y ν δ) -
          (scaleZeta S m k (shiftG y μ (a0 S)) - scaleZeta S m k y)| ≤ B₀ / stepSide S m ^ 2 * |a0 S| * |δ| := by
    intro m hm k
    obtain ⟨h1, h2⟩ := hfac m hm (fun k' => if k' = k then 1 else 0) (fun k => by split_ifs <;> norm_num)
      (fun k => by split_ifs <;> norm_num)
    refine ⟨fun y => ⟨cubeZeta_nonneg _ _ _ _, cubeZeta_le_one _ _ _ _⟩, fun y ν u => ?_, fun μ y ν δ => ?_⟩
    · simp only [scaleZeta_eq]; exact h1 y ν u
    · simp only [scaleZeta_eq]; exact h2 μ (a0 S) (by rw [abs_of_pos ha0]; exact ha0s m) y ν δ
  -- the product bounds for the index
  have hprod : ∀ μ (y y' : Tor (ellT S.L S.mT)),
      |seqZeta S n i y' - seqZeta S n i y| ≤ 3 / 2 * A₀ / seqSide S n i * l1T (y' - y) ∧
      |seqZeta S n i (shiftG y' μ (a0 S)) - seqZeta S n i y' -
        (seqZeta S n i (shiftG y μ (a0 S)) - seqZeta S n i y)| ≤
        (9 / 8 * B₀ + 9 / 4 * A₀ ^ 2) / seqSide S n i ^ 2 * |a0 S| * l1T (y' - y) := by
    intro μ y y'
    have hl := l1T_nonneg (y' - y)
    rcases i with _ | ⟨m, k⟩
    · -- `ζ_∅`
      obtain ⟨S1, S2⟩ := side_sums_zero (S := S) n
      have hs0 := stepSide_pos S 0
      obtain ⟨b1, b2⟩ := factors_bound (Finset.range (n + 1)) (fun m' => badFn S m')
        (fun m' => A₀ / stepSide S m') (fun m' => B₀ / stepSide S m' ^ 2)
        (fun m' hm' y => (hbad m' (by rw [Finset.mem_range] at hm'; omega)).1 y)
        (fun m' hm' => (hbad m' (by rw [Finset.mem_range] at hm'; omega)).2.1) μ (a0 S)
        (fun m' hm' => (hbad m' (by rw [Finset.mem_range] at hm'; omega)).2.2 μ) y y'
      have sA : ∑ m' ∈ Finset.range (n + 1), A₀ / stepSide S m' ≤ 3 / 2 * A₀ / stepSide S 0 := by
        have e : ∑ m' ∈ Finset.range (n + 1), A₀ / stepSide S m' =
            A₀ * ∑ m' ∈ Finset.range (n + 1), 1 / stepSide S m' := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [e]
        calc A₀ * ∑ m' ∈ Finset.range (n + 1), 1 / stepSide S m' ≤ A₀ * (3 / 2 * (1 / stepSide S 0)) :=
              mul_le_mul_of_nonneg_left S1 hA₀0.le
          _ = 3 / 2 * A₀ / stepSide S 0 := by ring
      have sB : ∑ m' ∈ Finset.range (n + 1), B₀ / stepSide S m' ^ 2 ≤ 9 / 8 * B₀ / stepSide S 0 ^ 2 := by
        have e : ∑ m' ∈ Finset.range (n + 1), B₀ / stepSide S m' ^ 2 =
            B₀ * ∑ m' ∈ Finset.range (n + 1), 1 / stepSide S m' ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [e]
        calc B₀ * ∑ m' ∈ Finset.range (n + 1), 1 / stepSide S m' ^ 2 ≤ B₀ * (9 / 8 * (1 / stepSide S 0 ^ 2)) :=
              mul_le_mul_of_nonneg_left S2 hB₀0
          _ = 9 / 8 * B₀ / stepSide S 0 ^ 2 := by ring
      have sA0 : 0 ≤ ∑ m' ∈ Finset.range (n + 1), A₀ / stepSide S m' :=
        Finset.sum_nonneg fun m' _ => div_nonneg hA₀0.le (stepSide_pos S m').le
      refine ⟨b1.trans ?_, b2.trans ?_⟩
      · show (∑ m' ∈ Finset.range (n + 1), A₀ / stepSide S m') * l1T (y' - y) ≤ 3 / 2 * A₀ / stepSide S 0 * l1T (y' - y)
        exact mul_le_mul_of_nonneg_right sA hl
      · show (∑ m' ∈ Finset.range (n + 1), B₀ / stepSide S m' ^ 2 + (∑ m' ∈ Finset.range (n + 1),
          A₀ / stepSide S m') ^ 2) * |a0 S| * l1T (y' - y) ≤
          (9 / 8 * B₀ + 9 / 4 * A₀ ^ 2) / stepSide S 0 ^ 2 * |a0 S| * l1T (y' - y)
        have hsq : (∑ m' ∈ Finset.range (n + 1), A₀ / stepSide S m') ^ 2 ≤ (3 / 2 * A₀ / stepSide S 0) ^ 2 :=
          pow_le_pow_left₀ sA0 sA 2
        have e : (9 / 8 * B₀ + 9 / 4 * A₀ ^ 2) / stepSide S 0 ^ 2 =
            9 / 8 * B₀ / stepSide S 0 ^ 2 + (3 / 2 * A₀ / stepSide S 0) ^ 2 := by field_simp; ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add sB hsq) (abs_nonneg _)) hl
    · -- `ζ_□`, `□` at scale `m`
      have hm : (m : ℕ) ≤ n := Nat.lt_succ_iff.1 m.2
      obtain ⟨S1, S2⟩ := side_sums (S := S) m n
      have hsm := stepSide_pos S m
      have hmem : ∀ o ∈ Finset.insertNone (Finset.Ioc (m : ℕ) n), ∀ m', o = some m' → m' ≤ n := fun o ho m' e => by
        subst e; rw [Finset.mem_insertNone] at ho; simp only [Option.mem_def, Option.some.injEq] at ho
        exact (Finset.mem_Ioc.1 (ho m' rfl)).2
      set f : Option ℕ → Tor (ellT S.L S.mT) → ℝ := fun o => match o with
        | none => scaleZeta S m k.1
        | some m' => badFn S m' with hf
      set A : Option ℕ → ℝ := fun o => match o with
        | none => A₀ / stepSide S m
        | some m' => A₀ / stepSide S m' with hA
      set B : Option ℕ → ℝ := fun o => match o with
        | none => B₀ / stepSide S m ^ 2
        | some m' => B₀ / stepSide S m' ^ 2 with hBd
      have he : ∀ z, seqZeta S n (some ⟨m, k⟩) z = ∏ o ∈ Finset.insertNone (Finset.Ioc (m : ℕ) n), f o z := fun z => by
        rw [Finset.prod_insertNone]; rfl
      obtain ⟨b1, b2⟩ := factors_bound (Finset.insertNone (Finset.Ioc (m : ℕ) n)) f A B
        (fun o ho z => by
          rcases o with _ | m'
          · exact (hcube m hm k.1).1 z
          · exact (hbad m' (hmem _ ho m' rfl)).1 z)
        (fun o ho => by
          rcases o with _ | m'
          · exact (hcube m hm k.1).2.1
          · exact (hbad m' (hmem _ ho m' rfl)).2.1) μ (a0 S)
        (fun o ho => by
          rcases o with _ | m'
          · exact (hcube m hm k.1).2.2 μ
          · exact (hbad m' (hmem _ ho m' rfl)).2.2 μ) y y'
      have sA : ∑ o ∈ Finset.insertNone (Finset.Ioc (m : ℕ) n), A o ≤ 3 / 2 * A₀ / stepSide S m := by
        rw [Finset.sum_insertNone]
        have e : ∑ m' ∈ Finset.Ioc (m : ℕ) n, A (some m') = A₀ * ∑ m' ∈ Finset.Ioc (m : ℕ) n, 1 / stepSide S m' := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp only [hA]; ring
        rw [e]
        have := mul_le_mul_of_nonneg_left S1 hA₀0.le
        show A₀ / stepSide S m + _ ≤ _
        have e2 : 3 / 2 * A₀ / stepSide S m = A₀ / stepSide S m + A₀ * (1 / 2 * (1 / stepSide S m)) := by ring
        rw [e2]; linarith
      have sB : ∑ o ∈ Finset.insertNone (Finset.Ioc (m : ℕ) n), B o ≤ 9 / 8 * B₀ / stepSide S m ^ 2 := by
        rw [Finset.sum_insertNone]
        have e : ∑ m' ∈ Finset.Ioc (m : ℕ) n, B (some m') = B₀ * ∑ m' ∈ Finset.Ioc (m : ℕ) n, 1 / stepSide S m' ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp only [hBd]; ring
        rw [e]
        have := mul_le_mul_of_nonneg_left S2 hB₀0
        show B₀ / stepSide S m ^ 2 + _ ≤ _
        have e2 : 9 / 8 * B₀ / stepSide S m ^ 2 = B₀ / stepSide S m ^ 2 + B₀ * (1 / 8 * (1 / stepSide S m ^ 2)) := by
          ring
        rw [e2]; linarith
      have sA0 : 0 ≤ ∑ o ∈ Finset.insertNone (Finset.Ioc (m : ℕ) n), A o := by
        refine Finset.sum_nonneg fun o _ => ?_
        rcases o with _ | m'
        · exact div_nonneg hA₀0.le hsm.le
        · exact div_nonneg hA₀0.le (stepSide_pos S m').le
      simp only [he]
      refine ⟨b1.trans ?_, b2.trans ?_⟩
      · exact mul_le_mul_of_nonneg_right sA hl
      · have hsq : (∑ o ∈ Finset.insertNone (Finset.Ioc (m : ℕ) n), A o) ^ 2 ≤ (3 / 2 * A₀ / stepSide S m) ^ 2 :=
          pow_le_pow_left₀ sA0 sA 2
        have e : (9 / 8 * B₀ + 9 / 4 * A₀ ^ 2) / seqSide S n (some ⟨m, k⟩) ^ 2 =
            9 / 8 * B₀ / stepSide S m ^ 2 + (3 / 2 * A₀ / stepSide S m) ^ 2 := by
          show (9 / 8 * B₀ + 9 / 4 * A₀ ^ 2) / stepSide S m ^ 2 = _
          field_simp; ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add sB hsq) (abs_nonneg _)) hl
  have hside : 0 < seqSide S n i := by
    rcases i with _ | ⟨m, k⟩
    · exact stepSide_pos S 0
    · exact stepSide_pos S m
  have hhalf : a0 S < ellT S.L S.mT / 2 := by
    have h1 := ellT_eq_stepQ S (Nat.zero_le S.k)
    have h2 : (2 : ℝ) ≤ stepQ S 0 := by exact_mod_cast two_le_stepQ S 0
    have h3 := ha0s 0
    have h4 := stepSide_pos S 0
    rw [h1]; nlinarith
  refine ⟨fun y y' => ?_, fun x μ => ?_, fun x x' μ => ?_⟩
  · refine (hprod 0 y y').1.trans ?_
    have hl := l1T_nonneg (y' - y)
    calc 3 / 2 * A₀ / seqSide S n i * l1T (y' - y) = (3 / 2 * A₀) * l1T (y' - y) / seqSide S n i := by ring
      _ ≤ (3 / 2 * A₀ + 9 / 8 * B₀ + 9 / 4 * A₀ ^ 2) * l1T (y' - y) / seqSide S n i := by
          gcongr; nlinarith [hB₀0, sq_nonneg A₀]
  · rw [ef_add_unit_shift]
    have h := (hprod μ (S.ef x) (shiftG (S.ef x) μ (a0 S))).1
    have hl := l1T_shift_le (S.ef x) μ ha0.le hhalf
    rw [abs_mul, abs_inv, abs_of_pos ha0]
    calc (a0 S)⁻¹ * |seqZeta S n i (shiftG (S.ef x) μ (a0 S)) - seqZeta S n i (S.ef x)|
        ≤ (a0 S)⁻¹ * (3 / 2 * A₀ / seqSide S n i * a0 S) :=
          mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hl (by positivity))) (by positivity)
      _ = 3 / 2 * A₀ / seqSide S n i := by field_simp
      _ ≤ (3 / 2 * A₀ + 9 / 8 * B₀ + 9 / 4 * A₀ ^ 2) / seqSide S n i := by
          gcongr; nlinarith [hB₀0, sq_nonneg A₀]
  · rw [ef_add_unit_shift, ef_add_unit_shift]
    have h := (hprod μ (S.ef x) (S.ef x')).2
    rw [← mul_sub, abs_mul, abs_inv, abs_of_pos ha0]
    have hl := l1T_nonneg (S.ef x' - S.ef x)
    calc (a0 S)⁻¹ * |seqZeta S n i (shiftG (S.ef x') μ (a0 S)) - seqZeta S n i (S.ef x') -
          (seqZeta S n i (shiftG (S.ef x) μ (a0 S)) - seqZeta S n i (S.ef x))|
        ≤ (a0 S)⁻¹ * ((9 / 8 * B₀ + 9 / 4 * A₀ ^ 2) / seqSide S n i ^ 2 * |a0 S| * l1T (S.ef x' - S.ef x)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = (9 / 8 * B₀ + 9 / 4 * A₀ ^ 2) * l1T (S.ef x' - S.ef x) / seqSide S n i ^ 2 := by
          rw [abs_of_pos ha0]; field_simp
      _ ≤ (3 / 2 * A₀ + 9 / 8 * B₀ + 9 / 4 * A₀ ^ 2) * l1T (S.ef x' - S.ef x) / seqSide S n i ^ 2 := by
          gcongr; linarith

end RetainedSmallField
end CoreLean

end
