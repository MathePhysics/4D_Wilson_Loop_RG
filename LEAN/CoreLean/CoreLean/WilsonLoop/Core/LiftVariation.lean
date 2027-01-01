module

public import CoreLean.WilsonLoop.Core.FaceLiftVariation
public import CoreLean.WilsonLoop.Core.LayerLift

/-!
# The covariant variation of the lift of one step

Core, the proof of `lem:cut-source-size`: the sum of the norms of the lift `𝓛(V)Λ` of a form on the coarse lattice, and the sum of its covariant differences in the directions orthogonal to the bond, for a configuration `V = e^{iX}` with small `X` of small differences.

* `formSum`, `covVariation`: the two sums.
* `MultiscaleAverages.exists_stepLift_variation_le`: the bounds `(1 + Cη)L⁴` and `(1 + Cη)L³` for the two sums in one step.
-/

@[expose] public section

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-- The sum of the norms of the values of a form. -/
def formSum {n : ℕ} [NeZero n] (B : Form1 N n) : ℝ := ∑ μ, ∑ z, ‖B μ z‖

/-- **The covariant variation of a form along its faces**: the sum of the norms of the covariant differences `V(z, ν)B_μ(z + e_ν)V(z, ν)⁻¹ - B_μ(z)` over the directions `ν ≠ μ`. -/
def covVariation {n : ℕ} [NeZero n] (V : Config N n) (B : Form1 N n) : ℝ := ∑ μ, ∑ ν with ν ≠ μ, ∑ z, ‖Ad (V ν z) (B μ (z + unit n ν)) - B μ z‖

theorem formSum_nonneg {n : ℕ} [NeZero n] (B : Form1 N n) : 0 ≤ formSum B := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

theorem covVariation_nonneg {n : ℕ} [NeZero n] (V : Config N n) (B : Form1 N n) : 0 ≤ covVariation V B := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

namespace MultiscaleAverages

open LatticePaths BlockPaths AxialReference RelativeAverage RetainedUnit

variable {h m k j : ℕ}

/-- The value of the lift on a bond of the block of `y` is the value of the lift of the datum at `y`. -/
theorem stepLift_apply_block (hj : j < k) (V : Config N (nn h m k j)) (Λ : Form1 N (nn h m k (j + 1))) (μ : Fin 4) (y : Site (nn h m k (j + 1))) (x : Pts h) :
    stepLift h m k j V Λ μ (ofs (up h m k j y) (offP h x)) = faceLift V (up h m k j y) μ h (Λ μ y) μ (ofs (up h m k j y) (offP h x)) := by
  rw [stepLift_apply, Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single_of_mem μ (Finset.mem_univ μ), Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single_of_mem y (Finset.mem_univ y)]
  · intro y' _ hy'
    by_contra hne
    obtain ⟨x', -, -, hx'⟩ := exists_of_faceLift₀_apply_ne_zero hne
    exact hy' (Prod.mk.inj ((blockDec_bijective h m k j hj).1 (a₁ := (y, x)) (a₂ := (y', x')) hx')).1.symm
  · intro κ _ hκ
    rw [Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_eq_zero fun y' _ ↦ ?_
    by_contra hne
    exact hκ (exists_of_faceLift₀_apply_ne_zero hne).choose_spec.2.1.symm

/-- On a bond which does not cross the face the lift vanishes. -/
theorem stepLift_apply_eq_zero (hj : j < k) (V : Config N (nn h m k j)) (Λ : Form1 N (nn h m k (j + 1))) {μ : Fin 4} (y : Site (nn h m k (j + 1))) {x : Pts h} (hx : offP h x μ ≠ h) :
    stepLift h m k j V Λ μ (ofs (up h m k j y) (offP h x)) = 0 := by
  rw [stepLift_apply_block hj]
  by_contra hne
  obtain ⟨x', hx', -, he⟩ := exists_of_faceLift₀_apply_ne_zero hne
  rw [(Prod.mk.inj ((blockDec_bijective h m k j hj).1 (a₁ := (y, x)) (a₂ := (y, x')) he)).2] at hx
  exact hx hx'

/-- The number of the points of a face, and of an edge of a face. -/
theorem card_face (h : ℕ) {μ ν : Fin 4} (hν : ν ≠ μ) : (Finset.univ.filter fun x : Pts h ↦ offP h x μ = h).card = (2 * h + 1) ^ 3 ∧ (Finset.univ.filter fun x : Pts h ↦ offP h x μ = h ∧ offP h x ν = h).card = (2 * h + 1) ^ 2 := by
  classical
  have he (x : Pts h) (σ : Fin 4) : offP h x σ = h ↔ x σ = Fin.last (2 * h) := by
    rw [Fin.ext_iff, Fin.val_last]
    unfold offP
    omega
  have h₁ : (Finset.univ.filter fun x : Pts h ↦ offP h x μ = h) = Fintype.piFinset fun σ ↦ if σ = μ then {Fin.last (2 * h)} else Finset.univ := by
    ext x
    rw [Finset.mem_filter, Fintype.mem_piFinset, he]
    refine ⟨fun hx σ ↦ ?_, fun hx ↦ ⟨Finset.mem_univ x, ?_⟩⟩
    · by_cases hσ : σ = μ
      · rw [hσ, ite_eq_left rfl, Finset.mem_singleton]
        exact hx.2
      · rw [ite_eq_right hσ]
        exact Finset.mem_univ _
    · have := hx μ
      rwa [ite_eq_left rfl, Finset.mem_singleton] at this
  have h₂ : (Finset.univ.filter fun x : Pts h ↦ offP h x μ = h ∧ offP h x ν = h) = Fintype.piFinset fun σ ↦ if σ = μ ∨ σ = ν then {Fin.last (2 * h)} else Finset.univ := by
    ext x
    rw [Finset.mem_filter, Fintype.mem_piFinset, he, he]
    refine ⟨fun hx σ ↦ ?_, fun hx ↦ ⟨Finset.mem_univ x, ?_, ?_⟩⟩
    · by_cases hσ : σ = μ ∨ σ = ν
      · rw [ite_eq_left hσ, Finset.mem_singleton]
        rcases hσ with hσ | hσ
        · rw [hσ]; exact hx.2.1
        · rw [hσ]; exact hx.2.2
      · rw [ite_eq_right hσ]
        exact Finset.mem_univ _
    · have := hx μ
      rwa [ite_eq_left (Or.inl rfl), Finset.mem_singleton] at this
    · have := hx ν
      rwa [ite_eq_left (Or.inr rfl), Finset.mem_singleton] at this
  have h₃ (p : Prop) [Decidable p] : (if p then ({Fin.last (2 * h)} : Finset (Fin (2 * h + 1))) else Finset.univ).card = if p then 1 else 2 * h + 1 := by
    split_ifs
    · exact Finset.card_singleton _
    · exact Finset.card_fin _
  rw [h₁, h₂, Fintype.card_piFinset, Fintype.card_piFinset]
  simp only [h₃]
  constructor
  · fin_cases μ <;> (simp [Fin.prod_univ_four]; ring)
  · fin_cases μ <;> fin_cases ν <;> first | exact absurd rfl hν | (simp [Fin.prod_univ_four]; ring)

/-- A sum over the lattice as a sum over the blocks. -/
theorem sum_eq_sum_block (hj : j < k) (f : Site (nn h m k j) → ℝ) : ∑ z, f z = ∑ y : Site (nn h m k (j + 1)), ∑ x : Pts h, f (ofs (up h m k j y) (offP h x)) := by
  rw [← Fintype.sum_prod_type' (f := fun y x ↦ f (ofs (up h m k j y) (offP h x)))]
  exact (Fintype.sum_bijective _ (blockDec_bijective h m k j hj) _ _ fun p ↦ rfl).symm

/-- **The lift of one step: its size and its covariant variation** (Core, `lem:cut-source-size`). For `V = e^{iX}` with `‖X‖ ≤ η` and differences at most `δ`, the sum of the norms grows by at most `(1 + Cη)L⁴`; the covariant variation by at most `(1 + Cη)L³`, with an error `C(δ + η²)` times the sum of the norms. -/
theorem exists_stepLift_variation_le [NeZero N] (h : ℕ) : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j < k → 4 * h + 3 ≤ nn h m k j → ∀ (X : Form1 N (nn h m k j)) {η δ : ℝ}, ‖X‖ ≤ η → (∀ ν κ z, ‖X ν (z + unit _ κ) - X ν z‖ ≤ δ) → η ≤ c → δ ≤ c →
    ∀ Λ : Form1 N (nn h m k (j + 1)), formSum (stepLift h m k j (UX X) Λ) ≤ (1 + C * η) * ((2 * h + 1 : ℕ) : ℝ) ^ 4 * formSum Λ ∧
      covVariation (UX X) (stepLift h m k j (UX X) Λ) ≤ (1 + C * η) * ((2 * h + 1 : ℕ) : ℝ) ^ 3 * covVariation (Mcfg h m k (fun _ ↦ True) logM j (UX X)) Λ + C * (δ + η ^ 2) * formSum Λ := by
  classical
  obtain ⟨c, C, hc, hC, hface⟩ := exists_norm_faceLift_variation_le (N := N) h
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = ((2 * h + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hL₁ : 1 ≤ L := by rw [hL]; exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
  have hL₃ : 1 ≤ L ^ 3 := one_le_pow₀ hL₁
  refine ⟨c, 8 * L ^ 3 * C, hc, by positivity, fun {m k j} hj hn X η δ hX hδ hηc hδc Λ ↦ ?_⟩
  have hη₀ : 0 ≤ η := (norm_nonneg X).trans hX
  have hδ₀ : 0 ≤ δ := (norm_nonneg _).trans (hδ 0 0 0)
  have hCC : C ≤ 8 * L ^ 3 * C := by linarith only [mul_le_mul_of_nonneg_right hL₃ hC, hC]
  obtain ⟨V, hV⟩ : ∃ V : Config N (nn h m k j), V = UX X := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Form1 N (nn h m k j), B = stepLift h m k j V Λ := ⟨_, rfl⟩
  have hf (y : Site (nn h m k (j + 1))) := hface hn X (up h m k j y) hX hδ hηc hδc
  rw [← hV] at hf ⊢
  simp only [← hL] at hf ⊢
  rw [← hB]
  refine ⟨?_, ?_⟩
  · have h₁ (μ : Fin 4) (y : Site (nn h m k (j + 1))) : ∑ x : Pts h, ‖B μ (ofs (up h m k j y) (offP h x))‖ ≤ (1 + C * η) * L ^ 4 * ‖Λ μ y‖ := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Pts h ↦ offP h x μ = h)]
      have h₂ : ∑ x : Pts h with ¬ offP h x μ = h, ‖B μ (ofs (up h m k j y) (offP h x))‖ = 0 := Finset.sum_eq_zero fun x hx ↦ by
        rw [hB, stepLift_apply_eq_zero hj V Λ y (Finset.mem_filter.1 hx).2, norm_zero]
      have h₃ : ∑ x : Pts h with offP h x μ = h, ‖B μ (ofs (up h m k j y) (offP h x))‖ ≤ ∑ x : Pts h with offP h x μ = h, (1 + C * η) * (L * ‖Λ μ y‖) := Finset.sum_le_sum fun x hx ↦ by
        rw [hB, stepLift_apply_block hj]
        exact (hf y μ (Λ μ y) x (Finset.mem_filter.1 hx).2).1
      obtain ⟨ν, hν⟩ := exists_ne μ
      have h₄ : ((Finset.univ.filter fun x : Pts h ↦ offP h x μ = h).card : ℝ) = L ^ 3 := by rw [(card_face h hν).1, hL, Nat.cast_pow]
      rw [Finset.sum_const, nsmul_eq_mul, h₄] at h₃
      rw [h₂, add_zero]
      exact h₃.trans_eq (by ring)
    have h₂ : formSum B ≤ (1 + C * η) * L ^ 4 * formSum Λ := by
      unfold formSum
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun μ _ ↦ ?_
      rw [sum_eq_sum_block hj, Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ ↦ h₁ μ y
    refine h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (formSum_nonneg Λ))
    linarith only [mul_le_mul_of_nonneg_right hCC hη₀]
  · obtain ⟨W, hW⟩ : ∃ W : Config N (nn h m k (j + 1)), W = Mcfg h m k (fun _ ↦ True) logM j V := ⟨_, rfl⟩
    rw [← hW]
    obtain ⟨e, he⟩ : ∃ e : ℝ, e = C * (δ + η ^ 2) := ⟨_, rfl⟩
    have he₀ : 0 ≤ e := by rw [he]; positivity
    have h₁ {μ ν : Fin 4} (hν : ν ≠ μ) (y : Site (nn h m k (j + 1))) : ∑ x : Pts h, ‖Ad (V ν (ofs (up h m k j y) (offP h x))) (B μ (ofs (up h m k j y) (offP h x) + unit _ ν)) - B μ (ofs (up h m k j y) (offP h x))‖ ≤
        (1 + C * η) * L ^ 3 * ‖Ad (W ν y) (Λ μ (y + unit _ ν)) - Λ μ y‖ + L ^ 3 * e * (‖Λ μ y‖ + ‖Λ μ (y + unit _ ν)‖) := by
      have hWy : W ν y = avgM V (up h m k j y) ν h := by rw [hW]; exact Mcfg_LogM h m k j V ν y
      obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ‖Ad (W ν y) (Λ μ (y + unit _ ν)) - Λ μ y‖ := ⟨_, rfl⟩
      have hD₀ : 0 ≤ D := by rw [hD]; exact norm_nonneg _
      obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ‖Λ μ y‖ + ‖Λ μ (y + unit _ ν)‖ := ⟨_, rfl⟩
      have ht₀ : 0 ≤ t := by rw [ht]; positivity
      have htZ : ‖Λ μ y‖ ≤ t := by rw [ht]; exact le_add_of_nonneg_right (norm_nonneg _)
      rw [← hD, ← ht]
      have h₂ (x : Pts h) : ‖Ad (V ν (ofs (up h m k j y) (offP h x))) (B μ (ofs (up h m k j y) (offP h x) + unit _ ν)) - B μ (ofs (up h m k j y) (offP h x))‖ ≤
          (if offP h x μ = h ∧ offP h x ν = h then (1 + C * η) * (L * D) else 0) + if offP h x μ = h then e * t else 0 := by
        -- the block of the next site
        obtain ⟨y', x', hz, hx'μ, hy'⟩ : ∃ (y' : Site (nn h m k (j + 1))) (x' : Pts h), ofs (up h m k j y) (offP h x) + unit _ ν = ofs (up h m k j y') (offP h x') ∧ offP h x' μ = offP h x μ ∧ (offP h x ν = h ∧ y' = y + unit _ ν ∨ offP h x ν < h ∧ y' = y) := by
          have hxM := offP_inM h x
          rcases (hxM ν).2.lt_or_eq with hxν | hxν
          · obtain ⟨x', hx'⟩ : ∃ x' : Pts h, offP h x' = offP h x + Pi.single ν 1 := offP_surj h fun σ ↦ by
              have h₃ := hxM σ
              rw [Pi.add_apply]
              by_cases hσ : σ = ν
              · rw [hσ] at h₃ ⊢
                rw [Pi.single_eq_same]
                omega
              · rw [Pi.single_eq_of_ne hσ, add_zero]
                exact h₃
            exact ⟨y, x', by rw [hx', ofs_add_single, one_smul], by rw [hx', Pi.add_apply, Pi.single_eq_of_ne hν.symm, add_zero], .inr ⟨hxν, rfl⟩⟩
          · obtain ⟨x', hx'⟩ : ∃ x' : Pts h, offP h x' = offP h x + Pi.single ν (-(2 * h : ℤ)) := offP_surj h fun σ ↦ by
              have h₃ := hxM σ
              rw [Pi.add_apply]
              by_cases hσ : σ = ν
              · rw [hσ] at h₃ ⊢
                rw [Pi.single_eq_same]
                omega
              · rw [Pi.single_eq_of_ne hσ, add_zero]
                exact h₃
            refine ⟨y + unit _ ν, x', ?_, by rw [hx', Pi.add_apply, Pi.single_eq_of_ne hν.symm, add_zero], .inl ⟨hxν, rfl⟩⟩
            have h₃ : ((2 * h + 1 : ℕ) : ℤ) + -(2 * h : ℤ) = 1 := by push_cast; ring
            rw [← RetainedUnit.cPlus_up h m k j hj, cPlus, GridMaps.ofs_ofs, hx', add_left_comm, ← Pi.single_add, h₃, ofs_add_single, one_smul]
        by_cases hx : offP h x μ = h
        · have h₃ := (hf y μ (Λ μ y) x hx).2 ν hν
          have h₄ : B μ (ofs (up h m k j y) (offP h x)) = faceLift V (up h m k j y) μ h (Λ μ y) μ (ofs (up h m k j y) (offP h x)) := by rw [hB]; exact stepLift_apply_block hj V Λ μ y x
          have h₅ : B μ (ofs (up h m k j y) (offP h x) + unit _ ν) = faceLift V (up h m k j y') μ h (Λ μ y') μ (ofs (up h m k j y) (offP h x) + unit _ ν) := by rw [hB, hz]; exact stepLift_apply_block hj V Λ μ y' x'
          rw [h₄, h₅]
          rcases hy' with ⟨hxν, rfl⟩ | ⟨hxν, rfl⟩
          · have h₆ := h₃.2 hxν (Λ μ (y + unit _ ν))
            rw [RetainedUnit.cPlus_up h m k j hj, ← hWy, ← hD, ← he, ← ht] at h₆
            rw [ite_eq_left ⟨hx, hxν⟩, ite_eq_left hx]
            exact h₆
          · have h₆ := h₃.1 hxν
            rw [← he] at h₆
            rw [ite_eq_right (fun h₇ ↦ hxν.ne h₇.2), ite_eq_left hx, zero_add]
            exact h₆.trans (mul_le_mul_of_nonneg_left htZ he₀)
        · have h₄ : B μ (ofs (up h m k j y) (offP h x)) = 0 := by rw [hB]; exact stepLift_apply_eq_zero hj V Λ y hx
          have h₅ : B μ (ofs (up h m k j y) (offP h x) + unit _ ν) = 0 := by rw [hB, hz]; exact stepLift_apply_eq_zero hj V Λ y' (by rw [hx'μ]; exact hx)
          have h₆ : Ad (V ν (ofs (up h m k j y) (offP h x))) (0 : Mat) = 0 := by rw [Ad, mul_zero, zero_mul]
          rw [h₄, h₅, h₆, sub_zero, norm_zero, ite_eq_right (fun h₆ ↦ hx h₆.1), ite_eq_right hx, add_zero]
      refine (Finset.sum_le_sum fun x _ ↦ h₂ x).trans_eq ?_
      have h₃ := card_face h hν
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, h₃.1, h₃.2, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_pow, Nat.cast_pow, ← hL]
      ring
    have h₂ (μ ν : Fin 4) : ∑ y, ‖Λ μ (y + unit _ ν)‖ = ∑ y, ‖Λ μ y‖ := Equiv.sum_comp (Equiv.addRight (unit (nn h m k (j + 1)) ν)) fun y ↦ ‖Λ μ y‖
    have h₃ (μ : Fin 4) : ∑ ν with ν ≠ μ, ∑ z, ‖Ad (V ν z) (B μ (z + unit _ ν)) - B μ z‖ ≤
        (1 + C * η) * L ^ 3 * ∑ ν with ν ≠ μ, ∑ y, ‖Ad (W ν y) (Λ μ (y + unit _ ν)) - Λ μ y‖ + 8 * L ^ 3 * e * ∑ y, ‖Λ μ y‖ := by
      have h₄ (ν : Fin 4) (hν : ν ∈ Finset.univ.filter fun ν : Fin 4 ↦ ν ≠ μ) : ∑ z, ‖Ad (V ν z) (B μ (z + unit _ ν)) - B μ z‖ ≤ (1 + C * η) * L ^ 3 * ∑ y, ‖Ad (W ν y) (Λ μ (y + unit _ ν)) - Λ μ y‖ + 2 * L ^ 3 * e * ∑ y, ‖Λ μ y‖ := by
        rw [sum_eq_sum_block hj]
        refine (Finset.sum_le_sum fun y _ ↦ h₁ (Finset.mem_filter.1 hν).2 y).trans_eq ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, h₂]
        ring
      refine (Finset.sum_le_sum h₄).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have h₅ : ((Finset.univ.filter fun ν : Fin 4 ↦ ν ≠ μ).card : ℝ) ≤ 4 := by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
      have h₆ : 0 ≤ 2 * L ^ 3 * e * ∑ y, ‖Λ μ y‖ := by positivity
      linarith only [mul_le_mul_of_nonneg_right h₅ h₆]
    have h₄ : covVariation V B ≤ (1 + C * η) * L ^ 3 * covVariation W Λ + 8 * L ^ 3 * e * formSum Λ := by
      unfold covVariation formSum
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun μ _ ↦ h₃ μ
    refine h₄.trans (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (covVariation_nonneg W Λ)) (by rw [he, ← mul_assoc]))
    linarith only [mul_le_mul_of_nonneg_right hCC hη₀]

end MultiscaleAverages

end CoreLean

end

end
