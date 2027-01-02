module

public import CoreLean.WilsonLoop.Core.FreeHodge
public import CoreLean.InteriorRemainder

/-!
# Hölder regularity of lattice two-forms

## Main statements

* `lap_two_form` expands the flat Hodge Laplacian, including diagonal components.
* `norm_sub_le_of_hodge` controls increments from the two first-order equations on the
  covering lattice. The gradient in the divergence equation requires no bound.

## Implementation notes

In Supplement `eq:cut-holder` the inversion uses frequency bands. Here subtracting
derivatives of the massive propagator leaves a bounded solution with source the
original component. Core `prop:free-schauder` bounds all terms uniformly in the mesh.
-/

public section

open Finset

namespace CoreLean.WilsonLoop

open LocalLaplacian

local notation "Λ" => (Fin 4 → ℤ)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ε : ℝ}

/-- The flat identity in Supplement `eq:cut-holder`. With all four terms in the divergence
and the indicated order of the indices, antisymmetry is unnecessary. -/
theorem lap_two_form (w : Fin 4 → Fin 4 → Λ → V) (μ ν : Fin 4) (n : Λ) :
    lap ε (w μ ν) n =
      ∑ ρ, dbw ε ρ (fun m ↦ dfw ε ρ (w μ ν) m - dfw ε μ (w ρ ν) m + dfw ε ν (w ρ μ) m) n +
      dfw ε μ (fun m ↦ ∑ ρ, dbw ε ρ (w ρ ν) m) n -
      dfw ε ν (fun m ↦ ∑ ρ, dbw ε ρ (w ρ μ) m) n := by
  have hs (i j : Fin 4) : dfw ε i (fun x ↦ ∑ ρ, dbw ε ρ (w ρ j) x) n =
      ∑ ρ, dfw ε i (dbw ε ρ (w ρ j)) n :=
    dif_sum univ ε true i (fun ρ ↦ dbw ε ρ (w ρ j)) n
  have hc (i ρ : Fin 4) (f : Λ → V) :
      dfw ε i (dbw ε ρ f) = dbw ε ρ (dfw ε i f) := dif_comm ε true false i ρ f
  rw [hs, hs, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun ρ _ ↦ ?_
  rw [hc, hc]
  simp only [dbw, smul_sub, smul_add]
  abel

variable [CompleteSpace V]

/-- The undifferentiated massive propagator in Supplement `eq:cut-holder`, by the
supremum and first difference bounds of Core `prop:free-schauder`. -/
theorem norm_resolvent_sub_le (hε : 0 < ε) {β M : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1)
    {f : Λ → V} (hf : ∀ n, ‖f n‖ ≤ M) (n m : Λ) :
    ‖resolvent ε f (n + m) - resolvent ε f n‖ ≤ 2 * M * (ε * l1 m) ^ β := by
  have hM := (norm_nonneg _).trans (hf n)
  rcases le_total (ε * l1 m) 1 with h | h
  · have hd := norm_sub_le_l1 hε (g := resolvent ε f)
      (fun i ↦ norm_dif_resolvent_le hε hf true i) n m
    rw [mul_comm (ε * l1 m)] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left
      (InteriorSchauder.le_rpow_self (mul_nonneg hε.le (l1_nonneg m)) h hβ hβ') (by positivity))
  · refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_resolvent_le hf _) (norm_resolvent_le hf _)).trans ?_
    rw [← two_mul]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h hβ.le)

/-- The massive equation for the divergence of the potential in Supplement
`eq:cut-holder`, using Core `prop:free-schauder`. -/
private theorem lap_freeDiv_resolvent_add (hε : 0 < ε) {M : ℝ} {f : Fin 4 → Λ → V}
    (hf : ∀ i n, ‖f i n‖ ≤ M) (n : Λ) :
    lap ε (freeDiv ε (fun i ↦ resolvent ε (f i))) n +
      freeDiv ε (fun i ↦ resolvent ε (f i)) n = freeDiv ε f n := by
  unfold freeDiv
  rw [lap_sum (fun i ↦ dbw ε i (resolvent ε (f i))), ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [lap_dbw, ← dbw_add, funext (lap_resolvent_add hε (hf i))]

/-- Eliminate the exact part of the divergence in Supplement `eq:cut-holder`. -/
private theorem lap_of_hodge
    {w k : Fin 4 → Fin 4 → Λ → V} {ψ : Λ → V} {p : Fin 4 → Λ → V}
    {q : Fin 4 → Fin 4 → Fin 4 → Λ → V}
    (hdiv : ∀ ν n, ∑ ρ, dbw ε ρ (w ρ ν) n = ∑ ρ, dbw ε ρ (k ρ ν) n + dfw ε ν ψ n + p ν n)
    (hd : ∀ ρ μ ν n, dfw ε ρ (w μ ν) n - dfw ε μ (w ρ ν) n + dfw ε ν (w ρ μ) n = q ρ μ ν n)
    (μ ν : Fin 4) (n : Λ) :
    lap ε (w μ ν) n = freeDiv ε (fun ρ ↦ q ρ μ ν) n +
      dfw ε μ (fun x ↦ freeDiv ε (k · ν) x + p ν x) n -
      dfw ε ν (fun x ↦ freeDiv ε (k · μ) x + p μ x) n := by
  have hc : dfw ε μ (dfw ε ν ψ) = dfw ε ν (dfw ε μ ψ) := dif_comm ε true true μ ν ψ
  rw [lap_two_form]
  simp only [hd, hdiv, dfw_add, hc, freeDiv]
  abel

/-- Global flat two-form estimate for Supplement `eq:cut-holder`. The first-order
equations and bounds are inputs here. The constants come from Core
`prop:free-schauder` and are independent of the mesh and the potential `ψ`. -/
theorem norm_sub_le_of_hodge (hε : 0 < ε) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {w k : Fin 4 → Fin 4 → Λ → V} {ψ : Λ → V} {p : Fin 4 → Λ → V}
    {q : Fin 4 → Fin 4 → Fin 4 → Λ → V} {M A B P Q : ℝ}
    (hw : ∀ μ ν n, ‖w μ ν n‖ ≤ M) (hk : ∀ μ ν n, ‖k μ ν n‖ ≤ A)
    (hkβ : ∀ μ ν n m, ‖k μ ν (n + m) - k μ ν n‖ ≤ B * (ε * l1 m) ^ β)
    (hp : ∀ ν n, ‖p ν n‖ ≤ P) (hq : ∀ ρ μ ν n, ‖q ρ μ ν n‖ ≤ Q)
    (hdiv : ∀ ν n, ∑ ρ, dbw ε ρ (w ρ ν) n = ∑ ρ, dbw ε ρ (k ρ ν) n + dfw ε ν ψ n + p ν n)
    (hd : ∀ ρ μ ν n, dfw ε ρ (w μ ν) n - dfw ε μ (w ρ ν) n + dfw ε ν (w ρ μ) n = q ρ μ ν n)
    (μ ν : Fin 4) (n m : Λ) :
    ‖w μ ν (n + m) - w μ ν n‖ ≤
      (8 * CS β * B + CS' β * (2 * P + 4 * Q) + 2 * M) * (ε * l1 m) ^ β := by
  have hl : 0 < l1 (e4 0) := (l1_nonneg _).lt_of_ne fun h ↦ by
    have he := congrFun (l1_eq_zero h.symm) 0
    simp [e4] at he
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hkβ μ ν n (e4 0))) (by positivity)
  let X := freeDiv ε (fun ρ ↦ resolvent ε (q ρ μ ν))
  let Y (i j : Fin 4) := dfw ε i (fun x ↦
    freeDiv ε (fun ρ ↦ resolvent ε (k ρ j)) x + resolvent ε (p j) x)
  have hX (x) : lap ε X x + X x = freeDiv ε (fun ρ ↦ q ρ μ ν) x :=
    lap_freeDiv_resolvent_add hε (fun ρ ↦ hq ρ μ ν) x
  have hY (i j x) : lap ε (Y i j) x + Y i j x =
      dfw ε i (fun z ↦ freeDiv ε (k · j) z + p j z) x := by
    unfold Y
    rw [lap_dfw, ← dfw_add]
    congr 2
    funext z
    rw [lap_add, add_add_add_comm, lap_freeDiv_resolvent_add hε (fun ρ ↦ hk ρ j),
      lap_resolvent_add hε (hp j)]
  have ySum (i j x) : Y i j x =
      (∑ ρ, dif ε true i (dif ε false ρ (resolvent ε (k ρ j))) x) +
        dif ε true i (resolvent ε (p j)) x := by
    unfold Y
    rw [dfw_add]
    exact congrArg (· + dfw ε i (resolvent ε (p j)) x)
      (dif_sum univ ε true i (fun ρ ↦ dbw ε ρ (resolvent ε (k ρ j))) x)
  have bX (x) : ‖X x‖ ≤ ∑ _ : Fin 4, 2 * Q :=
    norm_sum_le_of_le univ fun ρ _ ↦ norm_dif_resolvent_le hε (hq ρ μ ν) false ρ x
  have bY (i j x) : ‖Y i j x‖ ≤ (∑ _ : Fin 4, CS β * B) + 2 * P := by
    rw [ySum]
    refine (norm_add_le _ _).trans (add_le_add (norm_sum_le_of_le univ fun ρ _ ↦ ?_)
      (norm_dif_resolvent_le hε (hp j) true i x))
    exact norm_dif_dif_resolvent_le hε hβ0 hβ1 hB (hk ρ j) (hkβ ρ j) true false i ρ x
  -- Subtract the differentiated potentials to leave source w.
  let R (x : Λ) := X x + Y μ ν x - Y ν μ x
  have bR (x) : ‖w μ ν x - R x‖ ≤ M + ((∑ _ : Fin 4, 2 * Q) +
      ((∑ _ : Fin 4, CS β * B) + 2 * P) + ((∑ _ : Fin 4, CS β * B) + 2 * P)) := by
    unfold R
    grw [norm_sub_le, hw, norm_sub_le, norm_add_le, bX, bY, bY]
  have rep (x) : w μ ν x = resolvent ε (w μ ν) x + R x := by
    apply sub_eq_iff_eq_add.mp
    refine congrFun (eq_resolvent hε (hw μ ν) bR fun z ↦ ?_) x
    unfold R
    rw [lap_sub, lap_sub, lap_add, lap_of_hodge hdiv hd, ← hX, ← hY, ← hY]
    abel
  let t := (ε * l1 m) ^ β
  have dX : ‖X (n + m) - X n‖ ≤ ∑ _ : Fin 4, CS' β * Q * t := by
    unfold X freeDiv
    rw [← sum_sub_distrib]
    exact norm_sum_le_of_le univ fun ρ _ ↦
      norm_dif_resolvent_sub_le hε hβ0 hβ1 (hq ρ μ ν) false ρ n m
  have dY (i j) : ‖Y i j (n + m) - Y i j n‖ ≤
      (∑ _ : Fin 4, CS β * B * t) + CS' β * P * t := by
    rw [ySum, ySum, add_sub_add_comm, ← sum_sub_distrib]
    refine (norm_add_le _ _).trans (add_le_add (norm_sum_le_of_le univ fun ρ _ ↦ ?_)
      (norm_dif_resolvent_sub_le hε hβ0 hβ1 (hp j) true i n m))
    exact norm_dif_dif_resolvent_sub_le hε hβ0 hβ1 hB (hk ρ j) (hkβ ρ j) true false i ρ n m
  rw [rep (n + m), rep n, add_sub_add_comm]
  unfold R
  rw [sub_sub_sub_comm, add_sub_add_comm]
  have dW := norm_resolvent_sub_le hε hβ0 hβ1.le (hw μ ν) n m
  grw [norm_add_le, dW, norm_sub_le, norm_add_le, dX, dY, dY]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, t]
  exact le_of_eq (by ring)

end CoreLean.WilsonLoop
