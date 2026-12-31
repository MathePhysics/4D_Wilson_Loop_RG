module

public import CoreLean.LocalRepresentation

/-!
# The free Hodge identity and tensor potentials on the covering lattice

## Main definitions

In units of the coarse spacing, `freeCurl` and `freeDiv` give the two forms of a
potential. `freeDs2` is the adjoint derivative of a two-form on the cover.

## Main statements

* `free_hodge` identifies the sum of the two second derivatives with the Laplacian.
* `exists_divergenceForms_of_bounded` constructs the potential and bounds its differences.

## Implementation notes

The minimum positive mesh distance gives the Hölder gain. A closed real subspace can
itself serve as the Banach space of values.

## References

Supplement `lem:tensor-divergence`, Core `prop:free-schauder`. The difference and
resolvent lemmas extend the API of `HeatHigher.lean` and `LocalRepresentation.lean`.
-/

@[expose] public section

open Finset MeasureTheory

noncomputable section

namespace CoreLean.WilsonLoop

local notation "Λ" => (Fin 4 → ℤ)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ε β B : ℝ}

/-- Either choice of lattice differences commutes (Supplement `lem:tensor-divergence`). -/
theorem dif_comm (ε : ℝ) (b c : Bool) (μ ν : Fin 4) (f : Λ → V) :
    dif ε b μ (dif ε c ν f) = dif ε c ν (dif ε b μ f) := by
  have e (d : Bool) (i : Fin 4) (g : Λ → V) (x : Λ) :
      dif ε d i g x = ε⁻¹ • (g (x + if d then e4 i else -e4 i) - g x) := by
    cases d <;> simp [dif, dbw, dfw, sub_eq_add_neg]
  funext x
  simp only [e, add_right_comm x (if b then e4 μ else -e4 μ)
    (if c then e4 ν else -e4 ν), smul_sub]
  abel

/-- Differences pass through a finite sum (Supplement `lem:tensor-divergence`). -/
theorem dif_sum {ι : Type*} (s : Finset ι) (ε : ℝ) (b : Bool) (μ : Fin 4)
    (f : ι → Λ → V) (x : Λ) :
    dif ε b μ (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, dif ε b μ (f i) x := by
  cases b <;> simp [dif, dfw, dbw, ← smul_sum, sum_sub_distrib]

/-- The free exterior derivative of a one-form (Supplement `lem:tensor-divergence`). -/
def freeCurl (ε : ℝ) (X : Fin 4 → Λ → V) (ν μ : Fin 4) (x : Λ) : V :=
  dfw ε ν (X μ) x - dfw ε μ (X ν) x

/-- The free adjoint derivative of a one-form (Supplement `lem:tensor-divergence`). -/
def freeDiv (ε : ℝ) (X : Fin 4 → Λ → V) (x : Λ) : V := ∑ ν, dbw ε ν (X ν) x

/-- Free analogue of `Ds2` on the cover, omitting the diagonal even for a general
tensor (Supplement `lem:tensor-divergence`). -/
def freeDs2 (ε : ℝ) (K : Fin 4 → Fin 4 → Λ → V) (μ : Fin 4) (x : Λ) : V :=
  ∑ ν, if ν ≠ μ then dbw ε ν (K ν μ) x else 0

/-- The three backward differences read by `freeDs2` (Supplement `lem:tensor-divergence`). -/
theorem freeDs2_eq_sum_erase (ε : ℝ) (K : Fin 4 → Fin 4 → Λ → V) (μ : Fin 4) (x : Λ) :
    freeDs2 ε K μ x = ∑ ν ∈ univ.erase μ, dbw ε ν (K ν μ) x := by
  rw [freeDs2, ← sum_filter, filter_ne']

/-- The free curl is antisymmetric (Supplement `lem:tensor-divergence`). -/
theorem freeCurl_swap (ε : ℝ) (X : Fin 4 → Λ → V) (ν μ : Fin 4) :
    freeCurl ε X ν μ = -freeCurl ε X μ ν := by
  funext x
  exact (neg_sub _ _).symm

/-- Free Hodge identity, with the diagonal excluded as in `Ds2`
(Supplement `lem:tensor-divergence`). -/
theorem free_hodge (ε : ℝ) (X : Fin 4 → Λ → V) (μ : Fin 4) (x : Λ) :
    freeDs2 ε (freeCurl ε X) μ x + dfw ε μ (freeDiv ε X) x = lap ε (X μ) x := by
  have hd : dfw ε μ (freeDiv ε X) x = ∑ ν, dfw ε μ (dbw ε ν (X ν)) x :=
    dif_sum univ ε true μ (fun ν ↦ dbw ε ν (X ν)) x
  rw [freeDs2, hd, ← sum_add_distrib]
  refine sum_congr rfl fun ν _ ↦ ?_
  have hc : dfw ε μ (dbw ε ν (X ν)) = dbw ε ν (dfw ε μ (X ν)) :=
    dif_comm ε true false μ ν (X ν)
  rw [hc]
  by_cases h : ν = μ
  · simp [h]
  rw [ite_eq_left h]
  simp only [freeCurl, dbw, smul_sub]
  abel

omit [NormedSpace ℝ V] in
/-- Minimum mesh distance gives the Hölder gain in Supplement `lem:tensor-divergence`. -/
theorem norm_sub_le_mul_rpow_of_norm_le_mul (hε : 0 < ε) (hβ : 0 ≤ β) {f : Λ → V}
    (hf : ∀ x, ‖f x‖ ≤ B * ε) (x z : Λ) :
    ‖f (x + z) - f x‖ ≤ 2 * B * ε ^ (1 - β) * (ε * l1 z) ^ β := by
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hf x)) hε
  by_cases hz : z = 0
  · simp only [hz, add_zero, sub_self, norm_zero]
    have := l1_nonneg (0 : Λ)
    positivity
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  have h₁ : 1 ≤ l1 z := by
    refine le_trans ?_ (single_le_sum (f := fun j ↦ |(z j : ℝ)|)
      (fun _ _ ↦ abs_nonneg _) (mem_univ i))
    exact_mod_cast Int.one_le_abs hi
  calc
    _ ≤ B * ε + B * ε := (norm_sub_le _ _).trans (add_le_add (hf _) (hf _))
    _ = 2 * B * ε ^ (1 - β) * ε ^ β := by
      rw [mul_assoc, ← Real.rpow_add hε, sub_add_cancel, Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hε.le (le_mul_of_one_le_right hε.le h₁) hβ) (by positivity)

variable [CompleteSpace V]

/-- The massive propagator commutes with either difference on bounded sources
(Supplement `lem:tensor-divergence`). -/
theorem resolvent_dif_comm {M : ℝ} {f : Λ → V} (hf : ∀ x, ‖f x‖ ≤ M)
    (ε : ℝ) (b : Bool) (μ : Fin 4) :
    resolvent ε (dif ε b μ f) = dif ε b μ (resolvent ε f) := by
  funext x
  rw [dif_resolvent hf, resolvent]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [heatOp_dif (Set.mem_Ioi.mp ht).le hf]

/-- Supplement `lem:tensor-divergence`, the propagator and the forms at the trivial
configuration. The forms are explicitly `freeCurl ε X` (antisymmetric by `freeCurl_swap`)
and `freeDiv ε X`. Write the supremum bound as `B * ε` to exhibit the mesh gain. -/
theorem exists_divergenceForms_of_bounded (hε : 0 < ε) (hβ : 0 < β) (hβ' : β < 1)
    {T : Fin 4 → Fin 4 → Λ → V} (hT : ∀ ρ μ x, ‖T ρ μ x‖ ≤ B * ε) :
    ∃ X : Fin 4 → Λ → V,
      (∀ μ x, freeDiv ε (fun ρ ↦ T ρ μ) x =
        freeDs2 ε (freeCurl ε X) μ x + dfw ε μ (freeDiv ε X) x + X μ x) ∧
      (∀ μ x, ‖X μ x‖ ≤ 8 * B * ε) ∧
      (∀ b ν μ x, ‖dif ε b ν (X μ) x‖ ≤ 8 * CS β * B * ε ^ (1 - β)) ∧
      ∀ b ν μ x z, ‖dif ε b ν (X μ) (x + z) - dif ε b ν (X μ) x‖ ≤
        8 * CS β * B * ε ^ (1 - β) * (ε * l1 z) ^ β := by
  let R := fun μ ρ ↦ dbw ε ρ (resolvent ε (T ρ μ))
  let X := fun μ x ↦ ∑ ρ, R μ ρ x
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hT 0 0 0)) hε
  have hF : 0 ≤ 2 * B * ε ^ (1 - β) := by positivity
  have hh := fun ρ μ ↦ norm_sub_le_mul_rpow_of_norm_le_mul hε hβ.le (hT ρ μ)
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · intro μ x
    rw [free_hodge, LocalLaplacian.lap_sum (R μ), ← sum_add_distrib]
    refine sum_congr rfl fun ρ _ ↦ ?_
    unfold R
    rw [LocalLaplacian.lap_dbw, ← LocalLaplacian.dbw_add,
      funext (lap_resolvent_add hε (hT ρ μ))]
  · intro μ x
    refine (norm_sum_le_of_le (f := fun ρ ↦ R μ ρ x) (n := fun _ ↦ 2 * (B * ε)) univ
      (fun ρ _ ↦ norm_dif_resolvent_le hε (hT ρ μ) false ρ x)).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    exact le_of_eq (by ring)
  · intro b ν μ x
    rw [dif_sum univ ε b ν (R μ)]
    refine (norm_sum_le_of_le (n := fun _ ↦ CS β * (2 * B * ε ^ (1 - β))) univ
      (fun ρ _ ↦ norm_dif_dif_resolvent_le hε hβ hβ' hF (hT ρ μ) (hh ρ μ)
        b false ν ρ x)).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    exact le_of_eq (by ring)
  · intro b ν μ x z
    rw [dif_sum univ ε b ν (R μ), dif_sum univ ε b ν (R μ), ← sum_sub_distrib]
    refine (norm_sum_le_of_le (n := fun _ ↦ CS β * (2 * B * ε ^ (1 - β)) * (ε * l1 z) ^ β)
      univ (fun ρ _ ↦ norm_dif_dif_resolvent_sub_le hε hβ hβ' hF (hT ρ μ) (hh ρ μ)
        b false ν ρ x z)).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    exact le_of_eq (by ring)

end CoreLean.WilsonLoop
