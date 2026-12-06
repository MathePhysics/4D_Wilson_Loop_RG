import CoreLean.WilsonLoop.Proof.Expectation

/-!
# The Wilson loop observables are bounded and continuous

A normalised character satisfies `|χ| ≤ 1` ([WL], before `eq:representation-constant`), so that the
observable `W_𝒞` of a loop ensemble ([WL] `eq:ensemble-observable`) is bounded by one, and so is its
expectation at every cutoff and every coupling.

## Main results

* `CoreLean.WilsonLoop.Irrep.norm_character_le_one`: `|χ(g)| ≤ 1`.
* `CoreLean.WilsonLoop.Irrep.continuous_character`: a character is continuous.
* `CoreLean.WilsonLoop.Ensemble.norm_observable_le_one`,
  `CoreLean.WilsonLoop.Ensemble.continuous_observable`: the observable of an ensemble is bounded
  by one and continuous.
* `CoreLean.WilsonLoop.Ensemble.norm_expect_observable_le_one`: `|𝔼[W_𝒞]| ≤ 1`.
-/

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N n : ℕ} {G : GaugeGroup N}

/-- `|χ(g)| ≤ 1` for the normalised character of a unitary representation ([WL], before
`eq:representation-constant`). -/
theorem Irrep.norm_character_le_one (π : Irrep G) (g : G.carrier) : ‖π.character g‖ ≤ 1 := by
  have hd : (0 : ℝ) < π.dim := Nat.cast_pos.2 π.dim_pos
  have htr : ‖(π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ).trace‖ ≤ π.dim := by
    calc ‖(π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ).trace‖
        ≤ ∑ i : Fin π.dim, ‖(π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) i i‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i : Fin π.dim, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ entry_norm_bound_of_unitary (π.toHom g).2 i i
      _ = π.dim := by simp
  unfold Irrep.character ntr
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left htr (inv_nonneg.2 hd.le)).trans_eq (inv_mul_cancel₀ hd.ne')

/-- A character is a continuous function on the group. -/
theorem Irrep.continuous_character (π : Irrep G) : Continuous π.character := by
  unfold Irrep.character ntr
  have h : Continuous fun g : G.carrier ↦
      (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) :=
    continuous_subtype_val.comp π.continuous_toHom
  fun_prop

/-- The Wilson loop `χ(U(C))` depends continuously on the gauge field. -/
theorem Loop.continuous_character_hol (C : Loop n) (π : Irrep G) (r : ℕ) :
    Continuous fun V : GField G (r * n) ↦ π.character (C.hol r V) :=
  π.continuous_character.comp (GField.continuous_hol _)

/-- A product of numbers of modulus at most one has modulus at most one. -/
theorem norm_list_prod_le_one {l : List ℂ} (h : ∀ z ∈ l, ‖z‖ ≤ 1) : ‖l.prod‖ ≤ 1 := by
  induction l with
  | nil => simp
  | cons z l ih =>
    rw [List.prod_cons, norm_mul]
    exact (mul_le_mul (h z List.mem_cons_self) (ih fun w hw ↦ h w (List.mem_cons_of_mem _ hw))
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

namespace Ensemble

variable (E : Ensemble n G) (r : ℕ)

/-- The observable of an ensemble is bounded by one. -/
theorem norm_observable_le_one (V : GField G (r * n)) : ‖E.observable r V‖ ≤ 1 := by
  unfold observable
  refine norm_list_prod_le_one fun z hz ↦ ?_
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hz
  exact p.2.norm_character_le_one _

/-- The observable of an ensemble is a continuous function of the gauge field. -/
theorem continuous_observable : Continuous (E.observable r) := by
  unfold observable
  exact continuous_list_prod _ fun p _ ↦ p.1.continuous_character_hol p.2 r

/-- `|𝔼[W_𝒞]| ≤ 1` at every cutoff and every coupling. -/
theorem norm_expect_observable_le_one [CompactSpace G.carrier] [NeZero (r * n)] (β : ℝ) :
    ‖expect G (r * n) β (E.observable r)‖ ≤ 1 :=
  norm_expect_le G β (E.norm_observable_le_one r)

end Ensemble

end WilsonLoop

end CoreLean
