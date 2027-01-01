module

public import CoreLean.WilsonLoop.Core.StraightLiftPerturbation
public import CoreLean.WilsonLoop.Core.TwoLatticeCurrent
public import CoreLean.WilsonLoop.Core.WeightedPairingStar

/-!
# The current of a field on two lattices: the torus lift

Supplement `S-lem:two-lattice-current` (iii) for the transpose of the torus lift `𝓛` of
`lem:form-lift`(iv) at the trivial configuration.  At `U = 1` the transpose is given by the weights
`straightLiftWeight` of `lem:two-lattice-products`, `(𝓛ᵀg)(μ, y) = L⁻⁴ Σ_b w(μ, b, y) g(μ, b)`;
their coarse mass is `L⁴` and their coarse variation at most `7⁴ · 2L · L⁴`, so that
`exists_twoLatticeCurrent_current` applies with `C_𝓛 = 7⁴ · 2L`.

## Main statements

* `straightLiftT_one_apply`: the transpose of the lift at `U = 1` by its weights.
* `IsUnitStencil.sum_abs_le`: the coarse variation of a unit stencil.
* `sum_straightLiftWeight`: the coarse mass of the weights of the lift.
* `exists_twoLatticeCurrent_straightLiftT`: (iii) for the torus lift.

## References

* Supplement `S-lem:two-lattice-current` (iii) and its proof, `lem:form-lift`(iv),
  `lem:two-lattice-products`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open MultiscaleAverages LatticePaths Transports Blocks ConcretePairing

section Weights

variable {N h m k j : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Coarse" => nn h m k (j + 1)
local notation "Fine" => nn h m k j
local notation "Lr" => ((2 * h + 1 : ℕ) : ℝ)
local notation "Lc" => ((2 * h + 1 : ℕ) : ℂ)

/-- **The transpose of the torus lift at `U = 1` by its weights** (Supplement, the proof of
`lem:two-lattice-current`, and `lem:two-lattice-products`):
`(𝓛ᵀg)(μ, y) = L⁻⁴ Σ_b w(μ, b, y) g(μ, b)` with the weights `straightLiftWeight`. -/
theorem straightLiftT_one_apply (hj : j < k) (hn : 4 * h + 4 ≤ Fine) (Z : Form1 N Fine)
    (μ : Fin 4) (y : Site Coarse) :
    straightLiftT (1 : Config N Fine) hj ⊤ Z μ y =
      unitTranspose (straightLiftWeight hj) μ (Z μ) y := by
  refine sub_eq_zero.1 (ntr_star_mul_self_eq_zero_iff.1 ?_)
  rw [mul_sub, ntr_sub, sub_eq_zero]
  generalize star (_ : Mat) = X
  rw [straightLiftT, ntr_mul_stepTranspose, sum_eq_single_of_mem μ (mem_univ μ)]
  · rw [unitTranspose_apply, ← Complex.coe_smul, mul_smul_comm, ntr_smul,
      Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast, inv_pow]
    conv_rhs => rw [mul_sum, ntr_sum]
    refine congrArg (fun z : ℂ ↦ (Lc ^ 4)⁻¹ * z) (sum_congr rfl fun b _ ↦ ?_)
    rw [straightLift_one_apply hj hn, sum_eq_single_of_mem y (mem_univ y)]
    · simp [single1]
    · intro z _ hz
      simp [single1, hz]
  · intro κ _ hκ
    simp [straightLift_one_apply hj hn, single1, hκ, ntr]

/-- At the trivial field the lift transpose preserves every real submodule
and the comparison error vanishes (Supplement, `lem:form-lift`(iv)). -/
theorem isNearTranspose_straightLiftT_one (hj : j < k) (hn : 4 * h + 4 ≤ Fine)
    (V : Submodule ℝ Mat) (S : Fin 4 → Set (Site Coarse)) :
    IsNearTranspose (straightLiftWeight hj) (straightLiftT 1 hj ⊤) V S 0 0 := by
  intro μ y _ g M _ hV _
  rw [straightLiftT_one_apply hj hn, sub_self, norm_zero, zero_mul, zero_mul]
  exact ⟨V.smul_mem _ (V.sum_mem fun b _ ↦ V.smul_mem _ (hV μ b)), le_rfl⟩

/-- **The coarse variation of a unit stencil** (Supplement `lem:two-lattice-products`): at a
coarse site `y` only the fine sites within the distance `3L` of `Ly` carry weights, at most
`(6L + 1)⁴ ≤ (7L)⁴` of them, each of the variation at most `2L`; so
`Σ_b |w(μ, b, y)| ≤ 7⁴ · 2L · L⁴`. -/
theorem IsUnitStencil.sum_abs_le {w : Fin 4 → Site Fine → Site Coarse → ℝ}
    (hw : IsUnitStencil w) (μ : Fin 4) (y : Site Coarse) :
    ∑ b, |w μ b y| ≤ 7 ^ 4 * (2 * Lr) * Lr ^ 4 := by
  set B := univ.filter fun b : Site Fine ↦ dinf b (up h m k j y) ≤ 3 * (2 * h + 1)
  have hB : B.card ≤ (2 * (3 * (2 * h + 1)) + 1) ^ 4 := by
    have hs : B ⊆ Fintype.piFinset fun i ↦ univ.filter fun t : ZMod Fine ↦
        cd (t - up h m k j y i) ≤ 3 * (2 * h + 1) := fun b hb ↦
      Fintype.mem_piFinset.2 fun i ↦ mem_filter.2 ⟨mem_univ _, dinf_le_iff.1 (mem_filter.1 hb).2 i⟩
    refine (card_le_card hs).trans ?_
    rw [Fintype.card_piFinset]
    exact (prod_le_prod fun i _ ↦ card_filter_cd_sub_le (up h m k j y i) _).trans_eq (by simp)
  have hsub : ∑ b, |w μ b y| = ∑ b ∈ B, |w μ b y| := by
    refine (sum_subset (subset_univ B) fun b _ hb ↦ ?_).symm
    by_contra hne
    exact hb (mem_filter.2 ⟨mem_univ _, hw.range μ b y fun h0 ↦ hne (by simp [h0])⟩)
  have hcol (b : Site Fine) : |w μ b y| ≤ 2 * Lr :=
    (single_le_sum (f := fun z ↦ |w μ b z|) (fun _ _ ↦ abs_nonneg _) (mem_univ y)).trans
      (hw.variation μ b)
  calc ∑ b, |w μ b y| = ∑ b ∈ B, |w μ b y| := hsub
    _ ≤ B.card * (2 * Lr) := by
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun b _ ↦ hcol b
    _ ≤ (7 * Lr) ^ 4 * (2 * Lr) := by
      have hc : B.card ≤ (7 * (2 * h + 1)) ^ 4 :=
        hB.trans (Nat.pow_le_pow_left (by omega) 4)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = _ := by ring

/-- **The coarse mass of the weights of the torus lift** (Supplement, the proof of
`lem:two-lattice-current`: `Σ_b w(c, b) = 1` for the weights normalised by `L⁻⁴`): the transpose of
the lift at `U = 1` preserves the forms which are constant in each direction, since
`Q_st g = g`, `Q_st 1_F g = L⁻¹ g` (each line `[x, x + c]` contains one bond of `F`) and `P - 1`
annihilates the constant forms; by `straightLiftT_one_apply` at such a form,
`Σ_b w(μ, b, y) = L⁴`. -/
theorem sum_straightLiftWeight (hj : j < k) (hn : 4 * h + 4 ≤ Fine) (μ : Fin 4)
    (y : Site Coarse) : ∑ b, straightLiftWeight (h := h) (m := m) hj μ b y = Lr ^ 4 := by
  have he := straightLiftT_one_const (N := 1) hj hn (fun _ ↦ 1) μ y
  rw [straightLiftT_one_apply hj hn, unitTranspose_apply, ← sum_smul, smul_smul] at he
  symm
  apply (inv_mul_eq_one₀ (by positivity : Lr ^ 4 ≠ 0)).mp
  apply smul_left_injective ℝ (one_ne_zero (α := Matrix (Fin 1) (Fin 1) ℂ))
  simpa only [one_smul] using he

end Weights

variable {N : ℕ} [NeZero N]

/-- **Supplement `S-lem:two-lattice-current` (iii) for the torus lift**: the transpose of the
lift `𝓛` of `lem:form-lift`(iv) at the trivial configuration, `straightLiftT 1`, in the place of
the general weights of `exists_twoLatticeCurrent_current`: at every `y ∈ S`,
`a_j³ ‖𝐅^A(1, Y(𝐀))(μ, y) - (𝓛ᵀ𝐅^B(1, 𝐀))(μ, y)‖ ≤ C (a₀/a_j)^β ϱ²`. -/
theorem exists_twoLatticeCurrent_straightLiftT (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (h : ℕ) [NeZero h] {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k : ℕ} [NeZero m] (j : ℕ), 1 ≤ j → ∀ ϱ : ℝ, ϱ ≤ c →
      ∀ (S : Finset (Site (nn h m (k + 1) 1))) (A : Form1 N (nn h m (k + 1) 0)),
      (∀ κ z, A κ z ∈ G.lieC) →
      IsFieldOfSize (ChangeOfBase.grid h m (k + 1)) 1 (liftNbhd S (6 * (2 * h + 1))) (j + 1) ϱ A →
      HolderBoundOn 1 (liftNbhd S (6 * (2 * h + 1))) (liftNbhd S (6 * (2 * h + 1)))
        ((2 * h + 1) ^ (j + 1)) (fun q : Fin 4 × Fin 4 ↦ plaqCell q.1 q.2)
        (gradU ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) 1 A)
        (ϱ / (ChangeOfBase.grid h m (k + 1)).spacing (j + 1) ^ 2) β →
      ∀ μ : Fin 4, ∀ y ∈ S,
        (ChangeOfBase.grid h m k).spacing j ^ 3 *
            ‖currentRemainder ((ChangeOfBase.grid h m k).spacing 0 : ℂ) hG 1
                (firstMovedField 1 ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) A) μ
                (y.cast (nn_succ_succ h m k 0)) -
              straightLiftT 1 (Nat.succ_pos k) ⊤
                (currentRemainder ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) hG 1 A) μ y‖ ≤
          C * ((ChangeOfBase.grid h m k).spacing 0 / (ChangeOfBase.grid h m k).spacing j) ^ β *
            ϱ ^ 2 := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_twoLatticeCurrent_current G hG hGc h hβ hβ₁
  refine ⟨c, C * (7 ^ 4 * (2 * ((2 * h + 1 : ℕ) : ℝ))), hc, by positivity, ?_⟩
  intro m k _ j hj ϱ hϱ S A hA hsize hhol μ y hy
  have hn : 4 * h + 4 ≤ nn h m (k + 1) 0 :=
    four_mul_add_four_le_nn_of_two_le (NeZero.pos h) (by have := NeZero.pos m; omega)
  have hw := isUnitStencil_straightLiftWeight h m (Nat.succ_pos k)
  rw [straightLiftT_one_apply _ hn]
  exact H j hj ϱ hϱ S A hA hsize hhol _ _ hw.range (sum_straightLiftWeight _ hn)
    (hw.sum_abs_le) μ y hy

end CoreLean.WilsonLoop
