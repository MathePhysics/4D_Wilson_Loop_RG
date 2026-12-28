module

public import CoreLean.WilsonLoop.FixedVolumeGap.MarkedCells
public import CoreLean.WilsonLoop.FixedVolumeGap.PartitionLower

/-!
# The cost of a reflected family of marked plaquettes

The cost per cell of a family of reflected marks in [FV] `lem:sparse` is uniform in
the volume of the torus.

## Main statements

* `TorusField.card_mul_le_action_of_isMarked` bounds the action below by `δ` per
  distinct marked plaquette of a fixed orientation.
* `setLIntegral_le_of_forall_isMarked_plaqBase` bounds the unnormalised mass of the
  event that every cell carries its prescribed mark.
* `eventually_torusGibbsReal_forall_isMarked_plaqBase_le` bounds the probability of
  that event at large coupling.
* `eventually_torusGibbs_forall_mem_isMarked_plaqBase_le` gives the exponential
  probability bound for any subset of the cells on a torus with even sides.

## Implementation notes

For a fixed orientation and placement, marking every unit cell forces at least
`V / 2^d` distinct marks, where `V` is the number of sites. At large coupling the
exponential loss in the unnormalised integral absorbs the logarithmic cost of the
partition function. The chessboard estimate then gives the same cost per cell for
a subset of the cells.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open TorusSite

variable {N : ℕ}

section

variable {d : ℕ} {G : GaugeGroup N} {n : Fin d → ℕ} [∀ μ, NeZero (n μ)]

/-- The action counts at least `δ` per marked base of a fixed orientation
([FV] `lem:sparse`). -/
theorem TorusField.card_mul_le_action_of_isMarked {i j : Fin d} (hij : i < j)
    {δ : ℝ} {U : TorusField G n} (S : Finset (TorusSite n))
    (hm : ∀ x ∈ S, U.IsMarked δ i j x) : #S * δ ≤ U.action := by
  let F (x : TorusSite n) (k l : Fin d) := if k < l then wilsonTerm (U.plaq k l x) else 0
  have hF (x k l) : 0 ≤ F x k l := by
    unfold F
    split
    · exact wilsonTerm_nonneg _
    · exact le_rfl
  have hs (x k) : 0 ≤ ∑ l, F x k l := sum_nonneg fun _ _ ↦ hF ..
  calc
    #S * δ = ∑ _ ∈ S, δ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ S, ∑ k, ∑ l, F x k l := by
      refine sum_le_sum fun x hx ↦ ?_
      calc
        δ ≤ F x i j := by simpa only [F, ite_eq_left hij, IsMarked] using hm x hx
        _ ≤ ∑ l, F x i l := single_le_sum (fun l _ ↦ hF x i l) (mem_univ j)
        _ ≤ _ := single_le_sum (fun k _ ↦ hs x k) (mem_univ i)
    _ ≤ U.action := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun _ _ _ ↦ sum_nonneg fun _ _ ↦ hs ..

variable [CompactSpace G.carrier]

/-- **Unnormalised mass of the fully reflected event** ([FV] `lem:sparse`).
A boundary plaquette occurs at most `2^d` times. -/
theorem setLIntegral_le_of_forall_isMarked_plaqBase {i j : Fin d} (hij : i < j)
    (t : Fin d → ZMod 2) {δ β : ℝ} (hδ : 0 ≤ δ) (hβ : 0 ≤ β) :
    ∫⁻ U in {U : TorusField G n | ∀ x, U.IsMarked δ i j (plaqBase i j t x)},
        ENNReal.ofReal (Real.exp (-β * U.action)) ∂torusHaar G n ≤
      ENNReal.ofReal (Real.exp (-(δ / 2 ^ d * β * Fintype.card (TorusSite n)))) := by
  classical
  refine (setLIntegral_mono (g := fun _ ↦ ENNReal.ofReal (Real.exp
    (-(δ / 2 ^ d * β * Fintype.card (TorusSite n))))) measurable_const ?_).trans ?_
  · intro U hU
    let S := univ.image (plaqBase (n := n) i j t)
    have hcard : (Fintype.card (TorusSite n) : ℝ) ≤ #S * (2 : ℝ) ^ d := by
      exact_mod_cast card_le_card_image_plaqBase_mul i j t (univ : Finset (TorusSite n))
    have hact : #S * δ ≤ U.action := by
      refine U.card_mul_le_action_of_isMarked hij S fun y hy ↦ ?_
      obtain ⟨x, _, rfl⟩ := mem_image.mp hy
      exact hU x
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_le_exp, neg_mul, neg_le_neg_iff]
    calc
      _ = β * (Fintype.card (TorusSite n) / (2 : ℝ) ^ d * δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr hcard) hδ).trans hact) hβ
  · rw [setLIntegral_const]
    exact mul_le_of_le_one_right' (prob_le_one)

end

variable (G : GaugeGroup N) [CompactSpace G.carrier] [NeZero N] (d : ℕ)

/-- **Fully reflected probability** ([FV] `lem:sparse`). Above a threshold independent of
the lattice, half of the cost of the marks pays for the reciprocal partition function. -/
theorem eventually_torusGibbsReal_forall_isMarked_plaqBase_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ β : ℝ in atTop, ∀ (n : Fin d → ℕ) [∀ μ, NeZero (n μ)] {i j : Fin d}, i < j →
      ∀ t : Fin d → ZMod 2,
        (torusGibbs G n β).real {U | ∀ x, U.IsMarked δ i j (plaqBase i j t x)} ≤
          Real.exp (-(δ / 2 ^ d / 2 * β * Fintype.card (TorusSite n))) := by
  obtain ⟨C, _, hC⟩ := exists_exp_le_torusPartitionFn G d
  have ho := ((Asymptotics.isLittleO_const_id_atTop (1 : ℝ)).add
    Real.isLittleO_log_id_atTop).const_mul_left C
  filter_upwards [eventually_ge_atTop 1,
    ho.bound (show 0 < δ / 2 ^ d / 2 by positivity)] with β hβ hlog
  intro n _ i j hij t
  have hb : 0 ≤ β := zero_le_one.trans hβ
  have hcost : C * (1 + Real.log β) ≤ δ / 2 ^ d / 2 * β := by
    refine (le_abs_self _).trans ?_
    simpa only [Real.norm_eq_abs, id, abs_of_nonneg hb] using hlog
  have hm : MeasurableSet {U : TorusField G n | ∀ x, U.IsMarked δ i j (plaqBase i j t x)} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x ↦ TorusField.measurableSet_isMarked _ _ _ _
  apply ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le
  rw [torusGibbs_apply _ _ _ hm]
  refine (mul_le_mul_right (setLIntegral_le_of_forall_isMarked_plaqBase hij t hδ.le hb) _).trans ?_
  have hz := torusPartitionFn_pos G n β
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← div_eq_inv_mul, div_le_iff₀ hz]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hC β hβ n) (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hcost
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (TorusSite n)))]

/-- The exponential estimate for the copies in any set of distinct unit cells. There is
no loss from the volume in the chessboard step of [FV] `lem:sparse`. -/
theorem eventually_torusGibbs_forall_mem_isMarked_plaqBase_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ β : ℝ in atTop, ∀ (n : Fin d → ℕ) [∀ μ, NeZero (n μ)], (∀ μ, Even (n μ)) →
      ∀ {i j : Fin d}, i < j → ∀ (t : Fin d → ZMod 2) (S : Finset (TorusSite n)),
        torusGibbs G n β {U | ∀ x ∈ S, U.IsMarked δ i j (plaqBase i j t x)} ≤
          ENNReal.ofReal (Real.exp (-(δ / 2 ^ d / 2 * β * #S))) := by
  filter_upwards [eventually_torusGibbsReal_forall_isMarked_plaqBase_le G d hδ] with β hβ
  intro n _ hn i j hij t S
  have hc := TorusReflection.torusGibbsReal_forall_mem_le_rpow hn β
    (fun x (U : TorusField G n) ↦ U.IsMarked δ i j (plaqBase i j t x))
    (fun _ ↦ TorusField.measurableSet_isMarked _ _ _ _)
    (fun _ _ _ hx ↦ TorusField.isMarked_plaqBase_iff_of_eqOn hij.ne t δ hx)
    (fun x μ a ↦ TorusField.isMarked_pullback_plaqBase_iff hij.ne t μ a (hn μ) δ x) S
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  refine hc.trans ((pow_le_pow_left₀ (by positivity)
    (Real.rpow_le_rpow measureReal_nonneg (hβ n hij t) (by positivity)) #S).trans_eq ?_)
  rw [← Real.exp_mul, ← Real.exp_nat_mul, neg_mul, mul_inv_cancel_right₀
    (show (Fintype.card (TorusSite n) : ℝ) ≠ 0 by positivity), mul_neg, mul_comm]

end CoreLean.WilsonLoop
