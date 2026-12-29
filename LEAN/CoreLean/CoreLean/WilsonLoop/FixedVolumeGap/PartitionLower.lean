module

public import CoreLean.LatticePaths
public import CoreLean.WilsonLoop.Core.FieldBallVolume
public import CoreLean.WilsonLoop.FixedVolumeGap.Gibbs
public import CoreLean.WilsonLoop.GaugeGroup.Logarithm

/-!
# A volume-uniform lower bound for the torus partition function

The lower bound for the empty integral in [FV] `lem:sparse` applies to the measure
of `eq:measure` on a rectangular torus.

## Main statements

* `wilsonTerm_mul_mul_inv_mul_inv_le` bounds the weight of one plaquette.
* `torusHaar_forall_mem_gaugeBall` computes the volume of a ball of fields.
* `exists_exp_le_torusPartitionFn` bounds the partition function from below for every
  `β ≥ 1`, uniformly in the side lengths.

## Implementation notes

Restrict each positive bond to the operator norm ball of radius `1 / √β` about the
identity. Unitarity bounds the plaquette weight by eight times the squared radius.
The remaining cost is the volume of the product of the balls, estimated with
[WL] `eq:trivial-term-lower`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

section

variable {d : ℕ} {G : GaugeGroup N} {n : Fin d → ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- Four unitary bonds in the ball of radius `r` give a plaquette weight at most `8r²`
([FV] `lem:sparse`). The four deviations add in operator norm. -/
theorem wilsonTerm_mul_mul_inv_mul_inv_le [NeZero N] {r : ℝ} {a b c e : G.carrier}
    (ha : a ∈ gaugeBall G r) (hb : b ∈ gaugeBall G r)
    (hc : c ∈ gaugeBall G r) (he : e ∈ gaugeBall G r) :
    wilsonTerm (a * b * c⁻¹ * e⁻¹) ≤ 8 * r ^ 2 := by
  let p := a * b * c⁻¹ * e⁻¹
  have h : ‖((p : GLN) : Mat) - 1‖ ≤ 4 * r := by
    have hmul (x y : G.carrier) :
        ‖(((x * y : G.carrier) : GLN) : Mat) - 1‖ ≤
          ‖((x : GLN) : Mat) - 1‖ + ‖((y : GLN) : Mat) - 1‖ :=
      LatticePaths.norm_mul_sub_one_le (h := (y : GLN)) (G.unitary _ x.2)
    have hinv (x : G.carrier) : ‖(((x⁻¹ : G.carrier) : GLN) : Mat) - 1‖ = ‖((x : GLN) : Mat) - 1‖ :=
      LatticePaths.norm_inv_sub_one' (G.unitary _ x.2)
    refine (hmul (a * b * c⁻¹) e⁻¹).trans ?_
    rw [hinv]
    have h₁ := hmul (a * b) c⁻¹
    rw [hinv] at h₁
    linarith only [h₁, hmul a b, mem_gaugeBall.mp ha, mem_gaugeBall.mp hb,
      mem_gaugeBall.mp hc, mem_gaugeBall.mp he]
  rw [wilsonTerm, plaquette_norm (NeZero.pos N) _ (G.unitary _ p.2)]
  have hs' := (hs_le_opNorm (NeZero.pos N) _).trans h
  linarith only [pow_le_pow_left₀ (show 0 ≤ hs _ from Real.sqrt_nonneg _) hs' 2]

variable [∀ i, NeZero (n i)]

/-- The Wilson action on a ball of fields, counting at most `d²` plaquettes per site
([FV] `lem:sparse`). -/
theorem TorusField.action_le_of_mem_gaugeBall [NeZero N] {r : ℝ} {U : TorusField G n}
    (h : ∀ i x, U i x ∈ gaugeBall G r) :
    U.action ≤ Fintype.card (TorusSite n) * (d * (d * (8 * r ^ 2 : ℝ))) := by
  unfold action
  refine (Finset.sum_le_sum (g := fun _ ↦ ∑ _ : Fin d, ∑ _ : Fin d, (8 * r ^ 2 : ℝ))
    (fun x _ ↦ Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)).trans_eq ?_
  · split
    · exact wilsonTerm_mul_mul_inv_mul_inv_le (h _ _) (h _ _) (h _ _) (h _ _)
    · positivity
  · simp

variable (G) [CompactSpace G.carrier] (n)

/-- The Haar volume of the ball of fields is the volume of a single ball raised to the
number of positive bonds ([FV] `lem:sparse`). -/
theorem torusHaar_forall_mem_gaugeBall (r : ℝ) :
    torusHaar G n {U | ∀ i x, U i x ∈ gaugeBall G r} =
      haar G (gaugeBall G r) ^ (Fintype.card (TorusSite n) * d) := by
  rw [torusHaar, Measure.pi_pi_setOf_forall_mem, Fintype.card_fin, Nat.mul_comm]

/-- Restricting the partition function to the ball of radius `r` about the trivial field
([FV] `lem:sparse`). -/
theorem gaugeBallVolume_pow_mul_exp_le_torusPartitionFn [NeZero N] {β : ℝ} (hβ : 0 ≤ β)
    (r : ℝ) :
    gaugeBallVolume G r ^ (Fintype.card (TorusSite n) * d) *
        Real.exp (-β * (Fintype.card (TorusSite n) * (d * (d * (8 * r ^ 2 : ℝ))))) ≤
      torusPartitionFn G n β := by
  let B := {U : TorusField G n | ∀ i x, U i x ∈ gaugeBall G r}
  have hB : MeasurableSet B := by
    rw [show B = _ from Set.setOf_forall_mem_eq_pi_pi (gaugeBall G r)]
    exact MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_gaugeBall G r
  have he : (torusHaar G n).real B = gaugeBallVolume G r ^ (Fintype.card (TorusSite n) * d) := by
    unfold B
    rw [Measure.real, torusHaar_forall_mem_gaugeBall, ENNReal.toReal_pow]
    rfl
  rw [← he, mul_comm]
  have hint := integrable_exp_action G n β
  refine le_trans ?_ (setIntegral_le_integral (s := B) hint
    (.of_forall fun _ ↦ (Real.exp_pos _).le))
  refine setIntegral_ge_of_const_le_real hB (measure_ne_top _ _) (fun U hU ↦ ?_)
    hint.integrableOn
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (TorusField.action_le_of_mem_gaugeBall hU) (neg_nonpos.mpr hβ))

end

variable (G : GaugeGroup N) [CompactSpace G.carrier] [NeZero N] (d : ℕ) in
/-- **Uniform lower bound for the empty integral** ([FV] `lem:sparse`). The constant depends
on `G` and the dimension, and works also for unequal and odd side lengths. -/
theorem exists_exp_le_torusPartitionFn :
    ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 1 ≤ β → ∀ (n : Fin d → ℕ) [∀ i, NeZero (n i)],
      Real.exp (-C * Fintype.card (TorusSite n) * (1 + Real.log β)) ≤ torusPartitionFn G n β := by
  obtain ⟨c, hc, hc₁, hv⟩ := exists_mul_pow_le_haar_gaugeBall G.lieInput_of_compactSpace
  let D := Module.finrank ℝ (GaugeGroup.LieSpace G.lieInput_of_compactSpace)
  let A : ℝ := 8 * (d : ℝ) ^ 2 - d * Real.log c
  let B : ℝ := d * (D : ℝ) / 2
  have ha : 0 ≤ A := sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (Real.log_nonpos hc.le hc₁)).trans (by positivity))
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨A + B + 1, by positivity, fun β hβ n _ ↦ ?_⟩
  have hpos : 0 < β := zero_lt_one.trans_le hβ
  let r := (Real.sqrt β)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hr₁ : r ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hβ)
  have hvol : c * r ^ D ≤ gaugeBallVolume G r := by
    have h := ENNReal.toReal_mono (measure_ne_top _ _) (hv r hr hr₁)
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  set V := Fintype.card (TorusSite n)
  refine le_trans ?_ (gaugeBallVolume_pow_mul_exp_le_torusPartitionFn G n hpos.le r)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hvol (V * d)) (Real.exp_pos _).le)
  have hlog : c * r ^ D = Real.exp (Real.log c - D * (Real.log β / 2)) := by
    conv_lhs => rw [← Real.exp_log (show 0 < c * r ^ D by positivity)]
    rw [Real.log_mul hc.ne' (by positivity), Real.log_pow, Real.log_inv, Real.log_sqrt hpos.le]
    ring_nf
  rw [hlog, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have he : β * r ^ 2 = 1 := by
    unfold r
    rw [inv_pow, Real.sq_sqrt hpos.le, mul_inv_cancel₀ hpos.ne']
  calc
    _ ≤ -(V : ℝ) * (A + B * Real.log β) := by
      rw [neg_mul, neg_mul, neg_mul, neg_le_neg_iff]
      have := Real.log_nonneg hβ
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) V)
        (show 0 ≤ B + 1 + (A + 1) * Real.log β by positivity)]
    _ = _ := by
      unfold A B
      push_cast
      linear_combination 8 * (V : ℝ) * (d : ℝ) ^ 2 * he

end CoreLean.WilsonLoop
