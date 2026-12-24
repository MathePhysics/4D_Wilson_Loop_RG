module

public import CoreLean.SF1
public import CoreLean.GD29b
public import CoreLean.RetainedTripleSetTransposeRows

@[expose] public section

/-! # The decay of the field of the data of one layer

The proof of `lem:remainder-local`, "The parameters": "Summing the exponential estimate of that proposition over the
constraint bonds in layer `n` … gives `Ce^{112κ₁}r_*L^{-16(n-j-2)_+}` for the increment." For data `𝔟` on rows `c` of
scale `n` whose initial centres have scale `n`, and a block `y`, the sum of `prop:parameter-field`(v),
`Σ_c e^{-θ/2·d(c₋, y)}a_c‖𝔟(c)‖`, is at most `4c₁(¼, θ)‖𝔟‖_{∞,(-1)}e^{-θ/4·RM(n − j(y) − 1)}`:
* `a_c‖𝔟(c)‖ ≤ ‖𝔟‖_{∞,(-1)}` (the layer norm with the weight `1`, `layerNorm_ge`);
* `d(c₋, y) ≥ RM(n − j(y) − 1)` (`dB_ge_layers`), so that half of the rate gives the factor of the layers;
* at most four rows of scale `n` have a given initial centre (`fiber_scale_card_le`), and
  `Σ_{y'}e^{-θ/4·d(y, y')} ≤ c₁(¼, θ)` (`sum_dB_gen`).
* `layerNorm_ge`, `rows_decay_le`. -/

open scoped Classical Matrix.Norms.L2Operator
open Finset

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal BlockFormDirichlet.LayerBump RetainedVariational

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- **`a_c‖𝔟(c)‖ ≤ ‖𝔟‖_{∞,(-1)}`.** -/
lemma layerNorm_ge (Z : Set (Tor (ellT S.L S.mT))) (𝔟 : retainedTripleSetRows (S := S) Z → Mat)
    (c : retainedTripleSetRows (S := S) Z) :
    c.val.ac * ‖𝔟 c‖ ≤ retainedTripleSetLayerNorm Z (fun _ => 1) 𝔟 := by
  have hw : retainedAverageLayerWeight S (fun _ => 1) (-1) c.val = c.val.ac := by
    simp [retainedAverageLayerWeight]
  rw [← hw]
  exact (retainedTripleSetLayerNorm_le (S := S) Z (fun _ => 1) 𝔟
    (retainedTripleSetLayerNorm_nonneg (S := S) Z (fun _ => 1) (fun _ => zero_le_one) 𝔟)).1 le_rfl c

/-- **The decay of the sum of `prop:parameter-field`(v) for data on one layer.** -/
theorem rows_decay_le (hL2 : 2 ≤ S.L) (hRM : S.L ≤ S.R * S.L ^ S.mM) {θ : ℝ} (hθ : 0 < θ)
    (hr : (S.toContSeq).r1 (1 / 4) θ ≤ RM) (Z : Set (Tor (ellT S.L S.mT)))
    (𝔟 : retainedTripleSetRows (S := S) Z → Mat) (n : ℕ)
    (hsc : ∀ c, 𝔟 c ≠ 0 → c.val.scale = n ∧ (S.toDomSeq).sc (layerInitialCenter c.val).1 = n) (y : Bp S) :
    ∑ c ∈ Finset.univ.filter (fun c => 𝔟 c ≠ 0),
        Real.exp (-(θ / 2 * dB S (layerInitialCenter c.val) y)) * c.val.ac * ‖𝔟 c‖ ≤
      4 * (S.toContSeq).c1 (1 / 4) θ * retainedTripleSetLayerNorm Z (fun _ => 1) 𝔟 *
        Real.exp (-(θ / 4 * (RM * ((n - (S.toDomSeq).sc y.1 - 1 : ℕ) : ℝ)))) := by
  set nb := retainedTripleSetLayerNorm Z (fun _ => 1) 𝔟 with hnbd
  set E := Real.exp (-(θ / 4 * (RM * ((n - (S.toDomSeq).sc y.1 - 1 : ℕ) : ℝ)))) with hEd
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hnb0 : 0 ≤ nb := retainedTripleSetLayerNorm_nonneg (S := S) Z (fun _ => 1) (fun _ => zero_le_one) 𝔟
  -- each term
  have hterm : ∀ c ∈ Finset.univ.filter (fun c => 𝔟 c ≠ 0),
      Real.exp (-(θ / 2 * dB S (layerInitialCenter c.val) y)) * c.val.ac * ‖𝔟 c‖ ≤
        (E * nb) * Real.exp (-(1 / 4 * θ * dB S y (layerInitialCenter c.val))) := by
    intro c hc
    have hne := (mem_filter.1 hc).2
    have hd0 := dB_ge_layers hL2 y (layerInitialCenter c.val)
    rw [(hsc c hne).2] at hd0
    have hd : RM * ((n - (S.toDomSeq).sc y.1 - 1 : ℕ) : ℝ) ≤ dB S y (layerInitialCenter c.val) := by
      by_cases hle : (S.toDomSeq).sc y.1 + 1 ≤ n
      · have e : ((n - (S.toDomSeq).sc y.1 - 1 : ℕ) : ℝ) = (n : ℝ) - (S.toDomSeq).sc y.1 - 1 := by
          rw [Nat.sub_sub, Nat.cast_sub hle]; push_cast; ring
        rw [e]; exact hd0
      · have e : (n - (S.toDomSeq).sc y.1 - 1 : ℕ) = 0 := by omega
        rw [e, Nat.cast_zero, mul_zero]
        exact ENNReal.toReal_nonneg
    have hsymm : dB S (layerInitialCenter c.val) y = dB S y (layerInitialCenter c.val) := by
      simp only [dB, S.dF_comm]
    have hexp : Real.exp (-(θ / 2 * dB S (layerInitialCenter c.val) y)) ≤
        E * Real.exp (-(1 / 4 * θ * dB S y (layerInitialCenter c.val))) := by
      rw [hEd, ← Real.exp_add, hsymm]
      refine Real.exp_le_exp.2 ?_
      nlinarith only [hd, hθ]
    have hb := layerNorm_ge Z 𝔟 c
    calc Real.exp (-(θ / 2 * dB S (layerInitialCenter c.val) y)) * c.val.ac * ‖𝔟 c‖
        = Real.exp (-(θ / 2 * dB S (layerInitialCenter c.val) y)) * (c.val.ac * ‖𝔟 c‖) := by ring
      _ ≤ (E * Real.exp (-(1 / 4 * θ * dB S y (layerInitialCenter c.val)))) * nb :=
          mul_le_mul hexp hb (mul_nonneg (Lattices.sp_pos S.Lpos _).le (norm_nonneg _))
            (mul_nonneg hE0 (Real.exp_pos _).le)
      _ = (E * nb) * Real.exp (-(1 / 4 * θ * dB S y (layerInitialCenter c.val))) := by ring
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  -- the sum over the rows, by their initial centres
  have hfib : ∑ c ∈ Finset.univ.filter (fun c => 𝔟 c ≠ 0),
      Real.exp (-(1 / 4 * θ * dB S y (layerInitialCenter c.val))) ≤
      ∑ y' : Bp S, 4 * Real.exp (-(1 / 4 * θ * dB S y y')) := by
    rw [← sum_fiberwise_of_maps_to (g := fun c => layerInitialCenter c.val) (t := (univ : Finset (Bp S)))
      (fun _ _ => mem_univ _)]
    refine sum_le_sum fun y' _ => ?_
    have hcongr : ∑ c ∈ (Finset.univ.filter (fun c => 𝔟 c ≠ 0)).filter
        (fun c => layerInitialCenter c.val = y'), Real.exp (-(1 / 4 * θ * dB S y (layerInitialCenter c.val))) =
        ∑ c ∈ (Finset.univ.filter (fun c => 𝔟 c ≠ 0)).filter (fun c => layerInitialCenter c.val = y'),
          Real.exp (-(1 / 4 * θ * dB S y y')) :=
      sum_congr rfl fun c hc => by rw [(mem_filter.1 hc).2]
    rw [hcongr, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hcard : ((Finset.univ.filter (fun c => 𝔟 c ≠ 0)).filter (fun c => layerInitialCenter c.val = y')).card ≤
        (Finset.univ.filter fun c : LBond S => layerInitialCenter c = y' ∧ c.scale = n).card := by
      refine card_le_card_of_injOn (fun c => c.val) (fun c hc => ?_) (fun c _ c' _ h => Subtype.ext h)
      obtain ⟨hc1, hc2⟩ := mem_filter.1 hc
      exact mem_filter.2 ⟨mem_univ _, hc2, (hsc c (mem_filter.1 hc1).2).1⟩
    exact_mod_cast hcard.trans (fiber_scale_card_le hRM y' n)
  have hsum := sum_dB_gen S (α := 1 / 4) (δ := θ) (by norm_num) hθ hr y
  rw [← mul_sum] at hfib
  have h4 := hfib.trans (mul_le_mul_of_nonneg_left hsum (by norm_num))
  calc E * nb * ∑ c ∈ Finset.univ.filter (fun c => 𝔟 c ≠ 0),
        Real.exp (-(1 / 4 * θ * dB S y (layerInitialCenter c.val)))
      ≤ E * nb * (4 * (S.toContSeq).c1 (1 / 4) θ) := mul_le_mul_of_nonneg_left h4 (mul_nonneg hE0 hnb0)
    _ = 4 * (S.toContSeq).c1 (1 / 4) θ * nb * E := by ring

end WalkFamilies
end CoreLean
