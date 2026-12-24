module

public import CoreLean.WalkLemmaStatements

@[expose] public section

/-! # `lem:local-inverse` on the bonds of the layers

BALABAN_CORE.tex, l. 9887. The abstract `local_inverse_i` and `local_inverse_ii` (`LocalInverse.lean`) on kernels indexed
by a finite set `S` of positive bonds of the layers, with the first ends `c₋ = layerInitialCenter c` in `𝐁` and the
weighted distance `d = dB` (`bpMetric`). Every point is the first end of at most `n_b` bonds of `S`, so that the sums
`Σ_{c'}e^{-αδd(c₋, c'₋)}` are at most `n_bc₁(α, δ)` (`sum_bonds_le`, from `eq:summation`): with `α = ½` and the rate
`δ'` for (i) and for `-E` in (ii), and with `α = ½` and the rate `δ/2` for `lem:kernel-inverse` in (ii). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkLocal

/-- The weighted distance `d` of `𝐁` as a pseudometric. -/
def bpMetric (S : SeqDom) : PseudoMetricSpace (Bp S) where
  dist := dB S
  dist_self y := S.dF_self y.1
  dist_comm y z := S.dF_comm y.1 z.1
  dist_triangle y z w := S.dF_triangle y.1 z.1 w.1

lemma bpMetric_dist (S : SeqDom) (y z : Bp S) : @dist (Bp S) (bpMetric S).toDist y z = dB S y z := rfl

lemma c1_pos (S : SeqDom) {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) : 0 < (S.toContSeq).c1 α δ := by
  have hL := (S.toContSeq).L_pos
  have hαδ : 0 < α * δ := mul_pos hα hδ
  unfold Summation.ContSeq.c1
  positivity

open Classical in
/-- **The sums over the bonds of `S`**: if every point of `𝐁` is the first end of at most `n_b` bonds of `S`, then
`Σ_{c' ∈ S} e^{-αδd(c₋, c'₋)} ≤ n_bc₁(α, δ)` for `RM ≥ r₁(α, δ)`: grouped by their first ends, the terms are at most
`n_b` times those of `eq:summation`. -/
lemma sum_bonds_le (S : SeqDom) (Sb : Finset (SequenceIndex.LBond S)) (nb : ℕ)
    (hnb : ∀ y : Bp S, (Sb.filter fun c => layerInitialCenter c = y).card ≤ nb)
    {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hr : (S.toContSeq).r1 α δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (c : Sb) :
    ∑ c' : Sb, Real.exp (-(α * δ) * dB S (layerInitialCenter c.1) (layerInitialCenter c'.1)) ≤
      nb * (S.toContSeq).c1 α δ := by
  -- grouped by the first ends
  have h1 : ∑ c' : Sb, Real.exp (-(α * δ) * dB S (layerInitialCenter c.1) (layerInitialCenter c'.1)) =
      ∑ y : Bp S, ((Sb.filter fun c' => layerInitialCenter c' = y).card : ℝ) *
        Real.exp (-(α * δ) * dB S (layerInitialCenter c.1) y) := by
    rw [Finset.sum_coe_sort Sb
      (fun c' => Real.exp (-(α * δ) * dB S (layerInitialCenter c.1) (layerInitialCenter c')))]
    rw [← Finset.sum_fiberwise_of_maps_to (g := layerInitialCenter) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_congr rfl fun c' hc' => by rw [(Finset.mem_filter.mp hc').2], Finset.sum_const,
      nsmul_eq_mul]
  -- `eq:summation` at the first end of `c`
  have h2 : ∑ y : Bp S, Real.exp (-(α * δ) * dB S (layerInitialCenter c.1) y) ≤ (S.toContSeq).c1 α δ := by
    have h := S.summation_fine hα hδ hr (layerInitialCenter c.1).2
    rw [← Finset.sum_coe_sort (SmallFieldBlocks.detB S.toDomSeq)] at h
    refine le_of_eq_of_le (Finset.sum_congr rfl fun z _ => ?_) h
    unfold dB
    ring_nf
  rw [h1]
  calc _ ≤ ∑ y : Bp S, (nb : ℝ) * Real.exp (-(α * δ) * dB S (layerInitialCenter c.1) y) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hnb y) (Real.exp_pos _).le
    _ = nb * ∑ y : Bp S, Real.exp (-(α * δ) * dB S (layerInitialCenter c.1) y) := by rw [Finset.mul_sum]
    _ ≤ nb * (S.toContSeq).c1 α δ := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

open Classical in
/-- **`lem:local-inverse`** (core l. 9887): (i) by `local_inverse_i` with the sums `n_bc₁(½, δ')`; (ii) by
`local_inverse_ii` with the sums `n_bc₁(½, δ/2)` (rate `δ/4`) and `n_bc₁(½, δ')` (rate `δ'/2`). -/
theorem local_inverse : LocalInverseStatement := by
  intro S V _ _ _ Sb nb hnb1 hnb δ δ' κ γ ε hδ _ hδ' _ hκ hγ _ hε hr1 hr1' d ρ c₁'
  letI : PseudoMetricSpace (Bp S) := bpMetric S
  obtain ⟨fe, hfe⟩ : ∃ fe : Sb → Bp S, fe = fun c => layerInitialCenter c.1 := ⟨_, rfl⟩
  subst hfe
  have hK' : ∀ c : Sb, ∑ c' : Sb, Real.exp (-(δ' / 2) * dist (layerInitialCenter c.1) (layerInitialCenter c'.1)) ≤
      nb * c₁' := fun c =>
    le_of_eq_of_le (Finset.sum_congr rfl fun c' _ => by
      show Real.exp (-(δ' / 2) * dB S _ _) = Real.exp (-(1 / 2 * δ') * dB S _ _)
      ring_nf) (sum_bonds_le S Sb nb hnb (by norm_num) hδ' hr1' c)
  have hK : ∀ c : Sb, ∑ c' : Sb, Real.exp (-(δ / 4) * dist (layerInitialCenter c.1) (layerInitialCenter c'.1)) ≤
      nb * (S.toContSeq).c1 (1 / 2) (δ / 2) := fun c =>
    le_of_eq_of_le (Finset.sum_congr rfl fun c' _ => by
      show Real.exp (-(δ / 4) * dB S _ _) = Real.exp (-(1 / 2 * (δ / 2)) * dB S _ _)
      ring_nf) (sum_bonds_le S Sb nb hnb (by norm_num) (half_pos hδ) hr1 c)
  have hK0 : 0 < (nb : ℝ) * (S.toContSeq).c1 (1 / 2) (δ / 2) :=
    mul_pos (by exact_mod_cast hnb1) (c1_pos S (by norm_num) (half_pos hδ))
  refine ⟨fun Sk hSk y θ hθ0 hθ => ?_, fun θ₀ hθ₀ hθ₀' T0 T1 ha hcoer hc Ssq E hE hsmall => ?_⟩
  · have hS' : ∀ c c' : Sb, ‖Sk c c'‖ ≤
        ε * Real.exp (-δ' * dist (layerInitialCenter c.1) (layerInitialCenter c'.1)) := by
      intro c c'
      rw [bpMetric_dist, neg_mul]
      exact hSk c c'
    have h := local_inverse_i (fun c : Sb => layerInitialCenter c.1) hε hK' Sk hS' y hθ0 hθ
    simp only [bpMetric_dist] at h
    exact h
  · have ha' : ∀ c c' : Sb, ‖T0 c c'‖ ≤
        κ * Real.exp (-δ * dist (layerInitialCenter c.1) (layerInitialCenter c'.1)) := by
      intro c c'
      rw [bpMetric_dist, neg_mul]
      exact ha c c'
    have hE' : ∀ c c' : Ssq, ‖E c c'‖ ≤
        ε * Real.exp (-δ' * dist (layerInitialCenter c.1.1) (layerInitialCenter c'.1.1)) := by
      intro c c'
      rw [bpMetric_dist, neg_mul]
      exact hE c c'
    have hc' : ∀ y : Bp S, ∀ θ, 0 ≤ θ → θ ≤ θ₀ →
        OpBound (conjKer θ (fun c : Sb => dist (layerInitialCenter c.1) y) T1) (γ / 8) := by
      intro y θ h0 h1
      simp only [bpMetric_dist]
      exact hc y θ h0 h1
    have hκ0 : 0 < κ := by linarith
    have h := local_inverse_ii (κ := κ) Ssq (fun c : Sb => layerInitialCenter c.1) hδ hκ0 hγ hθ₀ hθ₀' hK0 hε
      hK hK' hsmall T0 T1 ha' hcoer hc' E hE'
    refine ⟨h.1, fun c c' u w hu => ?_⟩
    have h2 := h.2 c c' u w hu
    rw [bpMetric_dist, neg_mul] at h2
    exact h2

end WalkFamilies
end CoreLean

end
