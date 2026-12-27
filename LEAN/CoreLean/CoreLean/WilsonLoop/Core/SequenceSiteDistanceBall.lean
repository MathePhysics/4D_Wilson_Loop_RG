module

public import CoreLean.WilsonLoop.Core.SequenceSiteDistance
public import CoreLean.WilsonLoop.Core.WeightedDistancePaths

/-!
# The weighted distance out of a ball which misses the higher domains

The weight of a path of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:distance`,
`eq:weighted-length`) is `a_j⁻¹` in the layer `j`, so it is at least `a_m⁻¹` off `Ω_{m+1}`.  Hence
a path which leaves a ball of the radius `r` which does not meet `Ω_{m+1}` has a weighted length of
at least `r / a_m`.  This is the bound of the proof of `lem:last-tests-supports`(iii), where the
domains of the higher scales are not empty, but far from one of the two points
(`DomainSeq.dinf_div_pow_le_siteDist` is the case of empty domains).

## Main statements

* `CoreLean.ofReal_div_le_wdist_of_ball`: the bound on the torus.
* `CoreLean.WilsonLoop.DomainSeq.div_pow_le_siteDist_of_ball`: the bound for two fine sites.

## References

* Core, `def:distance`, `eq:weighted-length`, `lem:last-tests-supports`(iii).
-/

@[expose] public section

open MeasureTheory Set

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

/-- **The weighted length out of a ball** (Core, `eq:weighted-length`, the proof of
`lem:last-tests-supports`(iii)): if the open ball of the radius `r` about `z` does not meet
`Ω_{m+1}` and `z'` lies outside it, then `r / a_m ≤ d(z, z')`: up to the first time at which it is
at the distance `r` from `z`, a path from `z` has a weight of at least `a_m⁻¹`. -/
theorem ofReal_div_le_wdist_of_ball {p : ℝ} (D : DomainData p) {m : ℕ} {z z' : Tor p} {r : ℝ}
    (hball : ∀ w, dist w z < r → w ∉ D.Ω (m + 1)) (hr : r ≤ dist z' z) :
    ENNReal.ofReal (r / D.a m) ≤ wdist D z z' := by
  refine le_iInf fun P ↦ ?_
  have ha := D.a_pos' m
  have hgc : Continuous fun t ↦ projT p (P.γ t) := continuous_projT.comp P.lip.continuous
  -- the first time `t` at which the path is outside of the ball
  obtain ⟨t, ht, hmin⟩ := (isCompact_Icc.inter_right (isClosed_le continuous_const
    (hgc.dist continuous_const))).exists_isLeast
      (s := Icc 0 P.T ∩ {t | r ≤ dist (projT p (P.γ t)) z})
    ⟨P.T, ⟨P.T_nonneg, le_rfl⟩, by rw [mem_ofPred_eq, P.stop]; exact hr⟩
  have hbefore : ∀ u ∈ Ioo 0 t, (D.a m)⁻¹ ≤ D.weight (projT p (P.γ u)) := fun u hu ↦ by
    have hu' : projT p (P.γ u) ∉ D.Ω (m + 1) := hball _ (by
      by_contra h
      exact absurd (hmin ⟨⟨hu.1.le, hu.2.le.trans ht.1.2⟩, not_lt.1 h⟩) (not_le.2 hu.2))
    have hs : D.scale (projT p (P.γ u)) ≤ m := by
      by_contra h
      exact hu' (D.Ω_anti (Nat.succ_le_of_lt (not_le.1 h)) (D.mem_scale _).1)
    exact inv_anti₀ (D.a_pos' _) (D.a_mono _ _ hs)
  have hlen := WilsonLoop.ofReal_mul_sum_abs_sub_le_wlen D P.lip ht.1.1 (inv_nonneg.2 ha.le) hbefore
  have hdist : r ≤ ∑ ν, |P.γ t ν - P.γ 0 ν| := by
    have h : r ≤ dist (projT p (P.γ t)) (projT p (P.γ 0)) := P.start.symm ▸ ht.2
    refine h.trans ((dist_pi_le_iff (Finset.sum_nonneg fun ν _ ↦ abs_nonneg _)).2 fun ν ↦ ?_)
    rw [dist_eq_norm]
    exact (norm_coe_sub_le _ _).trans (Finset.single_le_sum
      (f := fun ν ↦ |P.γ t ν - P.γ 0 ν|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ν))
  refine (ENNReal.ofReal_le_ofReal ?_).trans (hlen.trans
    (lintegral_mono_set (Icc_subset_Icc le_rfl ht.1.2)))
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hdist (inv_nonneg.2 ha.le)

namespace WilsonLoop.DomainSeq

open Lattices

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)

/-- **The weighted distance out of a ball which misses the higher domains** (Core, the proof of
`lem:last-tests-supports`(iii)): if the sites within the distance `r` of `y` do not lie in
`Ω_{m+1}`, and `x` has at least the distance `r` from `y`, then `r / L^m ≤ d(x, y)`, in the units of
the fine lattice. -/
theorem div_pow_le_siteDist_of_ball {m r : ℕ} {x y : Site S.size}
    (hball : ∀ w, Blocks.dinf y w ≤ r → w ∉ D.Ω (m + 1)) (hr : r ≤ Blocks.dinf x y) :
    (r : ℝ) / (S.L : ℝ) ^ m ≤ D.siteDist x y := by
  have he₀ : 0 < eta S.L S.k := eta_pos S.L_pos
  rw [D.siteDist_comm]
  have h := ofReal_div_le_wdist_of_ball D.toSeqDom.toContSeq.D (m := m) (z := S.emb y)
    (z' := S.emb x) (r := r * eta S.L S.k) (fun w hw hwΩ ↦ by
      rw [D.toSeqDom.D_Ω, toSeqDom_Ω] at hwΩ
      obtain ⟨v, hv, hwv⟩ := Scales.mem_toTorus.1 hwΩ
      exact hball v (Scales.dinf_le_of_dist_le hwv ((dist_comm _ _).trans_le hw.le)) hv)
    ((mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hr) he₀.le).trans
      ((Scales.norm_emb_sub x y).symm.le.trans (dist_eq_norm _ _).ge))
  have h' := (ENNReal.ofReal_le_iff_le_toReal (wdist_ne_top _ _ _)).1 h
  have ea : D.toSeqDom.toContSeq.D.a m = (S.L : ℝ) ^ m * eta S.L S.k := D.toSeqDom.D_a m
  rw [ea, mul_div_mul_right _ _ he₀.ne'] at h'
  rwa [siteDist, SeqDom.dF, ef_cast_eq_emb, ef_cast_eq_emb]

end WilsonLoop.DomainSeq

end CoreLean

end
