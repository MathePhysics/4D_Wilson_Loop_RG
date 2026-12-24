module

public import CoreLean.SF1
public import CoreLean.SFIMSBounds

@[expose] public section

/-!
# The weighted distance from a deep point to the lower layers

`lem:boundary-geometry`(iii) (Core, `BALABAN_CORE.tex`): if the ball of radius `r` about a point `z` lies in `Ω_n`, the last
domain of the sequence, and `y` has a distance of at least `r` from `z` and lies in the layer `j`, then a path from `z` to
`y` has a weighted length of at least `r/a_n` before it leaves the ball, and it then crosses the layers `n - 1, …, j + 1`.

* `wdist_ge_ball_add_layers`: the bound for a sequence of domains of the torus.
* `Lattices.SeqDom.dF_ge_ball_add_layers`: the bound on the fine lattice.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

variable {p : ℝ}

/-- **The distance out of a ball in `Ω_n` and through the layers**: `r/a_n + RM (n - j - 1) ≤ d(y, z)`. -/
theorem wdist_ge_ball_add_layers (D : DomainData p) {R M : ℝ}
    (hsep : ∀ i, 1 ≤ i → i < D.k → ∀ x ∉ D.Ω i, ∀ y ∈ D.Ω (i + 1), R * M * D.a i ≤ dist x y) {n j : ℕ}
    (hn : ∀ z, D.scale z ≤ n) (hnk : n ≤ D.k) {y z : Tor p} (hy : y ∉ D.Ω (j + 1)) {r : ℝ} (hr : 0 ≤ r)
    (hball : ∀ w, dist w z < r → w ∈ D.Ω n) (hz : z ∈ D.Ω n) (hyz : r ≤ dist y z) (hjn : j < n)
    (hRM : 0 ≤ R * M) : ENNReal.ofReal (r / D.a n + R * M * ((n : ℝ) - j - 1)) ≤ wdist D y z := by
  refine le_iInf fun P => ?_
  set g : ℝ → Tor p := fun t => projT p (P.γ t) with hg
  have hgc : Continuous g := continuous_projT.comp P.lip.continuous
  have hgT : g P.T = z := P.stop
  have hg0 : g 0 = y := P.start
  -- the last time outside of the ball
  set A := Icc 0 P.T ∩ {t | r ≤ dist (g t) z} with hA
  have hAc : IsClosed A := isClosed_Icc.inter (isClosed_le continuous_const (hgc.dist continuous_const))
  have hAn : A.Nonempty := ⟨0, ⟨le_rfl, P.T_nonneg⟩, by show r ≤ dist (g 0) z; rw [hg0]; exact hyz⟩
  have hAb : BddAbove A := ⟨P.T, fun t ht => ht.1.2⟩
  set t1 := sSup A with ht1
  have h1 : t1 ∈ A := hAc.csSup_mem hAn hAb
  have hafter : ∀ t, t1 < t → t ≤ P.T → g t ∈ D.Ω n := fun t h2 h3 => hball _ (by
    by_contra hc
    exact absurd (le_csSup hAb ⟨⟨h1.1.1.trans h2.le, h3⟩, not_lt.1 hc⟩) (not_le.2 h2))
  have hg1 : g t1 ∈ D.Ω n := by
    rcases h1.1.2.eq_or_lt with h2 | h2
    · rw [h2, hgT]; exact hz
    · refine (D.Ω_closed n).mem_of_tendsto (hgc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
        Filter.Tendsto g (nhdsWithin t1 (Ioi t1)) (nhds (g t1))) ?_
      filter_upwards [Ioo_mem_nhdsGT h2] with t ht
      exact hafter t ht.1 ht.2.le
  -- the first part of the path
  have h3 := wlen_ge_layers D hsep hjn hnk hy hg1 (P.restr t1 h1.1.1)
  have h4 : wlen D (P.restr t1 h1.1.1).γ 0 (P.restr t1 h1.1.1).T = ∫⁻ t in Icc 0 t1, wIntegrand D P.γ t := rfl
  rw [h4] at h3
  -- the second part
  have ha := D.a_pos' n
  have h5 : ENNReal.ofReal (r / D.a n) ≤ ∫⁻ t in Ioo t1 P.T, wIntegrand D P.γ t := by
    have h6 := ofReal_sum_abs_sub_le P.lip h1.1.2
    have h7 : dist (g t1) z ≤ ∑ ν, |P.γ P.T ν - P.γ t1 ν| := by
      refine (congrArg (dist (g t1)) hgT).symm.trans_le ?_
      refine (dist_pi_le_iff (Finset.sum_nonneg fun ν _ => abs_nonneg _)).2 fun ν => ?_
      rw [dist_eq_norm]
      refine (norm_coe_sub_le _ _).trans ?_
      rw [abs_sub_comm]
      exact Finset.single_le_sum (f := fun ν => |P.γ P.T ν - P.γ t1 ν|) (fun _ _ => abs_nonneg _) (Finset.mem_univ ν)
    calc ENNReal.ofReal (r / D.a n) = ENNReal.ofReal (D.a n)⁻¹ * ENNReal.ofReal r := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 ha.le), div_eq_inv_mul]
      _ ≤ ENNReal.ofReal (D.a n)⁻¹ * ∫⁻ t in Icc t1 P.T, ∑ ν, ‖deriv (fun s => P.γ s ν) t‖ₑ :=
          mul_le_mul' le_rfl ((ENNReal.ofReal_le_ofReal ((show r ≤ dist (g t1) z from h1.2).trans h7)).trans h6)
      _ = ∫⁻ t in Icc t1 P.T, ENNReal.ofReal (D.a n)⁻¹ * ∑ ν, ‖deriv (fun s => P.γ s ν) t‖ₑ :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ t in Icc t1 P.T, wIntegrand D P.γ t := lintegral_mono fun t => by
          unfold wIntegrand DomainData.weight
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (inv_anti₀ (D.a_pos' _) (D.a_mono _ _ (hn _)))) le_rfl
      _ = _ := by rw [restrict_Ioo_eq_restrict_Icc]
  have hdisj : Disjoint (Icc 0 t1) (Ioo t1 P.T) := Set.disjoint_left.2 fun t h6 h7 => absurd h7.1 (not_lt.2 h6.2)
  have hnn : 0 ≤ R * M * ((n : ℝ) - j - 1) := mul_nonneg hRM (by
    have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hjn
    linarith only [this])
  rw [add_comm, ENNReal.ofReal_add hnn (div_nonneg hr ha.le)]
  refine (add_le_add h3 h5).trans ?_
  rw [← lintegral_union measurableSet_Ioo hdisj]
  exact lintegral_mono_set (union_subset (Icc_subset_Icc le_rfl h1.1.2) (Ioo_subset_Icc_self.trans
    (Icc_subset_Icc h1.1.1 le_rfl)))

namespace Lattices.SeqDom

variable (S : SeqDom)

/-- **`lem:boundary-geometry`(iii)** on the fine lattice, for a sequence with `Ω_{n+1} = ∅`: if the ball of the radius
`r a₀` about `z` lies in `Ω_n` and `r ≤ |y - z|_∞`, then
`r/L^n + RM max{0, n - j(y) - 1} ≤ d(y, z)`. -/
theorem dF_ge_ball_add_layers {n : ℕ} (hn : S.Ω (n + 1) = ∅) (hnk : n ≤ S.k) {y z : Site (SequenceAverages.N0 S)} {r : ℕ}
    (hball : ∀ w, dist w (S.ef z) < r * eta S.L S.k → w ∈ S.Ω n) (hz : S.ef z ∈ S.Ω n) (hyz : r ≤ Blocks.dinf y z) :
    (r : ℝ) / (S.L : ℝ) ^ n + ((S.R * S.L ^ S.mM : ℕ) : ℝ) * ((n - S.toDomSeq.sc y - 1 : ℕ) : ℝ) ≤ S.dF y z := by
  have hscale : ∀ w, (S.toContSeq).D.scale w ≤ n := fun w => by
    by_contra h
    have h1 := ((S.toContSeq).D.mem_scale w).1
    have h2 := (S.toContSeq).D.Ω_anti (show n + 1 ≤ (S.toContSeq).D.scale w by omega) h1
    rw [D_Ω, hn] at h2
    exact h2
  have he : 0 < eta S.L S.k := eta_pos S.Lpos
  have hdd : dist (S.ef y) (S.ef z) = Blocks.dinf y z * eta S.L S.k := by
    rw [dist_eq_norm]; exact norm_emb_sub S.Lpos (SequenceAverages.N0_eq S) y z
  by_cases hj : S.toDomSeq.sc y < n
  · have h1 := wdist_ge_ball_add_layers (S.toContSeq).D (R := ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (M := 1) (S.toContSeq).sep
      hscale hnk (y := S.ef y) (z := S.ef z) (j := S.toDomSeq.sc y) (r := r * eta S.L S.k)
      (by rw [D_Ω]; exact S.toDomSeq.not_mem_sc_succ y) (by positivity) (fun w hw => by rw [D_Ω]; exact hball w hw)
      (by rw [D_Ω]; exact hz) (by rw [hdd]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hyz) he.le) hj (by positivity)
    have h2 := (ENNReal.ofReal_le_iff_le_toReal (wdist_ne_top _ _ _)).1 h1
    refine le_trans (le_of_eq ?_) h2
    have e1 : (S.toContSeq).D.a n = (S.L : ℝ) ^ n * eta S.L S.k := D_a S n
    have e2 : ((n - S.toDomSeq.sc y - 1 : ℕ) : ℝ) = (n : ℝ) - S.toDomSeq.sc y - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hj.le]; norm_num
    rw [e1, e2, mul_div_mul_right _ _ he.ne', mul_one]
  · have e2 : n - S.toDomSeq.sc y - 1 = 0 := by omega
    rw [e2, Nat.cast_zero, mul_zero, add_zero]
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hyz) (by positivity)).trans (S.dF_ge_dinf hn y z)

end Lattices.SeqDom

end CoreLean

end
