module

public import CoreLean.RelativeAverageGc
public import CoreLean.RelativeAverageAnalytic
public import CoreLean.CurrentExpansion

/-!
# The mean transport of a moved configuration

Core, `lem:moved-transports`(ii), (iii), in the form in which the proof of `lem:component-weight`(iv) uses it for the data of the configurations of the walks:
for a gauge field `V` with small plaquettes about a block and a form `A` with values in `𝔤^c`, `‖A‖ < c`, the mean transports of `e^{iA}V` in the block are
defined, lie in `G^c`, and differ from those of `V` by at most `C‖A‖`. The difference is estimated by the lemma of Schwarz on the line `z ↦ e^{izA}V`.
-/

@[expose] public section

open Matrix NormedSpace Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RelativeAverage

open LatticePaths LatticeKappa RegularAverages BlockPaths AverageHolo MeanTransports AxialReference
  AxialStraightLattice BoxGeometry StraightExtension

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- A mean transport of `e^{iA}V` is at most `4` where the mean is defined and `4h‖A‖ ≤ 1`. -/
theorem norm_trans_moveC_le {G : GaugeGroup N} {n : ℕ} [NeZero n] {V : Config N n} (hV : IsGField G V) {y : Site n} {h : ℕ}
    {A : Fin 4 → Site n → Mat} (hg : GoodAt (moveC V A) y h) (hA : 4 * (h : ℝ) * ‖A‖ ≤ 1) (x : Pts h) :
    ‖((trans (moveC V A) y h x : GLN) : Mat)‖ ≤ 4 := by
  have hn : 0 < nG h x := card_ords_pos _
  have hE : ∀ i, ‖expsG (moveC V A) y h x i‖ ≤ 1 / 1024 := fun i => (norm_le_pi_norm _ i).trans (hg.2 x).le
  have hm : ‖meanV (expsG (moveC V A) y h x)‖ ≤ 2 * (1 / 1024) := norm_meanV_le hn (fun i => (hE i).trans (by norm_num)) _ hE
  have he : ∀ X : Mat, ‖NormedSpace.exp X - 1‖ ≤ Real.exp ‖X‖ - 1 := fun X => BakerCampbellHausdorff.norm_exp_sub_one_le ℂ X
  have hone : ‖(1 : Mat)‖ ≤ 1 := opNorm_one_le
  obtain ⟨l, hl, hln, -, hd⟩ := hol_decomp hV A (stair y (offP h x) (ordG h x (firstG h x)) 0)
  have hsum : (l.map fun Y => ‖Complex.I • Y‖).sum ≤ 1 := by
    have h1 := List.sum_le_length_nsmul (l.map fun Y => ‖Complex.I • Y‖) ‖A‖ (fun t ht => by
      obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 ht
      rw [CoreLean.norm_I_smul]; exact hln Y hY)
    rw [List.length_map, nsmul_eq_mul] at h1
    have h2 : (l.length : ℝ) ≤ 4 * h := by rw [hl]; exact_mod_cast length_stairG h y x (firstG h x)
    exact (h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg A))).trans hA
  have hP : ‖((l.map fun Y => NormedSpace.exp (Complex.I • Y)).prod : Mat)‖ ≤ Real.exp 1 := by
    have h1 := norm_prod_exp_sub_one_le (l.map fun Y => Complex.I • Y)
    rw [List.map_map, List.map_map] at h1
    have h2 := Real.exp_le_exp.2 hsum
    have h3 := norm_add_le ((l.map fun Y => NormedSpace.exp (Complex.I • Y)).prod - 1 : Mat) 1
    rw [sub_add_cancel] at h3
    have h4 : ‖((l.map fun Y => NormedSpace.exp (Complex.I • Y)).prod - 1 : Mat)‖ ≤ Real.exp (l.map fun Y => ‖Complex.I • Y‖).sum - 1 := h1
    linarith only [h2, h3, h4, hone]
  have hhol : ‖((holG (moveC V A) y h x (firstG h x) : GLN) : Mat)‖ ≤ Real.exp 1 := by
    have h1 : ((holG (moveC V A) y h x (firstG h x) : GLN) : Mat) = (l.map fun Y => NormedSpace.exp (Complex.I • Y)).prod *
        (V.hol (stair y (offP h x) (ordG h x (firstG h x)) 0) : GLN) := by
      rw [holG, hd, Units.val_mul]
      congr 1
      exact (map_list_prod (Units.coeHom Mat) _).trans (by rw [List.map_map]; rfl)
    rw [h1]
    have h2 : ‖((V.hol (stair y (offP h x) (ordG h x (firstG h x)) 0) : GLN) : Mat)‖ ≤ 1 := by
      have h3 := opNorm_unitary_mul _ 1 1 (hol_unitary' V hV.gauge (stair y (offP h x) (ordG h x (firstG h x)) 0)) (Submonoid.one_mem _)
      rw [mul_one, mul_one] at h3
      exact h3.trans_le hone
    calc _ ≤ Real.exp 1 * 1 := (norm_mul_le _ _).trans (mul_le_mul hP h2 (norm_nonneg _) (Real.exp_pos _).le)
      _ = _ := mul_one _
  have hmean : ‖NormedSpace.exp (Complex.I • meanV (expsG (moveC V A) y h x))‖ ≤ Real.exp (1 / 512) := by
    have h1 := he (Complex.I • meanV (expsG (moveC V A) y h x))
    rw [CoreLean.norm_I_smul] at h1
    have h2 := Real.exp_le_exp.2 (hm.trans_eq (by norm_num : (2 : ℝ) * (1 / 1024) = 1 / 512))
    have h3 := norm_add_le (NormedSpace.exp (Complex.I • meanV (expsG (moveC V A) y h x)) - 1) 1
    rw [sub_add_cancel] at h3
    linarith only [h1, h2, h3, hone]
  unfold trans mean
  rw [Units.val_mul, expU_val]
  have h5 : Real.exp (1 / 512) ≤ 1.01 := by
    have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 512) (by norm_num) (by norm_num)
    exact this.trans (by norm_num)
  have h6 := Real.exp_one_lt_d9
  calc _ ≤ Real.exp (1 / 512) * Real.exp 1 := (norm_mul_le _ _).trans (mul_le_mul hmean hhol (norm_nonneg _) (Real.exp_pos _).le)
    _ ≤ 1.01 * 2.72 := mul_le_mul h5 (h6.le.trans (by norm_num)) (Real.exp_pos _).le (by norm_num)
    _ ≤ 4 := by norm_num

/-- **The mean transports of `e^{iA}V`** at the ends of a bond (see the module documentation). -/
theorem exists_trans_moveC (G : GaugeGroup N) (hG : IsClosed G.mats) (hGl : G.LieInput) (hcx : G.carrier ≤ G.complexified) (h : ℕ) (μ : Fin 4) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {n : ℕ} [NeZero n] (V : Config N n), IsGField G V → 4 * h + 4 ≤ n → ∀ y₀ : Site n,
      (∀ μ' ν' z, PlaqIn (boxR y₀ (loD h) (hiD h μ μ)) μ' ν' z → hs (((plaq V μ' ν' z : GLN) : Mat) - 1) ≤ c) →
      ∀ A : Fin 4 → Site n → Mat, (∀ ρ z, A ρ z ∈ G.lieC) → ‖A‖ < c → ∀ (b : Bool) (y : Site n), y = ofs y₀ (endW h μ b) →
        GoodAt (moveC V A) y h ∧ ∀ x, trans (moveC V A) y h x ∈ G.complexified ∧
          ‖((trans (moveC V A) y h x : GLN) : Mat) - (trans V y h x : GLN)‖ ≤ C * ‖A‖ := by
  obtain ⟨ci, hci, hpol⟩ := uniform_polydisc (N := N) h μ
  obtain ⟨r, cG, hr, hcG, hmem⟩ := trans_moveC_mem_Gc G hG hGl
  obtain ⟨cq, hcq, hquot⟩ := quotG_small (N := N) hr h μ
  have hK := four_le_redK N h
  have hh : (0 : ℝ) < 8 * h + 1 := by positivity
  set K := redK N h
  have hK0 : 0 < K := by linarith only [hK]
  set c : ℝ := min (min (ci / (2 * K)) (1 / (8 * K))) (min (min (cG / (8 * h + 1)) (1 / (8 * h + 1))) cq) with hc
  have hc0 : 0 < c := lt_min (lt_min (by positivity) (by positivity)) (lt_min (lt_min (by positivity) (by positivity)) hcq)
  have hc1 : c ≤ ci / (2 * K) := (min_le_left _ _).trans (min_le_left _ _)
  have hc2 : c ≤ 1 / (8 * K) := (min_le_left _ _).trans (min_le_right _ _)
  have hc3 : c ≤ cG / (8 * h + 1) := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hc4 : c ≤ 1 / (8 * h + 1) := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hc5 : c ≤ cq := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, 8 / c, hc0, by positivity, ?_⟩
  intro n _ V hV hn y₀ hP A hAl hA b y hy
  have hn2 : 4 * h + 2 ≤ n := by omega
  have hgood : ∀ B : Fin 4 → Site n → Mat, ‖B‖ ≤ c → GoodAt (moveC V B) y h := fun B hB => by
    obtain ⟨X, hX, -, hag⟩ := reduce_small hV.gauge hn y₀ μ hc0.le (norm_nonneg B) le_rfl hB hc2 hP B
      (fun ρ z _ => (norm_le_pi_norm (B ρ) z).trans (norm_le_pi_norm B ρ))
    have h1 : ‖X‖ < ci := by
      have h2 := mul_le_mul_of_nonneg_left hc1 hK0.le
      have h3 : K * (ci / (2 * K)) = ci / 2 := by field_simp
      linarith only [hX, h2, h3, hci]
    have hcd := hpol y₀ X 0 h1 (by rw [norm_zero]; exact hci)
    have h2 : GoodAt (UX (N := N) X) y h ∧ ∀ ρ z, Bm y h z → Bm y h (z + unit n ρ) → BoxBond y₀ h μ ρ z := by
      cases b with
      | false =>
        obtain rfl : y = y₀ := hy.trans (ofs_zero y₀)
        exact ⟨hcd.g0, fun ρ z h3 h4 => ⟨Or.inl h3, Or.inl h4⟩⟩
      | true =>
        obtain rfl : y = cPlus y₀ μ h := hy
        exact ⟨hcd.g1, fun ρ z h3 h4 => ⟨Or.inr (bp_of_bm_plus hn2 h3), Or.inr (bp_of_bm_plus hn2 h4)⟩⟩
    exact (goodAt_gauge (u := uG V y₀ h) fun z => hol_unitary' V hV.gauge _).1 ((goodAt_local hn2 fun ρ z h3 h4 => hag ρ z (h2.2 ρ z h3 h4)).2 h2.1)
  have h4c : ∀ B : Fin 4 → Site n → Mat, ‖B‖ ≤ c → 4 * (h : ℝ) * ‖B‖ ≤ 1 := fun B hB => by
    have h1 := (le_div_iff₀ hh).1 (hB.trans hc4)
    have h2 := norm_nonneg B
    have h3 : 0 ≤ ‖B‖ * h := by positivity
    linarith only [h1, h2, h3]
  refine ⟨hgood A hA.le, fun x => ⟨?_, ?_⟩⟩
  · refine hmem V hV y h x A hAl ?_ (fun i => ?_) hcx
    · have h1 := (le_div_iff₀ hh).1 (hA.le.trans hc3)
      have h2 := norm_nonneg A
      linarith only [h1, h2]
    · have h1 := hquot V hV.gauge hn y₀ cq hcq.le le_rfl (fun μ' ν' z hz => (hP μ' ν' z hz).trans hc5) b x i
      rwa [← hy] at h1
  · rcases eq_or_ne A 0 with rfl | hA0
    · rw [moveC_zero, sub_self, norm_zero, norm_zero, mul_zero]
    have hAp : 0 < ‖A‖ := norm_pos_iff.2 hA0
    have hz : ∀ z ∈ ball (0 : ℂ) (c / ‖A‖), ‖z • A‖ ≤ c := fun z hz => by
      rw [norm_smul]
      exact ((lt_div_iff₀ hAp).1 (mem_ball_zero_iff.1 hz)).le
    set f : ℂ → Mat := fun z => ((trans (moveC V (z • A)) y h x : GLN) : Mat) with hf
    have hfd : DifferentiableOn ℂ f (ball 0 (c / ‖A‖)) := fun z hzb =>
      (AnalyticAt.comp_of_eq (trans_moveC_analyticAt (hgood _ (hz z hzb)) x) ((analyticAt_id (𝕜 := ℂ) (z := z)).smul analyticAt_const) rfl).differentiableAt.differentiableWithinAt
    have hfb : ∀ z ∈ ball (0 : ℂ) (c / ‖A‖), ‖f z‖ ≤ 4 := fun z hzb => norm_trans_moveC_le hV (hgood _ (hz z hzb)) (h4c _ (hz z hzb)) x
    have h0b : (0 : ℂ) ∈ ball (0 : ℂ) (c / ‖A‖) := mem_ball_self (by positivity)
    have h1b : (1 : ℂ) ∈ ball (0 : ℂ) (c / ‖A‖) := by rw [mem_ball_zero_iff, norm_one, lt_div_iff₀ hAp, one_mul]; exact hA
    have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball hfd (R₂ := 8) (fun z hzb => by
      rw [mem_closedBall, dist_eq_norm]
      linarith only [norm_sub_le (f z) (f 0), hfb z hzb, hfb 0 h0b]) h1b
    rw [dist_eq_norm, dist_zero_right, norm_one, mul_one] at h1
    have h2 : f 1 = ((trans (moveC V A) y h x : GLN) : Mat) := by simp only [hf, one_smul]
    have h3 : f 0 = ((trans V y h x : GLN) : Mat) := by simp only [hf, zero_smul, moveC_zero]
    rw [h2, h3] at h1
    refine h1.trans_eq ?_
    field_simp

end RelativeAverage
end CoreLean

end
