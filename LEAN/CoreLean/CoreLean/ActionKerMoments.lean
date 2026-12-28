module

public import CoreLean.WilsonLoop.Lattice.GaugeTransform
public import CoreLean.CoverConstants
public import CoreLean.ActionKerK
public import CoreLean.CoverMomentsGen
public import CoreLean.ActionMomentsLine

@[expose] public section

/-! # The moments of the kernel of the minimal form

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:action-coefficient`(iii), "The kernel in infinite volume" and "The
moments in infinite volume", without the infinite sums over `ℤ⁴`: the moments of the kernels of the tori of the sides
`K_m = n^mK₀` (`Kc`), each the periodisation of the next (`kerK_periodic`), form Cauchy sequences when the kernels
decay uniformly (`moment_cover_gen`), with the tails `≲ e^{−δK_m/4}` (`seq_limit_tail`).
* `Kc`, `red_eq`, `seq_limit_tail`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open TorusFourier MomentumSymbols

/-- **A sequence with summable differences `≲ e^{−δK_m/4}`, `K_{m+1} ⩾ K_m + 2`, converges, with the tails.** -/
lemma seq_limit_tail {f : ℕ → ℂ} {B δ : ℝ} {Kc : ℕ → ℕ} (hδ : 0 < δ) (hB : 0 ≤ B) (hK : ∀ m, Kc m + 2 ≤ Kc (m + 1))
    (hf : ∀ m, ‖f (m + 1) - f m‖ ≤ B * Real.exp (-(δ * Kc m / 4))) :
    ∃ a : ℂ, Tendsto f atTop (𝓝 a) ∧
      ∀ m, ‖f m - a‖ ≤ B * Real.exp (-(δ * Kc m / 4)) / (1 - Real.exp (-(δ / 2))) := by
  set ρ := Real.exp (-(δ / 2)) with hρ
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set d : ℕ → ℝ := fun m => B * Real.exp (-(δ * Kc m / 4)) with hd
  have hd0 : ∀ m, 0 ≤ d m := fun m => mul_nonneg hB (Real.exp_pos _).le
  -- `K_{m+i} ⩾ K_m + 2i`
  have hKi : ∀ m i, (Kc m : ℝ) + 2 * i ≤ Kc (m + i) := fun m i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have := hK (m + i)
      have h' : ((Kc (m + i) : ℕ) : ℝ) + 2 ≤ ((Kc (m + i + 1) : ℕ) : ℝ) := by exact_mod_cast this
      rw [← add_assoc]; push_cast; linarith only [ih, h']
  have hdi : ∀ m i, d (m + i) ≤ d m * ρ ^ i := fun m i => by
    simp only [hd, hρ, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB
    have := hKi m i
    nlinarith only [this, hδ]
  have hsum : Summable d := by
    refine Summable.of_nonneg_of_le hd0 (fun i => ?_) ((summable_geometric_of_lt_one hρ0 hρ1).mul_left (d 0))
    simpa using hdi 0 i
  have hdist : ∀ m, dist (f m) (f m.succ) ≤ d m := fun m => by
    rw [dist_comm, dist_eq_norm]; exact hf m
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable d hdist hsum)
  refine ⟨a, ha, fun m => ?_⟩
  have h := dist_le_tsum_of_dist_le_of_tendsto d hdist hsum ha m
  rw [dist_eq_norm] at h
  refine h.trans ?_
  calc ∑' i, d (m + i) ≤ ∑' i, d m * ρ ^ i :=
        Summable.tsum_le_tsum (fun i => hdi m i) (hsum.comp_injective (add_right_injective m))
          ((summable_geometric_of_lt_one hρ0 hρ1).mul_left _)
    _ = d m / (1 - ρ) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]

/-- The sides `K_m = n^mK₀` of the chain of tori, `n = 2r_L + 1`. -/
def Kc (rL K₀ : ℕ) : ℕ → ℕ
  | 0 => K₀
  | m + 1 => MomentumTorus.NN rL (Kc rL K₀ m)

instance Kc_neZero (rL K₀ : ℕ) [NeZero K₀] (m : ℕ) : NeZero (Kc rL K₀ m) := by
  induction m with
  | zero => exact ‹NeZero K₀›
  | succ m ih => exact ⟨by unfold Kc MomentumTorus.NN; exact Nat.mul_ne_zero (by omega) (NeZero.ne _)⟩

lemma Kc_succ_ge (rL K₀ : ℕ) [NeZero K₀] (hrL : 1 ≤ rL) (m : ℕ) : Kc rL K₀ m + 2 ≤ Kc rL K₀ (m + 1) := by
  show Kc rL K₀ m + 2 ≤ (2 * rL + 1) * Kc rL K₀ m
  have := Nat.pos_of_ne_zero (NeZero.ne (Kc rL K₀ m))
  nlinarith

lemma Kc_dvd (rL K₀ : ℕ) (m : ℕ) : Kc rL K₀ m ∣ Kc rL K₀ (m + 1) :=
  ⟨2 * rL + 1, by show (2 * rL + 1) * Kc rL K₀ m = _; ring⟩

/-- The reduction of `MomentumTorus` is the period reduction. -/
lemma red_eq (r K : ℕ) [NeZero K] (z : TorusFourier.Tor (MomentumTorus.NN r K)) :
    MomentumTorus.red r K z = RetainedVariational.criticalRegularPeriodReduction (n := K) (n' := MomentumTorus.NN r K)
      ⟨2 * r + 1, by unfold MomentumTorus.NN; ring⟩ z := by
  funext i
  simp only [MomentumTorus.red, RetainedVariational.criticalRegularPeriodReduction, ZMod.castHom_apply]
  rw [ZMod.cast_eq_val]

/-- The constant of `moment_cover_gen`. -/
def momB (C δ : ℝ) : ℝ := 4 * C * (1 + (8 / δ) ^ 2 * Real.exp (-2)) * (2 / (1 - Real.exp (-(δ / 4 / 4)))) ^ 4

/-- **The moments of the kernels along the chain converge**, with the tails `≲ e^{−δK_m/4}`. -/
lemma kerK_moment_limit (r rL K₀ : ℕ) [NeZero K₀] (hrL : 1 ≤ rL) (μ ν : Fin 4) {C δ : ℝ} (hδ : 0 < δ)
    (hdec : ∀ m (x : TorusFourier.Tor (Kc rL K₀ m)), |kerK r (Kc rL K₀ m) μ ν x| ≤ C * Real.exp (-(δ * Blocks.dinf 0 x)))
    (g : (Fin 4 → ℤ) → ℂ) (hg : ∀ (z : Fin 4 → ℤ) (D : ℝ), (∀ σ, |(z σ : ℝ)| ≤ D) → ‖g z‖ ≤ (1 + D) ^ 2) :
    ∃ a : ℂ, Tendsto (fun m => ∑ x : TorusFourier.Tor (Kc rL K₀ m), (kerK r (Kc rL K₀ m) μ ν x : ℂ) *
        g (Polarisation.nc x)) atTop (𝓝 a) ∧
      ∀ m, ‖∑ x : TorusFourier.Tor (Kc rL K₀ m), (kerK r (Kc rL K₀ m) μ ν x : ℂ) * g (Polarisation.nc x) - a‖ ≤
        momB C δ * Real.exp (-(δ * Kc rL K₀ m / 4)) / (1 - Real.exp (-(δ / 2))) := by
  have hC : 0 ≤ C := by
    have h := (abs_nonneg _).trans (hdec 0 0)
    exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)
  have hB : 0 ≤ momB C δ := by unfold momB; have := Real.exp_lt_one_iff.2 (show -(δ / 4 / 4) < 0 by linarith)
                               have : 0 ≤ 1 - Real.exp (-(δ / 4 / 4)) := by linarith
                               positivity
  refine seq_limit_tail hδ hB (Kc_succ_ge rL K₀ hrL) fun m => ?_
  have h := Cover.moment_cover_gen (Kc_dvd rL K₀ m) (fun x => (kerK r (Kc rL K₀ m) μ ν x : ℂ))
    (fun x => (kerK r (Kc rL K₀ (m + 1)) μ ν x : ℂ)) (fun x => ?_) (C := C) hδ (fun y' => ?_) g hg
  · rw [norm_sub_rev]; exact h
  · have hp := kerK_periodic rL (Kc rL K₀ m) r μ ν x
    rw [show (kerK r (Kc rL K₀ m) μ ν x : ℂ) = _ from congrArg (fun t : ℝ => (t : ℂ)) hp]
    push_cast
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : RetainedVariational.criticalRegularPeriodReduction (Kc_dvd rL K₀ m) z = x
    · have h' : MomentumTorus.red rL (Kc rL K₀ m) z = x := by rw [red_eq]; exact h
      simp only [h', h, ↓reduceIte]; rfl
    · have h' : ¬ MomentumTorus.red rL (Kc rL K₀ m) z = x := by rw [red_eq]; exact h
      simp only [h', h, ↓reduceIte]
  · rw [Complex.norm_real, Real.norm_eq_abs]; exact hdec (m + 1) y'

/-- The momentum `v ∈ ℤ⁴` on the torus of the side `K`. -/
def momV {K : ℕ} (v : Fin 4 → ℤ) : TorusFourier.Tor K := fun i => (v i : ZMod K)

lemma rep_momV {K : ℕ} [NeZero K] (v : Fin 4 → ℤ) (hv : ∀ i, 2 * |v i| < K) (i : Fin 4) :
    MomentumTorus.rep K (momV v) i = v i := by
  unfold MomentumTorus.rep momV
  rw [ZMod.valMinAbs_spec]
  have h := hv i
  have h1 := neg_abs_le (v i)
  have h2 := le_abs_self (v i)
  refine ⟨rfl, ?_, ?_⟩ <;> linarith

lemma pk_momV {K : ℕ} [NeZero K] (v : Fin 4 → ℤ) (hv : ∀ i, 2 * |v i| < K) :
    MomentumTorus.pk K (momV v) = (2 * Real.pi / K) • (fun i => (v i : ℝ)) := by
  funext i
  simp only [MomentumTorus.pk, rep_momV v hv i, Pi.smul_apply, smul_eq_mul]
  ring

lemma momV_neg {K : ℕ} (v : Fin 4 → ℤ) : -(momV (K := K) v) = momV (-v) := by
  funext i; simp [momV]

/-- **`χ_{−v}(x) = e^{−i(2π/K)v·x}`** with the centred coordinates of `x`. -/
lemma ch_neg_momV {K : ℕ} [NeZero K] (v : Fin 4 → ℤ) (x : TorusFourier.Tor K) :
    ch (-momV v) x = Complex.exp (-(Complex.I * (((2 * Real.pi / K) * ∑ i, (v i : ℝ) * (Polarisation.nc x i : ℝ) : ℝ) : ℂ))) := by
  have hx : ∀ i, x i = ((Polarisation.nc x i : ℤ) : ZMod K) := fun i =>
    (congrFun (Polarisation.nc_cast x) i).symm
  unfold ch
  have e1 : ∀ i, (-momV v) i * x i = ((-(v i * Polarisation.nc x i) : ℤ) : ZMod K) := fun i => by
    rw [hx i]; simp only [momV, Pi.neg_apply]; push_cast; ring
  simp only [e1, ZMod.stdAddChar_coe]
  rw [← Complex.exp_sum]
  congr 1
  rw [Finset.mul_sum]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hK : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
  field_simp

lemma momV_ne_zero {K : ℕ} [NeZero K] {v : Fin 4 → ℤ} (hv : ∀ i, 2 * |v i| < K) (hv0 : v ≠ 0) :
    momV (K := K) v ≠ 0 := by
  intro h
  apply hv0
  funext i
  have h1 := rep_momV v hv i
  rw [h, show (0 : TorusFourier.Tor K) = momV 0 from by funext; simp [momV],
    rep_momV 0 (fun _ => by simp; exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K))] at h1
  simpa using h1.symm

/-- **The transform of the kernel at the momentum `2πv/K`** as a sum against `e^{−i(2π/K)v·x}`. -/
lemma kerK_line (r K : ℕ) [NeZero K] (μ ν : Fin 4) {v : Fin 4 → ℤ} (hv : ∀ i, 2 * |v i| < K) (hv0 : v ≠ 0) :
    ∑ x : TorusFourier.Tor K, (kerK r K μ ν x : ℂ) * Complex.exp (-(Complex.I *
      (((2 * Real.pi / K) * ∑ i, (v i : ℝ) * (Polarisation.nc x i : ℝ) : ℝ) : ℂ))) =
      (1 / 2 : ℂ) * (actSym r μ ν ((2 * Real.pi / K) • (fun i => ((-v) i : ℝ))) +
        starRingEnd ℂ (actSym r μ ν ((2 * Real.pi / K) • (fun i => (v i : ℝ))))) := by
  have hv' : ∀ i, 2 * |(-v) i| < K := fun i => by simpa using hv i
  have h := hat_kerK r K μ ν (momV v)
  simp only [momV_ne_zero hv hv0, ↓reduceIte] at h
  rw [momV_neg, pk_momV _ hv', pk_momV _ hv] at h
  rw [← h]
  unfold hat
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ch_neg_momV, mul_comm]

/-- **The third moments are bounded uniformly.** -/
lemma kerK_cubic {K : ℕ} [NeZero K] (r : ℕ) (μ ν : Fin 4) {C δ : ℝ} (hδ : 0 < δ)
    (hdec : ∀ x : TorusFourier.Tor K, |kerK r K μ ν x| ≤ C * Real.exp (-(δ * Blocks.dinf 0 x)))
    {v : Fin 4 → ℤ} (hv1 : ∀ i, |v i| ≤ 1) :
    ∑ x : TorusFourier.Tor K, ‖(kerK r K μ ν x : ℂ)‖ * |∑ i, (v i : ℝ) * (Polarisation.nc x i : ℝ)| ^ 3 ≤
      64 * C * (6 / δ) ^ 3 * (2 / (1 - Real.exp (-(δ / 2 / 4)))) ^ 4 := by
  have hC : 0 ≤ C := by
    have h := (abs_nonneg _).trans (hdec 0)
    exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)
  have hw : ∀ x : TorusFourier.Tor K, |∑ i, (v i : ℝ) * (Polarisation.nc x i : ℝ)| ≤ 4 * (Blocks.dinf 0 x : ℝ) :=
    fun x => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i, |(v i : ℝ) * (Polarisation.nc x i : ℝ)| ≤ ∑ _i : Fin 4, (Blocks.dinf 0 x : ℝ) :=
            Finset.sum_le_sum fun i _ => by
              rw [abs_mul]
              have h1 : |(v i : ℝ)| ≤ 1 := by exact_mod_cast hv1 i
              have h2 := Cover.abs_nc_le_dinf x i
              calc |(v i : ℝ)| * |(Polarisation.nc x i : ℝ)| ≤ 1 * (Blocks.dinf 0 x : ℝ) :=
                    mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
                _ = _ := one_mul _
        _ = 4 * (Blocks.dinf 0 x : ℝ) := by simp
  have hterm : ∀ x : TorusFourier.Tor K, ‖(kerK r K μ ν x : ℂ)‖ * |∑ i, (v i : ℝ) * (Polarisation.nc x i : ℝ)| ^ 3 ≤
      64 * C * (6 / δ) ^ 3 * Real.exp (-(δ / 2 * Blocks.dinf 0 x)) := fun x => by
    set d := (Blocks.dinf 0 x : ℝ)
    have hd0 : 0 ≤ d := Nat.cast_nonneg _
    have hp := Cover.pow_mul_exp_neg_le 3 (by norm_num) (half_pos hδ) hd0
    have hw3 : |∑ i, (v i : ℝ) * (Polarisation.nc x i : ℝ)| ^ 3 ≤ (4 * d) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) (hw x) 3
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hsplit : Real.exp (-(δ * d)) = Real.exp (-(δ / 2 * d)) * Real.exp (-(δ / 2 * d)) := by
      rw [← Real.exp_add]; ring_nf
    calc |kerK r K μ ν x| * |∑ i, (v i : ℝ) * (Polarisation.nc x i : ℝ)| ^ 3 ≤
          (C * Real.exp (-(δ * d))) * (4 * d) ^ 3 :=
          mul_le_mul (hdec x) hw3 (by positivity) (by positivity)
      _ = 64 * C * (d ^ 3 * Real.exp (-(δ / 2 * d))) * Real.exp (-(δ / 2 * d)) := by rw [hsplit]; ring
      _ ≤ 64 * C * (((3 : ℕ) : ℝ) / (δ / 2)) ^ 3 * Real.exp (-(δ / 2 * d)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (Real.exp_pos _).le
      _ = 64 * C * (6 / δ) ^ 3 * Real.exp (-(δ / 2 * d)) := by
          congr 2; push_cast; field_simp; ring
  calc _ ≤ ∑ x : TorusFourier.Tor K, 64 * C * (6 / δ) ^ 3 * Real.exp (-(δ / 2 * Blocks.dinf 0 x)) :=
        Finset.sum_le_sum fun x _ => hterm x
    _ = 64 * C * (6 / δ) ^ 3 * ∑ x : TorusFourier.Tor K, Real.exp (-(δ / 2 * Blocks.dinf 0 x)) := by
        rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Blocks.sum_exp_dinf_le 0 (half_pos hδ)) (by positivity)

/-- `c(v) = δ_{μν}|v|² − v_μv_ν`. -/
def cvec (μ ν : Fin 4) (v : Fin 4 → ℤ) : ℝ := (if μ = ν then ∑ κ, (v κ : ℝ) ^ 2 else 0) - (v μ : ℝ) * v ν

lemma Kc_tendsto (rL K₀ : ℕ) [NeZero K₀] (hrL : 1 ≤ rL) :
    Tendsto (fun m => (Kc rL K₀ m : ℝ)) atTop atTop := by
  have h : ∀ m : ℕ, (m : ℝ) ≤ Kc rL K₀ m := fun m => by
    induction m with
    | zero => rw [Nat.cast_zero]; exact Nat.cast_nonneg _
    | succ m ih =>
      have := Kc_succ_ge rL K₀ hrL m
      have h' : ((Kc rL K₀ m : ℕ) : ℝ) + 2 ≤ ((Kc rL K₀ (m + 1) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast; linarith
  exact tendsto_atTop_mono h tendsto_natCast_atTop_atTop

lemma Kc_ge (rL K₀ : ℕ) [NeZero K₀] (hrL : 1 ≤ rL) (m : ℕ) : K₀ ≤ Kc rL K₀ m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact ih.trans (by have := Kc_succ_ge rL K₀ hrL m; omega)

/-- **The moments of the kernel of the torus of the side `K₀` in the direction `v`** (see the module documentation). -/
theorem kerK_moments_v (r rL K₀ : ℕ) [NeZero K₀] (hrL : 1 ≤ rL) (hK₀ : 4 ≤ K₀) (μ ν : Fin 4) {C δ : ℝ} (hδ : 0 < δ)
    (hdec : ∀ m (x : TorusFourier.Tor (Kc rL K₀ m)), |kerK r (Kc rL K₀ m) μ ν x| ≤ C * Real.exp (-(δ * Blocks.dinf 0 x)))
    {v : Fin 4 → ℤ} (hv1 : ∀ i, |v i| ≤ 1) (hv0 : v ≠ 0) :
    ‖∑ x : TorusFourier.Tor K₀, (kerK r K₀ μ ν x : ℂ) * ((∑ i, (v i : ℝ) * (Polarisation.nc x i : ℝ) : ℝ) : ℂ)‖ ≤
        4 * (momB C δ * Real.exp (-(δ * K₀ / 4)) / (1 - Real.exp (-(δ / 2)))) ∧
      ‖∑ x : TorusFourier.Tor K₀, (kerK r K₀ μ ν x : ℂ) * ((∑ i, (v i : ℝ) * (Polarisation.nc x i : ℝ) : ℝ) : ℂ) ^ 2 -
        (-2 * cvec μ ν v : ℝ)‖ ≤ 16 * (momB C δ * Real.exp (-(δ * K₀ / 4)) / (1 - Real.exp (-(δ / 2)))) := by
  set w : (Fin 4 → ℤ) → ℝ := fun z => ∑ i, (v i : ℝ) * (z i : ℝ) with hw
  have hwb : ∀ (z : Fin 4 → ℤ) (D : ℝ), (∀ σ, |(z σ : ℝ)| ≤ D) → |w z| ≤ 4 * D := fun z D hz => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |(v i : ℝ) * (z i : ℝ)| ≤ ∑ _i : Fin 4, D := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          have h1 : |(v i : ℝ)| ≤ 1 := by exact_mod_cast hv1 i
          calc |(v i : ℝ)| * |(z i : ℝ)| ≤ 1 * D := mul_le_mul h1 (hz i) (abs_nonneg _) zero_le_one
            _ = D := one_mul D
      _ = 4 * D := by simp
  -- the three weights
  obtain ⟨a0, ha0, ht0⟩ := kerK_moment_limit r rL K₀ hrL μ ν hδ hdec (fun _ => 1) (fun z D hz => by
    rw [norm_one]
    have : 0 ≤ D := (abs_nonneg _).trans (hz 0)
    nlinarith)
  obtain ⟨a1, ha1, ht1⟩ := kerK_moment_limit r rL K₀ hrL μ ν hδ hdec (fun z => ((w z / 4 : ℝ) : ℂ)) (fun z D hz => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h := hwb z D hz
    have : 0 ≤ D := (abs_nonneg _).trans (hz 0)
    have : |w z| / 4 ≤ D := by linarith
    nlinarith)
  obtain ⟨a2, ha2, ht2⟩ := kerK_moment_limit r rL K₀ hrL μ ν hδ hdec (fun z => ((w z ^ 2 / 16 : ℝ) : ℂ))
    (fun z D hz => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h := hwb z D hz
      have h0 : 0 ≤ D := (abs_nonneg _).trans (hz 0)
      have hsq : w z ^ 2 ≤ (4 * D) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
      nlinarith)
  -- the momenta `t_m = 2π/K_m`
  set t : ℕ → ℝ := fun m => 2 * Real.pi / (Kc rL K₀ m : ℝ) with ht
  have hKpos : ∀ m, (0 : ℝ) < Kc rL K₀ m := fun m => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have htpos : ∀ m, 0 < t m := fun m => div_pos (by positivity) (hKpos m)
  have htlim : Tendsto t atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => (htpos m).ne'⟩
    exact tendsto_const_nhds.div_atTop (Kc_tendsto rL K₀ hrL)
  have hvK : ∀ m i, 2 * |v i| < ((Kc rL K₀ m : ℕ) : ℤ) := fun m i => by
    have h1 := hv1 i
    have h2 : (4 : ℤ) ≤ ((Kc rL K₀ m : ℕ) : ℤ) := by exact_mod_cast hK₀.trans (Kc_ge rL K₀ hrL m)
    linarith
  -- the expansion
  set Kcub := 64 * C * (6 / δ) ^ 3 * (2 / (1 - Real.exp (-(δ / 2 / 4)))) ^ 4 with hKcub
  have hexp : ∀ m, ‖(∑ x : TorusFourier.Tor (Kc rL K₀ m), (kerK r (Kc rL K₀ m) μ ν x : ℂ) *
      Complex.exp (-(Complex.I * ((t m * w (Polarisation.nc x) : ℝ) : ℂ)))) -
      ((∑ x : TorusFourier.Tor (Kc rL K₀ m), (kerK r (Kc rL K₀ m) μ ν x : ℂ)) -
        Complex.I * t m * (∑ x : TorusFourier.Tor (Kc rL K₀ m), (kerK r (Kc rL K₀ m) μ ν x : ℂ) *
          (w (Polarisation.nc x) : ℂ)) -
        (t m : ℂ) ^ 2 / 2 * ∑ x : TorusFourier.Tor (Kc rL K₀ m), (kerK r (Kc rL K₀ m) μ ν x : ℂ) *
          (w (Polarisation.nc x) : ℂ) ^ 2)‖ ≤ 4 * Kcub * |t m| ^ 3 := fun m => by
    have h := ActionMoments.line_expansion Finset.univ (fun x : TorusFourier.Tor (Kc rL K₀ m) => (kerK r (Kc rL K₀ m) μ ν x : ℂ))
      (fun x => w (Polarisation.nc x)) (t m)
    refine h.trans ?_
    have hc := kerK_cubic (K := Kc rL K₀ m) r μ ν hδ (hdec m) hv1
    calc 4 * |t m| ^ 3 * ∑ x : TorusFourier.Tor (Kc rL K₀ m), ‖(kerK r (Kc rL K₀ m) μ ν x : ℂ)‖ *
          |w (Polarisation.nc x)| ^ 3 ≤ 4 * |t m| ^ 3 * Kcub :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = 4 * Kcub * |t m| ^ 3 := by ring
  -- the moments converge faster than `t_m²`
  set ρ := Real.exp (-(δ / 2)) with hρ
  have hρ1 : 1 - ρ > 0 := by have := Real.exp_lt_one_iff.2 (show -(δ / 2) < 0 by linarith); linarith
  set T : ℕ → ℝ := fun m => momB C δ * Real.exp (-(δ * Kc rL K₀ m / 4)) / (1 - ρ) with hT
  have hm1 : ∀ m, ∑ x : TorusFourier.Tor (Kc rL K₀ m), (kerK r (Kc rL K₀ m) μ ν x : ℂ) * (w (Polarisation.nc x) : ℂ) =
      4 * ∑ x : TorusFourier.Tor (Kc rL K₀ m), (kerK r (Kc rL K₀ m) μ ν x : ℂ) *
        ((w (Polarisation.nc x) / 4 : ℝ) : ℂ) := fun m => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_; push_cast; ring
  have hm2 : ∀ m, ∑ x : TorusFourier.Tor (Kc rL K₀ m), (kerK r (Kc rL K₀ m) μ ν x : ℂ) * (w (Polarisation.nc x) : ℂ) ^ 2 =
      16 * ∑ x : TorusFourier.Tor (Kc rL K₀ m), (kerK r (Kc rL K₀ m) μ ν x : ℂ) *
        ((w (Polarisation.nc x) ^ 2 / 16 : ℝ) : ℂ) := fun m => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_; push_cast; ring
  have hm0 : ∀ m, ∑ x : TorusFourier.Tor (Kc rL K₀ m), (kerK r (Kc rL K₀ m) μ ν x : ℂ) =
      ∑ x : TorusFourier.Tor (Kc rL K₀ m), (kerK r (Kc rL K₀ m) μ ν x : ℂ) * (fun _ => (1 : ℂ)) (Polarisation.nc x) :=
    fun m => by simp
  have hbd : ∀ m, (‖(∑ x : TorusFourier.Tor (Kc rL K₀ m), (kerK r (Kc rL K₀ m) μ ν x : ℂ)) - a0‖ +
      ‖(∑ x : TorusFourier.Tor (Kc rL K₀ m), (kerK r (Kc rL K₀ m) μ ν x : ℂ) * (w (Polarisation.nc x) : ℂ)) - 4 * a1‖ +
      ‖(∑ x : TorusFourier.Tor (Kc rL K₀ m), (kerK r (Kc rL K₀ m) μ ν x : ℂ) * (w (Polarisation.nc x) : ℂ) ^ 2) -
        16 * a2‖) ≤ 21 * T m := fun m => by
    rw [hm0 m, hm1 m, hm2 m, ← mul_sub, ← mul_sub, norm_mul, norm_mul]
    have e1 := ht0 m
    have e2 := ht1 m
    have e3 := ht2 m
    simp only [Complex.norm_ofNat]
    linarith
  have hlimT : Tendsto (fun m => 21 * T m / t m ^ 2) atTop (𝓝 0) := by
    have hx : Tendsto (fun x : ℝ => x ^ 2 * Real.exp (-(δ * x / 4))) atTop (𝓝 0) := by
      have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
        (tendsto_id.const_mul_atTop (show 0 < δ / 4 by positivity))
      have e : ∀ x : ℝ, x ^ 2 * Real.exp (-(δ * x / 4)) = (4 / δ) ^ 2 * (((δ / 4) * id x) ^ 2 *
          Real.exp (-((δ / 4) * id x))) := fun x => by
        simp only [id]; field_simp
      simp only [e]
      simpa using h.const_mul ((4 / δ) ^ 2)
    have h2 := (hx.comp (Kc_tendsto rL K₀ hrL)).const_mul (21 * momB C δ / (1 - ρ) / (4 * Real.pi ^ 2))
    rw [mul_zero] at h2
    refine h2.congr fun m => ?_
    simp only [Function.comp_apply, hT, ht]
    have hK := (hKpos m).ne'
    field_simp
    ring
  have hM : Tendsto (fun m => (‖(∑ x : TorusFourier.Tor (Kc rL K₀ m), (kerK r (Kc rL K₀ m) μ ν x : ℂ)) - a0‖ +
      ‖(∑ x : TorusFourier.Tor (Kc rL K₀ m), (kerK r (Kc rL K₀ m) μ ν x : ℂ) * (w (Polarisation.nc x) : ℂ)) - 4 * a1‖ +
      ‖(∑ x : TorusFourier.Tor (Kc rL K₀ m), (kerK r (Kc rL K₀ m) μ ν x : ℂ) * (w (Polarisation.nc x) : ℂ) ^ 2) -
        16 * a2‖) / t m ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun m => div_nonneg (by positivity) (sq_nonneg _))
      (fun m => div_le_div_of_nonneg_right (hbd m) (sq_nonneg _)) hlimT
  -- the transform at `t_mv`, divided by `t_m²`, tends to `c(v)`
  have hv' : (fun i => (v i : ℝ)) ≠ 0 := fun h => hv0 (funext fun i => by
    have := congrFun h i
    simp only [Pi.zero_apply, Int.cast_eq_zero] at this
    exact this)
  have hvn : (fun i => ((-v) i : ℝ)) ≠ 0 := fun h => hv0 (funext fun i => by
    have := congrFun h i
    simp only [Pi.zero_apply, Pi.neg_apply, Int.cast_neg, neg_eq_zero, Int.cast_eq_zero] at this
    exact this)
  have L1 := (actSym_line r μ ν hvn).comp htlim
  have L2 := (Complex.continuous_conj.tendsto _).comp ((actSym_line r μ ν hv').comp htlim)
  have hc1 : (((if μ = ν then ∑ κ, ((-v) κ : ℝ) ^ 2 else 0) - ((-v) μ : ℝ) * ((-v) ν : ℝ) : ℝ) : ℂ) =
      (cvec μ ν v : ℂ) := by
    unfold cvec; simp only [Pi.neg_apply, Int.cast_neg, neg_sq, neg_mul_neg]
  have hc2 : starRingEnd ℂ (((if μ = ν then ∑ κ, (v κ : ℝ) ^ 2 else 0) - (v μ : ℝ) * (v ν : ℝ) : ℝ) : ℂ) =
      (cvec μ ν v : ℂ) := by rw [Complex.conj_ofReal]; unfold cvec; rfl
  rw [hc1] at L1
  rw [Function.comp_def, hc2] at L2
  have ha : Tendsto (fun m => (∑ x : TorusFourier.Tor (Kc rL K₀ m), (kerK r (Kc rL K₀ m) μ ν x : ℂ) *
      Complex.exp (-(Complex.I * ((t m * w (Polarisation.nc x) : ℝ) : ℂ)))) / (t m : ℂ) ^ 2) atTop
      (𝓝 (cvec μ ν v : ℂ)) := by
    have h := (L1.add L2).const_mul (1 / 2 : ℂ)
    rw [← two_mul, ← mul_assoc, one_div, inv_mul_cancel₀ two_ne_zero, one_mul] at h
    refine h.congr fun m => ?_
    have hl := kerK_line r (Kc rL K₀ m) μ ν (hvK m) hv0
    simp only [Function.comp_apply]
    rw [show (∑ x : TorusFourier.Tor (Kc rL K₀ m), (kerK r (Kc rL K₀ m) μ ν x : ℂ) *
        Complex.exp (-(Complex.I * ((t m * w (Polarisation.nc x) : ℝ) : ℂ)))) =
      (1 / 2 : ℂ) * (actSym r μ ν ((2 * Real.pi / (Kc rL K₀ m : ℝ)) • (fun i => ((-v) i : ℝ))) +
        starRingEnd ℂ (actSym r μ ν ((2 * Real.pi / (Kc rL K₀ m : ℝ)) • (fun i => (v i : ℝ))))) from hl]
    have ht0 : (t m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (htpos m).ne'
    rw [map_div₀, map_pow, Complex.conj_ofReal]
    field_simp
    rfl
  obtain ⟨-, h1, h2⟩ := ActionMoments.coeffs_of_expansion htlim hexp hM ha
  have ha1 : a1 = 0 := by
    have := h1; rwa [mul_eq_zero, or_iff_right (by norm_num : (4 : ℂ) ≠ 0)] at this
  refine ⟨?_, ?_⟩
  · have e := ht1 0
    rw [ha1, sub_zero] at e
    have e' := hm1 0
    rw [show ∑ x : TorusFourier.Tor K₀, (kerK r K₀ μ ν x : ℂ) *
        ((∑ i, (v i : ℝ) * (Polarisation.nc x i : ℝ) : ℝ) : ℂ) =
      ∑ x : TorusFourier.Tor (Kc rL K₀ 0), (kerK r (Kc rL K₀ 0) μ ν x : ℂ) * (w (Polarisation.nc x) : ℂ) from rfl, e',
      norm_mul]
    simp only [Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left e (by norm_num)
  · have e := ht2 0
    have e' := hm2 0
    rw [show ∑ x : TorusFourier.Tor K₀, (kerK r K₀ μ ν x : ℂ) *
        ((∑ i, (v i : ℝ) * (Polarisation.nc x i : ℝ) : ℝ) : ℂ) ^ 2 =
      ∑ x : TorusFourier.Tor (Kc rL K₀ 0), (kerK r (Kc rL K₀ 0) μ ν x : ℂ) * (w (Polarisation.nc x) : ℂ) ^ 2 from rfl,
      e']
    rw [show ((-2 * cvec μ ν v : ℝ) : ℂ) = 16 * a2 by rw [h2]; push_cast; ring, ← mul_sub, norm_mul]
    simp only [Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left e (by norm_num)

end RetainedSmallField
end CoreLean

end
