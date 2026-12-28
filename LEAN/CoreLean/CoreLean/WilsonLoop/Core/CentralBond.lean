module

public import CoreLean.CentralBond
public import CoreLean.GroupMean
public import CoreLean.LieCChart
public import CoreLean.RelativeAverageReduce
public import CoreLean.RetainedUnitBondTrivial
public import CoreLean.RetainedUnitLinearisingStep
public import CoreLean.WilsonLoop.Core.BlockAverageLocality
public import CoreLean.WilsonLoop.Core.StepSetting
public import CoreLean.WilsonLoop.Core.UnitAverageBondBridge

/-!
# The central bond (`lem:central-bond` of the Core)

A field is determined on the central bond `b₀(c)` of a coarse bond `c` by its values on the other
bonds and by its average.  Let `U` and `V` be gauge fields on `B¹(c)` which agree on every bond
other than `b₀(c)`, and let the loops of `c` for `V` be within `ν ≤ c₉` of `1`.  If the averages of
`U` and `V` at `c` differ by `ϱ ≤ c₉`, then `‖U(b₀) V(b₀)⁻¹ - 1‖ ≤ π L⁴ ϱ`.

With `h = U(b₀) V(b₀)⁻¹` and `k = V(P₁) h V(P₁)⁻¹`, where `P₁` is the part of `[c]` before `b₀`,
one has `U([c]) = k V([c])` and `U(ℓ) = V(ℓ) k⁻¹` for the loops of the points `x` off the line of
`[c]`.  The loops of the points on the line are trivial (`continuum_limit/FINDINGS.md`, F621).  The
weights of the loops off the line have the sum `1 - L⁻³`, so that `k` solves
`exp(i Σ p_ℓ log(V(ℓ) k⁻¹)/i) k = D exp(i Σ p_ℓ log(V(ℓ))/i)` with `D` within `ϱ` of `1`.

The loops of `U` lie in the ball of radius `r_G < 1`, in which the logarithm series is Lipschitz.
So a first bound of `k` follows from one loop off the line, and the spectral argument of the Core
is not needed.
-/

@[expose] public section

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace CentralBond

/-- The logarithm series is Lipschitz on the closed ball of a radius `r < 1` about `1`. -/
theorem exists_logM_lipschitz {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ W W' : Mat, ‖W - 1‖ ≤ r → ‖W' - 1‖ ≤ r →
      ‖LogM W - LogM W'‖ ≤ K * ‖W - W'‖ := by
  haveI : ProperSpace Mat := FiniteDimensional.proper ℂ Mat
  have han : ∀ x ∈ Metric.closedBall (1 : Mat) r, AnalyticAt ℂ (LogM (N := N)) x := fun x hx ↦
    analyticOnNhd_LogM x (show ‖x - 1‖ < 1 by
      rw [Metric.mem_closedBall, dist_eq_norm] at hx; exact hx.trans_lt hr1)
  have hc : ContinuousOn (fun x ↦ fderiv ℂ (LogM (N := N)) x) (Metric.closedBall (1 : Mat) r) :=
    fun x hx ↦ (han x hx).fderiv.continuousAt.continuousWithinAt
  obtain ⟨K, hK⟩ := (isCompact_closedBall (1 : Mat) r).exists_bound_of_continuousOn hc
  refine ⟨K, (norm_nonneg _).trans (hK 1 (Metric.mem_closedBall_self hr0.le)), fun W W' hW hW' ↦ ?_⟩
  exact (convex_closedBall (1 : Mat) r).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx ↦ (han x hx).differentiableAt) hK
    (by rwa [Metric.mem_closedBall, dist_eq_norm]) (by rwa [Metric.mem_closedBall, dist_eq_norm])

/-- The exponent `(1/i) log X` of an element `X` of `G` within `r_G` of `1`. -/
theorem exponent {G : GaugeGroup N} {r : ℝ} (hr : G.IsLogRadius r) {X : GLN}
    (hX : X ∈ G.carrier) (hX1 : ‖(X : Mat) - 1‖ ≤ r) :
    ((1 / Complex.I : ℂ) • LogM (X : Mat)).IsHermitian ∧
      ‖(1 / Complex.I : ℂ) • LogM (X : Mat)‖ ≤ Real.pi ∧
      ‖(1 / Complex.I : ℂ) • LogM (X : Mat)‖ ≤ 2 * ‖(X : Mat) - 1‖ ∧
      exp (Complex.I • (1 / Complex.I : ℂ) • LogM (X : Mat)) = (X : Mat) := by
  obtain ⟨A, hA, hπ, hexp, hlog, -⟩ := hr.chart X hX hX1
  have e : (1 / Complex.I : ℂ) • LogM (X : Mat) = A := by
    rw [hlog, smul_smul, one_div, inv_mul_cancel₀ Complex.I_ne_zero, one_smul]
  have h1 := hr.norm_smul_logM_le hX hX1
  rw [e] at h1 ⊢
  refine ⟨hA.1, hπ.le, h1.trans ?_, hexp⟩
  exact mul_le_mul_of_nonneg_right (by linarith only [Real.pi_le_four]) (norm_nonneg _)

/-- A mean with weights of the sum `1 - δ` of matrices within `b` of `g` is within `b` of
`(1 - δ) g`. -/
theorem norm_sum_smul_sub_le {ι : Type*} {s : Finset ι} {p : ι → ℝ} {δ b : ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1 - δ) (hδ : 0 ≤ δ) (hb : 0 ≤ b)
    {f : ι → Mat} {g : Mat} (hf : ∀ i ∈ s, ‖f i - g‖ ≤ b) :
    ‖∑ i ∈ s, (p i : ℂ) • f i - ((1 - δ : ℝ) : ℂ) • g‖ ≤ b := by
  have e : ∑ i ∈ s, (p i : ℂ) • f i - ((1 - δ : ℝ) : ℂ) • g = ∑ i ∈ s, (p i : ℂ) • (f i - g) := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, ← hsum, Complex.ofReal_sum]
  rw [e]
  calc ‖∑ i ∈ s, (p i : ℂ) • (f i - g)‖ ≤ ∑ i ∈ s, p i * b := by
        refine norm_sum_le_of_le _ fun i hi ↦ ?_
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hp i hi)]
        exact mul_le_mul_of_nonneg_left (hf i hi) (hp i hi)
    _ = (1 - δ) * b := by rw [← Finset.sum_mul, hsum]
    _ ≤ b := by linarith only [mul_nonneg hδ hb]

theorem isHermitian_sum_smul {ι : Type*} {s : Finset ι} {p : ι → ℝ} {f : ι → Mat}
    (hf : ∀ i ∈ s, (f i).IsHermitian) : (∑ i ∈ s, (p i : ℂ) • f i).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Matrix.conjTranspose_smul, (hf i hi).eq, Complex.star_def, Complex.conj_ofReal]

theorem exp_I_mem_unitary {X : Mat} (hX : X.IsHermitian) : exp (Complex.I • X) ∈ unitary Mat := by
  letI : NormedAlgebra ℚ Mat := NormedAlgebra.restrictScalars ℚ ℂ Mat
  refine exp_mem_unitary_of_mem_skewAdjoint ?_
  rw [skewAdjoint.mem_iff, star_smul, Complex.star_def, Complex.conj_I, neg_smul]
  exact congrArg (fun Z ↦ -(Complex.I • Z)) hX

/-- **The equation of the central bond** (`eq:central-equation` of the Core): a solution `k ∈ G` of
`exp(i Σ p_i log(W_i k⁻¹)/i) k = D exp(i Σ p_i log(W_i)/i)`, with `W_i` within `ν` of `1`, `D`
within `ϱ` of `1`, and weights of the sum `1 - δ`, satisfies `‖k - 1‖ ≤ 2πδ⁻¹ϱ`. -/
theorem exists_norm_sub_one_le [NeZero N] {G : GaugeGroup N} {r : ℝ} (hr : G.IsLogRadius r)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ r / 9 ∧ ∀ {ι : Type} (s : Finset ι) (p : ι → ℝ) (W : ι → GLN)
      (k D : GLN), s.Nonempty → (∀ i ∈ s, 0 ≤ p i) → ∑ i ∈ s, p i = 1 - δ →
      (∀ i ∈ s, W i ∈ G.carrier) → k ∈ G.carrier → D ∈ G.carrier →
      ∀ ν : ℝ, ν ≤ c → ‖(D : Mat) - 1‖ ≤ c → (∀ i ∈ s, ‖(W i : Mat) - 1‖ ≤ ν) →
      (∀ i ∈ s, ‖((W i * k⁻¹ : GLN) : Mat) - 1‖ ≤ r) →
      exp (Complex.I • ∑ i ∈ s, (p i : ℂ) • (1 / Complex.I : ℂ) • LogM ((W i * k⁻¹ : GLN) : Mat)) *
          (k : Mat) =
        (D : Mat) * exp (Complex.I • ∑ i ∈ s, (p i : ℂ) • (1 / Complex.I : ℂ) • LogM (W i : Mat)) →
      ‖(k : Mat) - 1‖ ≤ 2 * Real.pi / δ * ‖(D : Mat) - 1‖ := by
  obtain ⟨K, hK0, hK⟩ := exists_logM_lipschitz (N := N) hr.pos hr.lt_one
  set s₀ : ℝ := min r (1 / 4000) with hs₀
  have hs₀0 : 0 < s₀ := lt_min hr.pos (by norm_num)
  have hs₀r : s₀ ≤ r := min_le_left _ _
  have hs₀1 : s₀ ≤ 1 / 4000 := min_le_right _ _
  set c : ℝ := s₀ * δ / (9 + 4 * K) with hc
  have hD0 : 0 < 9 + 4 * K := by linarith only [hK0]
  have hc0 : 0 < c := by positivity
  have hcm : (9 + 4 * K) * c = s₀ * δ := by rw [hc]; field_simp
  have hKc : 0 ≤ K * c := mul_nonneg hK0 hc0.le
  have hsδ : s₀ * δ ≤ s₀ := mul_le_of_le_one_right hs₀0.le hδ1
  have hc9 : 9 * c ≤ s₀ * δ := by linarith only [hcm, hKc]
  have hcδ : 36000 * c ≤ δ := by
    have := mul_le_mul_of_nonneg_right hs₀1 hδ0.le
    linarith only [this, hc9]
  refine ⟨c, hc0, by linarith only [hc9, hsδ, hs₀r], ?_⟩
  intro ι s p W k D hs hp hsum hW hk hDG ν hν hD hWν hWk heq
  obtain ⟨i₀, hi₀⟩ := hs
  have hν0 : 0 ≤ ν := (norm_nonneg _).trans (hWν i₀ hi₀)
  set ϱ : ℝ := ‖(D : Mat) - 1‖ with hϱ
  have hϱ0 : 0 ≤ ϱ := norm_nonneg _
  have hcr : c ≤ r := by linarith only [hc9, hsδ, hs₀r, hc0]
  have hkinv : k⁻¹ ∈ G.carrier := G.carrier.inv_mem hk
  -- the exponents
  have hA := fun i hi ↦ exponent hr (G.carrier.mul_mem (hW i hi) hkinv) (hWk i hi)
  have hB := fun i hi ↦ exponent hr (hW i hi) ((hWν i hi).trans (hν.trans hcr))
  set A : ι → Mat := fun i ↦ (1 / Complex.I : ℂ) • LogM ((W i * k⁻¹ : GLN) : Mat) with hAdef
  set B : ι → Mat := fun i ↦ (1 / Complex.I : ℂ) • LogM (W i : Mat) with hBdef
  set β : Mat := ∑ i ∈ s, (p i : ℂ) • A i with hβ
  set β' : Mat := ∑ i ∈ s, (p i : ℂ) • B i with hβ'
  have hβh : β.IsHermitian := isHermitian_sum_smul fun i hi ↦ (hA i hi).1
  have hβ'h : β'.IsHermitian := isHermitian_sum_smul fun i hi ↦ (hB i hi).1
  have hβ'n : ‖β'‖ ≤ 2 * ν := by
    have := norm_sum_smul_sub_le (g := 0) hp hsum hδ0.le (by linarith only [hν0] : 0 ≤ 2 * ν)
      (f := B) fun i hi ↦ by
        rw [sub_zero]; exact (hB i hi).2.2.1.trans (by linarith only [hWν i hi])
    rwa [smul_zero, sub_zero] at this
  -- the equation, solved for `e^{iβ}`
  have heq' : exp (Complex.I • β) = (D : Mat) * exp (Complex.I • β') * ((k⁻¹ : GLN) : Mat) := by
    rw [← heq, mul_assoc, Units.mul_inv, mul_one]
  have hku : ((k⁻¹ : GLN) : Mat) ∈ unitary Mat := G.unitary _ hkinv
  -- the first bound
  have hkA : ‖((k⁻¹ : GLN) : Mat) - 1‖ ≤ s₀ := by
    obtain ⟨hAh, hAπ, -, hAe⟩ := hA i₀ hi₀
    set A₀ : Mat := (1 / Complex.I : ℂ) • LogM ((W i₀ * k⁻¹ : GLN) : Mat) with hA₀
    -- the exponents of the loops are close to one of them
    have h1 : ‖β - ((1 - δ : ℝ) : ℂ) • A₀‖ ≤ 2 * (K * ν) := by
      refine norm_sum_smul_sub_le hp hsum hδ0.le (by positivity) fun i hi ↦ ?_
      have e : A i - A₀ = (1 / Complex.I : ℂ) •
          (LogM ((W i * k⁻¹ : GLN) : Mat) - LogM ((W i₀ * k⁻¹ : GLN) : Mat)) :=
        (smul_sub _ _ _).symm
      have e2 : ((W i * k⁻¹ : GLN) : Mat) - ((W i₀ * k⁻¹ : GLN) : Mat) =
          (((W i : Mat) - 1) - ((W i₀ : Mat) - 1)) * ((k⁻¹ : GLN) : Mat) := by
        rw [Units.val_mul, Units.val_mul]; noncomm_ring
      rw [e, norm_smul, one_div, norm_inv, Complex.norm_I, inv_one, one_mul]
      refine (hK _ _ (hWk i hi) (hWk i₀ hi₀)).trans ?_
      rw [e2, CStarRing.norm_mul_mem_unitary _ hku, show 2 * (K * ν) = K * (ν + ν) by ring]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (hWν i hi) (hWν i₀ hi₀))) hK0
    have hsm : ∀ t : ℝ, ((t : ℂ) • A₀).IsHermitian := fun t ↦ by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, hAh.eq, Complex.star_def, Complex.conj_ofReal]
    -- `e^{iβ}` is close to `e^{iA₀}`
    have h2 : ‖exp (Complex.I • β) - exp (Complex.I • A₀)‖ ≤ ϱ + 2 * ν + ν := by
      have e : exp (Complex.I • β) - exp (Complex.I • A₀) =
          (((D : Mat) - 1) * exp (Complex.I • β') + (exp (Complex.I • β') - 1) - ((W i₀ : Mat) - 1)) *
            ((k⁻¹ : GLN) : Mat) := by
        rw [heq', hAe, Units.val_mul]; noncomm_ring
      have hu : exp (Complex.I • β') ∈ unitary Mat := exp_I_mem_unitary hβ'h
      rw [e, CStarRing.norm_mul_mem_unitary _ hku]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (hWν i₀ hi₀))
      · rw [CStarRing.norm_mul_mem_unitary _ hu]
      · refine (ChartBounds.chart_iii hβ'h (hβ'n.trans ?_)).1.trans hβ'n
        linarith only [hν, hcδ, hδ1, Real.pi_gt_three]
    -- so `e^{iδA₀}` is close to `1`
    have h3 : ‖exp (Complex.I • ((δ : ℝ) : ℂ) • A₀) - 1‖ ≤ (ϱ + 2 * ν + ν) + 2 * (K * ν) := by
      have hw : exp (Complex.I • ((1 - δ : ℝ) : ℂ) • A₀) ∈ unitary Mat := exp_I_mem_unitary (hsm _)
      have e : (exp (Complex.I • ((δ : ℝ) : ℂ) • A₀) - 1) * exp (Complex.I • ((1 - δ : ℝ) : ℂ) • A₀) =
          (exp (Complex.I • β) - exp (Complex.I • ((1 - δ : ℝ) : ℂ) • A₀)) -
            (exp (Complex.I • β) - exp (Complex.I • A₀)) := by
        have hc' : Commute (Complex.I • ((δ : ℝ) : ℂ) • A₀) (Complex.I • ((1 - δ : ℝ) : ℂ) • A₀) :=
          (((Commute.refl A₀).smul_left _).smul_left _).smul_right _ |>.smul_right _
        rw [sub_mul, ← Matrix.exp_add_of_commute _ _ hc', ← smul_add, ← add_smul, ← Complex.ofReal_add,
          add_sub_cancel, Complex.ofReal_one, one_smul, one_mul]
        abel
      rw [← CStarRing.norm_mul_mem_unitary _ hw, e]
      refine (norm_sub_le _ _).trans ?_
      have h4 := (CoreLean.CentralBond.norm_exp_sub_exp_le β (((1 - δ : ℝ) : ℂ) • A₀) hβh (hsm _)).trans h1
      linarith only [h4, h2]
    have hn : ‖((δ : ℝ) : ℂ) • A₀‖ = δ * ‖A₀‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ0.le]
    have h5 : δ * ‖A₀‖ ≤ 2 * ((ϱ + 2 * ν + ν) + 2 * (K * ν)) := by
      have h := (ChartBounds.chart_iii (hsm δ) (by
        rw [hn]; exact (mul_le_of_le_one_left (norm_nonneg _) hδ1).trans hAπ)).2.1
      rw [hn] at h
      refine h.trans (mul_le_mul (by linarith only [Real.pi_le_four]) h3 (norm_nonneg _) (by norm_num))
    have h6 : ‖((k⁻¹ : GLN) : Mat) - 1‖ ≤ ‖A₀‖ + ν := by
      have e : ((k⁻¹ : GLN) : Mat) - 1 =
          (exp (Complex.I • A₀) - 1) - ((W i₀ : Mat) - 1) * ((k⁻¹ : GLN) : Mat) := by
        rw [hAe, Units.val_mul]; noncomm_ring
      rw [e]
      refine (norm_sub_le _ _).trans (add_le_add (ChartBounds.chart_iii hAh hAπ).1 ?_)
      rw [CStarRing.norm_mul_mem_unitary _ hku]; exact hWν i₀ hi₀
    have h7 : K * ν ≤ K * c := mul_le_mul_of_nonneg_left hν hK0
    have h8 : δ * ν ≤ c := (mul_le_of_le_one_left hν0 hδ1).trans hν
    have h9 : δ * ‖((k⁻¹ : GLN) : Mat) - 1‖ ≤ δ * s₀ := by
      have := mul_le_mul_of_nonneg_left h6 hδ0.le
      linarith only [this, h5, h7, h8, hD, hν, hcm]
    exact le_of_mul_le_mul_left h9 hδ0
  -- the exponent of `k⁻¹`
  obtain ⟨hA₁h, -, hA₁n, hA₁e⟩ := exponent hr hkinv (hkA.trans hs₀r)
  set A₁ : Mat := (1 / Complex.I : ℂ) • LogM ((k⁻¹ : GLN) : Mat) with hA₁
  have ha : ‖A₁‖ ≤ 1 / 2000 := by linarith only [hA₁n, hkA, hs₀1]
  have ha0 : 0 ≤ ‖A₁‖ := norm_nonneg _
  have hν1 : ν ≤ 1 / 36000 := by linarith only [hν, hcδ, hδ1]
  have hνa : 0 ≤ ν * ‖A₁‖ := mul_nonneg hν0 ha0
  have hνa' : ν * ‖A₁‖ ≤ 1 / 36000 * ‖A₁‖ := mul_le_mul_of_nonneg_right hν1 ha0
  have hlog := Real.log_two_gt_d9
  -- the exponents of the loops to the first order
  have h1 : ‖(β - β') - ((1 - δ : ℝ) : ℂ) • A₁‖ ≤ 512 * (ν * ‖A₁‖) := by
    have e : β - β' = ∑ i ∈ s, (p i : ℂ) • (A i - B i) := by
      simp only [smul_sub, Finset.sum_sub_distrib]; rfl
    rw [e]
    refine norm_sum_smul_sub_le hp hsum hδ0.le (by positivity) fun i hi ↦ ?_
    obtain ⟨-, -, hBn, hBe⟩ := hB i hi
    have hBn' : ‖B i‖ ≤ 2 * ν := hBn.trans (by linarith only [hWν i hi])
    have hψ : A i = psi (B i) A₁ := by
      rw [psi_eq_Log, hBe, hA₁e, ← Units.val_mul, ← one_div]
    have h := GroupMean.norm_Phi_le (X := B i) (Y := A₁) (by linarith only [hBn', hν1])
      (by linarith only [ha])
    have e2 : A i - B i - A₁ = GroupMean.Phi (B i) A₁ := by rw [hψ]; rfl
    rw [e2]
    refine h.trans ?_
    have := mul_le_mul_of_nonneg_right hBn' ha0
    linarith only [this]
  -- the difference `X - Y` with `e^{iX} = D e^{iY}`
  set Y : Mat := psi β' A₁ with hY
  have hβ'1 : ‖β'‖ ≤ 1 / 18000 := by linarith only [hβ'n, hν1]
  have h2 : ‖Y - β' - A₁‖ ≤ 512 * (ν * ‖A₁‖) := by
    have h := GroupMean.norm_Phi_le (X := β') (Y := A₁) (by linarith only [hβ'1]) (by linarith only [ha])
    have := mul_le_mul_of_nonneg_right hβ'n ha0
    exact h.trans (by linarith only [this])
  have hdiff : ‖(β - Y) - (-((δ : ℝ) : ℂ)) • A₁‖ ≤ 1024 * (ν * ‖A₁‖) := by
    have e : (β - Y) - (-((δ : ℝ) : ℂ)) • A₁ =
        ((β - β') - ((1 - δ : ℝ) : ℂ) • A₁) - (Y - β' - A₁) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, neg_smul]; abel
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith only [h1, h2])
  have hδA : ‖(-((δ : ℝ) : ℂ)) • A₁‖ = δ * ‖A₁‖ := by
    rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hδ0.le]
  have hδa : δ * ‖A₁‖ ≤ ‖A₁‖ := mul_le_of_le_one_left ha0 hδ1
  have hYn : ‖Y‖ ≤ 1 / 1500 := by
    have e : Y = (Y - β' - A₁) + (β' + A₁) := by abel
    have h3 := norm_add_le (Y - β' - A₁) (β' + A₁)
    rw [← e] at h3
    linarith only [h3, h2, norm_add_le β' A₁, hβ'1, ha, hνa']
  have hβn : ‖β‖ ≤ 1 / 512 := by
    have e : β = ((β - Y) - (-((δ : ℝ) : ℂ)) • A₁) + ((-((δ : ℝ) : ℂ)) • A₁ + Y) := by abel
    have h3 := norm_add_le ((β - Y) - (-((δ : ℝ) : ℂ)) • A₁) ((-((δ : ℝ) : ℂ)) • A₁ + Y)
    rw [← e] at h3
    have h4 := norm_add_le ((-((δ : ℝ) : ℂ)) • A₁) Y
    rw [hδA] at h4
    linarith only [h3, h4, hdiff, hδa, ha, hYn, hνa']
  have hXY : ‖β - Y‖ ≤ Real.pi * ϱ := by
    have hYe : exp (Complex.I • Y) = exp (Complex.I • β') * ((k⁻¹ : GLN) : Mat) := by
      rw [hY, exp_I_psi (by linarith only [hβ'1, ha, hlog]), hA₁e]
    have hDe : exp (Complex.I • β) * exp (Complex.I • -Y) = (D : Mat) := by
      rw [heq', mul_assoc (D : Mat), ← hYe, mul_assoc, smul_neg,
        ← Matrix.exp_add_of_commute _ _ (Commute.refl (Complex.I • Y)).neg_right, add_neg_cancel, exp_zero, mul_one]
    have hψ : psi β (-Y) = (1 / Complex.I : ℂ) • LogM (D : Mat) := by
      rw [psi_eq_Log, hDe, one_div]
    have h3 : ‖psi β (-Y)‖ ≤ Real.pi / 2 * ϱ := by
      rw [hψ]; exact hr.norm_smul_logM_le hDG (hD.trans hcr)
    have hβ32 : ‖β‖ ≤ 1 / 32 := hβn.trans (by norm_num)
    have h4 := psi_lipschitz (X := β) (Y := -β) (X' := β) (Y' := -Y) hβ32 (by rwa [norm_neg]) hβ32
      (by rw [norm_neg]; linarith only [hYn])
    rw [psi_neg_self (hβn.trans_lt (by norm_num)), sub_zero, sub_self, sub_zero, norm_zero, mul_zero,
      zero_add, show -Y - -β = β - Y by abel] at h4
    have h5 : ‖β‖ * ‖β - Y‖ ≤ 1 / 512 * ‖β - Y‖ := mul_le_mul_of_nonneg_right hβn (norm_nonneg _)
    have h6 : ‖β - Y‖ ≤ ‖psi β (-Y)‖ + ‖psi β (-Y) - (β - Y)‖ := by
      have := norm_sub_le (psi β (-Y)) (psi β (-Y) - (β - Y))
      rwa [sub_sub_cancel] at this
    linarith only [h3, h4, h5, h6]
  -- the bound
  have h7 : δ * ‖A₁‖ ≤ Real.pi * ϱ + 1024 * (ν * ‖A₁‖) := by
    rw [← hδA]
    have := norm_sub_le (β - Y) ((β - Y) - (-((δ : ℝ) : ℂ)) • A₁)
    rw [sub_sub_cancel] at this
    linarith only [this, hXY, hdiff]
  have h8 : 1024 * (ν * ‖A₁‖) ≤ δ / 2 * ‖A₁‖ := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hν, hcδ, hc0]) ha0
  have h9 : ‖A₁‖ ≤ 2 * Real.pi / δ * ϱ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ0]
    linarith only [h7, h8]
  have h10 : ‖(k : Mat) - 1‖ = ‖((k⁻¹ : GLN) : Mat) - 1‖ := by
    have e : (k : Mat) - 1 = -((((k⁻¹ : GLN) : Mat) - 1) * (k : Mat)) := by
      rw [sub_mul, Units.inv_mul, one_mul, neg_sub]
    rw [e, norm_neg, CStarRing.norm_mul_mem_unitary _ (G.unitary _ hk)]
  rw [h10, ← hA₁e]
  exact (ChartBounds.chart_iii hA₁h (by linarith only [ha, Real.pi_gt_three])).1.trans h9

/-! ### The paths of a coarse bond and its central bond -/

section Paths

open LatticePaths LatticeKappa RegularAverages BlockPaths AverageHolo AxialReference RelativeAverage
  StraightExtension RetainedUnit

variable {n : ℕ} [NeZero n] {h : ℕ} {y : Site n} {μ : Fin 4}

/-- The offsets of the bonds of the straight paths of `c`. -/
theorem inBc_ofs_add_single (hn : 4 * h + 2 ≤ n) {v : Fin 4 → ℤ} (hv : InM h v) {j : ℕ}
    (hj : j ≤ 2 * h + 1) : InBc y h μ (ofs y (v + Pi.single μ (j : ℤ))) := by
  have hμ := hv μ
  by_cases hle : v μ + j ≤ h
  · refine Or.inl (bm_ofs hn fun σ ↦ ?_)
    by_cases hσ : σ = μ
    · subst hσ; rw [Pi.add_apply, Pi.single_eq_same]; omega
    · rw [Pi.add_apply, Pi.single_eq_of_ne hσ, add_zero]; exact hv σ
  · refine Or.inr (bp_ofs hn fun σ ↦ ⟨fun hσ ↦ ?_, fun hσ ↦ ?_⟩)
    · rw [Pi.add_apply, Pi.single_eq_of_ne hσ, add_zero]; exact hv σ
    · subst hσ; rw [Pi.add_apply, Pi.single_eq_same]; omega

/-- A bond of a straight path of `c` is the central bond only at the offset `h e_μ`. -/
theorem ofs_add_single_ne (hn : 4 * h + 2 ≤ n) {v : Fin 4 → ℤ} (hv : InM h v) {i : ℕ}
    (hi : i < 2 * h + 1) (hne : v + Pi.single μ (i : ℤ) ≠ Pi.single μ (h : ℤ)) :
    ofs y (v + Pi.single μ (i : ℤ)) ≠ ofs y (Pi.single μ (h : ℤ)) := by
  intro he
  have e := congrArg (rep y h) he
  rw [rep_ofs y h fun σ ↦ ?_, rep_ofs y h fun σ ↦ ?_] at e
  · exact hne e
  · by_cases hσ : σ = μ
    · subst hσ; rw [Pi.single_eq_same]; omega
    · rw [Pi.single_eq_of_ne hσ]; omega
  · have := hv σ
    by_cases hσ : σ = μ
    · subst hσ; rw [Pi.add_apply, Pi.single_eq_same]; omega
    · rw [Pi.add_apply, Pi.single_eq_of_ne hσ]; omega

variable {U V : Config N n}

/-- The transports along a part of a straight path of `c` which avoids the central bond. -/
theorem hol_segZ_congr (hn : 4 * h + 2 ≤ n)
    (hag : ∀ ρ z, BondBc y h μ ρ z → (ρ, z) ≠ bZero y μ h → U ρ z = V ρ z)
    {v : Fin 4 → ℤ} (hv : InM h v) {a k : ℕ} (hak : a + k ≤ 2 * h + 1)
    (hne : ∀ i : ℕ, a ≤ i → i < a + k → v + Pi.single μ (i : ℤ) ≠ Pi.single μ (h : ℤ)) :
    U.hol (segZ μ (ofs y (v + Pi.single μ (a : ℤ))) (k : ℤ)) =
      V.hol (segZ μ (ofs y (v + Pi.single μ (a : ℤ))) (k : ℤ)) := by
  refine hol_congr_of _ fun t ht ↦ ?_
  rw [segZ, if_pos (Int.natCast_nonneg k), Int.toNat_natCast] at ht
  obtain ⟨i, hi, rfl⟩ := mem_seg_true k _ t ht
  have e : ofs (ofs y (v + Pi.single μ (a : ℤ))) (Pi.single μ (i : ℤ)) =
      ofs y (v + Pi.single μ ((a + i : ℕ) : ℤ)) := by
    rw [LatticePaths.ofs_ofs, add_assoc, ← Pi.single_add, Nat.cast_add]
  simp only [Config.val, ↓reduceIte]
  rw [e]
  refine hag μ _ ⟨inBc_ofs_add_single hn hv (by omega), ?_⟩ fun h' ↦
    ofs_add_single_ne hn hv (by omega) (hne (a + i) (by omega) (by omega)) (congrArg Prod.snd h')
  rw [← ofs1, add_assoc, ← Pi.single_add, ← Nat.cast_succ]
  exact inBc_ofs_add_single hn hv (by omega)

/-- The transports along the staircase paths in the two blocks. -/
theorem hol_stair_congr (hn : 4 * h + 2 ≤ n)
    (hag : ∀ ρ z, BondBc y h μ ρ z → (ρ, z) ≠ bZero y μ h → U ρ z = V ρ z)
    {v : Fin 4 → ℤ} (hv : InM h v) {l : List (Fin 4)} (hl : l.Nodup) :
    U.hol (stair y v l 0) = V.hol (stair y v l 0) ∧
      U.hol (stair (ofs y (Pi.single μ ((2 * h + 1 : ℕ) : ℤ))) v l 0) =
        V.hol (stair (ofs y (Pi.single μ ((2 * h + 1 : ℕ) : ℤ))) v l 0) := by
  constructor
  · refine hol_congr_of _ fun t ht ↦ ?_
    have hb := stair_in_block hn hv l hl t ht
    refine Config.val_eq_of_forall_pos (P := Bm y h) hb.1 hb.2 fun ρ w hw hw' ↦
      hag ρ w ⟨Or.inl hw, Or.inl hw'⟩ fun e ↦ ?_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact zc_add_unit_not_Bm hn y ρ hw'
  · refine hol_congr_of _ fun t ht ↦ ?_
    have hb := stair_in_block (y := cPlus y μ h) hn hv l hl t ht
    refine Config.val_eq_of_forall_pos (P := Bm (cPlus y μ h) h) hb.1 hb.2 fun ρ w hw hw' ↦
      hag ρ w ⟨Or.inr (bp_of_bm_plus hn hw), Or.inr (bp_of_bm_plus hn hw')⟩ fun e ↦ ?_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact zc_not_Bm_cPlus hn y ρ hw

/-- The staircase path to a point on the line of `c` is straight. -/
theorem stair_single (t : ℤ) : ∀ (l : List (Fin 4)) (o : Fin 4 → ℤ), l.Nodup → μ ∈ l →
    stair y (Pi.single μ t) l o = segZ μ (ofs y o) t
  | [], _, _, hμ => absurd hμ List.not_mem_nil
  | σ :: l, o, hl, hμ => by
    rw [List.nodup_cons] at hl
    rw [stair]
    by_cases hσ : σ = μ
    · subst hσ
      rw [stair_zero_coords y _ l _ fun τ hτ ↦
        Pi.single_eq_of_ne (fun e : τ = σ ↦ hl.1 (e ▸ hτ)) _, List.append_nil, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hσ, segZ_zero, List.nil_append, Pi.single_zero, add_zero]
      exact stair_single t l o hl.2 ((List.mem_cons.1 hμ).resolve_left (Ne.symm hσ))

/-- **The loops of the points on the line of `[c]` are trivial**, for every field. -/
theorem hol_lpathZ_of_line (U : Config N n) {x : Pts h} (hx : ∀ σ, σ ≠ μ → offP h x σ = 0) (L : ℤ)
    (Γ Γ' : Ords (offP h x)) :
    U.hol (lpathZ y μ L (offP h) (ordG h) x Γ Γ') = 1 := by
  have e : offP h x = Pi.single μ (offP h x μ) := by
    funext σ
    by_cases hσ : σ = μ
    · subst hσ; rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hσ, hx σ hσ]
  have hl : ∀ Γ, (ordG h x Γ).Nodup := fun Γ ↦ (ordG_perm h x Γ).nodup_iff.2 (by decide)
  have hm : ∀ Γ, μ ∈ ordG h x Γ := fun Γ ↦ (ordG_perm h x Γ).mem_iff.2 (by fin_cases μ <;> decide)
  have hs : ∀ (w : Site n) Γ, stair w (offP h x) (ordG h x Γ) 0 = segZ μ w (offP h x μ) := fun w Γ ↦ by
    have := stair_single (y := w) (offP h x μ) (ordG h x Γ) 0 (hl Γ) (hm Γ)
    rwa [← e, LatticePaths.ofs_zero] at this
  have ho : ∀ (w : Site n) (t : ℤ), ofs w (Pi.single μ t) = w + t • unit n μ := fun w t ↦ by
    have := ofs_add_single w 0 μ t
    rwa [zero_add, LatticePaths.ofs_zero] at this
  rw [hol_lpathZ, hs, hs, ho, show ofs y (offP h x) = y + (offP h x μ) • unit n μ by rw [← ho, ← e],
    ← hol_segZ_add, mul_assoc, ← _root_.mul_inv_rev, ← hol_segZ_add, add_comm L, mul_inv_cancel]

/-! ### The equation for the averages of two fields -/

/-- The index set of the loops of `c`: a point of the block and a path in each of the two blocks. -/
abbrev LoopIdx (h : ℕ) : Type := Σ x : Pts h, Ords (offP h x) × Ords (offP h x)

/-- The weight of a loop in the average (`eq:average-exponent`). -/
def loopWeight (h : ℕ) (i : LoopIdx h) : ℝ :=
  ((Fintype.card (Pts h) : ℝ) * Fintype.card (Ords (offP h i.1)) * Fintype.card (Ords (offP h i.1)))⁻¹

open Classical in
/-- The loops of the points off the line of `[c]`. -/
def offLoops (h : ℕ) (μ : Fin 4) : Finset (LoopIdx h) :=
  Finset.univ.filter fun i ↦ ¬ ∀ σ, σ ≠ μ → offP h i.1 σ = 0

theorem loopWeight_nonneg (h : ℕ) (i : LoopIdx h) : 0 ≤ loopWeight h i := by
  unfold loopWeight; positivity

/-- **The weights of the loops off the line of `[c]` have the sum `1 - L⁻³`**, `L = 2h + 1`. -/
theorem sum_loopWeight_offLoops (h : ℕ) (μ : Fin 4) :
    ∑ i ∈ offLoops h μ, loopWeight h i = 1 - (((2 * h + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
  classical
  have hL : (0 : ℝ) < ((2 * h + 1 : ℕ) : ℝ) := by positivity
  have h1 : ∀ x : Pts h, ∑ q : Ords (offP h x) × Ords (offP h x), loopWeight h ⟨x, q⟩ =
      (((2 * h + 1 : ℕ) : ℝ) ^ 4)⁻¹ := fun x ↦ by
    have hc : (0 : ℝ) < Fintype.card (Ords (offP h x)) := by exact_mod_cast card_ords_pos (offP h x)
    have e : ∀ q : Ords (offP h x) × Ords (offP h x), loopWeight h ⟨x, q⟩ =
        ((Fintype.card (Pts h) : ℝ) * Fintype.card (Ords (offP h x)) *
          Fintype.card (Ords (offP h x)))⁻¹ := fun _ ↦ rfl
    rw [Finset.sum_congr rfl fun q _ ↦ e q, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      nsmul_eq_mul, BlockPaths.card_pts]
    push_cast
    field_simp
  have h2 : ∑ i ∈ offLoops h μ, loopWeight h i =
      ∑ x ∈ Finset.univ.filter (fun x : Pts h ↦ ¬ ∀ σ, σ ≠ μ → offP h x σ = 0),
        (((2 * h + 1 : ℕ) : ℝ) ^ 4)⁻¹ := by
    rw [offLoops, Finset.sum_filter, Fintype.sum_sigma, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : ∀ σ, σ ≠ μ → offP h x σ = 0
    · rw [ite_eq_right (not_not.2 hx)]
      exact Finset.sum_eq_zero fun q _ ↦ ite_eq_right (not_not.2 hx)
    · rw [ite_eq_left hx]
      exact (Finset.sum_congr rfl fun q _ ↦ ite_eq_left hx).trans (h1 x)
  have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Pts h)))
    (fun x : Pts h ↦ ∀ σ, σ ≠ μ → offP h x σ = 0)
  rw [card_line μ, Finset.card_univ, BlockPaths.card_pts] at h3
  have h4 : ((Finset.univ.filter fun x : Pts h ↦ ¬ ∀ σ, σ ≠ μ → offP h x σ = 0).card : ℝ) =
      ((2 * h + 1 : ℕ) : ℝ) ^ 4 - ((2 * h + 1 : ℕ) : ℝ) := by
    rw [eq_sub_iff_add_eq, add_comm]; exact_mod_cast h3
  rw [h2, Finset.sum_const, nsmul_eq_mul, h4]
  field_simp

/-- There is a loop off the line of `[c]` if `L > 1`. -/
theorem offLoops_nonempty {h : ℕ} (hh : 1 ≤ h) (μ : Fin 4) : (offLoops h μ).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro he
  have h1 := sum_loopWeight_offLoops h μ
  have h2 : (1 : ℝ) < ((2 * h + 1 : ℕ) : ℝ) ^ 3 := one_lt_pow₀ (by exact_mod_cast (by omega)) (by norm_num)
  rw [he, Finset.sum_empty] at h1
  linarith only [h1, inv_lt_one_of_one_lt₀ h2]

/-- The loop of `c` of the index `i`. -/
abbrev idxLoop (h : ℕ) (y : Site n) (μ : Fin 4) (i : LoopIdx h) : List (Bond n) :=
  lpathZ y μ ((2 * h + 1 : ℕ) : ℤ) (offP h) (ordG h) i.1 i.2.1 i.2.2

/-- **The average as a mean over the loops off the line of `[c]`**: if the loops of `U` lie in the
ball of radius `r`, then `M(U)(c) = e^{iβ} U([c])` with the sum `β` over these loops. -/
theorem avgG_eq_of_inBall {r : ℝ} (U : Config N n)
    (hU : ∀ i : LoopIdx h, Average.InBall r (U.hol (idxLoop h y μ i))) :
    avgG (Average.InBall r) Average.logU U y μ h ((2 * h + 1 : ℕ) : ℤ) =
      expU (Complex.I • ∑ i ∈ offLoops h μ, (loopWeight h i : ℂ) •
        (1 / Complex.I : ℂ) • LogM ((U.hol (idxLoop h y μ i) : GLN) : Mat)) *
        U.hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) := by
  classical
  have hb : Average.beta Average.logU (fun x Γ ↦ U.hol (stair y (offP h x) (ordG h x Γ) 0))
      (fun x ↦ U.hol (segZ μ (ofs y (offP h x)) ((2 * h + 1 : ℕ) : ℤ)))
      (fun x Γ' ↦ U.hol (stair (ofs y (Pi.single μ ((2 * h + 1 : ℕ) : ℤ))) (offP h x) (ordG h x Γ') 0))
      (U.hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ))) =
      ∑ i ∈ offLoops h μ, (loopWeight h i : ℂ) •
        (1 / Complex.I : ℂ) • LogM ((U.hol (idxLoop h y μ i) : GLN) : Mat) := by
    unfold Average.beta
    simp only [loop_eq_holZ, GaugeGroup.wt_eq, Average.logU]
    rw [offLoops, Finset.sum_filter, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun Γ _ ↦ Finset.sum_congr rfl fun Γ' _ ↦ ?_
    by_cases hx : ∀ σ, σ ≠ μ → offP h x σ = 0
    · rw [ite_eq_right (not_not.2 hx), hol_lpathZ_of_line U hx, Units.val_one, LogM_one, smul_zero,
        smul_zero]
    · rw [ite_eq_left hx]; rfl
  unfold avgG avgZ Average.avg
  rw [ite_eq_left fun x Γ Γ' ↦ by rw [loop_eq_holZ]; exact hU ⟨x, Γ, Γ'⟩, hb]

/-- **`lem:central-bond` on the lattice `ℤ_n⁴`**, for the block size `L = 2h + 1` and the average of
`def:average`. -/
theorem exists_norm_centralBond_sub_one_le [NeZero N] {G : GaugeGroup N} {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) {h : ℕ} (hh : 1 ≤ h) :
    ∃ c₉ : ℝ, 0 < c₉ ∧ c₉ ≤ 1 / (4 * ((2 * h + 1 : ℕ) : ℝ) ^ 4) ∧
      ∀ {n : ℕ} [NeZero n], 4 * h + 2 ≤ n → ∀ (U V : Config N n), IsGField G U → IsGField G V →
      ∀ (y : Site n) (μ : Fin 4),
      (∀ ρ z, BondBc y h μ ρ z → (ρ, z) ≠ bZero y μ h → U ρ z = V ρ z) →
      ∀ ν : ℝ, ν ≤ c₉ → (∀ i : LoopIdx h, ‖((V.hol (idxLoop h y μ i) : GLN) : Mat) - 1‖ ≤ ν) →
      ∀ D : GLN, D = avgG (Average.InBall r) Average.logU U y μ h ((2 * h + 1 : ℕ) : ℤ) *
          (avgG (Average.InBall r) Average.logU V y μ h ((2 * h + 1 : ℕ) : ℤ))⁻¹ →
      ‖(D : Mat) - 1‖ ≤ c₉ →
      ‖((U μ (zc y μ h) * (V μ (zc y μ h))⁻¹ : GLN) : Mat) - 1‖ ≤
        Real.pi * ((2 * h + 1 : ℕ) : ℝ) ^ 4 * ‖(D : Mat) - 1‖ := by
  set Lr : ℝ := ((2 * h + 1 : ℕ) : ℝ) with hLr
  have hLr1 : 2 ≤ Lr := by rw [hLr]; exact_mod_cast (by omega)
  have hL3 : 1 ≤ Lr ^ 3 := one_le_pow₀ (by linarith only [hLr1])
  obtain ⟨c, hc0, hcr, H⟩ := exists_norm_sub_one_le hr (δ := (Lr ^ 3)⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ hL3)
  refine ⟨min c (1 / (4 * Lr ^ 4)), lt_min hc0 (by positivity), min_le_right _ _, ?_⟩
  intro n _ hn U V hU hV y μ hag ν hν hVν D hDdef hD
  have hνc := hν.trans (min_le_left _ _)
  have hDc := hD.trans (min_le_left _ _)
  have hν0 : 0 ≤ ν := (norm_nonneg _).trans (hVν (offLoops_nonempty hh μ).choose)
  have hrp := hr.pos
  -- the path `[c]`
  set P₁ : GLN := V.hol (segZ μ y (h : ℤ)) with hP₁
  set u₀ : GLN := U μ (zc y μ h)
  set v₀ : GLN := V μ (zc y μ h)
  set k : GLN := P₁ * (u₀ * v₀⁻¹) * P₁⁻¹ with hk
  have hzero : InM h (0 : Fin 4 → ℤ) := fun σ ↦ by rw [Pi.zero_apply]; omega
  have hsplit : ∀ Z : Config N n, Z.hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) =
      Z.hol (segZ μ y (h : ℤ)) * Z μ (zc y μ h) *
        Z.hol (segZ μ (ofs y (Pi.single μ ((h + 1 : ℕ) : ℤ))) (h : ℤ)) := fun Z ↦ by
    have ho : ∀ t : ℤ, ofs y (Pi.single μ t) = y + t • unit n μ := fun t ↦ by
      have := ofs_add_single y 0 μ t
      rwa [zero_add, LatticePaths.ofs_zero] at this
    rw [show ((2 * h + 1 : ℕ) : ℤ) = ((h : ℤ) + 1) + h by push_cast; ring, hol_segZ_add, hol_segZ_succ,
      ho, Nat.cast_succ]
    congr 2
    simp only [Config.val, ↓reduceIte]
    rw [← ho]; rfl
  have hne : ∀ i : ℕ, i ≠ h → (0 : Fin 4 → ℤ) + Pi.single μ (i : ℤ) ≠ Pi.single μ (h : ℤ) :=
    fun i hi e ↦ hi (by
      have := congrFun e μ
      rw [zero_add, Pi.single_eq_same, Pi.single_eq_same] at this
      exact_mod_cast this)
  have hp1 : U.hol (segZ μ y (h : ℤ)) = P₁ := by
    have := hol_segZ_congr (μ := μ) hn hag hzero (a := 0) (k := h) (by omega) fun i _ hi ↦
      hne i (by omega)
    rwa [zero_add, Nat.cast_zero, Pi.single_zero, LatticePaths.ofs_zero] at this
  have hp2 : U.hol (segZ μ (ofs y (Pi.single μ ((h + 1 : ℕ) : ℤ))) (h : ℤ)) =
      V.hol (segZ μ (ofs y (Pi.single μ ((h + 1 : ℕ) : ℤ))) (h : ℤ)) := by
    have := hol_segZ_congr (μ := μ) hn hag hzero (a := h + 1) (k := h) (by omega) fun i hi _ ↦
      hne i (by omega)
    rwa [zero_add] at this
  have hcU : U.hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) = k * V.hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) := by
    have hU' : U.hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) =
        P₁ * u₀ * V.hol (segZ μ (ofs y (Pi.single μ ((h + 1 : ℕ) : ℤ))) (h : ℤ)) := by
      rw [hsplit U, hp1, hp2]
    have hV' : V.hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) =
        P₁ * v₀ * V.hol (segZ μ (ofs y (Pi.single μ ((h + 1 : ℕ) : ℤ))) (h : ℤ)) := hsplit V
    rw [hU', hV', hk]; group
  -- the loops
  have hloop : ∀ i ∈ offLoops h μ, U.hol (idxLoop h y μ i) = V.hol (idxLoop h y μ i) * k⁻¹ := by
    intro i hi
    have hx : ¬ ∀ σ, σ ≠ μ → offP h i.1 σ = 0 := (Finset.mem_filter.1 hi).2
    have hl : ∀ Γ, (ordG h i.1 Γ).Nodup := fun Γ ↦ (ordG_perm h i.1 Γ).nodup_iff.2 (by decide)
    have hs : U.hol (segZ μ (ofs y (offP h i.1)) ((2 * h + 1 : ℕ) : ℤ)) =
        V.hol (segZ μ (ofs y (offP h i.1)) ((2 * h + 1 : ℕ) : ℤ)) := by
      have := hol_segZ_congr (μ := μ) hn hag (offP_inM h i.1) (a := 0) (k := 2 * h + 1) (by omega)
        fun j _ _ e ↦ hx fun σ hσ ↦ by
          have := congrFun e σ
          rwa [Pi.add_apply, Pi.single_eq_of_ne hσ, Pi.single_eq_of_ne hσ, add_zero] at this
      rwa [Nat.cast_zero, Pi.single_zero, add_zero] at this
    rw [idxLoop, hol_lpathZ, hol_lpathZ, hcU, hs,
      (hol_stair_congr hn hag (offP_inM h i.1) (hl i.2.1)).1,
      (hol_stair_congr hn hag (offP_inM h i.1) (hl i.2.2)).2, _root_.mul_inv_rev, mul_assoc _ _ k⁻¹]
  have hline : ∀ (Z : Config N n) (i : LoopIdx h), i ∉ offLoops h μ → Z.hol (idxLoop h y μ i) = 1 :=
    fun Z i hi ↦ hol_lpathZ_of_line Z (not_not.1 fun hx ↦ hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩))
      _ _ _
  have hkG : k ∈ G.carrier := by
    have hP := hV.hol_mem (segZ μ y (h : ℤ))
    exact G.carrier.mul_mem (G.carrier.mul_mem hP (G.carrier.mul_mem (hU _ _) (G.carrier.inv_mem (hV _ _))))
      (G.carrier.inv_mem hP)
  have hVin : ∀ i : LoopIdx h, Average.InBall r (V.hol (idxLoop h y μ i)) := fun i ↦
    (hVν i).trans (by linarith only [hνc, hcr, hrp])
  have hMV := avgG_eq_of_inBall (y := y) (μ := μ) V hVin
  set β' : Mat := ∑ i ∈ offLoops h μ, (loopWeight h i : ℂ) •
    (1 / Complex.I : ℂ) • LogM ((V.hol (idxLoop h y μ i) : GLN) : Mat) with hβ'
  have hkD : ‖((u₀ * v₀⁻¹ : GLN) : Mat) - 1‖ = ‖(k : Mat) - 1‖ :=
    (norm_Ad_sub_one (G.unitary _ (hV.hol_mem _))).symm
  have hwsum := sum_loopWeight_offLoops h μ
  have hW : ∀ i, V.hol (idxLoop h y μ i) ∈ G.carrier := fun i ↦ hV.hol_mem _
  have havg : ∀ Z : Config N n, IsGField G Z →
      avgG (Average.InBall r) Average.logU Z y μ h ((2 * h + 1 : ℕ) : ℤ) ∈ G.carrier := fun Z hZ ↦
    GaugeGroup.avg_logU_mem hG hr _ _ _ _ (fun _ _ ↦ hZ.hol_mem _) (fun _ ↦ hZ.hol_mem _)
      (fun _ _ ↦ hZ.hol_mem _) (hZ.hol_mem _)
  have hDG : D ∈ G.carrier := by
    rw [hDdef]; exact G.carrier.mul_mem (havg U hU) (G.carrier.inv_mem (havg V hV))
  have hDeq : avgG (Average.InBall r) Average.logU U y μ h ((2 * h + 1 : ℕ) : ℤ) =
      D * expU (Complex.I • β') * V.hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) := by
    rw [mul_assoc, ← hMV, hDdef, inv_mul_cancel_right]
  -- the loops of `U` lie in the ball
  have hUin : ∀ i : LoopIdx h, Average.InBall r (U.hol (idxLoop h y μ i)) := by
    by_contra hcon
    have hMU : avgG (Average.InBall r) Average.logU U y μ h ((2 * h + 1 : ℕ) : ℤ) =
        U.hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) := by
      unfold avgG avgZ Average.avg
      rw [ite_eq_right]
      intro hall
      refine hcon fun i ↦ ?_
      have := hall i.1 i.2.1 i.2.2
      rwa [loop_eq_holZ] at this
    have hkeq : k = D * expU (Complex.I • β') := by
      rw [hMU, hcU] at hDeq; exact mul_right_cancel hDeq
    have hBh := fun i (_ : i ∈ offLoops h μ) ↦ exponent hr (hW i) (hVin i)
    have hβ'n : ‖β'‖ ≤ 2 * ν := by
      have := norm_sum_smul_sub_le (g := 0) (fun i _ ↦ loopWeight_nonneg h i) hwsum (by positivity)
        (by linarith only [hν0] : 0 ≤ 2 * ν)
        (f := fun i ↦ (1 / Complex.I : ℂ) • LogM ((V.hol (idxLoop h y μ i) : GLN) : Mat)) fun i hi ↦ by
          rw [sub_zero]; exact (hBh i hi).2.2.1.trans (by linarith only [hVν i])
      rwa [smul_zero, sub_zero] at this
    have hβ'h : β'.IsHermitian := isHermitian_sum_smul fun i hi ↦ (hBh i hi).1
    have hE : ‖exp (Complex.I • β') - 1‖ ≤ 2 * ν :=
      (ChartBounds.chart_iii hβ'h (hβ'n.trans
        (by linarith only [hνc, hcr, hr.lt_one, Real.pi_gt_three]))).1.trans hβ'n
    have hk1 : ‖(k : Mat) - 1‖ ≤ c + 2 * ν := by
      have e : (k : Mat) - 1 = ((D : Mat) - 1) * exp (Complex.I • β') + (exp (Complex.I • β') - 1) := by
        rw [hkeq, Units.val_mul, expU_val]; noncomm_ring
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ hE)
      rw [CStarRing.norm_mul_mem_unitary _ (exp_I_mem_unitary hβ'h)]; exact hDc
    refine hcon fun i ↦ ?_
    by_cases hi : i ∈ offLoops h μ
    · have hku : ((k⁻¹ : GLN) : Mat) ∈ unitary Mat := G.unitary _ (G.carrier.inv_mem hkG)
      have e : ((U.hol (idxLoop h y μ i) : GLN) : Mat) - 1 =
          (((V.hol (idxLoop h y μ i) : GLN) : Mat) - 1 - ((k : Mat) - 1)) * ((k⁻¹ : GLN) : Mat) := by
        rw [hloop i hi, Units.val_mul, sub_sub_sub_cancel_right, sub_mul, Units.mul_inv]
      show ‖((U.hol (idxLoop h y μ i) : GLN) : Mat) - 1‖ ≤ r
      rw [e, CStarRing.norm_mul_mem_unitary _ hku]
      refine (norm_sub_le _ _).trans ?_
      linarith only [hVν i, hk1, hνc, hcr, hrp]
    · show ‖((U.hol (idxLoop h y μ i) : GLN) : Mat) - 1‖ ≤ r
      rw [hline U i hi, Units.val_one, sub_self, norm_zero]; exact hrp.le
  -- the equation
  have hMU := avgG_eq_of_inBall (y := y) (μ := μ) U hUin
  have heq : exp (Complex.I • ∑ i ∈ offLoops h μ, (loopWeight h i : ℂ) •
      (1 / Complex.I : ℂ) • LogM ((V.hol (idxLoop h y μ i) * k⁻¹ : GLN) : Mat)) * (k : Mat) =
      (D : Mat) * exp (Complex.I • β') := by
    have h1 : expU (Complex.I • ∑ i ∈ offLoops h μ, (loopWeight h i : ℂ) •
        (1 / Complex.I : ℂ) • LogM ((U.hol (idxLoop h y μ i) : GLN) : Mat)) * k =
        D * expU (Complex.I • β') := by
      rw [hMU, hcU, ← mul_assoc] at hDeq; exact mul_right_cancel hDeq
    have h2 := congrArg Units.val h1
    rw [Units.val_mul _ k, Units.val_mul D, expU_val, expU_val] at h2
    rw [← h2]
    congr 3
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hloop i hi]
  have hfin := H (offLoops h μ) (loopWeight h) (fun i ↦ V.hol (idxLoop h y μ i)) k D
    (offLoops_nonempty hh μ) (fun i _ ↦ loopWeight_nonneg h i) hwsum (fun i _ ↦ hW i) hkG hDG ν hνc hDc
    (fun i _ ↦ hVν i) (fun i hi ↦ by rw [← hloop i hi]; exact hUin i) heq
  rw [hkD]
  refine hfin.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [div_inv_eq_mul]
  have h5 : 2 * Lr ^ 3 ≤ Lr ^ 4 := by
    rw [pow_succ' Lr 3]; exact mul_le_mul_of_nonneg_right hLr1 (by positivity)
  linarith only [mul_le_mul_of_nonneg_left h5 Real.pi_pos.le]

end Paths

end CentralBond

open BlockPaths AverageHolo RetainedUnit in
/-- **`lem:central-bond`** (Core): for an odd `L > 1` there is a number `c₉ ∈ (0, ¼L⁻⁴]`, which
depends on `L` and `G` (with `r_G`) only, with the following property.  Let `c = (μ, y)` be a bond
of the lattice with `m ≥ 2` sites per side, `b₀(c)` its central bond, and `U`, `V` gauge fields
which are equal on every bond of `B¹(c)` other than `b₀(c)`.  If `‖V(ℓ) - 1‖ ≤ ν ≤ c₉` for every
loop `ℓ` of `c`, and `ϱ = ‖M(U)(c) M(V)(c)⁻¹ - 1‖ ≤ c₉`, then
`‖U(b₀) V(b₀)⁻¹ - 1‖ ≤ π L⁴ ϱ`. -/
theorem exists_centralBond [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) {L : ℕ} (hL : Odd L) (hL1 : 1 < L) :
    ∃ c₉ : ℝ, 0 < c₉ ∧ c₉ ≤ 1 / (4 * (L : ℝ) ^ 4) ∧
      ∀ {m : ℕ} [NeZero (L * m)], 2 ≤ m → ∀ (U V : GField G (L * m)) (c : Fin 4 × Site m),
      (∀ ρ z, BondBc (scaleSite L c.2) (L / 2) c.1 ρ z → (ρ, z) ≠ unitCentralBond L c →
        U ρ z = V ρ z) →
      ∀ ν : ℝ, ν ≤ c₉ →
      (∀ (x : Pts (L / 2)) (Γ Γ' : Ords (offP (L / 2) x)),
        ‖((V.toConfig.hol (lpathZ (scaleSite L c.2) c.1 (L : ℤ) (offP (L / 2)) (ordG (L / 2)) x Γ Γ') :
          GLN) : Mat) - 1‖ ≤ ν) →
      ‖((blockAverage G hr L U c.1 c.2 * (blockAverage G hr L V c.1 c.2)⁻¹ : G.carrier) : GLN).val - 1‖
        ≤ c₉ →
      ‖((U c.1 (unitCentralBond L c).2 * (V c.1 (unitCentralBond L c).2)⁻¹ : G.carrier) : GLN).val - 1‖
        ≤ Real.pi * (L : ℝ) ^ 4 *
          ‖((blockAverage G hr L U c.1 c.2 * (blockAverage G hr L V c.1 c.2)⁻¹ :
            G.carrier) : GLN).val - 1‖ := by
  obtain ⟨h, rfl⟩ := hL
  have hh : (2 * h + 1) / 2 = h := by omega
  obtain ⟨c₉, h0, h1, H⟩ := CentralBond.exists_norm_centralBond_sub_one_le hr G.lieInput_of_compactSpace
    (h := h) (by omega)
  refine ⟨c₉, h0, h1, ?_⟩
  intro m _ hm U V c hag ν hν hV hD
  rw [unitCentralBond_eq_bZero] at hag ⊢
  rw [hh] at hag hV ⊢
  have hb : ∀ Z : GField G ((2 * h + 1) * m), ((blockAverage G hr (2 * h + 1) Z c.1 c.2 : G.carrier) : GLN) =
      avgG (Average.InBall r) Average.logU Z.toConfig (scaleSite (2 * h + 1) c.2) c.1 h
        ((2 * h + 1 : ℕ) : ℤ) := fun Z ↦ by
    rw [coe_blockAverage_apply, Config.blockAverage_eq_avgG, hh]
  have hn : 4 * h + 2 ≤ (2 * h + 1) * m := by
    calc 4 * h + 2 = (2 * h + 1) * 2 := by ring
      _ ≤ (2 * h + 1) * m := Nat.mul_le_mul_left _ hm
  exact H hn U.toConfig V.toConfig U.isGField_toConfig V.isGField_toConfig (scaleSite (2 * h + 1) c.2) c.1
    (fun ρ z hz hne ↦ congrArg Subtype.val (hag ρ z hz hne)) ν hν (fun i ↦ hV i.1 i.2.1 i.2.2) _
    (by rw [← hb, ← hb]; rfl) hD

end CoreLean.WilsonLoop
