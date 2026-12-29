module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.SumSMul
public import CoreLean.WilsonLoop.GaugeGroup.ExpUnitary
public import CoreLean.WilsonLoop.GaugeGroup.LogarithmLipschitz
public import CoreLean.WilsonLoop.Proof.BlockAverage

/-!
# The equation of the central bond

The step of Core `lem:central-bond` which concerns matrices of the gauge group only.  The average
of a bond `c` (`def:average`) at a field `U` which differs from a field `Ũ` on the central bond
`b_0` of `c` alone is `M(U)(c) = e^{iβ} k Ũ([c])`, where `k` is conjugate to `U(b_0) Ũ(b_0)⁻¹`, and
`β` is the mean of `(1/i) log (w_ℓ k⁻¹)` over the loops `ℓ`, `w_ℓ = Ũ(ℓ)`, with weights whose sum is
`1 - q < 1`; and `M(Ũ)(c) = e^{iβ̃} Ũ([c])` with the mean `β̃` of `(1/i) log w_ℓ`.  So `k` solves
the equation `e^{iβ} k = D e^{iβ̃}` (`eq:central-equation`) with `D = M(U)(c) M(Ũ)(c)⁻¹`, and

`‖k - 1‖ ≤ (π/q) ‖D - 1‖`

when the `w_ℓ` and `D` are close to `1`, although `k` is not assumed to be close to `1`.

## Main definitions

* `CoreLean.Average.meanLog`: the mean `Σ_ℓ p_ℓ (1/i) log v_ℓ` of `eq:average-exponent` for a
  finite family of loops with real weights.
* `CoreLean.Average.IsCentralEquationData`: the data `p`, `w`, `k` of the equation, with `w_ℓ`
  within `c` of `1`.

## Main statements

* `CoreLean.Average.IsCentralEquationData.norm_meanLog_sub_smul_le`: `β` is close to `(1 - q) A`
  for the logarithm `A` of any one of the `w_ℓ k⁻¹`.
* `CoreLean.Average.IsCentralEquationData.norm_meanLog_sub_meanLog_sub_smul_le`: `β` is close to
  `β̃ + (1 - q) A` for the logarithm `A` of `k⁻¹`.
* `CoreLean.GaugeGroup.IsLogRadius.exists_norm_sub_one_le_of_meanLog`: the bound above.

## Implementation notes

The proof differs from the Core's in its first step, which shows that `k` is close to `1`.  The Core
bounds the spectrum of `k` through that of `e^{iβ}`, and uses the principal logarithm on the
unitary matrices whose spectrum is away from `-1` (upstream's `CoreLean.CentralBond`).  Here, as `U`
lies in `𝒪_c`, every `w_ℓ k⁻¹` lies in the ball of radius `r_G < 1`, on which the series of the
logarithm is Lipschitz, so that `β` is close to `(1 - q) (1/i) log (w_{ℓ₀} k⁻¹)` for one loop `ℓ₀`,
and `‖e^{i(1-q)A} - e^{iA}‖ = ‖e^{iqA} - 1‖ ≥ (2/π) q ‖A‖`.

## References

* Core (`BALABAN_CORE.tex`), `lem:central-bond`, `eq:central-equation`, `lem:logarithm`,
  `lem:product`.
-/

@[expose] public section

open Matrix NormedSpace

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Average LatticePaths

/-! ### The mean of the logarithms of a family -/

section MeanLog

variable {ι : Type*} (T : Finset ι) (p : ι → ℝ)

/-- The mean `Σ_{ℓ ∈ T} p_ℓ (1/i) log v_ℓ` of the exponents of a finite family of matrices with the
real weights `p`: the matrix `β` of `eq:average-exponent` for the loops of `T`. -/
def Average.meanLog (v : ι → GLN) : Mat := ∑ i ∈ T, p i • ((1 / Complex.I : ℂ) • logU (v i))

variable {G : GaugeGroup N} {r : ℝ} {T p}

/-- The mean of the exponents is self-adjoint. -/
theorem GaugeGroup.IsLogRadius.isSelfAdjoint_meanLog (hr : G.IsLogRadius r) {v : ι → GLN}
    (hv : ∀ i ∈ T, v i ∈ G.carrier) (hv₁ : ∀ i ∈ T, InBall r (v i)) :
    IsSelfAdjoint (meanLog T p v) :=
  isSelfAdjoint_sum _ fun i hi ↦
    (IsSelfAdjoint.all (p i)).smul (hr.isSelfAdjoint_smul_logM (hv i hi) (hv₁ i hi))

/-- `‖(1/i) log W‖ ≤ 2 δ` for `W ∈ G` within `δ ≤ r_G` of `1` (`lem:logarithm`(iii)). -/
theorem GaugeGroup.IsLogRadius.norm_smul_logU_le (hr : G.IsLogRadius r) {W : GLN}
    (hW : W ∈ G.carrier) {δ : ℝ} (hδ : δ ≤ r) (hW₁ : InBall δ W) :
    ‖(1 / Complex.I : ℂ) • logU W‖ ≤ 2 * δ := by
  refine (hr.norm_smul_logM_le hW (hW₁.trans hδ)).trans ?_
  have h₁ : ‖(W : Mat) - 1‖ ≤ δ := hW₁
  nlinarith [Real.pi_lt_four, Real.pi_pos, norm_nonneg ((W : Mat) - 1)]

end MeanLog

/-! ### The data of the equation -/

namespace Average

/-- **The data of the equation of the central bond** (Core, the proof of `lem:central-bond`):
nonnegative weights `p_ℓ`, `ℓ ∈ T`, of the sum `1 - q`, matrices `w_ℓ ∈ G` within `c ≤ r_G` of `1`,
which are the loops of the field `Ũ`, and an element `k ∈ G`, the conjugate of `U(b_0) Ũ(b_0)⁻¹`,
of which no smallness is asked.  The exponents of the averages of the two fields are
`β = meanLog T p (w · k⁻¹)` and `β̃ = meanLog T p w`. -/
structure IsCentralEquationData (G : GaugeGroup N) (r q c : ℝ) {ι : Type*} (T : Finset ι)
    (p : ι → ℝ) (w : ι → GLN) (k : GLN) : Prop where
  /-- The weights are nonnegative. -/
  weight_nonneg : ∀ i ∈ T, 0 ≤ p i
  /-- The weights have the sum `1 - q`. -/
  sum_weight : ∑ i ∈ T, p i = 1 - q
  /-- The `w_ℓ` lie in `G`. -/
  mem : ∀ i ∈ T, w i ∈ G.carrier
  /-- `k` lies in `G`. -/
  mem_right : k ∈ G.carrier
  /-- `c` is nonnegative (which the other conditions give if `T` is nonempty). -/
  nonneg : 0 ≤ c
  /-- `c ≤ r_G`. -/
  le_radius : c ≤ r
  /-- The `w_ℓ` lie within `c` of `1`. -/
  inBall : ∀ i ∈ T, InBall c (w i)

namespace IsCentralEquationData

variable {G : GaugeGroup N} {r q c : ℝ} {ι : Type*} {T : Finset ι} {p : ι → ℝ}
  {w : ι → (Matrix (Fin N) (Fin N) ℂ)ˣ} {k : (Matrix (Fin N) (Fin N) ℂ)ˣ}

theorem q_le_one (h : IsCentralEquationData G r q c T p w k) : q ≤ 1 := by
  linarith [Finset.sum_nonneg h.weight_nonneg, h.sum_weight]

theorem isU_right (h : IsCentralEquationData G r q c T p w k) : IsU k := G.unitary k h.mem_right

theorem mul_inv_mem (h : IsCentralEquationData G r q c T p w k) {i : ι} (hi : i ∈ T) :
    w i * k⁻¹ ∈ G.carrier :=
  G.carrier.mul_mem (h.mem i hi) (G.carrier.inv_mem h.mem_right)

/-- The exponent `β̃` of the average of `Ũ` is self-adjoint. -/
theorem isSelfAdjoint_meanLog (h : IsCentralEquationData G r q c T p w k) (hr : G.IsLogRadius r) :
    IsSelfAdjoint (meanLog T p w) :=
  hr.isSelfAdjoint_meanLog h.mem fun i hi ↦ (h.inBall i hi).trans h.le_radius

/-- The exponent `β` of the average of `U` is self-adjoint, if its loops `w_ℓ k⁻¹` lie in the ball
of radius `r_G`. -/
theorem isSelfAdjoint_meanLog_mul_inv (h : IsCentralEquationData G r q c T p w k)
    (hr : G.IsLogRadius r) (hwk : ∀ i ∈ T, InBall r (w i * k⁻¹)) :
    IsSelfAdjoint (meanLog T p fun i ↦ w i * k⁻¹) :=
  hr.isSelfAdjoint_meanLog (v := fun i ↦ w i * k⁻¹) (fun _ ↦ h.mul_inv_mem) hwk

/-- `‖β̃‖ ≤ 2 c`. -/
theorem norm_meanLog_le (h : IsCentralEquationData G r q c T p w k) (hr : G.IsLogRadius r)
    (hq : 0 ≤ q) : ‖meanLog T p w‖ ≤ 2 * c := by
  have h₁ := Finset.norm_sum_smul_sub_smul_le h.weight_nonneg
    (f := fun i ↦ (1 / Complex.I : ℂ) • logU (w i)) (a := 0) (δ := 2 * c) fun i hi ↦ by
      rw [sub_zero]
      exact hr.norm_smul_logU_le (h.mem i hi) h.le_radius (h.inBall i hi)
  rw [smul_zero, sub_zero, h.sum_weight] at h₁
  exact h₁.trans (by nlinarith [h.nonneg])

/-- `‖e^{iβ̃} - 1‖ ≤ 2 c`. -/
theorem norm_expU_meanLog_sub_one_le (h : IsCentralEquationData G r q c T p w k)
    (hr : G.IsLogRadius r) (hq : 0 ≤ q) :
    ‖(expU (Complex.I • meanLog T p w) : Mat) - 1‖ ≤ 2 * c :=
  (norm_expU_I_smul_sub_one_le (h.isSelfAdjoint_meanLog hr)).trans (h.norm_meanLog_le hr hq)

/-- The matrices `w_ℓ k⁻¹` lie within `c` of `k⁻¹`. -/
theorem norm_mul_inv_sub_inv_le (h : IsCentralEquationData G r q c T p w k) {i : ι} (hi : i ∈ T) :
    ‖((w i * k⁻¹ : GLN) : Mat) - k⁻¹.val‖ ≤ c := by
  rw [Units.val_mul, ← sub_one_mul, CStarRing.norm_mul_mem_unitary _ h.isU_right.inv]
  exact h.inBall i hi

/-- **`β` is close to `(1 - q) A`** for the logarithm `A` of any one of the loops `w_ℓ k⁻¹`: these
loops lie within `2 c` of each other, in the ball of radius `r_G`, on which the logarithm has the
Lipschitz constant `K`. -/
theorem norm_meanLog_sub_smul_le (h : IsCentralEquationData G r q c T p w k) (hq : 0 ≤ q)
    {K : NNReal} (hK : LipschitzOnWith K (LogM (N := N)) (Metric.closedBall 1 r))
    (hwk : ∀ i ∈ T, InBall r (w i * k⁻¹)) {j : ι} (hj : j ∈ T) :
    ‖(meanLog T p fun i ↦ w i * k⁻¹) - (1 - q) • ((1 / Complex.I : ℂ) • logU (w j * k⁻¹))‖ ≤
      K * (2 * c) := by
  rw [← h.sum_weight]
  refine (Finset.norm_sum_smul_sub_smul_le h.weight_nonneg (δ := K * (2 * c))
    fun i hi ↦ ?_).trans ?_
  · rw [← smul_sub, norm_smul, one_div, norm_inv, Complex.norm_I, inv_one, one_mul]
    refine (hK.norm_sub_le (mem_closedBall_iff_norm.2 (hwk i hi))
      (mem_closedBall_iff_norm.2 (hwk j hj))).trans ?_
    gcongr
    calc _ ≤ ‖((w i * k⁻¹ : GLN) : Mat) - k⁻¹.val‖ + ‖((w j * k⁻¹ : GLN) : Mat) - k⁻¹.val‖ :=
          (norm_sub_le_norm_sub_add_norm_sub _ k⁻¹.val _).trans_eq (by rw [norm_sub_rev k⁻¹.val])
      _ ≤ _ := by linarith [h.norm_mul_inv_sub_inv_le hi, h.norm_mul_inv_sub_inv_le hj]
  · rw [h.sum_weight]
    have : 0 ≤ (K : ℝ) * (2 * c) := by have := h.nonneg; positivity
    nlinarith

/-- **`β` is close to `β̃ + (1 - q) A`** for the logarithm `A` of `k⁻¹`, if `k` is close to `1`:
`(1/i) log (w_ℓ k⁻¹) = Ψ((1/i) log w_ℓ, A)` (`lem:product` of the Core). -/
theorem norm_meanLog_sub_meanLog_sub_smul_le (h : IsCentralEquationData G r q c T p w k)
    (hr : G.IsLogRadius r) (hq : 0 ≤ q) (hc : c ≤ 1 / 64) (hkr : InBall r k⁻¹)
    (hA : ‖(1 / Complex.I : ℂ) • logU k⁻¹‖ ≤ 1 / 64) :
    ‖(meanLog T p fun i ↦ w i * k⁻¹) - meanLog T p w -
      (1 - q) • ((1 / Complex.I : ℂ) • logU k⁻¹)‖ ≤
        512 * c * ‖(1 / Complex.I : ℂ) • logU k⁻¹‖ := by
  set A : Mat := (1 / Complex.I : ℂ) • logU k⁻¹
  have hc₀ := h.nonneg
  have e : (meanLog T p fun i ↦ w i * k⁻¹) - meanLog T p w = ∑ i ∈ T, p i •
      ((1 / Complex.I : ℂ) • logU (w i * k⁻¹) - (1 / Complex.I : ℂ) • logU (w i)) := by
    simp only [meanLog, smul_sub, Finset.sum_sub_distrib]
  rw [e, ← h.sum_weight]
  refine (Finset.norm_sum_smul_sub_smul_le h.weight_nonneg (δ := 512 * c * ‖A‖)
    fun i hi ↦ ?_).trans ?_
  · have hX : ‖(1 / Complex.I : ℂ) • logU (w i)‖ ≤ 2 * c :=
      hr.norm_smul_logU_le (h.mem i hi) h.le_radius (h.inBall i hi)
    have hexp : ∀ W : GLN, InBall r W →
        expU (Complex.I • ((1 / Complex.I : ℂ) • logU W)) = W := fun W hW ↦
      expU_I_smul_logM (lt_of_le_of_lt hW hr.lt_one)
    have hψ : (1 / Complex.I : ℂ) • logU (w i * k⁻¹) =
        psi ((1 / Complex.I : ℂ) • logU (w i)) A := by
      rw [psi_eq_Log, ← expU_val, ← expU_val, ← Units.val_mul, hexp _ hkr,
        hexp _ ((h.inBall i hi).trans h.le_radius), one_div]
      rfl
    rw [hψ]
    refine (norm_psi_sub_add_le (by linarith) (by linarith)).trans ?_
    nlinarith [norm_nonneg A]
  · rw [h.sum_weight]
    have : 0 ≤ 512 * c * ‖A‖ := by positivity
    nlinarith

end IsCentralEquationData

end Average

/-! ### The bounds of `k` -/

namespace GaugeGroup.IsLogRadius

variable {G : GaugeGroup N} {r q c : ℝ} {ι : Type*} {T : Finset ι} {p : ι → ℝ}
  {w : ι → (Matrix (Fin N) (Fin N) ℂ)ˣ} {k : (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **`k` is close to `1`**: the first bound in the proof of `lem:central-bond`.  If all `w_ℓ k⁻¹`
lie in the ball of radius `r_G`, on which the logarithm has the Lipschitz constant `K`, and
`e^{iβ} k = D e^{iβ̃}` with `‖D - 1‖ ≤ c`, then `‖k - 1‖ ≤ ((4 K + 8)/q + 1) c`. -/
theorem norm_sub_one_le_of_meanLog (hr : G.IsLogRadius r)
    (h : IsCentralEquationData G r q c T p w k) {K : NNReal}
    (hK : LipschitzOnWith K (LogM (N := N)) (Metric.closedBall 1 r)) (hq : 0 < q)
    (hT : T.Nonempty) (hwk : ∀ i ∈ T, InBall r (w i * k⁻¹))
    (hD : ‖((expU (Complex.I • meanLog T p fun i ↦ w i * k⁻¹) * k *
      (expU (Complex.I • meanLog T p w))⁻¹ : GLN) : Mat) - 1‖ ≤ c) :
    ‖(k : Mat) - 1‖ ≤ ((4 * K + 8) / q + 1) * c := by
  have hc₀ := h.nonneg
  have hkU := h.isU_right
  have hβ := h.isSelfAdjoint_meanLog_mul_inv hr hwk
  have hE := isU_expU_I_smul (h.isSelfAdjoint_meanLog hr)
  -- the logarithm `A` of one of the matrices `w_ℓ k⁻¹`
  obtain ⟨j, hj⟩ := hT
  have hβA := h.norm_meanLog_sub_smul_le hq.le hK hwk hj
  set β := meanLog T p fun i ↦ w i * k⁻¹
  set A : Mat := (1 / Complex.I : ℂ) • logU (w j * k⁻¹) with hAdef
  have hA : IsSelfAdjoint A := hr.isSelfAdjoint_smul_logM (h.mul_inv_mem hj) (hwk j hj)
  have hexpA : expU (Complex.I • A) = w j * k⁻¹ :=
    expU_I_smul_logM (lt_of_le_of_lt (hwk j hj) hr.lt_one)
  have hAπ : ‖A‖ ≤ Real.pi :=
    (hr.norm_smul_logU_le (h.mul_inv_mem hj) le_rfl (hwk j hj)).trans
      (by linarith [hr.lt_one, Real.pi_gt_three])
  -- `e^{iβ}` is close to `k⁻¹`, hence to `e^{iA}`
  have hβk : ‖(expU (Complex.I • β) : Mat) - k⁻¹.val‖ ≤ 3 * c := by
    have h₂ := norm_mul_sub_one_le (h := expU (Complex.I • meanLog T p w))
      (((isU_expU_I_smul hβ).mul hkU).mul hE.inv)
    rw [inv_mul_cancel_right] at h₂
    calc _ = ‖((expU (Complex.I • β) * k : GLN) : Mat) - 1‖ := by
          rw [← CStarRing.norm_mul_mem_unitary (_ - _) hkU, sub_mul, Units.inv_mul, Units.val_mul]
      _ ≤ _ := by linarith [h.norm_expU_meanLog_sub_one_le hr hq.le]
  have hA' : q * ‖A‖ ≤ (4 * K + 8) * c := by
    refine (mul_norm_le_norm_expU_sub_expU hA hAπ hq.le h.q_le_one).trans ?_
    have h₁ := norm_expU_sub_expU_le ((IsSelfAdjoint.all (1 - q)).smul hA) hβ
    rw [norm_sub_rev] at hβA
    have h₂ : ‖(expU (Complex.I • ((1 - q) • A)) : Mat) - expU (Complex.I • A)‖ ≤
        K * (2 * c) + 4 * c := by
      calc _ ≤ ‖(expU (Complex.I • ((1 - q) • A)) : Mat) - expU (Complex.I • β)‖ +
            ‖(expU (Complex.I • β) : Mat) - k⁻¹.val‖ + ‖k⁻¹.val - (expU (Complex.I • A) : Mat)‖ :=
            (norm_sub_le_norm_sub_add_norm_sub _ k⁻¹.val _).trans
              (by gcongr; exact norm_sub_le_norm_sub_add_norm_sub _ _ _)
        _ ≤ _ := by
          rw [hexpA, norm_sub_rev k⁻¹.val]
          linarith [h.norm_mul_inv_sub_inv_le hj]
    have : 0 ≤ (K : ℝ) * (2 * c) + 4 * c := by positivity
    nlinarith [Real.pi_lt_four, Real.pi_pos, norm_nonneg
      ((expU (Complex.I • ((1 - q) • A)) : Mat) - expU (Complex.I • A))]
  -- the bound of `k⁻¹ - 1`
  rw [← norm_inv_sub_one' hkU]
  have h₁ := norm_expU_I_smul_sub_one_le hA
  rw [hexpA] at h₁
  have h₂ : ‖A‖ ≤ (4 * K + 8) / q * c := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hq]; linarith
  calc _ ≤ ‖k⁻¹.val - ((w j * k⁻¹ : GLN) : Mat)‖ + ‖((w j * k⁻¹ : GLN) : Mat) - 1‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by rw [norm_sub_rev]; linarith [h.norm_mul_inv_sub_inv_le hj]

/-- **The bound of `k`**: the second bound in the proof of `lem:central-bond`.  If the `w_ℓ` lie
within `c ≤ q/4096` of `1` and `k` within `1/128` of `1`, and `D = e^{iβ} k e^{-iβ̃}`, then
`‖k - 1‖ ≤ (π/q) ‖D - 1‖`. -/
theorem norm_sub_one_le_mul_of_meanLog (hr : G.IsLogRadius r)
    (h : IsCentralEquationData G r q c T p w k) (hq : 0 < q) (hcq : c ≤ q / 4096)
    (hwk : ∀ i ∈ T, InBall r (w i * k⁻¹)) (hkr : InBall r k) (hk₁ : ‖(k : Mat) - 1‖ ≤ 1 / 128) :
    ‖(k : Mat) - 1‖ ≤ Real.pi / q * ‖((expU (Complex.I • meanLog T p fun i ↦ w i * k⁻¹) * k *
      (expU (Complex.I • meanLog T p w))⁻¹ : GLN) : Mat) - 1‖ := by
  have hc₀ := h.nonneg
  have hq₁ := h.q_le_one
  have hkG' := G.carrier.inv_mem h.mem_right
  have hβ := h.isSelfAdjoint_meanLog_mul_inv hr hwk
  have hβ' := h.isSelfAdjoint_meanLog hr
  have hβ'c := h.norm_meanLog_le hr hq.le
  -- the logarithm `A` of `k⁻¹`
  have hkn : ‖(k⁻¹.val : Mat) - 1‖ = ‖(k : Mat) - 1‖ := norm_inv_sub_one' h.isU_right
  have hkr' : InBall r k⁻¹ := by rw [InBall, hkn]; exact hkr
  have hA₁ : ‖(1 / Complex.I : ℂ) • logU k⁻¹‖ ≤ 1 / 64 := by
    refine (hr.norm_smul_logM_le hkG' hkr').trans ?_
    rw [hkn]
    nlinarith [Real.pi_lt_four, Real.pi_pos, norm_nonneg ((k : Mat) - 1)]
  have hβA := h.norm_meanLog_sub_meanLog_sub_smul_le hr hq.le (by linarith) hkr' hA₁
  set β := meanLog T p fun i ↦ w i * k⁻¹
  set β' := meanLog T p w
  set A : Mat := (1 / Complex.I : ℂ) • logU k⁻¹
  have hA : IsSelfAdjoint A := hr.isSelfAdjoint_smul_logM hkG' hkr'
  have hexpA : expU (Complex.I • A) = k⁻¹ := expU_I_smul_logM (lt_of_le_of_lt hkr' hr.lt_one)
  have hkA : ‖(k : Mat) - 1‖ ≤ ‖A‖ := by
    have h₁ := norm_expU_I_smul_sub_one_le hA
    rwa [hexpA, hkn] at h₁
  -- `e^{iβ}` against `e^{iβ̃} e^{i(1-q)A}`
  have hqA : IsSelfAdjoint ((1 - q) • A) := (IsSelfAdjoint.all (1 - q)).smul hA
  have hqA₁ : ‖(1 - q) • A‖ ≤ ‖A‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith [norm_nonneg A]
  have h₁ := norm_expU_sub_expU_mul_expU_le hβ' hqA hβ (by linarith) (by linarith)
  have h₂ := mul_norm_le_norm_expU_sub_expU hA (by linarith [Real.pi_gt_three]) hq.le hq₁
  have hE := isU_expU_I_smul hβ'
  -- `‖D - 1‖ = ‖e^{iβ} - e^{iβ̃} e^{iA}‖`
  set D := ‖((expU (Complex.I • β) * k * (expU (Complex.I • β'))⁻¹ : GLN) : Mat) - 1‖ with hDdef
  have hDeq : D = ‖(expU (Complex.I • β) : Mat) -
      (expU (Complex.I • β') * expU (Complex.I • A) : GLN)‖ := by
    rw [hDdef, ← CStarRing.norm_mul_mem_unitary (_ - _) (hE.mul (isU_expU_I_smul hA)), sub_mul,
      one_mul, ← Units.val_mul, hexpA]
    congr 3
    group
  have h₃ : ‖(expU (Complex.I • ((1 - q) • A)) : Mat) - expU (Complex.I • A)‖ ≤
      D + 1024 * c * ‖A‖ := by
    rw [hDeq]
    have e : ‖(expU (Complex.I • ((1 - q) • A)) : Mat) - expU (Complex.I • A)‖ =
        ‖((expU (Complex.I • β') * expU (Complex.I • ((1 - q) • A)) : GLN) : Mat) -
          (expU (Complex.I • β') * expU (Complex.I • A) : GLN)‖ := by
      rw [Units.val_mul, Units.val_mul, ← mul_sub, CStarRing.norm_mem_unitary_mul _ hE]
    rw [e]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (expU (Complex.I • β) : Mat) _).trans ?_
    rw [norm_sub_rev, add_comm]
    gcongr
    refine h₁.trans ?_
    have : ‖β'‖ * ‖(1 - q) • A‖ ≤ 2 * c * ‖A‖ := by gcongr
    linarith
  refine hkA.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hq]
  -- `1024 c ≤ q/4 ≤ q/π`
  have h₄ : Real.pi / 2 * (1024 * c * ‖A‖) ≤ q * ‖A‖ / 2 := by
    have : Real.pi * c ≤ q / 1024 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    nlinarith [norm_nonneg A]
  nlinarith [mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ Real.pi / 2)]

/-- If `M = k`, as `eq:average` has it when a loop leaves the ball of radius `r_G`, and
`‖M e^{-iβ̃} - 1‖ ≤ c ≤ r_G/4`, then all loops `w_ℓ k⁻¹` lie in this ball after all. -/
theorem inBall_mul_inv_of_norm_le (hr : G.IsLogRadius r)
    (h : IsCentralEquationData G r q c T p w k) (hq : 0 ≤ q) (hcr : c ≤ r / 4)
    (hD : ‖((k * (expU (Complex.I • meanLog T p w))⁻¹ : GLN) : Mat) - 1‖ ≤ c) :
    ∀ i ∈ T, InBall r (w i * k⁻¹) := fun i hi ↦ by
  have hE := isU_expU_I_smul (h.isSelfAdjoint_meanLog hr)
  have h₃ := norm_mul_sub_one_le (h := expU (Complex.I • meanLog T p w)) (h.isU_right.mul hE.inv)
  rw [inv_mul_cancel_right] at h₃
  have h₄ := norm_mul_sub_one_le (h := k⁻¹) (G.unitary _ (h.mem i hi) : IsU (w i))
  rw [norm_inv_sub_one' h.isU_right] at h₄
  have h₅ : ‖(w i : Mat) - 1‖ ≤ c := h.inBall i hi
  change ‖((w i * k⁻¹ : GLN) : Mat) - 1‖ ≤ r
  linarith [h.norm_expU_meanLog_sub_one_le hr hq]

/-- **The equation of the central bond** (Core, the matrix part of `lem:central-bond`): for `0 < q`
(`q ≤ 1` follows from the data) there is a number `c > 0`, which depends on `G`, `r_G` and `q` only,
with the following property.  Let `w_ℓ ∈ G`, `ℓ ∈ T`, lie within `c` of `1`, let `p_ℓ ≥ 0` be
weights of the sum `1 - q`, and let `k ∈ G` be any element (`Average.IsCentralEquationData`).  Put
`M = e^{iβ} k`, `β = Σ_ℓ p_ℓ (1/i) log (w_ℓ k⁻¹)`, if all `w_ℓ k⁻¹` lie in the ball of radius `r_G`,
and `M = k` otherwise, as in `eq:average`; and `β̃ = Σ_ℓ p_ℓ (1/i) log w_ℓ`.  If
`‖M e^{-iβ̃} - 1‖ ≤ c`, then `‖k - 1‖ ≤ (π/q) ‖M e^{-iβ̃} - 1‖`. -/
theorem exists_norm_sub_one_le_of_meanLog (hr : G.IsLogRadius r) (hq : 0 < q) :
    ∃ c > 0, c ≤ r ∧ ∀ {ι : Type*} (T : Finset ι) (p : ι → ℝ) (w : ι → GLN) (k : GLN),
      IsCentralEquationData G r q c T p w k → ∀ M : GLN,
      ((∀ i ∈ T, InBall r (w i * k⁻¹)) → M = expU (Complex.I • meanLog T p fun i ↦ w i * k⁻¹) * k) →
      ((¬ ∀ i ∈ T, InBall r (w i * k⁻¹)) → M = k) →
      ‖((M * (expU (Complex.I • meanLog T p w))⁻¹ : GLN) : Mat) - 1‖ ≤ c →
      ‖(k : Mat) - 1‖ ≤
        Real.pi / q * ‖((M * (expU (Complex.I • meanLog T p w))⁻¹ : GLN) : Mat) - 1‖ := by
  obtain ⟨K, hK⟩ := hr.exists_lipschitzOnWith_logM
  set R : ℝ := (4 * K + 8) / q + 1 with hR
  have hR₀ : 0 < R := by positivity
  have hm : 0 < min r (1 / 128) := lt_min hr.pos (by norm_num)
  set c : ℝ := min (min (r / 4) (q / 4096)) (min r (1 / 128) / R) with hc
  have hc₀ : 0 < c := lt_min (lt_min (by linarith [hr.pos]) (by positivity)) (by positivity)
  have hc₁ : c ≤ r / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hc₂ : c ≤ q / 4096 := (min_le_left _ _).trans (min_le_right _ _)
  have hc₃ : R * c ≤ min r (1 / 128) := by
    rw [mul_comm, ← le_div_iff₀ hR₀]; exact min_le_right _ _
  refine ⟨c, hc₀, by linarith [hr.pos], fun T p w k h M hM hM' hD ↦ ?_⟩
  have hwk : ∀ i ∈ T, InBall r (w i * k⁻¹) := by
    by_contra hcon
    exact hcon (hr.inBall_mul_inv_of_norm_le h hq.le hc₁ (hM' hcon ▸ hD))
  rw [hM hwk] at hD ⊢
  rcases T.eq_empty_or_nonempty with rfl | hT
  · -- without loops `M = k`
    have hq1 : q = 1 := by have := h.sum_weight; simp only [Finset.sum_empty] at this; linarith
    simp only [meanLog, Finset.sum_empty, smul_zero, expU_zero, one_mul, inv_one, mul_one, hq1,
      div_one]
    nlinarith [Real.pi_gt_three, norm_nonneg ((k : Mat) - 1)]
  · have hk₁ := (hr.norm_sub_one_le_of_meanLog h hK hq hT hwk hD).trans hc₃
    exact hr.norm_sub_one_le_mul_of_meanLog h hq hc₂ hwk
      (hk₁.trans (min_le_left _ _)) (hk₁.trans (min_le_right _ _))

end GaugeGroup.IsLogRadius

end CoreLean
