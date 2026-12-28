module

public import CoreLean.WilsonLoop.Core.SupportBridge
public import CoreLean.SecondEntry21
public import CoreLean.StepActData

@[expose] public section

/-! # The conditioned Gaussian integrals of the activities at a step

BALABAN_CORE.tex, `def:fluctuation-activities`(iii), (iv), and the steps E and F of the proof of `lem:activity-term`.
* `ActConst F N dim cA CA Cr`, `exists_actConst`: the numbers `c_A`, `C_A` of the lemma and the finitely many conditions which
  they satisfy;
* `ActStep.fld`: the field on `S_0` with values in `𝔤` with given coordinates;
* `ActStep.fI`: `f(s) = ∫𝖦(X)(s) dμ₀(X)`, `𝖦` as in `eq:conditioned-term`, for an integrand `F(A)`, with the source
  `B(s)X + r`; `r = 0` in `def:fluctuation-activities`, and `r = Q(s)ã_0` for data with a mean (`def:data-mean`);
* `fI_le`, `fI_analytic`, `fI_tendsto`: the bound, the holomorphy, and the continuity in a parameter of the integrand. -/

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra

/-! ### The numbers `c_A` and `C_A` -/

/-- **The numbers `c_A ∈ (0, 1]`, `C_A ≥ 2` of `lem:activity-term`** and a number `C_r` for the sources: the conditions which
the steps C and E use, for `M ≥ 1`, `t₀ ≥ C_AM⁴`, and `eq:activity-conditions`. `q = ¼γ_f`, `α' = alpG`. -/
def ActConst (F : ActNums) (N dim : ℕ) (cA CA Cr : ℝ) : Prop :=
  0 < cA ∧ cA ≤ 1 ∧ 2 ≤ CA ∧ 0 ≤ Cr ∧ ∀ κ M t₀ ε : ℝ, 0 ≤ κ → 1 ≤ M → CA * M ^ (4 : ℕ) ≤ t₀ →
    CA * Real.exp (32 * κ) * Real.exp (-cA * M) ≤ cA * (M ^ (4 : ℕ))⁻¹ → 0 ≤ ε →
    ε ≤ F.C₀ N * Real.exp (16 * κ) * Real.exp (-(F.δI / 16 * (1 / 8 * M))) →
    1 < t₀ ∧ ε ≤ F.γf / 8 ∧ alpG N cA M ≤ 1 / 4 * F.γf / 2 ∧ ∃ η b b₂ τ : ℝ, 0 ≤ η ∧ F.C₀ N / (t₀ - 1) + ε ≤ η ∧
      F.C₀ N * F.C₀ N + 3 * (F.C₀ N * Real.exp (16 * κ)) * ε ≤ b ∧
      2 * F.C₀ N * (F.C₀ N / (t₀ - 1)) + 3 * (F.C₀ N * Real.exp (16 * κ)) * ε ≤ b₂ ∧
      4 * ((alpG N cA M + η) / (1 / 4 * F.γf) ^ (2 : ℕ) * b ^ (2 : ℕ) +
        ((alpG N cA M + η) / (1 / 4 * F.γf) ^ (2 : ℕ) + 1 / (2 * (1 / 4 * F.γf))) * b₂ ^ (2 : ℕ)) ≤ τ ∧ τ ≤ 1 / 4 ∧
      8 * M ^ (4 : ℕ) * dim * ((alpG N cA M + η) / (1 / 4 * F.γf) + 4 * τ) ≤ 1 ∧
      2 * ((alpG N cA M + η) / (1 / 4 * F.γf) ^ (2 : ℕ) + 1 / (2 * (1 / 4 * F.γf))) ≤ Cr

theorem exists_actConst (F : ActNums) (N dim : ℕ) : ∃ cA CA Cr : ℝ, ActConst F N dim cA CA Cr := by
  obtain ⟨C, hC⟩ : ∃ C, C = F.C₀ N := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; exact F.C₀_nonneg N
  have hγ := F.γf_pos
  have hδ := F.δI_pos
  obtain ⟨q, hq⟩ : ∃ q, q = 1 / 4 * F.γf := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; linarith only [hγ]
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℝ, k₁ = N * (8 * cdom + 1) := ⟨_, rfl⟩
  have hk₁0 : 0 ≤ k₁ := by have := cdom_pos; rw [hk₁]; positivity
  obtain ⟨A0, hA0⟩ : ∃ A0, A0 = (k₁ + 2) / q ^ (2 : ℕ) := ⟨_, rfl⟩
  have hA00 : 0 ≤ A0 := by rw [hA0]; positivity
  obtain ⟨B0, hB0⟩ : ∃ B0, B0 = A0 + 1 / (2 * q) := ⟨_, rfl⟩
  have hB00 : 0 ≤ B0 := by rw [hB0]; positivity
  obtain ⟨k₂, hk₂⟩ : ∃ k₂, k₂ = 4 * (A0 * (C * C + 1) ^ (2 : ℕ) + B0 * (2 * C + 1) ^ (2 : ℕ)) := ⟨_, rfl⟩
  have hk₂0 : 0 ≤ k₂ := by rw [hk₂]; positivity
  obtain ⟨x₁, hx₁⟩ : ∃ x₁, x₁ = 2 * k₁ / q := ⟨_, rfl⟩
  obtain ⟨x₂, hx₂⟩ : ∃ x₂, x₂ = 8 / F.γf := ⟨_, rfl⟩
  obtain ⟨x₃, hx₃⟩ : ∃ x₃, x₃ = 128 / F.δI := ⟨_, rfl⟩
  obtain ⟨x₄, hx₄⟩ : ∃ x₄ : ℝ, x₄ = 8 * dim * ((k₁ + 2) / q + 4 * k₂) := ⟨_, rfl⟩
  have p₁ : 0 ≤ x₁ := by rw [hx₁]; positivity
  have p₂ : 0 ≤ x₂ := by rw [hx₂]; positivity
  have p₃ : 0 ≤ x₃ := by rw [hx₃]; positivity
  have p₄ : 0 ≤ x₄ := by rw [hx₄]; positivity
  obtain ⟨k₃, hk₃⟩ : ∃ k₃, k₃ = 1 + x₁ + x₂ + x₃ + 4 * k₂ + x₄ := ⟨_, rfl⟩
  have hk₃1 : 1 ≤ k₃ := by linarith only [hk₃, p₁, p₂, p₃, p₄, hk₂0]
  have hk₃0 : 0 < k₃ := by linarith only [hk₃1]
  obtain ⟨cA, hcA⟩ : ∃ cA, cA = k₃⁻¹ := ⟨_, rfl⟩
  have hcA0 : 0 < cA := by rw [hcA]; exact inv_pos.2 hk₃0
  have hcA1 : cA ≤ 1 := by rw [hcA]; exact inv_le_one_of_one_le₀ hk₃1
  have hx : ∀ x, x ≤ k₃ → cA * x ≤ 1 := fun x hx => by
    rw [hcA, inv_mul_le_iff₀ hk₃0, mul_one]; exact hx
  have c₁ : cA * k₁ ≤ q / 2 := by
    have h := hx x₁ (by linarith only [hk₃, p₂, p₃, p₄, hk₂0])
    rw [hx₁, ← mul_div_assoc, div_le_one hq0] at h
    linarith only [h]
  have c₂ : cA ≤ F.γf / 8 := by
    have h := hx x₂ (by linarith only [hk₃, p₁, p₃, p₄, hk₂0])
    rw [hx₂, ← mul_div_assoc, div_le_one hγ] at h
    linarith only [h]
  have c₃ : cA ≤ F.δI / 128 := by
    have h := hx x₃ (by linarith only [hk₃, p₁, p₂, p₄, hk₂0])
    rw [hx₃, ← mul_div_assoc, div_le_one hδ] at h
    linarith only [h]
  have c₄ : cA * k₂ ≤ 1 / 4 := by
    have h := hx (4 * k₂) (by linarith only [hk₃, p₁, p₂, p₃, p₄])
    linarith only [h]
  have c₅ : cA * (8 * dim * ((k₁ + 2) / q + 4 * k₂)) ≤ 1 := by
    rw [← hx₄]; exact hx x₄ (by linarith only [hk₃, p₁, p₂, p₃, hk₂0])
  obtain ⟨CA, hCA⟩ : ∃ CA, CA = 2 + 3 * (C * C) + C + 2 * C / cA := ⟨_, rfl⟩
  have hCC : 0 ≤ C * C := mul_nonneg hC0 hC0
  have hCd : 0 ≤ 2 * C / cA := by positivity
  have hCA2 : 2 ≤ CA := by linarith only [hCA, hCC, hC0, hCd]
  refine ⟨cA, CA, 2 * B0, hcA0, hcA1, hCA2, by positivity, fun κ M t₀ ε hκ hM ht₀ hexp hε0 hε => ?_⟩
  have hM4 : 1 ≤ M ^ (4 : ℕ) := one_le_pow₀ hM
  have hM40 : 0 < M ^ (4 : ℕ) := by linarith only [hM4]
  obtain ⟨u, hu⟩ : ∃ u, u = cA * (M ^ (4 : ℕ))⁻¹ := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have huc : u ≤ cA := by
    rw [hu]; exact mul_le_of_le_one_right hcA0.le (inv_le_one_of_one_le₀ hM4)
  have hu1 : u ≤ 1 := huc.trans hcA1
  have hα : alpG N cA M = k₁ * u := by rw [alpG, gam2, ← hu, ← hk₁]
  rw [← hu] at hexp
  rw [← hC] at hε
  rw [← hC, hα, ← hq]
  have ht2 : 2 ≤ CA * M ^ (4 : ℕ) := by
    have := mul_le_mul hCA2 hM4 zero_le_one (by linarith only [hCA2])
    linarith only [this]
  have ht1 : 1 < t₀ := by linarith only [ht2, ht₀]
  -- the two small numbers
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (32 * κ) * Real.exp (-cA * M) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hE' : CA * E ≤ u := by rw [hE, ← mul_assoc]; exact hexp
  have hdec : Real.exp (-(F.δI / 16 * (1 / 8 * M))) ≤ Real.exp (-cA * M) := Real.exp_le_exp.2 (by
    have := mul_le_mul_of_nonneg_right c₃ (zero_le_one.trans hM)
    linarith only [this])
  have hKε : 3 * (C * Real.exp (16 * κ)) * ε ≤ u := by
    have h1 : 3 * (C * Real.exp (16 * κ)) * ε ≤
        3 * (C * Real.exp (16 * κ)) * (C * Real.exp (16 * κ) * Real.exp (-cA * M)) :=
      mul_le_mul_of_nonneg_left (hε.trans (mul_le_mul_of_nonneg_left hdec (by positivity))) (by positivity)
    have h2 : 3 * (C * Real.exp (16 * κ)) * (C * Real.exp (16 * κ) * Real.exp (-cA * M)) = 3 * (C * C) * E := by
      rw [hE, show 32 * κ = 16 * κ + 16 * κ by ring, Real.exp_add]; ring
    have h3 : 3 * (C * C) * E ≤ CA * E := mul_le_mul_of_nonneg_right (by linarith only [hCA, hC0, hCd]) hE0
    linarith only [h1, h2, h3, hE']
  have hεu : ε ≤ u := by
    have h1 : ε ≤ C * E := by
      refine hε.trans ?_
      rw [hE, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.2 (by linarith only [hκ])) hdec
        (Real.exp_pos _).le (Real.exp_pos _).le) hC0
    have h3 : C * E ≤ CA * E := mul_le_mul_of_nonneg_right (by linarith only [hCA, hCC, hCd]) hE0
    linarith only [h1, h3, hE']
  have hθ : C / (t₀ - 1) ≤ u := by
    rw [div_le_iff₀ (by linarith only [ht1])]
    have h1 : 2 * C ≤ cA * CA := by
      have h2 : cA * (2 * C / cA) = 2 * C := by field_simp
      have h4 := mul_le_mul_of_nonneg_left (show 2 * C / cA ≤ CA by linarith only [hCA, hCC, hC0]) hcA0.le
      linarith only [h2, h4]
    have h5 : u * (CA * M ^ (4 : ℕ)) = cA * CA := by rw [hu]; field_simp
    have h6 := mul_le_mul_of_nonneg_left (show CA * M ^ (4 : ℕ) / 2 ≤ t₀ - 1 by linarith only [ht₀, ht2]) hu0.le
    linarith only [h1, h5, h6]
  have hθ0 : 0 ≤ C / (t₀ - 1) := div_nonneg hC0 (by linarith only [ht1])
  have ha : (k₁ * u + 2 * u) / q ^ (2 : ℕ) = A0 * u := by rw [hA0]; ring
  have ha' : A0 * u ≤ A0 := mul_le_of_le_one_right hA00 hu1
  refine ⟨ht1, hεu.trans (huc.trans c₂), ?_, 2 * u, C * C + 1, (2 * C + 1) * u, k₂ * u, by positivity,
    by linarith only [hθ, hεu], by linarith only [hKε, hu1], ?_, ?_, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left huc hk₁0
    linarith only [this, c₁]
  · have := mul_le_mul_of_nonneg_left hθ (show 0 ≤ 2 * C by positivity)
    linarith only [this, hKε]
  · rw [ha]
    have h1 : u ^ (2 : ℕ) ≤ u := by rw [sq]; exact mul_le_of_le_one_right hu0.le hu1
    have h2 : (A0 * u + 1 / (2 * q)) * ((2 * C + 1) * u) ^ (2 : ℕ) ≤ B0 * ((2 * C + 1) ^ (2 : ℕ) * u) := by
      rw [mul_pow]
      exact mul_le_mul (by linarith only [ha', hB0]) (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity) hB00
    rw [hk₂]
    linarith only [h2]
  · have := mul_le_mul_of_nonneg_left huc hk₂0
    linarith only [this, c₄]
  · have h1 : 8 * M ^ (4 : ℕ) * dim * ((k₁ * u + 2 * u) / q + 4 * (k₂ * u)) =
        cA * (8 * dim * ((k₁ + 2) / q + 4 * k₂)) * (M ^ (4 : ℕ) * (M ^ (4 : ℕ))⁻¹) := by rw [hu]; ring
    rw [h1, mul_inv_cancel₀ hM40.ne', mul_one]
    exact c₅
  · rw [ha, hB0]; linarith only [ha']

end WalkFamilies

/-! ### The continuity of the Gaussian integrals in a parameter of the integrand -/

namespace ComplexGauss

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **The conditioned integral is continuous in a parameter of the integrand**, by dominated convergence. -/
theorem condI_integral_tendsto {H : Type*} {l : Filter H} [l.IsCountablyGenerated] {Q : Matrix ι ι ℂ} {q α η W b b₂ t : ℝ}
    (hQ : FormAt Q q η) (hq : 0 < q) (hα : 0 ≤ α) (hαq : α ≤ q / 2) (hη : 0 ≤ η) {Φ : H → (ι → ℝ) → E}
    {Φ₀ : (ι → ℝ) → E} (hΦm : ∀ᶠ h in l, AEStronglyMeasurable (Φ h) volume)
    (hΦ : ∀ᶠ h in l, ∀ x, ‖Φ h x‖ ≤ W * Real.exp (1 / 2 * α * nsq x)) (hW : 0 ≤ W) (B : Matrix ι ι' ℂ) (r : ι → ℂ)
    (hB : ∀ z, nsq ((B.map Complex.re)ᵀ *ᵥ z) ≤ b ^ 2 * nsq z) (hB₂ : ∀ z, nsq ((B.map Complex.im)ᵀ *ᵥ z) ≤ b₂ ^ 2 * nsq z)
    (ht : 4 * ((α + η) / q ^ 2 * b ^ 2 + ((α + η) / q ^ 2 + 1 / (2 * q)) * b₂ ^ 2) ≤ t) (ht4 : t ≤ 1 / 4)
    (hlim : ∀ᵐ x ∂(volume : Measure (ι → ℝ)), Tendsto (fun h => Φ h x) l (𝓝 (Φ₀ x))) :
    Tendsto (fun h => ∫ X, condI Q (B *ᵥ cV X + r) (Φ h) ∂(gam ι')) l
      (𝓝 (∫ X, condI Q (B *ᵥ cV X + r) Φ₀ ∂(gam ι'))) := by
  have hR := (det_ratio_le hQ.mem hq hα hαq hη hQ.low hQ.im).1
  have hle : ∀ᶠ h in l, ∀ X, ‖condI Q (B *ᵥ cV X + r) (Φ h)‖ ≤ W * Real.exp (Fintype.card ι * ((α + η) / q)) *
      Real.exp (2 * ((α + η) / q ^ 2 + 1 / (2 * q)) * (nsq (reV r) + nsq (imV r))) *
        Real.exp (nsq (srcM B ((α + η) / q ^ 2) (1 / (2 * q)) *ᵥ X)) := by
    filter_upwards [hΦm, hΦ] with h h1 h2 X using condI_le hQ hq hα hαq hη (Φ h) h1 h2 B r X
  have hcont : ∀ᶠ h in l, Continuous fun X : ι' → ℝ => condI Q (B *ᵥ cV X + r) (Φ h) := by
    filter_upwards [hΦm, hΦ] with h h1 h2 using condI_continuous hQ.mem hq hαq hQ.low (Φ h) h1 h2 B r
  -- the inner integral
  have hin : ∀ v : ι → ℂ, Tendsto (fun h => condI Q v (Φ h)) l (𝓝 (condI Q v Φ₀)) := fun v => by
    have hg : Continuous fun x : ι → ℝ => ((W * Real.exp (1 / 2 * α * nsq x) : ℝ) : ℂ) := by
      simp only [nsq]; fun_prop
    have hi := (complex_gaussian_bound (F := ℂ) hQ.mem hR _ hg.aestronglyMeasurable (W := W) (fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hW (Real.exp_pos _).le)]) v).1.norm
    have hker : Continuous fun x : ι → ℝ => root Q * Complex.exp (-(1 / 2) * qf Q x - cV x ⬝ᵥ v) := by
      simp only [qf, cV, Matrix.mulVec, dotProduct]; fun_prop
    unfold condI
    refine Tendsto.const_smul (tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_) _
    · filter_upwards [hΦm] with h h1 using hker.aestronglyMeasurable.smul h1
    · filter_upwards [hΦ] with h h2
      refine Eventually.of_forall fun x => ?_
      rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hW (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_left (h2 x) (norm_nonneg _)
    · filter_upwards [hlim] with x hx using hx.const_smul _
  -- the outer integral
  have hc₁ : 0 ≤ (α + η) / q ^ 2 := by positivity
  have hc₂ : 0 ≤ 1 / (2 * q) := by positivity
  generalize (α + η) / q ^ 2 = c₁ at hc₁ ht hle
  generalize 1 / (2 * q) = c₂ at hc₂ ht hle
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have hM : ∀ z, nsq ((srcM B c₁ c₂)ᵀ *ᵥ z) ≤ t * nsq z := fun z =>
    (nsq_srcM_transpose B hc₁ hc₂ hB hB₂ z).trans (mul_le_mul_of_nonneg_right ht (nsq_nonneg z))
  have hl := lintegral_exp_nsq (srcM B c₁ c₂) ht0 ht4 hM
  have hGc : Continuous fun X : ι' → ℝ => Real.exp (nsq (srcM B c₁ c₂ *ᵥ X)) := by
    simp only [nsq, Matrix.mulVec, dotProduct]; fun_prop
  have hGi : Integrable (fun X : ι' → ℝ => Real.exp (nsq (srcM B c₁ c₂ *ᵥ X))) (gam ι') := by
    refine ⟨hGc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun X => (Real.exp_pos _).le)]
    exact hl.trans_lt ENNReal.ofReal_lt_top
  refine tendsto_integral_filter_of_dominated_convergence (fun X => W * Real.exp (Fintype.card ι * ((α + η) / q)) *
    Real.exp (2 * (c₁ + c₂) * (nsq (reV r) + nsq (imV r))) * Real.exp (nsq (srcM B c₁ c₂ *ᵥ X))) ?_ ?_
    (hGi.const_mul _) (Eventually.of_forall fun X => hin _)
  · filter_upwards [hcont] with h h1 using h1.aestronglyMeasurable
  · filter_upwards [hle] with h h1 using Eventually.of_forall h1

/-- Bounded holomorphic functions which converge at every point of an open set converge uniformly on its compact
subsets, by Cauchy's estimate. -/
theorem tendsto_unif_of_bound {E' H : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {l : Filter H} {O K : Set E'}
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O) {f : H → E' → E} {f₀ : E' → E} {C : ℝ}
    (hf : ∀ᶠ h in l, DifferentiableOn ℂ (f h) O ∧ ∀ s ∈ O, ‖f h s‖ ≤ C) (hf₀ : DifferentiableOn ℂ f₀ O)
    (hb₀ : ∀ s ∈ O, ‖f₀ s‖ ≤ C) (hlim : ∀ s ∈ O, Tendsto (fun h => f h s) l (𝓝 (f₀ s))) :
    TendstoUniformlyOn f f₀ l K := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK, Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε s hs
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hO s (hKO hs)
  have hsO := hKO hs
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb₀ s hsO)
  -- the common modulus of continuity
  have hmod : ∀ g : E' → E, DifferentiableOn ℂ g O → (∀ s ∈ O, ‖g s‖ ≤ C) → ∀ s', ‖s' - s‖ ≤ R / 2 →
      ‖g s' - g s‖ ≤ 2 * C / R * ‖s' - s‖ := fun g hg hgb s' hs' => by
    have hmap : MapsTo (fun z : E' => s + z) (Metric.ball 0 R) O := fun z hz => hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      rwa [Metric.mem_ball, dist_zero_right] at hz)
    have h := CauchyBanach.norm_sub_le_of_ball (F := fun z => g (s + z)) hR
      (hg.comp ((differentiable_const s).add differentiable_id).differentiableOn hmap) (fun z hz => hgb _ (hmap hz))
      (A := 0) (A' := s' - s) (by rw [norm_zero]; positivity) hs'
    rwa [add_zero, add_sub_cancel, sub_zero] at h
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (R / 2) (ε / (4 * (2 * C / R + 1))) := ⟨_, rfl⟩
  have hc : 0 ≤ 2 * C / R := by positivity
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min (by positivity) (by positivity)
  have hδε : 2 * C / R * δ ≤ ε / 4 := by
    have h1 : δ ≤ ε / (4 * (2 * C / R + 1)) := by rw [hδ]; exact min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * C / R + 1 by positivity)
    have h3 : (2 * C / R + 1) * (ε / (4 * (2 * C / R + 1))) = ε / 4 := by field_simp
    linarith only [h2, h3, hδ0]
  refine ⟨Metric.ball s δ, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s hδ0), ?_⟩
  have h0 := (Metric.tendsto_nhds.1 (hlim s hsO)) (ε / 4) (by positivity)
  filter_upwards [hf, h0] with h hh h1 s' hs'
  have hs'1 : ‖s' - s‖ ≤ δ := by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hs').le
  have hs'2 : ‖s' - s‖ ≤ R / 2 := hs'1.trans (by rw [hδ]; exact min_le_left _ _)
  have a1 := (hmod _ hh.1 hh.2 s' hs'2).trans ((mul_le_mul_of_nonneg_left hs'1 hc).trans hδε)
  have a2 := (hmod _ hf₀ hb₀ s' hs'2).trans ((mul_le_mul_of_nonneg_left hs'1 hc).trans hδε)
  rw [← dist_eq_norm] at a1 a2
  have a3 := dist_triangle4 (f₀ s') (f₀ s) (f h s) (f h s')
  rw [dist_comm (f₀ s) (f h s), dist_comm (f h s) (f h s')] at a3
  linarith only [a1, a2, a3, h1, hε]

end ComplexGauss

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra

/-! ### The fields and the integral -/

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

namespace ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Sb : Set (Bd S n)}

/-- The bond `(y, y + e_μ)` of `T^{(n)}` among the bonds of the layers. -/
def key (S : SeqDom) (n : ℕ) (b : Bd S n) : ℕ × Tor (ellT S.L S.mT) × Fin 4 := (n, levelPoint S n b.2, b.1)

lemma key_injective (hn : n ≤ S.k) : Function.Injective (key S n) := fun b b' h => by
  have h1 : levelPoint S n b.2 = levelPoint S n b'.2 := congrArg (fun p => p.2.1) h
  exact Prod.ext (congrArg (fun p => p.2.2) h) (levelPoint_injective S hn h1)

/-- **The field on the bonds of `S_0` with the coordinates `x`.** -/
def fld (Sb : Set (Bd S n)) (Z : Finset (scaleGrid S n).Idx)
    (x : Cix hG (A.u₀ Sb Z) → ℝ) : Fd N S n := fun μ y =>
  ∑ c : LBond (TT), if key S n (μ, y) = c.1 then cvec hG (A.u₀ Sb Z) (cV x) c else 0

variable {Z : Finset (scaleGrid S n).Idx}

lemma fld_of_eq (x : Cix hG (A.u₀ Sb Z) → ℝ) {b : Bd S n} {c : LBond (TT)} (h : key S n b = c.1) :
    A.fld Sb Z x b.1 b.2 = cvec hG (A.u₀ Sb Z) (cV x) c := by
  unfold fld
  rw [Finset.sum_eq_single c (fun c' _ hc' => ite_eq_right fun h' => hc' (Subtype.ext (h'.symm.trans h)))
    (fun h' => absurd (Finset.mem_univ c) h')]
  exact ite_eq_left h

lemma fld_of_ne (x : Cix hG (A.u₀ Sb Z) → ℝ) {b : Bd S n} (h : ∀ c : LBond (TT), key S n b ≠ c.1) :
    A.fld Sb Z x b.1 b.2 = 0 := Finset.sum_eq_zero fun c _ => ite_eq_right (h c)

lemma fld_lie (x : Cix hG (A.u₀ Sb Z) → ℝ) (μ y) : A.fld Sb Z x μ y ∈ G.lie := by
  by_cases h : ∃ c : LBond (TT), key S n (μ, y) = c.1
  · obtain ⟨c, hc⟩ := h
    rw [A.fld_of_eq x (b := (μ, y)) hc]
    exact GaugeGroup.mem_lie_iff.2 ⟨cvec_lieC hG _ c, cvec_herm hG x c⟩
  · rw [A.fld_of_ne x (b := (μ, y)) fun c hc => h ⟨c, hc⟩]
    exact G.zero_mem_lie

lemma fld_measurable : Measurable (A.fld Sb Z) := by
  refine measurable_pi_iff.2 fun μ => measurable_pi_iff.2 fun y => Matrix.measurable_iff.2 fun a b => ?_
  have e : ∀ x, A.fld Sb Z x μ y a b =
      ∑ c : LBond (TT), if key S n (μ, y) = c.1 then
        (if h : c ∈ A.u₀ Sb Z then ∑ e, (x (⟨c, h⟩, e) : ℂ) * eb hG e a b else 0) else 0 := fun x => by
    unfold fld cvec
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · rw [Matrix.sum_apply]; rfl
    · rfl
    · rfl
  rw [funext e]
  refine Finset.measurable_sum _ fun c _ => ?_
  split_ifs
  · exact Finset.measurable_sum _ fun e _ => (Complex.measurable_ofReal.comp (measurable_pi_apply _)).mul_const _
  · exact measurable_const
  · exact measurable_const

lemma nrm2_fld (hn : n ≤ S.k) (x : Cix hG (A.u₀ Sb Z) → ℝ) : nrm2 (A.fld Sb Z x) ≤ nsq x := by
  have h1 : ∀ b : Bd S n, hs2 (A.fld Sb Z x b.1 b.2) ≤
      ∑ c : LBond (TT), if key S n b = c.1 then hs2 (cvec hG (A.u₀ Sb Z) (cV x) c) else 0 := fun b => by
    have h0 : ∀ c : LBond (TT), c ∈ Finset.univ → 0 ≤ if key S n b = c.1 then hs2 (cvec hG (A.u₀ Sb Z) (cV x) c) else 0 :=
      fun c _ => by split_ifs; exacts [hs2_nonneg _, le_rfl]
    by_cases h : ∃ c : LBond (TT), key S n b = c.1
    · obtain ⟨c, hc⟩ := h
      rw [A.fld_of_eq x hc]
      exact le_trans (le_of_eq (ite_eq_left hc).symm) (Finset.single_le_sum h0 (Finset.mem_univ c))
    · rw [A.fld_of_ne x fun c hc => h ⟨c, hc⟩, hs2_zero0]
      exact Finset.sum_nonneg h0
  have h2 : ∑ c, hs2 (cvec hG (A.u₀ Sb Z) (cV x) c) = nsq x := by
    rw [sum_hs2_cvec]
    exact Finset.sum_congr rfl fun i _ => by
      rw [show cV x i = ((x i : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← h2]
  refine (Finset.sum_le_sum fun b _ => h1 b).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun c _ => ?_
  by_cases h : ∃ b : Bd S n, key S n b = c.1
  · obtain ⟨b, hb⟩ := h
    rw [Finset.sum_eq_single b (fun b' _ hb' => ite_eq_right fun h' => hb' (key_injective hn (h'.trans hb.symm)))
      (fun h' => absurd (Finset.mem_univ b) h'), ite_eq_left hb]
  · rw [Finset.sum_eq_zero fun b _ => ite_eq_right fun hb => h ⟨b, hb⟩]
    exact hs2_nonneg _

include A in
lemma side_ge : 6 ≤ (S.L : ℝ) ^ S.mM := by
  have h1 := A.size
  have h2 : 1 ≤ S.L ^ mw := Nat.one_le_pow _ _ S.Lpos
  have h3 : 6 ≤ (20 + 2 * F.RW) * S.L * S.L ^ mw := by
    have h28 := A.h28
    calc 6 ≤ 20 * 28 * 1 := by norm_num
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (by omega) h28) h2
  exact_mod_cast h3.trans h1

/-- **`dim E_1 ≤ 8M⁴ dim 𝔤·#(Z_0)`.** -/
lemma card_Cix_le : (Fintype.card (Cix hG (A.u₀ Sb Z)) : ℝ) ≤
    8 * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ) * Module.finrank ℝ (HS hG) * Z.card := by
  have hn : n ≤ S.k := by omega
  have h1 : Fintype.card {c : LBond (TT) // c ∈ A.u₀ Sb Z} ≤
      (Finset.univ.filter fun b : Bd S n => b ∈ S₀ S n Sb Z).card := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_le_of_injective (fun c => ⟨c.2.choose, c.2.choose_spec.1⟩) fun c c' h => ?_
    have h2 : c.2.choose = c'.2.choose := congrArg Subtype.val h
    refine Subtype.ext (Subtype.ext ?_)
    rw [← c.2.choose_spec.2, ← c'.2.choose_spec.2, h2]
  have h3 := card_S₀_le S hn A.side_ge Sb Z
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have h4 : (Fintype.card {c : LBond (TT) // c ∈ A.u₀ Sb Z} : ℝ) ≤ 8 * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ) * Z.card :=
    le_trans (by exact_mod_cast h1) h3
  have h5 := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ (HS hG)))
  linarith only [h5]

variable {𝔸 : Type*} [NormedAddCommGroup 𝔸] [NormedSpace ℂ 𝔸] [CompleteSpace 𝔸]

/-- **`f(s)`** (`def:fluctuation-activities`(iv)) for the integrand `Φ(A)` at the quadruple `q`, with the source
`B(s)X + r`. -/
def fI (Sb : Set (Bd S n)) (Z : Finset (scaleGrid S n).Idx) (s : (scaleGrid S (n + 1)).Idx → ℂ) (q : Quad (TT) N)
    (r : Cix hG (A.u₀ Sb Z) → ℂ) (Φ : Fd N S n → 𝔸) : 𝔸 :=
  ∫ X, condI (A.Qs Sb Z s q) (A.Bs Sb Z s q *ᵥ cV X + r) (fun x => Φ (A.fld Sb Z x)) ∂(gam (Cix hG (A.uS Sb)))

/-- The integrand `Φ` has the growth `We^{½α|A|²}` at the functions with values in `𝔤`. -/
def Grow (Φ : Fd N S n → 𝔸) (W α : ℝ) : Prop :=
  ∀ B : Fd N S n, (∀ μ y, B μ y ∈ G.lie) → ‖Φ B‖ ≤ W * Real.exp (1 / 2 * α * nrm2 B)

/-- `Φ` is strongly measurable on the functions with values in `𝔤`. -/
def LieMeas (Φ : Fd N S n → 𝔸) : Prop :=
  ∃ Φ' : Fd N S n → 𝔸, StronglyMeasurable Φ' ∧ ∀ B : Fd N S n, (∀ μ y, B μ y ∈ G.lie) → Φ B = Φ' B

lemma fld_meas {Φ : Fd N S n → 𝔸} (h : LieMeas (G := G) Φ) :
    AEStronglyMeasurable (fun x => Φ (A.fld Sb Z x)) volume := by
  obtain ⟨Φ', h1, h2⟩ := h
  have e : (fun x => Φ (A.fld Sb Z x)) = fun x => Φ' (A.fld Sb Z x) := funext fun x => h2 _ (A.fld_lie x)
  rw [e]
  exact (h1.comp_measurable A.fld_measurable).aestronglyMeasurable

lemma fld_grow {Φ : Fd N S n → 𝔸} {W α : ℝ} (hα : 0 ≤ α) (h : Grow (G := G) Φ W α) (x : Cix hG (A.u₀ Sb Z) → ℝ) :
    ‖Φ (A.fld Sb Z x)‖ ≤ W * Real.exp (1 / 2 * α * nsq x) := by
  have h1 := h _ (A.fld_lie x)
  have hW : 0 ≤ W := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) (Real.exp_pos _)
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hW)
  exact mul_le_mul_of_nonneg_left (A.nrm2_fld (by omega) x) (by positivity)

section Bound

variable {cA CA Cr : ℝ} (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr)
  {W : Finset (scaleGrid S (n + 1)).Idx} (hW : coarseSet S hj Z ⊆ W) {κ : ℝ} (hκ : 0 ≤ κ)
  (hκM : 2 ^ 17 * κ ≤ F.δI * (S.L : ℝ) ^ S.mM)
  (hexp : CA * Real.exp (32 * κ) * Real.exp (-cA * (S.L : ℝ) ^ S.mM) ≤ cA * (((S.L : ℝ) ^ S.mM) ^ (4 : ℕ))⁻¹)
  {U : Config N (SequenceAverages.N0 (TT))} (hU : ∀ μ x, U μ x ∈ G.carrier) (hSb : Sb ⊆ bStarO S n)

/-- The quadruples `q_t`, `|t| ≤ C_AM⁴`, are admissible on `Z^-` (the case (b), and the case (a), in which `q_t = q`). -/
def AdmT (W : Finset (scaleGrid S (n + 1)).Idx) (CA : ℝ) (U : Config N (SequenceAverages.N0 (TT)))
    (w : QuadCoord hG (S := TT)) : Prop :=
  ∀ t : ℂ, ‖t‖ ≤ CA * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ) →
    Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.Zm W) (pt hG U (mixW hG t w))

include hc hW hκ hκM hexp hU hSb in
/-- The forms `Q(s)`, `B(s)` satisfy the hypotheses of the Gaussian integrals, with numbers which do not depend on
the parameters and the quadruple. -/
theorem forms : ∃ η b b₂ τ : ℝ, 0 ≤ η ∧ alpG N cA ((S.L : ℝ) ^ S.mM) ≤ 1 / 4 * F.γf / 2 ∧
    4 * ((alpG N cA ((S.L : ℝ) ^ S.mM) + η) / (1 / 4 * F.γf) ^ (2 : ℕ) * b ^ (2 : ℕ) +
      ((alpG N cA ((S.L : ℝ) ^ S.mM) + η) / (1 / 4 * F.γf) ^ (2 : ℕ) + 1 / (2 * (1 / 4 * F.γf))) * b₂ ^ (2 : ℕ)) ≤ τ ∧
    τ ≤ 1 / 4 ∧
    Fintype.card (Cix hG (A.u₀ Sb Z)) * ((alpG N cA ((S.L : ℝ) ^ S.mM) + η) / (1 / 4 * F.γf) + 4 * τ) ≤ Z.card ∧
    2 * ((alpG N cA ((S.L : ℝ) ^ S.mM) + η) / (1 / 4 * F.γf) ^ (2 : ℕ) + 1 / (2 * (1 / 4 * F.γf))) ≤ Cr ∧
    ∀ (s : (scaleGrid S (n + 1)).Idx → ℂ), (∀ C, C ∉ W → s C = 0) → (∀ C, C ∉ coarseSet S hj Z → ‖s C‖ ≤ Real.exp κ) →
      ∀ w : QuadCoord hG (S := TT), A.AdmT W CA U w →
        FormAt (A.Qs Sb Z s (pt hG U w)) (1 / 4 * F.γf) η ∧
        (∀ z, nsq (((A.Bs Sb Z s (pt hG U w)).map Complex.re)ᵀ *ᵥ z) ≤ b ^ 2 * nsq z) ∧
        (∀ z, nsq (((A.Bs Sb Z s (pt hG U w)).map Complex.im)ᵀ *ᵥ z) ≤ b₂ ^ 2 * nsq z) := by
  obtain ⟨M, hMe⟩ : ∃ M : ℝ, M = (S.L : ℝ) ^ S.mM := ⟨_, rfl⟩
  have hM6 := A.side_ge
  have hcard := A.card_Cix_le (Sb := Sb) (Z := Z)
  rw [← hMe] at hexp hM6 hcard ⊢
  have hcA := hc.1
  obtain ⟨-, -, hCA2, -, hall⟩ := hc
  obtain ⟨ht1, hε, hα, η, b, b₂, τ, hη0, hη, hb, hb₂, hτ, hτ4, hdim, hCr⟩ := hall κ M (CA * M ^ (4 : ℕ)) (A.epsA κ) hκ
    (by linarith only [hM6]) le_rfl hexp (A.epsA_nonneg κ) (le_of_eq (by rw [hMe]; rfl))
  refine ⟨η, b, b₂, τ, hη0, hα, hτ, hτ4, ?_, hCr, fun s hs0 hs w hw => ?_⟩
  · have hγ := F.γf_pos
    have hτ0 : 0 ≤ τ := le_trans (by have := alpG_nonneg (N := N) hcA.le M; positivity) hτ
    have h0 : 0 ≤ (alpG N cA M + η) / (1 / 4 * F.γf) + 4 * τ := by
      have := alpG_nonneg (N := N) hcA.le M; positivity
    refine (mul_le_mul_of_nonneg_right hcard h0).trans ?_
    have h1 := mul_le_mul_of_nonneg_right hdim (Nat.cast_nonneg (α := ℝ) Z.card)
    linarith only [h1]
  · have hadm : ∀ t : ℂ, ‖t‖ < CA * M ^ (4 : ℕ) → Admissible A.hD F.RW
        (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.Zm W) (pt hG U (mixW hG t w)) := fun t ht =>
      hw t (by rw [← hMe]; exact ht.le)
    have hQ := A.Qs_formAt hW hs0 hκ hκM hs hU ht1 hadm hSb hε
    obtain ⟨hB1, hB2⟩ := A.Bs_bounds hW hs0 hκ hκM hs hU ht1 hadm hSb
    refine ⟨⟨hQ.mem, hQ.low, fun x => (hQ.im x).trans (mul_le_mul_of_nonneg_right hη (len_nonneg x))⟩,
      fun z => nsq_transpose_le _ ((norm_reM_le _).trans (hB1.trans hb)) z, fun z => nsq_transpose_le _ (hB2.trans hb₂) z⟩

include hc hW hκ hκM hexp hU hSb in
/-- **The step E of the proof of `lem:activity-term`**: the bound of the Gaussian integrals. -/
theorem fI_le {s : (scaleGrid S (n + 1)).Idx → ℂ} (hs0 : ∀ C, C ∉ W → s C = 0)
    (hs : ∀ C, C ∉ coarseSet S hj Z → ‖s C‖ ≤ Real.exp κ) {w : QuadCoord hG (S := TT)} (hw : A.AdmT W CA U w)
    {Φ : Fd N S n → 𝔸} (hΦm : LieMeas (G := G) Φ) {K : ℝ} (hΦ : Grow (G := G) Φ K (alpG N cA ((S.L : ℝ) ^ S.mM)))
    (r : Cix hG (A.u₀ Sb Z) → ℂ) :
    ‖A.fI Sb Z s (pt hG U w) r Φ‖ ≤ K * Real.exp Z.card * Real.exp (Cr * (nsq (reV r) + nsq (imV r))) := by
  obtain ⟨η, b, b₂, τ, hη0, hα, hτ, hτ4, hcard, hCr, hall⟩ := A.forms hc hW hκ hκM hexp hU hSb
  obtain ⟨hQ, hB, hB₂⟩ := hall s hs0 hs w hw
  have hα0 := alpG_nonneg (N := N) hc.1.le ((S.L : ℝ) ^ S.mM)
  have hγ := F.γf_pos
  have h := (condI_integral_le hQ (by linarith only [hγ]) hα0 hα hη0 _ (A.fld_meas (Sb := Sb) (Z := Z) hΦm)
    (A.fld_grow hα0 hΦ) (A.Bs Sb Z s (pt hG U w)) r hB hB₂ hτ hτ4).2
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hΦ 0 fun _ _ => G.zero_mem_lie)) (Real.exp_pos _)
  have hr : 0 ≤ nsq (reV r) + nsq (imV r) := add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine h.trans ?_
  have h1 : Real.exp (Fintype.card (Cix hG (A.u₀ Sb Z)) * ((alpG N cA ((S.L : ℝ) ^ S.mM) + η) / (1 / 4 * F.γf))) *
      Real.exp (4 * τ * Fintype.card (Cix hG (A.u₀ Sb Z))) ≤ Real.exp Z.card := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith only [hcard])
  have h2 := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hCr hr)
  have h3 := mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h3 hK).trans (le_of_eq (mul_assoc _ _ _).symm))
  ring

include hc hW hκ hκM hexp hU hSb in
/-- **The holomorphy of the step E**: `f(s)` is holomorphic in `(s, λ)`, where the forms of the quadruple, the integrand, and
the source depend holomorphically on `λ ∈ 𝓛` at a fixed gauge field. -/
theorem fI_analytic {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] [FiniteDimensional ℂ Pr] {𝓛 : Set Pr}
    (h𝓛 : IsOpen 𝓛) {w : Pr → QuadCoord hG (S := TT)} (hw : AnalyticOnNhd ℂ w 𝓛) (hadm : ∀ l ∈ 𝓛, A.AdmT W CA U (w l))
    {Φ : Pr → Fd N S n → 𝔸} (hΦm : ∀ l ∈ 𝓛, LieMeas (G := G) (Φ l)) {K : ℝ}
    (hΦ : ∀ l ∈ 𝓛, Grow (G := G) (Φ l) K (alpG N cA ((S.L : ℝ) ^ S.mM)))
    (hΦa : ∀ B : Fd N S n, (∀ μ y, B μ y ∈ G.lie) → AnalyticOnNhd ℂ (fun l => Φ l B) 𝓛)
    {O : Set (((scaleGrid S (n + 1)).Idx → ℂ) × Pr)}
    (hO : O = {p | (∀ C ∈ W, C ∉ coarseSet S hj Z → ‖p.1 C‖ < Real.exp κ) ∧ p.2 ∈ 𝓛})
    {r : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr → Cix hG (A.u₀ Sb Z) → ℂ} {ϱ : ℝ}
    (hr : ∀ p ∈ O, nsq (reV (r p)) + nsq (imV (r p)) ≤ ϱ) (hra : ∀ i, AnalyticOnNhd ℂ (fun p => r p i) O) :
    AnalyticOnNhd ℂ (fun p => A.fI Sb Z (A.ext0 Z W p.1) (pt hG U (w p.2)) (r p) (Φ p.2)) O := by
  obtain ⟨η, b, b₂, τ, hη0, hα, hτ, hτ4, hcard, hCr, hall⟩ := A.forms hc hW hκ hκM hexp hU hSb (Z := Z)
  have hα0 := alpG_nonneg (N := N) hc.1.le ((S.L : ℝ) ^ S.mM)
  have hγ := F.γf_pos
  have hOo : IsOpen O := by
    rw [hO]
    have h2 : IsOpen {p : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr | p.2 ∈ 𝓛} := h𝓛.preimage continuous_snd
    refine IsOpen.inter (s := {p : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr |
      ∀ C ∈ W, C ∉ coarseSet S hj Z → ‖p.1 C‖ < Real.exp κ}) ?_ h2
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun C => isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
      isOpen_lt ((continuous_apply C).comp continuous_fst).norm continuous_const
  have hsn : ∀ p ∈ O, ∀ C, C ∉ coarseSet S hj Z → ‖A.ext0 Z W p.1 C‖ ≤ Real.exp κ := fun p hp C hC' => by
    rw [hO] at hp
    unfold ext0
    split_ifs with h
    · exact (hp.1 C h.1 h.2).le
    · rw [norm_zero]; exact (Real.exp_pos _).le
  have h𝓛' : ∀ p ∈ O, p.2 ∈ 𝓛 := fun p hp => by rw [hO] at hp; exact hp.2
  have hf := fun p (hp : p ∈ O) => hall (A.ext0 Z W p.1) (A.ext0_zero p.1) (hsn p hp) (w p.2) (hadm _ (h𝓛' p hp))
  have h1CA : ‖(1 : ℂ)‖ ≤ CA * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ) := by
    rw [norm_one]
    have h4 : 1 ≤ ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ) := one_le_pow₀ (by linarith only [A.side_ge])
    have := mul_le_mul hc.2.2.1 h4 zero_le_one (by linarith only [hc.2.2.1])
    linarith only [this]
  have had1 : ∀ p ∈ O, Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.Zm W)
      (pt hG U (w p.2)) := fun p hp => by
    have h := hadm _ (h𝓛' p hp) 1 h1CA
    rwa [mixW_one] at h
  have hg : ∀ p ∈ O, AnalyticAt ℂ (fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr => (p.1, w p.2)) p := fun p hp =>
    analyticAt_fst.prod (AnalyticAt.comp (g := w) (f := fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr => p.2)
      (hw _ (h𝓛' p hp)) analyticAt_snd)
  have hs' : ∀ p ∈ O, ∀ C ∈ W, C ∉ coarseSet S hj Z → ‖p.1 C‖ < Real.exp κ := fun p hp => by
    rw [hO] at hp; exact hp.1
  have eΓ : ∀ (Sb' : Set (Bd S n)), Sb' ⊆ bStarO S n → ∀ (R' R : Set (LBond (TT))) (i : Cix hG R') (k : Cix hG R),
      AnalyticOnNhd ℂ (fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr =>
        mop hG R' R (A.opΓ Sb' Z (A.ext0 Z W p.1) (pt hG U (w p.2))) i k) O := fun Sb' hSb' R' R i k p hp =>
    AnalyticAt.comp (g := fun p' : ((scaleGrid S (n + 1)).Idx → ℂ) × QuadCoord hG (S := TT) =>
      mop hG R' R (A.opΓ Sb' Z (A.ext0 Z W p'.1) (pt hG U p'.2)) i k)
      (f := fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr => (p.1, w p.2))
      (A.holoΓ hW hκ hκM (hs' p hp) (had1 p hp) hSb' R' R i k) (hg p hp)
  have eT : ∀ (R' R : Set (LBond (TT))) (i : Cix hG R') (k : Cix hG R),
      AnalyticOnNhd ℂ (fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr =>
        mop hG R' R (A.opT Sb Z (A.ext0 Z W p.1) (pt hG U (w p.2))) i k) O := fun R' R i k p hp =>
    AnalyticAt.comp (g := fun p' : ((scaleGrid S (n + 1)).Idx → ℂ) × QuadCoord hG (S := TT) =>
      mop hG R' R (A.opT Sb Z (A.ext0 Z W p'.1) (pt hG U p'.2)) i k)
      (f := fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr => (p.1, w p.2))
      (A.holoT hW hκ hκM (hs' p hp) (had1 p hp) hSb R' R i k) (hg p hp)
  have hS0 : S₀ S n Sb Z ⊆ bStarO S n := fun b hb => hSb hb.1
  unfold fI
  refine condI_integral_analytic hOo (fun p hp => (hf p hp).1) (by linarith only [hγ]) hα0 hα hη0
    (fun p hp => A.fld_meas (Sb := Sb) (Z := Z) (hΦm _ (h𝓛' p hp))) (fun p hp => A.fld_grow hα0 (hΦ _ (h𝓛' p hp)))
    (fun p hp => (hf p hp).2.1) (fun p hp => (hf p hp).2.2) hr hτ hτ4 (fun i k => ?_) (fun i k => ?_) hra
    (fun x p hp => ?_)
  · exact fun p hp => analyticAt_const.mul ((eΓ _ hS0 _ _ i k p hp).add (eΓ _ hS0 _ _ k i p hp))
  · unfold Bs
    simp only [Matrix.mul_apply]
    exact fun p hp => Finset.analyticAt_fun_sum _ fun e _ => (eΓ _ hSb _ _ i e p hp).mul (eT _ _ e k p hp)
  · exact AnalyticAt.comp (g := fun l => Φ l (A.fld Sb Z x))
      (f := fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr => p.2) (hΦa _ (A.fld_lie x) _ (h𝓛' p hp)) analyticAt_snd

include hc hW hκ hκM hexp hU hSb in
/-- **The step F**: `f(s)` is continuous in a parameter `h` of the integrand, uniformly for `s` in compact subsets of the
polydisc. -/
theorem fI_tendsto {H : Type*} {l : Filter H} [l.IsCountablyGenerated] {w : QuadCoord hG (S := TT)}
    (hw : A.AdmT W CA U w) {Φ : H → Fd N S n → 𝔸} {Φ₀ : Fd N S n → 𝔸} {K : ℝ}
    (hΦ : ∀ᶠ h in l, LieMeas (G := G) (Φ h) ∧ Grow (G := G) (Φ h) K (alpG N cA ((S.L : ℝ) ^ S.mM)))
    (hΦ₀ : LieMeas (G := G) Φ₀) (hΦ₀' : Grow (G := G) Φ₀ K (alpG N cA ((S.L : ℝ) ^ S.mM)))
    (hlim : ∀ᵐ x ∂(volume : Measure (Cix hG (A.u₀ Sb Z) → ℝ)),
      Tendsto (fun h => Φ h (A.fld Sb Z x)) l (𝓝 (Φ₀ (A.fld Sb Z x))))
    {Ks : Set ((scaleGrid S (n + 1)).Idx → ℂ)} (hKs : IsCompact Ks)
    (hKs' : Ks ⊆ {s | ∀ C ∈ W, C ∉ coarseSet S hj Z → ‖s C‖ < Real.exp κ}) :
    TendstoUniformlyOn (fun h s => A.fI Sb Z (A.ext0 Z W s) (pt hG U w) 0 (Φ h))
      (fun s => A.fI Sb Z (A.ext0 Z W s) (pt hG U w) 0 Φ₀) l Ks := by
  obtain ⟨Os, hOs⟩ : ∃ Os : Set ((scaleGrid S (n + 1)).Idx → ℂ),
    Os = {s | ∀ C ∈ W, C ∉ coarseSet S hj Z → ‖s C‖ < Real.exp κ} := ⟨_, rfl⟩
  rw [← hOs] at hKs'
  have hOo : IsOpen Os := by
    rw [hOs]
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun C => isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (continuous_apply C).norm continuous_const
  have hsn : ∀ s ∈ Os, ∀ C, C ∉ coarseSet S hj Z → ‖A.ext0 Z W s C‖ ≤ Real.exp κ := fun s hs C hC' => by
    rw [hOs] at hs
    unfold ext0
    split_ifs with h
    · exact (hs C h.1 h.2).le
    · rw [norm_zero]; exact (Real.exp_pos _).le
  -- holomorphy and the bound for one integrand
  have hone : ∀ Ψ : Fd N S n → 𝔸, LieMeas (G := G) Ψ → Grow (G := G) Ψ K (alpG N cA ((S.L : ℝ) ^ S.mM)) →
      DifferentiableOn ℂ (fun s => A.fI Sb Z (A.ext0 Z W s) (pt hG U w) 0 Ψ) Os ∧
        ∀ s ∈ Os, ‖A.fI Sb Z (A.ext0 Z W s) (pt hG U w) 0 Ψ‖ ≤ K * Real.exp Z.card := fun Ψ h1 h2 => by
    constructor
    · intro s hs
      have h3 := A.fI_analytic hc hW hκ hκM hexp hU hSb (Z := Z) (𝓛 := (Set.univ : Set ℂ)) isOpen_univ (w := fun _ => w)
        (fun _ _ => analyticAt_const) (fun _ _ => hw) (Φ := fun _ => Ψ) (fun _ _ => h1) (fun _ _ => h2)
        (fun _ _ _ _ => analyticAt_const) rfl (r := fun _ => 0) (ϱ := 0)
        (fun _ _ => by simp [nsq, reV, imV]) (fun _ _ _ => analyticAt_const) (s, 0)
        ⟨by rw [hOs] at hs; exact hs, Set.mem_univ _⟩
      exact (AnalyticAt.comp (g := fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × ℂ =>
        A.fI Sb Z (A.ext0 Z W p.1) (pt hG U w) 0 Ψ) (f := fun s => (s, (0 : ℂ))) h3
        (analyticAt_id.prod analyticAt_const)).differentiableAt.differentiableWithinAt
    · intro s hs
      have h3 := A.fI_le hc hW hκ hκM hexp hU hSb (A.ext0_zero s) (hsn s hs) hw h1 h2 0
      refine h3.trans (le_of_eq ?_)
      simp [nsq, reV, imV]
  refine tendsto_unif_of_bound hOo hKs hKs' ?_ (hone Φ₀ hΦ₀ hΦ₀').1 (hone Φ₀ hΦ₀ hΦ₀').2 fun s hs => ?_
  · filter_upwards [hΦ] with h hh using hone _ hh.1 hh.2
  · obtain ⟨η, b, b₂, τ, hη0, hα, hτ, hτ4, hcard, hCr, hall⟩ := A.forms hc hW hκ hκM hexp hU hSb (Z := Z)
    obtain ⟨hQ, hB, hB₂⟩ := hall _ (A.ext0_zero s) (hsn s hs) w hw
    have hα0 := alpG_nonneg (N := N) hc.1.le ((S.L : ℝ) ^ S.mM)
    have hγ := F.γf_pos
    have hK : 0 ≤ K :=
      nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hΦ₀' 0 fun _ _ => G.zero_mem_lie)) (Real.exp_pos _)
    refine condI_integral_tendsto hQ (by linarith only [hγ]) hα0 hα hη0 ?_ ?_ hK _ _ hB hB₂ hτ hτ4 hlim
    · filter_upwards [hΦ] with h hh using A.fld_meas hh.1
    · filter_upwards [hΦ] with h hh using A.fld_grow hα0 hh.2

end Bound

end ActStep

end WalkFamilies
end CoreLean

end
