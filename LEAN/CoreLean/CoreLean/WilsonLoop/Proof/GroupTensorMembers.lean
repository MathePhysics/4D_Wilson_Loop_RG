module

public import CoreLean.WilsonLoop.Core.ParameterCoefficientSchwarz

/-!
# Tensors with touched members — the coefficient estimate of [WL] §4

## Main definition

`tensorDisc x ρ` scales each component of size `x Y = |B'|_Y` up to radius `ρ`, retaining
the evaluation point `t = 1` even for a component larger than the radius.

## Main statement

`ParamExp.norm_coeff_one_le_prod_div_mul_prod` combines the coefficient bound with the product of
the member bounds and distributes the remaining exponential over the components.

## Implementation notes

For [WL] `lem:tensor-members`, take `ρ = min ε_H r_α`. The proof there uses `b_k ≤ r_α`.
The displayed `eq:expansion-condition` by itself gives only `b_k ≤ 2 √N r_α`. The application
in `prop:marked-size` has `b_k ≤ ρ / 2`, so the disc there is exactly the one in the text.
The estimates on this disc are inputs here, including analyticity of the product of
the transports and insertions. Membership of the moved pairs in the domains is separate.

## References

[WL] `lem:tensor-members`, `eq:member-radius`, `lem:tensor-size`, `prop:marked-size`.
-/

@[expose] public section

noncomputable section

open Metric Finset Function

namespace CoreLean.ParamExp

variable {ι Γ E : Type*} [Fintype ι] {σ : Finset ι} {R : ℝ}

/-- The open polydisc of [WL] `lem:tensor-members` in the parameters of the block.
Parameters outside the block stay at zero. -/
def openPolydisc (σ : Finset ι) (R : ℝ) : Set (ι → ℂ) :=
  ball 0 R ∩ {p | ∀ i ∉ σ, p i = 0}

/-- The real integration box lies inside the open parameter polydisc. -/
theorem unitBox_subset_openPolydisc (hR : 1 < R) :
    unitBox σ 0 ⊆ openPolydisc σ R := by
  exact fun _ hp ↦ ⟨unitBox_subset_ball hR (mem_ball_self (zero_lt_one.trans hR)) hp, hp.2⟩

variable [Fintype Γ] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **[WL] `lem:tensor-members` on the open parameter polydisc.** For `κ₁ ≥ 1`, the
closed polydisc of radius `1 + exp (κ₁ - 1)` lies strictly inside. Cauchy's estimate on
it gives the full decay `exp (-(κ₁ - 1) #σ)`, including at `κ₁ = 1`. -/
theorem norm_coeff_one_le_mul_exp_mul_prod_inv_of_openPolydisc
    {σ : Finset ι} {κ₁ F : ℝ} (hκ : 1 ≤ κ₁)
    {T : Γ → ℝ} (hT : ∀ Y, 1 ≤ T Y) {Φ : (Γ → ℂ) → (ι → ℂ) → E}
    (hΦ : ∀ t ∈ Set.univ.pi fun Y ↦ closedBall (0 : ℂ) (T Y),
      AnalyticOnNhd ℂ (Φ t) (openPolydisc σ (Real.exp κ₁)))
    (hd : ∀ p ∈ unitBox σ 0,
      DifferentiableOn ℂ (fun t ↦ Φ t p) (Set.univ.pi fun Y ↦ closedBall (0 : ℂ) (T Y)))
    (hF : ∀ t ∈ Set.univ.pi (fun Y ↦ closedBall (0 : ℂ) (T Y)),
      ∀ p ∈ openPolydisc σ (Real.exp κ₁), ‖Φ t p‖ ≤ F)
    (h0 : ∀ t ∈ Set.univ.pi (fun Y ↦ closedBall (0 : ℂ) (T Y)), ∀ Y, t Y = 0 →
      ∃ Δ ∈ σ, ∀ p ∈ unitBox σ 0, Φ t (update p Δ 1) = Φ t (update p Δ 0)) :
    ‖coeff σ (Φ 1) 0‖ ≤ F * Real.exp (-(κ₁ - 1) * σ.card) * ∏ Y, (T Y)⁻¹ := by
  have hR : 1 < 1 + Real.exp (κ₁ - 1) := lt_add_of_pos_right _ (Real.exp_pos _)
  have hlt : 1 + Real.exp (κ₁ - 1) < Real.exp κ₁ := by
    have he := Real.one_le_exp_iff.2 (sub_nonneg.2 hκ)
    calc
      _ ≤ Real.exp (κ₁ - 1) * 2 := by linarith
      _ < Real.exp (κ₁ - 1) * Real.exp 1 :=
        mul_lt_mul_of_pos_left (by linarith [Real.exp_one_gt_d9]) (Real.exp_pos _)
      _ = _ := by rw [← Real.exp_add, sub_add_cancel]
  have hsub : closedPolydisc σ (1 + Real.exp (κ₁ - 1)) 0 ⊆ openPolydisc σ (Real.exp κ₁) := by
    intro p hp
    refine ⟨mem_ball_zero_iff.2 ((pi_norm_le_iff_of_nonneg
      (zero_le_one.trans hR.le)).2 ?_ |>.trans_lt hlt), hp.2⟩
    intro i
    by_cases hi : i ∈ σ
    · exact hp.1 i hi
    · simpa [hp.2 i hi] using zero_le_one.trans hR.le
  have h1 : (1 : Γ → ℂ) ∈ Set.univ.pi fun Y ↦ closedBall (0 : ℂ) (T Y) :=
    fun Y _ ↦ by simpa using hT Y
  refine (norm_coeff_le_div_pow_mul_prod hR (fun Y ↦ zero_lt_one.trans_le (hT Y))
    (fun t ht ↦ (hΦ t ht).mono hsub) hd (fun t ht p hp ↦ hF t ht p (hsub hp)) h0 h1).trans_eq ?_
  simp only [Pi.one_apply, norm_one, one_mul, add_sub_cancel_left, div_eq_mul_inv]
  rw [mul_comm _ (#σ : ℝ), Real.exp_nat_mul, Real.exp_neg, inv_pow]

end CoreLean.ParamExp

namespace CoreLean.WilsonLoop

open ParamExp

variable {Γ : Type*}

/-- The disc of component scalings in [WL] `lem:tensor-members`, enlarged if necessary
to contain the evaluation point. A zero component puts no restriction on its scalar. -/
def tensorDisc (x : Γ → ℝ) (ρ : ℝ) : Set (Γ → ℂ) :=
  {t | ∀ Y, ‖t Y‖ * x Y ≤ max ρ (x Y)}

@[simp] theorem one_mem_tensorDisc (x : Γ → ℝ) (ρ : ℝ) : 1 ∈ tensorDisc x ρ := by
  intro Y
  simp

/-- On the support in [WL] `prop:marked-size`, no enlargement is needed. -/
theorem mem_tensorDisc_iff {x : Γ → ℝ} {ρ : ℝ} (h : ∀ Y, x Y ≤ ρ) {t : Γ → ℂ} :
    t ∈ tensorDisc x ρ ↔ ∀ Y, ‖t Y‖ * x Y ≤ ρ := by
  simp [tensorDisc, max_eq_left (h _)]

end CoreLean.WilsonLoop

namespace CoreLean.ParamExp

open WilsonLoop

variable {Γ : Type*}

/-- **Coefficient estimate of [WL] `lem:tensor-members`**. The group has cubes `σ`,
component sizes `n Y` and transport cost `exp ((1 + A) #σ)`, with
`A = 4 Λ̄ M c'_π ‖a'‖_∞`. The factors `I t p w` are the insertions on the moved pairs.
Any upper bounds `U w` work, in particular their norm suprema. The locality hypothesis
`h0` expresses independence of one cube parameter when its scaled component vanishes. -/
theorem norm_coeff_one_le_prod_div_mul_prod {ι W E : Type*} [Fintype Γ] [Fintype ι] [Fintype W]
    [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : W → Type*} [∀ w, SeminormedAddCommGroup (F w)] {σ : Finset ι} {n : Γ → ℕ}
    (hn : ∑ Y, n Y = #σ) {κ ρ A : ℝ} (hκ : 1 ≤ κ) (hρ : 0 < ρ) {x : Γ → ℝ}
    (hx : ∀ Y, 0 ≤ x Y)
    {Φ : (Γ → ℂ) → (ι → ℂ) → E} (I : (Γ → ℂ) → (ι → ℂ) → ∀ w, F w) {U : W → ℝ}
    (hp : ∀ t ∈ tensorDisc x ρ, AnalyticOnNhd ℂ (Φ t) (openPolydisc σ (Real.exp κ)))
    (ht : ∀ p ∈ unitBox σ 0, DifferentiableOn ℂ (fun t ↦ Φ t p) (tensorDisc x ρ))
    (h0 : ∀ t ∈ tensorDisc x ρ, ∀ Y, ‖t Y‖ * x Y = 0 → ∃ Δ ∈ σ,
      ∀ p ∈ unitBox σ 0, Φ t (update p Δ 1) = Φ t (update p Δ 0))
    (hI : ∀ t ∈ tensorDisc x ρ, ∀ p ∈ openPolydisc σ (Real.exp κ),
      ∀ w, ‖I t p w‖ ≤ U w)
    (hΦ : ∀ t ∈ tensorDisc x ρ, ∀ p ∈ openPolydisc σ (Real.exp κ),
      ‖Φ t p‖ ≤ Real.exp ((1 + A) * #σ) * ∏ w, ‖I t p w‖) :
    ‖coeff σ (Φ 1) 0‖ ≤ Real.exp (A * #σ) *
      (∏ Y, x Y / ρ * Real.exp (-(κ - 2) * n Y)) * ∏ w, U w := by
  have he : 1 < Real.exp κ := Real.one_lt_exp_iff.2 (by linarith)
  have hbox := unitBox_subset_openPolydisc (σ := σ) he
  have hU (w) : 0 ≤ U w := (norm_nonneg _).trans (hI 1 (one_mem_tensorDisc x ρ) _
    ⟨mem_ball_self (Real.exp_pos κ), fun _ _ ↦ rfl⟩ w)
  by_cases hz : ∃ Y, x Y = 0
  · obtain ⟨Y, hY⟩ := hz
    obtain ⟨Δ, hΔ, h⟩ := h0 1 (one_mem_tensorDisc x ρ) Y (by rw [hY, mul_zero])
    rw [coeff_eq_zero_of_update hΔ ((hp 1 (one_mem_tensorDisc x ρ)).mono hbox) h, norm_zero]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (prod_nonneg fun i _ ↦
      mul_nonneg (div_nonneg (hx i) hρ.le) (Real.exp_pos _).le)) (prod_nonneg fun i _ ↦ hU i)
  have hpos (Y) := (hx Y).lt_of_ne (Ne.symm fun h ↦ hz ⟨Y, h⟩)
  let T := fun Y ↦ max ρ (x Y) / x Y
  have hT (Y) : 1 ≤ T Y := (one_le_div (hpos Y)).2 (le_max_right _ _)
  have hdisc : Set.univ.pi (fun Y ↦ closedBall (0 : ℂ) (T Y)) ⊆ tensorDisc x ρ :=
    fun t h Y ↦ (le_div_iff₀ (hpos Y)).1 (mem_closedBall_zero_iff.1 (h Y trivial))
  have hbound := norm_coeff_one_le_mul_exp_mul_prod_inv_of_openPolydisc (σ := σ) hκ hT (Φ := Φ)
    (F := Real.exp ((1 + A) * #σ) * ∏ w, U w) (fun t h ↦ hp t (hdisc h))
    (fun p h ↦ (ht p h).mono hdisc)
    (fun t h p h' ↦ (hΦ t (hdisc h) p h').trans (mul_le_mul_of_nonneg_left
      (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun w _ ↦ hI t (hdisc h) p h' w)
      (Real.exp_pos _).le))
    (fun t h Y hY ↦ h0 t (hdisc h) Y (by simp [hY]))
  have hinv (Y) : (T Y)⁻¹ ≤ x Y / ρ := by
    unfold T
    rw [inv_div]
    exact div_le_div_of_nonneg_left (hx Y) hρ (le_max_left _ _)
  refine hbound.trans ((mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun Y _ ↦ inv_nonneg.2 (zero_le_one.trans (hT Y))) fun Y _ ↦ hinv Y)
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le (prod_nonneg fun w _ ↦ hU w))
      (Real.exp_pos _).le)).trans_eq ?_)
  rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, ← Nat.cast_sum, hn,
    show (1 + A) * (#σ : ℝ) = A * #σ + (-(κ - 2) * #σ) - (-(κ - 1) * #σ) by ring,
    Real.exp_sub, Real.exp_add]
  field_simp

end CoreLean.ParamExp
