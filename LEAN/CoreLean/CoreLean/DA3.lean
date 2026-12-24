module

public import CoreLean.DA2

@[expose] public section

/-! # `lem:direct-action`, DA3: the bound

`D^a(t) = ∂_τA(wh^{(j)}_z, e^{ia₀(t + τζ)𝓗}𝐔)|_{τ=0}` (`Da`). Each summand of the weighted action is a holomorphic
function of `τ` (`analyticAt_actionTerm_expMul`), so `D^a(t)` is the sum of the weighted derivatives of the summands;
by Cauchy's estimate on the unit disc and `plaquette_disc_bound`, the derivative of the summand of a plaquette whose base
point lies in the support of `h^{(j)}_z` is at most `21ρ(√Nα + 10ρ)(a₀/a_j)⁴`, `ρ = (2 + c_ζ)h` (its corners lie in the
cube `X'` of the radius `a_j + a₀` about `z`, `cubeX`). The support has at most `(2a_j/a₀)⁴` sites
(`card_hBase_support`), each the base point of six plaquettes, so that
`|D^a(t)| ≤ 2016ρ(√Nα + 10ρ) ≤ C_da(2 + c_ζ)(α + (2 + c_ζ)h)h`, `C_da = 28800√N`.
* `cubeX`, `Da`, `cd_unit_le'`, `corner_mem_cubeX`, `differentiableAt_term`, `hasDerivAt_actionW_term`,
  `direct_action_bound`. -/

open scoped Matrix.Norms.L2Operator
open Metric

noncomputable section

namespace CoreLean
namespace DirectAction

open MovedPlaquette LatticePaths RegularAverages

variable {N n : ℕ} [NeZero N] [NeZero n]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`X'`**: the sites within `a_j + a₀` of `z` in every coordinate (in the unit `a₀`, `a_j = L^ja₀`). -/
def cubeX (L j : ℕ) (z : Site n) : Set (Site n) := {y | ∀ μ, Blocks.cd (y μ - z μ) ≤ L ^ j + 1}

/-- **`D^a(t)`** with the weight `wt`. -/
def Da (η : ℝ) (wt : Site n → ℝ) (U : Config N n) (H : Form1 N n) (ζ : Site n → ℝ) (t : ℂ) : ℂ :=
  deriv (fun τ : ℂ => actionW wt (expMul (η : ℂ) (zform t τ ζ H) U)) 0

omit [NeZero N] in
lemma cd_unit_le' (μ ν : Fin 4) : Blocks.cd ((unit n μ) ν) ≤ 1 := by
  unfold unit
  by_cases h : ν = μ
  · subst h; rw [Pi.single_eq_same]
    have := Blocks.cd_intCast_le (N := n) 1
    simpa using this
  · rw [Pi.single_eq_of_ne h]; simp [Blocks.cd]

omit [NeZero N] in
/-- The corners of a plaquette based in the support of `h^{(j)}_z` lie in `X'`. -/
lemma corner_mem_cubeX {L j : ℕ} (hL : 0 < L) {z x : Site n} (hx : hBase L j z x ≠ 0) {d : Site n}
    (hd : ∀ κ, Blocks.cd (d κ) ≤ 2) : x + d ∈ cubeX L j z := by
  intro κ
  have h0 := hBase_ne_zero hL hx κ
  have t1 := Blocks.cd_add_le (x κ - z κ) (d κ)
  have e : (x + d) κ - z κ = (x κ - z κ) + d κ := by simp only [Pi.add_apply]; ring
  rw [e]
  have := hd κ
  omega

omit [NeZero N] in
lemma cd_add_units (μ ν κ : Fin 4) : Blocks.cd ((unit n μ + unit n ν) κ) ≤ 2 := by
  have := Blocks.cd_add_le ((unit n μ) κ) ((unit n ν) κ)
  have h1 := cd_unit_le' (n := n) μ κ
  have h2 := cd_unit_le' (n := n) ν κ
  simp only [Pi.add_apply]
  omega

omit [NeZero N] [NeZero n] in
lemma zform_eq (t τ : ℂ) (ζ : Site n → ℝ) (H : Form1 N n) :
    zform t τ ζ H = zform t 0 ζ H + τ • (fun μ y => (ζ y : ℂ) • H μ y) := by
  funext μ y
  simp only [zform, Pi.add_apply, Pi.smul_apply, zero_mul, add_zero, smul_smul, add_smul]

omit [NeZero N] in
/-- The summand of a plaquette is differentiable in `τ`. -/
lemma differentiableAt_term (U : Config N n) (H : Form1 N n) (ζ : Site n → ℝ) (t : ℂ) (η : ℝ) (μ ν : Fin 4)
    (x : Site n) (τ₀ : ℂ) :
    DifferentiableAt ℂ (fun τ : ℂ => actionTerm (expMul (η : ℂ) (zform t τ ζ H) U) μ ν x) τ₀ := by
  have hA := analyticAt_actionTerm_expMul (η : ℂ) U (zform t τ₀ ζ H) μ ν x
  have e : (fun τ : ℂ => zform t τ ζ H) = fun τ => zform t 0 ζ H + τ • (fun μ y => (ζ y : ℂ) • H μ y) :=
    funext fun τ => zform_eq t τ ζ H
  have hz : DifferentiableAt ℂ (fun τ : ℂ => zform t τ ζ H) τ₀ := by
    rw [e]
    exact (differentiableAt_const _).add (differentiableAt_id.smul_const _)
  show DifferentiableAt ℂ ((fun A => actionTerm (expMul (η : ℂ) A U) μ ν x) ∘ (fun τ : ℂ => zform t τ ζ H)) τ₀
  exact hA.differentiableAt.comp τ₀ hz

/-- **`D^a` is the weighted sum of the derivatives of the summands.** -/
lemma hasDerivAt_actionW_term (wt : Site n → ℝ) (U : Config N n) (H : Form1 N n) (ζ : Site n → ℝ) (t : ℂ)
    (η : ℝ) :
    HasDerivAt (fun τ : ℂ => actionW wt (expMul (η : ℂ) (zform t τ ζ H) U))
      (∑ x : Site n, ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then (wt x : ℂ) *
        deriv (fun τ : ℂ => actionTerm (expMul (η : ℂ) (zform t τ ζ H) U) μ ν x) 0 else 0) 0 := by
  unfold actionW
  refine HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun μ _ => HasDerivAt.fun_sum fun ν _ => ?_
  split_ifs
  · exact ((differentiableAt_term U H ζ t η μ ν x 0).hasDerivAt).const_mul _
  · exact hasDerivAt_const _ _

/-- **`lem:direct-action`, the bound** (see the module documentation). -/
theorem direct_action_bound (hN : 1 ≤ N) {L j : ℕ} (hL : 0 < L) (z : Site n) (w : Site n → ℝ)
    (hw : ∀ y ∈ cubeX L j z, 0 ≤ w y ∧ w y ≤ 1) (U : Config N n) (H : Form1 N n) (ζ : Site n → ℝ)
    {η h c α : ℝ} (hη : 0 < η) (hh : 0 ≤ h) (hc : 0 ≤ c) (hα : 0 ≤ α) (hsm : Real.sqrt N * α ≤ 1 / 512)
    (hρ : (2 + c) * h ≤ 1 / 512)
    (hAd : ∀ μ y, y ∈ cubeX L j z → y + unit n μ ∈ cubeX L j z → ∀ Z : Mat, ‖Ad (U μ y) Z‖ ≤ 2 * ‖Z‖)
    (hP : ∀ μ ν y, μ ≠ ν → PlaqIn (cubeX L j z) μ ν y →
      hs (((plaq U μ ν y : GLN) : Mat) - 1) ≤ α * (η / ((L : ℝ) ^ j * η)) ^ 2)
    (hH : ∀ μ y, y ∈ cubeX L j z → y + unit n μ ∈ cubeX L j z → (L : ℝ) ^ j * η * ‖H μ y‖ ≤ h)
    (hD : ∀ μ ν y, PlaqIn (cubeX L j z) μ ν y → ((L : ℝ) ^ j * η) ^ 2 * ‖Dcov U H η μ ν y‖ ≤ h)
    (hζ : ∀ y ∈ cubeX L j z, 0 ≤ ζ y ∧ ζ y ≤ 1)
    (hdζ : ∀ μ y, y ∈ cubeX L j z → y + unit n μ ∈ cubeX L j z →
      |ζ (y + unit n μ) - ζ y| ≤ c * η / ((L : ℝ) ^ j * η))
    {t : ℂ} (ht : ‖t‖ ≤ 1) :
    ‖Da η (fun x => w x * hBase L j z x) U H ζ t‖ ≤ 28800 * Real.sqrt N * (2 + c) * (α + (2 + c) * h) * h := by
  classical
  set a : ℝ := (L : ℝ) ^ j * η with hadef
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLj : (1 : ℝ) ≤ (L : ℝ) ^ j := one_le_pow₀ hL1
  have ha : η ≤ a := by rw [hadef]; nlinarith only [hLj, hη]
  have ha0 : 0 < a := lt_of_lt_of_le hη ha
  set ρ := (2 + c) * h with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  set M : ℝ := 21 * ρ * (Real.sqrt N * α + 10 * ρ) * (η / a) ^ 4 with hMdef
  have hM0 : 0 ≤ M := by positivity
  -- the derivative of one summand based in the support
  have hterm : ∀ x μ ν, μ ≠ ν → hBase L j z x ≠ 0 →
      ‖deriv (fun τ : ℂ => actionTerm (expMul (η : ℂ) (zform t τ ζ H) U) μ ν x) 0‖ ≤ M := by
    intro x μ ν hne hx
    have hX : ∀ d : Site n, (∀ κ, Blocks.cd (d κ) ≤ 2) → x + d ∈ cubeX L j z :=
      fun d hd => corner_mem_cubeX hL hx hd
    have h0 : x ∈ cubeX L j z := by simpa using hX 0 (fun κ => by simp [Blocks.cd])
    have hμ : x + unit n μ ∈ cubeX L j z := hX _ fun κ => (cd_unit_le' μ κ).trans (by norm_num)
    have hν : x + unit n ν ∈ cubeX L j z := hX _ fun κ => (cd_unit_le' ν κ).trans (by norm_num)
    have hμν : x + unit n μ + unit n ν ∈ cubeX L j z := by
      rw [add_assoc]; exact hX _ (cd_add_units μ ν)
    have hνμ : x + unit n ν + unit n μ ∈ cubeX L j z := by
      rw [add_assoc, add_comm (unit n ν)]; exact hX _ (cd_add_units μ ν)
    have hPq : PlaqIn (cubeX L j z) μ ν x := ⟨h0, hμ, hν, hμν⟩
    have hPq' : PlaqIn (cubeX L j z) ν μ x := ⟨h0, hν, hμ, hνμ⟩
    set f : ℂ → ℂ := fun τ => actionTerm (expMul (η : ℂ) (zform t τ ζ H) U) μ ν x -
      actionTerm (expMul (η : ℂ) (zform t 0 ζ H) U) μ ν x with hfdef
    have hfd : Differentiable ℂ f := fun τ => (differentiableAt_term U H ζ t η μ ν x τ).sub_const _
    have hderiv : deriv f 0 = deriv (fun τ : ℂ => actionTerm (expMul (η : ℂ) (zform t τ ζ H) U) μ ν x) 0 := by
      rw [hfdef, deriv_sub_const]
    rw [← hderiv]
    have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := 1) (C := M) (f := f) one_pos
      hfd.diffContOnCl (fun τ hτ => ?_)
    · simpa using hC
    have hτ1 : ‖τ‖ ≤ 1 := by
      rw [mem_sphere_zero_iff_norm] at hτ; exact hτ.le
    exact plaquette_disc_bound hN U H ζ hη ha hh hc hα hsm hρ μ ν x (hAd μ x h0 hμ) (hAd ν x h0 hν)
      (hP μ ν x hne hPq) (hH μ x h0 hμ) (hH ν _ hμ hμν) (hH μ _ hν hνμ) (hH ν x h0 hν) (hD μ ν x hPq)
      (hD ν μ x hPq') (hζ x h0) (hζ _ hμ) (hζ _ hν) (hdζ μ x h0 hμ) (hdζ ν x h0 hν) ht hτ1
  -- the sum
  rw [Da, (hasDerivAt_actionW_term _ U H ζ t η).deriv]
  have hsite : ∀ x : Site n, ‖∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then ((w x * hBase L j z x : ℝ) : ℂ) *
      deriv (fun τ : ℂ => actionTerm (expMul (η : ℂ) (zform t τ ζ H) U) μ ν x) 0 else 0‖ ≤
      if hBase L j z x ≠ 0 then 6 * M else 0 := by
    intro x
    by_cases hx : hBase L j z x = 0
    · simp [hx]
    · simp only [ne_eq, hx, not_false_eq_true, ↓reduceIte]
      have hx0 : x ∈ cubeX L j z := by simpa using corner_mem_cubeX hL hx (d := 0) (fun κ => by simp [Blocks.cd])
      have hwx : ‖((w x * hBase L j z x : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        have := hw x hx0
        have h1 := hBase_nonneg L j z x
        have h2 := hBase_le_one hL j z x
        constructor <;> nlinarith only [this, h1, h2]
      have hb : ∀ μ ν : Fin 4, ‖(if μ < ν then ((w x * hBase L j z x : ℝ) : ℂ) *
          deriv (fun τ : ℂ => actionTerm (expMul (η : ℂ) (zform t τ ζ H) U) μ ν x) 0 else 0)‖ ≤
          if μ < ν then M else 0 := by
        intro μ ν
        split_ifs with hl
        · rw [norm_mul]
          have := hterm x μ ν (ne_of_lt hl) hx
          calc _ ≤ 1 * M := mul_le_mul hwx this (norm_nonneg _) zero_le_one
            _ = M := one_mul M
        · simp
      calc _ ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, ‖(if μ < ν then ((w x * hBase L j z x : ℝ) : ℂ) *
            deriv (fun τ : ℂ => actionTerm (expMul (η : ℂ) (zform t τ ζ H) U) μ ν x) 0 else 0)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => norm_sum_le _ _)
        _ ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, (if μ < ν then M else 0) :=
            Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => hb μ ν
        _ = 6 * M := by simp [Fin.sum_univ_four]; ring
  have hcard := card_hBase_support (n := n) hL j z
  calc _ ≤ ∑ x : Site n, ‖∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then ((w x * hBase L j z x : ℝ) : ℂ) *
        deriv (fun τ : ℂ => actionTerm (expMul (η : ℂ) (zform t τ ζ H) U) μ ν x) 0 else 0‖ := norm_sum_le _ _
    _ ≤ ∑ x : Site n, (if hBase L j z x ≠ 0 then 6 * M else 0) := Finset.sum_le_sum fun x _ => hsite x
    _ = ((Finset.univ.filter fun x : Site n => hBase L j z x ≠ 0).card : ℝ) * (6 * M) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * L ^ j) ^ 4 : ℕ) * (6 * M) := by
        gcongr
    _ = 2016 * ρ * (Real.sqrt N * α + 10 * ρ) := by
        rw [hMdef, hadef]
        have hη' : η ≠ 0 := hη.ne'
        have hL' : (L : ℝ) ^ j ≠ 0 := by positivity
        push_cast
        field_simp
        ring
    _ ≤ 28800 * Real.sqrt N * (2 + c) * (α + (2 + c) * h) * h := by
        have hsN : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
        have e : 28800 * Real.sqrt N * (2 + c) * (α + (2 + c) * h) * h = 28800 * Real.sqrt N * ρ * (α + ρ) := by
          rw [hρdef]; ring
        rw [e]
        have h1 : 2016 * ρ * (Real.sqrt N * α) ≤ 28800 * Real.sqrt N * ρ * α := by
          nlinarith only [hρ0, hα, Real.sqrt_nonneg (N : ℝ), mul_nonneg hρ0 (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) hα)]
        have h2 : 2016 * ρ * (10 * ρ) ≤ 28800 * Real.sqrt N * ρ * ρ := by
          nlinarith only [hsN, mul_nonneg hρ0 hρ0]
        nlinarith only [h1, h2]

end DirectAction
end CoreLean
