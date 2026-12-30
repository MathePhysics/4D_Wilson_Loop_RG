module

public import CoreLean.WilsonLoop.Core.TwoPointMoments

/-!
# The form of a cell at affine data

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-energy`, "The data of the affine field": the second derivative `Φ''(0)[B, B] = ∑ K(c', c'') tr B(c') B(c'')` of the sum of a cell is exponentially small at data `B` which are affine in the position of the bond near the centre,
`B_μ(x) = g_μ + ∑_κ n_κ(x) G_{κμ}`. The terms with `G` in both arguments contain the moments `T_{μκ,νλ}` (`IsCellKernel.norm_pairMoment_le`). In a term with `g` in one argument the sum over this argument is a zeroth moment of the kernel, a seam error. The data away from
the centre contribute an error by the decay.

* `IsCellKernel.norm_sum_le`: the zeroth moments for a kernel with values in `ℂ`.
* `norm_sum_translates_moment_le`: the moments in the difference of the arguments from the sum over the translations (P).
* `IsCellKernel.norm_pairMoment_le_of_translates`: the moments of the kernel from the second moments of the polarisation of the torus.
* `kernelForm`: the form of a kernel.
* `IsCellKernel.norm_kernelForm_le_of_affine`: the bound at affine data.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Polarisation

variable {n : ℕ} [NeZero n] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The moments in the difference of the arguments from the sum over translations** (Core, the proof of `lem:cell-energy`, (P) and "The moments"): if the translates of a kernel `K(x, y)` by the elements of `T` have the sum `P(y - x)` up to `ε`, then
`∑_{x,y} f(y - x) K(x, y)` is `n⁴/#T` times `∑_z f(z) P(z)`, up to `n⁸ m ε/#T` for `|f| ≤ m`. In the Core `T` is the set of the translations of the grid `π_j`, with `n⁴/#T = M⁴`. -/
theorem norm_sum_translates_moment_le {K : (Fin 4 → ZMod n) → (Fin 4 → ZMod n) → ℂ} {P : (Fin 4 → ZMod n) → ℂ} {T : Finset (Fin 4 → ZMod n)} (hT : T.Nonempty) {ε η m : ℝ} (hP : ∀ x y, ‖∑ v ∈ T, K (x - v) (y - v) - P (y - x)‖ ≤ ε)
    {f : (Fin 4 → ZMod n) → ℝ} (hf : ∀ z, |f z| ≤ m) (hη : ‖∑ z, f z • P z‖ ≤ η) :
    ‖∑ x, ∑ y, f (y - x) • K x y‖ ≤ ((n : ℝ) ^ 4 * η + (n : ℝ) ^ 8 * (m * ε)) / #T := by
  have hcard : (#(univ : Finset (Fin 4 → ZMod n)) : ℝ) = (n : ℝ) ^ 4 := by simp [ZMod.card]
  have hT0 : (0 : ℝ) < #T := Nat.cast_pos.2 hT.card_pos
  have hm : 0 ≤ m := (abs_nonneg _).trans (hf 0)
  -- the sum over the translations
  have h1 : (#T : ℝ) • ∑ x, ∑ y, f (y - x) • K x y = ∑ x, ∑ y, f (y - x) • ∑ v ∈ T, K (x - v) (y - v) := by
    have h2 : ∀ v ∈ T, ∑ x, ∑ y, f (y - x) • K x y = ∑ x, ∑ y, f (y - x) • K (x - v) (y - v) := fun v _ ↦ by
      refine Fintype.sum_equiv (Equiv.addRight v) _ _ fun x ↦ Fintype.sum_equiv (Equiv.addRight v) _ _ fun y ↦ ?_
      simp only [Equiv.coe_addRight, add_sub_add_right_eq_sub, add_sub_cancel_right]
    calc (#T : ℝ) • ∑ x, ∑ y, f (y - x) • K x y = ∑ _v ∈ T, ∑ x, ∑ y, f (y - x) • K x y := by rw [sum_const, Nat.cast_smul_eq_nsmul]
      _ = ∑ v ∈ T, ∑ x, ∑ y, f (y - x) • K (x - v) (y - v) := sum_congr rfl h2
      _ = ∑ x, ∑ v ∈ T, ∑ y, f (y - x) • K (x - v) (y - v) := sum_comm
      _ = ∑ x, ∑ y, ∑ v ∈ T, f (y - x) • K (x - v) (y - v) := sum_congr rfl fun x _ ↦ sum_comm
      _ = _ := sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ smul_sum.symm
  have h2 : ∑ x : Fin 4 → ZMod n, ∑ y, f (y - x) • P (y - x) = ((n : ℝ) ^ 4) • ∑ z, f z • P z := by
    rw [sum_congr rfl fun x _ ↦ Fintype.sum_equiv (Equiv.subRight x) (fun y ↦ f (y - x) • P (y - x)) (fun z ↦ f z • P z) fun y ↦ rfl, sum_const, ← hcard, Nat.cast_smul_eq_nsmul]
  have h3 : ‖∑ x : Fin 4 → ZMod n, ∑ y, f (y - x) • (∑ v ∈ T, K (x - v) (y - v) - P (y - x))‖ ≤ (n : ℝ) ^ 8 * (m * ε) := by
    refine (norm_sum_le_of_le (n := fun _ ↦ (n : ℝ) ^ 4 * (m * ε)) _ fun x _ ↦ (norm_sum_le_of_le (n := fun _ ↦ m * ε) _ fun y _ ↦ ?_).trans_eq ?_).trans_eq ?_
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hf _) (hP x y) (norm_nonneg _) hm
    · rw [sum_const, nsmul_eq_mul, hcard]
    · rw [sum_const, nsmul_eq_mul, hcard]
      ring
  have h4 : (#T : ℝ) • ∑ x, ∑ y, f (y - x) • K x y = ((n : ℝ) ^ 4) • ∑ z, f z • P z + ∑ x, ∑ y, f (y - x) • (∑ v ∈ T, K (x - v) (y - v) - P (y - x)) := by
    rw [h1, ← h2, ← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun y _ ↦ by rw [smul_sub, add_sub_cancel]
  rw [le_div_iff₀ hT0, mul_comm]
  have h5 := congrArg norm h4
  rw [norm_smul, Real.norm_of_nonneg hT0.le] at h5
  rw [h5]
  refine (norm_add_le _ _).trans (add_le_add ?_ h3)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hη (by positivity)

/-- **The form of a kernel** (Core, the proof of `lem:cell-energy`): `∑ K_{μν}(x, y) b(B_μ(x), B'_ν(y))` for a bilinear form `b` of the values, the trace of the product in the Core. -/
def kernelForm (K : Fin 4 → Fin 4 → (Fin 4 → ZMod n) → (Fin 4 → ZMod n) → ℂ) (b : W →ₗ[ℝ] W →ₗ[ℝ] ℂ) (B B' : Fin 4 → (Fin 4 → ZMod n) → W) : ℂ :=
  ∑ μ, ∑ ν, ∑ x, ∑ y, K μ ν x y * b (B μ x) (B' ν y)

variable {K : Fin 4 → Fin 4 → (Fin 4 → ZMod n) → (Fin 4 → ZMod n) → ℂ} {b : W →ₗ[ℝ] W →ₗ[ℝ] ℂ}

theorem kernelForm_add_left (B₁ B₂ B' : Fin 4 → (Fin 4 → ZMod n) → W) : kernelForm K b (B₁ + B₂) B' = kernelForm K b B₁ B' + kernelForm K b B₂ B' := by
  simp only [kernelForm, Pi.add_apply, map_add, LinearMap.add_apply, mul_add, sum_add_distrib]

theorem kernelForm_add_right (B B₁ B₂ : Fin 4 → (Fin 4 → ZMod n) → W) : kernelForm K b B (B₁ + B₂) = kernelForm K b B B₁ + kernelForm K b B B₂ := by
  simp only [kernelForm, Pi.add_apply, map_add, mul_add, sum_add_distrib]

/-- A sum over the pairs of bonds of terms of size at most `m`. -/
theorem norm_sum_bonds_le {f : Fin 4 → Fin 4 → (Fin 4 → ZMod n) → (Fin 4 → ZMod n) → ℂ} {m : ℝ} (h : ∀ μ ν x y, ‖f μ ν x y‖ ≤ m) : ‖∑ μ, ∑ ν, ∑ x, ∑ y, f μ ν x y‖ ≤ 16 * (n : ℝ) ^ 8 * m := by
  have hc : (#(univ : Finset (Fin 4 → ZMod n)) : ℝ) = (n : ℝ) ^ 4 := by simp [ZMod.card]
  refine (norm_sum_le_of_le (n := fun _ ↦ 4 * ((n : ℝ) ^ 4 * ((n : ℝ) ^ 4 * m))) _ fun μ _ ↦ (norm_sum_le_of_le (n := fun _ ↦ (n : ℝ) ^ 4 * ((n : ℝ) ^ 4 * m)) _ fun ν _ ↦
    (norm_sum_le_of_le (n := fun _ ↦ (n : ℝ) ^ 4 * m) _ fun x _ ↦ (norm_sum_le_of_le (n := fun _ ↦ m) _ fun y _ ↦ h μ ν x y).trans_eq ?_).trans_eq ?_).trans_eq ?_).trans_eq ?_
  · rw [sum_const, nsmul_eq_mul, hc]
  · rw [sum_const, nsmul_eq_mul, hc]
  · rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
    norm_num
  · rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
    push_cast
    ring

namespace IsCellKernel

variable {C δ : ℝ}

/-- **The zeroth moments of the kernel of a cell are seam errors** (Core, the proof of `lem:cell-energy`, "The moments"), for a kernel with values in `ℂ`. -/
theorem norm_sum_le (h : IsCellKernel K C δ) (hn : Even n) (hδ : 0 ≤ δ) (μ ν : Fin 4) (y : Fin 4 → ZMod n) :
    ‖∑ x, K μ ν x y‖ ≤ 8 * (((n : ℝ) + 2) ^ 3 * (n : ℝ) ^ 4 * (C * Real.exp (-δ * ((n : ℝ) / 2 - 2)))) := by
  obtain ⟨φ, hφ, hφT⟩ := exists_dual_vector'' ℝ (∑ x, K μ ν x y)
  have h1 := (h.comp hφ).abs_sum_le hn hδ μ ν y
  rw [← map_sum, hφT] at h1
  simpa using h1

/-- **The moments of the kernel of a cell from the polarisation of the torus** (Core, the proof of `lem:cell-energy`, "The moments"): if the translates of `K` by the elements of `T` have the sum `P_{μν}(y - x)` up to `ε`, and the second moments of `P` are at most `η`, then
`|T_{μκ,νλ}| ≤ (n⁴ η + n⁸ (n/2)² ε)/#T + 10 (n + 2)¹³ C e^{-δ(n/2 - 2)}`. In the Core `P = Π - β_j Π^a`. -/
theorem norm_pairMoment_le_of_translates (h : IsCellKernel K C δ) (hn : Even n) (hδ : 0 ≤ δ) {P : Fin 4 → Fin 4 → (Fin 4 → ZMod n) → ℂ} {T : Finset (Fin 4 → ZMod n)} (hT : T.Nonempty) {ε η : ℝ}
    (hP : ∀ μ ν x y, ‖∑ v ∈ T, K μ ν (x - v) (y - v) - P μ ν (y - x)‖ ≤ ε) (hη : ∀ μ ν κ l, ‖∑ z, ((nc z κ : ℝ) * (nc z l : ℝ)) • P μ ν z‖ ≤ η) (μ κ ν l : Fin 4) :
    ‖pairMoment K μ κ ν l‖ ≤ ((n : ℝ) ^ 4 * η + (n : ℝ) ^ 8 * (((n : ℝ) / 2) ^ 2 * ε)) / #T + 10 * ((n : ℝ) + 2) ^ 13 * (C * Real.exp (-δ * ((n : ℝ) / 2 - 2))) :=
  h.norm_pairMoment_le hn hδ (fun μ ν κ l ↦ norm_sum_translates_moment_le hT (hP μ ν) (f := fun z ↦ (nc z κ : ℝ) * (nc z l : ℝ)) (fun z ↦ by
    rw [abs_mul, sq]
    exact mul_le_mul (abs_nc_le z κ) (abs_nc_le z l) (abs_nonneg _) (by positivity)) (hη μ ν κ l)) μ κ ν l

/-- **The form of a cell at affine data** (Core, the proof of `lem:cell-energy`, "The data of the affine field"): let `B_μ(x) = g_μ + ∑_κ n_κ(x) G_{κμ}` at the sites with `|n(x)|_∞ ≤ R`, let `B` and the affine data be at most `β` everywhere, and the moments of the kernel at most `τ`.
Then `|Φ(B, B)| ≤ c (256 τ γ² + (512 (n + 2)³ n⁸ e^{-δ(n/2 - 2)} + 64 n⁸ e^{-δR}) C β²)` for `|G| ≤ γ` and `|b(u, v)| ≤ c |u| |v|`. -/
theorem norm_kernelForm_le_of_affine (h : IsCellKernel K C δ) (hn : Even n) (hδ : 0 ≤ δ) {c : ℝ} (hc : 0 ≤ c) (hb : ∀ u v, ‖b u v‖ ≤ c * ‖u‖ * ‖v‖) {τ : ℝ} (hτ : ∀ μ κ ν l, ‖pairMoment K μ κ ν l‖ ≤ τ)
    {B : Fin 4 → (Fin 4 → ZMod n) → W} {g : Fin 4 → W} {H : Fin 4 → Fin 4 → W} {R β γ : ℝ} (hH : ∀ κ μ, ‖H κ μ‖ ≤ γ)
    (haff : ∀ μ x, (∀ i, |(nc x i : ℝ)| ≤ R) → B μ x = g μ + ∑ κ, (nc x κ : ℝ) • H κ μ) (hB : ∀ μ x, ‖B μ x‖ ≤ β) (hA : ∀ μ (x : Fin 4 → ZMod n), ‖g μ + ∑ κ, (nc x κ : ℝ) • H κ μ‖ ≤ β) :
    ‖kernelForm K b B B‖ ≤ c * (256 * τ * γ ^ 2 + (512 * ((n : ℝ) + 2) ^ 3 * (n : ℝ) ^ 8 * Real.exp (-δ * ((n : ℝ) / 2 - 2)) + 64 * (n : ℝ) ^ 8 * Real.exp (-δ * R)) * C * β ^ 2) := by
  have hC := h.nonneg
  have hβ : 0 ≤ β := (norm_nonneg _).trans (hB 0 0)
  have hγ : 0 ≤ γ := (norm_nonneg _).trans (hH 0 0)
  have hτ0 : 0 ≤ τ := (norm_nonneg _).trans (hτ 0 0 0 0)
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : Fin 4 → (Fin 4 → ZMod n) → W, A₀ = fun μ _ ↦ g μ := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : Fin 4 → (Fin 4 → ZMod n) → W, A₁ = fun μ x ↦ ∑ κ, (nc x κ : ℝ) • H κ μ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = B - (A₀ + A₁) := ⟨_, rfl⟩
  have hBD : B = A₀ + A₁ + D := by rw [hD]; abel
  have hA' : ∀ μ x, ‖(A₀ + A₁) μ x‖ ≤ β := fun μ x ↦ by rw [hA₀, hA₁]; exact hA μ x
  have hg : ∀ μ, ‖g μ‖ ≤ β := fun μ ↦ by
    have h1 := hA μ 0
    simpa [nc] using h1
  have hA₁' : ∀ μ x, ‖A₁ μ x‖ ≤ 2 * β := fun μ x ↦ by
    have h1 : A₁ μ x = (A₀ + A₁) μ x - g μ := by rw [hA₀]; simp
    rw [h1]
    exact (norm_sub_le _ _).trans (by linarith only [hA' μ x, hg μ])
  have hD' : ∀ μ x, ‖D μ x‖ ≤ 2 * β := fun μ x ↦ by
    rw [hD]
    exact (norm_sub_le _ _).trans (by linarith only [hA' μ x, hB μ x])
  have hD0 : ∀ μ x, (∀ i, |(nc x i : ℝ)| ≤ R) → D μ x = 0 := fun μ x hx ↦ by
    rw [hD, hA₀, hA₁]
    exact sub_eq_zero.2 (haff μ x hx)
  -- the data away from the centre
  obtain ⟨ε, hε⟩ : ∃ ε, ε = Real.exp (-δ * R) := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := hε ▸ (Real.exp_pos _).le
  have hdec : ∀ μ ν x y, (∃ i, R < |(nc x i : ℝ)|) ∨ (∃ i, R < |(nc y i : ℝ)|) → ‖K μ ν x y‖ ≤ C * ε := fun μ ν x y hxy ↦ by
    rw [hε]
    rcases hxy with ⟨i, hi⟩ | ⟨i, hi⟩
    · refine (h.norm_le μ ν x y i 0).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
      have h1 := mul_le_mul_of_nonneg_left (hi.le.trans (le_add_of_nonneg_right (abs_nonneg (nc y 0 : ℝ)))) hδ
      linarith only [h1]
    · refine (h.norm_le μ ν x y 0 i).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
      have h1 := mul_le_mul_of_nonneg_left (hi.le.trans (le_add_of_nonneg_left (abs_nonneg (nc x 0 : ℝ)))) hδ
      linarith only [h1]
  have hterm : ∀ u v : W, ‖u‖ ≤ 2 * β → ‖v‖ ≤ β → ‖b u v‖ ≤ 2 * c * β ^ 2 ∧ ‖b v u‖ ≤ 2 * c * β ^ 2 := fun u v hu hv ↦ by
    have h1 := mul_le_mul hu hv (norm_nonneg v) (by linarith only [hβ])
    have h2 := mul_le_mul_of_nonneg_left h1 hc
    exact ⟨(hb u v).trans (by linarith only [h2]), (hb v u).trans (by linarith only [h2])⟩
  have hcβ : 0 ≤ 2 * c * β ^ 2 := by positivity
  have hT1 : ‖kernelForm K b (A₀ + A₁) D‖ ≤ 16 * (n : ℝ) ^ 8 * (C * ε * (2 * c * β ^ 2)) := norm_sum_bonds_le fun μ ν x y ↦ by
    by_cases hy : ∀ i, |(nc y i : ℝ)| ≤ R
    · rw [hD0 ν y hy, map_zero, mul_zero, norm_zero]
      positivity
    · push Not at hy
      rw [norm_mul]
      exact mul_le_mul (hdec μ ν x y (.inr hy)) (hterm _ _ (hD' ν y) (hA' μ x)).2 (norm_nonneg _) (by positivity)
  have hT2 : ‖kernelForm K b D B‖ ≤ 16 * (n : ℝ) ^ 8 * (C * ε * (2 * c * β ^ 2)) := norm_sum_bonds_le fun μ ν x y ↦ by
    by_cases hx : ∀ i, |(nc x i : ℝ)| ≤ R
    · rw [hD0 μ x hx, map_zero, LinearMap.zero_apply, mul_zero, norm_zero]
      positivity
    · push Not at hx
      rw [norm_mul]
      exact mul_le_mul (hdec μ ν x y (.inl hx)) (hterm _ _ (hD' μ x) (hB ν y)).1 (norm_nonneg _) (by positivity)
  -- the terms with a constant argument
  obtain ⟨e₀, he₀⟩ : ∃ e₀, e₀ = 8 * (((n : ℝ) + 2) ^ 3 * (n : ℝ) ^ 4 * (C * Real.exp (-δ * ((n : ℝ) / 2 - 2)))) := ⟨_, rfl⟩
  have he0 : 0 ≤ e₀ := he₀ ▸ by positivity
  have hcard : (#(univ : Finset (Fin 4 → ZMod n)) : ℝ) = (n : ℝ) ^ 4 := by simp [ZMod.card]
  have hsum : ∀ f : Fin 4 → Fin 4 → (Fin 4 → ZMod n) → ℂ, ∀ m, (∀ μ ν y, ‖f μ ν y‖ ≤ m) → ‖∑ μ, ∑ ν, ∑ y, f μ ν y‖ ≤ 16 * (n : ℝ) ^ 4 * m := fun f m hf ↦ by
    refine (norm_sum_le_of_le (n := fun _ ↦ 4 * ((n : ℝ) ^ 4 * m)) _ fun μ _ ↦ (norm_sum_le_of_le (n := fun _ ↦ (n : ℝ) ^ 4 * m) _ fun ν _ ↦ (norm_sum_le_of_le (n := fun _ ↦ m) _ fun y _ ↦ hf μ ν y).trans_eq ?_).trans_eq ?_).trans_eq ?_
    · rw [sum_const, nsmul_eq_mul, hcard]
    · rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
      norm_num
    · rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
      push_cast
      ring
  have hT3 : ‖kernelForm K b A₀ (A₀ + A₁)‖ ≤ 16 * (n : ℝ) ^ 4 * (e₀ * (2 * c * β ^ 2)) := by
    have h1 : kernelForm K b A₀ (A₀ + A₁) = ∑ μ, ∑ ν, ∑ y, (∑ x, K μ ν x y) * b (g μ) ((A₀ + A₁) ν y) := sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ by
      rw [sum_comm]
      exact sum_congr rfl fun y _ ↦ by rw [sum_mul, hA₀]
    rw [h1]
    refine hsum _ _ fun μ ν y ↦ ?_
    rw [norm_mul]
    exact mul_le_mul (he₀ ▸ h.norm_sum_le hn hδ μ ν y) (hterm _ _ ((hg μ).trans (by linarith only [hβ])) (hA' ν y)).1 (norm_nonneg _) he0
  have hT4 : ‖kernelForm K b A₁ A₀‖ ≤ 16 * (n : ℝ) ^ 4 * (e₀ * (2 * c * β ^ 2)) := by
    have h1 : kernelForm K b A₁ A₀ = ∑ μ, ∑ ν, ∑ x, (∑ y, K ν μ y x) * b (A₁ μ x) (g ν) := sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ sum_congr rfl fun x _ ↦ by
      rw [sum_mul, hA₀]
      exact sum_congr rfl fun y _ ↦ by rw [h.symm μ ν x y]
    rw [h1]
    refine hsum _ _ fun μ ν x ↦ ?_
    rw [norm_mul]
    exact mul_le_mul (he₀ ▸ h.norm_sum_le hn hδ ν μ x) (hterm _ _ (hA₁' μ x) (hg ν)).1 (norm_nonneg _) he0
  -- the moments
  have hT5 : ‖kernelForm K b A₁ A₁‖ ≤ 256 * (τ * (c * γ ^ 2)) := by
    have hcomm : ∀ t : Fin 4 → Fin 4 → (Fin 4 → ZMod n) → (Fin 4 → ZMod n) → ℂ, ∑ x, ∑ y, ∑ κ, ∑ l, t κ l x y = ∑ κ, ∑ l, ∑ x, ∑ y, t κ l x y := fun t ↦
      calc ∑ x, ∑ y, ∑ κ, ∑ l, t κ l x y = ∑ x, ∑ κ, ∑ y, ∑ l, t κ l x y := sum_congr rfl fun x _ ↦ sum_comm
        _ = ∑ κ, ∑ x, ∑ y, ∑ l, t κ l x y := sum_comm
        _ = ∑ κ, ∑ x, ∑ l, ∑ y, t κ l x y := sum_congr rfl fun κ _ ↦ sum_congr rfl fun x _ ↦ sum_comm
        _ = ∑ κ, ∑ l, ∑ x, ∑ y, t κ l x y := sum_congr rfl fun κ _ ↦ sum_comm
    have h1 : kernelForm K b A₁ A₁ = ∑ μ, ∑ ν, ∑ κ, ∑ l, pairMoment K μ κ ν l * b (H κ μ) (H l ν) := sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ by
      refine (sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_).trans ((hcomm fun κ l x y ↦ ((nc x κ : ℝ) * (nc y l : ℝ)) • K μ ν x y * b (H κ μ) (H l ν)).trans
        (sum_congr rfl fun κ _ ↦ sum_congr rfl fun l _ ↦ ?_))
      · rw [hA₁]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, mul_sum, smul_sum, Complex.real_smul]
        rw [sum_comm]
        refine sum_congr rfl fun κ _ ↦ sum_congr rfl fun l _ ↦ ?_
        push_cast
        ring
      · simp only [pairMoment, sum_mul]
    rw [h1]
    refine (norm_sum_le_of_le (n := fun _ ↦ 64 * (τ * (c * γ ^ 2))) _ fun μ _ ↦ (norm_sum_le_of_le (n := fun _ ↦ 16 * (τ * (c * γ ^ 2))) _ fun ν _ ↦ (norm_sum_le_of_le (n := fun _ ↦ 4 * (τ * (c * γ ^ 2))) _ fun κ _ ↦
      (norm_sum_le_of_le (n := fun _ ↦ τ * (c * γ ^ 2)) _ fun l _ ↦ ?_).trans_eq ?_).trans_eq ?_).trans_eq ?_).trans_eq ?_
    · rw [norm_mul]
      have h2 := mul_le_mul (hH κ μ) (hH l ν) (norm_nonneg _) hγ
      have h3 := mul_le_mul_of_nonneg_left h2 hc
      exact mul_le_mul (hτ μ κ ν l) ((hb _ _).trans (by linarith only [h3])) (norm_nonneg _) hτ0
    all_goals
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
      push_cast
      ring
  -- the sum
  have hsplit : kernelForm K b B B = kernelForm K b A₀ (A₀ + A₁) + kernelForm K b A₁ A₀ + kernelForm K b A₁ A₁ + kernelForm K b (A₀ + A₁) D + kernelForm K b D B := by
    conv_lhs => rw [show kernelForm K b B B = kernelForm K b (A₀ + A₁ + D) B by rw [← hBD]]
    rw [kernelForm_add_left (A₀ + A₁) D B]
    congr 1
    conv_lhs => rw [hBD]
    rw [kernelForm_add_right (A₀ + A₁) (A₀ + A₁) D]
    congr 1
    rw [kernelForm_add_left A₀ A₁ (A₀ + A₁), kernelForm_add_right A₁ A₀ A₁, add_assoc]
  rw [hsplit]
  refine (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le hT3 hT4) hT5) hT1) hT2).trans (le_of_eq ?_)
  rw [he₀, ← hε]
  ring

end IsCellKernel

end WilsonLoop

end CoreLean

end
