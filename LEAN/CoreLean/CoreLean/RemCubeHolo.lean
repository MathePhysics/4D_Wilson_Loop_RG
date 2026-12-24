module

public import CoreLean.ParamTermHolo

@[expose] public section

/-! # The terms of the expansion are holomorphic in `A`

The proof of `lem:remainder-local`(ii): the terms `f_{□,Y}` are holomorphic in `A`. A term of `eq:parameter-expansion`
is the iterated integral of derivatives in the parameters of `s ↦ G(s, b(A))` at `s = 0`; if `G` is holomorphic at
every `(s, r)` with `s` in the open polydisc of the radius `e^κ > 1` and `r` in a set `R_g` (the data of the field with
parameters: `𝔤^c`-valued and small), and `b` is holomorphic with values in `R_g` on a ball about `0`, then on the open
set `O = {(A, s) | ‖A‖ < ρ, |s_i| < e^κ}`, stable under the change of one coordinate of `s` to a number of modulus at most
`1`, the function `(A, s) ↦ G(s, b(A))` is holomorphic, and `term_holo` applies.
* `term_comp_holo`. -/

open Metric

noncomputable section

namespace CoreLean
namespace ParamExp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] {W R : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup R] [NormedSpace ℂ R]

/-- **`A ↦ f_σ` of `f = G(·, b(A))` is holomorphic at `0`.** -/
theorem term_comp_holo {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (Rg : Set R) {G : (ι → ℂ) × R → E} {b : W → R}
    (hG : ∀ s r, (∀ i, ‖s i‖ < Real.exp κ) → r ∈ Rg → AnalyticAt ℂ G (s, r))
    (hb : ∀ w, ‖w‖ < ρ → AnalyticAt ℂ b w ∧ b w ∈ Rg) (l : List ι) (σ : Finset ι) :
    AnalyticAt ℂ (fun w => term l σ (fun s => G (s, b w)) 0) 0 := by
  have h1 : (1 : ℝ) < Real.exp κ := by
    have := Real.add_one_le_exp κ
    linarith
  set O : Set (W × (ι → ℂ)) := {p | ‖p.1‖ < ρ ∧ ∀ i, ‖p.2 i‖ < Real.exp κ}
  have hO : IsOpen O := by
    have h1 : IsOpen {p : W × (ι → ℂ) | ‖p.1‖ < ρ} :=
      isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
    have h2 : IsOpen {p : W × (ι → ℂ) | ∀ i, ‖p.2 i‖ < Real.exp κ} := by
      simp only [Set.setOf_forall]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt (continuous_norm.comp ((continuous_apply i).comp continuous_snd)) continuous_const
    exact h1.inter h2
  have hst : StableSet O := by
    intro p hp a z hz
    refine ⟨hp.1, fun i => ?_⟩
    by_cases hi : i = a
    · subst hi
      simp only [Function.update_self]
      linarith
    · simp only [Function.update_of_ne hi]
      exact hp.2 i
  have hF : AnalyticOnNhd ℂ (fun p : W × (ι → ℂ) => G (p.2, b p.1)) O := by
    intro p hp
    obtain ⟨hba, hbR⟩ := hb p.1 hp.1
    have hin : AnalyticAt ℂ (fun p : W × (ι → ℂ) => (p.2, b p.1)) p :=
      analyticAt_snd.prod (hba.comp analyticAt_fst)
    exact AnalyticAt.comp (g := G) (hG p.2 (b p.1) hp.2 hbR) hin
  have h0 : ((0 : W), (0 : ι → ℂ)) ∈ O := by
    refine ⟨by simpa using hρ, fun i => ?_⟩
    simp only [Pi.zero_apply, norm_zero]
    exact Real.exp_pos κ
  exact term_holo hO hst l σ hF h0

end ParamExp
end CoreLean
