module

public import CoreLean.LAPotentials
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section

/-! # The constituent part of a potential is holomorphic if its terms are

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy": the last two terms of `eq:potential-pair` are
finite sums of the terms `f_{𝔠,Y₀}`. `Vcons_family_analyticAt`: if every term which enters `Vcons` at `Y` is holomorphic in
the parameter, so is `Vcons`.
* `Vcons_family_analyticAt`. -/

noncomputable section

namespace CoreLean
namespace RemainderLocal

variable {α κ : Type*} [DecidableEq α]

open Classical in
/-- **`Vcons` is holomorphic if its terms are** (see the module documentation). -/
theorem Vcons_family_analyticAt {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] (𝒰 : Finset α)
    (K₁₂ K₃ : Finset κ) (C : κ → Finset α) (e : Finset α → Finset α) (t : P → κ → Finset α → ℂ) (Y : Finset α)
    {p₀ : P} (h₁₂ : ∀ k ∈ K₁₂, C k ⊆ Y → AnalyticAt ℂ (fun p => t p k (Y \ C k)) p₀)
    (h₃ : ∀ Y₀ ∈ 𝒰.powerset, e Y₀ = Y → ∀ k ∈ K₃, C k ⊆ Y₀ → AnalyticAt ℂ (fun p => t p k (Y₀ \ C k)) p₀) :
    AnalyticAt ℂ (fun p => Vcons 𝒰 K₁₂ K₃ C e (t p) Y) p₀ := by
  unfold Vcons
  refine (Finset.analyticAt_fun_sum _ fun k hk => ?_).add
    (Finset.analyticAt_fun_sum _ fun Y₀ hY₀ => Finset.analyticAt_fun_sum _ fun k hk => ?_)
  · obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
    exact h₁₂ k hk1 hk2
  · obtain ⟨hY1, hY2⟩ := Finset.mem_filter.1 hY₀
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
    exact h₃ Y₀ hY1 hY2 k hk1 hk2

end RemainderLocal
end CoreLean
