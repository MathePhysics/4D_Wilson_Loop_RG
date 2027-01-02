module

public import CoreLean.WilsonLoop.Core.OperationFamily
public import CoreLean.WilsonLoop.Core.SmallSystems

@[expose] public section

/-!
# The decay over the collar beats the radii of the boundary fields of an operation

Core, `lem:chain-boundary-fields`, the remark after it: `e^{-δM₂R_i}` is smaller than every power of the coupling, so the boundary field in a treated component is smaller than any given part of the radius `𝔡_i`.

* `forSmall_fieldDecay`: this for the operations at small couplings.
-/

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The decay over the collar beats the radius `𝔡_i`** (Core, `lem:chain-boundary-fields`, `eq:boundary-field-bound`), with any given constant and rate. -/
theorem forSmall_fieldDecay (B : OperationBase G) {C₀ δ : OperationConstants G B → ℝ} (hC₀ : ∀ K, 0 ≤ C₀ K) (hδ : ∀ K, 0 < δ K) : ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦
    ∀ i, 1 ≤ i → i ≤ C.k → C₀ K * Real.exp (-(δ K * (C.M₂ * C.R i))) ≤ 1 / 8 * S.Φ.c.boundaryFieldRadius i := by
  refine ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun T f c ϖ hf _ _ _ h₁ h₂ h₃ ↦ ?_⟩⟩
  obtain ⟨γ₁, hγ₁, hγ₁1, H⟩ := forSmall_field T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ (K := 4 * C₀ K) (δ := δ K) (ch := K.ch) (mul_nonneg (by norm_num) (hC₀ K)) (hδ K) K.hcθ.2.1
  refine ⟨γ₁, hγ₁, hγ₁1, fun γ hγ hγ' {a C} ha n S _ _ _ i hi hik ↦ ?_⟩
  have h : 4 * C₀ K * Real.exp (-(δ K * (C.M₂ * C.R i))) < a.bdFieldRadius C.k K.ch i / 2 := H γ hγ hγ' ha i hi hik
  rw [(S.hturn i).2]
  linarith only [h]

end CoreLean.WilsonLoop

end
