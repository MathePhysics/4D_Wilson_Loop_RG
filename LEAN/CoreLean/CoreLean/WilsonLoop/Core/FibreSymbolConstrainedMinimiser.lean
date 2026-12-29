module

public import CoreLean.WilsonLoop.Core.FibreSymbolBlockFormInverse
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.ComplexificationConstrainedMinimiser

/-!
# The fibre symbol of the constrained minimiser

Supplement `S-sec:symbols`, "Symbols": "inverses, projections, and Schur complements are taken
fibrewise".  The minimiser `H = Δ⁻¹ Q^* (Q Δ⁻¹ Q^*)⁻¹` of operators of the fields of a family of
tori which commute with the translations and have the fibre symbols `Δ(p)`, `Q(p)` has the symbol
`Δ(p)⁻¹ Q(p)^* (Q(p) Δ(p)⁻¹ Q(p)^*)⁻¹`.

## Main statements

* `HasFibreSymbol.realFormConstrainedMinimiser`: the symbol of the minimiser.

## References

* Supplement `S-sec:symbols` ("Symbols"); Core `def:landau-operators`(ii).
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

variable {E₀ E₁ V₀ V₁ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
  [FiniteDimensional ℝ E₀] [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
  (e₀ : RealForm E₀ V₀) (e₁ : RealForm E₁ V₁) {DX DZ : Type*} [Fintype DX] [Fintype DZ]

local notation "ℓ²[" X ", " e "]" => RealForm.piLp (fun _ : X ↦ e) 2

variable {ι : Type*} {l : Filter ι} {d : ℕ} {K : ι → ℕ} [∀ m, NeZero (K m)]
  {X Z : ι → Type*} [∀ m, Fintype (X m)] [∀ m, Fintype (Z m)]
  [∀ m, AddAction (Fin d → ZMod (K m)) (X m)] [∀ m, AddAction (Fin d → ZMod (K m)) (Z m)]
  {cX : ∀ m, FundamentalChart (Fin d → ZMod (K m)) DX (X m)}
  {cZ : ∀ m, FundamentalChart (Fin d → ZMod (K m)) DZ (Z m)}
  {Δ : ∀ m, Module.End ℂ (X m → V₀)} {sΔ : EuclideanSpace ℝ (Fin d) → Module.End ℂ (DX → V₀)}
  {Q : ∀ m, (X m → V₀) →ₗ[ℂ] (Z m → V₁)}
  {sQ : EuclideanSpace ℝ (Fin d) → (DX → V₀) →ₗ[ℂ] (DZ → V₁)}

/-- **The symbol of the constrained minimiser is that of the symbols** (Supplement
`S-sec:symbols`, "Symbols"). -/
theorem HasFibreSymbol.realFormConstrainedMinimiser (hΔ : HasFibreSymbol l cX cX Δ sΔ)
    (hQ : HasFibreSymbol l cX cZ Q sQ)
    (hΔi : ∀ᶠ m in l, (translation ℂ V₀ (Fin d → ZMod (K m)) (X m)).IsIntertwiningMap
      (translation ℂ V₀ (Fin d → ZMod (K m)) (X m)) (Δ m))
    (hQi : ∀ᶠ m in l, (translation ℂ V₀ (Fin d → ZMod (K m)) (X m)).IsIntertwiningMap
      (translation ℂ V₁ (Fin d → ZMod (K m)) (Z m)) (Q m))
    (hΔu : ∀ᶠ m in l, IsUnit (Δ m))
    (hM : ∀ᶠ m in l, IsUnit ((ℓ²[X m, e₀]).averageCovariance (ℓ²[Z m, e₁]) (Δ m) (Q m))) :
    HasFibreSymbol l cZ cX
      (fun m ↦ (ℓ²[X m, e₀]).constrainedMinimiser (ℓ²[Z m, e₁]) (Δ m) (Q m))
      fun p ↦ (ℓ²[DX, e₀]).constrainedMinimiser (ℓ²[DZ, e₁]) (sΔ p) (sQ p) := by
  have hQai := hQi.mono fun _ h ↦ h.realFormAdjoint_translation e₀ e₁
  have hBi := (hΔi.and hQi).mono fun _ h ↦ h.1.realFormBlockFormInverse_translation e₀ e₁ h.2
  exact ((hΔ.realFormBlockFormInverse e₀ e₁ hQ hΔi hQi hM).comp
    (hQ.realFormAdjoint e₀ e₁ hQi) hBi).comp (hΔ.ringInverse hΔi hΔu)
      ((hQai.and hBi).mono fun _ h ↦ h.1.comp h.2)

end CoreLean.WilsonLoop
