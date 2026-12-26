module

public import CoreLean.WilsonLoop.Core.LandauOperatorVertices
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormBlockFormInverse

/-!
# The vertices of a constrained minimiser

The operator `H = T⁻¹ Qᵀ (Q T⁻¹ Qᵀ)⁻¹` of Core `def:landau-operators`(iii), the minimiser of the
form of `T` with a given average `Q`, is formed from `T` and `Q` by composites, transposes and
inverses.
So if the operators `T(z)` and the averages `Q(z)` are Bloch vertex families in a field `z`, then so
is `H(z)` (Supplement `S-sec:symbols`: "inverses ... are taken fibrewise"), on every reading of the
symbols on which `T` and `Q T⁻¹ Qᵀ` of the symbols at `0` are invertible.

## Main definitions

* `BlochVertexSymbols.averageCovariance`, `BlochVertexSymbols.constrainedMinimiser`: the symbols of
  `Q T⁻¹ Qᵀ` and of `H`.

## Main statements

* `IsBlochVertexFamilyOn.averageCovariance`, `IsBlochVertexFamilyOn.constrainedMinimiser`: the
  families.

## References

Core `def:landau-operators`(iii).  Supplement `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

attribute [local instance] AddAction.prodSnd

namespace BlochVertexSymbols

variable {DX DQ Dz E₀ Q₀ Z₀ VX VQ Z' : Type*} [Fintype DX] [Fintype DQ] [AddCommGroup Z₀]
  [Module ℝ Z₀] [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup Q₀] [InnerProductSpace ℝ Q₀] [FiniteDimensional ℝ Q₀]
  [AddCommGroup VX] [Module ℂ VX] [AddCommGroup VQ] [Module ℂ VQ] [AddCommGroup Z'] [Module ℂ Z']
  (eZ : RealForm Z₀ Z') (eX : RealForm E₀ VX) (eQ : RealForm Q₀ VQ)

/-- **The symbols of `Q T⁻¹ Qᵀ`** from those of `T` and `Q`
(`IsBlochVertexFamilyOn.averageCovariance`). -/
def averageCovariance (sT : BlochVertexSymbols Dz Z' DX VX DX VX)
    (sQ : BlochVertexSymbols Dz Z' DX VX DQ VQ) : BlochVertexSymbols Dz Z' DQ VQ DQ VQ :=
  sQ.comp (sT.ringInverse.comp (sQ.adjoint eZ eX eQ))

/-- **The symbols of `H = T⁻¹ Qᵀ (Q T⁻¹ Qᵀ)⁻¹`** (Core `def:landau-operators`(iii)) from those of
`T` and `Q` (`IsBlochVertexFamilyOn.constrainedMinimiser`). -/
def constrainedMinimiser (sT : BlochVertexSymbols Dz Z' DX VX DX VX)
    (sQ : BlochVertexSymbols Dz Z' DX VX DQ VQ) : BlochVertexSymbols Dz Z' DQ VQ DX VX :=
  sT.ringInverse.comp
    ((sQ.adjoint eZ eX eQ).comp (averageCovariance eZ eX eQ sT sQ).ringInverse)

end BlochVertexSymbols

namespace IsBlochVertexFamilyOn

variable {DX DQ Dz E₀ Q₀ Z₀ VX VQ Z' : Type*} [Fintype DX] [Fintype DQ]
  [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀] [FiniteDimensional ℝ Z₀]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup Q₀] [InnerProductSpace ℝ Q₀] [FiniteDimensional ℝ Q₀]
  [AddCommGroup VX] [Module ℂ VX] [AddCommGroup VQ] [Module ℂ VQ] [AddCommGroup Z'] [Module ℂ Z']
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {X W Yz : α → Type*}
  [∀ a, Fintype (X a)] [∀ a, Fintype (W a)] [∀ a, Fintype (Yz a)]
  [∀ a, AddAction (Site (K a)) (X a)] [∀ a, AddAction (Site (K a)) (W a)]
  [∀ a, AddAction (Site (K a)) (Yz a)]
  {cX : ∀ a, FundamentalChart (Site (K a)) DX (X a)}
  {cQ : ∀ a, FundamentalChart (Site (K a)) DQ (W a)}
  {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a)}
  {eZ : RealForm Z₀ Z'} {eX : RealForm E₀ VX} {eQ : RealForm Q₀ VQ}
  {R : Finset ℤ → Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
  {L : ∀ a, Site (K a) → Site (K a) → Prop}
  {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Yz a → Z₀)}
  {ρX : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : X a ↦ E₀)}
  {ρQ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : W a ↦ Q₀)}
  {T : ∀ a, Site (K a) → (Yz a → Z₀) → Module.End ℝ (PiLp 2 fun _ : X a ↦ E₀)}
  {Q : ∀ a, Site (K a) → (Yz a → Z₀) →
    (PiLp 2 fun _ : X a ↦ E₀) →ₗ[ℝ] (PiLp 2 fun _ : W a ↦ Q₀)}
  {sT : BlochVertexSymbols Dz Z' DX VX DX VX} {sQ : BlochVertexSymbols Dz Z' DX VX DQ VQ}

open scoped LinearMap.ModuleTopology

variable (hR : IsShiftReading K R L)
  (hT : IsBlochVertexFamilyOn R L l cX cX cz (fun a ↦ RealForm.piLp (fun _ : X a ↦ eX) 2)
    (fun a ↦ RealForm.piLp (fun _ : X a ↦ eX) 2) (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ) ζ ρX ρX
    (fun a q z ↦ LinearMap.toContinuousLinearMap (T a q z)) sT)
  (hQ : IsBlochVertexFamilyOn R L l cX cQ cz (fun a ↦ RealForm.piLp (fun _ : X a ↦ eX) 2)
    (fun a ↦ RealForm.piLp (fun _ : W a ↦ eQ) 2) (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ) ζ ρX ρQ
    (fun a q z ↦ LinearMap.toContinuousLinearMap (Q a q z)) sQ)
  (hu : ∀ᶠ a in l, ∀ q, IsUnit (T a q 0)) (hus : ∀ x ∈ R {0}, IsUnit (sT.f₀ x.1))

include hR hT hQ hu hus

/-- **The family of `Q T⁻¹ Qᵀ`** (Supplement `S-sec:symbols`: "inverses ... are taken fibrewise"),
where `T` is invertible at the zero field on the large tori and its symbol on the reading
`R {0}`. -/
theorem averageCovariance :
    IsBlochVertexFamilyOn R L l cQ cQ cz (fun a ↦ RealForm.piLp (fun _ : W a ↦ eQ) 2)
      (fun a ↦ RealForm.piLp (fun _ : W a ↦ eQ) 2) (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ) ζ ρQ ρQ
      (fun a q z ↦ LinearMap.toContinuousLinearMap ((T a q z).averageCovariance (Q a q z)))
      (BlochVertexSymbols.averageCovariance eZ eX eQ sT sQ) := by
  have := eX.finiteDimensional_complex
  have := eQ.finiteDimensional_complex
  have hi := hT.ringInverse_of_isUnit hR
    (hu.mono fun a ha q ↦ (ha q).map (Module.End.toContinuousLinearMap _)) hus
  simp only [← LinearMap.toContinuousLinearMap_ringInverse] at hi
  simp only [LinearMap.averageCovariance, LinearMap.toContinuousLinearMap_comp,
    LinearMap.adjoint_toContinuousLinearMap]
  exact hQ.comp hR (hi.comp hR (hQ.adjoint hR))

/-- **The family of `H = T⁻¹ Qᵀ (Q T⁻¹ Qᵀ)⁻¹`** (Core `def:landau-operators`(iii), Supplement
`S-sec:symbols`, `S-eq:vertex-symbols`), where `T` and `Q T⁻¹ Qᵀ` are invertible at the zero field
on the large tori, and those of the symbols on the reading `R {0}`. -/
theorem constrainedMinimiser
    (hM : ∀ᶠ a in l, ∀ q, IsUnit ((T a q 0).averageCovariance (Q a q 0)))
    (hMs : ∀ x ∈ R {0}, IsUnit ((RealForm.piLp (fun _ : DX ↦ eX) 2).averageCovariance
      (RealForm.piLp (fun _ : DQ ↦ eQ) 2) (sT.f₀ x.1) (sQ.f₀ x.1))) :
    IsBlochVertexFamilyOn R L l cQ cX cz (fun a ↦ RealForm.piLp (fun _ : W a ↦ eQ) 2)
      (fun a ↦ RealForm.piLp (fun _ : X a ↦ eX) 2) (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ) ζ ρQ ρX
      (fun a q z ↦ LinearMap.toContinuousLinearMap
        (LinearMap.constrainedMinimiser (T a q z) (Q a q z)))
      (BlochVertexSymbols.constrainedMinimiser eZ eX eQ sT sQ) := by
  have := eX.finiteDimensional_complex
  have := eQ.finiteDimensional_complex
  have hi := hT.ringInverse_of_isUnit hR
    (hu.mono fun a ha q ↦ (ha q).map (Module.End.toContinuousLinearMap _)) hus
  have hN := (hT.averageCovariance hR hQ hu hus).ringInverse_of_isUnit hR
    (hM.mono fun a ha q ↦ (ha q).map (Module.End.toContinuousLinearMap _)) hMs
  simp only [← LinearMap.toContinuousLinearMap_ringInverse] at hi hN
  simp only [LinearMap.constrainedMinimiser, LinearMap.blockFormInverse,
    LinearMap.toContinuousLinearMap_comp, LinearMap.adjoint_toContinuousLinearMap]
  exact hi.comp hR ((hQ.adjoint hR).comp hR hN)

end IsBlochVertexFamilyOn

end CoreLean.WilsonLoop
