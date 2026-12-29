module

public import CoreLean.WilsonLoop.Core.BlochVertexFamilyLinear
public import CoreLean.WilsonLoop.Core.LandauOperatorRealForm
public import CoreLean.WilsonLoop.Core.VertexFamilyIntegrand
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.FiniteDimension

/-!
# The Bloch vertex families of the Landau operators

Supplement `S-sec:symbols` ("The operators", "Symbols": "inverses ... are taken fibrewise"),
`S-eq:vertex-symbols`.  The operators `Δ'_𝖺 = DᵀD + a PᵀP`, `G' = Δ'_𝖺⁻¹`,
`R = 1 - G'Pᵀ(PG'²Pᵀ)⁻¹PG'` and `Δ_𝖺 = h + D R Dᵀ + b QᵀQ` of Core `def:operators`(ii)–(iv) are
formed from `h`, `D`, `Q`, `P` by sums, transposes, composites and two inverses.  If these four are
Bloch vertex families of maps of the `ℓ²` fields of the tori, so are the operators, by the rules of
`Core/BlochVertexFamily.lean` and `Core/BlochVertexFamilyLinear.lean`.  The symbols at `0` are the
operators `RealForm.constraintLaplacian`, `RealForm.landauProjection` and `RealForm.landauOperator`
of the symbols of the four maps (`BlochVertexSymbols.constraintLaplacian_f₀`, …).

The inverses are taken where `Δ'_𝖺` and `PG'²Pᵀ` are invertible at the zero field on the large tori,
and where the same operators of the symbols are invertible on the reading `R {0}`.  In a setting of
the Landau operators they are (`RealForm.IsLandauGaugeSetting.isUnit_constraintLaplacian`,
`RealForm.IsLandauGaugeSetting.isUnit_averageInverseSq`).

## Main definitions

* `BlochVertexSymbols.constraintLaplacian`, `BlochVertexSymbols.averageInverseSq`,
  `BlochVertexSymbols.landauProjection`, `BlochVertexSymbols.landauOperator`: the symbols of `Δ'_𝖺`,
  `PG'²Pᵀ`, `R` and `Δ_𝖺`.

## Main statements

* `IsBlochVertexFamilyOn.one_sub`, `IsBlochVertexFamilyOn.ringInverse_of_isUnit`: the rules
  for `1 - A` and for the inverse with the inverse symbol at `0`.
* `IsBlochVertexFamilyOn.constraintLaplacian`,
  `IsBlochVertexFamilyOn.ringInverse_constraintLaplacian`,
  `IsBlochVertexFamilyOn.averageInverseSq`, `IsBlochVertexFamilyOn.landauProjection`,
  `IsBlochVertexFamilyOn.landauOperator`: **the families of `Δ'_𝖺`, `G'`, `PG'²Pᵀ`, `R` and
  `Δ_𝖺`**.

## References

* Core `def:operators`(ii)–(iv); Supplement `S-sec:symbols`, `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

attribute [local instance] AddAction.prodSnd

/-! ### The identity minus a family, and the inverse with the inverse symbol -/

/-- **The symbols of the inverse of a family of operators**, with the inverse symbol at `0`
(`IsBlochVertexFamilyOn.ringInverse_of_isUnit`). -/
def BlochVertexSymbols.ringInverse {D Dz V' Z' : Type*} [AddCommGroup V'] [Module ℂ V']
    [AddCommGroup Z'] [Module ℂ Z'] (s : BlochVertexSymbols Dz Z' D V' D V') :
    BlochVertexSymbols Dz Z' D V' D V' :=
  s.inverse fun p ↦ Ring.inverse (s.f₀ p)

@[simp]
theorem BlochVertexSymbols.ringInverse_f₀ {D Dz V' Z' : Type*} [AddCommGroup V'] [Module ℂ V']
    [AddCommGroup Z'] [Module ℂ Z'] (s : BlochVertexSymbols Dz Z' D V' D V')
    (p : EuclideanSpace ℝ (Fin 4)) : s.ringInverse.f₀ p = Ring.inverse (s.f₀ p) :=
  rfl

section Operators

variable {D Dz V' Z' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup Z'] [Module ℂ Z']
  [TopologicalSpace (Module.End ℂ (D → V'))] [IsModuleTopology ℂ (Module.End ℂ (D → V'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Yz V Z : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Yz a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)]
  [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {ez : ∀ a, RealForm (Z a) (Yz a → Z')}
  {R : Finset ℤ → Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
  {L : ∀ a, Site (K a) → Site (K a) → Prop}
  {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a)}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
  {A : ∀ a, Site (K a) → Z a → V a →L[ℝ] V a} {s : BlochVertexSymbols Dz Z' D V' D V'}

namespace IsBlochVertexFamilyOn

/-- **The rule for `1` minus a family of operators** (`IsBlochVertexFamilyOn.const_sub`): if `A`
is a Bloch vertex family with the symbols `s`, then `z ↦ 1 - A(z)` has the symbols `const 1 - s`. -/
theorem one_sub (h : IsBlochVertexFamilyOn R L l c c cz e e ez ζ ρ ρ A s) :
    IsBlochVertexFamilyOn R L l c c cz e e ez ζ ρ ρ (fun a q z ↦ 1 - A a q z)
      (BlochVertexSymbols.const (fun _ ↦ 1) - s) :=
  h.const_sub (C := fun _ _ ↦ 1) (fun a _ ↦ by
      simpa only [ContinuousLinearMap.toLinearMap_one, Module.End.one_eq_id] using
        (ρ a).isIntertwiningMap_id)
    (isTorusSymbolOn_blochFibre_extendHom_one _ _)

variable [FiniteDimensional ℂ V'] [Finite D] [∀ a, FiniteDimensional ℝ (V a)]
  [∀ a, FiniteDimensional ℝ (Z a)]

/-- **The rule for inverses, with the inverse symbol at `0`** (Supplement `S-sec:symbols`,
"Symbols": "inverses ... are taken fibrewise"): if `A` is a Bloch vertex family of operators with
the symbols `s`, eventually invertible at `0`, and `s.f₀(p')` is invertible on the reading `R {0}`,
then `z ↦ A(z)⁻¹` is a Bloch vertex family with the symbols `s.ringInverse`
(`IsVertexFamilyAlong.ringInverse_of_isUnit` for the fields of a finer lattice). -/
theorem ringInverse_of_isUnit (hR : IsShiftReading K R L)
    (h : IsBlochVertexFamilyOn R L l c c cz e e ez ζ ρ ρ A s)
    (hA₀ : ∀ᶠ a in l, ∀ q, IsUnit (A a q 0)) (hs : ∀ x ∈ R {0}, IsUnit (s.f₀ x.1)) :
    IsBlochVertexFamilyOn R L l c c cz e e ez ζ ρ ρ (fun a q z ↦ Ring.inverse (A a q z))
      s.ringInverse := by
  have hg₀ :=
    h.toIsCovariantFamilyOn.isTorusSymbolOn_blochFibre_extend_ringInverse_zero hA₀ hs
  simp only [ContinuousLinearMap.ringInverse_eq_inverse, ← RealForm.extendHom_self] at hg₀ ⊢
  exact h.inverse hR (hA₀.mono fun _ h q ↦ (h q).isInvertible) hg₀

end IsBlochVertexFamilyOn

end Operators

/-! ### The symbols of the Landau operators -/

namespace BlochVertexSymbols

variable {DX DY DYb DQ Dz E₀ F₀ Fb₀ Q₀ Z₀ VX VY VYb VQ Z' : Type*}
  [Fintype DX] [Fintype DY] [Fintype DYb] [Fintype DQ] [AddCommGroup Z₀] [Module ℝ Z₀]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [NormedAddCommGroup Fb₀] [InnerProductSpace ℝ Fb₀] [FiniteDimensional ℝ Fb₀]
  [NormedAddCommGroup Q₀] [InnerProductSpace ℝ Q₀] [FiniteDimensional ℝ Q₀]
  [AddCommGroup VX] [Module ℂ VX] [AddCommGroup VY] [Module ℂ VY]
  [AddCommGroup VYb] [Module ℂ VYb] [AddCommGroup VQ] [Module ℂ VQ]
  [AddCommGroup Z'] [Module ℂ Z']
  (eZ : RealForm Z₀ Z')

section Site

variable (eY : RealForm F₀ VY) (eX : RealForm E₀ VX) (eYb : RealForm Fb₀ VYb)
  (sD : BlochVertexSymbols Dz Z' DY VY DX VX) (sA : BlochVertexSymbols Dz Z' DY VY DY VY)
  (sP : BlochVertexSymbols Dz Z' DY VY DYb VYb) (r : ℝ) (p : EuclideanSpace ℝ (Fin 4))

/-- **The symbols of `Δ'_𝖺 = DᵀD + a PᵀP`** (Core `def:operators`(ii)) from those of `D` and `P`
(`IsBlochVertexFamilyOn.constraintLaplacian`). -/
def constraintLaplacian : BlochVertexSymbols Dz Z' DY VY DY VY :=
  (sD.adjoint eZ eY eX).comp sD + (r : ℂ) • (sP.adjoint eZ eY eYb).comp sP

/-- The symbol at `0` is `Δ'_𝖺` of the symbols at `0`. -/
@[simp]
theorem constraintLaplacian_f₀ :
    (constraintLaplacian eZ eY eX eYb sD sP r).f₀ p =
      (RealForm.piLp (fun _ : DY ↦ eY) 2).constraintLaplacian (RealForm.piLp (fun _ : DX ↦ eX) 2)
        (RealForm.piLp (fun _ : DYb ↦ eYb) 2) (sD.f₀ p) (sP.f₀ p) r :=
  rfl

/-- **The symbols of `P A⁻¹A⁻¹ Pᵀ`** (Core `def:operators`(iii)) from those of `A` and `P`
(`IsBlochVertexFamilyOn.averageInverseSq`). -/
def averageInverseSq : BlochVertexSymbols Dz Z' DYb VYb DYb VYb :=
  sP.comp (sA.ringInverse.comp (sA.ringInverse.comp (sP.adjoint eZ eY eYb)))

/-- The symbol at `0` is `P A⁻¹A⁻¹ P^*` of the symbols at `0`. -/
@[simp]
theorem averageInverseSq_f₀ :
    (averageInverseSq eZ eY eYb sA sP).f₀ p = (RealForm.piLp (fun _ : DY ↦ eY) 2).averageInverseSq
      (RealForm.piLp (fun _ : DYb ↦ eYb) 2) (sA.f₀ p) (sP.f₀ p) :=
  rfl

/-- **The symbols of `R = 1 - G'Pᵀ(PG'²Pᵀ)⁻¹PG'`**, `G' = Δ'_𝖺⁻¹` (Core `def:operators`(iii)),
from those of `D` and `P` (`IsBlochVertexFamilyOn.landauProjection`). -/
def landauProjection : BlochVertexSymbols Dz Z' DY VY DY VY :=
  const (fun _ ↦ 1) -
    (constraintLaplacian eZ eY eX eYb sD sP r).ringInverse.comp ((sP.adjoint eZ eY eYb).comp
      ((averageInverseSq eZ eY eYb (constraintLaplacian eZ eY eX eYb sD sP r) sP).ringInverse.comp
        (sP.comp (constraintLaplacian eZ eY eX eYb sD sP r).ringInverse)))

/-- The symbol at `0` is `R` of the symbols at `0`. -/
@[simp]
theorem landauProjection_f₀ :
    (landauProjection eZ eY eX eYb sD sP r).f₀ p =
      (RealForm.piLp (fun _ : DY ↦ eY) 2).landauProjection (RealForm.piLp (fun _ : DX ↦ eX) 2)
        (RealForm.piLp (fun _ : DYb ↦ eYb) 2) (sD.f₀ p) (sP.f₀ p) r :=
  rfl

end Site

section Bond

variable (eX : RealForm E₀ VX) (eY : RealForm F₀ VY) (eYb : RealForm Fb₀ VYb) (eQ : RealForm Q₀ VQ)
  (sh : BlochVertexSymbols Dz Z' DX VX DX VX) (sD : BlochVertexSymbols Dz Z' DY VY DX VX)
  (sQ : BlochVertexSymbols Dz Z' DX VX DQ VQ) (sP : BlochVertexSymbols Dz Z' DY VY DYb VYb)
  (r b : ℝ)

/-- **The symbols of `Δ_𝖺 = h + D R Dᵀ + b QᵀQ`** (Core `def:operators`(iv)) from those of `h`,
`D`, `Q` and `P` (`IsBlochVertexFamilyOn.landauOperator`). -/
def landauOperator : BlochVertexSymbols Dz Z' DX VX DX VX :=
  sh + sD.comp ((landauProjection eZ eY eX eYb sD sP r).comp (sD.adjoint eZ eY eX)) +
    (b : ℂ) • (sQ.adjoint eZ eX eQ).comp sQ

/-- The symbol at `0` is `Δ_𝖺` of the symbols at `0`. -/
@[simp]
theorem landauOperator_f₀ (p : EuclideanSpace ℝ (Fin 4)) :
    (landauOperator eZ eX eY eYb eQ sh sD sQ sP r b).f₀ p =
      (RealForm.piLp (fun _ : DX ↦ eX) 2).landauOperator (RealForm.piLp (fun _ : DY ↦ eY) 2)
        (RealForm.piLp (fun _ : DYb ↦ eYb) 2) (RealForm.piLp (fun _ : DQ ↦ eQ) 2) (sh.f₀ p)
        (sD.f₀ p) (sQ.f₀ p) (sP.f₀ p) r b :=
  rfl

end Bond

end BlochVertexSymbols

/-! ### The families of the Landau operators -/

namespace IsBlochVertexFamilyOn

variable {DX DY DYb DQ Dz E₀ F₀ Fb₀ Q₀ Z₀ VX VY VYb VQ Z' : Type*}
  [Fintype DX] [Fintype DY] [Fintype DYb] [Fintype DQ]
  [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀] [FiniteDimensional ℝ Z₀]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [NormedAddCommGroup Fb₀] [InnerProductSpace ℝ Fb₀] [FiniteDimensional ℝ Fb₀]
  [NormedAddCommGroup Q₀] [InnerProductSpace ℝ Q₀] [FiniteDimensional ℝ Q₀]
  [AddCommGroup VX] [Module ℂ VX] [AddCommGroup VY] [Module ℂ VY]
  [AddCommGroup VYb] [Module ℂ VYb] [AddCommGroup VQ] [Module ℂ VQ]
  [AddCommGroup Z'] [Module ℂ Z']
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {X Y Yb W Yz : α → Type*}
  [∀ a, Fintype (X a)] [∀ a, Fintype (Y a)] [∀ a, Fintype (Yb a)] [∀ a, Fintype (W a)]
  [∀ a, Fintype (Yz a)]
  [∀ a, AddAction (Site (K a)) (X a)] [∀ a, AddAction (Site (K a)) (Y a)]
  [∀ a, AddAction (Site (K a)) (Yb a)] [∀ a, AddAction (Site (K a)) (W a)]
  [∀ a, AddAction (Site (K a)) (Yz a)]
  {cX : ∀ a, FundamentalChart (Site (K a)) DX (X a)}
  {cY : ∀ a, FundamentalChart (Site (K a)) DY (Y a)}
  {cYb : ∀ a, FundamentalChart (Site (K a)) DYb (Yb a)}
  {cQ : ∀ a, FundamentalChart (Site (K a)) DQ (W a)}
  {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a)}
  {eZ : RealForm Z₀ Z'} {eX : RealForm E₀ VX} {eY : RealForm F₀ VY} {eYb : RealForm Fb₀ VYb}
  {eQ : RealForm Q₀ VQ}
  {R : Finset ℤ → Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
  {L : ∀ a, Site (K a) → Site (K a) → Prop}
  {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Yz a → Z₀)}
  {ρX : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : X a ↦ E₀)}
  {ρY : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y a ↦ F₀)}
  {ρYb : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Yb a ↦ Fb₀)}
  {ρQ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : W a ↦ Q₀)}
  {h : ∀ a, Site (K a) → (Yz a → Z₀) → Module.End ℝ (PiLp 2 fun _ : X a ↦ E₀)}
  {D : ∀ a, Site (K a) → (Yz a → Z₀) →
    (PiLp 2 fun _ : Y a ↦ F₀) →ₗ[ℝ] (PiLp 2 fun _ : X a ↦ E₀)}
  {Q : ∀ a, Site (K a) → (Yz a → Z₀) →
    (PiLp 2 fun _ : X a ↦ E₀) →ₗ[ℝ] (PiLp 2 fun _ : W a ↦ Q₀)}
  {P : ∀ a, Site (K a) → (Yz a → Z₀) →
    (PiLp 2 fun _ : Y a ↦ F₀) →ₗ[ℝ] (PiLp 2 fun _ : Yb a ↦ Fb₀)}
  {sh : BlochVertexSymbols Dz Z' DX VX DX VX} {sD : BlochVertexSymbols Dz Z' DY VY DX VX}
  {sQ : BlochVertexSymbols Dz Z' DX VX DQ VQ} {sP : BlochVertexSymbols Dz Z' DY VY DYb VYb}
  {r : ℝ}

open scoped LinearMap.ModuleTopology

/-- **The family of `Δ'_𝖺 = DᵀD + a PᵀP`** (Core `def:operators`(ii), Supplement `S-sec:symbols`)
from those of `D` and `P`. -/
theorem constraintLaplacian (hR : IsShiftReading K R L)
    (hD : IsBlochVertexFamilyOn R L l cY cX cz (fun a ↦ RealForm.piLp (fun _ : Y a ↦ eY) 2)
      (fun a ↦ RealForm.piLp (fun _ : X a ↦ eX) 2) (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ) ζ ρY ρX
      (fun a q z ↦ (D a q z).toContinuousLinearMap) sD)
    (hP : IsBlochVertexFamilyOn R L l cY cYb cz (fun a ↦ RealForm.piLp (fun _ : Y a ↦ eY) 2)
      (fun a ↦ RealForm.piLp (fun _ : Yb a ↦ eYb) 2) (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ) ζ ρY
      ρYb (fun a q z ↦ (P a q z).toContinuousLinearMap) sP) (r : ℝ) :
    IsBlochVertexFamilyOn R L l cY cY cz (fun a ↦ RealForm.piLp (fun _ : Y a ↦ eY) 2)
      (fun a ↦ RealForm.piLp (fun _ : Y a ↦ eY) 2) (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ) ζ ρY ρY
      (fun a q z ↦
        LinearMap.toContinuousLinearMap (WilsonLoop.constraintLaplacian (D a q z) (P a q z) r))
      (BlochVertexSymbols.constraintLaplacian eZ eY eX eYb sD sP r) := by
  have := eX.finiteDimensional_complex
  have := eY.finiteDimensional_complex
  have := eYb.finiteDimensional_complex
  simp only [WilsonLoop.constraintLaplacian, map_add, map_smul, RCLike.ofReal_real_eq_id, id_eq,
    LinearMap.toContinuousLinearMap_comp, LinearMap.adjoint_toContinuousLinearMap]
  exact ((hD.adjoint hR).comp hR hD).add (((hP.adjoint hR).comp hR hP).const_smul r)

section Inverse

variable (hR : IsShiftReading K R L)
  (hD : IsBlochVertexFamilyOn R L l cY cX cz (fun a ↦ RealForm.piLp (fun _ : Y a ↦ eY) 2)
    (fun a ↦ RealForm.piLp (fun _ : X a ↦ eX) 2) (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ) ζ ρY ρX
    (fun a q z ↦ (D a q z).toContinuousLinearMap) sD)
  (hP : IsBlochVertexFamilyOn R L l cY cYb cz (fun a ↦ RealForm.piLp (fun _ : Y a ↦ eY) 2)
    (fun a ↦ RealForm.piLp (fun _ : Yb a ↦ eYb) 2) (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ) ζ ρY
    ρYb (fun a q z ↦ (P a q z).toContinuousLinearMap) sP)
  (hΔ : ∀ᶠ a in l, ∀ q, IsUnit (WilsonLoop.constraintLaplacian (D a q 0) (P a q 0) r))
  (hΔs : ∀ x ∈ R {0}, IsUnit
    ((RealForm.piLp (fun _ : DY ↦ eY) 2).constraintLaplacian (RealForm.piLp (fun _ : DX ↦ eX) 2)
      (RealForm.piLp (fun _ : DYb ↦ eYb) 2) (sD.f₀ x.1) (sP.f₀ x.1) r))

include hR hD hP hΔ hΔs

/-- **The family of `G' = Δ'_𝖺⁻¹`** (Core `def:operators`(ii), Supplement `S-sec:symbols`:
"inverses ... are taken fibrewise"), where `Δ'_𝖺` is invertible at the zero field on the large tori
and `Δ'_𝖺` of the symbols is invertible on the reading `R {0}`. -/
theorem ringInverse_constraintLaplacian :
    IsBlochVertexFamilyOn R L l cY cY cz (fun a ↦ RealForm.piLp (fun _ : Y a ↦ eY) 2)
      (fun a ↦ RealForm.piLp (fun _ : Y a ↦ eY) 2) (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ) ζ ρY ρY
      (fun a q z ↦ LinearMap.toContinuousLinearMap
        (Ring.inverse (WilsonLoop.constraintLaplacian (D a q z) (P a q z) r)))
      (BlochVertexSymbols.constraintLaplacian eZ eY eX eYb sD sP r).ringInverse := by
  have := eY.finiteDimensional_complex
  simpa only [LinearMap.toContinuousLinearMap_ringInverse] using
    (hD.constraintLaplacian hR hP r).ringInverse_of_isUnit hR
      (hΔ.mono fun a ha q ↦ (ha q).map (Module.End.toContinuousLinearMap _)) hΔs

/-- **The family of `PG'²Pᵀ`** (`LinearMap.averageInverseSq` of `Δ'_𝖺`; Core `def:operators`(iii),
Supplement `S-sec:symbols`), under the hypotheses of
`IsBlochVertexFamilyOn.ringInverse_constraintLaplacian`. -/
theorem averageInverseSq :
    IsBlochVertexFamilyOn R L l cYb cYb cz (fun a ↦ RealForm.piLp (fun _ : Yb a ↦ eYb) 2)
      (fun a ↦ RealForm.piLp (fun _ : Yb a ↦ eYb) 2) (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ) ζ
      ρYb ρYb (fun a q z ↦ LinearMap.toContinuousLinearMap (LinearMap.averageInverseSq
        (WilsonLoop.constraintLaplacian (D a q z) (P a q z) r) (P a q z)))
      (BlochVertexSymbols.averageInverseSq eZ eY eYb
        (BlochVertexSymbols.constraintLaplacian eZ eY eX eYb sD sP r) sP) := by
  have := eY.finiteDimensional_complex
  have := eYb.finiteDimensional_complex
  have hG := hD.ringInverse_constraintLaplacian hR hP hΔ hΔs
  simp only [LinearMap.averageInverseSq, LinearMap.toContinuousLinearMap_comp,
    LinearMap.adjoint_toContinuousLinearMap]
  exact hP.comp hR (hG.comp hR (hG.comp hR (hP.adjoint hR)))

variable
  (hM : ∀ᶠ a in l, ∀ q, IsUnit (LinearMap.averageInverseSq
    (WilsonLoop.constraintLaplacian (D a q 0) (P a q 0) r) (P a q 0)))
  (hMs : ∀ x ∈ R {0}, IsUnit
    ((RealForm.piLp (fun _ : DY ↦ eY) 2).averageInverseSq (RealForm.piLp (fun _ : DYb ↦ eYb) 2)
      ((RealForm.piLp (fun _ : DY ↦ eY) 2).constraintLaplacian
        (RealForm.piLp (fun _ : DX ↦ eX) 2) (RealForm.piLp (fun _ : DYb ↦ eYb) 2) (sD.f₀ x.1)
        (sP.f₀ x.1) r) (sP.f₀ x.1)))

include hM hMs

/-- **The family of `R = 1 - G'Pᵀ(PG'²Pᵀ)⁻¹PG'`** (Core `def:operators`(iii), Supplement
`S-sec:symbols`: "inverses ... are taken fibrewise"), where `Δ'_𝖺` and `PG'²Pᵀ` are invertible at
the zero field on the large tori, and those of the symbols on the reading `R {0}`. -/
theorem landauProjection :
    IsBlochVertexFamilyOn R L l cY cY cz (fun a ↦ RealForm.piLp (fun _ : Y a ↦ eY) 2)
      (fun a ↦ RealForm.piLp (fun _ : Y a ↦ eY) 2) (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ) ζ ρY ρY
      (fun a q z ↦ LinearMap.toContinuousLinearMap
        (WilsonLoop.landauProjection (D a q z) (P a q z) r))
      (BlochVertexSymbols.landauProjection eZ eY eX eYb sD sP r) := by
  have := eY.finiteDimensional_complex
  have := eYb.finiteDimensional_complex
  have hG := hD.ringInverse_constraintLaplacian hR hP hΔ hΔs
  have hM' := (hD.averageInverseSq hR hP hΔ hΔs).ringInverse_of_isUnit hR
    (hM.mono fun a ha q ↦ (ha q).map (Module.End.toContinuousLinearMap _)) hMs
  simp only [← LinearMap.toContinuousLinearMap_ringInverse] at hM'
  simp only [WilsonLoop.landauProjection, map_sub, LinearMap.toContinuousLinearMap_comp,
    LinearMap.adjoint_toContinuousLinearMap]
  exact (hG.comp hR ((hP.adjoint hR).comp hR (hM'.comp hR (hP.comp hR hG)))).one_sub

/-- **The family of `Δ_𝖺 = h + D R Dᵀ + b QᵀQ`** (Core `def:operators`(iv), Supplement
`S-sec:symbols`, `S-eq:vertex-symbols`) from those of `h`, `D`, `Q` and `P`, under the hypotheses of
`IsBlochVertexFamilyOn.landauProjection`. -/
theorem landauOperator
    (hh : IsBlochVertexFamilyOn R L l cX cX cz (fun a ↦ RealForm.piLp (fun _ : X a ↦ eX) 2)
      (fun a ↦ RealForm.piLp (fun _ : X a ↦ eX) 2) (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ) ζ ρX ρX
      (fun a q z ↦ LinearMap.toContinuousLinearMap (h a q z)) sh)
    (hQ : IsBlochVertexFamilyOn R L l cX cQ cz (fun a ↦ RealForm.piLp (fun _ : X a ↦ eX) 2)
      (fun a ↦ RealForm.piLp (fun _ : W a ↦ eQ) 2) (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ) ζ ρX ρQ
      (fun a q z ↦ (Q a q z).toContinuousLinearMap) sQ) (b : ℝ) :
    IsBlochVertexFamilyOn R L l cX cX cz (fun a ↦ RealForm.piLp (fun _ : X a ↦ eX) 2)
      (fun a ↦ RealForm.piLp (fun _ : X a ↦ eX) 2) (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ) ζ ρX ρX
      (fun a q z ↦ LinearMap.toContinuousLinearMap
        (WilsonLoop.landauOperator (h a q z) (D a q z) (Q a q z) (P a q z) r b))
      (BlochVertexSymbols.landauOperator eZ eX eY eYb eQ sh sD sQ sP r b) := by
  have := eX.finiteDimensional_complex
  have := eY.finiteDimensional_complex
  have := eQ.finiteDimensional_complex
  simp only [WilsonLoop.landauOperator, map_add, map_smul, RCLike.ofReal_real_eq_id, id_eq,
    LinearMap.toContinuousLinearMap_comp, LinearMap.adjoint_toContinuousLinearMap]
  exact (hh.add (hD.comp hR ((hD.landauProjection hR hP hΔ hΔs hM hMs).comp hR
    (hD.adjoint hR)))).add (((hQ.adjoint hR).comp hR hQ).const_smul b)

end Inverse

end IsBlochVertexFamilyOn

end CoreLean.WilsonLoop
