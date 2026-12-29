module

public import CoreLean.WilsonLoop.Core.FibreSymbolAdjoint
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.NormDet
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormSchur
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormTopology
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.EndRingInverse

/-!
# The symbol of the inverse of the Gram operator `T Tᵀ`

Supplement `S-sec:symbols` ("Symbols": "inverses, projections ... are taken fibrewise").  Let the
real operators `T_m` between the `ℓ²` fields of the tori be onto and commute with the
translations, with the fibre symbol `s`.  The projection onto the kernel of `T_m` is
`1 - Tᵀ(T Tᵀ)⁻¹T`.  Its factor `(T Tᵀ)⁻¹` has the fibre symbol `(s(p) s(p)^*)⁻¹`, continuous if
`s` is continuous and onto at every momentum.

## Main statements

* `HasFibreSymbol.ringInverse_comp_adjoint`: the symbol of `(T Tᵀ)⁻¹`.
* `Continuous.ringInverse_comp_realFormAdjoint`: it is continuous.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

variable {D D' E₀ E₀' V₀ W₀ : Type*} [Fintype D] [Fintype D']
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [FiniteDimensional ℝ E₀']
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup W₀] [Module ℂ W₀]

/-- **The symbol of `(T Tᵀ)⁻¹` is `(s(p) s(p)^*)⁻¹`** (Supplement `S-sec:symbols`, "Symbols"): for
real operators `T_m` between the `ℓ²` fields of the tori, onto, whose complex extensions commute
with the translations and have the fibre symbol `s`, the complex extensions of the inverses of
their Gram operators have the inverse of the Gram operator of the symbol for the extended inner
products of the cells (`HasFibreSymbol.adjoint`, `HasFibreSymbol.ringInverse`). -/
theorem HasFibreSymbol.ringInverse_comp_adjoint {ι : Type*} {l : Filter ι} {d : ℕ} {K : ι → ℕ}
    [∀ m, NeZero (K m)] {X Y : ι → Type*} [∀ m, Fintype (X m)] [∀ m, Fintype (Y m)]
    [∀ m, AddAction (Fin d → ZMod (K m)) (X m)] [∀ m, AddAction (Fin d → ZMod (K m)) (Y m)]
    (e₀ : RealForm E₀ V₀) (e₀' : RealForm E₀' W₀)
    {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D (X m)}
    {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D' (Y m)}
    {T : ∀ m, (PiLp 2 fun _ : X m ↦ E₀) →ₗ[ℝ] (PiLp 2 fun _ : Y m ↦ E₀')}
    {s : EuclideanSpace ℝ (Fin d) → (D → V₀) →ₗ[ℂ] (D' → W₀)}
    (h : HasFibreSymbol l c c' (fun m ↦
      (RealForm.piLp (fun _ ↦ e₀) 2).extendHom (RealForm.piLp (fun _ ↦ e₀') 2) (T m)) s)
    (hT : ∀ᶠ m in l, (translation ℂ V₀ (Fin d → ZMod (K m)) (X m)).IsIntertwiningMap
      (translation ℂ W₀ (Fin d → ZMod (K m)) (Y m))
      ((RealForm.piLp (fun _ ↦ e₀) 2).extendHom (RealForm.piLp (fun _ ↦ e₀') 2) (T m)))
    (hsurj : ∀ᶠ m in l, Function.Surjective (T m)) :
    HasFibreSymbol l c' c' (fun m ↦ (RealForm.piLp (fun _ ↦ e₀') 2).extendHom
      (RealForm.piLp (fun _ ↦ e₀') 2) (Ring.inverse (T m ∘ₗ (T m).adjoint)))
      fun p ↦ Ring.inverse (s p ∘ₗ (RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint
        (RealForm.piLp (fun _ : D' ↦ e₀') 2) (s p)) := by
  have hTa : ∀ᶠ m in l, (translation ℂ W₀ (Fin d → ZMod (K m)) (Y m)).IsIntertwiningMap
      (translation ℂ V₀ (Fin d → ZMod (K m)) (X m))
      ((RealForm.piLp (fun _ ↦ e₀') 2).extendHom (RealForm.piLp (fun _ ↦ e₀) 2)
        (T m).adjoint) := by
    filter_upwards [hT] with m hm
    rw [← RealForm.adjoint_extendHom]
    exact hm.realFormAdjoint_translation e₀ e₀'
  have hU : ∀ᶠ m in l, IsUnit ((RealForm.piLp (fun _ ↦ e₀) 2).extendHom
      (RealForm.piLp (fun _ ↦ e₀') 2) (T m) ∘ₗ (RealForm.piLp (fun _ ↦ e₀') 2).extendHom
        (RealForm.piLp (fun _ ↦ e₀) 2) (T m).adjoint) := by
    filter_upwards [hsurj] with m hm
    rw [← RealForm.extendHom_comp, RealForm.extendHom_self]
    simpa only [RealForm.extendAlgHom_apply] using
      (LinearMap.isUnit_self_comp_adjoint hm).map (RealForm.piLp (fun _ ↦ e₀') 2).extendAlgHom
  convert ((h.adjoint e₀ e₀' hT).comp h hTa).ringInverse
    (hT.mp (hTa.mono fun m h₁ h₂ ↦ h₂.comp h₁)) hU using 2 with m
  rw [RealForm.extendHom_self, RealForm.extend_ringInverse, ← RealForm.extendHom_self,
    RealForm.extendHom_comp (e' := RealForm.piLp (fun _ ↦ e₀) 2)]

open scoped LinearMap.ModuleTopology in
/-- **The inverse `(s s^*)⁻¹` of the Gram operator of a continuous family of maps onto is
continuous** (`RealForm.continuous_adjoint`, `Module.End.continuousAt_ringInverse`): for `s(x)`
onto, `s(x)^*` is injective and `s(x) s(x)^*` is invertible. -/
theorem _root_.Continuous.ringInverse_comp_realFormAdjoint {Ω E E' V W : Type*}
    [TopologicalSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (e : RealForm E V) (e' : RealForm E' W) {s : Ω → V →ₗ[ℂ] W} (hs : Continuous s)
    (hsurj : ∀ x, Function.Surjective (s x)) :
    Continuous fun x ↦ Ring.inverse (s x ∘ₗ e.adjoint e' (s x)) := by
  have hu (x : Ω) : IsUnit (s x ∘ₗ e.adjoint e' (s x)) := by
    have := (RealForm.isUnit_adjoint_comp_self_iff e' e _).2
      (RealForm.injective_adjoint_of_surjective (e := e) (e' := e') (hsurj x))
    rwa [RealForm.adjoint_adjoint] at this
  exact continuous_iff_continuousAt.2 fun x ↦ ContinuousAt.comp (x := x)
    (Module.End.continuousAt_ringInverse (hu x))
    (hs.linearMap_comp ((RealForm.continuous_adjoint e e').comp hs)).continuousAt

end CoreLean.WilsonLoop
