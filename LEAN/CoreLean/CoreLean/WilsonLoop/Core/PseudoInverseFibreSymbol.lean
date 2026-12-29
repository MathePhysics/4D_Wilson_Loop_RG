module

public import CoreLean.WilsonLoop.Core.FibreSymbolAdjoint
public import CoreLean.WilsonLoop.Core.TorusSymbolInverse
public import CoreLean.WilsonLoop.Core.VertexCalculus
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.IntertwiningPseudoInverse

/-!
# The symbol of the pseudo-inverses

Supplement `S-sec:symbols` ("Cosets": "inverses, projections, and Schur complements are taken
fibrewise").  Let real operators `T_a` between the `ℓ²` fields of the tori commute with the
translations and have a fibre symbol `s(p)`, injective off `p ≡ 0`.  Then the fibres of the
pseudo-inverses `T_a⁺` at the plane waves of `p ≢ 0` are `(s(p)^* s(p))⁻¹ s(p)^*`
(`HasFibreSymbol.isTorusSymbolAlong_pinv`), by the normal equations `Tᵀ T T⁺ = Tᵀ`.  Nothing is
asked at `p ≡ 0`: for the gradient `T = D(1)` the symbol vanishes there on the constants, and `T⁺`
is the gauge parameter `φ = (DᵀD)⁻¹ Dᵀ` of `S-eq:hessian-difference`.

## Main definitions

* `leastSquaresSymbol e₀ e₀' s`: the symbol `p ↦ (s(p)^* s(p))⁻¹ s(p)^*`.

## Main statements

* `HasFibreSymbol.isTorusSymbolAlong_of_adjoint_comp_eq`: it is the symbol of every solution `F` of
  the normal equations `Tᵀ T F = Tᵀ` which commutes with the translations.
* `HasFibreSymbol.isTorusSymbolAlong_pinv`: in particular of `T⁺`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets", "Symbols"),
  `S-eq:hessian-difference`.
-/

@[expose] public section

open Filter Representation AddAction
open scoped Real

noncomputable section

namespace CoreLean.WilsonLoop

variable {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {D D' E₀ E₀' V₀ W₀ : Type*} [Fintype D] [Fintype D']
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [FiniteDimensional ℝ E₀']
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup W₀] [Module ℂ W₀]

/-- **The symbol `(s(p)^* s(p))⁻¹ s(p)^*` of the solution of the normal equations** (Supplement
`S-sec:symbols`, "Cosets"), with the adjoint for the extended inner products of the cells and the
total inverse `Ring.inverse`; where `s(p)` is injective it is its left inverse of least squares. -/
def leastSquaresSymbol (e₀ : RealForm E₀ V₀) (e₀' : RealForm E₀' W₀)
    (s : EuclideanSpace ℝ (Fin 4) → (D → V₀) →ₗ[ℂ] (D' → W₀)) (p : EuclideanSpace ℝ (Fin 4)) :
    (D' → W₀) →ₗ[ℂ] (D → V₀) :=
  Ring.inverse ((RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint (RealForm.piLp (fun _ : D' ↦ e₀') 2)
      (s p) ∘ₗ s p) ∘ₗ
    (RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint (RealForm.piLp (fun _ : D' ↦ e₀') 2) (s p)

variable {e₀ : RealForm E₀ V₀} {e₀' : RealForm E₀' W₀}
  {s : EuclideanSpace ℝ (Fin 4) → (D → V₀) →ₗ[ℂ] (D' → W₀)}

/-- The symbol of the normal equations is invertible where `s` is injective. -/
theorem isUnit_adjoint_comp_self_of_injective [FiniteDimensional ℂ V₀]
    {p : EuclideanSpace ℝ (Fin 4)} (hs : Function.Injective (s p)) :
    IsUnit ((RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint (RealForm.piLp (fun _ : D' ↦ e₀') 2)
      (s p) ∘ₗ s p) := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, RealForm.ker_adjoint_comp_self, LinearMap.ker_eq_bot]
  exact hs

/-- **`(s^* s)⁻¹ s^*` is a left inverse of `s` where `s` is injective.** -/
theorem leastSquaresSymbol_comp_self [FiniteDimensional ℂ V₀]
    {p : EuclideanSpace ℝ (Fin 4)} (hs : Function.Injective (s p)) :
    leastSquaresSymbol e₀ e₀' s p ∘ₗ s p = LinearMap.id := by
  rw [leastSquaresSymbol, LinearMap.comp_assoc]
  exact Ring.inverse_mul_cancel _ (isUnit_adjoint_comp_self_of_injective hs)

/-- The symbol is periodic when `s` is. -/
theorem momentumPeriodic_leastSquaresSymbol (hs : MomentumPeriodic s) :
    MomentumPeriodic (leastSquaresSymbol e₀ e₀' s) := fun ℓ hℓ p ↦ by
  simp only [leastSquaresSymbol, hs ℓ hℓ p]

variable {Y Y' : α → Type*} [∀ a, Fintype (Y a)] [∀ a, Fintype (Y' a)]
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {T : ∀ a, (PiLp 2 fun _ : Y a ↦ E₀) →ₗ[ℝ] (PiLp 2 fun _ : Y' a ↦ E₀')}

open scoped LinearMap.ModuleTopology in
/-- The symbol is continuous off `p ≡ 0` when `s` is continuous and injective there. -/
theorem continuousOn_leastSquaresSymbol [FiniteDimensional ℂ V₀] [FiniteDimensional ℂ W₀]
    (hsc : ContinuousOn s {p | 0 < momentumDist p})
    (hs : ∀ p, 0 < momentumDist p → Function.Injective (s p)) :
    ContinuousOn (leastSquaresSymbol e₀ e₀' s) {p | 0 < momentumDist p} := by
  have ha : ContinuousOn (fun p ↦ (RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint
      (RealForm.piLp (fun _ : D' ↦ e₀') 2) (s p)) {p | 0 < momentumDist p} :=
    (RealForm.continuous_adjoint _ _).comp_continuousOn hsc
  refine LinearMap.continuous_uncurry_comp.comp_continuousOn (ContinuousOn.prodMk ?_ ha)
  exact (LinearMap.continuous_uncurry_comp.comp_continuousOn (ha.prodMk hsc)
    ).moduleEnd_ringInverse fun p hp ↦ isUnit_adjoint_comp_self_of_injective (hs p hp)

open scoped LinearMap.ModuleTopology in
/-- **The symbol of the solutions of the normal equations** (Supplement `S-sec:symbols`, "Cosets",
"Symbols"): if real operators `T_a` commute with the translations and have the periodic symbol
`s`, continuous and injective off `p ≡ 0`, and the operators `F_a` commute with the translations
and solve `Tᵀ T F = Tᵀ`, then the fibres of `F_a` at the plane waves of `p' ≢ 0` are
`(s(p')^* s(p'))⁻¹ s(p')^*`. -/
theorem HasFibreSymbol.isTorusSymbolAlong_of_adjoint_comp_eq [FiniteDimensional ℂ V₀]
    [FiniteDimensional ℂ W₀]
    (h : HasFibreSymbol l c c' (fun a ↦
      (RealForm.piLp (fun _ ↦ e₀) 2).extendHom (RealForm.piLp (fun _ ↦ e₀') 2) (T a)) s)
    (hT : ∀ᶠ a in l, (translationL2 ℝ E₀ (Site (K a)) (Y a)).IsIntertwiningMap
      (translationL2 ℝ E₀' (Site (K a)) (Y' a)) (T a))
    (hsc : ContinuousOn s {p | 0 < momentumDist p}) (hsp : MomentumPeriodic s)
    (hs : ∀ p, 0 < momentumDist p → Function.Injective (s p))
    {F : ∀ a, (PiLp 2 fun _ : Y' a ↦ E₀') →ₗ[ℝ] (PiLp 2 fun _ : Y a ↦ E₀)}
    (hF : ∀ᶠ a in l, (translationL2 ℝ E₀' (Site (K a)) (Y' a)).IsIntertwiningMap
      (translationL2 ℝ E₀ (Site (K a)) (Y a)) (F a))
    (hTF : ∀ᶠ a in l, (T a).adjoint ∘ₗ T a ∘ₗ F a = (T a).adjoint) :
    IsTorusSymbolAlong l K {0} (fun a q' _ ↦ blochFibre (c' a) (c a) (planeWave q')
      ((RealForm.piLp (fun _ ↦ e₀') 2).extendHom (RealForm.piLp (fun _ ↦ e₀) 2) (F a)))
      fun p' _ ↦ leastSquaresSymbol e₀ e₀' s p' := by
  have hTa := h.adjoint e₀ e₀' (hT.mono fun _ h ↦ h.extendHom_translationL2 e₀ e₀')
  have hG := h.adjoint_comp_self e₀ e₀' hT
  refine ⟨fun ℓ hℓ p' _ ↦ momentumPeriodic_leastSquaresSymbol hsp ℓ hℓ p', fun _ _ _ _ ↦ rfl,
    (continuousOn_leastSquaresSymbol hsc hs).comp continuous_fst.continuousOn
      fun x hx ↦ by simpa using hx.2 0 (by simp), ?_⟩
  filter_upwards [hTa, hG, hF, hTF] with a hTaa hGa hFa hTFa q q' hq
  have hq' : 0 < momentumDist (torusMomentum q') := momentumDist_torusMomentum_pos_iff.2 fun h0 ↦
    hq.2 (h0 ▸ zero_mem _)
  have hu := isUnit_adjoint_comp_self_of_injective (e₀ := e₀) (e₀' := e₀') (hs _ hq')
  have hF' := hFa.extendHom_translationL2 e₀' e₀
  have key : blochFibre (c a) (c a) (planeWave q') ((RealForm.piLp (fun _ ↦ e₀) 2).extend
      ((T a).adjoint ∘ₗ T a)) ∘ₗ blochFibre (c' a) (c a) (planeWave q')
        ((RealForm.piLp (fun _ ↦ e₀') 2).extendHom (RealForm.piLp (fun _ ↦ e₀) 2) (F a)) =
      blochFibre (c' a) (c a) (planeWave q')
        ((RealForm.piLp (fun _ ↦ e₀') 2).extendHom (RealForm.piLp (fun _ ↦ e₀) 2)
          (T a).adjoint) := by
    rw [← hF'.blochFibre_comp, ← RealForm.extendHom_self, ← RealForm.extendHom_comp,
      LinearMap.comp_assoc, hTFa]
  rw [hGa q', hTaa q'] at key
  have hinv := Ring.inverse_mul_cancel _ hu
  rw [Module.End.mul_eq_comp, Module.End.one_eq_id] at hinv
  exact (congrArg (Ring.inverse _ ∘ₗ ·) key.symm).trans <| by
    rw [← LinearMap.comp_assoc, hinv, LinearMap.id_comp]

open scoped LinearMap.ModuleTopology in
/-- **The symbol of the pseudo-inverses** (Supplement `S-sec:symbols`, "Cosets", "Symbols";
`S-eq:hessian-difference`): the fibres of `T_a⁺` at the plane waves of `p' ≢ 0` are
`(s(p')^* s(p'))⁻¹ s(p')^*` (`LinearMap.adjoint_comp_comp_pinv`). -/
theorem HasFibreSymbol.isTorusSymbolAlong_pinv [FiniteDimensional ℂ V₀] [FiniteDimensional ℂ W₀]
    (h : HasFibreSymbol l c c' (fun a ↦
      (RealForm.piLp (fun _ ↦ e₀) 2).extendHom (RealForm.piLp (fun _ ↦ e₀') 2) (T a)) s)
    (hT : ∀ᶠ a in l, (translationL2 ℝ E₀ (Site (K a)) (Y a)).IsIntertwiningMap
      (translationL2 ℝ E₀' (Site (K a)) (Y' a)) (T a))
    (hsc : ContinuousOn s {p | 0 < momentumDist p}) (hsp : MomentumPeriodic s)
    (hs : ∀ p, 0 < momentumDist p → Function.Injective (s p)) :
    IsTorusSymbolAlong l K {0} (fun a q' _ ↦ blochFibre (c' a) (c a) (planeWave q')
      ((RealForm.piLp (fun _ ↦ e₀') 2).extendHom (RealForm.piLp (fun _ ↦ e₀) 2) (T a).pinv))
      fun p' _ ↦ leastSquaresSymbol e₀ e₀' s p' :=
  h.isTorusSymbolAlong_of_adjoint_comp_eq hT hsc hsp hs
    (hT.mono fun _ h ↦ h.pinv isUnitary_translationL2 isUnitary_translationL2)
    (.of_forall fun a ↦ (T a).adjoint_comp_comp_pinv)

end CoreLean.WilsonLoop
