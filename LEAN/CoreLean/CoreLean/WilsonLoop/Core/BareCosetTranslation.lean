module

public import CoreLean.WilsonLoop.Core.BareCosetFunctional
public import CoreLean.WilsonLoop.Core.CosetOperatorTranslation
public import CoreLean.WilsonLoop.Core.PlaneWaveLift

/-!
# The bare functional on the cosets is invariant under all the translations

Supplement `S-prop:one-loop-window`, Step 2, and `S-prop:bare-polarisation`: the functional
`-Σ_{𝒪 ≠ ℤp} F_{0,𝒪}` of the cosets of a character `ψ₀` (`bareLevelFunctional`) is invariant under
all the translations of the torus, not only those of `T_p = φ(ker ψ₀)`, so that its polarisation on
the fields (`bareKerFunctional`) is read on its symbols (`polarisationForm_bondField_eq_symbolForm`,
`planeWaveSymbol_eq_polarisationSymbol`).  The translations of the torus are isometries of the
forms which commute with those of `T_p` and conjugate the operators of the level at `U` to those at
the translated configuration (`Core/CosetOperatorTranslation.lean`); the functional of a level on
the blocks is invariant under such a conjugation (`sumBlochLevelFunctional_of_isometry`).

## Main statements

* `bareLevelFunctional_translate`: `F_0(θ_t U) = F_0(U)`.
* `bareKerFunctional_comp_fieldEquiv_translation`: the functional of the fields is invariant
  under the translations of the fields.
* `isTranslationInvariantCoeff_bareKerFunctional`: its coefficients are translation invariant.
* `isLevelFunction_bareKerFunctional`: for a compact simple group, the bare functional is a
  function of the fine lattice which its symbols read (`IsLevelFunction`).

## References

* Supplement `S-prop:one-loop-window` (Step 2), `S-prop:bare-polarisation`, `S-sec:symbols`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {K : ℕ} [NeZero K] {H : Type*}
  [AddCommGroup H] [Fintype H]

/-- **`F_0` on the cosets is invariant under all the translations of the torus**
(Supplement `S-prop:one-loop-window`, Step 2, and `S-prop:bare-polarisation`: the functional is
translation invariant, so that its polarisation is read on the symbols): `F_0(θ_t U) = F_0(U)`.
The translations of the torus are isometries of the forms which commute with those of
`T_p = φ(ker ψ₀)` (`isIntertwiningMap_bondTranslationRep_id`,
`isIntertwiningMap_siteTranslationRep_id`) and carry `h(U)`, `D_U` to `h(θ_t U)`, `D_{θ_t U}`
(`isTranslationCovariant_gaugeInvariantHessian`, `isTranslationCovariant_covariantDerivative`); the
functional of a level on the blocks is invariant under such a conjugation of its operators
(`sumBlochLevelFunctional_of_isometry`). -/
theorem bareLevelFunctional_translate (φ : H →+ Site K) (ψ₀ : AddChar H ℂ) (U : Config N K)
    (t : Site K) :
    bareLevelFunctional hG φ ψ₀ (StraightExtension.translate U t) =
      bareLevelFunctional hG φ ψ₀ U := by
  have hb := isUnitary_bondTranslationRep (φ := AddMonoidHom.id (Site K)) (hG := hG)
  have hs := isUnitary_siteTranslationRep (φ := AddMonoidHom.id (Site K)) (hG := hG)
  set g : Multiplicative (Site K) := .ofAdd (-t)
  have hh := Representation.eq_linHom_apply_iff.1
    ((isTranslationCovariant_gaugeInvariantHessian hG (.id _)).apply_translate g U)
  have hD := Representation.eq_linHom_apply_iff.1
    ((isTranslationCovariant_covariantDerivative hG (.id _) 1).apply_translate g U)
  have hU : StraightExtension.translate U t = StraightExtension.translate U (-g.toAdd) := by
    rw [toAdd_ofAdd, neg_neg]
  have hker := fun {W : Type _} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
      (ρ : Representation ℝ (Multiplicative H) W) (f : W →ₗ[ℝ] W)
      (hf : ρ.IsIntertwiningMap ρ f) ↦
    (⟨fun k v ↦ hf.isIntertwining _ v⟩ : ρ.IsKerIntertwining ρ ψ₀ f)
  rw [bareLevelFunctional, bareLevelFunctional, neg_inj, hU]
  refine sumBlochLevelFunctional_of_isometry (j := 0) (e₀ := hb.linearIsometryEquiv g)
    (eZ := hb.linearIsometryEquiv g) (eY := hs.linearIsometryEquiv g)
    isUnitary_bondTranslationRep isUnitary_bondTranslationRep
    (hker _ _ (isIntertwiningMap_bondTranslationRep_id hG φ g))
    (hker _ _ (isIntertwiningMap_bondTranslationRep_id hG φ g))
    (hker _ _ (isIntertwiningMap_siteTranslationRep_id hG φ g)) (LinearMap.congr_fun hh)
    (fun _ ↦ ?_) (LinearMap.congr_fun hD)
  rw [seqComp_zero, LinearMap.id_apply, LinearMap.id_apply]

/-- **The bare functional is invariant under all the translations of the fields**: the average
over `T_p` commutes with them (`kerAverage_fieldEquiv_translation`), `e^{i θ_y b} = θ_y e^{ib}`
(`toConfig_expField_fieldEquiv_translation`), and `F_0` is translation invariant
(`bareLevelFunctional_translate`). -/
theorem bareKerFunctional_comp_fieldEquiv_translation (φ : H →+ Site K) (ψ₀ : AddChar H ℂ)
    (y : Site K) :
    bareKerFunctional hG φ ψ₀ ∘ (LatticeSymm.translation y).fieldEquiv (LieSpace hG) =
      bareKerFunctional hG φ ψ₀ := by
  funext b
  rw [Function.comp_apply, bareKerFunctional, bareKerFunctional, kerAverage_fieldEquiv_translation,
    toConfig_expField_fieldEquiv_translation, bareLevelFunctional_translate]

/-- **The coefficients of the bare functional are translation invariant**, the hypothesis under
which its polarisation is read on its symbol (`polarisationForm_bondField_eq_symbolForm`,
`planeWaveSymbol_eq_polarisationSymbol`): the functional is invariant under the translations
(`bareKerFunctional_comp_fieldEquiv_translation`). -/
theorem isTranslationInvariantCoeff_bareKerFunctional (φ : H →+ Site K) (ψ₀ : AddChar H ℂ) :
    IsTranslationInvariantCoeff (bareKerFunctional hG φ ψ₀) :=
  .of_comp_translateBond fun a ↦ .of_eq <| by
    rw [← LatticeSymm.fieldEquiv_translation, bareKerFunctional_comp_fieldEquiv_translation]

/-- **The bare functional is a function of the fine lattice which its symbols read**, for a
compact simple group (Supplement `S-prop:bare-from-top`, "The lift": "`F_0` is invariant under the
gauge transformations, its coefficient of first order at the trivial configuration vanishes, and
its polarisation annihilates the pure gauge fields"; `IsLevelFunction`): it is analytic at `0`
(`contDiffAt_bareKerFunctional`), invariant under the constant gauge transformations
(`bareKerFunctional_comp_adField`), its polarisation vanishes on the gradients
(`vanishesOnGradients_bareKerFunctional`), and it is translation invariant
(`isTranslationInvariantCoeff_bareKerFunctional`). -/
theorem isLevelFunction_bareKerFunctional [CompactSpace G.carrier] (hsimple : G.IsSimple)
    (φ : H →+ Site K) (ψ₀ : AddChar H ℂ) : IsLevelFunction (bareKerFunctional hG φ ψ₀) where
  contDiffAt := contDiffAt_bareKerFunctional hG φ ψ₀
  comp_adField w := .of_eq (bareKerFunctional_comp_adField hG φ ψ₀ w)
  vanishesOnGradients := vanishesOnGradients_bareKerFunctional hG hsimple φ ψ₀
  isTranslationInvariantCoeff := isTranslationInvariantCoeff_bareKerFunctional hG φ ψ₀

end CoreLean.WilsonLoop
