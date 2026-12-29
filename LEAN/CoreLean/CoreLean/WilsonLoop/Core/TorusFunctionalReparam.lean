module

public import CoreLean.WilsonLoop.Core.GaussianNormalisationReparam
public import CoreLean.WilsonLoop.Core.StepFunctional

/-!
# The step functionals of the torus do not depend on the block size and the separation

On the torus the domains of the steps are `𝕋 = Ω_1 = ⋯ = Ω_{n+1}` (Core `def:polarisation`,
`thm:small-field-step`), and the objects of the steps are defined in Lean on the torus sequence
`DomainSeq.torus S e he R`, which records a block size `M = L^e` and a separation `R`.  The minimal
configurations, the averages and the sets of the coordinates read only the domains, and so do the
form of the unit lattice and the normalisation `Z^{(n)}` (`Core/GaussianNormalisationReparam.lean`).
This file draws the consequence for the whole recursion of the steps: the form `Γ`, the exponent and
the fluctuation integral of a step, the step functional, the old action and the step functional of
a level do not depend on `(e, R)`.

## Main statements

* `CoreLean.WilsonLoop.torusBackground_congr_params`: the background field does not depend on the
  block size and the separation.
* `CoreLean.WilsonLoop.torusGaussForm_congr_params`, `torusExponent_congr_params`,
  `torusFluctIntegral_congr_params`: the form `Γ = C^* Δ^{(n)} C`, the exponent `Σ_Y 𝐕(Y; A)`
  and the fluctuation integral of a step do not depend on the block size and the separation.
* `CoreLean.WilsonLoop.torusStepFunctional_congr_params`: nor does the step functional
  `log Z^{(n)} + log ∫ χ^{(n)} e^{Σ_Y 𝐕} dμ_C`, for a given old action.
* `CoreLean.WilsonLoop.torusOldAction_congr_params`, `torusLevelFunctional_congr_params`: by
  induction on the steps, nor do the old action `E_j` and the step functional `F_{n+1}` of the
  level `n + 1`.

## Implementation notes

The objects of two torus sequences with the same domains agree definitionally except the data of
the form, whose sequence records the parameters (`torusUnitData_eq_reparam`).  The proofs rewrite
the form and `Z^{(n)}` by the results of `Core/GaussianNormalisationReparam.lean` and close the
rest by `congrArg`; the remaining differences (the minimal configurations, the sets, the fields)
are checked by unfolding.

## References

* Core `def:polarisation`, `thm:small-field-step`, `eq:step-torus-identity`, `def:old-terms`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  (hr : G.IsLogRadius r) (hG : G.LieInput) (S : Scales) {e e' : ℕ} (he : e ≤ S.mT)
  (he' : e' ≤ S.mT) {R R' : ℕ} [NeZero R] [NeZero R'] (a₀v a₁v : ℝ) (n : ℕ) (hn : n + 1 ≤ S.k)

omit [NeZero N] [NeZero R] [NeZero R'] in
/-- **The background field `U_p(W)` of the torus does not depend on the block size and the
separation of the torus sequence**: the minimal configurations read only the domains. -/
theorem torusBackground_congr_params (p : ℕ) (hp : p ≤ S.k) (W : GField G (S.cellNum p)) :
    torusBackground hr hG S e he R a₀v a₁v p hp W =
      torusBackground hr hG S e' he' R' a₀v a₁v p hp W := by
  unfold torusBackground stepBackgroundField
  split_ifs <;> rfl

/-- **The form `Γ = C^* Δ^{(n)}(U_{n+1}) C` of a step on the torus does not depend on the block
size and the separation of the torus sequence.** -/
theorem torusGaussForm_congr_params (W : GField G (S.cellNum (n + 1))) :
    torusGaussForm hr hG S e he R a₀v a₁v n hn W =
      torusGaussForm hr hG S e' he' R' a₀v a₁v n hn W := by
  unfold torusGaussForm
  rw [torusBackground_congr_params hr hG S he he' (R := R) (R' := R')]
  rw [torusUnitData_eq_reparam hG S he he' (R' := R') r n hn]
  exact unitRealForm_reparam hG _ _ _

/-- **The exponent `Σ_Y 𝐕(Y; A)` of the fluctuation integral of a step on the torus does not
depend on the block size and the separation of the torus sequence**, for a given old action. -/
theorem torusExponent_congr_params (g : ℝ) (E : GField G S.size → ℝ)
    (W : GField G (S.cellNum (n + 1))) :
    torusExponent hr hG S e he R a₀v a₁v n hn g E W =
      torusExponent hr hG S e' he' R' a₀v a₁v n hn g E W := by
  funext A
  refine (torusExponent_eq_fieldExponent hr hG S e he R a₀v a₁v n hn g E W A).trans
    (Eq.trans ?_ (torusExponent_eq_fieldExponent hr hG S e' he' R' a₀v a₁v n hn g E W A).symm)
  rw [torusGaussForm_congr_params hr hG S he he' (R' := R')]
  rfl

/-- **The fluctuation integral of a step on the torus does not depend on the block size and the
separation of the torus sequence**, for a given old action. -/
theorem torusFluctIntegral_congr_params (g : ℝ) (χ : ℝ → ℝ) (E : GField G S.size → ℝ)
    (W : GField G (S.cellNum (n + 1))) :
    torusFluctIntegral hr hG S e he R a₀v a₁v n hn g χ E W =
      torusFluctIntegral hr hG S e' he' R' a₀v a₁v n hn g χ E W :=
  congrArg₂ (fun Q X ↦ fluctIntegral Q χ g X)
    (torusGaussForm_congr_params hr hG S he he' a₀v a₁v n hn W)
    (torusExponent_congr_params hr hG S he he' a₀v a₁v n hn g E W)

/-- **The step functional of the torus does not depend on the block size and the separation of
the torus sequence** (Core `def:polarisation`: the domains of the steps are the full torus), for a
given old action: neither `log Z^{(n)}(U_{n+1})` (`gaussianNormalisation_congr_params`) nor the
logarithm of the fluctuation integral does. -/
theorem torusStepFunctional_congr_params (g : ℝ) (χ : ℝ → ℝ) (E : GField G S.size → ℝ) :
    torusStepFunctional hr hG S e he R a₀v a₁v n hn g χ E =
      torusStepFunctional hr hG S e' he' R' a₀v a₁v n hn g χ E := by
  funext W
  exact congrArg₂ (fun z I ↦ Real.log z + Real.log I)
    ((congrArg (gaussianNormalisation hG S e he R r n hn ∘ GField.toConfig)
        (torusBackground_congr_params hr hG S he he' a₀v a₁v (n + 1) hn W)).trans
      (gaussianNormalisation_congr_params hG S he he' (R' := R') r n hn _))
    (torusFluctIntegral_congr_params hr hG S he he' a₀v a₁v n hn g χ E W)

variable (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ)

/-- **The old action of the torus does not depend on the block size and the separation of the
torus sequence** (Core `def:old-terms` with `Λ_j = 𝕋`): by induction on the steps, each step
functional is unchanged (`torusStepFunctional_congr_params`). -/
theorem torusOldAction_congr_params (j : ℕ) :
    torusOldAction hr hG S e he R a₀v a₁v g β χ j =
      torusOldAction hr hG S e' he' R' a₀v a₁v g β χ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext U
    simp only [torusOldAction, ih, torusStepFunctional_congr_params hr hG S he he' (R' := R')]

/-- **The step functional of the level `n + 1` of the torus does not depend on the block size and
the separation of the torus sequence** (Core `def:polarisation`, `Ω_1 = ⋯ = Ω_{n+1} = 𝕋`). -/
theorem torusLevelFunctional_congr_params :
    torusLevelFunctional hr hG S e he R a₀v a₁v n hn g β χ =
      torusLevelFunctional hr hG S e' he' R' a₀v a₁v n hn g β χ := by
  funext W
  rw [torusLevelFunctional, torusLevelFunctional,
    torusOldAction_congr_params hr hG S he he' (R' := R'),
    torusStepFunctional_congr_params hr hG S he he' (R' := R')]

end WilsonLoop

end CoreLean
