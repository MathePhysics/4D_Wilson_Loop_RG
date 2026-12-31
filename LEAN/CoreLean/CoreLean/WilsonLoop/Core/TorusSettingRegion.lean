module

public import CoreLean.WilsonLoop.Core.TorusBackgroundRegion
public import CoreLean.WilsonLoop.Core.TorusFunctionalReparam

/-!
# The objects of a step of two settings agree on regular data

The objects of the step `n → n + 1` on a torus (`Core/TorusFluctIntegral.lean`) — the reference
field `V^{(n)}`, the field `e^{iB'(gA)} V^{(n)}` of a fluctuation, the form `Γ`, the Jacobian ratio,
the exponent `Σ_Y 𝐕(Y; A)` and the remainder `𝐏^{(n)}`, the fluctuation integral and the step
functional — read the numbers `a^v_0`, `a^v_1` of `thm:minimiser` only through the minimal
configurations `U_{n+1}(W)` and `U_n(e^{iB'(gA)} V^{(n)})`.  So the objects of two settings agree
wherever these minimal configurations agree, and they do for data regular with a common bound of
the two sets of numbers (`torus_stepBackgroundField_eq_of_isRegularData`).  The fluctuation
integral reads the exponent only on the support of the cut-off, so the regularity of the moved
fields is needed there only, and no integrability condition enters.

## Main definitions

* `torusMovedBackground`: the minimal configuration `U_n(e^{iB'(gA)} V^{(n)})` of a fluctuation
  `A`, at which the exponent reads the old action.

## Main statements

* `fluctIntegral_congr`: the fluctuation integral reads the exponent on the support of the
  cut-off only.
* `torusExponent_congr_background`, `torusFluctIntegral_congr_background`,
  `torusStepFunctional_congr_background`: on one torus sequence and at one log radius, the
  exponent of two pairs `(a^v_0, a^v_1)` and two old actions agree when the two minimal
  configurations and the two old actions agree at the configurations the step reads; the
  fluctuation integrals and the step functionals agree when the backgrounds agree and the
  exponents agree on the support of the cut-off.
* `torusBackground_eq_of_isRegularData`: the minimal configurations of two settings, possibly of
  two log radii, agree at data regular with a common bound.
* `torusExponent_eq_of_isRegularData`, `torusStepFunctional_eq_of_isRegularData`: the exponents
  and the step functionals of two settings of one log radius, with their own block sizes and
  separations, agree at regular data, for old actions which agree at the configurations the step
  reads.

## Implementation notes

The second group follows from the first by `torusBackground_eq_of_isRegularData` and the
independence of the block size and the separation (`Core/TorusFunctionalReparam.lean`).  The
radius `r_G` is fixed there: the coordinates of the fluctuation, their Jacobian and the form `Γ`
read the radius through the unit average and its fixed point `D̃`, and their comparison at two radii
is a separate step.  So these statements are the induction step, at one log radius, of the proof
that the coefficients `β_j` of [WL] `eq:beta-definition` do not depend on the setting, which
strengthens [WL] `lem:infinite-volume`(iv): there the limits depend on the constants of the
construction, among them the numbers of `thm:minimiser`, and here they do not.

## References

* [WL] `eq:beta-definition`, `eq:beta-split`, `lem:infinite-volume`.
* Core `def:step-setting`, `thm:minimiser`, `eq:fluctuation-weight`, `eq:localised-action`,
  `thm:small-field-step`, `eq:step-torus-identity`, `def:polarisation`.
-/

@[expose] public section

open Filter Finset

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]

/-! ### The fluctuation integral reads the exponent on the support of the cut-off -/

section Support

variable {β : Type*} [Fintype β] {χ : ℝ → ℝ} {g : ℝ} {X X' : (β → LieSpace hG) → ℝ}

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The integrand `∏_b χ(g ‖A(b)‖) e^{X(A)}` reads the exponent on the support of the cut-off
only** (Core `eq:step-torus-identity`): off the support it vanishes. -/
theorem fluctIntegrand_congr (h : ∀ A, fluctCutoff hG χ g A ≠ 0 → X A = X' A) :
    fluctIntegrand χ g X = fluctIntegrand χ g X' := by
  funext A
  by_cases hA : fluctCutoff hG χ g A = 0
  · simp only [fluctIntegrand, hA, zero_mul]
  · simp only [fluctIntegrand, h A hA]

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The fluctuation integral reads the exponent on the support of the cut-off only** (Core
`eq:step-torus-identity`): the integrands agree everywhere (`fluctIntegrand_congr`), with no
integrability condition. -/
theorem fluctIntegral_congr (Q : QuadraticForm ℝ (β → LieSpace hG))
    (h : ∀ A, fluctCutoff hG χ g A ≠ 0 → X A = X' A) :
    fluctIntegral Q χ g X = fluctIntegral Q χ g X' := by
  rw [fluctIntegral, fluctIntegral, fluctIntegrand_congr h]

end Support

/-! ### The minimal configuration of a fluctuation -/

section MovedBackground

variable (hr hG S e he R) (a₀v a₁v : ℝ) (n : ℕ) (hn : n + 1 ≤ S.k) (g : ℝ)
  (W : GField G (S.cellNum (n + 1))) (A : TorusFluct hG S e he R n hn)

omit [NeZero N] [NeZero R] in
/-- **The minimal configuration `U_n(e^{iB'(gA)} V^{(n)})` of a fluctuation `A`** (Core
`eq:fluctuation-weight`): the background on `T^{(n)}` of the moved field `torusMovedField`, at which
the exponent of the step reads the old action. -/
def torusMovedBackground : GField G S.size :=
  torusBackground hr hG S e he R a₀v a₁v n (Nat.le_of_succ_le hn)
    (torusMovedField hr hG S e he R a₀v a₁v n hn g W A)

omit [NeZero N] [NeZero R] in
/-- The defining identity of `torusMovedBackground`: `U_n` at the moved field. -/
theorem torusMovedBackground_def :
    torusMovedBackground hr hG S e he R a₀v a₁v n hn g W A =
      torusBackground hr hG S e he R a₀v a₁v n (Nat.le_of_succ_le hn)
        (torusMovedField hr hG S e he R a₀v a₁v n hn g W A) :=
  rfl

end MovedBackground

/-! ### The objects of a step read the numbers through the minimal configurations -/

section Background

variable {a₀v a₁v a₀v' a₁v' : ℝ} {n : ℕ} {hn : n + 1 ≤ S.k} {W : GField G (S.cellNum (n + 1))}
  {g : ℝ} {E E' : GField G S.size → ℝ}

omit [NeZero N] [NeZero R] in
/-- **The reference field `V^{(n)} = M^n(U_{n+1})` reads the numbers of `thm:minimiser` only
through the background `U_{n+1}(W)`** (Core `def:step-setting`(iii)). -/
theorem torusReference_congr_background
    (hW : torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W =
      torusBackground hr hG S e he R a₀v' a₁v' (n + 1) hn W) :
    torusReference hr hG S e he R a₀v a₁v n hn W =
      torusReference hr hG S e he R a₀v' a₁v' n hn W := by
  rw [torusReference_eq_fieldAverage, torusReference_eq_fieldAverage, hW]

omit [NeZero N] [NeZero R] in
/-- **The field `e^{iB'(gA)} V^{(n)}` of a fluctuation reads the numbers of `thm:minimiser` only
through the background `U_{n+1}(W)`** (Core `eq:fluctuation-coordinates`). -/
theorem torusMovedField_congr_background
    (hW : torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W =
      torusBackground hr hG S e he R a₀v' a₁v' (n + 1) hn W) :
    torusMovedField hr hG S e he R a₀v a₁v n hn g W =
      torusMovedField hr hG S e he R a₀v' a₁v' n hn g W := by
  funext A
  simp only [torusMovedField, torusReference_congr_background hW]

/-- **The form `Γ = C^* Δ^{(n)}(U_{n+1}) C` reads the numbers of `thm:minimiser` only through the
background `U_{n+1}(W)`** (Core `thm:small-field-step`(iii)). -/
theorem torusGaussForm_congr_background
    (hW : torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W =
      torusBackground hr hG S e he R a₀v' a₁v' (n + 1) hn W) :
    torusGaussForm hr hG S e he R a₀v a₁v n hn W =
      torusGaussForm hr hG S e he R a₀v' a₁v' n hn W := by
  rw [torusGaussForm_eq_unitRealForm, torusGaussForm_eq_unitRealForm, hW]

omit [NeZero N] [NeZero R] in
/-- **The Jacobian ratio `𝒥(gA) / 𝒥(0)` reads the numbers of `thm:minimiser` only through the
background `U_{n+1}(W)`** (Core `eq:jacobian`). -/
theorem torusJacobianRatio_congr_background
    (hW : torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W =
      torusBackground hr hG S e he R a₀v' a₁v' (n + 1) hn W) :
    torusJacobianRatio hr hG S e he R a₀v a₁v n hn g W =
      torusJacobianRatio hr hG S e he R a₀v' a₁v' n hn g W := by
  funext A
  simp only [torusJacobianRatio, torusReference_congr_background hW]

omit [NeZero N] [NeZero R] in
/-- **The terms of the exponent at a field `V` of `T^{(n)}` agree** (Core `eq:fluctuation-weight`)
when the minimal configurations `U_n(V)` and the old actions there agree. -/
theorem torusFieldExponent_congr_background {V : GField G (S.cellNum n)}
    (hV : torusBackground hr hG S e he R a₀v a₁v n (Nat.le_of_succ_le hn) V =
      torusBackground hr hG S e he R a₀v' a₁v' n (Nat.le_of_succ_le hn) V)
    (hE : E (torusBackground hr hG S e he R a₀v a₁v n (Nat.le_of_succ_le hn) V) =
      E' (torusBackground hr hG S e he R a₀v a₁v n (Nat.le_of_succ_le hn) V)) :
    torusFieldExponent hr hG S e he R a₀v a₁v n hn g E V =
      torusFieldExponent hr hG S e he R a₀v' a₁v' n hn g E' V := by
  rw [torusFieldExponent, torusFieldExponent, ← hV, hE]

omit [NeZero N] [NeZero R] in
/-- **The terms of the exponent at the background `U_{n+1}(W)` agree** (Core
`eq:fluctuation-weight`) when the backgrounds and the old actions there agree. -/
theorem torusBackgroundExponent_congr_background
    (hW : torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W =
      torusBackground hr hG S e he R a₀v' a₁v' (n + 1) hn W)
    (hE : E (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W) =
      E' (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W)) :
    torusBackgroundExponent hr hG S e he R a₀v a₁v n hn g E W =
      torusBackgroundExponent hr hG S e he R a₀v' a₁v' n hn g E' W := by
  rw [torusBackgroundExponent, torusBackgroundExponent, ← hW, hE]

/-- **The exponent `Σ_Y 𝐕(Y; A) = 𝐏^{(n)}(g; A) + E(U_n(A)) - E(U_{n+1})` of a fluctuation `A`
reads the numbers of `thm:minimiser` and the old action only at the configurations `U_{n+1}(W)` and
`U_n(A)`** (Core `eq:fluctuation-weight`, `eq:localised-action`): when the minimal configurations of
two pairs of numbers agree there, and two old actions agree at them, the exponents agree. -/
theorem torusExponent_congr_background {A : TorusFluct hG S e he R n hn}
    (hW : torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W =
      torusBackground hr hG S e he R a₀v' a₁v' (n + 1) hn W)
    (hEW : E (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W) =
      E' (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W))
    (hA : torusMovedBackground hr hG S e he R a₀v a₁v n hn g W A =
      torusMovedBackground hr hG S e he R a₀v' a₁v' n hn g W A)
    (hEA : E (torusMovedBackground hr hG S e he R a₀v a₁v n hn g W A) =
      E' (torusMovedBackground hr hG S e he R a₀v a₁v n hn g W A)) :
    torusExponent hr hG S e he R a₀v a₁v n hn g E W A =
      torusExponent hr hG S e he R a₀v' a₁v' n hn g E' W A := by
  rw [torusMovedBackground_def, torusMovedBackground_def,
    ← torusMovedField_congr_background hW] at hA
  rw [torusExponent_eq_fieldExponent, torusExponent_eq_fieldExponent,
    ← torusMovedField_congr_background hW, torusFieldExponent_congr_background hA hEA,
    torusJacobianRatio_congr_background hW, torusGaussForm_congr_background hW,
    torusBackgroundExponent_congr_background hW hEW]

/-- **The remainder `𝐏^{(n)}(g; A)` reads the numbers of `thm:minimiser` only through the minimal
configurations `U_{n+1}(W)` and `U_n(A)`** (Core `def:fluctuation-remainder`). -/
theorem torusRemainder_congr_background {A : TorusFluct hG S e he R n hn}
    (hW : torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W =
      torusBackground hr hG S e he R a₀v' a₁v' (n + 1) hn W)
    (hA : torusMovedBackground hr hG S e he R a₀v a₁v n hn g W A =
      torusMovedBackground hr hG S e he R a₀v' a₁v' n hn g W A) :
    torusRemainder hr hG S e he R a₀v a₁v n hn g W A =
      torusRemainder hr hG S e he R a₀v' a₁v' n hn g W A :=
  torusExponent_congr_background hW rfl hA rfl

/-- **The fluctuation integrals of two pairs of numbers and two old actions agree** (Core
`eq:step-torus-identity`) when the backgrounds `U_{n+1}(W)` agree and the exponents agree on the
support of the cut-off (`fluctIntegral_congr`); no integrability is needed. -/
theorem torusFluctIntegral_congr_background {χ : ℝ → ℝ}
    (hW : torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W =
      torusBackground hr hG S e he R a₀v' a₁v' (n + 1) hn W)
    (hA : ∀ A, torusCutoff hG S e he R n hn χ g A ≠ 0 →
      torusExponent hr hG S e he R a₀v a₁v n hn g E W A =
        torusExponent hr hG S e he R a₀v' a₁v' n hn g E' W A) :
    torusFluctIntegral hr hG S e he R a₀v a₁v n hn g χ E W =
      torusFluctIntegral hr hG S e he R a₀v' a₁v' n hn g χ E' W := by
  rw [torusFluctIntegral, torusFluctIntegral, torusGaussForm_congr_background hW]
  exact fluctIntegral_congr _ hA

/-- **The step functionals `log Z^{(n)}(U_{n+1}) + log ∫ χ^{(n)} e^{Σ_Y 𝐕} dμ_C` of two pairs of
numbers and two old actions agree** ([WL] `eq:beta-split`, Core `eq:step-torus-identity`) when the
backgrounds `U_{n+1}(W)` agree and the exponents agree on the support of the cut-off. -/
theorem torusStepFunctional_congr_background {χ : ℝ → ℝ}
    (hW : torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W =
      torusBackground hr hG S e he R a₀v' a₁v' (n + 1) hn W)
    (hA : ∀ A, torusCutoff hG S e he R n hn χ g A ≠ 0 →
      torusExponent hr hG S e he R a₀v a₁v n hn g E W A =
        torusExponent hr hG S e he R a₀v' a₁v' n hn g E' W A) :
    torusStepFunctional hr hG S e he R a₀v a₁v n hn g χ E W =
      torusStepFunctional hr hG S e he R a₀v' a₁v' n hn g χ E' W := by
  rw [torusStepFunctional, torusStepFunctional, torusFluctFunctional, torusFluctFunctional,
    torusFluctIntegral_congr_background hW hA, hW]

end Background

/-! ### The objects of a step of two settings at regular data -/

section Settings

open MinimiserConstants

variable {L : ℕ} {e' R' : ℕ} {he' : e' ≤ S.mT} [NeZero R'] {ε : ℝ}

/-- **The minimal configurations `U_p(W)` of two settings agree at data regular with a common
bound** (Core `thm:minimiser`(i), (ii), `lem:axial-representative`), for the numbers `K`, `K'` of
`thm:minimiser` of two log radii, at which its conclusion holds, and two torus sequences which fit
them (`torus_stepBackgroundField_eq_of_isRegularData`; at `p = 0` both are `W`). -/
theorem torusBackground_eq_of_isRegularData {r' : ℝ} {hr' : G.IsLogRadius r'}
    {K : MinimiserConstants G r L} {K' : MinimiserConstants G r' L} (H : K.IsMinimalOrbit hr hG)
    (H' : K'.IsMinimalOrbit hr' hG) {p : ℕ} {hp : p ≤ S.k}
    (hK : K.Fits (DomainSeq.torus S e he R p hp)) (hK' : K'.Fits (DomainSeq.torus S e' he' R' p hp))
    (hε : K.IsCommonBound K' ε) {W : GField G (S.cellNum p)}
    (hW : IsRegularData hr (DomainSeq.torus S e he R p hp) univ (Data.ofLayer p W) ε) :
    torusBackground hr hG S e he R K.a₀v K.a₁v p hp W =
      torusBackground hr' hG S e' he' R' K'.a₀v K'.a₁v p hp W := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [torusBackground_zero, torusBackground_zero]
  · rw [torusBackground_of_ne_zero hr hG S e he R _ _ hp hp0,
      torusBackground_of_ne_zero hr' hG S e' he' R' _ _ hp hp0]
    exact torus_stepBackgroundField_eq_of_isRegularData H H' hK hK' hε hW

variable {K K' : MinimiserConstants G r L} {n : ℕ} {hn : n + 1 ≤ S.k}
  {W : GField G (S.cellNum (n + 1))} {g : ℝ} {E E' : GField G S.size → ℝ}

/-- **The exponents `Σ_Y 𝐕(Y; A)` of a fluctuation in two settings of one log radius agree at
regular data** (Core `thm:minimiser`, `eq:fluctuation-weight`, `eq:localised-action`): the data
`W` of `T^{(n+1)}` and the data of the moved field `e^{iB'(gA)} V^{(n)}` of `T^{(n)}` regular with
a common bound of the two sets of numbers, and the two old actions agreeing at `U_{n+1}(W)` and
`U_n(A)`.  The block sizes and the separations of the two settings may differ. -/
theorem torusExponent_eq_of_isRegularData (H : K.IsMinimalOrbit hr hG)
    (H' : K'.IsMinimalOrbit hr hG) (hK : K.Fits (DomainSeq.torus S e he R (n + 1) hn))
    (hK' : K'.Fits (DomainSeq.torus S e' he' R' (n + 1) hn)) (hε : K.IsCommonBound K' ε)
    (hW : IsRegularData hr (DomainSeq.torus S e he R (n + 1) hn) univ (Data.ofLayer (n + 1) W) ε)
    (hEW : E (torusBackground hr hG S e he R K.a₀v K.a₁v (n + 1) hn W) =
      E' (torusBackground hr hG S e he R K.a₀v K.a₁v (n + 1) hn W))
    {A : TorusFluct hG S e he R n hn}
    (hA : IsRegularData hr (DomainSeq.torus S e he R n (Nat.le_of_succ_le hn)) univ
      (Data.ofLayer n (torusMovedField hr hG S e he R K.a₀v K.a₁v n hn g W A)) ε)
    (hEA : E (torusMovedBackground hr hG S e he R K.a₀v K.a₁v n hn g W A) =
      E' (torusMovedBackground hr hG S e he R K.a₀v K.a₁v n hn g W A)) :
    torusExponent hr hG S e he R K.a₀v K.a₁v n hn g E W A =
      torusExponent hr hG S e' he' R' K'.a₀v K'.a₁v n hn g E' W A := by
  rw [← torusExponent_congr_params hr hG S he he' (R := R)]
  have hW' := (torusBackground_eq_of_isRegularData H H' hK hK' hε hW).trans
    (torusBackground_congr_params hr hG S he' he (R' := R) _ _ _ _ W)
  refine torusExponent_congr_background hW' hEW ?_ hEA
  rw [torusMovedBackground_def, torusMovedBackground_def, ← torusMovedField_congr_background hW']
  exact (torusBackground_eq_of_isRegularData H H' (hK.congr_domainSeq _) (hK'.congr_domainSeq _)
    hε hA).trans (torusBackground_congr_params hr hG S he' he _ _ _ _ _)

/-- **The step functionals of two settings of one log radius agree at regular data** ([WL]
`eq:beta-split`, Core `thm:minimiser`, `eq:step-torus-identity`): the data `W` of `T^{(n+1)}`
regular with a common bound of the two sets of numbers, and, on the support of the cut-off, the data
of the moved fields regular with it and the two old actions agreeing at `U_n(A)`; the old actions
agree at `U_{n+1}(W)` too.  The block sizes and the separations of the two settings may differ. -/
theorem torusStepFunctional_eq_of_isRegularData (H : K.IsMinimalOrbit hr hG)
    (H' : K'.IsMinimalOrbit hr hG) (hK : K.Fits (DomainSeq.torus S e he R (n + 1) hn))
    (hK' : K'.Fits (DomainSeq.torus S e' he' R' (n + 1) hn)) (hε : K.IsCommonBound K' ε)
    {χ : ℝ → ℝ}
    (hW : IsRegularData hr (DomainSeq.torus S e he R (n + 1) hn) univ (Data.ofLayer (n + 1) W) ε)
    (hEW : E (torusBackground hr hG S e he R K.a₀v K.a₁v (n + 1) hn W) =
      E' (torusBackground hr hG S e he R K.a₀v K.a₁v (n + 1) hn W))
    (hA : ∀ A, torusCutoff hG S e he R n hn χ g A ≠ 0 →
      IsRegularData hr (DomainSeq.torus S e he R n (Nat.le_of_succ_le hn)) univ
        (Data.ofLayer n (torusMovedField hr hG S e he R K.a₀v K.a₁v n hn g W A)) ε ∧
      E (torusMovedBackground hr hG S e he R K.a₀v K.a₁v n hn g W A) =
        E' (torusMovedBackground hr hG S e he R K.a₀v K.a₁v n hn g W A)) :
    torusStepFunctional hr hG S e he R K.a₀v K.a₁v n hn g χ E W =
      torusStepFunctional hr hG S e' he' R' K'.a₀v K'.a₁v n hn g χ E' W := by
  rw [← torusStepFunctional_congr_params hr hG S he he' (R := R)]
  refine torusStepFunctional_congr_background
    ((torusBackground_eq_of_isRegularData H H' hK hK' hε hW).trans
      (torusBackground_congr_params hr hG S he' he _ _ _ _ W)) fun A hχ ↦ ?_
  exact (torusExponent_eq_of_isRegularData H H' hK hK' hε hW hEW (hA A hχ).1 (hA A hχ).2).trans
    (congrFun (torusExponent_congr_params hr hG S he' he _ _ n hn g E' W) A)

end Settings

end CoreLean.WilsonLoop
