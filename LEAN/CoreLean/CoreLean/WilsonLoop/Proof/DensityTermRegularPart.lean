module

public import CoreLean.WilsonLoop.Core.TreatedCoupling
public import CoreLean.WilsonLoop.Proof.TrivialTermLowerBound

/-!
# The regular part of a density term — [WL] `eq:effective-action`

## Main statements

* `coreIntegrand_inj` shows that a nonzero prefactor makes the integrand injective
  in the real exponent.
* `TermAction.eval_sub_eval` identifies the difference of two effective actions with the
  difference of their regular parts when the couplings agree through the order of the term.
* `CoreTerm.IsDensityTerm.im_exponent_eq_zero` shows that the exponent is real on the
  history set wherever the test function is nonzero.
* `CoreTerm.IsDensityTerm.regularPart_eq_of_ne_zero` recovers the regular part at a
  background from the integrand, for any label. The data must agree on the couplings
  up to the order of the term.
* `CoreTerm.hasRemainingRegularBound_of_regularPart_eq` transfers the bound on the
  second family and the uncollected terms between two choices of shared data, using
  the first-family estimates for both choices.

## References

Core `eq:density`, [WL] `eq:effective-action`, `eq:regular-part` and the proof of
`prop:large-field-weight`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

/-- For a nonzero prefactor the integrand in Core `eq:density` determines a real exponent. -/
theorem coreIntegrand_inj {χ : ℝ} {A B : ℂ} (hχ : χ ≠ 0) (hA : A.im = 0) (hB : B.im = 0) :
    coreIntegrand χ A = coreIntegrand χ B ↔ A = B := by
  rw [coreIntegrand_eq_ofReal hA, coreIntegrand_eq_ofReal hB, Complex.ofReal_inj]
  exact ⟨fun h ↦ Complex.ext (Real.exp_injective (mul_left_cancel₀ hχ h)) (hA.trans hB.symm),
    by rintro rfl; rfl⟩

variable {N n : ℕ} {C : CubeSystem}

/-- With fixed couplings, changing the shared data changes [WL] `eq:effective-action`
by the difference of the regular parts alone. -/
theorem TermAction.eval_sub_eval {P : Type*} {G : GaugeGroup N} {D D₀ : DensityCouplings N C}
    (T : TermAction N C P) (ℓ : Label C n) (a : ℂ) (hG : G.LieInput)
    (hg : ∀ j ≤ n, D.coupling j = D₀.coupling j)
    (U : Config N C.size) (F : ScaleForms N C.size) (p : P) (h : ScaleForms N C.size) :
    T.eval D ℓ a hG U F p h - T.eval D₀ ℓ a hG U F p h =
      T.regularPart D ℓ a hG U - T.regularPart D₀ ℓ a hG U := by
  rw [eval, eval, funext (invCouplingSq_congr hg T.cutoff)]
  abel

namespace CoreTerm

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {c : DensityConstants C G} {D D₀ : DensityCouplings N C} {t : CoreTerm C G n}
  {S S₀ : DensitySpaces N C} {x : t.Field}

/-- The real exponent in Core `eq:density` on the history set wherever the test function
does not vanish (Core `thm:inductive`, “Real terms”). -/
theorem IsDensityTerm.im_exponent_eq_zero (ht : t.IsDensityTerm c D S)
    (hD : D.IsRealOnReal G (S.regularPairs c) S.derived n)
    (hx : x ∈ t.history) (hχ : t.testFunction c x ≠ 0) :
    (t.exponent c D x).im = 0 := by
  have hb := ht.backgroundIn x hx hχ
  have ha : ((C.spacing 0 : ℝ) : ℂ).im = 0 := Complex.ofReal_im _
  have hU := t.isGField_backgroundConfig x
  have hF := ht.fluct_mem x hx
  have hB := ht.boundaryField_mem x hx
  rw [exponent, Complex.add_im, TermAction.im_eval_eq_zero hD ht.real ha hU hF hB hb,
    TermAction.im_relicPart_eq_zero ht.real ha hU hF hB hb.relic, add_zero]

/-- The integrand of Core `eq:density` determines the regular part for any label at
fields with nonzero weight and test function. The data need only agree on the couplings
up to the order of the term. The remaining parts of [WL] `eq:effective-action` and the
relic terms are fixed by the term itself. -/
theorem IsDensityTerm.regularPart_eq_of_ne_zero (ht : t.IsDensityTerm c D S)
    (ht₀ : t.IsDensityTerm c D₀ S₀)
    (hD : D.IsRealOnReal G (S.regularPairs c) S.derived n)
    (hD₀ : D₀.IsRealOnReal G (S₀.regularPairs c) S₀.derived n)
    (hg : ∀ j ≤ n, D.coupling j = D₀.coupling j)
    (hx : x ∈ t.history) (hw : (t.weight x : ℝ) * t.testFunction c x ≠ 0) :
    t.action.regularPart D t.label (C.spacing 0) c.hG (t.backgroundConfig x) =
      t.action.regularPart D₀ t.label (C.spacing 0) c.hG (t.backgroundConfig x) := by
  have hχ := right_ne_zero_of_mul hw
  have he := (coreIntegrand_inj hw (ht.im_exponent_eq_zero hD hx hχ)
    (ht₀.im_exponent_eq_zero hD₀ hx hχ)).mp
      ((ht.integrand_eq_of_mem hx).symm.trans (ht₀.integrand_eq_of_mem hx))
  rw [exponent, exponent, add_left_inj, ← sub_eq_zero, TermAction.eval_sub_eval _ _ _ _ hg,
    sub_eq_zero] at he
  exact he

/-- Transfer the remaining bound of [WL] `eq:trivial-term-lower` between data with the
same regular part. The price is the sum of the first-family bounds in Core
`eq:theorem-two`, with possibly different constants and exponents. -/
theorem hasRemainingRegularBound_of_regularPart_eq {B E b E₀ b₀ : ℝ}
    (h : t.label.NoLargeFields) (hφ : t.label.AreCutoffs t.action.cutoff)
    (hr : t.HasRemainingRegularBound c D₀ B) (hv : t.HasRegularValues c D E b)
    (hv₀ : t.HasRegularValues c D₀ E₀ b₀) (hE : 0 ≤ E) (hb : 0 < b)
    (hE₀ : 0 ≤ E₀) (hb₀ : 0 < b₀)
    (heq : ∀ x ∈ t.history, t.testFunction c x ≠ 0 →
      t.action.regularPart D t.label (C.spacing 0) c.hG (t.backgroundConfig x) =
        t.action.regularPart D₀ t.label (C.spacing 0) c.hG (t.backgroundConfig x)) :
    t.HasRemainingRegularBound c D
      (B + E₀ * (1 - (C.L : ℝ) ^ (-b₀))⁻¹ + E * (1 - (C.L : ℝ) ^ (-b))⁻¹) := by
  intro x hx hχ
  have he := congrArg (· + t.action.rPart t.label (C.spacing 0) c.hG (t.backgroundConfig x))
    (heq x hx hχ)
  rw [TermAction.regularPart_eq_firstRegularPart_add_secondRegularPart,
    TermAction.regularPart_eq_firstRegularPart_add_secondRegularPart, add_assoc, add_assoc,
    add_comm (t.action.firstRegularPart D₀ _ _ _ _)] at he
  rw [← sub_eq_iff_eq_add'.2 he.symm, add_mul, add_mul]
  refine (norm_sub_le _ _).trans <| add_le_add ?_ ((hv x hx hχ).norm_firstRegularPart_le h hφ hE hb)
  exact (norm_add_le _ _).trans (add_le_add (hr x hx hχ)
    ((hv₀ x hx hχ).norm_firstRegularPart_le h hφ hE₀ hb₀))

end CoreTerm

end CoreLean.WilsonLoop
