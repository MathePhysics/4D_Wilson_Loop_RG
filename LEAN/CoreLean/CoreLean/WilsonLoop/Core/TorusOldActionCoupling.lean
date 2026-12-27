module

public import CoreLean.WilsonLoop.Core.FluctIntegralCoupling
public import CoreLean.WilsonLoop.Core.StepRemainderCoupling

/-!
# Joint analyticity of the old action on a torus

The step `j → j + 1` of Core `thm:small-field-step` reads the old action at two configurations.
Both the configurations and the old action can vary with a parameter. In the application
to [WL] `prop:coefficients`(ii), the parameters are the data of a torus, the couplings of
the steps and the coefficients of the earlier steps.

The physical variable `a = g_j • A` of Core `prop:coupling-continuity` keeps the moved
configuration and the cut-off fixed as the coupling varies at fixed data. The remainder
is analytic by interpolation between the constant couplings one and two. The same two
chains of data therefore suffice throughout the induction on the levels of the torus.

## Main statements

In the namespace `IsOldActionAnalyticChain`:

* `analyticAt_torusExponent_coupling` gives joint analyticity of the exponent in the
  parameter and the physical fluctuation on the closed domain carrying the cut-off.
* `analyticAt_torusFluctFunctional_coupling` gives analyticity of the logarithm of the
  fluctuation integral. This is the part whose moment enters [WL] `eq:beta-split`.
* `analyticAt_torusLevelFunctional_coupling` includes the Gaussian normalisation.
* `analyticAt_torusOldAction_coupling` proves by induction that the old action of level
  `j` is analytic along analytic families of configurations, couplings and coefficients.

## Implementation notes

The induction ranges over all real normed parameter spaces of a fixed universe. At
level `j` the old action reads the entries `g i`, `β (i + 1)` and `χ i` for `i < j`.
In the step we apply the induction hypothesis on the product of the parameter space
with the fluctuation space, pulling these entries back along the first projection.
Only the current coupling is needed in addition for the step functional. The coefficient
`β (j + 1)` enters when subtracting the counterterm in `torusOldAction_succ`.

## References

* Core `def:old-terms`, `eq:localised-action`, `eq:step-torus-identity`,
  `thm:small-field-step`(i), (iii), (v), `prop:coupling-continuity`.
* [WL] `eq:beta-split`, `prop:coefficients`(ii).
-/

@[expose] public section

universe u

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

namespace IsOldActionAnalyticChain

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {S : Scales} {e : ℕ} {he : e ≤ S.mT}
  {R : ℕ} [NeZero R] {a₀v a₁v : ℝ} {n : ℕ} {hnk : n ≤ S.k} {t : ℕ → ℝ}
  {𝒰 : ℕ → Set (GField G S.size)} {𝒲 : (i : ℕ) → Set (GField G (S.cellNum i))}
  (h₁ : IsOldActionAnalyticChain.{u} hr hG S e he R a₀v a₁v n hnk (fun _ ↦ 1) t 𝒰 𝒲)
  (h₂ : IsOldActionAnalyticChain.{u} hr hG S e he R a₀v a₁v n hnk (fun _ ↦ 2) t 𝒰 𝒲)
  {χ : ℕ → ℝ → ℝ}

section Step

/-! ### The old action in the exponent -/

variable {j : ℕ} (hj : j + 1 ≤ n)
  (hE : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g β : E → ℕ → ℝ} {U : E → GField G S.size} {p₀ : E},
    (∀ i < j, AnalyticAt ℝ (fun p ↦ g p i) p₀) → (∀ i < j, 0 < g p₀ i) →
    (∀ i < j, AnalyticAt ℝ (fun p ↦ β p (i + 1)) p₀) →
    GField.AnalyticFamilyAt U p₀ → U p₀ ∈ 𝒰 j →
      AnalyticAt ℝ (fun p ↦ torusOldAction hr hG S e he R a₀v a₁v (g p) (β p) χ j (U p)) p₀)
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {p₀ : E}
  {g β : E → ℕ → ℝ} {W : E → GField G (S.cellNum (j + 1))}
  (hg : ∀ i < j, AnalyticAt ℝ (fun p ↦ g p i) p₀) (hg₀ : ∀ i < j, 0 < g p₀ i)
  (hβ : ∀ i < j, AnalyticAt ℝ (fun p ↦ β p (i + 1)) p₀)
  (hW : GField.AnalyticFamilyAt W p₀) (hW₀ : W p₀ ∈ 𝒲 (j + 1))

include h₁ hj hE hg hg₀ hβ hW hW₀

/-- The difference of the old actions in Core `eq:localised-action` is jointly analytic
in the parameter and the physical field, given the induction hypothesis at level `j`.
The moved minimiser at coupling one and the background are analytic families through
`𝒰 j`. The old actions at both configurations use the same parameter-dependent entries. -/
theorem analyticAt_torusOldAction_sub_coupling
    {a : TorusFluct hG S e he R j (hj.trans hnk)} (ha : a ∈ fluctDomain hG 1 (t j)) :
    AnalyticAt ℝ (fun q : E × TorusFluct hG S e he R j (hj.trans hnk) ↦
      torusOldAction hr hG S e he R a₀v a₁v (g q.1) (β q.1) χ j
        (torusBackground hr hG S e he R a₀v a₁v j (Nat.le_of_succ_le (hj.trans hnk))
          (torusMovedField hr hG S e he R a₀v a₁v j (hj.trans hnk) 1 (W q.1) q.2)) -
      torusOldAction hr hG S e he R a₀v a₁v (g q.1) (β q.1) χ j
        (torusBackground hr hG S e he R a₀v a₁v (j + 1) (hj.trans hnk) (W q.1))) (p₀, a) := by
  have hg' (i : ℕ) (hi : i < j) :
      AnalyticAt ℝ (fun q : E × TorusFluct hG S e he R j (hj.trans hnk) ↦ g q.1 i) (p₀, a) :=
    (hg i hi).comp_of_eq analyticAt_fst rfl
  have hβ' (i : ℕ) (hi : i < j) :
      AnalyticAt ℝ (fun q : E × TorusFluct hG S e he R j (hj.trans hnk) ↦
        β q.1 (i + 1)) (p₀, a) :=
    (hβ i hi).comp_of_eq analyticAt_fst rfl
  have hmov := hE (g := fun q ↦ g q.1) (β := fun q ↦ β q.1) hg' hg₀ hβ'
    (h₁.analyticFamilyAt_movedMinimiser hj hW hW₀ ha) (h₁.movedMinimiser_mem hj hW₀ ha)
  have hbg := hE (g := fun q ↦ g q.1) (β := fun q ↦ β q.1) hg' hg₀ hβ'
    ((h₁.analyticFamilyAt_torusBackground hj hW hW₀).comp_fst a) (h₁.torusBackground_mem hj hW₀)
  exact hmov.sub hbg

variable (hgj : AnalyticAt ℝ (fun p ↦ g p j) p₀) (hgj₀ : 0 < g p₀ j)

include h₂ hgj hgj₀

/-- Joint analyticity of the exponent of Core `eq:localised-action` with varying
couplings and coefficients. At a fixed physical field, `torusMovedField_inv_smul`
removes the current coupling from the old terms. The remainder is analytic by
interpolation on the common physical domain of the two chains. -/
theorem analyticAt_torusExponent_coupling
    {a : TorusFluct hG S e he R j (hj.trans hnk)} (ha : a ∈ fluctDomain hG 1 (t j)) :
    AnalyticAt ℝ (fun q : E × TorusFluct hG S e he R j (hj.trans hnk) ↦
      torusExponent hr hG S e he R a₀v a₁v j (hj.trans hnk) (g q.1 j)
        (torusOldAction hr hG S e he R a₀v a₁v (g q.1) (β q.1) χ j)
        (W q.1) ((g q.1 j)⁻¹ • q.2)) (p₀, a) := by
  have hrem := h₁.analyticAt_torusRemainder_coupling h₂ hj hgj hgj₀ hW hW₀ ha
  have hold := h₁.analyticAt_torusOldAction_sub_coupling hj hE hg hg₀ hβ hW hW₀ ha
  have hgj' : AnalyticAt ℝ (fun q : E × TorusFluct hG S e he R j (hj.trans hnk) ↦
      g q.1 j) (p₀, a) := hgj.comp_of_eq analyticAt_fst rfl
  refine (hrem.add hold).congr ?_
  filter_upwards [hgj'.continuousAt.eventually_ne hgj₀.ne'] with q hq
  simp only [Pi.add_apply, torusExponent_eq, torusMovedField_inv_smul hq, add_sub_assoc]

/-! ### Integration and the step functional -/

/-- The fluctuation part of the step functional is analytic in the parameter of
the data, couplings and coefficients (Core `eq:step-torus-identity`, [WL] `eq:beta-split`).
The form is analytic along the data and positive definite at the base point. The
physical exponent is jointly analytic up to the boundary of the cut-off domain,
so `analyticAt_log_fluctIntegral_coupling` applies even for the sharp cut-off. -/
theorem analyticAt_torusFluctFunctional_coupling (hχ : IsStepCutoff (χ j) (t j)) :
    AnalyticAt ℝ (fun p ↦ torusFluctFunctional hr hG S e he R a₀v a₁v j (hj.trans hnk)
      (g p j) (χ j) (torusOldAction hr hG S e he R a₀v a₁v (g p) (β p) χ j) (W p)) p₀ := by
  have hX (a : TorusFluct hG S e he R j (hj.trans hnk)) (ha : a ∈ fluctDomain hG 1 (t j)) :=
    h₁.analyticAt_torusExponent_coupling h₂ hj hE hg hg₀ hβ hW hW₀ hgj hgj₀ ha
  exact analyticAt_log_fluctIntegral_coupling hχ hgj hgj₀
    (h₁.analyticAt_torusGaussForm hj hW hW₀) (h₁.posDef_torusGaussForm hj hW₀) hX

/-- The full step functional at level `j + 1` is analytic along the family of data
(Core `thm:small-field-step`(iii)). The remaining summand is the logarithm of the
separate Gaussian normalisation at the background.

This is an analytic tool for the proof of Core `prop:coupling-continuity`, which asserts
continuity over a metric space of systems with continuous `g` and `β_j`
and is proved with `thm:small-field-step`(v) and tools T1, T2.
We work in the finite coordinates
`(g₀,…,gₙ, β₁,…,βₙ)` and then compose with the continuous map from histories. -/
theorem analyticAt_torusLevelFunctional_coupling (hχ : IsStepCutoff (χ j) (t j)) :
    AnalyticAt ℝ (fun p ↦
      torusLevelFunctional hr hG S e he R a₀v a₁v j (hj.trans hnk) (g p) (β p) χ (W p)) p₀ := by
  have hI := h₁.analyticAt_torusFluctFunctional_coupling h₂ hj hE hg hg₀ hβ hW hW₀ hgj hgj₀ hχ
  have hZ := (analyticAt_log (h₁.gaussianNormalisation_pos hj hW₀)).comp_of_eq
    (h₁.analyticAt_gaussianNormalisation hj hW hW₀) rfl
  exact (hZ.add hI).congr (.of_forall fun _ ↦ rfl)

end Step

/-! ### Induction over the levels -/

include h₁ h₂

/-- Joint analyticity of the old action along families of configurations, couplings
and coefficients (Core `def:old-terms`, [WL] `prop:coefficients`(ii)).
The cut-offs are fixed. Only the entries used by the first `j` steps need be analytic,
and the couplings need be positive only at the base point.

The chains `h₁` and `h₂` at constant couplings one and two use the same thresholds and
regular sets. This lets us interpolate the remainder on a common physical domain.
`ZeroCouplingSetting.eventually_isOldActionAnalyticChain_chainRegularData` supplies both
chains because it chooses the threshold bound before the positive coupling sequence.

This is an analytic tool for the proof of Core `prop:coupling-continuity`, which asserts
continuity over a metric space of systems with continuous `g` and `β_j`
and is proved with `thm:small-field-step`(v) and tools T1, T2.
The old action is analytic in the finite
parameter `(g₀,…,gₙ, β₁,…,βₙ)`. We then compose with the continuous map from histories
to this parameter. The earlier coefficients need only be continuous in the history.

At the induction step the new level functional is read at the average of the configuration.
The previous old action is read at the configuration itself, which lies in the preceding
set of the chain. The counterterm is the product of the varying coefficient and the
Wilson action along the same family. -/
theorem analyticAt_torusOldAction_coupling {j : ℕ} (hj : j ≤ n)
    (hχ : ∀ i < j, IsStepCutoff (χ i) (t i)) :
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {g β : E → ℕ → ℝ} {U : E → GField G S.size} {p₀ : E},
      (∀ i < j, AnalyticAt ℝ (fun p ↦ g p i) p₀) → (∀ i < j, 0 < g p₀ i) →
      (∀ i < j, AnalyticAt ℝ (fun p ↦ β p (i + 1)) p₀) →
      GField.AnalyticFamilyAt U p₀ → U p₀ ∈ 𝒰 j →
        AnalyticAt ℝ (fun p ↦ torusOldAction hr hG S e he R a₀v a₁v (g p) (β p) χ j (U p)) p₀ := by
  induction j with
  | zero =>
    intro E _ _ g β U p₀ _ _ _ _ _
    exact analyticAt_const
  | succ j ih =>
    intro E _ _ g β U p₀ hg hg₀ hβ hU hU₀
    have hj' : j ≤ n := Nat.le_of_succ_le hj
    have hχ' (i : ℕ) (hi : i < j) := hχ i (Nat.lt_succ_of_lt hi)
    have hg' (i : ℕ) (hi : i < j) := hg i (Nat.lt_succ_of_lt hi)
    have hg₀' (i : ℕ) (hi : i < j) := hg₀ i (Nat.lt_succ_of_lt hi)
    have hβ' (i : ℕ) (hi : i < j) := hβ i (Nat.lt_succ_of_lt hi)
    have hjj := Nat.lt_succ_self j
    have hF := h₁.analyticAt_torusLevelFunctional_coupling h₂ hj (ih hj' hχ') hg' hg₀' hβ'
      (h₁.analyticFamilyAt_fieldAverage hj hU hU₀) (h₁.fieldAverage_mem hj hU₀)
      (hg j hjj) (hg₀ j hjj) (hχ j hjj)
    have hE := ih hj' hχ' hg' hg₀' hβ' hU (h₁.succ_subset hj hU₀)
    have hA := (hβ j hjj).mul (Config.AnalyticFamilyAt.analyticAt_re_action hU)
    refine ((hE.add hF).sub hA).congr (.of_forall fun p ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    rw [torusOldAction_succ hr hG S e he R a₀v a₁v (g p) (β p) χ (hj.trans hnk)]

end IsOldActionAnalyticChain

end CoreLean.WilsonLoop
