module

public import CoreLean.RemJacQuad
public import CoreLean.WilsonLoop.Core.StepGaugeFixingSmall

/-!
# The setting of the gauge fixing of a step

The functions `G_y` of the points of the proof of `lem:remainder-local` (Balaban Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, "The gauge fixing and the Jacobian") are upstream's
`RetainedUnit.gaugeY` at a setting `σ` of upstream's coordinates
(`DomainSeq.stepGaugeFixingPointTerm`).  This file provides the setting at the background of a
step, with no sign condition on `B₃`, and shows that the functions do not depend on the choice.

## Main statements

* `CoreLean.RetainedUnit.CoordSetting.IsStepAt.stepGaugeFixingPointTerm_eq`: the functions of the
  points are the same at all the settings of the step at a field, of the same radius
  (upstream's `gaugeY_eq_W`).
* `CoreLean.WilsonLoop.DomainSeq.exists_isStepAt_stepBackground`: there is a number `a > 0`,
  depending on `L`, `G` and `r` only, such that in the setting of a step with `L ≤ M_c` and
  `max(B₃, 0) ε₁ ≤ a` there is a setting of the step at the background, of the radius
  `r_0(r_G/(16L))`.
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.isUnitFormSetting_of_max_mul_le`: a setting with
  the coarse bonds `𝖼(𝒪)` and the reference configuration `V^{(n)} = M^n(U_{n+1})` is a setting of
  our coordinates of the unit lattice (`IsStepSetting.isUnitFormSetting` with `max(B₃, 0)` in
  place of `B₃ ≥ 0`, and no `ε₁ ≤ a^v_1`).
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.sum_stepGaugeFixingPointTerm_of_isStepAt`: at such
  a setting the functions of the points sum to the gauge fixing below the radius `r_*`.

## References

* Core, `lem:remainder-local` (the proof), `def:step-setting`, `prop:unit-linearising`(iv),
  `def:unit-form`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup RetainedUnit RetainedGauge SequenceAverages Lattices

/-- **The functions of the points are the same at all the settings of the step at a field**:
upstream's `gaugeY` reads a setting through its bonds, its radius and its reference configuration
only (`gaugeY_eq_W`), and these are the same at two settings of the step at the same field
(`CoordSetting.IsStepAt`).  So `G_y` of `lem:remainder-local` does not depend on the setting
chosen by `DomainSeq.exists_isStepAt_stepBackground`. -/
theorem _root_.CoreLean.RetainedUnit.CoordSetting.IsStepAt.stepGaugeFixingPointTerm_eq [NeZero N]
    {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}
    [NeZero R] {hG : G.LieInput} {n : ℕ} {hn : n + 1 ≤ S.k} {rM : ℝ}
    {U : Config N (SequenceAverages.N0 D.toSeqDom)}
    {σ σ' : CoordSetting G (r0 (hS D.toSeqDom) rM) (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n}
    (hσ : σ.IsStepAt D.toSeqDom U) (hσ' : σ'.IsStepAt D.toSeqDom U) :
    D.stepGaugeFixingPointTerm hG hn σ = D.stepGaugeFixingPointTerm hG hn σ' := by
  have hb : σ.bset = σ'.bset :=
    Finset.ext fun b ↦ (hσ.mem_bset_iff b).trans (hσ'.mem_bset_iff b).symm
  funext g y A
  simp only [DomainSeq.stepGaugeFixingPointTerm, gaugeY_eq_W, hσ.cset_eq hσ', hb,
    hσ.Vref_eq_Vref hσ']

namespace DomainSeq

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
  {hG : G.LieInput} {a₀v a₁v B₃ ε₁ : ℝ} {Mc n : ℕ} {hn : n + 1 ≤ S.k} {V : Data G S}

/-- **A setting of upstream's coordinates at the background of a step is one of ours, for all
`B₃`** (Core, `def:unit-form`, `def:coordinate-setting`, `prop:unit-linearising`(iv)): in the
setting of a step with `L ≤ M_c` and `max(B₃, 0) ε₁ ≤ c₂`, for every transport rule, a setting
`σ` of upstream's coordinates of the radius `r_0(r_G/(16L))` whose coarse bonds are `𝖼(𝒪)` and
whose reference configuration is upstream's `V^{(n)} = M^n(U_{n+1})` (`averaged`) is a setting of
our coordinates of the unit lattice; the settings of the step at the background
(`CoordSetting.IsStepAt`) are such.  The background lies in `𝔘(max(B₃, 0) ε₁)`
(`IsStepSetting.mem_regularFields_max_stepBackgroundField`), so this is
`isUnitFormSetting_of_hasSmallPlaquettes`.  `IsStepSetting.isUnitFormSetting` is the case
`B₃ ≥ 0`, `ε₁ ≤ a^v_1`. -/
theorem IsStepSetting.isUnitFormSetting_of_max_mul_le
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc)
    (hc : max B₃ 0 * ε₁ ≤ regAvgSmallConst G r S.L) (𝔱 : TransportRule G S)
    (hn : n + 1 ≤ S.k)
    (σ : CoordSetting G (r0 (hS D.toSeqDom) (avgHoloRadius r D.toSeqDom.L)) (hS D.toSeqDom)
      D.toSeqDom.mT D.toSeqDom.k n)
    (hcset : ∀ c, c ∈ σ.cset ↔ c ∈ cO D.toSeqDom n)
    (hVref : σ.Vref =
      averaged D.toSeqDom ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast D.size_eq_N0) n) :
    σ.IsUnitFormSetting hn r
      ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast (D.size_eq_N0_oldSeq n))
      ((D.stepCoordinateSets n hn).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn)) :=
  D.isUnitFormSetting_of_hasSmallPlaquettes hr (hset.two_mul_L_le hLMc) hset.max_mul_nonneg hc
    (.of_restrict_mem_regularFields_univ hG hset.max_mul_nonneg
      (hset.mem_regularFields_max_stepBackgroundField hLMc 𝔱) (by omega))
    hn σ hcset hVref

variable (G) in
/-- **The setting of the step at the background** (Core, `prop:unit-linearising`(iv), the step;
`def:step-setting`): there is a number `a > 0`, depending on `L`, `G` and `r` only, such that
`a ≤ c₂` and, in the setting of a step with `L ≤ M_c` and `max(B₃, 0) ε₁ ≤ a`, for every rule,
there is a setting of upstream's coordinates of the radius `r_0(r_G/(16L))` which is the setting
of the step at the background `U_{n+1}` (`CoordSetting.IsStepAt`).  The background lies in
`𝔘(max(B₃, 0) ε₁)` (`IsStepSetting.mem_regularFields_max_stepBackgroundField`), and
`exists_coordSetting_of_mem_regularFields` applies; unlike
`exists_coordSetting_stepBackground_of_le` this asks no sign of `B₃`. -/
theorem exists_isStepAt_stepBackground (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ a > (0 : ℝ), ∀ {S : Scales}, S.L = L → a ≤ regAvgSmallConst G r L ∧
      ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
        {a₀v a₁v B₃ : ℝ} {Mc n : ℕ}, n + 1 ≤ S.k → ∀ {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ → S.L ≤ Mc → max B₃ 0 * ε₁ ≤ a →
        ∀ 𝔱 : TransportRule G S,
        ∃ σ : CoordSetting G (r0 (hS D.toSeqDom) (avgHoloRadius r D.toSeqDom.L)) (hS D.toSeqDom)
            D.toSeqDom.mT D.toSeqDom.k n,
          σ.IsStepAt D.toSeqDom ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast D.size_eq_N0) := by
  obtain ⟨a, ha, h⟩ := exists_coordSetting_of_mem_regularFields hr hG L
  refine ⟨a, ha, fun {S} hSL ↦ ⟨(h hSL).1,
    fun {e he R} _ {D a₀v a₁v B₃ Mc n} hn V ε₁ hset hLMc hα 𝔱 ↦ ?_⟩⟩
  exact (h hSL).2 D hn hset.twentySeven_le_R (hLMc.trans hset.blockSize_le) hset.Ω_eq_empty
    hset.max_mul_nonneg hα _ (hset.mem_regularFields_max_stepBackgroundField hLMc 𝔱)

/-- **The functions of the points of `Γ_{n+1}` sum to the gauge fixing at a setting of the step**
(Core, the proof of `lem:remainder-local`, "The gauge fixing and the Jacobian": `g ‖A‖_∞ < r_*`):
in the setting of a step with `L ≤ M_c`, `ε₁ ≤ a^v_1` and `2 max(B₃, 0) ε₁ ≤ c₂`, at which `V^{(n)}`
is a setting of our coordinates (`IsStepCoordinateSetting`), and for a setting `σ` of the step at
the background for the mean rule, of the radius `r_0(r_G/(16L))` (`exists_isStepAt_stepBackground`),
the identity `Σ_y G_y(A) = 𝐆(Γ_{n+1}, e^{iB'(gA)}V^{(n)})` holds at every real fluctuation with
`0 ≤ g` and `g ‖A‖_∞ ≤ r_*` (`IsStepSetting.sum_stepGaugeFixingPointTerm_of_le_radius`). -/
theorem IsStepSetting.sum_stepGaugeFixingPointTerm_of_isStepAt
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hε₁ : ε₁ ≤ a₁v)
    (hsmall : 2 * (max B₃ 0 * ε₁) ≤ regAvgSmallConst G r S.L)
    (hcs : D.IsStepCoordinateSetting hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V)
    {σ : CoordSetting G (r0 (hS D.toSeqDom) (avgHoloRadius r D.toSeqDom.L)) (hS D.toSeqDom)
      D.toSeqDom.mT D.toSeqDom.k n}
    (hσ : σ.IsStepAt D.toSeqDom
      ((D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V).cast D.size_eq_N0))
    {g : ℝ} (hg : 0 ≤ g) (A : D.StepFluct hG n hn)
    (hA : g * ‖lieForm hG (D.stepCoordinateSets n hn).starBonds A‖ ≤
      stepGaugeFixingRadius N r S.L) :
    ∑ y ∈ (S.cells (n + 1) hn).pointsIn (D.Ω (n + 1)),
        D.stepGaugeFixingPointTerm hG hn σ g y (fun b ↦ LieSpace.toLieC hG (A b)) =
      (D.stepGaugeFixing hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V g A : ℂ) :=
  hset.sum_stepGaugeFixingPointTerm_of_le_radius hLMc hε₁ hsmall hcs
    (hset.isUnitFormSetting_of_max_mul_le hLMc (by linarith [hset.max_mul_nonneg]) _ hn σ
      hσ.mem_cset_iff hσ.Vref_eq) hσ.mem_bset_iff hg A hA

end DomainSeq

end CoreLean.WilsonLoop
