module

public import CoreLean.WilsonLoop.Proof.HistoryFramePayment
public import CoreLean.WilsonLoop.Proof.TrivialTermLowerBound

/-!
# The masses of the labelled terms on a summed run

## Main definitions

* `DensityExpansion.HasLargeFieldMassBound` compares both the large-field terms and the
  term of small fields to a single normalisation.

## Main statements

* `DensityExpansion.HasLargeFieldMassBound.of_sameLabelMasses` transfers both bounds between
  expansions with equal masses at every label, preserving the common normalisation.
* `StepFrame.Run.le_mass_of_noLargeFields` bounds a term of small fields from below at
  the last positive order of a run, given its regular values and the half-coupling test.
* `ParameterConstants.TubeSetting.HistoryRun.IsWL.exists_hasLargeFieldMassBound` combines
  this with the payment of the histories on the same post-operation density.

## Implementation notes

The ball in the lower bound uses the minimiser constant of the frame. The exponent
coefficient is chosen before the history cost, and the coupling cutoff before the tube.
The bounds concern the selected run. Identifying its label masses with those of a
separately constructed history density is a further step.

## References

[WL] `prop:large-field-weight`, `eq:term-majorant`, `eq:history-payment`,
`eq:trivial-term-lower`, `app:constants`. Core `lem:numbers-form`, `eq:theorem-two`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace CoreLean.WilsonLoop

variable {N : ℕ}

/-! ### The bounds of the masses -/

namespace DensityExpansion

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ}

/-- **The bounds of the masses of the labelled terms of a density** ([WL], the proof of
`prop:large-field-weight`), with the coefficient `B_h` of the history volumes, the exponent `A` of
the two comparisons, the credit `ι + μ D_n(X) 1_big(X)` of a component `X`
(`CubeSystem.componentCredit`), the radius `r` of the ball of configurations and a common
normalisation `s > 0` (in [WL], `e^{-E^{ℓ₀}}` of the summed density). -/
structure HasLargeFieldMassBound (ϱ : DensityExpansion C G n) (hn : n ≤ C.k)
    (Bh A ι μ r : ℝ) (s : ℝ≥0) : Prop where
  /-- The normalisation is positive. -/
  ne_zero : s ≠ 0
  /-- **The sum over the histories** with the region `U ≠ ∅` of large fields ([WL]
  `eq:term-majorant`, `eq:history-payment`):
  `∑_{Z_n(ℓ) = U} Z_ℓ ∏_{X ∈ Z(ℓ)} e^{B_h P(X)} ≤ s e^A ∏_X e^{-(ι + μ D_n(X) 1_big(X))}`, the last
  product over the components of `U`. -/
  tsum_le : ∀ U : Finset (C.r n hn).Idx, U.Nonempty →
    ∑' ℓ : {ℓ : ϱ.labels // ℓ.1.Z n = (C.r n hn).unionSites U},
        ϱ.labelledTerms.mass ℓ.1 * ENNReal.ofReal (∏ X : ℓ.1.1.largeComponents,
          Real.exp (Bh * ℓ.1.1.historyVolume ((C.pi n ℓ.1.1.ord_le).unionSites X.1))) ≤
      s * ENNReal.ofReal (Real.exp A *
        ∏ X ∈ Cubes.touchComponents U, Real.exp (-C.componentCredit hn ι μ X))
  /-- **The mass of `ℓ₀` from below** ([WL] `eq:trivial-term-action` and the first inequality of
  `eq:trivial-term-lower`, before the Haar volume is inserted): `Z_{ℓ₀}` is at least `s e^{-A}`
  times the Haar volume of the ball of the configurations `V` with `‖V(b) - 1‖ < r` on every
  bond. -/
  le_mass_trivialTerm : s * ENNReal.ofReal (Real.exp (-A)) *
      haarField G (C.cellNum n) {V | ∀ ν x, V ν x ∈ gaugeBall G r} ≤
    ϱ.labelledTerms.mass (ϱ.trivialTerm hn)

/-- Transfer both bounds of [WL] `prop:large-field-weight` with the same normalisation `s`.
Equality of the label masses is assumed here. The weight in the upper bound depends only on the
label, and the lower bound uses just the mass at `Label.top`. -/
theorem HasLargeFieldMassBound.of_sameLabelMasses
    {ϱ ϱ' : DensityExpansion C G n} {hn : n ≤ C.k} {Bh A ι μ r : ℝ} {s : ℝ≥0}
    (h : ϱ'.HasLargeFieldMassBound hn Bh A ι μ r s) (hm : ϱ.SameLabelMasses ϱ') :
    ϱ.HasLargeFieldMassBound hn Bh A ι μ r s where
  ne_zero := h.ne_zero
  tsum_le U hU := by
    let p := fun ℓ : Label C n ↦ ℓ.Z n = (C.r n hn).unionSites U
    let w := fun ℓ : Label C n ↦ ENNReal.ofReal (∏ X : ℓ.largeComponents,
      Real.exp (Bh * ℓ.historyVolume ((C.pi n ℓ.ord_le).unionSites X.1)))
    have hu := h.tsum_le U hU
    rw [tsum_mass_labelledTerms_mul p w, tsum_mass_mul_eq_tsum_labelMass _ p w] at hu ⊢
    simpa only [hm _] using hu
  le_mass_trivialTerm := by
    simpa only [mass_labelledTerms_eq_labelMass, coe_trivialTerm, hm _] using h.le_mass_trivialTerm

/-- **The bounds of the masses from the majorants of the terms** ([WL], the proof of
`prop:large-field-weight`): the majorants and the payment of the histories
(`HasHistoryMajorants`), with a normalisation `s ≠ 0` with which the mass of `ℓ₀` is bounded from
below, give the bounds. -/
theorem HasLargeFieldMassBound.of_hasHistoryMajorants {ϱ : DensityExpansion C G n}
    {hn : n ≤ C.k} {Bh A ι μ r : ℝ} {s : ℝ≥0} {V : ϱ.Index → Finset (C.r n hn).Idx → ℝ≥0∞}
    (h : ϱ.HasHistoryMajorants hn Bh A ι μ s V) (hs : s ≠ 0)
    (hlow : s * ENNReal.ofReal (Real.exp (-A)) *
        haarField G (C.cellNum n) {V | ∀ ν x, V ν x ∈ gaugeBall G r} ≤
      ϱ.labelledTerms.mass (ϱ.trivialTerm hn)) :
    ϱ.HasLargeFieldMassBound hn Bh A ι μ r s where
  ne_zero := hs
  tsum_le := h.tsum_le
  le_mass_trivialTerm := hlow

end DensityExpansion

variable [NeZero N]

/-- The first inequality of [WL] `eq:trivial-term-lower` on a run of positive order.
The half-coupling test is assumed here (expected from [WL] `lem:tube-couplings`), as are
the two regular bounds (expected from Core `eq:theorem-two`). The last step supplies the
minimiser setting and the smallness of the data. The label suffices for this estimate,
irrespective of the history marks. -/
theorem StepFrame.Run.le_mass_of_noLargeFields {G : GaugeGroup N} [CompactSpace G.carrier]
    {C : CubeSystem} {Φ : StepFrame C G} {op : ℕ → ROperationParams} {hL : 28 ≤ C.L}
    {s₀ : LumpedNumbers} {K : StepConsts G} {n : ℕ} {hn : n ≤ C.k}
    (𝓡 : Φ.Run op hL s₀ K n hn) (hn₀ : 1 ≤ n) (i : 𝓡.last.density.Index)
    (h : (𝓡.last.density.term i).label.NoLargeFields) {g : ℝ} (hg : 0 < g)
    (hc : 𝓡.last.density.couplings.coupling n = g) (hε : ENNReal.ofReal (g / 2) ≤ Φ.c.ε n)
    {E b B : ℝ} (hE : 0 ≤ E) (hb : 0 < b)
    (hv : (𝓡.last.density.term i).HasRegularValues Φ.c 𝓡.last.density.couplings E b)
    (hr : (𝓡.last.density.term i).HasRemainingRegularBound Φ.c 𝓡.last.density.couplings B) :
    (𝓡.last.density.term i).expNegConst *
        ENNReal.ofReal (Real.exp (-((E * (1 - (C.L : ℝ) ^ (-b))⁻¹ + B + 3 / 4) *
          (C.cellNum n : ℝ) ^ 4))) *
        haarField G (C.cellNum n)
          {V | ∀ μ y, V μ y ∈ gaugeBall G (1 / (10 * Φ.c.minimiser.B₃) * g)} ≤
      (𝓡.last.density.term i).mass := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn₀)
  -- Follow the term back through the last operation to the step that made it.
  have hj := Nat.lt_succ_self j
  obtain ⟨d, -⟩ := (𝓡.isStepOf j hj).isStepTermOf ((𝓡.isOperationOf j hj).part i).1
  have hnum := d.T.hyp.numbers
  have ha : g / (2 * Φ.c.minimiser.B₃) ≤ Φ.c.a₁v := by
    calc
      _ ≤ g / 2 := div_le_div_of_nonneg_left hg.le (by norm_num)
        (le_mul_of_one_le_right zero_le_two Φ.c.minimiser.one_le_B₃)
      _ ≤ (Φ.c.historyTests.ε (j + 1)).toReal :=
        (ENNReal.ofReal_le_iff_le_toReal hnum.ε_succ_ne_top).mp hε
      _ ≤ 2 * ((1 + Φ.c.historyTests.κs) * (Φ.c.historyTests.ε (j + 1)).toReal) := by
        rw [← mul_assoc]
        exact le_mul_of_one_le_left ENNReal.toReal_nonneg
          (one_le_mul_of_one_le_of_one_le one_le_two (le_add_of_nonneg_right hnum.κs_pos.le))
      _ ≤ Φ.δd (j + 1) := d.𝒲.data_new j hn
      _ ≤ _ := (d.𝒲.data_le (j + 1) hn).2
  have hs := (𝓡.after_isConstructed (j + 1) le_rfl).isStepDensity
  have ht := hs.isDensity.term i
  rw [← ENNReal.ofReal_coe_nnreal, CoreTerm.coe_expNegConst]
  exact ht.le_mass_of_noLargeFields h (ht.isPositive hs.isDensity.real)
    (.of_forall fun y _ ↦ by rw [hs.weight_one i, Pi.one_apply]) hn₀ d.𝒲.setting hnum.κs_pos
    ((by norm_num : 7 ≤ 50).trans hnum.fifty_le_R) hg hc ha hε hE hb hv hr

namespace ParameterConstants.TubeSetting.HistoryRun.IsWL

/-- **Both mass bounds on a summed run** ([WL] `prop:large-field-weight`). The run on the
history is assumed here (expected from `thm:densities`), as are the frame bounds at the
trivial pair (`eq:constant-difference`), the numbers form (Core `lem:numbers-form`),
the summed system (Core `prop:summed-factors`) and the pointwise bounds on the terms
with large fields (`eq:term-majorant`). On the same density we assume the term of the
trivial index with top label (Core `lem:numbers-form`), the half-coupling test
(`lem:tube-couplings`) and its regular estimates (Core `eq:theorem-two`).

The comparison uses that term's own constant on both sides. The box credit in the
conclusion drops the factor `CS ≥ 1` of `eq:history-payment`. The coefficient `Cf` is
uniform in the cost `Bh`, while the cutoff may depend on it ([WL] `app:constants`). -/
theorem exists_hasLargeFieldMassBound (G : GaugeGroup N) [CompactSpace G.carrier]
    (L : ℕ) (E B Cu Er b Br : ℝ) (hEr : 0 ≤ Er) (hb : 0 < b) :
    ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ (m : ℕ) (Bh : ℝ), 0 ≤ Bh →
      ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (PC : ParameterConstants L), PC.m = m → PC.γ ≤ γ₀ →
        ∀ (S : PC.TubeSetting) (x : ℕ → ℝ) (R : S.HistoryRun G)
          (K : DensityConstructionConstants) (O : ROperationConstants),
          R.IsWL x K O → S.tube.IsHistory S.K S.k x → 1 ≤ S.k →
          ENNReal.ofReal ((S.parameterSystem x).coupling S.k / 2) ≤ R.Φ.c.ε S.k →
          ∀ (heM₁ : R.Φ.c.minimiser.eM₁ ≤ S.cubeSystem.mT + S.cubeSystem.k)
            (E₁ β' cstar CS : ℝ), 1 ≤ CS →
            R.Φ.HasTrivialPairData S.k le_rfl E B →
            R.run.last.density.HasNumbersForm R.Φ.c R.Φ.s.g R.op R.K.𝔫.F.γr →
            R.Φ.IsSummedSystem R.op R.hL R.s₀ R.K heM₁ E₁ β' (PC.wlCreditData cstar CS) →
            (∀ i : R.run.last.density.Index, (R.run.last.density.term i).label.Z S.k ≠ ∅ →
              R.Φ.HasPointwiseMajorant R.op heM₁ E₁ β' (Cu * (S.cubeSystem.cellNum S.k : ℝ) ^ 4)
                (R.run.last.density.term i) (R.run.last.form i)) →
            (∃ i₀, R.run.last.index i₀ = (fun _ ↦ Density.HistoryMark.trivial) ∧
              (R.run.last.density.term i₀).label = Label.top S.cubeSystem S.k le_rfl ∧
              (R.run.last.density.term i₀).HasRegularValues R.Φ.c R.run.last.density.couplings
                Er b ∧
              (R.run.last.density.term i₀).HasRemainingRegularBound R.Φ.c
                R.run.last.density.couplings Br) →
            ∃ i₀, (R.density S.k le_rfl).index i₀ = (fun _ ↦ Density.HistoryMark.trivial) ∧
              ((R.density S.k le_rfl).density.term i₀).label = Label.top S.cubeSystem S.k le_rfl ∧
              (R.density S.k le_rfl).density.toDensityExpansion.HasLargeFieldMassBound le_rfl Bh
                (Cf * (S.cubeSystem.cellNum S.k : ℝ) ^ 4)
                (cstar / 4 * Real.log (S.ref S.k ^ (-2 : ℤ)) ^ (2 * PC.p₁ - 14 * PC.r))
                (2 * 52 ^ 4 * Real.log (S.ref S.k ^ (-2 : ℤ)) ^ (4 * PC.r + 1))
                (1 / (10 * R.Φ.c.minimiser.B₃) * (S.parameterSystem x).coupling S.k)
                ((R.density S.k le_rfl).density.term i₀).expNegConst := by
  let Cl := Er * (1 - (L : ℝ) ^ (-b))⁻¹ + Br + 3 / 4
  let Cf := max 0 (max Cu Cl)
  have hu : Cu ≤ Cf := (le_max_left _ _).trans (le_max_right _ _)
  have hl : Cl ≤ Cf := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Cf, le_max_left _ _, fun m Bh hBh ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, hpay⟩ := exists_forall_exists_hasHistoryMajorants G E B L m hBh
  refine ⟨γ₀, hγ₀, ?_⟩
  rintro PC hm hγ S x R K O hR hx hk hε heM₁ E₁ β' cstar CS hCS hdata hform hΦ hpoint
    ⟨i₀, hi₀, htop, hv, hr⟩
  obtain ⟨V, hV⟩ := hpay PC hm hγ S x R K O hR hx heM₁ E₁ β' cstar CS Cu i₀ hCS
    hdata htop hform hΦ hpoint
  have hlow := R.run.le_mass_of_noLargeFields hk i₀ (Label.noLargeFields_iff_eq_top.mpr htop)
    (hx.coupling_pos (j := S.k) le_rfl) (hR.coupling_eq S.k le_rfl S.k le_rfl) hε hEr hb hv hr
  have hN : (0 : ℝ) ≤ (S.cubeSystem.cellNum S.k : ℝ) ^ 4 := by positivity
  refine ⟨i₀, hi₀, htop, .of_hasHistoryMajorants (hV.mono (mul_le_mul_of_nonneg_right hu hN))
    (CoreTerm.expNegConst_ne_zero _) ?_⟩
  refine le_trans ?_ (hlow.trans (DensityExpansion.mass_le_mass_trivialTerm
    (ϱ := R.run.last.density.toDensityExpansion) (i := i₀) htop))
  have hexp := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hl hN))
  exact mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hexp)) le_rfl

end ParameterConstants.TubeSetting.HistoryRun.IsWL

end CoreLean.WilsonLoop
