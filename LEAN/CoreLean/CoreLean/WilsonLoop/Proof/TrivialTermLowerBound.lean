module

public import CoreLean.WilsonLoop.Core.FieldBallVolume
public import CoreLean.WilsonLoop.Core.GaugeFixingAnalytic
public import CoreLean.WilsonLoop.Core.HistoryBackgroundLayers
public import CoreLean.WilsonLoop.Core.LabelValue
public import CoreLean.WilsonLoop.Core.MinimalOrbitRegular
public import CoreLean.WilsonLoop.Core.PlaquetteTestAction
public import CoreLean.WilsonLoop.Core.StepFactorsTreated
public import CoreLean.WilsonLoop.Core.TermLayerPlaquettes
public import CoreLean.WilsonLoop.Core.TrivialLabelMeasure
public import CoreLean.WilsonLoop.Core.TrivialStepContinuity
public import CoreLean.WilsonLoop.Core.WilsonTail
public import CoreLean.WilsonLoop.Proof.TrivialRegularSum

/-!
# The small-field term on a ball of block fields — [WL] `eq:trivial-term-lower`

## Main statements

* `blockData_plaqDev_le_of_mem_gaugeBall` bounds the plaquettes of the block field.
* `HistoryTests.regionTest_eq_one_of_forall_test_le` and
  `HistoryTests.labelTest_eq_one_of_forall_test_le`: a test function is one when the tests of all
  its cubes pass.
* `CoreTerm.trivialTerm_tests_eq_one_of_mem_gaugeBall` and
  `CoreTerm.IsDensityTerm.action_minimiser_le_of_mem_gaugeBall` give the test and action bounds.
* `CoreTerm.HasRemainingRegularBound` controls the second family (`TermAction.secondRegularPart`)
  and the uncollected sums.
* `CoreTerm.IsDensityTerm.le_mass_of_noLargeFields` integrates the bound for an arbitrary term
  without large fields.

## Implementation notes

The cube estimate uses the straight extension through Core `def:cube-minimiser` and
`HistoryTests.MinimiserSetting.test_le_of_plaqSmallOn`. Unitarity gives the sharper
four-bond estimate and the action is exactly half the squared normalised Hilbert–Schmidt
deviation per plaquette. Thus the radius and action bounds need no norm conversion factor.
The volume estimate with the single Haar constant of [WL] `eq:final-scale-constant` is used
downstream in `Proof/LargeFieldLimit`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace CoreLean.WilsonLoop

variable {N n : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {g B : ℝ}

/-- The block data on the ball of [WL] `eq:trivial-term-lower`. The four unitary
factors give `4r` directly, improving the estimate from `eq:product-deviation`. -/
theorem blockData_plaqDev_le_of_mem_gaugeBall {m : ℕ} [NeZero m] {V : GField G m}
    (hB : 0 < B) (hg : 0 ≤ g) (hV : ∀ μ y, V μ y ∈ gaugeBall G (1 / (10 * B) * g))
    (p : Site m × Fin 4 × Fin 4) : (plaqDev V p : ℝ) ≤ g / (2 * B) := by
  have h := GField.plaqDev_le_add_of_norm_sub_le (V := 1) (V' := V)
    (fun μ y ↦ (mem_gaugeBall.mp (hV μ y)).le) p
  rw [plaqDev_one, NNReal.coe_zero, zero_add] at h
  refine h.trans ?_
  field_simp
  linarith

/-- The plaquette count of [WL] `eq:trivial-term-action` with any weight bounded
in absolute value by one. Here `g / 2` bounds the scaled plaquette deviations. -/
theorem Label.NoLargeFields.norm_weightedAction_le_of_abs_le {ℓ : Label C n}
    {V : GField G C.size} (h : ℓ.NoLargeFields)
    (hp : ℓ.LayerPlaquettesLE V (fun _ ↦ g / 2)) {ψ : Site C.size → ℝ}
    (hψ : ∀ x, |ψ x| ≤ 1) :
    ‖weightedAction ψ V.toConfig‖ ≤ 3 / 4 * g ^ 2 * (C.cellNum n : ℝ) ^ 4 := by
  have hL : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hs := C.L_pow_mul_cellNum (ℓ.ord_le.trans (Nat.le_add_left C.k C.mT))
  refine (norm_plaquetteAction_le_of_plaqDev_le (fun p ↦ ψ p.1) V univ
    (fun _ ↦ g / 2 / ((C.L : ℝ) ^ n) ^ 2) zero_le_one ?_).trans_eq ?_
  · intro p hμν _
    refine ⟨mem_univ _, hψ _, (le_div_iff₀' (by positivity)).2 ?_⟩
    exact hp.plaqDev_le_of_noLargeFields h p.1 hμν.ne
  · rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      ← hs, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow]
    field_simp
    ring

/-- Fine plaquettes of size `(g/2) L^{-2n}` cost at most `¾` per site of the last
layer after multiplication by `g⁻²` ([WL] `eq:trivial-term-action`). -/
theorem Label.NoLargeFields.norm_weightedAction_le {ℓ : Label C n} {V : GField G C.size}
    (h : ℓ.NoLargeFields) (hg : 0 < g) (hp : ℓ.LayerPlaquettesLE V (fun _ ↦ g / 2)) :
    ‖weightedAction (fun _ ↦ (g ^ 2)⁻¹) V.toConfig‖ ≤ 3 / 4 * (C.cellNum n : ℝ) ^ 4 := by
  have hA := h.norm_weightedAction_le_of_abs_le hp (ψ := 1) (by simp)
  rw [show (fun _ : Site C.size ↦ (g ^ 2)⁻¹) = (g ^ 2)⁻¹ • (1 : Site C.size → ℝ)
    from funext fun _ ↦ (mul_one _).symm, weightedAction_smul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left hA (by positivity)).trans_eq (by field_simp)

namespace HistoryTests

variable [CompactSpace G.carrier] (H : HistoryTests C G)

omit [NeZero N] in
/-- **`χ_j(X) = 1` when the tests of its cubes pass** (Core `eq:density`, `def:soft-test`): for
`κ_s > 0`, `χ̄(f_□/ε_j) = 1` once `f_□ ≤ ε_j` at every cube of `𝗌_j` in `X`; at `j = 0` there is
no test. -/
theorem regionTest_eq_one_of_forall_test_le {j : ℕ} {hj : j ≤ C.k} {X : Finset (Site C.size)}
    {V : GField G (C.cellNum j)} (hκ : 0 < H.κs)
    (h : ∀ b ∈ (C.s j hj).inner X, H.cubeTest.test j hj b V ≤ H.ε j) :
    H.regionTest j hj X V = 1 := by
  rcases eq_or_ne j 0 with rfl | hj0
  · exact H.regionTest_zero hj X V
  rw [H.regionTest_of_ne_zero hj0, CubeTestParams.testProduct_eq_softProduct]
  exact softProduct_eq_one hκ h

omit [NeZero N] in
/-- **`χ_n(Ω_n) = 1` when the tests of its cubes pass** (`regionTest_eq_one_of_forall_test_le`
for the test region of a label). -/
theorem labelTest_eq_one_of_forall_test_le {n : ℕ} (ℓ : Label C n) {V : GField G (C.cellNum n)}
    (hκ : 0 < H.κs)
    (h : ∀ b ∈ (C.s n ℓ.ord_le).inner ℓ.densityTestRegion, H.cubeTest.test n ℓ.ord_le b V ≤ H.ε n) :
    H.labelTest ℓ V = 1 :=
  H.regionTest_eq_one_of_forall_test_le hκ h

end HistoryTests

namespace CoreTerm

variable [CompactSpace G.carrier] {t : CoreTerm C G n} {c : DensityConstants C G}
  {D : DensityCouplings N C} {S : DensitySpaces N C} {x : t.Field}

/-- Every test passes on the ball of [WL] `eq:trivial-term-lower`. This works for any
test region, by Core `thm:minimiser`(i) on the minimal sequences of its cubes. -/
theorem trivialTerm_tests_eq_one_of_mem_gaugeBall
    (hS : c.historyTests.MinimiserSetting c.minimiser c.hr c.hG c.eMc)
    (hκ : 0 < c.κs) (hR : 7 ≤ C.R n) (hg : 0 ≤ g)
    (ha : g / (2 * c.minimiser.B₃) ≤ c.a₁v) (hε : ENNReal.ofReal (g / 2) ≤ c.ε n)
    (hV : ∀ μ y, t.toBlock x μ y ∈ gaugeBall G (1 / (10 * c.minimiser.B₃) * g)) :
    t.testFunction c x = 1 := by
  have hB := c.minimiser.B₃_pos
  have htest (b : (C.s n t.label.ord_le).Idx) :
      c.historyTests.cubeTest.test n t.label.ord_le b (t.toBlock x) ≤ c.ε n := by
    have hp : C.PlaqSmallOn n t.label.ord_le (cubeSupport C n t.label.ord_le b 4)
        (g / (2 * c.minimiser.B₃)) (t.toBlock x) :=
      fun p _ ↦ blockData_plaqDev_le_of_mem_gaugeBall hB hg hV p
    refine (hS.test_le_of_plaqSmallOn (by positivity) ha hR hp).trans ?_
    rwa [show c.minimiser.B₃ * (g / (2 * c.minimiser.B₃)) = g / 2 by field_simp]
  rw [testFunction]
  exact c.historyTests.labelTest_eq_one_of_forall_test_le _ hκ fun b _ ↦ htest b

/-- The remaining estimate in [WL] `eq:trivial-term-lower` after the first family.
This is the bound for the second family with its counterterm (`TermAction.secondRegularPart`) and
the uncollected terms (`TermAction.rPart`), summed over the scales (Core `eq:theorem-two`, last two
clauses). -/
def HasRemainingRegularBound (t : CoreTerm C G n) (c : DensityConstants C G)
    (D : DensityCouplings N C) (B : ℝ) : Prop :=
  ∀ x ∈ t.history, t.testFunction c x ≠ 0 →
    ‖t.action.secondRegularPart D t.label (C.spacing 0) c.hG (t.backgroundConfig x) +
      t.action.rPart t.label (C.spacing 0) c.hG (t.backgroundConfig x)‖ ≤
        B * (C.cellNum n : ℝ) ^ 4

namespace IsDensityTerm

/-- The action of the actual representative of the minimal orbit obeys
[WL] `eq:trivial-term-action`. Only the last layer reads data, and on it the data
are exactly the block field (Core `def:density`(iv)). -/
theorem action_minimiser_le_of_mem_gaugeBall (ht : t.IsDensityTerm c D S)
    (h : t.label.NoLargeFields) (hn : 1 ≤ n)
    (hS : c.historyTests.MinimiserSetting c.minimiser c.hr c.hG c.eMc)
    (hg : 0 < g) (ha : g / (2 * c.minimiser.B₃) ≤ c.a₁v)
    (hV : ∀ μ y, t.toBlock x μ y ∈ gaugeBall G (1 / (10 * c.minimiser.B₃) * g))
    (hx : x ∈ t.history) (hχ : t.testFunction c x ≠ 0) :
    ‖weightedAction (fun _ ↦ (g ^ 2)⁻¹) (t.backgroundConfig x)‖ ≤
      3 / 4 * (C.cellNum n : ℝ) ^ 4 := by
  have hB := c.minimiser.B₃_pos
  have hd : t.data x n = t.toBlock x := by
    have hi := t.haarBonds_subset_innerBonds
    rw [DensityTerm.haarBonds_of_noLargeFields h] at hi
    exact funext fun μ ↦ funext fun y ↦ ht.data_eq_toBlock x (μ, y) (hi (mem_univ _))
  have hreg : IsRegularData c.hr t.label.toDomainSeq t.label.supportPlus (t.data x)
      (g / (2 * c.minimiser.B₃)) := by
    rw [Label.noLargeFields_iff_eq_top.mp h]
    apply Label.isRegularData_top_of_plaqSmallOn
    rw [hd]
    exact fun p _ ↦ blockData_plaqDev_le_of_mem_gaugeBall hB hg.le hV p
  have hU := (hS.minimiserHyp_supportPlus t.label).minimalOrbit.mem_regularFields_of_isMinimal
    (by positivity) ha hreg (ht.background_isMinimal hn x hx hχ)
  rw [show c.minimiser.B₃ * (g / (2 * c.minimiser.B₃)) = g / 2 by field_simp] at hU
  rw [backgroundConfig_eq, backgroundField_eq]
  exact h.norm_weightedAction_le hg
    (Label.layerPlaquettesLE_extend_of_mem_regularFields (by positivity) hU _)

/-- Without large fields every cutoff is one and both the boundary and relic sums
are empty. Keep the constant explicit for the common normalisation in [WL]
`prop:large-field-weight` (Core `eq:density`). -/
theorem exponent_eq_of_noLargeFields (ht : t.IsDensityTerm c D S) (h : t.label.NoLargeFields)
    (x : t.Field) :
    t.exponent c D x =
      -weightedAction (fun _ ↦ (D.coupling n ^ 2)⁻¹) (t.backgroundConfig x) +
        (t.action.regularPart D t.label (C.spacing 0) c.hG (t.backgroundConfig x) +
          t.action.rPart t.label (C.spacing 0) c.hG (t.backgroundConfig x)) - t.action.const := by
  have hg : invCouplingSq D.coupling t.action.cutoff n = fun _ ↦ (D.coupling n ^ 2)⁻¹ := by
    refine funext fun z ↦ invCouplingSq_of_forall_eq_one _ _ _ fun j hj ↦ ?_
    have hjn : j + 1 ≤ n := mem_range.mp hj
    exact (ht.cutoff _ (hjn.trans t.label.ord_le) (Nat.succ_pos _) hjn).eq_one z
      (by rw [h.innerΛ_eq_univ hjn]; exact mem_univ _)
  have hb : t.action.boundaryPart t.label (C.spacing 0) c.hG (t.backgroundConfig x)
      (t.fluct x) (t.pending x) (t.boundaryField x) = 0 :=
    sum_eq_zero fun j _ ↦ by rw [h.boundaryDomains_eq_empty j, sum_empty]
  have hr : t.action.relicPart t.label (C.spacing 0) c.hG (t.backgroundConfig x)
      (t.fluct x) (t.pending x) (t.boundaryField x) = 0 := by
    have : IsEmpty {r // r ∈ t.label.relics} := by
      rw [h.relics_eq_empty]
      infer_instance
    exact sum_of_isEmpty _
  rw [exponent, TermAction.eval, hg, hb, hr, add_zero, add_zero, add_assoc]

/-- Integrate over the inverse image of a measurable set of block fields, using the
Haar law of a term without large fields (Core `def:density`(iv)). The history and weight
conditions are only needed almost everywhere ([WL] `eq:trivial-term-lower`). -/
theorem le_mass_of_exponent_ge (ht : t.IsDensityTerm c D S) (h : t.label.NoLargeFields)
    (hp : t.IsPositive) {s : Set (GField G (C.cellNum n))} (hs : MeasurableSet s)
    (hw : ∀ᵐ x ∂t.measure, t.toBlock x ∈ s → t.weight x = 1)
    (hχ : ∀ x, t.toBlock x ∈ s → t.testFunction c x = 1)
    {A : ℝ} (he : ∀ x ∈ t.history, t.toBlock x ∈ s → A ≤ (t.exponent c D x).re) :
    ENNReal.ofReal (Real.exp A) * haarField G (C.cellNum n) s ≤ t.mass := by
  obtain ⟨f⟩ := ht.componentForm
  have hm := f.measurePreserving_toBlock h
  rw [← hm.measure_preimage hs.nullMeasurableSet, ← setLIntegral_const]
  refine (setLIntegral_mono_ae' (t.measurable_toBlock hs) ?_).trans
    (setLIntegral_le_lintegral _ _)
  filter_upwards [ht.ae_history, hw] with x hx hwx hxs
  have hw1 := hwx hxs
  have hχ1 := hχ x hxs
  have hx' := hx (hw1 ▸ one_ne_zero) (hχ1 ▸ one_ne_zero)
  have heq := congrArg norm (hp.coe_posPart x)
  rw [Complex.norm_of_nonneg (NNReal.coe_nonneg _), ht.integrand_eq_of_mem hx',
    coreIntegrand, hχ1, hw1, NNReal.coe_one, one_mul, Complex.ofReal_one, one_mul,
    Complex.norm_exp] at heq
  rw [← ENNReal.ofReal_coe_nnreal, heq]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (he x hx' hxs))

/-- **The first inequality of [WL] `eq:trivial-term-lower`**, before estimating the
Haar volume. For any term without large fields use its actual constant `E`, its
coupling `g` and the bounds on the two regular sums. The product of the component
weights is required to be one only where the tests pass. -/
theorem le_mass_of_noLargeFields (ht : t.IsDensityTerm c D S) (h : t.label.NoLargeFields)
    (hp : t.IsPositive) (hw : ∀ᵐ x ∂t.measure, t.testFunction c x = 1 → t.weight x = 1)
    (hn : 1 ≤ n) (hS : c.historyTests.MinimiserSetting c.minimiser c.hr c.hG c.eMc)
    (hκ : 0 < c.κs) (hR : 7 ≤ C.R n) (hg : 0 < g) (hc : D.coupling n = g)
    (ha : g / (2 * c.minimiser.B₃) ≤ c.a₁v) (hε : ENNReal.ofReal (g / 2) ≤ c.ε n)
    {E β : ℝ} (hE : 0 ≤ E) (hβ : 0 < β) (hv : t.HasRegularValues c D E β)
    (hr : t.HasRemainingRegularBound c D B) :
    ENNReal.ofReal (Real.exp (-t.action.const)) *
        ENNReal.ofReal (Real.exp (-((E * (1 - (C.L : ℝ) ^ (-β))⁻¹ + B + 3 / 4) *
          (C.cellNum n : ℝ) ^ 4))) *
        haarField G (C.cellNum n)
          {V | ∀ μ y, V μ y ∈ gaugeBall G (1 / (10 * c.minimiser.B₃) * g)} ≤ t.mass := by
  have htest := fun (x : t.Field) ↦
    trivialTerm_tests_eq_one_of_mem_gaugeBall (x := x) hS hκ hR hg.le ha hε
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ht.le_mass_of_exponent_ge h hp ?_ (hw.mono fun x hx hV ↦ hx (htest x hV))
    htest ?_
  · rw [setOf_forall_mem_gaugeBall_eq_pi]
    exact MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_gaugeBall G _
  intro x hx hV
  have hχ : t.testFunction c x ≠ 0 := (htest x hV).trans_ne one_ne_zero
  have hA := ht.action_minimiser_le_of_mem_gaugeBall h hn hS hg ha hV hx hχ
  have he := TermAction.regularSum_ge_of_hasRegularValues (hv x hx hχ) h ht.cutoff
    hE hβ (hr x hx hχ)
  rw [ht.exponent_eq_of_noLargeFields h, hc, Complex.sub_re, Complex.add_re, Complex.neg_re,
    Complex.ofReal_re, add_mul]
  linarith only [he, (Complex.re_le_norm _).trans hA]

end IsDensityTerm

end CoreTerm

end CoreLean.WilsonLoop
