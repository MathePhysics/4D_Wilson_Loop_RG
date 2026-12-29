module

public import CoreLean.WilsonLoop.Core.ChainRegularLevel
public import CoreLean.WilsonLoop.Core.FluctuationJacobianAnalytic
public import CoreLean.WilsonLoop.Core.GaugeFixingAnalytic
public import CoreLean.WilsonLoop.Core.LieFormAnalytic
public import CoreLean.WilsonLoop.Core.StepFluctIntegrable
public import CoreLean.WilsonLoop.Core.TorusBackgroundAnalytic
public import CoreLean.WilsonLoop.Core.ZeroCouplingAnalytic
public import CoreLean.WilsonLoop.ForMathlib.Probability.GaussianFormAnalytic
public import CoreLean.WilsonLoop.Lattice.ActionAnalytic

/-!
# The remainder of the fluctuation is jointly analytic in the data and the fluctuation

The remainder of the fluctuation of a step (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`eq:fluctuation-weight`, `def:fluctuation-remainder`),

`𝐏^{(n)}(g; A) = -g⁻² [A(U_n(A)) - A(U_{n+1}) + 𝐆(Γ_{n+1}, e^{iB'}V^{(n)})] + log(𝒥(gA)/𝒥(0))
  + ½ ⟨A, Γ A⟩`

(`torusRemainder`), read at the data `e^{iB}` on a torus of the chain, is a jointly analytic
function of `(B, A)` at the points `(0, A)` of the support `g ‖A(b)‖ ≤ t` of the cut-off.  This
file proves it from its analytic inputs:

* the Wilson action is real analytic along analytic families of configurations
  (`Config.AnalyticFamilyAt.analyticAt_action`, `Lattice/ActionAnalytic.lean`), so
  `A(U_{n+1}(e^{iB}))` is analytic in `B`, the minimiser being analytic
  (`analyticAt_levelMinimiser`, Core `thm:background-field`(iii) at the trivial base), and
  `A(U_n(A))` is analytic in `(B, A)`, the moved minimiser `U_n(A)` being an analytic family;
* the term `½ ⟨A, Γ A⟩` is jointly analytic, `Γ` being analytic in `B`
  (`analyticAt_stepGaussForm`, `QuadraticForm.analyticAt_uncurry_of_forall`);
* the moved minimiser, the gauge-fixing function and the Jacobian ratio are analytic, read along
  the moved field `e^{iB'(gA)} V^{(n)}`, an analytic family at `(0, A)` whose value there is a
  small move of `1`.

## Main statements

* `ZeroCouplingSetting.analyticAt_stepGaussForm`: the form `Γ` of the step is analytic in `B` at
  `0` (Core `thm:unit-lattice`(iii), through `analyticAt_unitRealForm_levelUnitData`).
* `ZeroCouplingSetting.analyticFamilyAt_stepBackground`: `U_{n+1}(e^{iB})` is an analytic family at
  `B = 0`; `ZeroCouplingSetting.analyticFamilyAt_chainStepReference`: so is the reference field
  `V^{(n)} = M^n(U_{n+1}(e^{iB}))`, through `1` (`chainStepReference_eq`).
* `ZeroCouplingSetting.exists_stepMovedField_zero_eq_move`: at `B = 0` the moved field is a small
  move of `1`.
* `ZeroCouplingSetting.eventually_analyticFamilyAt_stepMovedField`: the moved field is an analytic
  family at `(0, A)` (Core `thm:fluctuation-coordinates`, through
  `IsCoordinateSetting.analyticAt_linearisedForm`).
* `ZeroCouplingSetting.eventually_analyticFamilyAt_stepMovedMinimiser`,
  `ZeroCouplingSetting.eventually_analyticAt_stepGaugeFixing`,
  `ZeroCouplingSetting.eventually_analyticAt_log_stepJacobianRatio`: the moved minimiser, the
  gauge-fixing function and the logarithm of the Jacobian ratio are analytic at `(0, A)`, from the
  general statements `MinimiserConstants.exists_analyticFamilyAt_torusBackground` (Core
  `thm:background-field`(iii) at a regular base),
  `TransportRule.analyticAt_gaugeFixingFunction_mean` (Core `lem:group-mean`) and
  `IsCoordinateSetting.analyticAt_fluctJacobian` (Core `eq:jacobian`).
* `ZeroCouplingSetting.eventually_analyticAt_stepRemainder`: **the remainder is jointly
  analytic**.

The step statements are cases of statements along any analytic family of data of a torus, which
also serve the regular data of the chain (`Core/ChainOldActionAnalytic.lean`):
`analyticFamilyAt_torusMovedField`, `analyticAt_log_torusJacobianRatio` (from an analytic family
of reference fields which are settings of the coordinates) and `analyticAt_torusRemainder` (the
remainder is analytic wherever its parts are).

## Implementation notes

* **The use.**  `eventually_analyticAt_stepRemainder` is one of the two parts of the exponent of
  the fluctuation integral (`eventually_analyticAt_stepExponent`,
  `Core/StepFunctionalAnalytic.lean`, which imports this file).
* **The inputs.**  The analyticity of the coordinates of the fluctuation
  (`IsCoordinateSetting.analyticAt_linearisedForm`), of the minimal configuration at a regular
  base (`exists_analyticFamilyAt_torusBackground`), of the Jacobian
  (`IsCoordinateSetting.analyticAt_fluctJacobian`) and of the gauge-fixing function
  (`Core/GaugeFixingAnalytic.lean`) is proved in general.
* **The thresholds.**  Each statement holds with a threshold `ε > 0` of the fluctuation, which is
  taken inside the radii of the analytic inputs: the moved field at `(0, A)` is `e^{iB}` with
  `‖B‖_∞` as small as the inputs need (`exists_stepMovedField_zero_eq_move`).

## References

* Core `eq:fluctuation-weight`, `def:fluctuation-remainder`, `thm:background-field`(iii),
  `thm:fluctuation-coordinates`, `eq:gauge-fixing-function`, `lem:group-mean`, `eq:jacobian`,
  `lem:jacobian-factor`, `thm:unit-lattice`(iii).
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}


namespace WilsonLoop

open _root_.CoreLean.GaugeGroup

/-! ### The inputs of the remainder along an analytic family of data -/

section Torus

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  (hG : G.LieInput) {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {a₀v a₁v : ℝ}
  {n : ℕ} (hn : n + 1 ≤ S.k) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : E → GField G (S.cellNum (n + 1))} {p₀ : E}

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The fluctuation `gA` lies in the open ball of radius `a`** for `g ‖A(b)‖ ≤ t ≤ a/2`:
`‖gA‖_∞ ≤ max t 0 < a` (`norm_lieForm_le_iff`). -/
theorem norm_lieForm_smul_lt_of_mem_fluctDomain {m : ℕ} [NeZero m]
    {T : Finset (Fin 4 × Site m)} {g t a : ℝ} (hg : 0 ≤ g) (ha : 0 < a) (ht : t ≤ a / 2)
    {A : T → LieSpace hG} (hA : A ∈ fluctDomain hG g t) : ‖lieForm hG T (g • A)‖ < a := by
  refine ((norm_lieForm_le_iff (le_max_right t 0)).2 fun b ↦ ?_).trans_lt
    ((max_le ht (half_pos ha).le).trans_lt (half_lt_self ha))
  rw [Pi.smul_apply, LieSpace.val_real_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hg]
  exact (hA b).trans (le_max_left _ _)

omit [NeZero N] [NeZero R] in
/-- **The moved field `e^{iB'(gA)} V^{(n)}` is an analytic family along an analytic family of
data** (derived; not stated in the Core; from Core `thm:fluctuation-coordinates`,
`eq:fluctuation-coordinates`): along a family `W` of data of a torus whose reference fields
`V^{(n)}(W(p))` form an analytic family at `p₀` and settings of the coordinates near `p₀`, the
field of the fluctuation (`torusMovedField`) is a real analytic family of `(p, A)` at `(p₀, A)`
for every `A` with `‖gA‖_∞ < a_8`, `a_8` a radius of the coordinates (`eq:coordinates-constant`).

The field is `e^{iB'} V^{(n)}`, a jointly analytic family of the reference field and the
fluctuation (`IsCoordinateSetting.analyticFamilyAt_glue_fluctCoord`). -/
theorem analyticFamilyAt_torusMovedField
    (hV : GField.AnalyticFamilyAt (fun p ↦ torusReference hr hG S e he R a₀v a₁v n hn (W p)) p₀)
    (hS : ∀ᶠ p in 𝓝 p₀, IsCoordinateSetting G r (torusStepSets S e he R n hn)
      (torusReference hr hG S e he R a₀v a₁v n hn (W p)).toConfig
      (torusReference hr hG S e he R a₀v a₁v n hn (W p)).toConfig)
    {a₈ : ℝ} (ha₈ : (2 + 4 * S.L ^ 3 * unitConst r S.L) * a₈ ≤ unitFixedRadius r S.L) (g : ℝ)
    {A : TorusFluct hG S e he R n hn}
    (hgA : ‖lieForm hG (torusStepSets S e he R n hn).starBonds (g • A)‖ < a₈) :
    GField.AnalyticFamilyAt (fun q : E × TorusFluct hG S e he R n hn ↦
      torusMovedField hr hG S e he R a₀v a₁v n hn g (W q.1) q.2) (p₀, A) := by
  have h := (IsCoordinateSetting.analyticFamilyAt_glue_fluctCoord hr S.odd_L
    (S.three_le_cellNum_succ hn) hV hS ha₈ hgA).comp
    (f := fun q : E × TorusFluct hG S e he R n hn ↦ (q.1, g • q.2)) (q₀ := (p₀, A))
    (analyticAt_fst.prod (analyticAt_snd.const_smul (c := g)))
  simpa only [GField.AnalyticFamilyAt, torusMovedField, GField.toConfig_cast] using
    Config.AnalyticFamilyAt.cast h (S.L_mul_cellNum_succ (by omega))

omit [NeZero N] [NeZero R] in
/-- **The logarithm of the Jacobian ratio is analytic along an analytic family of data** (Core,
`eq:jacobian`: the factors of `𝒥` are determinants and densities of the analytic coordinates of the
fluctuation, and `𝒥 > 0` by `lem:jacobian-factor`): along a family `W` of data whose reference
fields `V^{(n)}(W(p))` form an analytic family at `p₀` and settings of the coordinates near `p₀`,
`log(𝒥(gA)/𝒥(0))` (`torusJacobianRatio`) is real analytic in `(p, A)` at `(p₀, A)` for every `A`
with `‖gA‖_∞ < a_8`.

`𝒥(V^{(n)}(W(p)), gA)` and `𝒥(V^{(n)}(W(p)), 0)` are analytic
(`IsCoordinateSetting.analyticAt_fluctJacobian`) and positive
(`IsCoordinateSetting.fluctJacobian_pos`); the logarithm of their ratio is analytic. -/
theorem analyticAt_log_torusJacobianRatio
    (hV : GField.AnalyticFamilyAt (fun p ↦ torusReference hr hG S e he R a₀v a₁v n hn (W p)) p₀)
    (hS : ∀ᶠ p in 𝓝 p₀, IsCoordinateSetting G r (torusStepSets S e he R n hn)
      (torusReference hr hG S e he R a₀v a₁v n hn (W p)).toConfig
      (torusReference hr hG S e he R a₀v a₁v n hn (W p)).toConfig)
    {a₈ : ℝ} (ha₈₀ : 0 < a₈)
    (ha₈ : (2 + 4 * S.L ^ 3 * unitConst r S.L) * a₈ ≤ unitFixedRadius r S.L) (g : ℝ)
    {A : TorusFluct hG S e he R n hn}
    (hgA : ‖lieForm hG (torusStepSets S e he R n hn).starBonds (g • A)‖ < a₈) :
    AnalyticAt ℝ (fun q : E × TorusFluct hG S e he R n hn ↦
      Real.log (torusJacobianRatio hr hG S e he R a₀v a₁v n hn g (W q.1) q.2)) (p₀, A) := by
  have hL := S.odd_L
  have h3 := S.three_le_cellNum_succ hn
  have h0 : ‖lieForm hG (torusStepSets S e he R n hn).starBonds 0‖ < a₈ := by
    rw [map_zero, norm_zero]
    exact ha₈₀
  have hJ := IsCoordinateSetting.analyticAt_fluctJacobian hr hL h3 hV hS ha₈ hgA
  have hJ₀ := IsCoordinateSetting.analyticAt_fluctJacobian hr hL h3 hV hS ha₈ h0
  -- the numerator `𝒥(V(W(p)), gA)` and the denominator `𝒥(V(W(p)), 0)`, positive at `(p₀, A)`
  have hnum := hJ.comp_of_eq (analyticAt_fst.prod (analyticAt_snd.const_smul (c := g)))
    (x := ((p₀, A) : E × TorusFluct hG S e he R n hn)) rfl
  have hden := hJ₀.comp_of_eq (analyticAt_fst.prod analyticAt_const)
    (x := ((p₀, A) : E × TorusFluct hG S e he R n hn)) rfl
  have hS₀ := hS.self_of_nhds
  have hpos := hS₀.fluctJacobian_pos hr hL h3 ha₈ hgA.le
  have hpos₀ := hS₀.fluctJacobian_pos hr hL h3 ha₈ h0.le
  have hq := hnum.div hden hpos₀.ne'
  exact ((analyticAt_log (div_pos hpos hpos₀)).comp_of_eq hq rfl).congr (.of_forall fun _ ↦ rfl)

/-- **The remainder of the fluctuation is analytic along an analytic family of data** (Core,
`eq:fluctuation-weight`, `def:fluctuation-remainder`): along a family `W` of data of a torus,
`𝐏^{(n)}(g; A)` (`torusRemainder`) is real analytic in `(p, A)` at `(p₀, A)` as soon as its parts
are: the moved minimiser `U_n(A)` and the background `U_{n+1}` are analytic families (so their
actions are analytic, `GField.AnalyticFamilyAt.analyticAt_re_action`), the gauge-fixing function
and the logarithm of the Jacobian ratio are analytic, and the form `Γ` is analytic in `p`
(`QuadraticForm.analyticAt_uncurry_of_forall`). -/
theorem analyticAt_torusRemainder (g : ℝ) {A : TorusFluct hG S e he R n hn}
    (hU : GField.AnalyticFamilyAt (fun q : E × TorusFluct hG S e he R n hn ↦
      torusBackground hr hG S e he R a₀v a₁v n (Nat.le_of_succ_le hn)
        (torusMovedField hr hG S e he R a₀v a₁v n hn g (W q.1) q.2)) (p₀, A))
    (hB : GField.AnalyticFamilyAt (fun p ↦
      torusBackground hr hG S e he R a₀v a₁v (n + 1) hn (W p)) p₀)
    (hGF : AnalyticAt ℝ (fun q : E × TorusFluct hG S e he R n hn ↦
      torusGaugeFixing hr hG S e he R a₀v a₁v n hn g (W q.1) q.2) (p₀, A))
    (hJ : AnalyticAt ℝ (fun q : E × TorusFluct hG S e he R n hn ↦
      Real.log (torusJacobianRatio hr hG S e he R a₀v a₁v n hn g (W q.1) q.2)) (p₀, A))
    (hΓ : ∀ x, AnalyticAt ℝ (fun p ↦ torusGaussForm hr hG S e he R a₀v a₁v n hn (W p) x) p₀) :
    AnalyticAt ℝ (fun q : E × TorusFluct hG S e he R n hn ↦
      torusRemainder hr hG S e he R a₀v a₁v n hn g (W q.1) q.2) (p₀, A) := by
  have hAb := (hB.comp_fst A).analyticAt_re_action
  have hQ : AnalyticAt ℝ (fun q : E × TorusFluct hG S e he R n hn ↦
      torusGaussForm hr hG S e he R a₀v a₁v n hn (W q.1) q.2 / 2) (p₀, A) :=
    (QuadraticForm.analyticAt_uncurry_of_forall hΓ A).div_const
  exact (((analyticAt_const (v := -(g ^ 2)⁻¹)).mul
    ((hU.analyticAt_re_action.sub hAb).add hGF)).add hJ).add hQ |>.congr
    (.of_forall fun q ↦ (torusRemainder_eq hr hG S e he R a₀v a₁v n hn g (W q.1) q.2).symm)

end Torus

namespace ZeroCouplingSetting

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- **The form `Γ` of the step is analytic in the data at `0`** (Core, `thm:unit-lattice`(iii)
along the moved minimiser `U_{n+1}(e^{iB})`, analytic in `B` by `thm:background-field`(iii)), in
the regime, on every torus of the chain: the case of the last level of
`analyticAt_unitRealForm_levelUnitData` and `analyticAt_levelMinimiser`. -/
theorem analyticAt_stepGaussForm [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ x : P.StepFluct n m,
        AnalyticAt ℝ (fun B ↦ P.stepGaussForm n m B x) 0 := by
  filter_upwards [analyticAt_levelMinimiser, analyticAt_unitRealForm_levelUnitData]
    with P hU hΓ n m x
  refine (hΓ n m n le_rfl (P.levelMinimiser n m n le_rfl) 0
    (.of_forall fun _ _ _ ↦ DomainSeq.stepBackground_apply_mem ..)
    (P.levelMinimiser_zero (n := n) m le_rfl) (hU n m n le_rfl) x).congr (.of_forall fun B ↦ ?_)
  simp only [stepGaussForm, torusGaussForm, toConfig_torusBackground_expChart]

/-- **`U_{n+1}(e^{iB})` is an analytic family at `B = 0`** (Core, `thm:background-field`(iii) at
the trivial base): the minimal configuration of the torus for the data `e^{iB}` of the step,
in the regime, on every torus of the chain (`analyticAt_levelMinimiser` at
the last level). -/
theorem analyticFamilyAt_stepBackground [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      GField.AnalyticFamilyAt (fun B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          LieSpace G.lieInput_of_compactSpace ↦ torusBackground P.isLogRadius
        G.lieInput_of_compactSpace (P.chainScales n m) P.e Scales.le_mT_torusChain P.R P.K.a₀v
        P.K.a₁v (n + 1) (P.succ_le_k_chainScales n m) (GField.expChart B)) 0 := by
  filter_upwards [analyticAt_levelMinimiser] with P hU n m σ w
  simp only [toConfig_torusBackground_expChart]
  exact hU n m n le_rfl σ w

/-- **The reference field `V^{(n)}` of the step is the average of the background**: at the data
`e^{iB}`, `V^{(n)} = M^n(U_{n+1}(e^{iB}))` on the unit lattice of `T^{(n+1)}` (Core
`def:step-setting`(iii), `eq:evaluation-field`). -/
theorem chainStepReference_eq (P : ZeroCouplingSetting G L) (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    P.chainStepReference n m B = (fieldAverage (P.chainScales n m) P.isLogRadius n
      (Nat.le_of_succ_le (P.succ_le_k_chainScales n m))
      (P.levelMinimiserField n m n le_rfl B)).cast
        ((P.chainScales n m).L_mul_cellNum_succ
          (by have := P.succ_le_k_chainScales n m; omega)).symm := by
  rw [chainStepReference, torusReference, evaluationField, levelMinimiserField,
    Data.expLayer_eq_ofLayer]
  rfl

/-- **The reference field `V^{(n)}` of the step is an analytic family through `1` at `B = 0`**
(Core `thm:background-field`(iii) at the trivial base, `lem:average-domain`(ii)), in the regime,
on every torus of the chain: the average of the background
(`chainStepReference_eq`), analytic by `analyticAt_levelMinimiser` and
`analyticAt_fieldAverage_apply`.  The coordinates of the fluctuation, the gauge-fixing function
and the Jacobian of the step are read at this field. -/
theorem analyticFamilyAt_chainStepReference [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      GField.AnalyticFamilyAt (P.chainStepReference n m) 0 ∧ P.chainStepReference n m 0 = 1 := by
  filter_upwards [analyticAt_levelMinimiser] with P hU n m
  have h1 := P.levelMinimiserField_zero (n := n) m le_rfl
  refine ⟨fun σ w ↦ ?_, ?_⟩
  · simp only [chainStepReference_eq, GField.toConfig_cast, Config.cast_apply]
    refine analyticAt_fieldAverage_apply _ _ (fun σ w ↦ ?_) h1 _ _ _
    have h := hU n m n le_rfl σ w
    simp only [← toConfig_levelMinimiserField] at h
    exact h
  · rw [chainStepReference_eq, h1, fieldAverage_one, GField.cast_one]

/-! ### The moved field at `B = 0` -/

/-- **At `B = 0` the moved field of the step is a small move of `1`** (Core,
`thm:fluctuation-coordinates`(i), `eq:moved-minimiser` at `B = 0`): for every `c₀ > 0` there is a
threshold `c > 0` such that on every torus of the chain, for every fluctuation
with `g ‖A(b)‖ ≤ t`, `0 ≤ g`, `t ≤ c`, the field `e^{iB'(gA)} V^{(n)}` at the data `e^{i0}`
(`stepMovedField`) is `e^{iB}` for a form `B` with values in `𝔤` and `‖B‖_∞ ≤ c₀`.

The background `U_{n+1}(e^{i0}) = 1` is a regular configuration of its level with every constant
(`eventually_mem_chainRegularLevel_expChart`, `levelMinimiserField_zero`), so that
`exists_torusMovedField_eq_move_of_mem_chainRegularLevel` applies, with `M^n 1 = 1`. -/
theorem exists_stepMovedField_zero_eq_move (P : ZeroCouplingSetting G L) :
    ∀ c₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∀ n m : ℕ,
      ∀ g t : ℝ, 0 ≤ g → t ≤ c → ∀ A ∈ fluctDomain G.lieInput_of_compactSpace g t,
        ∃ (B : Form1 N ((P.chainScales n m).cellNum n)) (hB : ∀ μ x, B μ x ∈ G.lie),
          ‖B‖ ≤ c₀ ∧ P.stepMovedField g n m 0 A = (1 : GField G _).move B hB := by
  intro c₀ hc₀
  obtain ⟨_Cf, -, hmv⟩ := P.exists_torusMovedField_eq_move_of_mem_chainRegularLevel
  obtain ⟨c, hc, hmv⟩ := hmv c₀ hc₀
  refine ⟨c, hc, fun n m g t hg htc A hA ↦ ?_⟩
  obtain ⟨hU, hW⟩ :=
    (P.eventually_mem_chainRegularLevel_expChart (n := n) m le_rfl hc).self_of_nhds
  -- the fluctuation lies in the domain of the threshold `max t 0 ≥ 0`
  obtain ⟨B, hB, -, hBc, -, hmove⟩ :=
    hmv n m n (P.succ_le_k_chainScales n m) g (max t 0) hg (le_max_right _ _)
      (max_le htc hc.le) _ hU A fun b ↦ (hA b).trans (le_max_left _ _)
  have h1 := P.levelMinimiserField_zero (n := n) m le_rfl
  rw [P.levelMinimiserField_eq_torusBackground] at h1
  refine ⟨B, hB, hBc, ?_⟩
  rw [hW, h1, fieldAverage_one] at hmove
  exact hmove

/-! ### The radius of the coordinates -/

/-- **A radius `a_8` of the coordinates of the fluctuation** (Core, `eq:coordinates-constant`:
`(2 + 4L³C_ul) a_8 ≤ a_7`): on every torus of the chain, with the scale
factor `L` of the setting. -/
theorem exists_coordinateRadius (P : ZeroCouplingSetting G L) :
    ∃ a₈ > (0 : ℝ), ∀ n m : ℕ,
      (2 + 4 * (P.chainScales n m).L ^ 3 * unitConst P.r (P.chainScales n m).L) * a₈ ≤
        unitFixedRadius P.r (P.chainScales n m).L := by
  have hL0 : 0 < L := by have := P.three_le_L; omega
  refine ⟨coordinateRadius P.r L, coordinateRadius_pos P.isLogRadius.pos hL0, fun n m ↦ ?_⟩
  have hfit := P.fitsBlock_chainScales (DomainSeq.torus (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R n (Nat.le_of_succ_le (P.succ_le_k_chainScales n m)))
  rw [hfit.L_eq]
  exact mul_coordinateRadius_le P.isLogRadius.pos hL0

/-! ### The analytic inputs of the remainder -/

/-- **The moved field `e^{iB'(gA)} V^{(n)}` is an analytic family at `(0, A)`** (derived; not
stated in the Core; from Core `thm:fluctuation-coordinates`, `eq:fluctuation-coordinates`), in the
regime: there is a threshold `ε > 0` such that on every torus of the chain,
for every coupling `g > 0` and every threshold `t ≤ ε`, the field of the fluctuation at the data
`e^{iB}` (`stepMovedField`) is a real analytic family of `(B, A)` at `(0, A)` for every `A` with
`g ‖A(b)‖ ≤ t`.

The field is `e^{iB'} V^{(n)}` (`GField.glue_fluctCoord`); the reference field `V^{(n)}` is an
analytic family (`analyticFamilyAt_chainStepReference`) which forms a setting of the coordinates
near `B = 0` (`eventually_isCoordinateSetting_chainStepReference`), so that the coordinates
`B'_{V^{(n)}(B)}(gA)` are analytic for `‖gA‖_∞ < a_8`, and so is the moved field
(`IsCoordinateSetting.analyticFamilyAt_glue_fluctCoord`, through
`analyticFamilyAt_torusMovedField`). -/
theorem eventually_analyticFamilyAt_stepMovedField [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ ε > (0 : ℝ), ∀ n m : ℕ,
      ∀ g t : ℝ, 0 < g → t ≤ ε →
        ∀ A ∈ fluctDomain G.lieInput_of_compactSpace g t,
          GField.AnalyticFamilyAt (fun p : (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
              LieSpace G.lieInput_of_compactSpace) × P.StepFluct n m ↦
            P.stepMovedField g n m p.1 p.2) (0, A) := by
  filter_upwards [analyticFamilyAt_chainStepReference,
    eventually_isCoordinateSetting_chainStepReference] with P hV hS
  obtain ⟨a₈, ha₈, hKa⟩ := P.exists_coordinateRadius
  refine ⟨a₈ / 2, half_pos ha₈, fun n m g t hg ht A hA ↦ ?_⟩
  exact analyticFamilyAt_torusMovedField P.isLogRadius G.lieInput_of_compactSpace _
    (W := GField.expChart) (hV n m).1 (hS n m) (hKa n m) g
    (norm_lieForm_smul_lt_of_mem_fluctDomain _ hg.le ha₈ ht hA)

/-- **The moved minimiser `U_n(A)` is an analytic family at `(0, A)`** (Core,
`thm:background-field`(iii) at the moved data, with the coordinates of the fluctuation analytic,
`thm:fluctuation-coordinates`), in the regime: there is a threshold `ε > 0` such that on every
torus of the chain, for every coupling `g > 0` and every threshold `t ≤ ε`,
the minimal configuration of the old sequence for the moved field `e^{iB'(gA)} V^{(n)}` at the
data `e^{iB}` is real analytic in `(B, A)` at `(0, A)` for every `A` with `g ‖A(b)‖ ≤ t`.

The moved field is an analytic family (`eventually_analyticFamilyAt_stepMovedField`) whose value
at `(0, A)` is a small move `e^{iB}` of the trivial field
(`exists_stepMovedField_zero_eq_move`), whose data are regular with the constant `0`; so the
minimal configuration is analytic along it (`exists_analyticFamilyAt_torusBackground`,
`thm:background-field`(iii)). -/
theorem eventually_analyticFamilyAt_stepMovedMinimiser [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ ε > (0 : ℝ), ∀ n m : ℕ,
      ∀ g t : ℝ, 0 < g → t ≤ ε →
        ∀ A ∈ fluctDomain G.lieInput_of_compactSpace g t,
          GField.AnalyticFamilyAt (fun p : (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
              LieSpace G.lieInput_of_compactSpace) × P.StepFluct n m ↦
            P.stepMovedMinimiser g n m p.1 p.2) (0, A) := by
  obtain ⟨Mc, hgen⟩ :=
    MinimiserConstants.exists_analyticFamilyAt_torusBackground G (L := L) G.lieInput_of_compactSpace
  filter_upwards [eventually_le_pow_e G L Mc, eventually_analyticFamilyAt_stepMovedField]
    with P hMc ⟨ε₁, hε₁, hW⟩
  obtain ⟨c, hc, hgen⟩ := hgen P.isLogRadius P.isMinimalOrbit
  obtain ⟨c', hc', hmv⟩ := P.exists_stepMovedField_zero_eq_move (c / 2) (half_pos hc)
  refine ⟨min ε₁ c', lt_min hε₁ hc', fun n m g t hg ht A hA ↦ ?_⟩
  obtain ⟨B, hB, hBc, hmove⟩ := hmv n m g t hg.le (ht.trans (min_le_right _ _)) A hA
  have hfit := P.fitsBlock_chainScales (DomainSeq.torus (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R n (Nat.le_of_succ_le (P.succ_le_k_chainScales n m)))
  have hreg : IsRegularData P.isLogRadius (DomainSeq.torus (P.chainScales n m) P.e
      Scales.le_mT_torusChain P.R n (Nat.le_of_succ_le (P.succ_le_k_chainScales n m)))
      Finset.univ (Data.ofLayer n (1 : GField G _)) 0 := by
    rw [show Data.ofLayer n (1 : GField G _) = 1 from Pi.mulSingle_one _]
    exact isRegularData_one _ _ _
  exact hgen _ hfit (by rw [hfit.L_eq]; exact hMc) P.twentySeven_le_R hc.le hreg B hB
    (hBc.trans_lt (half_lt_self hc)) (hW n m g t hg (ht.trans (min_le_left _ _)) A hA) hmove

/-- **The gauge-fixing function of the moved field is jointly analytic** (Core,
`eq:gauge-fixing-function`: `𝐆 = Σ_z (1 - Re tr V(z)/N)` over the transports `V(z)` of the mean
rule, holomorphic in the field by `lem:group-mean`), in the regime, with a threshold `ε > 0`, at
the points `(0, A)` with `g ‖A(b)‖ ≤ t ≤ ε`.

The moved field is an analytic family (`eventually_analyticFamilyAt_stepMovedField`) whose value at
`(0, A)` is a small move `e^{iB}` of the trivial field (`exists_stepMovedField_zero_eq_move`), which
lies in the domain of the mean of the radius `ϱ_m / 2` (`Scales.meanDomain_of_norm_sub_one_le`);
the gauge-fixing function is analytic along such families
(`TransportRule.analyticAt_gaugeFixingFunction_mean`). -/
theorem eventually_analyticAt_stepGaugeFixing [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ ε > (0 : ℝ), ∀ n m : ℕ,
      ∀ g t : ℝ, 0 < g → t ≤ ε →
        ∀ A ∈ fluctDomain G.lieInput_of_compactSpace g t,
          AnalyticAt ℝ (fun p : (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
              LieSpace G.lieInput_of_compactSpace) × P.StepFluct n m ↦
            P.stepGaugeFixing g n m p.1 p.2) (0, A) := by
  filter_upwards [eventually_analyticFamilyAt_stepMovedField] with P ⟨ε₁, hε₁, hW⟩
  set ρ := meanRadiusOf P.r
  have hρ : 0 < ρ := meanRadiusOf_pos P.isLogRadius.pos
  set K : ℝ := 180 * Real.sqrt N * (L : ℝ) ^ 2 + 1
  have hK : 0 < K := by positivity
  obtain ⟨c', hc', hmv⟩ := P.exists_stepMovedField_zero_eq_move (min 1 (ρ / K))
    (lt_min one_pos (div_pos hρ hK))
  refine ⟨min ε₁ c', lt_min hε₁ hc', fun n m g t hg ht A hA ↦ ?_⟩
  obtain ⟨B, hB, hBc, hmove⟩ := hmv n m g t hg.le (ht.trans (min_le_right _ _)) A hA
  have hfit := P.fitsBlock_chainScales (DomainSeq.torus (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R n (Nat.le_of_succ_le (P.succ_le_k_chainScales n m)))
  -- `e^{iB}` lies in the domain of the mean of the radius `ρ / 2`
  have hh : ((((P.chainScales n m).L - 1) / 2 : ℕ) : ℝ) ≤ L := by
    rw [hfit.L_eq]
    exact_mod_cast Nat.div_le_self _ _ |>.trans (Nat.sub_le _ _)
  have hD : ∀ z, (P.chainScales n m).MeanDomain (P.succ_le_k_chainScales n m) (ρ / 2)
      (P.stepMovedField g n m 0 A).toConfig z := by
    rw [hmove]
    refine Scales.meanDomain_move_one_of_norm_le _ G.lieInput_of_compactSpace hB hBc
      (min_le_left _ _) ?_ (by linarith [meanRadiusOf_le_inv_1024 P.r])
    have h2 : 0 ≤ min 1 (ρ / K) := le_min zero_le_one (div_pos hρ hK).le
    have h3 : (((((P.chainScales n m).L - 1) / 2 : ℕ) : ℝ)) ^ 2 ≤ (L : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2
    have h4 : 90 * Real.sqrt N * (L : ℝ) ^ 2 * (ρ / K) ≤ ρ / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ hK two_pos]
      nlinarith [Real.sqrt_nonneg N, sq_nonneg (L : ℝ)]
    calc Real.sqrt N * (6 * (((((P.chainScales n m).L - 1) / 2 : ℕ) : ℝ)) ^ 2 *
          (15 * min 1 (ρ / K))) = 90 * Real.sqrt N *
            (((((P.chainScales n m).L - 1) / 2 : ℕ) : ℝ)) ^ 2 * min 1 (ρ / K) := by ring
      _ ≤ 90 * Real.sqrt N * (L : ℝ) ^ 2 * (ρ / K) := by
          gcongr
          exact min_le_right _ _
      _ ≤ ρ / 2 := h4
  exact TransportRule.analyticAt_gaugeFixingFunction_mean P.isLogRadius _ _ Finset.univ
    (hW n m g t hg (ht.trans (min_le_left _ _)) A hA) (half_lt_self hρ) fun z _ ↦ hD z

/-- **The logarithm of the Jacobian ratio is jointly analytic** (Core, `eq:jacobian`: the factors
of `𝒥` are determinants and densities of the analytic coordinates of the fluctuation, and
`𝒥 > 0` by `lem:jacobian-factor`), in the regime, with a threshold `ε > 0`, at the points
`(0, A)` with `g ‖A(b)‖ ≤ t ≤ ε`.

The reference field `V^{(n)}` is an analytic family (`analyticFamilyAt_chainStepReference`) which
forms a setting of the coordinates near `B = 0`
(`eventually_isCoordinateSetting_chainStepReference`), so that `𝒥(V^{(n)}(B), gA)` and
`𝒥(V^{(n)}(B), 0)` are analytic (`IsCoordinateSetting.analyticAt_fluctJacobian`) and positive
(`IsCoordinateSetting.fluctJacobian_pos`) for `‖gA‖_∞ ≤ t < a_8`; the logarithm of their ratio is
analytic. -/
theorem eventually_analyticAt_log_stepJacobianRatio [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ ε > (0 : ℝ), ∀ n m : ℕ,
      ∀ g t : ℝ, 0 < g → t ≤ ε →
        ∀ A ∈ fluctDomain G.lieInput_of_compactSpace g t,
          AnalyticAt ℝ (fun p : (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
              LieSpace G.lieInput_of_compactSpace) × P.StepFluct n m ↦
            Real.log (P.stepJacobianRatio g n m p.1 p.2)) (0, A) := by
  filter_upwards [analyticFamilyAt_chainStepReference,
    eventually_isCoordinateSetting_chainStepReference] with P hV hS
  obtain ⟨a₈, ha₈, hKa⟩ := P.exists_coordinateRadius
  refine ⟨a₈ / 2, half_pos ha₈, fun n m g t hg ht A hA ↦ ?_⟩
  exact analyticAt_log_torusJacobianRatio P.isLogRadius G.lieInput_of_compactSpace _
    (W := GField.expChart) (hV n m).1 (hS n m) ha₈ (hKa n m) g
    (norm_lieForm_smul_lt_of_mem_fluctDomain _ hg.le ha₈ ht hA)

/-- **The remainder of the fluctuation is jointly analytic in the data and the fluctuation**
(Core, `eq:fluctuation-weight`, `def:fluctuation-remainder`), in the regime, with a threshold
`ε > 0`, on every torus of the chain, at the points `(0, A)` with
`g ‖A(b)‖ ≤ t ≤ ε`, from the analyticity of the action along analytic families
(`Config.AnalyticFamilyAt.analyticAt_re_action`) at the moved minimiser
(`eventually_analyticFamilyAt_stepMovedMinimiser`) and at the background
(`analyticFamilyAt_stepBackground`), of the gauge-fixing function
(`eventually_analyticAt_stepGaugeFixing`), of the Jacobian ratio
(`eventually_analyticAt_log_stepJacobianRatio`) and of the form `Γ` (`analyticAt_stepGaussForm`,
`QuadraticForm.analyticAt_uncurry_of_forall`). -/
theorem eventually_analyticAt_stepRemainder [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ ε > (0 : ℝ), ∀ n m : ℕ,
      ∀ g t : ℝ, 0 < g → t ≤ ε →
        ∀ A ∈ fluctDomain G.lieInput_of_compactSpace g t,
          AnalyticAt ℝ (fun p : (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
              LieSpace G.lieInput_of_compactSpace) × P.StepFluct n m ↦
            torusRemainder P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
              Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n (P.succ_le_k_chainScales n m) g
              (GField.expChart p.1) p.2) (0, A) := by
  filter_upwards [eventually_analyticFamilyAt_stepMovedMinimiser,
    eventually_analyticAt_stepGaugeFixing, eventually_analyticAt_log_stepJacobianRatio,
    analyticFamilyAt_stepBackground, analyticAt_stepGaussForm]
    with P ⟨ε₁, hε₁, hU⟩ ⟨ε₂, hε₂, hG⟩ ⟨ε₃, hε₃, hJ⟩ hB hΓ
  refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃), fun n m g t hg ht A hA ↦ ?_⟩
  have ht₁ : t ≤ ε₁ := ht.trans (min_le_left _ _)
  have ht₂ : t ≤ ε₂ := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht₃ : t ≤ ε₃ := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
  exact analyticAt_torusRemainder P.isLogRadius G.lieInput_of_compactSpace _
    (W := GField.expChart) g (hU n m g t hg ht₁ A hA) (hB n m) (hG n m g t hg ht₂ A hA)
    (hJ n m g t hg ht₃ A hA) (hΓ n m)

end ZeroCouplingSetting

end WilsonLoop

end CoreLean
