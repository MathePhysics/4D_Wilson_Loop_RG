module

public import CoreLean.WilsonLoop.Core.LevelInsertionDeriv
public import CoreLean.WilsonLoop.Core.StepFormTermsAnalytic
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.LinearMap

/-!
# The operator of a step with the regular gauge parameter, at any configuration

The operator `Γ^{(j)}(U, c)` of the step (Supplement `S-prop:current-terms`(b)) reads the gauge
parameter `φ = (D^*D)ᴰ D^*`, which jumps at `U = 1` on the constant `0`-forms.  Built with the
regular `φ̃ = (D^*D + Σ)⁻¹ D^*` it is analytic in the configuration and the current near `(1, 0)`,
on all fields, and on the blocks of the cosets `𝒪 ≠ ℤp` the two operators agree near `(1, 0)`.  At
`U = 1` it is `levelRegularGamma`.

## Main definitions

* `stepRegularForm hG d c`: the form of the step with the regular gauge parameter.
* `ZeroCouplingSetting.levelRegularStepGamma`: its operator `Γ̃^{(j)}(U, c)`.

## Main statements

* `ZeroCouplingSetting.isKerIntertwining_levelRegularStepGamma`: the operator commutes with the
  translations which fix `U` and `c`.
* `ZeroCouplingSetting.analyticAt_levelRegularStepGamma`.
* `ZeroCouplingSetting.eventually_levelStepGamma_apply_eq`: the agreement on the blocks.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-prop:current-terms`(b), (c), `S-eq:step-form`.
-/

@[expose] public section

open LinearMap (BilinForm)
open Filter Representation
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup StraightExtension

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The form of the step with the regular gauge parameter** `φ̃` in `G₁(U, c)` (Supplement
`S-eq:step-form`, `S-sec:symbols`, "Cosets"). -/
def stepRegularForm (hG : G.LieInput) {L m : ℕ} [NeZero (L * m)] (d : UnitFormData N L m)
    (c : Form1 N (SequenceAverages.N0 d.S)) : BilinForm ℂ (Form1 N (L * m)) :=
  unitFormWith d
    (PairConcrete.blockOperatorOf hG d.S d.pair
      (d.pair.stepG1With hG (d.pair.gaugeParameterReg hG) c))
    (d.pair.stepH1 hG d.J) c

/-- The form of the step with the regular gauge parameter is the mean of `β` and its transpose, `β`
the sum of the three terms. -/
theorem stepRegularForm_apply (hG : G.LieInput) {L m : ℕ} [NeZero (L * m)]
    (d : UnitFormData N L m) (c : Form1 N (SequenceAverages.N0 d.S)) (B B' : Form1 N (L * m)) :
    stepRegularForm hG d c B B' = (2 : ℂ)⁻¹ *
      (unitFormSumWith d (PairConcrete.blockOperatorOf hG d.S d.pair
          (d.pair.stepG1With hG (d.pair.gaugeParameterReg hG) c)) (d.pair.stepH1 hG d.J) c B B' +
        unitFormSumWith d (PairConcrete.blockOperatorOf hG d.S d.pair
          (d.pair.stepG1With hG (d.pair.gaugeParameterReg hG) c)) (d.pair.stepH1 hG d.J) c B' B) :=
  unitFormWith_apply _ _

/-- Where the first terms agree at `(B, B')` and `(B', B)`, the form with the regular gauge
parameter is that of the step. -/
theorem stepUnitForm_apply_eq_stepRegularForm {hG : G.LieInput} {L m : ℕ} [NeZero (L * m)]
    {d : UnitFormData N L m} {c : Form1 N (SequenceAverages.N0 d.S)} {B B' : Form1 N (L * m)}
    (h : unitFormBlockWith d (PairConcrete.blockOperatorOf hG d.S d.pair
        (d.pair.stepG1With hG (d.pair.gaugeParameterReg hG) c)) B B' =
      unitFormBlockWith d (PairConcrete.blockOperatorOf hG d.S d.pair (d.pair.stepG1 hG c)) B B')
    (h' : unitFormBlockWith d (PairConcrete.blockOperatorOf hG d.S d.pair
        (d.pair.stepG1With hG (d.pair.gaugeParameterReg hG) c)) B' B =
      unitFormBlockWith d (PairConcrete.blockOperatorOf hG d.S d.pair (d.pair.stepG1 hG c)) B' B) :
    stepUnitForm hG d c B B' = stepRegularForm hG d c B B' := by
  simp only [stepUnitForm, stepRegularForm_apply, unitFormWith_apply, unitFormSumWith,
    LinearMap.add_apply, LinearMap.sub_apply, h, h']

/-- **The form with the regular gauge parameter is invariant under the translations which fix `U`
and `c`** (Supplement `S-sec:symbols`, "Cosets"), as `stepUnitForm`. -/
theorem stepRegularForm_torusUnitData_formPullback_translation [CompactSpace G.carrier]
    {hG : G.LieInput} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {r : ℝ} {n : ℕ}
    {hn : n + 1 ≤ S.k} (hr : G.IsLogRadius r) {U : Config N S.size}
    (hU : LatticeKappa.IsGField G U) {b : Site (S.cellNum (n + 1))}
    (hinv : AverageHolo.act ((S.cells (n + 1) hn).liftSymm
      (LatticeSymm.translation b : LatticeSymm (S.cellNum (n + 1)))).bond U = U)
    {c : Form1 N (SequenceAverages.N0 (torusOldSeq S e he R n hn))}
    (hc : torusFinePullback S e he R n hn (LatticeSymm.translation b) U c = c)
    (X X' : Form1 N (S.L * S.cellNum (n + 1))) :
    stepRegularForm hG (torusUnitData hG S e he R r n hn U) c
        (((LatticeSymm.translation b).scale S.L).formPullback
          (torusUnitData hG S e he R r n hn U).config X)
        (((LatticeSymm.translation b).scale S.L).formPullback
          (torusUnitData hG S e he R r n hn U).config X') =
      stepRegularForm hG (torusUnitData hG S e he R r n hn U) c X X' := by
  rw [torusFinePullback_translation] at hc
  have h := unitFormWith_gaugeParameterReg_torusUnitData_formPullback_translation (hG := hG)
    (e := e) (he := he) (R := R) (hn := hn) hr hU hinv c X X'
  rw [hc] at h
  unfold stepRegularForm
  with_reducible exact h

namespace ZeroCouplingSetting

variable [CompactSpace G.carrier] {L : ℕ} (P : ZeroCouplingSetting G L) (n m j : ℕ) (hj : j ≤ n)

local notation "h𝔤" => G.lieInput_of_compactSpace

/-- **`Γ̃^{(j)}(U, c)`**: the operator on the star bonds of the form of the step with the regular
gauge parameter (Supplement `S-prop:current-terms`(b), `S-sec:symbols`, "Cosets"). -/
def levelRegularStepGamma (U : Config N (P.chainScales n m).size) (c : P.LevelCurrents n m j hj) :
    Module.End ℝ (PiLp 2 fun _ : (P.levelSets n m j hj).starBonds ↦ LieSpace h𝔤) :=
  (P.levelUnitData n m j hj U).starGammaOf h𝔤 (stepRegularForm h𝔤 (P.levelUnitData n m j hj U)
    (LieSpace.valForm1L2 h𝔤 (SequenceAverages.N0 (P.levelSeq n m j hj)) c))

variable {P n m j}

/-- The matrix elements of `Γ^{(j)}(U, c)`. -/
theorem inner_levelStepGamma (U : Config N (P.chainScales n m).size)
    (c : P.LevelCurrents n m j hj)
    (x y : PiLp 2 fun _ : (P.levelSets n m j hj).starBonds ↦ LieSpace h𝔤) :
    inner ℝ (P.levelStepGamma n m j hj U c x) y =
      (stepUnitForm h𝔤 (P.levelUnitData n m j hj U)
        (LieSpace.valForm1L2 h𝔤 (SequenceAverages.N0 (P.levelSeq n m j hj)) c)
        ((P.levelUnitData n m j hj U).proj (lieForm h𝔤 _ x.ofLp))
        ((P.levelUnitData n m j hj U).proj (lieForm h𝔤 _ y.ofLp))).re :=
  UnitFormData.inner_starGammaOf_toLp (d := P.levelUnitData n m j hj U)
    (isSymm_stepUnitForm _ _ _) x.ofLp y.ofLp

/-- The matrix elements of `Γ̃^{(j)}(U, c)`. -/
theorem inner_levelRegularStepGamma (U : Config N (P.chainScales n m).size)
    (c : P.LevelCurrents n m j hj)
    (x y : PiLp 2 fun _ : (P.levelSets n m j hj).starBonds ↦ LieSpace h𝔤) :
    inner ℝ (P.levelRegularStepGamma n m j hj U c x) y =
      (stepRegularForm h𝔤 (P.levelUnitData n m j hj U)
        (LieSpace.valForm1L2 h𝔤 (SequenceAverages.N0 (P.levelSeq n m j hj)) c)
        ((P.levelUnitData n m j hj U).proj (lieForm h𝔤 _ x.ofLp))
        ((P.levelUnitData n m j hj U).proj (lieForm h𝔤 _ y.ofLp))).re :=
  UnitFormData.inner_starGammaOf_toLp (d := P.levelUnitData n m j hj U)
    isSymm_unitFormWith x.ofLp y.ofLp

variable (P n m j) in
/-- **At `U = 1` it is `levelRegularGamma`** (Supplement `S-prop:current-terms`(b)). -/
theorem levelRegularStepGamma_one (c : P.LevelCurrents n m j hj) :
    P.levelRegularStepGamma n m j hj 1 c = P.levelRegularGamma n m j hj c :=
  LinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ by
    have h : P.levelRegularForm n m j hj c = stepRegularForm h𝔤 (P.levelUnitData n m j hj 1)
        (LieSpace.valForm1L2 h𝔤 (SequenceAverages.N0 (P.levelSeq n m j hj)) c) := rfl
    rw [inner_levelRegularStepGamma, levelRegularGamma, inner_levelStarFormOperator, h]

variable (P n m j) in
/-- At `U = 1` and the current `0` the operator is that of the step. -/
theorem levelRegularStepGamma_one_zero :
    P.levelRegularStepGamma n m j hj 1 0 = P.levelStepGamma n m j hj 1 0 := by
  rw [levelRegularStepGamma_one, levelRegularGamma_eq_levelStepGamma]

/-- **`Γ̃^{(j)}(U, c)` commutes with the translations `T_p = ker ψ₀` which fix `U` and `c`**
(Supplement `S-sec:symbols`, "Cosets"). -/
theorem isKerIntertwining_levelRegularStepGamma {U : Config N (P.chainScales n m).size}
    (hUG : LatticeKappa.IsGField G U) {ψ₀ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ}
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U y) {c : P.LevelCurrents n m j hj}
    (hc : ∀ y ∈ ψ₀.ker, translateForm (P.levelFineTranslationHom n m j hj y)
      (LieSpace.valForm1L2 h𝔤 _ c) = LieSpace.valForm1L2 h𝔤 _ c) :
    (P.levelStarRep n m j hj (P.levelTranslationHom n m j)).IsKerIntertwining
      (P.levelStarRep n m j hj (P.levelTranslationHom n m j)) ψ₀
      (P.levelRegularStepGamma n m j hj U c) := by
  refine Representation.isKerIntertwining_iff_commute.2 fun y hy ↦ ?_
  refine UnitFormData.starGammaOf_commute_starRep (P.isTranslationInvariant_levelSets n m j hj)
    (P.chainScales n m).odd_L ((hU y hy).isInvariant_levelUnitData hj hUG)
    (stepRegularForm_torusUnitData_formPullback_translation P.isLogRadius hUG
      ((hU y hy).act_levelTranslationHom hj)
      (P.torusFinePullback_levelTranslationHom_apply_eq_self hj U (hc y hy))) _ rfl

section Analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : E → Config N (P.chainScales n m).size} (hU : Config.AnalyticFamilyAt U 0) (h1 : U 0 = 1)
  (hUc : ∀ᶠ p in 𝓝 0, ∀ σ w, U p σ w ∈ G.complexified)

include hU h1 hUc

/-- **`Γ̃^{(j)}(U, c)` is analytic near `(1, 0)`** in the configuration and the current together
(Supplement `S-prop:current-terms`(c)), on all fields. -/
theorem analyticAt_levelRegularStepGamma {c : E → P.LevelCurrents n m j hj}
    (hc : AnalyticAt ℝ c 0) (hc0 : c 0 = 0) :
    AnalyticAt ℝ (fun p ↦ LinearMap.toContinuousLinearMap
      (P.levelRegularStepGamma n m j hj (U p) (c p))) 0 := by
  have hv : AnalyticAt ℝ (fun p ↦ LieSpace.valForm1L2 h𝔤
      (SequenceAverages.N0 (P.levelSeq n m j hj)) (c p)) 0 :=
    ((LieSpace.valForm1L2 h𝔤
      (SequenceAverages.N0 (P.levelSeq n m j hj))).toContinuousLinearMap.analyticAt _).comp hc
  have hv0 : LieSpace.valForm1L2 h𝔤 (SequenceAverages.N0 (P.levelSeq n m j hj)) (c 0) = 0 := by
    rw [hc0, map_zero]
  have key (B B' : Form1 N ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1))) :=
    ((analyticAt_unitFormBlockWith_stepG1Reg_levelUnitData hj hU h1 hv hv0 B B').fun_sub
      (analyticAt_const.fun_mul (analyticAt_currentForm_levelUnitData hj hU h1 hUc hv B B')
        (f := fun _ ↦ (2 : ℂ)))).fun_add (analyticAt_unitGaugeForm_proj_levelUnitData hj hU h1 B B')
  refine analyticAt_toContinuousLinearMap_iff_inner.2 fun v w ↦ ?_
  have h := (Complex.reCLM.analyticAt _).comp ((analyticAt_const (v := (2 : ℂ)⁻¹)).fun_mul
    ((key (lieForm h𝔤 _ v.ofLp) (lieForm h𝔤 _ w.ofLp)).fun_add
      (key (lieForm h𝔤 _ w.ofLp) (lieForm h𝔤 _ v.ofLp))))
  refine h.congr (.of_forall fun p ↦ ?_)
  refine Eq.trans ?_ ((inner_levelRegularStepGamma hj (U p) (c p) v w).symm.trans
    (real_inner_comm _ _))
  exact congrArg Complex.re (stepRegularForm_apply h𝔤 (P.levelUnitData n m j hj (U p)) _ _ _).symm

end Analytic

/-- Two operators which preserve a subspace agree on it, if their matrix elements do. -/
private theorem apply_eq_of_inner_stdOrthonormalBasis {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {p : Submodule ℝ V} {A B : Module.End ℝ V}
    (hA : ∀ v ∈ p, A v ∈ p) (hB : ∀ v ∈ p, B v ∈ p)
    (h : ∀ i k, inner ℝ (A (stdOrthonormalBasis ℝ p i)) (stdOrthonormalBasis ℝ p k : V) =
      inner ℝ (B (stdOrthonormalBasis ℝ p i)) (stdOrthonormalBasis ℝ p k : V)) :
    ∀ v ∈ p, A v = B v := by
  suffices e : A.restrict hA = B.restrict hB from
    fun v hv ↦ congrArg Subtype.val (LinearMap.congr_fun e ⟨v, hv⟩)
  refine (stdOrthonormalBasis ℝ p).toBasis.ext fun i ↦ ?_
  refine InnerProductSpace.ext_inner_right_basis (stdOrthonormalBasis ℝ p).toBasis fun k ↦ ?_
  simpa using h i k

/-- **On the blocks of the cosets `𝒪 ≠ ℤp`, near `(U, c) = (1, 0)`, `Γ^{(j)}(U, c)` is
`Γ̃^{(j)}(U, c)`** (Supplement `S-sec:symbols`, "Cosets"), along the Landau configurations of the
fields and the currents invariant under `T_p`. -/
theorem eventually_levelStepGamma_apply_eq [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L, ∀ n m j : ℕ, ∀ (hj : j ≤ n)
      (q : Site ((P.chainScales n m).cellNum (n + 1))) {F : Type*} [NormedAddCommGroup F]
      [NormedSpace ℝ F] (ℓ : F →L[ℝ] (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          LieSpace h𝔤)) (κ : F →L[ℝ] P.LevelCurrents n m j hj),
      (∀ x, κ x ∈ P.invariantLevelCurrents n m j hj q) →
      ∀ O ∈ (planeWave q).nonzeroBlochPairs, ∀ᶠ x in 𝓝 0,
        (P.levelStarRep n m j hj (P.levelTranslationHom n m j)).IsKerIntertwining
            (P.levelStarRep n m j hj (P.levelTranslationHom n m j)) (planeWave q)
            (P.levelRegularStepGamma n m j hj (P.windowConfig n m q (ℓ x)) (κ x)) ∧
          ∀ v ∈ (P.levelStarRep n m j hj (P.levelTranslationHom n m j)).blochBlock (planeWave q) O,
            P.levelStepGamma n m j hj (P.windowConfig n m q (ℓ x)) (κ x) v =
              P.levelRegularStepGamma n m j hj (P.windowConfig n m q (ℓ x)) (κ x) v := by
  filter_upwards [eventually_isCosetEventuallyEq_stepBlockFormReg_stepBlockForm G L,
    eventually_act_levelLandauConfig_eq_self] with P hE hinv n m j hj q F _ _ ℓ κ hκ O hO
  have hκ' (x) := P.mem_invariantLevelCurrents.1 (hκ x)
  have hℓ : Tendsto ℓ (𝓝 0) (𝓝 0) := by simpa using ℓ.continuous.tendsto 0
  have ha := (tendsto_planeWaveAverage_nhds_zero (LieSpace h𝔤) q).comp hℓ
  have h₀ := hE n m ((planeWaveAverage _ q).comp ℓ) (AddMonoidHom.id _) (planeWave q)
    (fun x y hy ↦ fieldEquiv_translation_planeWaveAverage hy (ℓ x)) O hO j hj κ
    (fun x y hy μ z ↦ hκ' x y hy μ z)
  rw [AddMonoidHom.comp_id] at h₀
  set p := (P.levelStarRep n m j hj (P.levelTranslationHom n m j)).blochBlock (planeWave q) O
  have hb (i k) := h₀ (stdOrthonormalBasis ℝ p i) (stdOrthonormalBasis ℝ p i).2
    (stdOrthonormalBasis ℝ p k) (stdOrthonormalBasis ℝ p k).2
  filter_upwards [ha.eventually (P.eventually_isGField_levelLandauConfig n m n le_rfl),
    hℓ.eventually (eventually_isTopTranslationInvariant_chainLandauConfig_planeWaveAverage
      (hinv n m n le_rfl) q), eventually_all.2 fun i ↦ eventually_all.2 (hb i)] with x hx hT hx'
  have hc (y) (hy : y ∈ (planeWave q).ker) := LieSpace.translateForm_valForm1L2_eq_self
    (hG := h𝔤) (hκ' x y hy)
  have hk := isKerIntertwining_levelRegularStepGamma hj hx hT hc
  have hk' := isKerIntertwining_levelStepGamma (θ := AddMonoidHom.id _) hj hx hT hc
  rw [AddMonoidHom.comp_id] at hk'
  refine ⟨hk, apply_eq_of_inner_stdOrthonormalBasis (fun v hv ↦ hk'.mem_blochBlock hv)
    (fun v hv ↦ hk.mem_blochBlock hv) fun i k ↦ ?_⟩
  have hU : P.windowConfig n m q (ℓ x) =
    P.chainLandauConfig n m (((planeWaveAverage _ q).comp ℓ) x) := rfl
  rw [hU, inner_levelRegularStepGamma, inner_levelStepGamma]
  refine congrArg Complex.re ?_
  have key := stepUnitForm_apply_eq_stepRegularForm (hG := h𝔤)
    (d := P.levelUnitData n m j hj (P.chainLandauConfig n m (((planeWaveAverage _ q).comp ℓ) x)))
    (c := LieSpace.valForm1L2 h𝔤 (SequenceAverages.N0 (P.levelUnitData n m j hj
      (P.chainLandauConfig n m (((planeWaveAverage _ q).comp ℓ) x))).S) (κ x))
    (by with_reducible exact hx' i k) (by with_reducible exact hx' k i)
  have hc' : LieSpace.valForm1L2 h𝔤 (SequenceAverages.N0 (P.levelSeq n m j hj)) (κ x) =
      LieSpace.valForm1L2 h𝔤 (SequenceAverages.N0 (P.levelUnitData n m j hj
        (P.chainLandauConfig n m (((planeWaveAverage _ q).comp ℓ) x))).S) (κ x) := rfl
  rw [← hc'] at key
  with_reducible exact key

end ZeroCouplingSetting

end CoreLean.WilsonLoop
