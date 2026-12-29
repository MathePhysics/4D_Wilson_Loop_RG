module

public import CoreLean.WilsonLoop.Core.ComplexDerivLinear
public import CoreLean.WilsonLoop.Core.TopCurrentForm
public import CoreLean.WilsonLoop.Core.TopVertexBounds
public import CoreLean.WilsonLoop.Core.TopVertexSymbols
public import CoreLean.WilsonLoop.Core.VertexNormBounds
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.ExtendSingle

/-!
# The vertices of the current term

The current term of `S-eq:top-expansion` on the transverse fields is a linear map of the current
`J(U(B))` of the background, which commutes with the translations of the field `B` and vanishes at
`B = 0`.  Hence the vertices of the term are its values at the Taylor coefficients of the current,
Bloch fields of the momenta `±q` and `0`, and the bounds of these coefficients and of the fibres of
`topCurrentForm` give `S-eq:top-vertices`.

## Main statements

* `ZeroCouplingSetting.eventually_isEquivariantNear_levelUnitCurrent`: the current of the
  background commutes with the translations.
* `ZeroCouplingSetting.norm_complexFieldDeriv_levelUnitCurrent_le`,
  `norm_complexFieldDeriv₂_levelUnitCurrent_le`: its Taylor coefficients at complex waves.
* `ZeroCouplingSetting.hasTopFibreVertexBoundsAlong_cosetLevelCurrentTerm`: the vertices of the
  current term.

## References

* Supplement `S-prop:top-level` (c), `S-eq:top-vertices`, `S-eq:top-expansion`,
  `S-lem:top-taylor`(i).
-/

@[expose] public section

open LinearMap Representation Filter
open scoped Matrix.Norms.L2Operator RealInnerProductSpace Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

namespace ZeroCouplingSetting

open scoped LieSpace TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "lie" => G.lieInput_of_compactSpace

local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm lie) 2

local notation "𝔤ᶜ" => G.lieCSubmodule lie

/-- **The current of the background commutes with the translations of the field.** -/
theorem eventually_isEquivariantNear_levelUnitCurrent [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m j : ℕ,
      (translation ℝ (LieSpace lie) (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)))).IsEquivariantNear
          (bondTranslationRep (P.towerTranslationHom n m 0) lie)
          (fun B ↦ P.levelUnitCurrent n m (P.chainLandauConfig n m B) j) 0 := by
  filter_upwards [eventually_chainLandauConfig_translation (G := G) (L := L)] with P hP n m j g
  filter_upwards [hP n m g] with B hB
  rw [hB]
  exact P.levelUnitCurrent_translate _ j g

variable (P : ZeroCouplingSetting G L) {n m : ℕ}

/-- The family of the current term is the composite of a linear map with the current. -/
theorem levelTransverseTermFamily_cosetLevelCurrentTerm
    (q : Site ((P.chainScales n m).cellNum (n + 1))) :
    P.levelTransverseTermFamily n m q (n + 1)
        (P.cosetLevelCurrentTerm n m (AddMonoidHom.id _) (planeWave q) · (n + 1)) =
      fun B ↦ -LinearMap.toContinuousLinearMap (P.topCurrentForm q
        (P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1))) :=
  funext fun _ ↦ (congrArg LinearMap.toContinuousLinearMap
    (P.cosetLevelTransverseCompression_cosetLevelCurrentTerm q _)).trans (map_neg _ _)

/-- **The first Taylor coefficient of the current at a complex wave is bounded** (Supplement
`S-lem:top-taylor`(i); `LinearMap.norm_extendSingle_le_mul`). -/
theorem norm_complexFieldDeriv_levelUnitCurrent_le {c C : ℝ} (hc₀ : 0 ≤ c) (hC₀ : 0 ≤ C)
    (hc : ∀ Z, ‖(LieSpace.realForm lie).incl Z‖ ≤ c * ‖Z‖)
    (hC : ∀ (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace lie)
      (b : Fin 4 × Site (P.levelSize n m 0)),
      ‖(fderiv ℝ (fun B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace lie ↦
        P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1)) 0 B).ofLp b‖ ≤ C * ‖B‖)
    (X : LieSpace lie) {w : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → ℂ}
    (hw : ∀ b, ‖w b‖ ≤ 1) :
    ‖complexFieldDeriv (cellForm (Fin 4 × Site (P.levelSize n m 0)))
      (fun B ↦ P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1)) X w‖ ≤
        2 * (c * C) * ‖X‖ := by
  refine LinearMap.norm_extendSingle_le_mul (by positivity) (fun B ↦ ?_) X hw
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b ↦ ?_
  rw [LinearMap.comp_apply, RealForm.piLp_incl_apply, mul_assoc]
  exact (hc _).trans (mul_le_mul_of_nonneg_left (hC B b) hc₀)

/-- **The second Taylor coefficient of the current at two complex waves is bounded**
(Supplement `S-lem:top-taylor`(i); `LinearMap.norm_extendSingle₂_le_mul`). -/
theorem norm_complexFieldDeriv₂_levelUnitCurrent_le {c C : ℝ} (hc₀ : 0 ≤ c) (hC₀ : 0 ≤ C)
    (hc : ∀ Z, ‖(LieSpace.realForm lie).incl Z‖ ≤ c * ‖Z‖)
    (hC : ∀ (B B' : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace lie)
      (b : Fin 4 × Site (P.levelSize n m 0)),
      ‖(fderiv ℝ (fderiv ℝ
        fun B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace lie ↦
          P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1)) 0 B B').ofLp b‖ ≤
        C * ‖B‖ * ‖B'‖)
    (X : LieSpace lie) {w w' : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → ℂ}
    (hw : ∀ b, ‖w b‖ ≤ 1) (hw' : ∀ b, ‖w' b‖ ≤ 1) :
    ‖complexFieldDeriv₂ (cellForm (Fin 4 × Site (P.levelSize n m 0)))
      (fun B ↦ P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1)) X w w'‖ ≤
        4 * (c * C) * ‖X‖ ^ 2 := by
  refine LinearMap.norm_extendSingle₂_le_mul (by positivity) (fun B B' ↦ ?_) X hw hw'
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b ↦ ?_
  rw [LinearMap.compr₂_apply, RealForm.piLp_incl_apply, mul_assoc, mul_assoc, ← mul_assoc C]
  exact (hc _).trans (mul_le_mul_of_nonneg_left (hC B B' b) hc₀)

variable {a b c C J₁ J₂ : ℝ}

variable (n) in
/-- **The vertices of the current term** (Supplement `S-prop:top-level` (c), "First order in `J` at
`U = 1`"), for one setting and one level: the current term is linear in the current `J(U(B))`,
which vanishes at `B = 0`, so its vertices are the values of `-P_T H₁ᵀ K(1, ·) H₁ P_T` at the Taylor
coefficients of the current.  They satisfy `S-eq:top-vertices` with a constant which depends only on
the bounds of `H₁` and of these coefficients and on the comparison of the norms on `𝔤` and `𝔤^c`. -/
theorem hasTopFibreVertexBoundsAlong_cosetLevelCurrentTerm (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b)
    (hc₀ : 0 ≤ c) (hC₀ : 0 ≤ C) (hJ₁ : 0 ≤ J₁) (hJ₂ : 0 ≤ J₂)
    (ha : ∀ v : 𝔤ᶜ, ‖(LieSpace.realForm lie).toWithInner v‖ ≤ a * ‖v‖)
    (hb : ∀ v : 𝔤ᶜ, ‖v‖ ≤ b * ‖(LieSpace.realForm lie).toWithInner v‖)
    (hc : ∀ Z, ‖(LieSpace.realForm lie).incl Z‖ ≤ c * ‖Z‖)
    (hC : ∀ (m : ℕ) (x : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1)))),
      ‖P.levelLandauMinimiser n m 1 (n + 1) x‖ ≤ C * ‖x‖)
    (h₁ : ∀ (m : ℕ) (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace lie)
      (b : Fin 4 × Site (P.levelSize n m 0)),
      ‖(fderiv ℝ (fun B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace lie ↦
        P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1)) 0 B).ofLp b‖ ≤ J₁ * ‖B‖)
    (h₂ : ∀ (m : ℕ) (B B' : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace lie)
      (b : Fin 4 × Site (P.levelSize n m 0)),
      ‖(fderiv ℝ (fderiv ℝ
        fun B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace lie ↦
          P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1)) 0 B B').ofLp b‖ ≤
        J₂ * ‖B‖ * ‖B'‖)
    (hτ : ∀ m : ℕ, (translation ℝ (LieSpace lie) (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)))).IsEquivariantNear
        (bondTranslationRep (P.towerTranslationHom n m 0) lie)
        (fun B ↦ P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1)) 0) :
    HasTopFibreVertexBoundsAlong atTop (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
      (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
      (fun m q ↦ P.levelTransverseTermFamily n m q (n + 1)
        (P.cosetLevelCurrentTerm n m (AddMonoidHom.id _) (planeWave q) · (n + 1)))
      (b ^ 2 * (32 * √N * (b * C * 2 * a + Scales.gaugeParameterBound * (4 * b * a)) ^ 2) *
        (2 * (c * J₁) + 4 * (c * J₂))) := by
  have hK := Scales.gaugeParameterBound_nonneg
  set K := b ^ 2 * (32 * √N * (b * C * 2 * a + Scales.gaugeParameterBound * (4 * b * a)) ^ 2)
    with hKdef
  have hK₀ : 0 ≤ K := by positivity
  have key {m : ℕ} {p q q' : Site ((P.chainScales n m).cellNum (n + 1))}
      (hp : p ∈ AddSubgroup.zmultiples q) (hq' : q' ∉ AddSubgroup.zmultiples q)
      {j : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ}
      (hj : j ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m 0))).isotypic (planeWave p)) {r : ℝ} (hr : ‖j‖ ≤ r) :
      ‖LinearMap.toContinuousLinearMap (blochFibre (P.towerBondChart n m (n + 1) le_rfl)
        (P.towerBondChart n m (n + 1) le_rfl) (planeWave q')
        ((cellForm (Fin 4 × Site (P.levelSize n m 0))).extendLinear
          ((cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))).extendHom
            (cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))) ∘ₗ P.topCurrentForm q) j))‖ ≤
        K * r := by
    refine (P.norm_blochFibre_topCurrentForm_le ha₀ hb₀ ha hb hC₀ (hC m) hp hq' hj).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hr hK₀)
    rw [hKdef]
    ring
  have hΦ (m : ℕ) : ContDiffAt ℝ 2
      (fun B ↦ P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1)) 0 :=
    (analyticAt_levelUnitCurrent (P.analyticAt_chainLandauConfig n m)).contDiffAt
  have hΦ₀ (m : ℕ) : P.levelUnitCurrent n m (P.chainLandauConfig n m 0) (n + 1) = 0 := by
    rw [P.chainLandauConfig_zero, levelUnitCurrent_one]
  have hζ (m : ℕ) := isComplexification_bondTranslationRep (P.towerTranslationHom n m 0) lie
  have h1 (m : ℕ) {q q' : Site ((P.chainScales n m).cellNum (n + 1))}
      (hq' : q' ∉ AddSubgroup.zmultiples q) {p : Site ((P.chainScales n m).cellNum (n + 1))}
      (hp : p ∈ AddSubgroup.zmultiples q) (X : LieSpace lie)
      {w : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → ℂ} (hw : ∀ b, ‖w b‖ ≤ 1)
      (hw' : w ∈ (translation ℂ ℂ _ _).isotypic (planeWave p)) :
      ‖LinearMap.toContinuousLinearMap (blochFibre (P.towerBondChart n m (n + 1) le_rfl)
        (P.towerBondChart n m (n + 1) le_rfl) (planeWave q')
        (complexVertex (cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
          (cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
          (P.levelTransverseTermFamily n m q (n + 1)
            (P.cosetLevelCurrentTerm n m (AddMonoidHom.id _) (planeWave q) · (n + 1))) X w))‖ ≤
        K * (2 * (c * J₁) + 4 * (c * J₂)) * ‖X‖ := by
    rw [levelTransverseTermFamily_cosetLevelCurrentTerm, complexVertex_comp_complexFieldDeriv
      (cellForm (Fin 4 × Site (P.levelSize n m 0))) _ _
      (G := fun z ↦ -LinearMap.toContinuousLinearMap (P.topCurrentForm q z)) .rfl
      ((contDiff_linearFamily _).neg.differentiable one_ne_zero 0)
      ((hΦ m).differentiableAt two_ne_zero) (hΦ₀ m), complexDerivMap_neg,
      complexDerivMap_linearFamily, LinearMap.neg_apply, blochFibre_neg, map_neg, norm_neg]
    have hj := complexFieldDeriv_mem_isotypic (hζ m) (hτ m) X hw'
    have hn := P.norm_complexFieldDeriv_levelUnitCurrent_le hc₀ hJ₁ hc (h₁ m) X hw
    have h := key hp hq' hj hn
    with_reducible refine h.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) hK₀) (norm_nonneg X)
  refine ⟨fun ν X ↦ .of_forall fun m q _ q' hq' ↦ ?_, fun μ X ↦ .of_forall fun m q _ q' hq' ↦ ?_,
    fun μ ν X ↦ .of_forall fun m q _ q' hq' ↦ ?_⟩
  · exact h1 m hq' (AddSubgroup.mem_zmultiples q) X (norm_planeWaveField_single_le q ν)
      (planeWaveField_mem_isotypic q _)
  · refine h1 m hq' (neg_mem (AddSubgroup.mem_zmultiples q)) X
      (norm_star_planeWaveField_single_le q μ) ?_
    rw [planeWave_neg]
    exact star_planeWaveField_mem_isotypic q _
  · rw [levelTransverseTermFamily_cosetLevelCurrentTerm, complexVertex₂_comp_complexFieldDeriv
      (cellForm (Fin 4 × Site (P.levelSize n m 0))) _ _
      (G := fun z ↦ -LinearMap.toContinuousLinearMap (P.topCurrentForm q z)) .rfl
      (contDiff_linearFamily _).neg.contDiffAt (hΦ m) (hΦ₀ m), complexDeriv₂Map_neg,
      complexDeriv₂Map_linearFamily, complexDerivMap_neg, complexDerivMap_linearFamily,
      LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.zero_apply, LinearMap.zero_apply,
      neg_zero, zero_add, LinearMap.neg_apply, blochFibre_neg, map_neg, norm_neg]
    have hj := complexFieldDeriv₂_planeWaveField_mem_isotypic_zero (hζ m) (hτ m) q μ ν X
    have hn := P.norm_complexFieldDeriv₂_levelUnitCurrent_le hc₀ hJ₂ hc (h₂ m) X
      (norm_star_planeWaveField_single_le q μ) (norm_planeWaveField_single_le q ν)
    have h := key (zero_mem _) hq' hj hn
    with_reducible refine h.trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hK₀).trans
      (le_mul_of_one_le_right (by positivity) (one_le_topVertexWeight _ _))

end ZeroCouplingSetting

end CoreLean.WilsonLoop
