module

public import CoreLean.WilsonLoop.Core.TopCurrentVertices
public import CoreLean.WilsonLoop.Core.TopQuadraticForm
public import CoreLean.WilsonLoop.Core.TorusStep

/-!
# The vertices of the quadratic term

The quadratic term of `S-eq:top-expansion` on the transverse fields is a quadratic map of the
current `J(U(B))` of the background, which vanishes at `B = 0`.  Hence its first vertices vanish,
and the second is the sum of the values of `A(·)^* C_G A(·)` at the first Taylor coefficients of the
current in the two orders, with the momenta `q' + q` and `q' - q` on the internal line.  Off `ℤq`
both are bounded, with the weight `d(q' ± q)⁻²` of `S-eq:top-vertices`.

## Main statements

* `ZeroCouplingSetting.levelTransverseTermFamily_cosetLevelQuadraticTerm`: the family of the term.
* `ZeroCouplingSetting.hasTopFibreVertexBoundsAlong_cosetLevelQuadraticTerm`: its vertices.

## References

* Supplement `S-prop:top-level` (c), the term `H^*K'C_GK'H`; `S-eq:top-vertices`,
  `S-eq:top-expansion`, `S-lem:top-taylor`(i).
-/

@[expose] public section

open LinearMap Representation Filter
open scoped Matrix.Norms.L2Operator RealInnerProductSpace Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

/-- **The squares of the factors of the two internal lines are bounded by the weight** of
`S-eq:top-vertices`. -/
theorem sq_one_add_inv_momentumDist_add_le_topVertexWeight {K : ℕ} [NeZero K] (q q' : Site K) :
    (1 + (momentumDist (torusMomentum (q + q')))⁻¹) ^ 2 +
        (1 + (momentumDist (torusMomentum (-q + q')))⁻¹) ^ 2 ≤
      4 * topVertexWeight (torusMomentum q') (torusMomentum q) := by
  have h (k : ℤ) : momentumDist (torusMomentum (k • q + q')) =
      momentumDist (torusMomentum q' + k • torusMomentum q) := by
    rw [add_comm, ← momentumDist_add_of_mem (torusMomentum_add_zsmul_sub_mem_cubicLattice q' q k)
      (torusMomentum q' + _), sub_add_cancel]
  have h₁ := h 1
  have h₂ := h (-1)
  rw [one_smul, one_smul] at h₁
  rw [neg_smul, neg_smul, one_smul, one_smul, ← sub_eq_add_neg] at h₂
  have hr {x : ℝ} (hx : 0 ≤ x) : x ^ (-2 : ℝ) = x⁻¹ ^ 2 := by
    rw [Real.rpow_neg hx, Real.rpow_two, inv_pow]
  rw [h₁, h₂, topVertexWeight, hr (momentumDist_nonneg _), hr (momentumDist_nonneg _)]
  nlinarith [sq_nonneg ((momentumDist (torusMomentum q' + torusMomentum q))⁻¹ - 1),
    sq_nonneg ((momentumDist (torusMomentum q' - torusMomentum q))⁻¹ - 1),
    sq_nonneg (momentumDist (torusMomentum q' + torusMomentum q))⁻¹,
    sq_nonneg (momentumDist (torusMomentum q' - torusMomentum q))⁻¹]

namespace ZeroCouplingSetting

open scoped LieSpace TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "lie" => G.lieInput_of_compactSpace

local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm lie) 2

local notation "𝔤ᶜ" => G.lieCSubmodule lie

variable (P : ZeroCouplingSetting G L) {n m : ℕ}

/-- The family of the quadratic term is the composite of a quadratic map with the current. -/
theorem levelTransverseTermFamily_cosetLevelQuadraticTerm
    (q : Site ((P.chainScales n m).cellNum (n + 1))) :
    P.levelTransverseTermFamily n m q (n + 1)
        (P.cosetLevelQuadraticTerm n m (AddMonoidHom.id _) (planeWave q) · (n + 1)) =
      fun B ↦ -((ContinuousLinearMap.adjoint (LinearMap.toContinuousLinearMap (P.topSource q
          (P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1))))).comp
        ((LinearMap.toContinuousLinearMap (P.levelLandauCovariance n m (n + 1))).comp
          (LinearMap.toContinuousLinearMap (P.topSource q
            (P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1)))))) := by
  funext B
  refine (congrArg LinearMap.toContinuousLinearMap
    (P.cosetLevelTransverseCompression_cosetLevelQuadraticTerm q _)).trans ?_
  rw [map_neg]
  rfl

/-- The current at `U(B)` vanishes at `B = 0`. -/
theorem levelUnitCurrent_chainLandauConfig_zero (m : ℕ) :
    P.levelUnitCurrent n m (P.chainLandauConfig n m 0) (n + 1) = 0 := by
  rw [P.chainLandauConfig_zero, levelUnitCurrent_one]

/-- The current at `U(B)` is of class `C²` at `B = 0`. -/
theorem contDiffAt_levelUnitCurrent_chainLandauConfig (m : ℕ) :
    ContDiffAt ℝ 2 (fun B ↦ P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1)) 0 :=
  (analyticAt_levelUnitCurrent (P.analyticAt_chainLandauConfig n m)).contDiffAt

/-- **The first vertices of the quadratic term vanish** (Supplement `S-prop:top-level` (c)). -/
theorem complexVertex_cosetLevelQuadraticTerm (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (X : LieSpace lie) (w : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → ℂ) :
    complexVertex (cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
        (cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
        (P.levelTransverseTermFamily n m q (n + 1)
          (P.cosetLevelQuadraticTerm n m (AddMonoidHom.id _) (planeWave q) · (n + 1))) X w = 0 := by
  rw [levelTransverseTermFamily_cosetLevelQuadraticTerm]
  exact complexVertex_neg_adjoint_comp_comp _
    (A := fun z ↦ LinearMap.toContinuousLinearMap (P.topSource q z)) _ (by rw [map_zero, map_zero])
    (P.levelUnitCurrent_chainLandauConfig_zero m)
    ((contDiff_linearFamily _).contDiffAt.differentiableAt two_ne_zero)
    ((P.contDiffAt_levelUnitCurrent_chainLandauConfig m).differentiableAt two_ne_zero) X w

/-- **The second vertices of the quadratic term** (Supplement `S-prop:top-level` (c)):
`-(A(z̄)^* C_G A(z') + A(z̄')^* C_G A(z))` at the first Taylor coefficients `z`, `z'` of the
current. -/
theorem complexVertex₂_cosetLevelQuadraticTerm (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (X : LieSpace lie) (w w' : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → ℂ) :
    complexVertex₂ (cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
        (cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
        (P.levelTransverseTermFamily n m q (n + 1)
          (P.cosetLevelQuadraticTerm n m (AddMonoidHom.id _) (planeWave q) · (n + 1))) X w w' =
      -(P.topSourceProduct q
          ((cellForm (Fin 4 × Site (P.levelSize n m 0))).conjₛₗ
            (complexFieldDeriv (cellForm (Fin 4 × Site (P.levelSize n m 0)))
              (fun B ↦ P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1)) X w))
          (complexFieldDeriv (cellForm (Fin 4 × Site (P.levelSize n m 0)))
            (fun B ↦ P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1)) X w') +
        P.topSourceProduct q
          ((cellForm (Fin 4 × Site (P.levelSize n m 0))).conjₛₗ
            (complexFieldDeriv (cellForm (Fin 4 × Site (P.levelSize n m 0)))
              (fun B ↦ P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1)) X w'))
          (complexFieldDeriv (cellForm (Fin 4 × Site (P.levelSize n m 0)))
            (fun B ↦ P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1)) X w)) := by
  have h := complexVertex₂_neg_adjoint_comp_comp (cellForm (Fin 4 × Site (P.levelSize n m 0)))
    (cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
    (cellForm (Fin 4 × Site (P.levelSize n m 0)))
    (A := fun z ↦ LinearMap.toContinuousLinearMap (P.topSource q z))
    (LinearMap.toContinuousLinearMap (P.levelLandauCovariance n m (n + 1)))
    (by rw [map_zero, map_zero]) (P.levelUnitCurrent_chainLandauConfig_zero m)
    (contDiff_linearFamily _).contDiffAt (P.contDiffAt_levelUnitCurrent_chainLandauConfig m) X w w'
  rw [complexDerivMap_linearFamily, LinearMap.coe_toContinuousLinearMap] at h
  rw [levelTransverseTermFamily_cosetLevelQuadraticTerm, topSourceProduct, topSourceProduct]
  with_reducible exact h

variable {a b c C C₁ J₁ : ℝ} [ConnectedSpace G.carrier]

variable (n) in
/-- **The vertices of the quadratic term** (Supplement `S-prop:top-level` (c), "The term
`H^*K'C_GK'H` at `U = 1`"), for one setting and one level: the term is quadratic in the current
`J(U(B))`, which vanishes at `B = 0`, so its first vertices vanish and its second is made of the
values of `K'(1, ·)` at the first Taylor coefficients of the current.  They satisfy
`S-eq:top-vertices` with a constant which depends only on the bounds of `H₁`, of the inverse of
`G⁻¹` and of these coefficients, and on the comparison of the norms on `𝔤` and `𝔤^c`. -/
theorem hasTopFibreVertexBoundsAlong_cosetLevelQuadraticTerm (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b)
    (hc₀ : 0 ≤ c) (hC₀ : 0 ≤ C) (hJ₁ : 0 ≤ J₁)
    (ha : ∀ v : 𝔤ᶜ, ‖(LieSpace.realForm lie).toWithInner v‖ ≤ a * ‖v‖)
    (hb : ∀ v : 𝔤ᶜ, ‖v‖ ≤ b * ‖(LieSpace.realForm lie).toWithInner v‖)
    (hc : ∀ Z, ‖(LieSpace.realForm lie).incl Z‖ ≤ c * ‖Z‖)
    (hC : ∀ (m : ℕ) (x : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1)))),
      ‖P.levelLandauMinimiser n m 1 (n + 1) x‖ ≤ C * ‖x‖)
    (hC₁ : ∀ (m : ℕ) (x : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))),
      ‖x‖ ^ 2 ≤ C₁ * ⟪x, P.levelLandauPrecision n m 1 (n + 1) x⟫)
    (h₁ : ∀ (m : ℕ) (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace lie)
      (b : Fin 4 × Site (P.levelSize n m 0)),
      ‖(fderiv ℝ (fun B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace lie ↦
        P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1)) 0 B).ofLp b‖ ≤ J₁ * ‖B‖)
    (hτ : ∀ m : ℕ, (translation ℝ (LieSpace lie) (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)))).IsEquivariantNear
        (bondTranslationRep (P.towerTranslationHom n m 0) lie)
        (fun B ↦ P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1)) 0) :
    HasTopFibreVertexBoundsAlong atTop (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
      (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
      (fun m q ↦ P.levelTransverseTermFamily n m q (n + 1)
        (P.cosetLevelQuadraticTerm n m (AddMonoidHom.id _) (planeWave q) · (n + 1)))
      (4 * (b * (4 * √N * (2 * (c * J₁)) *
        (2 * a * (C + Scales.gaugeParameterBound * (4 * b * a))) * (3 * √C₁ + 8))) ^ 2) := by
  have hgb := Scales.gaugeParameterBound_nonneg
  set K := 2 * a * (C + Scales.gaugeParameterBound * (4 * b * a)) with hK
  have hK₀ : 0 ≤ K := by positivity
  have hζ (m : ℕ) := isComplexification_bondTranslationRep (P.towerTranslationHom n m 0) lie
  have key {m : ℕ} {p q q' : Site ((P.chainScales n m).cellNum (n + 1))}
      (hp : p ∈ AddSubgroup.zmultiples q) (hq' : q' ∉ AddSubgroup.zmultiples q)
      {j j' : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ}
      (hj : j ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m 0))).isotypic (planeWave p))
      (hj' : j' ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m 0))).isotypic (planeWave (-p))) {r : ℝ} (hr : ‖j‖ ≤ r)
      (hr' : ‖j'‖ ≤ r) :
      ‖LinearMap.toContinuousLinearMap (blochFibre (P.towerBondChart n m (n + 1) le_rfl)
        (P.towerBondChart n m (n + 1) le_rfl) (planeWave q')
        (P.topSourceProduct q ((cellForm (Fin 4 × Site (P.levelSize n m 0))).conjₛₗ j') j))‖ ≤
        (b * (4 * √N * r * K * (3 * √C₁ + 8))) ^ 2 *
          (1 + (momentumDist (torusMomentum (p + q')))⁻¹) ^ 2 := by
    have hd : 0 ≤ (momentumDist (torusMomentum (p + q')))⁻¹ :=
      inv_nonneg.2 (momentumDist_nonneg _)
    have hjc := (hζ m).conjₛₗ_mem_isotypic hj'
    rw [planeWave_neg, neg_neg] at hjc
    have hrc : ‖(cellForm (Fin 4 × Site (P.levelSize n m 0))).conjₛₗ j'‖ ≤ r := by
      rwa [LieSpace.norm_piLp_realForm_conjₛₗ]
    have h := P.norm_blochFibre_topSourceProduct_le ha₀ hb₀ ha hb hC₀ (hC m) (hC₁ m) hp hq' hj hjc
    with_reducible refine h.trans ?_
    rw [← hK, mul_pow, mul_assoc (b ^ 2), ← mul_pow, sq (_ * (1 + _))]
    have hr₀ : 0 ≤ r := (norm_nonneg _).trans hr
    gcongr
  have hstar {K : ℕ} [NeZero K] (q : Site K) (μ : Fin 4) (b : Fin 4 × Site K) :
      ‖star (planeWaveField q (Pi.single μ 1)) b‖ ≤ 1 := by
    rw [Pi.star_apply, norm_star]
    exact norm_planeWaveField_single_le q μ b
  refine ⟨fun ν X ↦ .of_forall fun m q _ q' _ ↦ ?_, fun μ X ↦ .of_forall fun m q _ q' _ ↦ ?_,
    fun μ ν X ↦ .of_forall fun m q _ q' hq' ↦ ?_⟩
  · rw [P.complexVertex_cosetLevelQuadraticTerm q, blochFibre_zero, map_zero, norm_zero]
    positivity
  · rw [P.complexVertex_cosetLevelQuadraticTerm q, blochFibre_zero, map_zero, norm_zero]
    positivity
  · have hz := complexFieldDeriv_mem_isotypic (hζ m) (hτ m) X
      (star_planeWaveField_mem_isotypic q (Pi.single μ 1))
    have hz' := complexFieldDeriv_mem_isotypic (hζ m) (hτ m) X
      (planeWaveField_mem_isotypic q (Pi.single ν 1))
    rw [← planeWave_neg] at hz
    have hn := P.norm_complexFieldDeriv_levelUnitCurrent_le hc₀ hJ₁ hc (h₁ m) X (hstar q μ)
    have hn' := P.norm_complexFieldDeriv_levelUnitCurrent_le hc₀ hJ₁ hc (h₁ m) X
      (norm_planeWaveField_single_le q ν)
    rw [P.complexVertex₂_cosetLevelQuadraticTerm q, blochFibre_neg, map_neg, norm_neg,
      blochFibre_add, map_add]
    have k₁ := key (AddSubgroup.mem_zmultiples q) hq' hz' hz hn' hn
    have k₂ := key (neg_mem (AddSubgroup.mem_zmultiples q)) hq' hz (by rwa [neg_neg]) hn hn'
    refine (norm_add_le _ _).trans ((add_le_add k₁ k₂).trans ?_)
    rw [← mul_add]
    refine (mul_le_mul_of_nonneg_left (sq_one_add_inv_momentumDist_add_le_topVertexWeight q q')
      (sq_nonneg _)).trans_eq ?_
    ring

end ZeroCouplingSetting

end CoreLean.WilsonLoop
