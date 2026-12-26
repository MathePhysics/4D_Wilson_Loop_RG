module

public import CoreLean.WilsonLoop.Core.ComplexDerivLinearFamily
public import CoreLean.WilsonLoop.Core.ComplexDerivQuadratic
public import CoreLean.WilsonLoop.Core.TopCurrentForm
public import CoreLean.WilsonLoop.Core.TopPerturbationForm
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochFibreEnergy

/-!
# The form of the quadratic term on transverse Bloch fields

The compression of the quadratic term of `S-eq:top-expansion` to the transverse fields is
`-A(J)ᵀ C_G A(J)` with `A(J) = K'(1, J) H₁ P_T`, linear in the current `J = J(U)`, and the
constrained covariance `C_G`.  At two Bloch currents of momenta in `ℤq₀` the fibre of
`A(J')^* C_G A(J)` off `ℤq₀` is bounded by the energies of the fields on the internal line.

## Main definitions and statements

* `ZeroCouplingSetting.topSource`: `J ↦ K'(1, J) H₁ P_T`.
* `ZeroCouplingSetting.topSourceProduct`: `A(j')^* C_G A(j)` at two complex currents.
* `ZeroCouplingSetting.cosetLevelTransverseCompression_cosetLevelQuadraticTerm`: the quadratic term.
* `ZeroCouplingSetting.norm_toWithInner_topTransverseMinimiser_le`: `H₁ P_T x`, its gauge parameter
  and the gradient of it at a Bloch field `x`.
* `ZeroCouplingSetting.norm_sesqExtend_topSource_le`: the source on the internal line.
* `ZeroCouplingSetting.norm_blochFibre_topSourceProduct_le`: the fibres.

## References

* Supplement `S-prop:top-level` (c), the term `H^*K'C_GK'H`; `S-eq:top-expansion`,
  `S-eq:pbg-propagators`, `S-lem:gauge-parameter`.
-/

@[expose] public section

open LinearMap Representation Filter
open scoped Matrix.Norms.L2Operator RealInnerProductSpace InnerProductSpace Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

/-- The complex extension of a linear family of operators composed with a fixed operator. -/
private theorem extendLinear_lcomp_apply {Z Vz E V E' V' E'' V'' : Type*} [AddCommGroup Z]
    [Module ℝ Z] [AddCommGroup Vz] [Module ℂ Vz] [AddCommGroup E] [Module ℝ E] [AddCommGroup V]
    [Module ℂ V] [AddCommGroup E'] [Module ℝ E'] [AddCommGroup V'] [Module ℂ V']
    [AddCommGroup E''] [Module ℝ E''] [AddCommGroup V''] [Module ℂ V''] (ez : RealForm Z Vz)
    (e : RealForm E V) (e' : RealForm E' V') (e'' : RealForm E'' V'') (T : E →ₗ[ℝ] E')
    (F : Z →ₗ[ℝ] E' →ₗ[ℝ] E'') (z : Vz) (x : V) :
    ez.extendLinear (e.extendHom e'' ∘ₗ LinearMap.lcomp ℝ E'' T ∘ₗ F) z x =
      ez.extendLinear (e'.extendHom e'' ∘ₗ F) z (e.extendHom e' T x) := by
  have h : ez.extendLinear (e.extendHom e'' ∘ₗ LinearMap.lcomp ℝ E'' T ∘ₗ F) =
      LinearMap.lcomp ℂ V'' (e.extendHom e' T) ∘ₗ ez.extendLinear (e'.extendHom e'' ∘ₗ F) :=
    ez.ext_incl fun a ↦ by
      simp only [RealForm.extendLinear_incl, LinearMap.comp_apply]
      exact e.extendHom_comp (e' := e') e'' (F a) T
  rw [h]
  rfl

namespace ZeroCouplingSetting

open scoped LieSpace TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m : ℕ}

local notation "lie" => G.lieInput_of_compactSpace

local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm lie) 2

local notation "𝔤ᶜ" => G.lieCSubmodule lie

section Source

variable (q₀ : Site ((P.chainScales n m).cellNum (n + 1)))

/-- **The source of the quadratic term** (Supplement `S-prop:top-level` (c)):
`A(J) = K'(1, J) H₁ P_T`, linear in the current. -/
def topSource :
    LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0)) →ₗ[ℝ]
      LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1))) →ₗ[ℝ]
        LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0)) :=
  LinearMap.lcomp ℝ _ (P.topTransverseMinimiser q₀) ∘ₗ P.topPerturbation q₀

/-- **The quadratic term at two complex currents** (Supplement `S-prop:top-level` (c)):
`A(j')^* C_G A(j)` with the constrained covariance `C_G` at `U = 1`. -/
def topSourceProduct (j' j : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ) :
    (Fin 4 × Site (P.levelSize n m (n + 1)) → 𝔤ᶜ) →ₗ[ℂ]
      Fin 4 × Site (P.levelSize n m (n + 1)) → 𝔤ᶜ :=
  (cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))).adjoint
      (cellForm (Fin 4 × Site (P.levelSize n m 0)))
      ((cellForm (Fin 4 × Site (P.levelSize n m 0))).extendLinear
        ((cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))).extendHom
          (cellForm (Fin 4 × Site (P.levelSize n m 0))) ∘ₗ P.topSource q₀) j') ∘ₗ
    (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m 0))) (P.levelLandauCovariance n m (n + 1)) ∘ₗ
      (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendLinear
        ((cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))).extendHom
          (cellForm (Fin 4 × Site (P.levelSize n m 0))) ∘ₗ P.topSource q₀) j

theorem topSource_apply (J : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))) :
    P.topSource q₀ J = P.topPerturbation q₀ J ∘ₗ P.topTransverseMinimiser q₀ :=
  rfl

/-- **The compression of the quadratic term to the transverse fields** is `-A(J)ᵀ C_G A(J)`. -/
theorem cosetLevelTransverseCompression_cosetLevelQuadraticTerm
    (U : Config N (P.chainScales n m).size) :
    P.cosetLevelTransverseCompression n m (AddMonoidHom.id _) (planeWave q₀) (n + 1)
        (P.cosetLevelQuadraticTerm n m (AddMonoidHom.id _) (planeWave q₀) U (n + 1)) =
      -((P.topSource q₀ (P.levelUnitCurrent n m U (n + 1))).adjoint ∘ₗ
        P.levelLandauCovariance n m (n + 1) ∘ₗ
          P.topSource q₀ (P.levelUnitCurrent n m U (n + 1))) := by
  rw [topSource_apply, LinearMap.adjoint_comp, adjoint_topPerturbation, cosetLevelQuadraticTerm,
    cosetLevelTransverseCompression_neg, cosetLevelPerturbation_eq_topPerturbation]
  have h := P.cosetLevelTransverseCompression_adjoint_levelLandauMinimiser q₀
    (P.topPerturbation q₀ (P.levelUnitCurrent n m U (n + 1)) ∘ₗ
      P.levelLandauCovariance n m (n + 1) ∘ₗ
        P.topPerturbation q₀ (P.levelUnitCurrent n m U (n + 1)))
  simp only [LinearMap.comp_assoc] at h ⊢
  rw [h]

/-- The source commutes with the translations of the top lattice. -/
theorem isIntertwiningMap_topSource :
    (P.levelBondRep n m (AddMonoidHom.id _) 0).IsIntertwiningMap
      ((P.levelBondRep n m (AddMonoidHom.id _) (n + 1)).linHom
        (P.levelBondRep n m (AddMonoidHom.id _) 0)) (P.topSource q₀) := by
  refine ⟨fun g J ↦ LinearMap.ext fun x ↦ ?_⟩
  have h := LinearMap.congr_fun ((P.isIntertwiningMap_topPerturbation q₀).isIntertwining g J)
    (P.topTransverseMinimiser q₀ x)
  have hT := (P.isIntertwiningMap_topTransverseMinimiser q₀).isIntertwining g⁻¹ x
  rw [Representation.linHom_apply, LinearMap.comp_apply, LinearMap.comp_apply] at h
  rw [topSource_apply, LinearMap.comp_apply, h, Representation.linHom_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, topSource_apply, LinearMap.comp_apply, hT]

end Source

section Isotypic

variable {q₀ : Site ((P.chainScales n m).cellNum (n + 1))}
  {χ χ' : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ}

private theorem isCovariantNear_topSource :
    (P.levelBondRep n m (AddMonoidHom.id _) 0).IsCovariantNear
      (P.levelBondRep n m (AddMonoidHom.id _) (n + 1)) (P.levelBondRep n m (AddMonoidHom.id _) 0)
      (fun z ↦ LinearMap.toContinuousLinearMap (P.topSource q₀ z)) 0 :=
  fun g ↦ .of_forall fun z ↦ (P.isIntertwiningMap_topSource q₀).isIntertwining g z

/-- The source of a Bloch current at a Bloch field is a Bloch field. -/
theorem extendLinear_topSource_mem_isotypic {j : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ}
    (hj : j ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m 0))).isotypic χ)
    {x : Fin 4 × Site (P.levelSize n m (n + 1)) → 𝔤ᶜ}
    (hx : x ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m (n + 1)))).isotypic χ') :
    (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendLinear
        ((cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))).extendHom
          (cellForm (Fin 4 × Site (P.levelSize n m 0))) ∘ₗ P.topSource q₀) j x ∈
      (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m 0))).isotypic (χ + χ') := by
  have hbi (i : ℕ) := isComplexification_bondTranslationRep
    ((P.towerTranslationHom n m i).comp (AddMonoidHom.id _)) lie
  have hM := isIntertwiningMap_complexDerivMap (hbi 0) (hbi (n + 1)) (hbi 0)
    (P.isCovariantNear_topSource (q₀ := q₀))
  rw [complexDerivMap_linearFamily] at hM
  exact hM.apply_apply_mem_isotypic hj hx

/-- The adjoint of the source of a Bloch current at a Bloch field is a Bloch field. -/
theorem adjoint_extendLinear_topSource_mem_isotypic {j : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ}
    (hj : j ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m 0))).isotypic χ)
    {y : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ}
    (hy : y ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m 0))).isotypic χ') :
    (cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))).adjoint
        (cellForm (Fin 4 × Site (P.levelSize n m 0)))
        ((cellForm (Fin 4 × Site (P.levelSize n m 0))).extendLinear
          ((cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))).extendHom
            (cellForm (Fin 4 × Site (P.levelSize n m 0))) ∘ₗ P.topSource q₀) j) y ∈
      (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m (n + 1)))).isotypic (-χ + χ') := by
  have hbi (i : ℕ) := isComplexification_bondTranslationRep
    ((P.towerTranslationHom n m i).comp (AddMonoidHom.id _)) lie
  have hM := isIntertwiningMap_complexDerivMap (hbi 0) (hbi 0) (hbi (n + 1))
    ((P.isCovariantNear_topSource (q₀ := q₀)).adjoint isUnitary_bondTranslationRep
      isUnitary_bondTranslationRep)
  rw [complexDerivMap_adjoint, complexDerivMap_linearFamily] at hM
  have h := hM.apply_apply_mem_isotypic ((hbi 0).conjₛₗ_mem_isotypic hj) hy
  rwa [RealForm.conjAdjoint_apply, RealForm.conjₛₗ_conjₛₗ] at h

/-- The constrained covariance maps Bloch fields to Bloch fields. -/
theorem extendHom_levelLandauCovariance_mem_isotypic {Y : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ}
    (hY : Y ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m 0))).isotypic χ) :
    (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m 0))) (P.levelLandauCovariance n m (n + 1)) Y ∈
      (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m 0))).isotypic χ :=
  have hb := isComplexification_bondTranslationRep
    ((P.towerTranslationHom n m 0).comp (AddMonoidHom.id _)) lie
  mapsTo_isotypic (hb.isIntertwiningMap_extendHom hb
    (P.isIntertwiningMap_levelLandauCovariance le_rfl)) χ hY

end Isotypic

section Bounds

variable {q₀ p q : Site ((P.chainScales n m).cellNum (n + 1))}

/-- The square root of the number of the bonds of the fine lattice in a cell of the top lattice. -/
private theorem sqrt_card_towerBondCell (L n : ℕ) :
    √(Fintype.card (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) : ℝ) =
      2 * ((L : ℝ) ^ (n + 1)) ^ 2 := by
  rw [← sqrt_card_towerCell, Fintype.card_prod, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Fintype.card_fin]
  congr 1
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  norm_num

variable [ConnectedSpace G.carrier]

variable (n m) in
/-- **The minimiser is in the Landau gauge** at `U = 1`: `λ_{H₁ x} = 0`. -/
theorem levelLandauParameter_one_comp_topTransverseMinimiser :
    P.levelLandauParameter n m 1 (n + 1) ∘ₗ P.topTransverseMinimiser q₀ = 0 := by
  have hΔ : IsUnit (constraintLaplacian (P.levelUnitGaugeAction n m 1 (n + 1))
      (seqComp (P.chainLevelGaugeAverage n m 1) (n + 1)) (SequenceOperators.aseq 1 L (n + 1))) := by
    rw [constraintLaplacian_levelUnitGaugeAction_one]
    exact (P.isUnit_levelDeltaPOne n m _).smul
      (Units.mk0 _ (pow_ne_zero 2 (P.L_pow_pos (n + 1)).ne'))
  have h := P.levelLandauParameter_comp_levelLandauMinimiser_eq_zero (n := n) (m := m) (U := 1)
    (fun _ _ ↦ G.carrier.one_mem) le_rfl (fun i hi ↦ by
      rw [P.towerConfig_one]
      exact P.isRegularStep_Mpow_one m (by omega)) hΔ (isUnit_levelLandauPrecision_one le_rfl)
  rw [topTransverseMinimiser, ← LinearMap.comp_assoc, h, LinearMap.zero_comp]

variable {a b C C₁ : ℝ} (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b)
  (ha : ∀ v : G.lieCSubmodule G.lieInput_of_compactSpace,
    ‖(LieSpace.realForm G.lieInput_of_compactSpace).toWithInner v‖ ≤ a * ‖v‖)
  (hb : ∀ v : G.lieCSubmodule G.lieInput_of_compactSpace,
    ‖v‖ ≤ b * ‖(LieSpace.realForm G.lieInput_of_compactSpace).toWithInner v‖)

omit [ConnectedSpace G.carrier] in
include ha₀ hb₀ ha hb in
/-- **The minimiser of a transverse Bloch field, its gauge parameter and the gradient of it are
bounded in `ℓ²`** (Supplement `S-lem:gauge-parameter`): for `x` a Bloch field of the top lattice off
`ℤq₀`, the norms of `H₁ P_T x`, `φ H₁ P_T x` and `Dφ H₁ P_T x` are at most a constant times
`|H|^{1/2} ‖x‖_∞`, `|H|` the number of the cells. -/
theorem norm_toWithInner_topTransverseMinimiser_le (hC₀ : 0 ≤ C)
    (hC : ∀ x : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1))),
      ‖P.levelLandauMinimiser n m 1 (n + 1) x‖ ≤ C * ‖x‖)
    (hq : q ∉ AddSubgroup.zmultiples q₀) {x : Fin 4 × Site (P.levelSize n m (n + 1)) → 𝔤ᶜ}
    (hx : x ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m (n + 1)))).isotypic (planeWave q)) :
    let s := 2 * a * (C + Scales.gaugeParameterBound * (4 * b * a)) *
      (√(Fintype.card (Site ((P.chainScales n m).cellNum (n + 1)))) * ‖x‖)
    let u := (cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))).extendHom
      (cellForm (Fin 4 × Site (P.levelSize n m 0))) (P.topTransverseMinimiser q₀) x
    let v := (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
      (cellForm (Site (P.levelSize n m 0)))
      (P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) (planeWave q₀) 1 (n + 1)) u
    ‖(cellForm (Fin 4 × Site (P.levelSize n m 0))).toWithInner u‖ ≤ s ∧
      ‖(cellForm (Site (P.levelSize n m 0))).toWithInner v‖ ≤ s ∧
        ‖(cellForm (Fin 4 × Site (P.levelSize n m 0))).toWithInner
          ((cellForm (Site (P.levelSize n m 0))).extendHom
            (cellForm (Fin 4 × Site (P.levelSize n m 0)))
            (P.levelUnitGaugeAction n m 1 (n + 1)) v)‖ ≤ s := by
  intro s u v
  have hgb := Scales.gaugeParameterBound_nonneg
  set K := Scales.gaugeParameterBound * (4 * b * a) with hK
  have hK₀ : 0 ≤ K := by positivity
  set h := √(Fintype.card (Site ((P.chainScales n m).cellNum (n + 1))) : ℝ) with hh
  have hh₀ : 0 ≤ h := Real.sqrt_nonneg _
  have hs₁ : h * (2 * (a * (C * ‖x‖))) ≤ s := by
    have : 0 ≤ 2 * a * K * (h * ‖x‖) := by positivity
    linarith
  have hs₂ : h * (2 * (a * (K * ‖x‖))) ≤ s := by
    have : 0 ≤ 2 * a * C * (h * ‖x‖) := by positivity
    linarith
  have hu := RealForm.norm_toWithInner_extendHom_le
    (cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
    (cellForm (Fin 4 × Site (P.levelSize n m 0))) hC₀
    (P.norm_topTransverseMinimiser_le (q₀ := q₀) hC₀ hC) x
  have hx₂ := RealForm.norm_toWithInner_piLp_le (LieSpace.realForm lie)
    (P.towerBondChart n m (n + 1) le_rfl) ha₀ ha x
  rw [sqrt_card_topBondCell] at hx₂
  have hg := P.norm_extendHom_gaugeParameter_topTransverseMinimiser_le ha₀ hb₀ ha hb hq hx
  rw [mul_add] at hg
  have hφ := RealForm.norm_toWithInner_piLp_le (LieSpace.realForm lie)
    (P.towerChart n m 0 (Nat.zero_le _)) ha₀ ha v
  have hDφ := RealForm.norm_toWithInner_piLp_le (LieSpace.realForm lie)
    (P.towerBondChart n m 0 (Nat.zero_le _)) ha₀ ha
    ((cellForm (Site (P.levelSize n m 0))).extendHom (cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (P.levelUnitGaugeAction n m 1 (n + 1)) v)
  rw [sqrt_card_towerCell] at hφ
  rw [sqrt_card_towerBondCell] at hDφ
  have hL : 0 ≤ ((L : ℝ) ^ (n + 1)) ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · refine (hu.trans (mul_le_mul_of_nonneg_left hx₂ hC₀)).trans (le_trans (le_of_eq ?_) hs₁)
    ring
  · refine hφ.trans (le_trans ?_ hs₂)
    refine mul_le_mul_of_nonneg_left ?_ hh₀
    have := (le_add_of_nonneg_right (mul_nonneg hL (norm_nonneg _))).trans hg
    nlinarith [mul_le_mul_of_nonneg_left this ha₀, mul_nonneg ha₀ (mul_nonneg hK₀ (norm_nonneg x))]
  · refine hDφ.trans (le_trans ?_ hs₂)
    refine mul_le_mul_of_nonneg_left ?_ hh₀
    have := (le_add_of_nonneg_left (mul_nonneg hL (norm_nonneg _))).trans hg
    nlinarith [mul_le_mul_of_nonneg_left this ha₀]

include ha₀ hb₀ ha hb in
/-- **The source on an internal line is bounded by the energy** (Supplement `S-prop:top-level` (c),
the term `H^*K'C_GK'H`): for `x` a Bloch field of the top lattice off `ℤq₀` and `Y` a Bloch field of
the fine lattice of a momentum `p` off `ℤq₀`, `|⟨K'(1, j) H₁ P_T x, Y⟩|` is at most a constant times
`‖j‖_∞ (1 + d(p)⁻¹) |H|^{1/2} ‖x‖_∞ ⟨Y, G⁻¹ Y⟩^{1/2}`, `|H|` the number of the cells. -/
theorem norm_sesqExtend_topSource_le (hC₀ : 0 ≤ C)
    (hC : ∀ x : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1))),
      ‖P.levelLandauMinimiser n m 1 (n + 1) x‖ ≤ C * ‖x‖)
    (hC₁ : ∀ x : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0)),
      ‖x‖ ^ 2 ≤ C₁ * ⟪x, P.levelLandauPrecision n m 1 (n + 1) x⟫)
    (hq : q ∉ AddSubgroup.zmultiples q₀) (hp : p ∉ AddSubgroup.zmultiples q₀)
    (j : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ)
    {x : Fin 4 × Site (P.levelSize n m (n + 1)) → 𝔤ᶜ}
    (hx : x ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m (n + 1)))).isotypic (planeWave q))
    {Y : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ}
    (hY : Y ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m 0))).isotypic (planeWave p)) :
    ‖(cellForm (Fin 4 × Site (P.levelSize n m 0))).sesqExtend
        (innerₗ (LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))))
        ((cellForm (Fin 4 × Site (P.levelSize n m 0))).extendLinear
          ((cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))).extendHom
            (cellForm (Fin 4 × Site (P.levelSize n m 0))) ∘ₗ P.topSource q₀) j x) Y‖ ≤
      4 * √N * ‖j‖ * (2 * a * (C + Scales.gaugeParameterBound * (4 * b * a))) *
          (3 * √C₁ + 8) * (1 + (momentumDist (torusMomentum p))⁻¹) *
        (√(Fintype.card (Site ((P.chainScales n m).cellNum (n + 1)))) * ‖x‖) *
        √(⟪(cellForm (Fin 4 × Site (P.levelSize n m 0))).toWithInner Y,
          (cellForm (Fin 4 × Site (P.levelSize n m 0))).toWithInner
            ((cellForm (Fin 4 × Site (P.levelSize n m 0))).extend
              (P.levelLandauPrecision n m 1 (n + 1)) Y)⟫_ℂ).re := by
  have hgb := Scales.gaugeParameterBound_nonneg
  have hl := LinearMap.congr_fun (congrArg ((cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))
    ).extendHom (cellForm (Site (P.levelSize n m 0))))
      (P.levelLandauParameter_one_comp_topTransverseMinimiser n m (q₀ := q₀))) x
  rw [RealForm.extendHom_comp (e' := cellForm (Fin 4 × Site (P.levelSize n m 0))), map_zero] at hl
  rw [topSource, extendLinear_lcomp_apply _ _ (cellForm (Fin 4 × Site (P.levelSize n m 0)))]
  obtain ⟨hu, hφ, hDφ⟩ := P.norm_toWithInner_topTransverseMinimiser_le ha₀ hb₀ ha hb hC₀ hC hq hx
  have main := P.norm_sesqExtend_topPerturbation_le (q₀ := q₀) (p := p) (by positivity) hC₁ hp j
    hY hu hφ hDφ hl
  with_reducible refine main.trans_eq ?_
  ring

include ha₀ hb₀ ha hb in
/-- **The fibre of the quadratic term at two currents** (Supplement `S-prop:top-level` (c), the term
`H^*K'C_GK'H`): for Bloch currents `j`, `j'` of the momentum `p ∈ ℤq₀` the fibre of
`A(j')^* C_G A(j)` at `q` off `ℤq₀` has the internal momentum `p + q`, off `ℤq₀` as well, and is
bounded by `(1 + d(p + q)⁻¹)²` and the suprema of the currents. -/
theorem norm_blochFibre_topSourceProduct_le (hC₀ : 0 ≤ C)
    (hC : ∀ x : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1))),
      ‖P.levelLandauMinimiser n m 1 (n + 1) x‖ ≤ C * ‖x‖)
    (hC₁ : ∀ x : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0)),
      ‖x‖ ^ 2 ≤ C₁ * ⟪x, P.levelLandauPrecision n m 1 (n + 1) x⟫)
    (hp : p ∈ AddSubgroup.zmultiples q₀) (hq : q ∉ AddSubgroup.zmultiples q₀)
    {j j' : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ}
    (hj : j ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m 0))).isotypic (planeWave p))
    (hj' : j' ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m 0))).isotypic (planeWave p)) :
    ‖LinearMap.toContinuousLinearMap (blochFibre (P.towerBondChart n m (n + 1) le_rfl)
        (P.towerBondChart n m (n + 1) le_rfl) (planeWave q)
        (P.topSourceProduct q₀ j' j))‖ ≤
      b ^ 2 * (4 * √N * ‖j'‖ * (2 * a * (C + Scales.gaugeParameterBound * (4 * b * a))) *
          (3 * √C₁ + 8) * (1 + (momentumDist (torusMomentum (p + q)))⁻¹) *
        (4 * √N * ‖j‖ * (2 * a * (C + Scales.gaugeParameterBound * (4 * b * a))) *
          (3 * √C₁ + 8) * (1 + (momentumDist (torusMomentum (p + q)))⁻¹))) := by
  have hgb := Scales.gaugeParameterBound_nonneg
  have hd : 0 ≤ (momentumDist (torusMomentum (p + q)))⁻¹ := inv_nonneg.2 (momentumDist_nonneg _)
  have hpq : p + q ∉ AddSubgroup.zmultiples q₀ := fun h ↦
    hq ((AddSubgroup.add_mem_cancel_left _ hp).1 h)
  have hw : planeWave (p + q) = planeWave p + planeWave q := map_add planeWaveAddEquiv p q
  have key {k : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ}
      (hk : k ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m 0))).isotypic (planeWave p))
      {x : Fin 4 × Site (P.levelSize n m (n + 1)) → 𝔤ᶜ}
      (hx : x ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m (n + 1)))).isotypic (planeWave q)) := by
    have h := P.extendHom_levelLandauCovariance_mem_isotypic
      (P.extendLinear_topSource_mem_isotypic (q₀ := q₀) hk hx)
    rw [← hw] at h
    exact h
  have hS (k : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ)
      (hk : k ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m 0))).isotypic (planeWave p))
      (x : Fin 4 × Site (P.levelSize n m (n + 1)) → 𝔤ᶜ)
      (hx : x ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m (n + 1)))).isotypic (planeWave q)) :=
    P.norm_sesqExtend_topSource_le ha₀ hb₀ ha hb hC₀ hC hC₁ hq hpq k hx (key hk hx)
  have hS' := hS j' hj'
  replace hS := hS j hj
  simp only [RealForm.extendHom_self, levelLandauCovariance] at hS hS'
  rw [topSourceProduct]
  refine RealForm.norm_blochFibre_adjoint_comp_constrainedCovariance_comp_le
    (LieSpace.realForm lie) (P.towerBondChart n m (n + 1) le_rfl)
    (cellForm (Fin 4 × Site (P.levelSize n m 0)))
    (T := P.levelLandauPrecision n m 1 (n + 1)) (Q := seqComp (P.chainLevelStep n m 1) (n + 1))
    (P.isPositive_levelLandauPrecision_one le_rfl) (isUnit_levelLandauPrecision_one le_rfl)
    (isUnit_averageCovariance_levelLandauPrecision_one le_rfl) (by positivity) (by positivity) hb
    (χ' := planeWave q) (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have h := P.adjoint_extendLinear_topSource_mem_isotypic (q₀ := q₀) hj' (key hj hx)
    rw [hw, neg_add_cancel_left, levelLandauCovariance] at h
    with_reducible exact h
  · with_reducible exact hS x hx
  · with_reducible exact hS' x hx

end Bounds

end ZeroCouplingSetting

end CoreLean.WilsonLoop
