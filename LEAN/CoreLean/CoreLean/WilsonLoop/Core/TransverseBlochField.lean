module

public import CoreLean.WilsonLoop.Core.ChainGaugeParameter
public import CoreLean.WilsonLoop.Core.GaugeParameterMultiplier
public import CoreLean.WilsonLoop.Core.LandauSystemOne
public import CoreLean.WilsonLoop.Core.LevelSplitFormSymbol
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConstrainedMinimiserNorm
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochFibreNorm

/-!
# The transverse part of a Bloch field of the top level

Off the coset `ℤq₀` the projection `P_T = 1 - Q(1)` of the cosets of the plane wave of `q₀` carries
a Bloch field of the top level to one without divergence, and the gauge parameter of the minimiser
of a Bloch field without divergence is bounded in the norm of the supremum.

## Main statements

* `bondDivergence_planeWave_smul`: the divergence of a plane wave.
* `ZeroCouplingSetting.norm_one_sub_cosetLevelRangeProj_one_le`: `P_T` is a contraction in `ℓ²`.
* `ZeroCouplingSetting.bondDivergence_extend_one_sub_cosetLevelRangeProj_one`: `P_T x` has no
  divergence for a Bloch field `x` off `ℤq₀`.
* `ZeroCouplingSetting.norm_extendHom_gaugeParameter_le_of_bondDivergence_eq_zero`: the bound of
  `S-lem:gauge-parameter` for a Bloch field without divergence.

## References

* Supplement `S-lem:gauge-parameter`, `S-prop:top-level` (a), (c), `S-eq:top-split`.
-/

@[expose] public section

open Finset LinearMap Representation CoreLean.MomentumSymbols
open scoped ComplexConjugate Matrix.Norms.L2Operator RealInnerProductSpace Ring

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

/-- **The divergence of a plane wave** with values in a complex vector space
(`bondDivergence_planeWaveField`): it is the plane wave of the amplitude `Σ_μ conj ∂¹_μ(p) z_μ`. -/
theorem bondDivergence_planeWave_smul {K : ℕ} [NeZero K] {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module ℂ V] (q : Site K) (z : Fin 4 → V) (y : Site K) :
    bondDivergence V (fun b ↦ planeWave q b.2 • z b.1) y =
      planeWave q y • ∑ μ, conj (d1sym (momentum q) μ) • z μ := by
  have h (μ : Fin 4) : planeWave q (y - Pi.single μ 1) - planeWave q y =
      planeWave q y * conj (d1sym (momentum q) μ) := by
    rw [← gradientSymbol_planeWave_eq_d1sym]
    simp only [gradientSymbol, sub_eq_add_neg, AddChar.map_add_eq_mul, planeWave_apply_eq_ch,
      map_add, map_neg, map_one, TorusFourier.conj_ch, TorusFourier.ch_neg_left]
    ring
  simp only [bondDivergence_apply, smul_sum, smul_smul, ← sub_smul, h]

namespace ZeroCouplingSetting

open scoped LieSpace TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m j : ℕ}

local notation "lie" => G.lieInput_of_compactSpace

local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm lie) 2

local notation "𝔤ᶜ" => G.lieCSubmodule lie

section Transverse

/-- At `U = 1` the transpose of the gradient of the level `j` is the divergence at the spacing
`L^j`, on the complex fields too. -/
theorem extendHom_adjoint_chainLevelGaugeAction_one (hj : j ≤ n + 1)
    (v : Fin 4 × Site (P.levelSize n m j) → 𝔤ᶜ) :
    (cellForm (Fin 4 × Site (P.levelSize n m j))).extendHom (cellForm (Site (P.levelSize n m j)))
      (P.chainLevelGaugeAction n m 1 j).adjoint v = ((L : ℝ) ^ j)⁻¹ • bondDivergence 𝔤ᶜ v :=
  RealForm.piLp_extendHom_apply_of_comp _ 2 (T := ((L : ℝ) ^ j)⁻¹ • bondDivergence 𝔤ᶜ)
    (fun g a ↦ by
      rw [P.chainLevelGaugeAction_one hj, adjoint_covariantDerivative,
        ofLp_covariantDivergence_one, LinearMap.smul_apply]
      funext b
      rw [Pi.smul_apply, bondDivergence_comp g, Pi.smul_apply, ← map_smul]) v

/-- `D̄ᵀ (1 - D̄ (D̄ᵀD̄ + P₀)⁻¹ D̄ᵀ) = P₀ (D̄ᵀD̄ + P₀)⁻¹ D̄ᵀ` at `U = 1`. -/
theorem adjoint_comp_one_sub_cosetLevelRangeProj_one (hj : j ≤ n + 1)
    (ψ₀ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ) :
    (P.chainLevelGaugeAction n m 1 j).adjoint ∘ₗ
        (1 - P.cosetLevelRangeProj n m (AddMonoidHom.id _) ψ₀ 1 j :
          Module.End ℝ (LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m j)))) =
      (P.levelSiteRep n m (AddMonoidHom.id _) j).realBlochProj ψ₀ (ψ₀.blochPair 0) ∘ₗ
        (P.cosetLevelLaplacian n m (AddMonoidHom.id _) ψ₀ 1 j)⁻¹ʳ ∘ₗ
          (P.chainLevelGaugeAction n m 1 j).adjoint := by
  set D := P.chainLevelGaugeAction n m 1 j
  set P₀ := (P.levelSiteRep n m (AddMonoidHom.id _) j).realBlochProj ψ₀ (ψ₀.blochPair 0)
  set Γ := P.cosetLevelLaplacian n m (AddMonoidHom.id _) ψ₀ 1 j
  have hΓ : (D.adjoint ∘ₗ D + P₀) ∘ₗ Γ⁻¹ʳ = LinearMap.id :=
    Ring.mul_inverse_cancel Γ (P.isUnit_cosetLevelLaplacian_one _ ψ₀ hj)
  refine LinearMap.ext fun x ↦ ?_
  have h := LinearMap.congr_fun hΓ (D.adjoint x)
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply] at h
  change D.adjoint (x - D (Γ⁻¹ʳ (D.adjoint x))) = P₀ (Γ⁻¹ʳ (D.adjoint x))
  rw [map_sub, sub_eq_iff_eq_add', h]

/-- **The fields `P_T x` are transverse off the coset `ℤq₀`** (Supplement `S-prop:top-level` (a)):
if `x` transforms by the plane wave of `q ∉ ℤq₀`, the divergence of `(1 - Q(1)) x` vanishes. -/
theorem bondDivergence_extend_one_sub_cosetLevelRangeProj_one (hj : j ≤ n + 1)
    {q₀ q : Site ((P.chainScales n m).cellNum (n + 1))} (hq : q ∉ AddSubgroup.zmultiples q₀)
    {x : Fin 4 × Site (P.levelSize n m j) → 𝔤ᶜ}
    (hx : x ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m j))).isotypic (planeWave q)) :
    bondDivergence 𝔤ᶜ ((cellForm (Fin 4 × Site (P.levelSize n m j))).extend
      (1 - P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q₀) 1 j) x) = 0 := by
  have hs := isComplexification_siteTranslationRep
    ((P.towerTranslationHom n m j).comp (AddMonoidHom.id _)) lie
  have hb := isComplexification_bondTranslationRep
    ((P.towerTranslationHom n m j).comp (AddMonoidHom.id _)) lie
  have hD := (P.isIntertwiningMap_chainLevelGaugeAction_one (n := n) (m := m)
    (AddMonoidHom.id _) hj).adjoint isUnitary_siteTranslationRep isUnitary_bondTranslationRep
  have hP₀ : (P.levelSiteRep n m (AddMonoidHom.id _) j).IsIntertwiningMap
      (P.levelSiteRep n m (AddMonoidHom.id _) j) ((P.levelSiteRep n m (AddMonoidHom.id _)
        j).realBlochProj (planeWave q₀) ((planeWave q₀).blochPair 0)) :=
    isIntertwiningMap_realBlochProj _ _ _
  have hΓ : (P.levelSiteRep n m (AddMonoidHom.id _) j).IsIntertwiningMap
      (P.levelSiteRep n m (AddMonoidHom.id _) j)
      (P.cosetLevelLaplacian n m (AddMonoidHom.id _) (planeWave q₀) 1 j) :=
    (hD.comp (P.isIntertwiningMap_chainLevelGaugeAction_one (AddMonoidHom.id _) hj)).add hP₀
  have hu := mapsTo_isotypic (hs.isIntertwiningMap_extend hΓ.ringInverse) (planeWave q)
    (mapsTo_isotypic (hb.isIntertwiningMap_extendHom hs hD) (planeWave q) hx)
  obtain ⟨w, hw⟩ := (mem_isotypic_translation_iff_exists_blochWave (P.towerChart n m j hj) _).1 hu
  have h := P.extendHom_adjoint_chainLevelGaugeAction_one hj
    ((cellForm (Fin 4 × Site (P.levelSize n m j))).extend
      (1 - P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q₀) 1 j) x)
  rw [← RealForm.extendHom_self, ← LinearMap.comp_apply, ← RealForm.extendHom_comp,
    P.adjoint_comp_one_sub_cosetLevelRangeProj_one hj,
    RealForm.extendHom_comp (e' := cellForm (Site (P.levelSize n m j))),
    RealForm.extendHom_comp (e' := cellForm (Site (P.levelSize n m j))), LinearMap.comp_apply,
    LinearMap.comp_apply, RealForm.extendHom_self, RealForm.extendHom_self, ← hw,
    (hs.isIntertwiningMap_extend hP₀).apply_blochWave (c' := P.towerChart n m j hj),
    blochFibre_extend_realBlochProj_blochPair_zero _ hs hq, LinearMap.zero_apply, map_zero] at h
  exact ((smul_eq_zero.1 h.symm).resolve_left (inv_ne_zero (P.L_pow_pos j).ne'))

/-- **The transverse projection is a contraction at `U = 1`.** -/
theorem norm_one_sub_cosetLevelRangeProj_one_le (ψ₀ : AddChar (Site ((P.chainScales n m).cellNum
    (n + 1))) ℂ) {j : ℕ} (hj : j ≤ n + 1) (x : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m j))) :
    ‖(1 - P.cosetLevelRangeProj n m (AddMonoidHom.id _) ψ₀ 1 j :
      Module.End ℝ (LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m j)))) x‖ ≤ ‖x‖ := by
  rw [one_sub_cosetLevelRangeProj]
  exact LinearMap.norm_regularisedSchurComplement_one_le
    ((P.isUnitary_levelSiteRep n m _ _).isPositive_realBlochProj _)
    (P.isUnit_cosetLevelLaplacian_one _ ψ₀ hj) x

/-- The transverse part of a Bloch field is a Bloch field. -/
theorem extendHom_one_sub_cosetLevelRangeProj_one_mem_isotypic
    {χ ψ₀ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ}
    {x : Fin 4 × Site (P.levelSize n m (n + 1)) → 𝔤ᶜ}
    (hx : x ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m (n + 1)))).isotypic χ) :
    (cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
        (1 - P.cosetLevelRangeProj n m (AddMonoidHom.id _) ψ₀ 1 (n + 1)) x ∈
      (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m (n + 1)))).isotypic χ :=
  have hb := isComplexification_bondTranslationRep
    ((P.towerTranslationHom n m (n + 1)).comp (AddMonoidHom.id _)) lie
  mapsTo_isotypic (hb.isIntertwiningMap_extendHom hb ((isIntertwiningMap_id _).sub
    (P.isIntertwiningMap_cosetLevelRangeProj_one (AddMonoidHom.id _) ψ₀ le_rfl))) χ hx

end Transverse

/-- **The fields of the level `n + 1` of the tower of one character are the transported plane
waves**. -/
theorem formCast_planeWave_smul_of_mem_isotypic
    {q : Site ((P.chainScales n m).cellNum (n + 1))}
    {x : Fin 4 × Site (P.levelSize n m (n + 1)) → 𝔤ᶜ}
    (hx : x ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m (n + 1)))).isotypic (planeWave q)) :
    formCast 𝔤ᶜ (Scales.cellNum_eq_nn (P.le_chainScales_k m le_rfl))
      (fun b ↦ planeWave q b.2 • x (b.1, 0)) = x := by
  funext b
  have h := congrFun (hx (b.2.cast (Scales.cellNum_eq_nn (P.le_chainScales_k m le_rfl)).symm))
    (b.1, 0)
  rw [formCast_apply]
  refine h.symm.trans ?_
  change x (b.1, P.towerTranslationHom n m (n + 1) _ + 0) = _
  rw [P.towerTranslationHom_apply le_rfl, Scales.cellCentreHom_self, AddMonoidHom.id_apply,
    toAdd_ofAdd, Site.cast_cast, Site.cast_rfl, add_zero]

/-- **The gauge parameter of the minimiser of a transverse Bloch field**
(`norm_extendHom_gaugeParameter_le`, Supplement `S-lem:gauge-parameter`): for a field `x` of the top
level which transforms by a plane wave off the coset `ℤq₀` and has no divergence,
`L^{2(n+1)} (‖φ‖_∞ + ‖Dφ‖_∞) ≤ C ‖x‖_∞` for the gauge parameter `φ` of `H₁ x`. -/
theorem norm_extendHom_gaugeParameter_le_of_bondDivergence_eq_zero
    {q₀ q : Site ((P.chainScales n m).cellNum (n + 1))} (hq : q ∉ AddSubgroup.zmultiples q₀)
    {x : Fin 4 × Site (P.levelSize n m (n + 1)) → 𝔤ᶜ}
    (hx : x ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m (n + 1)))).isotypic (planeWave q))
    (hdiv : bondDivergence 𝔤ᶜ x = 0) :
    ((L : ℝ) ^ (n + 1)) ^ 2 *
      (‖(cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))).extendHom
        (cellForm (Site (P.levelSize n m 0)))
        (P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) (planeWave q₀) 1 (n + 1) ∘ₗ
          P.levelLandauMinimiser n m 1 (n + 1)) x‖ +
      ‖(cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m 0)))
        ((P.levelUnitGaugeAction n m 1 (n + 1) ∘ₗ
          P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) (planeWave q₀) 1 (n + 1)) ∘ₗ
            P.levelLandauMinimiser n m 1 (n + 1)) x‖) ≤
      Scales.gaugeParameterBound * (2 * ‖x‖) := by
  have hz := P.formCast_planeWave_smul_of_mem_isotypic hx
  have h0 := congrFun hdiv (Site.cast (Scales.cellNum_eq_nn (P.le_chainScales_k m le_rfl)) 0)
  rw [← hz, bondDivergence_formCast, Site.cast_cast, Site.cast_rfl] at h0
  have h1 := bondDivergence_planeWave_smul (V := 𝔤ᶜ) q (fun μ ↦ x (μ, 0)) 0
  rw [AddChar.map_zero_eq_one, one_smul] at h1
  have h := P.norm_extendHom_gaugeParameter_le hq (h1.symm.trans h0)
  rw [hz] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) ?_)
  · refine (sum_le_card_nsmul univ _ _ fun μ _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x (μ, 0)) 2).trans_eq ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · exact Scales.gaugeParameterBound_nonneg

end ZeroCouplingSetting

end CoreLean.WilsonLoop
