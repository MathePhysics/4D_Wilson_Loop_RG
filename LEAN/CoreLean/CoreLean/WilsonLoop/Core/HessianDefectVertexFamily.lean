module

public import CoreLean.WilsonLoop.Core.CurrentBracketVertices
public import CoreLean.WilsonLoop.Core.HessianCovariantDerivativeConstantField
public import CoreLean.WilsonLoop.Core.HessianDefectSymbols
public import CoreLean.WilsonLoop.Core.TorusSymbolUnique

/-!
# The vertex families of `𝐇 D = ½ ⁅J, ·⁆ (D + 2ι)`

Supplement `S-prop:bare-polarisation`, Step 2 ("`𝐇 D = 𝒩_U(J)`"), `S-eq:hessian-defect`,
`S-eq:vertex-symbols`, `S-sec:symbols` ("Symbols").  Along `U = e^{ib}` on every torus,
`𝐇(U) D_U = ½ ⁅J(U), ·⁆ ∘ (D_U + 2ι)` (`levelHessian_comp_covariantDerivative_eq_lieL2`): the
family `b ↦ 𝐇(e^{ib}) D_{e^{ib}}` is the composite of the bracket family
`b ↦ ½ ⁅J(e^{ib}), ·⁆` (`bareCurrentBracketFamily`, whose vertices have the symbols
`bareCurrentBracketSymbols` by `hasVertexSymbols_bareCurrentBracketFamily`) and of
`b ↦ D_{e^{ib}} + 2ι`.  Its vertices therefore have two symbols: those of the Leibniz rules for
`𝐇` and `D`, and those for the bracket family and `D + 2ι` (`HasVertexSymbolsAlong.comp`).  Both
are trigonometric polynomials, and a symbol of a family continuous everywhere is unique
(`IsTorusSymbolAlong.eq_of_weaklyContDiff`), so the two agree: this is the symbol form of
`S-eq:hessian-defect` (`bareLevelHessianSymbols_comp_bareCovariantDerivativeSymbols`).

## Main statements

* `isVertexFamily_bareCovariantEndSumFamily`: `b ↦ D_{e^{ib}} + 2ι` is a vertex family with the
  symbols `bareCovariantEndSumSymbols`.
* `bareLevelHessianFamily_comp_bareCovariantDerivativeFamily_eq`: `𝐇 D = ½ ⁅J, ·⁆ (D + 2ι)` along
  `b ↦ e^{ib}`.
* `bareLevelHessianSymbols_comp_bareCovariantDerivativeSymbols`: the symbols of `𝐇 D` are those of
  `½ ⁅J, ·⁆ (D + 2ι)`.

## References

* Supplement `S-prop:bare-polarisation` (Step 2), `S-eq:hessian-defect`, `S-eq:vertex-symbols`,
  `S-sec:symbols` ("Symbols").
* Core `def:current`, `lem:current-expansion`(i).
-/

@[expose] public section

open Filter Representation CoreLean.MomentumSymbols
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-! ### The reading of a `0`-form at the base points of the bonds -/

/-- **The complex extension of a pull-back of the `𝔤`-valued functions is the pull-back of the
`𝔤^c`-valued functions.** -/
theorem extendHom_funLeftL2 {ι κ : Type*} (f : κ → ι) :
    (RealForm.piLp (fun _ : ι ↦ LieSpace.realForm hG) 2).extendHom
      (RealForm.piLp (fun _ : κ ↦ LieSpace.realForm hG) 2) (LieSpace.funLeftL2 hG f) =
      LinearMap.funLeft ℂ (G.lieCSubmodule hG) f :=
  (RealForm.eq_extendHom_of_incl _ _ fun a ↦ funext fun k ↦ by
    simp [RealForm.piLp_incl_apply]).symm

/-- **The reading at the base points commutes with the translations**: `(g · λ)(b_-) = g · λ(b_-)`
on the bonds `b`. -/
theorem isIntertwiningMap_funLeftL2_snd {K : ℕ} {H : Type*} [AddCommGroup H] (φ : H →+ Site K) :
    (siteTranslationRep φ hG).IsIntertwiningMap (bondTranslationRep φ hG)
      (LieSpace.funLeftL2 hG (Prod.snd : Fin 4 × Site K → Site K)) :=
  ⟨fun _ _ ↦ by ext ⟨μ, x⟩ : 1; simp⟩

/-- **The symbol of the reading at the base points** is `u ↦ (μ ↦ u)`, on every torus: the fibre
of `ι = id ∘ (f ↦ f ∘ Prod.snd)` is that of the identity of the `1`-forms
(`blochFibre_comp_funLeft_snd`, `blochFibre_id`). -/
theorem isTorusSymbolOf_blochFibre_extendHom_funLeftL2_snd
    [TopologicalSpace ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))] :
    IsTorusSymbolOf {0} (fun (K : ℕ+) q' (_ : Site K) ↦
      blochFibre (AddAction.FundamentalChart.self (Site K))
        ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4)) (planeWave q')
        ((RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2).extendHom
          (RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
          (LieSpace.funLeftL2 hG (Prod.snd : Fin 4 × Site K → Site K))))
      fun _ _ ↦ LinearMap.funLeft ℂ (G.lieCSubmodule hG) (Prod.snd : Fin 4 × Unit → Unit) := by
  refine (IsTorusSymbolAlong.const {0} _).congr (fun K q' q ↦ ?_) fun _ _ ↦ rfl
  rw [extendHom_funLeftL2, show LinearMap.funLeft ℂ (G.lieCSubmodule hG)
      (Prod.snd : Fin 4 × Site K → Site K) =
        LinearMap.id ∘ₗ LinearMap.funLeft ℂ _ Prod.snd from rfl,
    blochFibre_comp_funLeft_snd, blochFibre_id]
  rfl

/-! ### The family `D + 2ι` -/

/-- **`b ↦ D_{e^{ib}} + 2ι` is a vertex family** with the symbols `bareCovariantEndSumSymbols`:
`D` is a vertex family (`isVertexFamily_bareCovariantDerivativeFamily`), and `2ι` commutes with
the translations and has the symbol `2 (u ↦ (μ ↦ u))` (`IsVertexFamilyAlong.add_const`). -/
theorem isVertexFamily_bareCovariantEndSumFamily [NeZero N]
    [TopologicalSpace ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ
      ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))] :
    IsVertexFamily (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ siteTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K _ b ↦ bareCovariantDerivativeFamily hG (K := K) b + LinearMap.toContinuousLinearMap
        ((2 : ℝ) • LieSpace.funLeftL2 hG (Prod.snd : Fin 4 × Site K → Site K)))
      (bareCovariantEndSumSymbols hG) := by
  have := IsModuleTopology.toContinuousSMul ℂ
    ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))
  refine (isVertexFamily_bareCovariantDerivativeFamily hG).add_const
    (fun K _ ↦ ⟨fun g f ↦ ?_⟩) (((isTorusSymbolOf_blochFibre_extendHom_funLeftL2_snd hG).const_smul
      (2 : ℂ)).congr (fun K q' q ↦ ?_) fun _ _ ↦ rfl)
  · ext ⟨μ, x⟩ : 1
    simp
  · rw [LinearMap.coe_toContinuousLinearMap, map_smul, ← blochFibre_smul]
    congr 1

/-! ### `𝐇 D` along `b ↦ e^{ib}` -/

/-- **`𝐇 D = ½ ⁅J, ·⁆ (D + 2ι)` along `b ↦ e^{ib}`** on every torus
(`levelHessian_comp_covariantDerivative_eq_lieL2` at the configurations `e^{ib}`, which have
their values in `G` and in `G^c`). -/
theorem bareLevelHessianFamily_comp_bareCovariantDerivativeFamily_eq [NeZero N] {K : ℕ} [NeZero K]
    (b : Fin 4 × Site K → LieSpace hG) :
    (bareLevelHessianFamily hG b).comp (bareCovariantDerivativeFamily hG b) =
      (bareCurrentBracketFamily hG b).comp (bareCovariantDerivativeFamily hG b +
        LinearMap.toContinuousLinearMap
          ((2 : ℝ) • LieSpace.funLeftL2 hG (Prod.snd : Fin 4 × Site K → Site K))) := by
  have h := levelHessian_comp_covariantDerivative_eq_lieL2 hG (GField.isGField_toConfig _)
    (toConfig_expField_mem_complexified hG b)
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simpa [bareFamily, bareMapFamily, bareCurrentBracketFamily, covariantEndSum] using
    LinearMap.congr_fun h f

/-- **The symbols of the bracket family are smooth**: trigonometric polynomials. -/
theorem isContDiff_bareCurrentBracketSymbols {n : WithTop ℕ∞} :
    (bareCurrentBracketSymbols hG).IsContDiff n := by
  have hm (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (hq : ContDiff ℝ n q) (μ ν : Fin 4) :
      ContDiff ℝ n fun p ↦ scalarStencilSymbol hessShift hessCoeff (q p) μ ν := by
    simp only [scalarStencilSymbol_apply]
    fun_prop
  have hB (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (hq : ContDiff ℝ n q) (ν X) : WeaklyContDiff ℂ n fun p ↦
        (2 : ℂ)⁻¹ • bondBracketSymbol hG (scalarStencilSymbol hessShift hessCoeff (q p)) ν X := by
    simp only [bondBracketSymbol, Finset.smul_sum, smul_smul]
    exact WeaklyContDiff.sum fun μ _ ↦
      ContDiff.weaklyContDiff_smul_const (contDiff_const.mul (hm q hq μ ν)) _
  refine ⟨?_, fun ν X ↦ ?_, fun μ X ↦ ?_, fun _ _ _ ↦ ?_⟩
  · exact weaklyContDiff_const 0
  · exact hB Prod.snd contDiff_snd ν X
  · exact hB (fun x ↦ -x.2) contDiff_snd.neg μ X
  · exact weaklyContDiff_const 0

open scoped LinearMap.ModuleTopology in
/-- **The symbols of `𝐇 D` are those of `½ ⁅J, ·⁆ (D + 2ι)`** (Supplement
`S-prop:bare-polarisation`, Step 2: "`𝐇 D = 𝒩_U(J)`"; `S-eq:hessian-defect`): along `U = e^{ib}`,
the Leibniz rules for `𝐇 D` and for the bracket with the current after `D + 2ι` give the same
symbols.  The two families are equal on every torus
(`bareLevelHessianFamily_comp_bareCovariantDerivativeFamily_eq`), so their vertices have the same
fibres, of which both are symbols (`IsVertexFamilyAlong.comp`, `HasVertexSymbolsAlong.comp`);
both are trigonometric polynomials (`VertexSymbols.IsContDiff.comp`), hence equal
(`IsTorusSymbolAlong.eq_of_weaklyContDiff`).  At `b = 0` both symbols vanish
(`hessianSymbol_comp_forwardDifferenceSymbol`).  For `N = 0` both sides vanish, `𝔤^c` being
`0`. -/
theorem bareLevelHessianSymbols_comp_bareCovariantDerivativeSymbols :
    (bareLevelHessianSymbols hG).comp (bareCovariantDerivativeSymbols hG) =
      (bareCurrentBracketSymbols hG).comp (bareCovariantEndSumSymbols hG) := by
  rcases eq_or_ne N 0 with rfl | hN
  · exact VertexSymbols.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  have : NeZero N := ⟨hN⟩
  have hHD := (isVertexFamily_bareLevelHessianFamily hG).comp
    (isVertexFamily_bareCovariantDerivativeFamily hG)
  have hE := isVertexFamily_bareCovariantEndSumFamily hG
  have hM₀ : IsTorusSymbolOf {0} (fun (K : ℕ+) q' (_ : Site K) ↦
      blochFibre ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
        ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4)) (planeWave q')
        ((RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2).extendHom
          (RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
          (bareCurrentBracketFamily hG (K := K) 0 : _ →ₗ[ℝ] _)))
      fun p' _ ↦ (bareCurrentBracketSymbols hG).f₀ p' :=
    (IsTorusSymbolAlong.const {0} 0).congr (fun K q' q ↦ by
      rw [bareCurrentBracketFamily_zero, ContinuousLinearMap.toLinearMap_zero, map_zero,
        blochFibre_zero])
      fun _ _ ↦ rfl
  have hME := HasVertexSymbolsAlong.comp hE.isComplexification_left hE.isComplexification_right
    hE.isCovariantNear hE.contDiffAt
    (.of_forall fun K _ ↦ (analyticAt_bareCurrentBracketFamily hG (K := K)).contDiffAt)
    hE.symbol_zero hM₀
    hE.hasVertexSymbols (hasVertexSymbols_bareCurrentBracketFamily hG)
  simp_rw [← bareLevelHessianFamily_comp_bareCovariantDerivativeFamily_eq] at hME
  obtain ⟨h₁, h₁', h₂⟩ := hHD.hasVertexSymbols
  obtain ⟨k₁, k₁', k₂⟩ := hME
  have hc := ((isContDiff_bareLevelHessianSymbols hG).comp
    (isContDiff_bareCovariantDerivativeSymbols hG) (n := 0))
  have hc' := ((isContDiff_bareCurrentBracketSymbols hG).comp
    (isContDiff_bareCovariantEndSumSymbols hG) (n := 0))
  refine VertexSymbols.ext (funext fun p' ↦ ?_) (funext fun p' ↦ funext fun p ↦ funext fun ν ↦
    funext fun X ↦ ?_) (funext fun p' ↦ funext fun p ↦ funext fun μ ↦ funext fun X ↦ ?_)
    (funext fun p' ↦ funext fun p ↦ funext fun μ ↦ funext fun ν ↦ funext fun X ↦ ?_)
  · simp [hessianSymbol_comp_forwardDifferenceSymbol]
  · exact congrFun (congrFun ((h₁ ν X).eq_of_weaklyContDiff (k₁ ν X) (hc.weaklyContDiff_s₁ ν X)
      (hc'.weaklyContDiff_s₁ ν X)) p') p
  · exact congrFun (congrFun ((h₁' μ X).eq_of_weaklyContDiff (k₁' μ X)
      (hc.weaklyContDiff_s₁' μ X) (hc'.weaklyContDiff_s₁' μ X)) p') p
  · exact congrFun (congrFun ((h₂ μ ν X).eq_of_weaklyContDiff (k₂ μ ν X)
      (hc.weaklyContDiff_s₂ μ ν X) (hc'.weaklyContDiff_s₂ μ ν X)) p') p

end CoreLean.WilsonLoop
