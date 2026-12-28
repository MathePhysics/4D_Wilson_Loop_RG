module

public import CoreLean.RemP
public import CoreLean.WilsonLoop.Core.SettingSupport
public import CoreLean.WilsonLoop.Core.StepActionDifference
public import CoreLean.WilsonLoop.Core.StepCoordinatesLink
public import CoreLean.WilsonLoop.Core.StepLink

@[expose] public section

/-!
# The remainder of a step is the remainder of the localised action

Core (`BALABAN_CORE.tex`), `eq:fluctuation-weight`, `def:fluctuation-remainder`, the proof of `lem:step-term`: the remainder `𝐏^{(n)}(g_n; A)` of the
density of a step over its Gaussian weight is the function `𝐏^{(n)}` of `prop:localised-action` at the background of the step on its support.

* `HistoryTests.BoundaryChangeStep.coe_gaussForm_eq`: the quadratic form of the step in the terms of the coordinate setting.
* `HistoryTests.BoundaryChangeStep.fluctRemainder_eq`: the two remainders agree.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace
open Lattices SeqDom SequenceIndex SequenceAverages MultiscaleAverages RetainedUnit RetainedGauge RetainedVariational RelativeAverage WalkFamilies

/-- **The form of the unit lattice of a step in the terms of a coordinate setting** (Core, `def:unit-form`): the value of the real form on the Dirichlet
domain at a function on `𝖻^*(Ω_{n+1})` is the real part of `⟨CB, Δ^{(n)}CB⟩`. -/
theorem DomainSeq.unitRealForm_formsOn_eq {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ} {he : e ≤ S.mT}
    {R : ℕ} (D : DomainSeq S e he R) [NeZero R] {n : ℕ} {U : GField G S.size}
    {τ : CoordSetting G (r0 (hS D.toSeqDom) (avgHoloRadius r D.toSeqDom.L)) (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n}
    (hcs : ∀ c, c ∈ τ.cset ↔ c ∈ cO D.toSeqDom n) (hbs : ∀ b ∈ bO D.toSeqDom n, b ∈ τ.bset) (hG : G.LieInput) (hn : n + 1 ≤ S.k)
    (hs : τ.IsUnitFormSetting hn r (U.toConfig.cast (D.size_eq_N0_oldSeq n))
      ((D.stepCoordinateSets n hn).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn))) (ΩD : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT)))
    {T : Finset (Fin 4 × Site (S.L * S.cellNum (n + 1)))} (hT : T ⊆ S.unitStarBonds n hn (D.Ω (n + 1))) (B : T → LieSpace hG) :
    unitRealForm hG ((D.stepData r n hn U.toConfig (current (S.spacing 0 : ℂ) hG U.toConfig)).formsOn hG ΩD) T B =
      (RetainedUnit.unitForm hG D.toSeqDom n ΩD (U.toConfig.cast D.size_eq_N0)
        (current (PairConcrete.aC (oldSeq D.toSeqDom n)) hG (U.toConfig.cast D.size_eq_N0)) τ
        (τ.Cmap (Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn).symm (lieForm hG T B)))).re := by
  have hL := D.isFormLink hcs hbs hG hn hs (current (S.spacing 0 : ℂ) hG U.toConfig) ΩD
  set ee := D.nn_toSeqDom_eq_L_mul_cellNum hn with hee
  set X : Form1 N (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n) := ActStep.formOf (S := D.toSeqDom) ee T B with hX
  have hXc : Form1.cast ee X = lieForm hG T B := ActStep.cast_formOf (S := D.toSeqDom) ee B
  have hX0 : ∀ b ∉ bStarO D.toSeqDom n, X b.1 b.2 = 0 := fun b hb => ActStep.formOf_of_notMem (S := D.toSeqDom) ee B fun hb' => hb (by
    rw [← D.bondsOf_unitStarBonds hn]
    exact hT hb')
  rw [unitRealForm_eq, ← hXc]
  change (((D.stepData r n hn U.toConfig (current (S.spacing 0 : ℂ) hG U.toConfig)).formsOn hG ΩD).form _ _).re = _
  rw [hL.proj X hX0, hL.form _ _ (hL.cmap X hX0) (hL.cmap X hX0), ← two_mul, inv_mul_cancel_left₀ two_ne_zero, unitBil_self,
    D.cast_current_spacing_zero, Form1.cast_cast]
  rfl

namespace HistoryTests.BoundaryChangeStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {eM₁ R₂ : ℕ} {n : ℕ} {ℓ : Label C n}
  {hk : n < C.k} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ)

variable {τ : CoordSetting G (r0 (hS (ℓ.stepSeq S.hLR σ.region).toSeqDom) (avgHoloRadius H.cubeTest.r (ℓ.stepSeq S.hLR σ.region).toSeqDom.L))
    (hS (ℓ.stepSeq S.hLR σ.region).toSeqDom) (ℓ.stepSeq S.hLR σ.region).toSeqDom.mT (ℓ.stepSeq S.hLR σ.region).toSeqDom.k n}

omit [NeZero N] in
/-- The form of the scaled fluctuation is the form of `g_nA` on `𝖻^*(Ω_{n+1})`. -/
theorem lieForm_stepScaledFluct (A : S.unitBonds → LieSpace S.P.hG) :
    lieForm H.cubeTest.hG (ℓ.stepCoordinateSets S.hLR σ.region).starBonds (H.stepScaledFluct ℓ S.hLR σ.region S.g A) =
      lieForm S.P.hG S.unitBonds (S.g • A) := by
  funext μ x
  have hiff : (μ, x) ∈ (ℓ.stepCoordinateSets S.hLR σ.region).starBonds ↔ (μ, x) ∈ S.unitBonds := by rw [ℓ.starBonds_stepCoordinateSets S.hLR σ.region]
  by_cases h : (μ, x) ∈ S.unitBonds
  · rw [lieForm_apply_of_mem _ (hiff.2 h), lieForm_apply_of_mem _ h]
    rfl
  · rw [lieForm_apply_of_notMem _ (hiff.not.2 h), lieForm_apply_of_notMem _ h]

/-- **The quadratic form of a step in the terms of the setting** (Core, `def:unit-form`, `eq:step-gaussian`): `g_n²⟨A, Γ A⟩ = ⟨C(g_nA), Δ^{(n)} C(g_nA)⟩`
with the form of the unit lattice on the Dirichlet domain at the background on the support, which is real there. -/
theorem coe_gaussForm_eq (hset : τ.IsUnitFormSetting hk H.cubeTest.r (S.supportBackground.toConfig.cast ((ℓ.stepSeq S.hLR σ.region).size_eq_N0_oldSeq n))
      ((ℓ.stepCoordinateSets S.hLR σ.region).cast (ℓ.stepSeq S.hLR σ.region).toSeqDom_L.symm ((ℓ.stepSeq S.hLR σ.region).cellNum_eq_nn hk)))
    (hcs : ∀ c, c ∈ τ.cset ↔ c ∈ cO (ℓ.stepSeq S.hLR σ.region).toSeqDom n) (hbs : ∀ b ∈ bO (ℓ.stepSeq S.hLR σ.region).toSeqDom n, b ∈ τ.bset)
    (A : S.unitBonds → LieSpace S.P.hG)
    (him : (RetainedUnit.unitForm S.P.hG (ℓ.stepSeq S.hLR σ.region).toSeqDom n S.ΩD (S.supportBackground.toConfig.cast (ℓ.stepSeq S.hLR σ.region).size_eq_N0)
      (current (PairConcrete.aC (oldSeq (ℓ.stepSeq S.hLR σ.region).toSeqDom n)) S.P.hG
        (S.supportBackground.toConfig.cast (ℓ.stepSeq S.hLR σ.region).size_eq_N0)) τ (τ.Cmap (S.fluctForm A))).im = 0) :
    ((S.g ^ 2 * S.gaussForm A : ℝ) : ℂ) =
      RetainedUnit.unitForm S.P.hG (ℓ.stepSeq S.hLR σ.region).toSeqDom n S.ΩD (S.supportBackground.toConfig.cast (ℓ.stepSeq S.hLR σ.region).size_eq_N0)
        (current (PairConcrete.aC (oldSeq (ℓ.stepSeq S.hLR σ.region).toSeqDom n)) S.P.hG
          (S.supportBackground.toConfig.cast (ℓ.stepSeq S.hLR σ.region).size_eq_N0)) τ (τ.Cmap (S.fluctForm A)) := by
  have h1 : S.g ^ 2 * S.gaussForm A = S.gaussForm (S.g • A) := by
    rw [QuadraticMap.map_smul, pow_two, smul_eq_mul]
  have hT : S.unitBonds ⊆ C.unitStarBonds n hk ((ℓ.stepSeq S.hLR σ.region).Ω (n + 1)) := by
    rw [Label.stepSeq_Ω_succ]
    exact subset_rfl
  have h2 := (ℓ.stepSeq S.hLR σ.region).unitRealForm_formsOn_eq hcs hbs S.P.hG hk hset S.ΩD hT (S.g • A)
  rw [← S.lieForm_stepScaledFluct A] at h2
  rw [h1]
  exact (congrArg Complex.ofReal h2).trans (Complex.ext rfl him.symm)

/-- **The settings of a step on its support** (Core, `def:step-setting`(iii)): let the background of the step on the support `W` be regular with the
constant `α`, and let `τ` be a coordinate setting on `𝖼(Ω_{n+1})` whose reference field is the average of the background on the support. Then `τ` is a
setting for the unit form at the background on the support and at the background of the torus. -/
theorem isUnitFormSetting_backgrounds (hR₂ : 2 ≤ R₂) {α : ℝ} (hα : 0 ≤ α) (hc : α ≤ regAvgSmallConst G H.cubeTest.r C.L)
    (hU : SupportField.restrict S.W.sites S.background ∈ regularFields (ℓ.stepSeq S.hLR σ.region) S.W.sites H.cubeTest.hG α)
    (hcs : ∀ c, c ∈ τ.cset ↔ c ∈ cO (ℓ.stepSeq S.hLR σ.region).toSeqDom n)
    (hV : τ.Vref = averaged (ℓ.stepSeq S.hLR σ.region).toSeqDom (S.supportBackground.toConfig.cast (ℓ.stepSeq S.hLR σ.region).size_eq_N0) n) :
    τ.IsUnitFormSetting hk H.cubeTest.r (S.supportBackground.toConfig.cast ((ℓ.stepSeq S.hLR σ.region).size_eq_N0_oldSeq n))
        ((ℓ.stepCoordinateSets S.hLR σ.region).cast (ℓ.stepSeq S.hLR σ.region).toSeqDom_L.symm ((ℓ.stepSeq S.hLR σ.region).cellNum_eq_nn hk)) ∧
      τ.IsUnitFormSetting hk H.cubeTest.r (S.background.toConfig.cast ((ℓ.stepSeq S.hLR σ.region).size_eq_N0_oldSeq n))
        ((ℓ.stepCoordinateSets S.hLR σ.region).cast (ℓ.stepSeq S.hLR σ.region).toSeqDom_L.symm ((ℓ.stepSeq S.hLR σ.region).cellNum_eq_nn hk)) := by
  have hM : 2 ≤ R₂ * C.L ^ eM₁ := hR₂.trans (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))
  have hΩ : ∀ j, 1 ≤ j → (ℓ.stepSeq S.hLR σ.region).Ω j ⊆ S.W.sites := fun j hj ↦ ((ℓ.stepSeq S.hLR σ.region).Ω_anti hj).trans S.W.Ω_one_subset
  have h1 := (ℓ.stepSeq S.hLR σ.region).isUnitFormSetting_of_support H.cubeTest.hr H.cubeTest.hG C.two_mul_L_le_mul_pow_eM hα hc hU (hΩ n) hk τ hcs hV
  refine ⟨h1, DomainSeq.isUnitFormSetting_congr _ H.cubeTest.hr hk (hΩ _ (Nat.le_add_left _ _)) (fun c hc' ↦
    S.W.bondCells_subset_sites C.two_mul_L_le_mul_pow_eM hM hk (Nat.le_add_left _ _) le_rfl hc') (fun b hb ↦ ?_) (fun c hc' ↦ (hcs c).1 hc') h1⟩
  exact SupportField.extend_of_mem _ _ hb

/-- **The remainder of a step from the identity of the weight** (Core, `eq:fluctuation-weight`): if the difference of the actions, the gauge-fixing
function, the Jacobian, and the quadratic form are given in the terms of the setting, the remainder is the function `𝐏` of the identity. -/
theorem fluctRemainder_eq_of (hg : S.g ≠ 0) {A : S.unitBonds → LieSpace S.P.hG} {a gf J q P : ℂ}
    (ha : action (S.oldBackground A).toConfig - action S.background.toConfig = a) (hgf : ((S.gaugeFixing A : ℝ) : ℂ) = gf)
    (hJ : ((Real.log (S.jacobianRatio A) : ℝ) : ℂ) = J) (hq : ((S.g ^ 2 * S.gaussForm A : ℝ) : ℂ) = q)
    (h : -((S.g : ℂ) ^ 2)⁻¹ * (a + gf) + J = -(1 / 2) * ((S.g : ℂ) ^ 2)⁻¹ * q + P) : S.fluctRemainder A = P := by
  have hg2 : ((S.g : ℂ) ^ 2) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 hg)
  have h2 : ((S.g : ℂ) ^ 2)⁻¹ * q = (S.gaussForm A : ℂ) := by
    rw [← hq, Complex.ofReal_mul, Complex.ofReal_pow, inv_mul_cancel_left₀ hg2]
  rw [mul_assoc, h2] at h
  rw [fluctRemainder, ha, hgf, hJ, Complex.ofReal_inv, Complex.ofReal_pow]
  linear_combination h

end HistoryTests.BoundaryChangeStep

end WilsonLoop

end CoreLean

end
