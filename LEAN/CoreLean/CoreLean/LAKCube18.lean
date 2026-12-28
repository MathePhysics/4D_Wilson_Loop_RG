module

public import CoreLean.ScaleCubes
public import CoreLean.LIIu
public import CoreLean.BGA5
public import CoreLean.WilsonLoop.Lattice.PlaqIn
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

/-! # The representatives of the cubes of the step at the critical pair of a chart of `lem:layer-pair`

BALABAN_CORE.tex, `lem:layer-pair`(iv), as `VpairQ_fourth_layer` uses it: for a chart `d` of the restriction to `Y` and
a good cube `□` of the step `n + 1` with `□₀ ⊂ Y^{∼−2}`, the restriction of the critical pair of `d` to `□₀`, with the
real part `U₀` of `d` and its form, is a representative (`CubePairRep`) with the constants `(2C_dl(α₀ + α₁), C_dlα₁)`, and
the derived configuration of the restriction is the transform of the critical configuration by a gauge transformation
which is `1` at the determining points (`cube_inputs_layer`). These are the hypotheses `hq`, `hder` of
`hKC_grid_cube` at `U_c = d.critical`, `U₀ = d.U₀`, `F = d.field`, with the gauge constants `(2C_dl(α₀ + α₁), C_dlα₁)`.
* `kcube_smallness`: the four smallness conditions of `hKC_grid_cube` at these gauge constants from
  `L^{m_M}(α_{l,0} + α_{l,1}) ⩽ δ` and `η ⩽ δ'`, `δ`, `δ'` depending on the constants and on `min{α₀, α₁}` of the
  regular terms only (the order of the choices).
* `cube_inputs_layer`, `kcube_smallness`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages BlockFormDirichlet WalkLocal StepCubes

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **The representatives of the cubes of the step at the critical pair of a chart** (see the module documentation). -/
theorem cube_inputs_layer (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ (cdl Cdl : ℝ), cdl = (layerPair_ItoV_R G hG hGc hconn R₀ hR₀ P₀ hP₀).choose ∧ Cdl = (layerPair_ItoV_R G hG hGc hconn R₀ hR₀ P₀ hP₀).choose_spec.choose ∧ 0 < cdl ∧ 0 < Cdl ∧
    ∀ (S : SeqDom) (n : ℕ) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      (hn : n < S.k) → S.Ω (n + 2) = ∅ →
      (h27 : 27 ≤ S.R) → (hmc : Q.mc ≤ S.mM) → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ Y : Set (Tor (ellT S.L S.mT)), IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y →
    let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' Y
    ∀ α₀ α₁ : ℝ, 0 < α₀ → 0 < α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ cdl →
    ∀ (U V : SupportedConfig TY Yf N) (A' : supportBondSet TY Yf → Mat),
      (∀ b, U b ∈ G.carrier) → (∀ b, A' b ∈ G.lieC) → V = supportMove U A' →
      (∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' (Y ∩ S.Ω i)) μ ν x →
        hs ((plaq (supportedConfigValue TY Yf U) μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k i) ^ 2) →
      (∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf, b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' (Y ∩ S.Ω i)) →
        sp S.L S.k i * ‖A' b‖ ≤ α₁) →
    ∀ (d : SupportChart hG SY Q.P Q.m₁_le Y U V) (k : Fin 4 → Fin (stepQ S n)), IsGood S n k →
      cube0 S n k ⊆ tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y →
      CubePairRep Q (n + 1) (Nat.succ_le_of_lt hn) (cube0 S n k) (2 * Cdl * (α₀ + α₁)) (Cdl * α₁)
          (restrictPair S (cube0 S n k) d.critical (current (aC S) hG d.critical))
          (restrictSupport S (fineSet S (cube0 S n k)) (supportedConfigValue TY Yf d.U₀))
          (restrictForm S (cube0 S n k) d.field) ∧
        ∃ g : Site (SequenceAverages.N0 S) → Matˣ,
          (∀ y : BPt (derivedSeq S hG Q.P Q.mc (n + 1) (Nat.succ_le_of_lt hn) Q.mc_le (cube0 S n k)),
            g (crd S 0 y.val.2) = 1) ∧
          ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
            derivedMinimiser S hG Q.P Q.mc (n + 1) (Nat.succ_le_of_lt hn) Q.mc_le Q.m₁_le (cube0 S n k)
                (supportedConfigValue TY Yf d.U₀) d.critical μ x = (d.critical.gauge g) μ x := by
  have hLPs := (layerPair_ItoV_R G hG hGc hconn R₀ hR₀ P₀ hP₀).choose_spec.choose_spec
  refine ⟨_, _, rfl, rfl, hLPs.1, hLPs.2.1, ?_⟩
  have hLP := hLPs.2.2
  intro S n Q hSL hSame hϱ hn hΩ2 h27 hmc hM Y hY SY TY Yf α₀ α₁ hα₀ hα₁ hsmall U V A' hUG hA'l hV hPl hA0 d k hk h0
  obtain ⟨-, -, -, hIV, -⟩ := hLP S n Q hSL hSame hϱ hn hΩ2 h27 hmc hM Y hY _ (RetainedSmallField.layerSupport_self _ _) α₀ α₁ hα₀ hα₁ hsmall U V A' hUG hA'l hV
    hPl hA0
  obtain ⟨h1, h2, -⟩ := hIV (n + 1) (by omega) le_rfl (Nat.succ_le_of_lt hn) _ (isScaleCube_stepCube S n k) hk h0 d
  exact ⟨h1, h2⟩

/-- **The smallness of `hKC_grid_cube` from the smallness of the layer constants and of the field**: with the gauge
constants `α₀ = 2C_dl(α_{l,0} + α_{l,1})`, `α₁ = C_dlα_{l,1}` of `cube_inputs_layer` and `x = L^{m_M}(α_{l,0} + α_{l,1})`,
the conditions `L^{m_M}(α₀ + α₁) ⩽ c₀`, `16C₁₇L^{m_M}(α₀ + α₁) ⩽ 1`, and `C(η + C₁₇L^{m_M}α₀) ⩽ 1` hold once
`x ⩽ min{c₀/(3C_dl), 1/(48C_dl(C₁₇ + 1)), 1/(4CC_dl(C₁₇ + 1))}` and `η ⩽ 1/(2C)`. The bounds do not involve the radii
of the regular terms. -/
theorem kcube_smallness {c₀ Cct Cdl C₁₇ Lm αl₀ αl₁ η : ℝ} (hc₀ : 0 < c₀) (hCct : 0 < Cct) (hCdl : 0 < Cdl)
    (hC₁₇ : 0 ≤ C₁₇) (hLm : 0 ≤ Lm) (hαl₀ : 0 ≤ αl₀) (hαl₁ : 0 ≤ αl₁)
    (hx : Lm * (αl₀ + αl₁) ≤ min (c₀ / (3 * Cdl)) (min (1 / (48 * Cdl * (C₁₇ + 1)))
      (1 / (4 * Cct * Cdl * (C₁₇ + 1)))))
    (hη : η ≤ 1 / (2 * Cct)) :
    Lm * (2 * Cdl * (αl₀ + αl₁) + Cdl * αl₁) ≤ c₀ ∧
      16 * (C₁₇ * (Lm * (2 * Cdl * (αl₀ + αl₁) + Cdl * αl₁))) ≤ 1 ∧
      Cct * (η + C₁₇ * Lm * (2 * Cdl * (αl₀ + αl₁))) ≤ 1 := by
  set x := Lm * (αl₀ + αl₁) with hxdef
  have hx0 : 0 ≤ x := mul_nonneg hLm (add_nonneg hαl₀ hαl₁)
  have hC1 : 0 < C₁₇ + 1 := by linarith only [hC₁₇]
  -- `L^{m_M}(α₀ + α₁) ⩽ 3C_dl x`
  have hLα : Lm * αl₁ ≤ x := mul_le_mul_of_nonneg_left (by linarith only [hαl₀]) hLm
  have hA : Lm * (2 * Cdl * (αl₀ + αl₁) + Cdl * αl₁) ≤ 3 * Cdl * x := by
    have e : Lm * (2 * Cdl * (αl₀ + αl₁) + Cdl * αl₁) = 2 * Cdl * x + Cdl * (Lm * αl₁) := by rw [hxdef]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hLα hCdl.le
    linarith only [this]
  have hx1 : x ≤ c₀ / (3 * Cdl) := hx.trans (min_le_left _ _)
  have hx2 : x ≤ 1 / (48 * Cdl * (C₁₇ + 1)) := hx.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hx3 : x ≤ 1 / (4 * Cct * Cdl * (C₁₇ + 1)) := hx.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hb1 : 3 * Cdl * x ≤ c₀ := by
    rw [le_div_iff₀ (by positivity)] at hx1
    linarith only [hx1]
  have hb2 : 48 * Cdl * (C₁₇ + 1) * x ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hx2
    linarith only [hx2]
  have hb3 : 4 * Cct * Cdl * (C₁₇ + 1) * x ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hx3
    linarith only [hx3]
  have hb4 : 2 * Cct * η ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hη
    linarith only [hη]
  -- `C₁₇ ⩽ C₁₇ + 1`
  have hCx : C₁₇ * (3 * Cdl * x) ≤ (C₁₇ + 1) * (3 * Cdl * x) :=
    mul_le_mul_of_nonneg_right (by linarith only) (by positivity)
  have hCx2 : Cct * (C₁₇ * (2 * Cdl * x)) ≤ Cct * ((C₁₇ + 1) * (2 * Cdl * x)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only) (by positivity)) hCct.le
  have hCA : C₁₇ * (Lm * (2 * Cdl * (αl₀ + αl₁) + Cdl * αl₁)) ≤ C₁₇ * (3 * Cdl * x) :=
    mul_le_mul_of_nonneg_left hA hC₁₇
  have e2 : Cct * (η + C₁₇ * Lm * (2 * Cdl * (αl₀ + αl₁))) = Cct * η + Cct * (C₁₇ * (2 * Cdl * x)) := by
    rw [hxdef]; ring
  have e3 : Cct * ((C₁₇ + 1) * (2 * Cdl * x)) = (4 * Cct * Cdl * (C₁₇ + 1) * x) / 2 := by ring
  have e4 : (C₁₇ + 1) * (3 * Cdl * x) = (48 * Cdl * (C₁₇ + 1) * x) / 16 := by ring
  refine ⟨hA.trans hb1, by linarith only [hCA, hCx, e4, hb2], ?_⟩
  rw [e2]; linarith only [hCx2, e3, hb3, hb4]

end RetainedSmallField
end CoreLean
