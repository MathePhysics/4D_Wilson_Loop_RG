module

import CoreLean.KindSeminorm
import CoreLean.RetainedLinearisingPairNorms
import CoreLean.WilsonLoop.Core.QuadraticTransposeBound
public import CoreLean.WilsonLoop.Core.TwoRunParameterFieldReal
public import CoreLean.WilsonLoop.Core.TwoRunFieldA
import CoreLean.WilsonLoop.Core.TwoRunCurrentPairing
import CoreLean.WilsonLoop.Core.TwoRunCurrentTranspose
import CoreLean.WilsonLoop.Core.TwoRunFlatGauge
import CoreLean.WilsonLoop.Core.TwoRunGradientForce
import CoreLean.WilsonLoop.Core.TwoRunOperatorDefects
import CoreLean.WilsonLoop.Core.TwoRunQuadraticDefect
public import CoreLean.WilsonLoop.Core.TwoRunQuadraticResponse
public import CoreLean.WilsonLoop.Core.TwoRunResidualBound
import CoreLean.WilsonLoop.Core.TwoRunResidualData
import CoreLean.WilsonLoop.Core.TwoRunResponseSamples
public import CoreLean.WilsonLoop.Core.TwoRunShiftedConditions
import CoreLean.WilsonLoop.Core.TwoRunWeightCutoff

/-!
# The residual at the shifted fixed point of two runs

## Main statements

* `IsRealData.fixedPoint_add_lift_mem_lie` gives reality at the argument of the gradient.
* `exists_landauValueNorm_quadraticOperator_le` bounds `Δ^{(2)}` of both runs by `C γ`.
* `exists_quadraticResponseCost_le` proves the uniform bound on the quadratic terms.
* `exists_landauFieldNorm_shiftedArgument_le` controls the full norm of a retained
  shifted argument, including its first differences.
* `exists_averagedField_eq_solutionAt_of_quadratic` identifies the averaged field with the
  solution at a perturbed source, assuming the operator and gradient comparisons and
  a bound for the three costs of the quadratic response.

## Implementation notes

The value bound in `IsShiftedPoint` only controls the first half of the fixed-point norm.
We estimate the derivative of the linear average in a flat gauge where the derivative of
the shifted argument can be nonzero. The shift error already has a response norm bound.

## References

* Supplement `prop:two-run-parameter-fields`, `eq:parameter-residual`,
  `lem:two-run-parameter-operators`, `lem:two-run-linearising`, `prop:two-run-gradients`.
* Core `prop:triple-fixed-points`, `eq:triple-map`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkBridge WalkLocal
  WalkFamilies PairConcrete LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

namespace ParameterFamilies

variable {S : SeqDom} {m n : ℕ} {κ : ℝ} {E : ParameterFamilies S hG m n κ}
  {Yc : Set (Tor (ellT S.L S.mT))} {σ : Finset (Tor (ellT S.L S.mT))}
  {s : Tor (ellT S.L S.mT) → ℂ} {Φ : Quad S N}

/-- The two radii in Core `prop:triple-fixed-points` for a parameter family. -/
private theorem IsDefinedAt.four_mul_a₅_le_a₃ (h : E.IsDefinedAt Yc σ s Φ) :
    4 * E.a₅ ≤ E.a₃ := by
  obtain ⟨_, _, _, _, _, _, -, -, h₄, -⟩ := h.exists_fixedPointsAt
  exact h₄

/-- The linearising radius and fixed-point conclusions of Core `prop:triple-fixed-points`. -/
private theorem IsDefinedAt.exists_fixedPointsAtD (h : E.IsDefinedAt Yc σ s Φ) :
    ∃ B c₄ κ₀ κ₀' : ℝ, E.a₃ = retainedLinearisingRadius S.L c₄ κ₀ κ₀' B ∧
      ∃ C₇ γ' D, RetainedTripleSetFixedPointsAtD hG (ZSigma E.hD m n Yc σ) (0 : ℂ)
        (fun _ ↦ Φ.U) (fun _ ↦ (Φ.K, Φ.ψ, Φ.p)) (fun _ ↦ E.operators Yc σ s Φ)
        E.β B E.θ γ' c₄ κ₀ κ₀' E.a₅ C₇ D := by
  obtain ⟨B, c₄, κ₀, κ₀', C₇, γ', h₃, -, -, -, -, -, -, -, D, -, hFP⟩ := h.exists_fixedPointsAt
  exact ⟨B, c₄, κ₀, κ₀', h₃, C₇, γ', D, hFP⟩

end ParameterFamilies

namespace TwoRunStep

section Point

variable {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}
  {𝔟 : LBond T.shift.fine → Matrix (Fin N) (Fin N) ℂ}

local notation "liftB" => RetainedTripleSetOperators.H₀ (T.opsB Yc σ s)
  (rowsOf (T.zB Yc σ) 𝔟)
local notation "liftA" => RetainedTripleSetOperators.H₀ (T.opsA Yc σ s)
  (rowsOf (T.zA Yc σ) (T.shift.rowMap T.E_eq 𝔟))
local notation "forceB" => (T.famB.force Yc σ s T.quadB)
local notation "forceA" => (T.famA.force Yc σ s T.quadA)
local notation "fB" => (forceB T.quadB.J)
local notation "fA" => (forceA T.quadA.J)
local notation "fieldBnorm" => landauFieldNorm (S := T.shift.fine) T.quadB.U (fun _ ↦ 1)
local notation "mapB" => tripleFixedMapCan (S := T.shift.fine) hG (T.zB Yc σ) T.quadB.U
  (T.quadB.K, T.quadB.ψ, T.quadB.p) (T.opsB Yc σ s) T.famB.a₃ liftB fB
local notation "mapA" => tripleFixedMapCan (S := T.A) hG (T.zA Yc σ) T.quadA.U
  (T.quadA.K, T.quadA.ψ, T.quadA.p) (T.opsA Yc σ s) T.famA.a₃ liftA fA

/-- The argument `A'_B` at a fixed point in the ball is real for real data
(Supplement `prop:two-run-parameter-fields`, Core `prop:triple-fixed-points`).
The bounds of the ball and reality of the remainder on the rows are assumed here. -/
theorem IsRealData.fixedPoint_add_lift_mem_lie (hb : T.IsRealData Yc σ s 𝔟)
    (hav : ∀ b : LBond T.shift.fine, b.1.2.1 ∈ T.zB Yc σ →
      IsRealRemainderAt T.shift.fine T.quadB.U b)
    (hl : fieldBnorm (liftB).val ≤ T.famB.a₅) (hf : fieldBnorm (fB).val ≤ T.famB.a₅ / 4)
    {p : retainedTripleFineSpace (S := T.shift.fine) hG (T.zB Yc σ)}
    (hp : fieldBnorm p.val ≤ T.famB.a₅) (hfix : mapB p = p) :
    ∀ μ x, (p + liftB).val μ x ∈ G.lie := by
  have hs := hb.isParameter
  have ho := T.opsRealB Yc σ s hs hb.im_eq_zero
  have hJ := funext₂ fun μ x ↦ (T.realB.retainedTripleSource_mem_lie hG T.gauge μ x).1
  have hlr := ho.lift₀ (rowsOf _ 𝔟) fun b ↦ hb.mem _ b.prop
  have h₅ := hs.isDefinedAtB.a₅_pos
  have h₄ := hs.isDefinedAtB.four_mul_a₅_le_a₃
  obtain ⟨B, c₄, κ₀, κ₀', h₃, C₇, γ', D, hFP⟩ := hs.isDefinedAtB.exists_fixedPointsAtD
  rw [h₃] at hfix
  have heq := tripleFcan_eq_of hFP h₅ (h₃ ▸ h₄) hl hf p hp hfix
  have hr := (tripleFcan_mem_lie hFP h₅ (h₃ ▸ h₄) T.gauge (fun b ↦ hav b b.prop)
    ⟨ho.lift, ho.lift₀, ho.green⟩ hJ hlr (ho.green _ (retainedTripleCompress_mem_lie hJ))
    hl hf).1
  rw [← heq]
  exact fun μ x ↦ hG.add_mem _ (hr μ x) _ (hlr μ x)

local notation "dB" => (retainedTripleSetQuadraticOperator (S := T.shift.fine) hG
  (T.zB Yc σ) T.quadB.U T.quadB.J (T.opsB Yc σ s))
local notation "dA" => (retainedTripleSetQuadraticOperator (S := T.A) hG
  (T.zA Yc σ) T.quadA.U T.quadA.J (T.opsA Yc σ s))
local notation "Q₁" => (T.shift.fieldMap T.quadB.U)
local notation "ltB" => (firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U)

variable (T Yc σ s 𝔟) in
/-- The three bounds for the quadratic difference in Supplement `eq:parameter-residual`
at the two lifts of the datum, with operator defect `E`. The first two use the ambient
norms of order `-3`. The factors `√N` come from the Lie projections of the B source
before the Green comparison and of the A discrepancy before (T3). The last term is
the response to the difference of the lifts. -/
def quadraticResponseCost (E : ℝ) : ℝ :=
  E * (Real.sqrt N * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-3) (dB (liftB).val)) +
    (|ν.Bs| * Real.sqrt N) * landauValueNorm (S := T.A) (fun _ ↦ 1) (-3)
      (ltB (dB (liftB).val) - dA (Q₁ (liftB).val)) +
    T.normA (forceA (dA (Q₁ (liftB).val - (liftA).val))).val

/-- The quadratic contribution to Supplement `eq:parameter-residual` vanishes at zero data. -/
@[simp] theorem quadraticResponseCost_zero (E : ℝ) :
    T.quadraticResponseCost Yc σ s 0 E = 0 := by
  have hz {S : SeqDom} : landauValueNorm (S := S) (fun _ ↦ 1) (-3)
      (0 : Form1 N (SequenceAverages.N0 S)) = 0 := by
    refine le_antisymm (landauValueNorm_le _ _ _ fun i x ↦ ?_)
      (solution_holder_norm_nonneg _ (fun _ ↦ zero_le_one) _ _)
    simp
  have ha : T.normA 0 = 0 := by
    refine le_antisymm ?_ ((landauFieldNorm_nonneg _ _ (fun _ ↦ zero_le_one) _).trans
      (retainedTripleResponseNorm_field_le _ _ (fun _ ↦ one_pos) _ _))
    simpa [normA] using retainedTripleResponseNorm_smul_le (S := T.A) T.quadA.U
      (fun _ ↦ 1) ν.β 0 0
  have hrows {S : SeqDom} (Z : Set (Tor (ellT S.L S.mT))) :
      rowsOf (S := S) (N := N) Z 0 = 0 := rfl
  have hr : T.shift.rowMap (N := N) T.E_eq 0 = 0 := rfl
  have ht : ltB (0 : Form1 N (SequenceAverages.N0 T.shift.fine)) =
      (0 : Form1 N (SequenceAverages.N0 T.A)) := (ltB).map_zero
  simp only [quadraticResponseCost, hr, hrows, map_zero, ht, Submodule.coe_zero, sub_zero, hz,
    mul_zero, ParameterFamilies.force, ha, add_zero]

/-- The five differences in Supplement `eq:parameter-residual`, retaining the three quadratic
costs. The operator and gradient comparisons, the analytic germs and the shift bound
are assumed here as in `lem:two-run-parameter-operators`, `prop:two-run-gradients` and
`lem:two-run-linearising`. -/
theorem HasCloseOperators.normA_residual_le_add_quadraticResponseCost
    {D L K : ℝ} (hop : T.HasCloseOperators Yc σ s (D * T.ε))
    (hs : T.IsParameter Yc σ s) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hα : 4096 * Real.sqrt N * T.α ≤ 1)
    {p : retainedTripleFineSpace (S := T.shift.fine) hG (T.zB Yc σ)}
    {y : retainedTripleFineSpace (S := T.A) hG (T.zA Yc σ)}
    {X : Form1 N (SequenceAverages.N0 T.shift.fine)}
    (hp : mapB p = p) (hX : X = (p + liftB).val)
    (hy : y.val = T.shiftedArgument Yc σ s X - (liftA).val)
    (hB : AnalyticAt ℂ (T.famB.linearise Yc σ s T.quadB) X)
    (hA : AnalyticAt ℂ (T.famA.linearise Yc σ s T.quadA) (T.shiftedArgument Yc σ s X))
    (he : T.normA (T.shiftError Yc σ s X) ≤ L * T.ε * T.normB X ^ 2)
    (hg : T.HasCloseGradients Yc σ s X K) :
    T.normA (y - mapA y).val ≤
      D * T.ε * T.normData Yc σ 𝔟 + L * T.ε * T.normB X ^ 2 + D * T.ε * T.γ +
        T.quadraticResponseCost Yc σ s 𝔟 (D * T.ε) +
        (3 * D + |ν.Bs|) * K * T.ε * (T.α + T.γ + T.normB X) := by
  subst X
  have hE := mul_nonneg hD T.ε_pos.le
  refine (T.normA_residual_le Yc σ s 𝔟 p y hp hy hB hA).trans
    (add_le_add (add_le_add (add_le_add (add_le_add (hop.normA_lift₀_data_sub_le hs 𝔟) he)
      (hop.normA_fieldMap_current_sub_le hs hE))
      (hop.normA_quadratic_response_sub_le_of_small hs hE hα _ _)) ?_)
  have hsize := add_nonneg (add_nonneg T.α_nonneg T.γ_nonneg) (T.normB_nonneg (p + liftB).val)
  refine (hg.defect.normA_fieldMap_force_sub_le hs hg.sources (mul_nonneg hK hsize)
    hg.bounds hE hop ((mem_retainedTripleFineSpace_iff _).1 (Subtype.prop _)).1).trans_eq ?_
  ring

/-- The two data lifts in Supplement `prop:two-run-parameter-fields`, by (T1) at
the exponent of each run. -/
theorem IsRealData.norm_lift₀_le (hb : T.IsRealData Yc σ s 𝔟) :
    T.normB (liftB).val ≤ |ν.Bs| * T.normData Yc σ 𝔟 ∧
    T.normA (liftA).val ≤ |ν.Bs| * T.normData Yc σ 𝔟 := by
  have hs := hb.isParameter
  have hw := retainedLinearisingWeight_one (S := T.A) _ ν.θ_pos.le
  have hB := ((T.tripleB Yc σ s hs ν.β₀ (Or.inr rfl)).bounds.lift _
    (retainedLinearisingWeight_one _ ν.θ_pos.le) (rowsOf _ 𝔟)
    fun b ↦ G.lie_subset_lieC (hb.mem b.val b.prop)).2
  have hA := ((T.tripleA Yc σ s hs ν.β (Or.inl rfl)).bounds.lift _ hw
    (rowsOf _ (T.shift.rowMap T.E_eq 𝔟))
    fun b ↦ G.lie_subset_lieC (hb.mem _ (T.zA_subset_zB hs b.prop))).2
  exact ⟨hB.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (T.normData_nonneg Yc σ 𝔟)),
    hA.trans (mul_le_mul (le_abs_self _) (hs.layerNorm_rowMap_le 𝔟)
      (retainedTripleSetLayerNorm_nonneg _ _ (fun _ ↦ zero_le_one) _) (abs_nonneg _))⟩

variable (hG) in
/-- The quadratic operators of both runs in Supplement `eq:parameter-residual`. For small `α`,
`‖Δ^{(2)}X‖_{∞,(-3)} ≤ C γ ‖X‖_{∞,(-1)}` for every ambient form `X`, uniformly in the step
and the complex parameters. The linearising numbers are assumed here (expected from
Supplement `lem:two-run-linearising`). -/
theorem exists_landauValueNorm_quadraticOperator_le (hGc : IsClosed G.mats)
    (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      (∀ X : Form1 N (SequenceAverages.N0 T.shift.fine),
        landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-3)
            (retainedTripleSetQuadraticOperator (S := T.shift.fine) hG (T.zB Yc σ)
              T.quadB.U T.quadB.J (T.opsB Yc σ s) X) ≤
          C * T.γ * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X) ∧
      ∀ X : Form1 N (SequenceAverages.N0 T.A),
        landauValueNorm (S := T.A) (fun _ ↦ 1) (-3)
            (retainedTripleSetQuadraticOperator (S := T.A) hG (T.zA Yc σ)
              T.quadA.U T.quadA.J (T.opsA Yc σ s) X) ≤
          C * T.γ * landauValueNorm (S := T.A) (fun _ ↦ 1) (-1) X := by
  obtain ⟨C₁, hC₁, H₁⟩ := ParameterFamilies.exists_retainedTripleSetQuadraticOperator_le hν
  obtain ⟨c, hc, C₂, hC₂, H₂⟩ := exists_layerOrderThreeNorm_liftTranspose_current_le hG hGc hν
  refine ⟨c, hc, C₁ * C₂, by positivity, fun T hT Yc σ s hs ↦ ⟨fun X ↦ ?_, fun X ↦ ?_⟩⟩
  · have hX := landauValueNorm_nonneg (S := T.shift.fine) (fun _ ↦ 1) (fun _ ↦ zero_le_one) (-1) X
    exact ((H₁ T.numB T.termsB.three_le hs.isDefinedAtB _ _ X).trans
      (mul_le_mul_of_nonneg_left (H₂ T hT Yc σ s hs).2 (by positivity))).trans_eq (by ring)
  · have hX := landauValueNorm_nonneg (S := T.A) (fun _ ↦ 1) (fun _ ↦ zero_le_one) (-1) X
    exact ((H₁ T.numA T.termsA.three_le hs.isDefinedAtA _ _ X).trans
      (mul_le_mul_of_nonneg_left (H₂ T hT Yc σ s hs).1 (by positivity))).trans_eq (by ring)

/-- The sum of the quadratic costs in Supplement `eq:parameter-residual` at one step. The
bounds of the two quadratic operators, their comparison at the lift of the datum, and the
comparison of the lifts are assumed here (expected from the proof of
`prop:two-run-parameter-fields` and from `lem:two-run-parameter-operators`). -/
private theorem IsRealData.quadraticResponseCost_le (hb : T.IsRealData Yc σ s 𝔟)
    {D C C' C₀ : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (hB : ∀ X, landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-3) (dB X) ≤
      C * T.γ * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X)
    (hA : ∀ X, landauValueNorm (S := T.A) (fun _ ↦ 1) (-3) (dA X) ≤
      C * T.γ * landauValueNorm (S := T.A) (fun _ ↦ 1) (-1) X)
    (hdefect : landauValueNorm (S := T.A) (fun _ ↦ 1) (-3)
        (ltB (dB (liftB).val) - dA (Q₁ (liftB).val)) ≤
      C' * T.ε * T.γ * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) (liftB).val)
    (hlift : T.normA (Q₁ (liftB).val - (liftA).val) ≤ C₀ * T.ε * T.normData Yc σ 𝔟) :
    T.quadraticResponseCost Yc σ s 𝔟 (D * T.ε) ≤
      (Real.sqrt N * |ν.Bs| * (D * C + |ν.Bs| * C' + C * C₀)) * T.ε *
        (T.γ * T.normData Yc σ 𝔟) := by
  have hγ := T.γ_nonneg
  have hε := T.ε_pos.le
  have hv := (T.landauValueNorm_le_normB (liftB).val).trans hb.norm_lift₀_le.1
  have hfirst := (hB (liftB).val).trans (mul_le_mul_of_nonneg_left hv (by positivity))
  have hmiddle := hdefect.trans (mul_le_mul_of_nonneg_left hv (by positivity))
  have hdata := ((le_max_left _ _).trans
    (retainedTripleResponseNorm_field_le _ _ (fun _ ↦ one_pos) ν.β _)).trans hlift
  -- (T3) of run A carries the difference of the lifts to the response.
  have hlast := (hb.isParameter.normA_force_value_le (dA (Q₁ (liftB).val - (liftA).val))).trans
    (mul_le_mul_of_nonneg_left ((hA _).trans
      (mul_le_mul_of_nonneg_left hdata (by positivity))) (by positivity))
  refine (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfirst (Real.sqrt_nonneg _))
      (by positivity))
    (mul_le_mul_of_nonneg_left hmiddle (by positivity))) hlast).trans_eq ?_
  ring

variable (hG) in
/-- The sum of the three quadratic costs in Supplement `eq:parameter-residual`,
in the proof of `prop:two-run-parameter-fields`. For any fixed `D ≥ 0`, the radius and
the bound at operator defect `D ε_n` are uniform in the step and the real data. The
linearising numbers are assumed here (expected from Supplement `lem:two-run-linearising`). -/
theorem exists_quadraticResponseCost_le (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG)
    {D : ℝ} (hD : 0 ≤ D) :
    ∃ c > 0, ∃ H, 0 ≤ H ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Matrix (Fin N) (Fin N) ℂ),
      T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ c →
        T.quadraticResponseCost Yc σ s 𝔟 (D * T.ε) ≤ H * T.ε * (T.α + T.γ + T.normData Yc σ 𝔟) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_landauValueNorm_quadraticOperator_le hG hGc hν
  obtain ⟨c₂, hc₂, J, hJ, H₂⟩ := exists_pair_current_sub_le hG ν hGc
  obtain ⟨c₃, hc₃, C₃, hC₃, H₃⟩ := exists_quadratic_defect_le_of_pair hG hGc hν hJ
  obtain ⟨C₄, hC₄, H₄⟩ := exists_normA_lift_sub_le hG ν
  set K := Real.sqrt N * |ν.Bs| * (D * C₁ + |ν.Bs| * C₃ + C₁ * C₄)
  have hK : 0 ≤ K := by positivity
  refine ⟨min 1 (min c₁ (min c₂ c₃)), by positivity, K, hK, fun T hT Yc σ s 𝔟 h𝔟 _ ↦ ?_⟩
  obtain ⟨hT₀, hT₁, hT₂, hT₃⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa only [le_min_iff] using hT
  have hs := h𝔟.isParameter
  have hα := T.α_nonneg
  have hε := T.ε_pos.le
  have hd := T.normData_nonneg Yc σ 𝔟
  have hαT : T.α ≤ T.α + T.γ := le_add_of_nonneg_right T.γ_nonneg
  obtain ⟨hB, hA⟩ := H₁ T (hαT.trans hT₁) Yc σ s hs
  have hlift := (H₄ T Yc σ s hs (rowsOf _ 𝔟)).2
  rw [T.rowsA_rowsOf Yc σ s hs 𝔟] at hlift
  refine (h𝔟.quadraticResponseCost_le hD hC₁ hC₃ hB hA
    (H₃ T (hαT.trans hT₃) Yc σ s hs (H₂ T (hαT.trans hT₂) Yc σ s hs) _) hlift).trans ?_
  gcongr
  linarith [T.γ_nonneg, mul_le_of_le_one_left hd (show T.γ ≤ 1 by linarith)]

end Point

/-- Summation of the terms of Supplement `eq:parameter-residual` at `r ≤ 1`.
Here `q` bounds the quadratic response, and `J` includes both gradient costs. -/
private theorem residual_terms_le {D L J H P ε α γ d r q : ℝ}
    (hD : 0 ≤ D) (hL : 0 ≤ L) (hJ : 0 ≤ J) (hε : 0 ≤ ε)
    (hα : 0 ≤ α) (hd : 0 ≤ d) (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (hrP : r ≤ P * (γ + d)) (hP : 0 ≤ P) (hq : q ≤ H * ε * (α + γ + d)) :
    D * ε * d + L * ε * r ^ 2 + D * ε * γ + q + J * ε * (α + γ + r) ≤
      (D + L * P + H + J * (1 + P)) * ε * (α + γ + d) := by
  set t := α + γ + d
  have hrt : r ≤ P * t := hrP.trans (by gcongr; unfold t; linarith)
  have hr₂ : r ^ 2 ≤ P * t := le_trans (by nlinarith only [hr, hr₁]) hrt
  calc
    _ = D * ε * (γ + d) + L * ε * r ^ 2 + q + J * ε * (α + γ + r) := by ring
    _ ≤ D * ε * t + L * ε * (P * t) + H * ε * t + J * ε * (t + P * t) := by
      have h₁ : γ + d ≤ t := by unfold t; linarith
      have h₂ : α + γ ≤ t := by unfold t; linarith
      gcongr
    _ = _ := by ring

variable (hG ν) in
/-- The full norm of `A''` in Supplement `prop:two-run-parameter-fields`, for a shifted
argument supported on the retained bonds of run A. The first differences are controlled
by the flat gauge of `prop:two-run-gradients` and the error in `eq:shifted-argument`. -/
theorem exists_landauFieldNorm_shiftedArgument_le (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ X : Form1 N (SequenceAverages.N0 T.shift.fine),
        T.shiftedArgument Yc σ s X ∈ retainedTripleFineSpace (S := T.A) hG (T.zA Yc σ) →
        landauFieldNorm (S := T.A) T.quadA.U (fun _ ↦ 1) (T.shiftedArgument Yc σ s X) ≤
          max (landauValueNorm (S := T.A) (fun _ ↦ 1) (-1) (T.shiftedArgument Yc σ s X))
            (C * T.normB X + T.normA (T.shiftError Yc σ s X)) := by
  obtain ⟨c, hc, B, hB, HB⟩ := exists_isFlatGauge hG ν hGc
  obtain ⟨d, hd, C, hC, HC⟩ := exists_norm_Dfw_fieldMap_le_of_isFlatGauge hG ν
  obtain ⟨e, he, heB⟩ := exists_pos_mul_lt hd B
  refine ⟨min c e, lt_min hc he, C, hC, ?_⟩
  intro T ht Yc σ s hs X hmem
  refine max_le_max le_rfl (landauValueNorm_le _ _ _ fun i x ↦ ?_)
  simp only [landauSiteWeight, T.vectorBlockSpacing_A, neg_neg, one_mul, Real.rpow_two]
  have ha := a0_pos T.A
  have ht₀ := T.spacing_pos
  have h₀ : 0 ≤ T.normA (T.shiftError Yc σ s X) :=
    (add_nonneg (by positivity) (by positivity)).trans (T.sample_le_normA _ i.2 i.1 x x)
  -- Away from the retained set the two values in the first difference are zero.
  by_cases hx : ∃ p ∈ T.zB Yc σ, dist (T.A.ef x) p ≤ 4 * T.spacing
  swap
  · have hz (z : Site (SequenceAverages.N0 T.A)) (hz : dist (T.A.ef x) (T.A.ef z) ≤ a0 T.A) :
        T.shiftedArgument Yc σ s X i.2 z = 0 :=
      ((mem_retainedTripleFineSpace_iff _).1 hmem).2 _ _ fun h ↦
        hx ⟨_, T.zA_subset_zB hs h.1, hz.trans (by linarith [T.a0_le_spacing_div_four])⟩
    have h₁ := hz x (by rw [dist_self]; exact ha.le)
    have h₂ := hz (x + unit _ i.1) (by
      rw [dist_comm]
      exact WalkFamilies.dist_ef_add_unit (S := T.A) x i.1)
    have := T.normB_nonneg X
    simpa [Dfw, h₁, h₂, Ad] using add_nonneg (mul_nonneg hC this) h₀
  obtain ⟨u, hu⟩ := HB T (le_min_iff.mp ht).1 Yc σ s hs x hx
  have hδ := (mul_le_mul_of_nonneg_left (le_min_iff.mp ht).2 hB).trans heB.le
  have hsp : 13 * a0 T.A ≤ 3 * T.spacing := by
    have h₁ : sp T.A.L T.A.k 1 ≤ T.spacing := T.A.sp_mono T.one_le_n
    have h₂ : sp T.A.L T.A.k 1 = T.A.L * a0 T.A := by rw [← SeqDom.sp_zero, ← sp_succ]
    have hL : (12 : ℝ) ≤ T.A.L := by exact_mod_cast T.twelve_le_L
    nlinarith
  have hQ := HC T x hu hδ X x (by rwa [dist_self, zero_add])
    (fun κ l z _ ↦ T.sample_le_normB X κ l z z) i.2 i.1
  rw [← mul_div_assoc, le_div_iff₀ ht₀] at hQ
  rw [shiftedArgument, Pi.add_apply, WalkFamilies.Dfw_add, Pi.add_apply]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ((le_add_of_nonneg_left (by positivity)).trans
    (T.sample_le_normA _ i.2 i.1 x x))
  apply le_of_mul_le_mul_left _ ha
  linarith only [hQ]

variable (hG) in
/-- The shift estimate of Supplement `lem:two-run-linearising` on retained arguments
with Lie-valued corrected rows. The operator comparison of
`lem:two-run-parameter-operators` is assumed here. -/
theorem exists_normA_shiftError_le_of_shiftedLinearise (hGc : IsClosed G.mats)
    (hν : ν.IsLinearising hG) {D : ℝ} (hD : 0 ≤ D) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      T.HasCloseOperators Yc σ s (D * T.ε) →
      ∀ X ∈ retainedTripleFineSpace (S := T.shift.fine) hG (T.zB Yc σ), T.normB X ≤ c →
        (∀ b, T.shiftedLinearise Yc σ s X b ∈ G.lieC) →
        T.normA (T.shiftError Yc σ s X) ≤ C * T.ε * T.normB X ^ 2 := by
  obtain ⟨K, hK, HK⟩ := IsLinearising.exists_analyticAt_lineariseB hν
  obtain ⟨c, hc, C, hC, H⟩ := exists_normA_shiftError_le_sq hG ν hGc hD hK
  refine ⟨min c (if 0 < ν.a₃ then ν.a₃ / 2 else 1), lt_min hc ?_, C, hC, ?_⟩
  · split <;> positivity
  intro T ht Yc σ s hs ho X hx hle hlin
  rw [ite_eq_left T.a₃_pos, le_min_iff] at hle
  refine H T (ht.trans (min_le_left _ _)) Yc σ s hs ho X hx hle.1 ?_
    ((T.rowsOf_firstRemainderB_mem_lieC_iff Yc σ s X hs).2 hlin)
  have hp : (retainedLieProjection (S := T.shift.fine) hG X).val = X :=
    congrArg Subtype.val (retainedLieProjection_self (S := T.shift.fine) hG
      ⟨X, ((mem_retainedTripleFineSpace_iff _).1 hx).1⟩)
  have hv := T.landauValueNorm_le_normB X
  have h := (HK T Yc σ s hs X (by rw [hp]; linarith [T.a₃_pos, hle.2])).2
  rw [hp] at h
  have := retainedLinearisingValue_nonneg (S := T.shift.fine) (fun _ ↦ 1)
    (fun _ ↦ zero_le_one) X
  exact h.trans (by gcongr)

variable (hG ν) in
/-- To choose uniform constants in Supplement `prop:two-run-parameter-fields`, one may
assume `0 < ν.a₅`, since any step witnesses this inequality. -/
private theorem exists_uniform_bound_of_a₅_pos {P : ℝ → ℝ → TwoRunStep hG ν → Prop}
    (h : 0 < ν.a₅ → ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ T, P c C T) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ T, P c C T := by
  by_cases ha : 0 < ν.a₅
  · exact h ha
  · exact ⟨1, one_pos, 0, le_rfl, fun T ↦ (ha T.a₅_pos).elim⟩

variable (hG) in
/-- Supplement `prop:two-run-parameter-fields`, the argument of run B before shifting.
For real data the point is real, so the comparison of `prop:two-run-gradients` applies
once its radius is used for `r`. The same radius bounds the value norm of `A''`. -/
theorem exists_real_shiftedPoint (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG)
    {r : ℝ} (hr : 0 < r) :
    ∃ c > 0, ∃ P, 0 ≤ P ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Matrix (Fin N) (Fin N) ℂ),
      T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ c →
      ∃ p : retainedTripleFineSpace (S := T.shift.fine) hG (T.zB Yc σ),
        tripleFixedMapCan (S := T.shift.fine) hG (T.zB Yc σ) T.quadB.U
          (T.quadB.K, T.quadB.ψ, T.quadB.p) (T.opsB Yc σ s) T.famB.a₃
          ((T.opsB Yc σ s).H₀ (rowsOf (T.zB Yc σ) 𝔟))
          (T.famB.force Yc σ s T.quadB T.quadB.J) p = p ∧
        ∃ X : retainedTripleFineSpace (S := T.shift.fine) hG (T.zB Yc σ),
          X = p + (T.opsB Yc σ s).H₀ (rowsOf (T.zB Yc σ) 𝔟) ∧
          T.IsShiftedPoint Yc σ s 𝔟 X.val P ∧
          (∀ μ x, X.val μ x ∈ G.lie) ∧ P * (T.γ + T.normData Yc σ 𝔟) ≤ r := by
  obtain ⟨c, hc, P, hP, HP⟩ := exists_shiftedPoint_conditions hG hGc hν
  obtain ⟨d, hd, Hd⟩ := exists_isRealRemainderAt_quadB hG ν
  refine exists_uniform_bound_of_a₅_pos hG ν fun ha ↦ ?_
  obtain ⟨e, he, hPe⟩ := exists_pos_mul_lt (lt_min hr (show 0 < ν.a₅ / 4 by positivity)) (2 * P)
  obtain ⟨b, hb, hBb⟩ := exists_pos_mul_lt (show 0 < ν.a₅ / 4 by positivity) |ν.Bs|
  refine ⟨min (min c d) (min e b), by positivity, P, hP, ?_⟩
  intro T ht Yc σ s 𝔟 h𝔟 hle
  obtain ⟨⟨htc, htd⟩, hte, htb⟩ : (_ ∧ _) ∧ _ ∧ _ := by simpa only [le_min_iff] using ht
  obtain ⟨⟨hdc, -⟩, hde, hdb⟩ : (_ ∧ _) ∧ _ ∧ _ := by simpa only [le_min_iff] using hle
  have hs := h𝔟.isParameter
  obtain ⟨p, hp, hX⟩ := HP T htc Yc σ s 𝔟 hs (fun i hi ↦ G.lie_subset_lieC (h𝔟.mem i hi)) hdc
  have hα := T.α_nonneg
  have hγ := T.γ_nonneg
  have hsmall : P * (T.γ + T.normData Yc σ 𝔟) ≤ min r (ν.a₅ / 4) := by
    refine le_trans ?_ hPe.le
    rw [mul_comm 2, mul_assoc]
    gcongr
    linarith
  refine ⟨p, hp, _, rfl, hX, ?_, (le_min_iff.mp hsmall).1⟩
  set A := (T.opsB Yc σ s).H₀ (rowsOf (T.zB Yc σ) 𝔟)
  have hl : landauFieldNorm (S := T.shift.fine) T.quadB.U (fun _ ↦ 1) A.val ≤ ν.a₅ / 4 :=
    (retainedTripleResponseNorm_field_le _ _ (fun _ ↦ one_pos) _ _).trans
      (h𝔟.norm_lift₀_le.1.trans ((mul_le_mul_of_nonneg_left hdb (abs_nonneg _)).trans hBb.le))
  have hn := (retainedTripleResponseNorm_field_le (S := T.shift.fine) _ _
    (fun _ ↦ one_pos) _ _).trans (hX.normB_le.trans (le_min_iff.mp hsmall).2)
  refine h𝔟.fixedPoint_add_lift_mem_lie (Hd T (by linarith) Yc σ s hs) ?_ ?_ ?_ hp
  · rw [T.numB.a₅_eq]
    linarith
  · rw [T.numB.a₅_eq]
    exact (retainedTripleResponseNorm_field_le _ _ (fun _ ↦ one_pos) _ _).trans
      (hs.normB_force_le.trans ((mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans
        hBb.le))
  · rw [T.numB.a₅_eq, ← add_sub_cancel_right p A, Submodule.coe_sub]
    exact (landauFieldNorm_sub_le _ _ (fun _ ↦ zero_le_one) _ _).trans
      ((add_le_add hn hl).trans (by linarith))

/-- Supplement `prop:two-run-parameter-fields`, the fixed point of run A in
`eq:parameter-residual`. Assumed here are the comparisons of
`lem:two-run-parameter-operators` and `prop:two-run-gradients` and a uniform bound on
`quadraticResponseCost`, which `exists_quadraticResponseCost_le` proves for linearising
numbers. All radii precede the choice of step. -/
theorem exists_averagedField_eq_solutionAt_of_quadratic (hGc : IsClosed G.mats)
    (hν : ν.IsLinearising hG) {D r K : ℝ} (hD : 0 ≤ D) (hr : 0 < r) (hK : 0 ≤ K)
    (hop : ∀ (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
      (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ),
      T.IsParameter Yc σ s → T.HasCloseOperators Yc σ s (D * T.ε))
    (hg : ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ r →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      ∀ X : Form1 N (SequenceAverages.N0 T.shift.fine),
        (∀ μ x, X μ x ∈ G.lie) → T.normB X ≤ r → T.HasCloseGradients Yc σ s X K)
    (hq : ∃ c > 0, ∃ H, 0 ≤ H ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Matrix (Fin N) (Fin N) ℂ),
      T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ c →
        T.quadraticResponseCost Yc σ s 𝔟 (D * T.ε) ≤ H * T.ε * (T.α + T.γ + T.normData Yc σ 𝔟)) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Matrix (Fin N) (Fin N) ℂ),
      T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ c →
      ∃ R : retainedTripleFineSpace (S := T.A) hG (T.zA Yc σ),
        T.normA R.val ≤ C * T.ε * (T.α + T.γ + T.normData Yc σ 𝔟) ∧
        T.averagedField Yc σ s 𝔟 = (T.famA.solutionAt Yc σ s T.quadA (T.shift.rowMap T.E_eq 𝔟)
          (T.famA.force Yc σ s T.quadA T.quadA.J - R)).val := by
  refine exists_uniform_bound_of_a₅_pos hG ν fun ha ↦ ?_
  obtain ⟨cq, hcq, H, hH, HQ⟩ := hq
  obtain ⟨cl, hcl, L, hL, HL⟩ := exists_normA_shiftError_le_of_shiftedLinearise hG hGc hν hD
  obtain ⟨cb, hcb, B, hB, HB⟩ := exists_landauFieldNorm_shiftedArgument_le hG ν hGc
  obtain ⟨cf, hcf, F, hF, HF⟩ := exists_normA_force_le hG ν
  -- The derivative is bounded by (B + L)ρ on this ball.
  obtain ⟨e, he, he'⟩ := exists_pos_mul_lt (show 0 < ν.a₅ / 4 by positivity) (B + L)
  set ρ := min (min r cl) (min 1 (min (ν.a₅ / 4) e))
  have hρ : 0 < ρ := by positivity
  obtain ⟨cx, hcx, P, hP, HX⟩ := exists_real_shiftedPoint hG hGc hν hρ
  set J := (3 * D + |ν.Bs|) * K
  have hJ : 0 ≤ J := by positivity
  set C := D + L * P + H + J * (1 + P)
  have hC : 0 ≤ C := by positivity
  obtain ⟨a, ha', hN⟩ := exists_pos_mul_lt (one_pos (α := ℝ)) (4096 * Real.sqrt N)
  obtain ⟨b, hb, hb'⟩ := exists_pos_mul_lt (show 0 < ν.a₅ / 8 by positivity)
    (|ν.Bs| + F + 2 * C)
  refine ⟨min (min cx cq) (min (min cb cf) (min (min a b) (min r cl))), by positivity, C, hC, ?_⟩
  intro T ht Yc σ s 𝔟 h𝔟 hle
  obtain ⟨⟨htx, htq⟩, ⟨htb, htf⟩, ⟨hta, hts⟩, htr, htl⟩ :
      (_ ∧ _) ∧ (_ ∧ _) ∧ (_ ∧ _) ∧ _ ∧ _ := by simpa only [le_min_iff] using ht
  obtain ⟨⟨hdx, hdq⟩, ⟨-, -⟩, ⟨-, hds⟩, -, -⟩ :
      (_ ∧ _) ∧ (_ ∧ _) ∧ (_ ∧ _) ∧ _ ∧ _ := by simpa only [le_min_iff] using hle
  have hs := h𝔟.isParameter
  have ho := hop T Yc σ s hs
  have hα := T.α_nonneg
  have hγ := T.γ_nonneg
  have hd := T.normData_nonneg Yc σ 𝔟
  have hε := T.ε_pos.le
  obtain ⟨p, hp, X, hX, hpt, hreal, hsmall⟩ := HX T htx Yc σ s 𝔟 h𝔟 hdx
  obtain ⟨⟨hxr, hxl⟩, hx₁, hxa, hxe⟩ : (_ ∧ _) ∧ _ ∧ _ ∧ _ := by
    simpa only [ρ, le_min_iff] using hsmall
  have hx := hpt.normB_le
  have hx₀ := T.normB_nonneg X.val
  have heL := HL T (by linarith only [htl, hγ]) Yc σ s hs ho X.val X.prop
    (hx.trans hxl) hpt.linearise_mem
  obtain ⟨y, hy, hsol⟩ := T.exists_shiftedPoint_solutionAt_of_residual Yc σ s X.val 𝔟 hs
    hpt.unshift_eq hpt.averagedField_mem hpt.argument_le_a₃ hpt.linearise_mem
    hpt.linearise_le_a₃ hpt.linearise_eq
  set A := (T.opsA Yc σ s).H₀ (rowsOf (T.zA Yc σ) (T.shift.rowMap T.E_eq 𝔟))
  have hmem : T.shiftedArgument Yc σ s X.val ∈
      retainedTripleFineSpace (S := T.A) hG (T.zA Yc σ) := by
    rw [eq_add_of_sub_eq hy.symm]
    exact Submodule.add_mem _ y.prop A.prop
  have harg : landauFieldNorm (S := T.A) T.quadA.U (fun _ ↦ 1)
      (T.shiftedArgument Yc σ s X.val) ≤ ν.a₅ / 4 := by
    refine (HB T (by linarith only [htb, hγ]) Yc σ s hs X.val hmem).trans
      (max_le (hpt.norm_argument_le.trans hxa) ?_)
    have he₁ : T.normA (T.shiftError Yc σ s X.val) ≤ L * T.normB X.val := by
      refine heL.trans ?_
      exact mul_le_mul (mul_le_of_le_one_right hL T.ε_le_one)
        (by nlinarith only [hx₀, hx.trans hx₁]) (sq_nonneg _) hL
    rw [add_mul] at he'
    exact (add_le_add (mul_le_mul_of_nonneg_left (hx.trans hxe) hB)
      (he₁.trans (mul_le_mul_of_nonneg_left (hx.trans hxe) hL))).trans he'.le
  -- The ambient linearising maps are analytic at the two points.
  have h₄ := hs.isDefinedAtA.four_mul_a₅_le_a₃
  rw [T.numA.a₅_eq, T.numA.a₃_eq] at h₄
  have hlt : ν.a₅ / 4 < ν.a₃ := by linarith only [ha, h₄]
  have hlinB := hs.analyticAt_lineariseB_of_landauFieldNorm_lt hν
    ((mem_retainedTripleFineSpace_iff _).1 X.prop).1
    ((retainedTripleResponseNorm_field_le _ _ (fun _ ↦ one_pos) _ _).trans_lt
      ((hx.trans hxa).trans_lt hlt))
  have hlinA := hs.analyticAt_lineariseA_of_landauFieldNorm_lt hν
    ((mem_retainedTripleFineSpace_iff _).1 hmem).1 (harg.trans_lt hlt)
  have hcurv : 4096 * Real.sqrt N * T.α ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by linarith only [hta, hγ]) (by positivity)).trans hN.le
  have hgrad := hg T htr Yc σ s hs h𝔟.im_eq_zero X.val hreal (hx.trans hxr)
  have hR := (ho.normA_residual_le_add_quadraticResponseCost hs hD hK hcurv hp
    (congrArg Subtype.val hX) hy hlinB hlinA heL hgrad).trans
    (residual_terms_le hD hL hJ hε hα hd hx₀ (hx.trans hx₁) hx hP (HQ T htq Yc σ s 𝔟 h𝔟 hdq))
  set R := y - tripleFixedMapCan (S := T.A) hG (T.zA Yc σ) T.quadA.U
    (T.quadA.K, T.quadA.ψ, T.quadA.p) (T.opsA Yc σ s) T.famA.a₃ A
    (T.famA.force Yc σ s T.quadA T.quadA.J) y
  -- The two inputs and the translated point of the contraction of run A.
  have hA : landauFieldNorm (S := T.A) T.quadA.U (fun _ ↦ 1) A.val ≤ ν.a₅ / 8 := by
    refine (retainedTripleResponseNorm_field_le _ _ (fun _ ↦ one_pos) _ _).trans
      (h𝔟.norm_lift₀_le.2.trans (le_trans ?_ hb'.le))
    exact mul_le_mul (by linarith only [hF, hC]) hds hd (by positivity)
  refine ⟨R, hR, hsol R rfl ?_ ?_ ?_⟩
  all_goals rw [T.numA.a₅_eq]
  · exact hA.trans (by linarith only [ha])
  · refine (landauFieldNorm_sub_le _ _ (fun _ ↦ zero_le_one) _ _).trans ?_
    have hRc : T.normA R.val ≤ C * 1 * (b + b) := hR.trans (by gcongr; exact T.ε_le_one)
    have hf := (HF T htf Yc σ s hs).trans
      (mul_le_mul_of_nonneg_left (show T.γ ≤ b by linarith only [hα, hts]) hF)
    refine (add_le_add ((retainedTripleResponseNorm_field_le _ _ (fun _ ↦ one_pos) _ _).trans hf)
      ((retainedTripleResponseNorm_field_le _ _ (fun _ ↦ one_pos) _ _).trans hRc)).trans ?_
    linarith only [hb', ha, mul_nonneg (abs_nonneg ν.Bs) hb.le]
  · rw [hy]
    exact (landauFieldNorm_sub_le _ _ (fun _ ↦ zero_le_one) _ _).trans
      ((add_le_add harg hA).trans (by linarith only [ha]))

end TwoRunStep

end CoreLean.WilsonLoop
