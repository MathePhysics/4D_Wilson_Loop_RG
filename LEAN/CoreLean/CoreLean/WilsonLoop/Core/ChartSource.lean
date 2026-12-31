module

public import CoreLean.LPV1b
public import CoreLean.RAF14
public import CoreLean.RetainedTripleLinearisingTranspose
public import CoreLean.RetainedTripleQuadraticResponse
public import CoreLean.WilsonLoop.Core.BackgroundFieldNorm
public import CoreLean.WilsonLoop.Core.ChartDerivative
public import CoreLean.WilsonLoop.Core.FixedPointPair

/-!
# A source through the derivative of the chart — `lem:chart-source`

The Core writes a field in the Landau gauge of a critical field `U₀` as `W = e^{ia₀T(A')}U₀`, with
the linearising transformation `T(A') = A' - H𝖣(A')` of `prop:linearising`.  Let `τ` be the
derivative of this chart at `A'`, in the trivialisation by the right multiplication with `W`.  The
Supplement (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`), `lem:chart-source`, carries a
source in divergence form at `W` back to the variable `A'`:

`τᵀ(D^*_W K + q) = D^*_{U₀} K + q'`,
`‖ϖq'‖_{∞,(-3)} ≤ C_τ (‖A'‖ ‖ϖK‖_{∞,(-2)} + ‖ϖq‖_{∞,(-3)})`.

This file proves the statement at one field, for any Dirichlet domain, from the bounds of the
linearising transformation and of the transposes (`LinearisingTransposeBounds`).  The constants
fixed before the sequence of domains, and `lem:chart-source` itself, are in
`WilsonLoop/Core/ChartSourceUniform.lean`.

## Main definitions

* `CoreLean.RetainedVariational.landauChartField`: the field `W = e^{ia₀T(A')}U₀`.
* `CoreLean.RetainedVariational.IsChartDerivative`: `τ` is the derivative of `A' ↦ W` at `A'`.
* `CoreLean.RetainedVariational.LinearisingTransposeBounds`: the bounds of `T`, `𝔇(A')ᵀ` and `Hᵀ`.

## Main statements

* `CoreLean.RetainedVariational.IsLinearisingOn.landauValueNorm_fderiv_transpose_le`: the bound
  `‖ϖ𝔇(A')ᵀμ‖_{∞,(-3)} ≤ C‖ϖμ‖_{∞,(-3)}` of the transpose of the derivative of `𝖣`.
* `CoreLean.RetainedVariational.landauValueNorm_expDeriv_sub_le`: the bound of the source
  `q₁ = 𝒟ᵀ(D^*_W K + q) - D^*_{U₀} K`, for the derivative `𝒟` of the exponential chart.
* `CoreLean.RetainedVariational.isChartDerivative_expDeriv_comp`, `IsChartDerivative.apply_eq`: the
  derivative of the chart is `τ = 𝒟 ∘ (I - H𝔇(A'))`.
* `CoreLean.RetainedVariational.LinearisingTransposeBounds.chart_source`: `lem:chart-source` at one
  field, for the pairing with all matrix valued forms and with the forms with values in `𝔤^c`.

## Implementation notes

* **The linearising map.**  The statements hold for every map `𝖣` with `IsLinearisingOn` on a ball
  which contains `A'` in its interior; such maps agree near `A'` (`IsLinearisingOn.eqOn`).
* **The norm of `A'`.**  The norm `‖A'‖_{∞,(-1)}` is enough, where the source has the larger norm
  `‖A'‖_{∞,*}`.

## References

* Supplement, `lem:chart-source`; Core, `prop:linearising`, `def:operator-triple`,
  `prop:triple-fixed-points`, `eq:minimiser-transpose-weighted`, `eq:remainder-transposes`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages PairConcrete ConcretePairing WalkLocal
  BlockFormDirichlet RetainedGauge LatticeKappa SFBounds SequenceOperators Filter Topology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}
  {ΩD : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
  {J A : Form1 N (SequenceAverages.N0 S)} {w : Bp S → ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Rows" => (retainedLayerBonds S ΩD → Mat)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "H" => retainedLinearisingHpi hG ΩD U J
local notation "Hᵀ" => retainedDivergenceLiftTranspose ΩD (retainedLinearisingHpi hG ΩD U J)
local notation "T[" C "]" => retainedNestedDirichletTransform hG ΩD U J C
local notation "𝑢[" w ", " A "]" => landauValueNorm w (-1) A
local notation "𝑝[" w ", " A "]" => landauValueNorm w (-3) A
set_option quotPrecheck false in
local notation "𝑘[" w ", " K "]" => landauValueNorm w (-2) (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2)
local notation "𝑙[" w ", " μ "]" => retainedTripleLayerOrderThreeNorm ΩD w μ
local notation "𝑣[" A "]" => landauValueNorm (fun _ ↦ 1) (-1) A

/-! ### The transpose of the derivative of the linearising map -/

/-- **The bound of the linearising transformation** (Core, `prop:linearising`(ii)):
`‖T(A)‖_{∞,(-1)} ≤ 3‖A‖_{∞,(-1)}`, for every linearising map. -/
theorem IsLinearisingOn.landauValueNorm_transform_le {C C₀ : Forms → Rows} {B θ c₄ κ κ' r : ℝ}
    (h : IsLinearisingOn hG ΩD U J r C) (h₀ : RetainedLinearisingPairAt ΩD U H B θ c₄ κ κ' C₀)
    (hr : 𝑣[A] ≤ r) (hA : 𝑣[A] ≤ retainedLinearisingRadius S.L c₄ κ κ' B) :
    𝑣[T[C] A] ≤ 3 * 𝑣[A] := by
  unfold retainedNestedDirichletTransform
  rw [h.eqOn h₀.isLinearisingOn (Set.mem_ofPred.2 (le_min hr hA))]
  exact (h₀.transform_bound A hA).2

/-- **The transpose of the derivative of the linearising map** (Core, the proof of
`prop:triple-fixed-points`): `‖ϖ𝔇(A)ᵀμ‖_{∞,(-3)} ≤ 2C‖ϖμ‖_{∞,(-3)}`, where `C` is the constant of
the transpose of the derivative of the remainder at `T(A)`, `‖T(A)‖_{∞,(-1)} ≤ m`, and `C` times the
constant of `Hᵀ` is at most `1/2`. -/
theorem IsLinearisingOn.landauValueNorm_fderiv_transpose_le {C : Forms → Rows}
    {δ ε C₂ C₃ C_Q C_K r BT m : ℝ} (h : IsLinearisingOn hG ΩD U J r C) (hA : 𝑣[A] < r)
    (hδ : 0 ≤ δ) (hε : 0 < ε) (hCK : 0 ≤ C_K) (hRM : 4 * (S.L : ℝ) ≤ RM)
    (hrow : ConstraintRemainderRowBounds U ε C₂ C₃ C_Q C_K) (hw : RetainedAverageWeight S δ w)
    (hBT : 0 ≤ BT) (hHt : ∀ X : Forms, 𝑙[w, Hᵀ X] ≤ BT * 𝑝[w, X]) (hT : 𝑣[T[C] A] ≤ m)
    (hm : S.L * m ≤ ε / 2)
    (hsmall : BT * (16 * N * (retainedAverageWeightLoss S δ * (C_K * (S.L * m)))) ≤ 1 / 2)
    (μ : Rows) :
    𝑝[w, retainedConstraintTranspose ΩD (fderiv ℂ C A).toLinearMap μ] ≤
      2 * (16 * N * (retainedAverageWeightLoss S δ * (C_K * (S.L * m)))) * 𝑙[w, μ] := by
  have hL : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
  have hm₀ : 0 ≤ m := (landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _).trans hT
  have hE : 0 ≤ retainedAverageWeightLoss S δ := by unfold retainedAverageWeightLoss; positivity
  have ht₀ := constraintSize_nonneg (T[C] A)
  have ht : S.L * 𝑣[T[C] A] ≤ S.L * m := mul_le_mul_of_nonneg_left hT hL
  -- the remainder is analytic at `T(A)`, and the equation holds near `A`
  have hR : AnalyticAt ℂ (retainedConstraintRemainder ΩD U) (T[C] A) :=
    analyticAt_pi_iff.2 fun b ↦ hrow.analytic b.val _ _ ht₀
      (ht.trans (hm.trans (half_le_self hε.le)))
      (constraintSize_le_on_support (by linarith) _ b.val)
  have hEq : C =ᶠ[𝓝 A] fun X ↦ retainedConstraintRemainder ΩD U (X - H (C X)) := by
    filter_upwards [(isOpen_lt (continuous_landauValueNorm (N := N) (ι := Fin 4)
      (fun _ : Bp S ↦ 1) (-1)) continuous_const).mem_nhds hA] with X hX
    exact (h.solves X (le_of_lt hX)).2
  refine retained_triple_linearising_transpose_le ΩD H Hᵀ
    (retainedDivergence_liftTranspose_pair ΩD H) (fderiv ℂ C A).toLinearMap
    (fderiv ℂ (retainedConstraintRemainder ΩD U) (T[C] A)).toLinearMap
    (retainedDivergence_linearising_derivative_equation ΩD U H C A (h.analytic A hA.le) hR hEq)
    w hw.1 (by positivity) hBT hsmall (fun ν ↦ ?_) hHt μ
  have hν := retainedTripleLayerOrderThreeNorm_nonneg ΩD w ν
  refine (retained_triple_remainder_transposes ΩD hδ hε le_rfl hCK hRM hrow w hw (T[C] A)
    (ht.trans hm) ν hν
    ((retainedTripleLayerOrderThreeNorm_le ΩD w (fun y ↦ (hw.1 y).le) ν hν).1 le_rfl)).1.trans ?_
  gcongr

variable (hG ΩD J) in
/-- **The transpose of the lift `H`** (Core, `eq:minimiser-transpose-weighted`):
`‖ϖHᵀ(D^*_U K + p)‖_{∞,(-3)} ≤ B'_T(‖ϖK‖_{∞,(-2)} + ‖ϖp‖_{∞,(-3)})`, with `B'_T = 32NBC` for the
bound `B` of `H` and the sum `C` over the blocks. -/
theorem retainedTripleLayerOrderThreeNorm_liftTranspose_le {B θ σ Csum : ℝ}
    (hV : ∀ i x, U i x ∈ G.complexified) (hTrans : ∀ y : Bp S, VectorBlockTransports S U y 2)
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ RM) (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hCsum : 0 ≤ Csum)
    (hSum : ∀ c : Bp S, ∑ y : Bp S, Real.exp (-((θ - σ) * dB S y c)) ≤ Csum)
    (hH : RetainedLinearisingHBound ΩD U H B θ) (hw : landauWeightOfRate σ w)
    {K : Form2 N (SequenceAverages.N0 S)} (hK : ∀ i j x, K i j x = -K j i x) (p : Forms) :
    𝑙[w, Hᵀ (Ds2 (aC S) U K + p)] ≤ 32 * N * (B * Csum) * (𝑘[w, K] + 𝑝[w, p]) := by
  have hw₀ (y : Bp S) := (hw.1 y).le
  have hk := landauValueNorm_nonneg w hw₀ (-2) (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2)
  have hp := landauValueNorm_nonneg w hw₀ (-3) p
  have h := retained_divergence_lift_transpose_weighted hG ΩD U H Hᵀ
    (retainedDivergence_liftTranspose_pair ΩD H) (retainedLinearisingHpi_mem hG ΩD U J) hV hTrans
    hRM hB hθ hCsum hSum hH w hw K 0 p hK hk le_rfl hp
    (fun i j x ↦ landauSiteWeight_mul_vectorBlockSpacing_pow_mul_norm_le w 2
      (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2) (i, j) x)
    (fun x ↦ by simp) (fun i x ↦ landauSiteWeight_mul_vectorBlockSpacing_pow_mul_norm_le w 3 p i x)
  have hf : landauDivergenceCurrent U K 0 p = Ds2 (aC S) U K + p := by
    ext1 i; ext1 x
    simp [landauDivergenceCurrent, D0, Dfw, Ad]
  rw [hf] at h
  refine ((retainedTripleLayerOrderThreeNorm_le ΩD w hw₀ _ (by positivity)).2 h).trans ?_
  have hc : 0 ≤ N * (B * Csum) * 𝑝[w, p] := by positivity
  linarith

/-! ### The derivative of the exponential chart, with weights -/

/-- **The values at a neighbouring site in the units of the site** (Core, `eq:neighbour-weights`): a
value of order `k` at `x - ae_ν` costs the factor `e^{6ρ}L^k` in the units of `x`. -/
theorem landauSiteWeight_mul_norm_sub_unit_le {ι : Type*} [Finite ι] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ RM) (hw : landauWeightOfRate ρ w) (k : ℕ)
    (f : ι → Site (SequenceAverages.N0 S) → Mat) (i : ι) (x : Site (SequenceAverages.N0 S))
    (ν : Fin 4) :
    landauSiteWeight w x * vectorBlockSpacing S x ^ k * ‖f i (x - unit _ ν)‖ ≤
      Real.exp (6 * ρ) * S.L ^ k * landauValueNorm w (-k) f := by
  set z := x - unit _ ν
  have hω : 0 ≤ landauSiteWeight w z := (hw.1 _).le
  have hx := (vectorBlockSpacing_pos S x).le
  obtain ⟨hnear, hspacing⟩ := landau_near_weight_spacing hρ hRM w hw x z
    ((d1_sub_unit_le x ν).trans (by norm_num))
  calc _ ≤ Real.exp (6 * ρ) * landauSiteWeight w z * (S.L * vectorBlockSpacing S z) ^ k *
          ‖f i z‖ := by gcongr
    _ = Real.exp (6 * ρ) * S.L ^ k *
          (landauSiteWeight w z * vectorBlockSpacing S z ^ k * ‖f i z‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (landauSiteWeight_mul_vectorBlockSpacing_pow_mul_norm_le w k f i z) (by positivity)

/-- **The source `q₁` of the exponential chart** (Supplement, the proof of `lem:chart-source`):
`q₁ = 𝒟ᵀ(D^*_{e^{ia₀A}U}K + q) - D^*_U K` satisfies
`‖ϖq₁‖_{∞,(-3)} ≤ 64L³e^{6ρ}‖A‖_{∞,(-1)}‖ϖK‖_{∞,(-2)} + 2‖ϖq‖_{∞,(-3)}` for a weight of rate `ρ`. -/
theorem landauValueNorm_expDeriv_sub_le {ρ : ℝ} (hU : IsGField G U) (hρ : 0 ≤ ρ)
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ RM) (hw : landauWeightOfRate ρ w) (hA : S.L * 𝑣[A] ≤ 1 / 32)
    (K : Form2 N (SequenceAverages.N0 S)) (q : Forms) :
    𝑝[w, expDeriv (aC S) (-A) (Ds2 (aC S) (expMul (aC S) A U) K + q) - Ds2 (aC S) U K] ≤
      64 * S.L ^ 3 * Real.exp (6 * ρ) * 𝑣[A] * 𝑘[w, K] + 2 * 𝑝[w, q] := by
  have hw₀ (y : Bp S) := (hw.1 y).le
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hu : 0 ≤ 𝑣[A] := landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _
  have hk := landauValueNorm_nonneg w hw₀ (-2) (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2)
  have he : 1 ≤ Real.exp (6 * ρ) := Real.one_le_exp (by positivity)
  refine landauValueNorm_le w (-3) _ fun μ x ↦ ?_
  rw [neg_neg, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  set s := vectorBlockSpacing S x
  set ω := landauSiteWeight w x with hω
  have hs₀ : 0 < s := vectorBlockSpacing_pos S x
  have hω₀ : 0 < ω := hw.1 _
  have has : a0 S ≤ s := a0_le_correctionSpacing S x
  -- the values of `A` and `K` at the bond, in the units of `x`
  have hA₁ (ν : Fin 4) : ‖A ν (x - unit _ ν)‖ ≤ S.L * 𝑣[A] / s := by
    rw [le_div_iff₀' hs₀]
    simpa [landauSiteWeight] using landauSiteWeight_mul_norm_sub_unit_le (w := fun _ ↦ 1) le_rfl
      hRM ⟨fun _ ↦ one_pos, by simp⟩ 1 A ν x ν
  have hA₀ : ‖A μ x‖ ≤ S.L * 𝑣[A] / s := by
    have h := vectorBlockSpacing_pow_mul_norm_le_landauValueNorm 1 A μ x
    rw [pow_one, Nat.cast_one] at h
    rw [le_div_iff₀' hs₀]
    exact h.trans (le_mul_of_one_le_left hu hL)
  have hK₁ (ν : Fin 4) :
      ‖K ν μ (x - unit _ ν)‖ ≤ Real.exp (6 * ρ) * S.L ^ 2 * 𝑘[w, K] / (ω * s ^ 2) := by
    rw [le_div_iff₀' (by positivity)]
    exact landauSiteWeight_mul_norm_sub_unit_le hρ hRM hw 2 (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2)
      (ν, μ) x ν
  have hK₀ (ν : Fin 4) : ‖K ν μ x‖ ≤ Real.exp (6 * ρ) * S.L ^ 2 * 𝑘[w, K] / (ω * s ^ 2) := by
    rw [le_div_iff₀' (by positivity)]
    exact (landauSiteWeight_mul_vectorBlockSpacing_pow_mul_norm_le w 2
      (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2) (ν, μ) x).trans (le_mul_of_one_le_left hk
        (one_le_mul_of_one_le_of_one_le he (one_le_pow₀ hL)))
  have hγ : a0 S * (S.L * 𝑣[A] / s) ≤ 1 / 32 := by
    rw [mul_div_assoc', div_le_iff₀ hs₀]
    calc _ ≤ s * (1 / 32) := mul_le_mul has hA (by positivity) hs₀.le
      _ = _ := mul_comm _ _
  have hdiv := norm_expDeriv_Ds2_expMul_sub_le (a0_pos S) hU hγ hA₀ (fun ν _ ↦ hA₁ ν)
    (fun ν _ ↦ hK₀ ν) fun ν _ ↦ hK₁ ν
  -- the source `q`
  have hAx : ‖aC S‖ * ‖(-A) μ x‖ ≤ 1 / 4 := by
    rw [show ‖aC S‖ = a0 S from Complex.norm_of_nonneg (a0_pos S).le, Pi.neg_apply, Pi.neg_apply,
      norm_neg]
    linarith [mul_le_mul_of_nonneg_left hA₀ (a0_pos S).le]
  have hq := norm_expDeriv_le hAx q
  have hqx := landauSiteWeight_mul_vectorBlockSpacing_pow_mul_norm_le w 3 q μ x
  rw [map_add, add_sub_right_comm]
  calc _ ≤ ω * s ^ 3 * (64 * (S.L * 𝑣[A] / s) *
          (Real.exp (6 * ρ) * S.L ^ 2 * 𝑘[w, K] / (ω * s ^ 2)) + 2 * ‖q μ x‖) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hdiv hq)) (by positivity)
    _ = 64 * S.L ^ 3 * Real.exp (6 * ρ) * 𝑣[A] * 𝑘[w, K] + 2 * (ω * s ^ 3 * ‖q μ x‖) := by
        field_simp
    _ ≤ _ := by gcongr

/-! ### The derivative of the chart -/

variable (hG ΩD U J) in
/-- **The field in the Landau gauge of `U`** (Supplement, `lem:chart-source`):
`W = e^{ia₀T(A)}U`, with the linearising transformation `T(A) = A - H𝖣(A)` of the map `C = 𝖣`. -/
def landauChartField (C : Forms → Rows) (A : Forms) : Config N (SequenceAverages.N0 S) :=
  AverageHolo.moveC U (aC S • T[C] A)

variable (hG ΩD U J) in
/-- **The derivative of the chart `A' ↦ W(A') = e^{ia₀T(A')}U` at `A`** (Supplement,
`lem:chart-source`): the linear map `τ` of the `1`-forms with
`W(A + sδ) = e^{ia₀(sτδ + O(s²))}W(A)`. -/
def IsChartDerivative (C : Forms → Rows) (A : Forms) (τ : Forms →ₗ[ℂ] Forms) : Prop :=
  ∀ δ i x, HasDerivAt (fun s : ℂ ↦ ((landauChartField hG ΩD U J C (A + s • δ) i x *
    (landauChartField hG ΩD U J C A i x)⁻¹ : Matˣ) : Mat)) ((Complex.I * aC S) • τ δ i x) 0

/-- **The derivative of the chart exists** (Supplement, the proof of `lem:chart-source`): it is
`τ = 𝒟 ∘ (I - H𝔇(A))`. -/
theorem isChartDerivative_expDeriv_comp {C : Forms → Rows} (hC : DifferentiableAt ℂ C A) :
    IsChartDerivative hG ΩD U J C A (expDeriv (aC S) (T[C] A) ∘ₗ
      (LinearMap.id - H ∘ₗ (fderiv ℂ C A).toLinearMap)) := by
  intro δ i x
  have hl : HasDerivAt (fun s : ℂ ↦ A + s • δ) δ 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const δ).const_add A
  have hD : HasDerivAt (fun s : ℂ ↦ C (A + s • δ)) (fderiv ℂ C A δ) 0 :=
    hC.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hT : HasDerivAt (fun s : ℂ ↦ T[C] (A + s • δ)) (δ - H (fderiv ℂ C A δ)) 0 :=
    hl.sub ((LinearMap.toContinuousLinearMap H).hasFDerivAt.comp_hasDerivAt 0 hD)
  have h := hasDerivAt_expMul_mul_inv (aC S) U hT i x
  simp only [expMul_eq_moveC, zero_smul, add_zero] at h
  exact h

/-- **The derivative of the chart is unique**: `τδ = 𝒟(δ - H𝔇(A)δ)`. -/
theorem IsChartDerivative.apply_eq {C : Forms → Rows} {τ : Forms →ₗ[ℂ] Forms}
    (h : IsChartDerivative hG ΩD U J C A τ) (hC : DifferentiableAt ℂ C A) (δ : Forms) :
    τ δ = expDeriv (aC S) (T[C] A) (δ - H (fderiv ℂ C A δ)) := by
  ext1 i; ext1 x
  exact smul_right_injective _ (mul_ne_zero Complex.I_ne_zero (aC_ne S))
    ((h δ i x).unique (isChartDerivative_expDeriv_comp hC δ i x))

/-- **The transpose of the derivative of the chart** (Supplement, the proof of `lem:chart-source`):
`⟨𝒟(δ - H𝔇(A')δ), f⟩ = ⟨δ, 𝒟ᵀf - 𝔇(A')ᵀHᵀ𝒟ᵀf⟩`. -/
theorem pair1_chart_derivative (C' : Forms →ₗ[ℂ] Rows) (A₁ δ f : Forms) :
    pair1 (aC S) (expDeriv (aC S) A₁ (δ - H (C' δ))) f =
      pair1 (aC S) δ (expDeriv (aC S) (-A₁) f -
        retainedConstraintTranspose ΩD C' (Hᵀ (expDeriv (aC S) (-A₁) f))) := by
  set g := expDeriv (aC S) (-A₁) f
  have h : pair1 (aC S) (H (C' δ)) g =
      pair1 (aC S) δ (retainedConstraintTranspose ΩD C' (Hᵀ g)) := by
    rw [← retainedDivergence_liftTranspose_pair ΩD H g (C' δ), wpair_symm, ← pairForm1_apply,
      pairForm1_symm]
    exact (transpose_spec _ _ _ _ _ _).symm
  rw [pair1_expDeriv, pair1_sub_right, ← h, ← pairForm1_apply, map_sub, LinearMap.sub_apply,
    pairForm1_apply, pairForm1_apply]

/-! ### The bounds of the linearising transformation and of the transposes -/

variable (hG ΩD U J) in
/-- **The bounds which `lem:chart-source` uses** (Core, `prop:linearising` and the proof of
`prop:triple-fixed-points`), at a field `U` with the operator `H` of the pair `(U, J)`, for the
Dirichlet domain `ΩD`, for the forms with `‖A‖_{∞,(-1)} ≤ a` and the weights of rate `θ`. -/
structure LinearisingTransposeBounds (θ a BT CD : ℝ) : Prop where
  /-- There is a linearising map on a ball of a radius larger than `a`. -/
  exists_isLinearisingOn : ∃ r C, a < r ∧ IsLinearisingOn hG ΩD U J r C
  /-- `‖T(A)‖_{∞,(-1)} ≤ 3‖A‖_{∞,(-1)}`. -/
  transform_le : ∀ ⦃r C⦄, IsLinearisingOn hG ΩD U J r C → ∀ ⦃A : Forms⦄, 𝑣[A] < r → 𝑣[A] ≤ a →
    𝑣[T[C] A] ≤ 3 * 𝑣[A]
  /-- `‖ϖ𝔇(A)ᵀμ‖_{∞,(-3)} ≤ C_D‖A‖_{∞,(-1)}‖ϖμ‖_{∞,(-3)}`. -/
  fderiv_transpose_le : ∀ ⦃r C⦄, IsLinearisingOn hG ΩD U J r C → ∀ ⦃A : Forms⦄, 𝑣[A] < r →
    𝑣[A] ≤ a → ∀ ⦃w : Bp S → ℝ⦄, landauWeightOfRate θ w → ∀ μ : Rows,
      𝑝[w, retainedConstraintTranspose ΩD (fderiv ℂ C A).toLinearMap μ] ≤ CD * 𝑣[A] * 𝑙[w, μ]
  /-- `‖ϖHᵀ(D^*_U K + p)‖_{∞,(-3)} ≤ B_T(‖ϖK‖_{∞,(-2)} + ‖ϖp‖_{∞,(-3)})`. -/
  liftTranspose_le : ∀ ⦃w : Bp S → ℝ⦄, landauWeightOfRate θ w →
    ∀ ⦃K : Form2 N (SequenceAverages.N0 S)⦄, (∀ i j x, K i j x = -K j i x) → ∀ p : Forms,
      𝑙[w, Hᵀ (Ds2 (aC S) U K + p)] ≤ BT * (𝑘[w, K] + 𝑝[w, p])

/-- The bounds of `LinearisingTransposeBounds` from one linearising map, the bounds of the rows of
the remainder of the constraint, and the bound of `Hᵀ`, for a small radius `a`. -/
theorem LinearisingTransposeBounds.of_pairAt {C₀ : Forms → Rows}
    {B θ₀ θ δ ε κ κ' C₂ C₃ C_Q C_K a BT : ℝ}
    (h₀ : RetainedLinearisingPairAt ΩD U H B θ₀ ε κ κ' C₀)
    (hrow : ConstraintRemainderRowBounds U ε C₂ C₃ C_Q C_K) (hε : 0 < ε) (hCK : 0 ≤ C_K)
    (hRM : 4 * (S.L : ℝ) ≤ RM) (hδ : 0 ≤ δ) (hθδ : θ ≤ δ / 8) (hBT : 0 ≤ BT)
    (hHt : ∀ ⦃w : Bp S → ℝ⦄, landauWeightOfRate θ w →
      ∀ ⦃K : Form2 N (SequenceAverages.N0 S)⦄, (∀ i j x, K i j x = -K j i x) → ∀ p : Forms,
        𝑙[w, Hᵀ (Ds2 (aC S) U K + p)] ≤ BT * (𝑘[w, K] + 𝑝[w, p]))
    (ha : a < retainedLinearisingRadius S.L ε κ κ' B) (haε : S.L * (3 * a) ≤ ε / 2)
    (hsmall : BT * (16 * N * (retainedAverageWeightLoss S δ * (C_K * (S.L * 3)))) * a ≤ 1 / 2) :
    LinearisingTransposeBounds hG ΩD U J θ a BT
      (2 * (16 * N * (retainedAverageWeightLoss S δ * (C_K * (S.L * 3))))) where
  exists_isLinearisingOn := ⟨_, C₀, ha, h₀.isLinearisingOn⟩
  transform_le _ _ hC _ hAr hAa := hC.landauValueNorm_transform_le h₀ hAr.le (hAa.trans ha.le)
  liftTranspose_le := hHt
  fderiv_transpose_le r C hC A hAr hAa w hw μ := by
    have hE : 0 ≤ retainedAverageWeightLoss S δ := by unfold retainedAverageWeightLoss; positivity
    set M : ℝ := 16 * N * (retainedAverageWeightLoss S δ * (C_K * (S.L * 3))) with hM
    have hM₀ : 0 ≤ M := by positivity
    have hMA : 16 * N * (retainedAverageWeightLoss S δ * (C_K * (S.L * (3 * 𝑣[A])))) =
        M * 𝑣[A] := by rw [hM]; ring
    -- the bound of `Hᵀ` at `K = 0`
    have hHt₀ (X : Forms) : 𝑙[w, Hᵀ X] ≤ BT * 𝑝[w, X] := by
      have h := hHt hw (K := 0) (fun _ _ _ ↦ by simp) X
      have h0 : 𝑘[w, (0 : Form2 N (SequenceAverages.N0 S))] ≤ 0 :=
        landauValueNorm_le w (-2) _ fun i x ↦ by simp
      rw [WalkFamilies.Ds2_zero, zero_add] at h
      exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hBT)
    have h := hC.landauValueNorm_fderiv_transpose_le hAr hδ hε hCK hRM hrow
      (retainedLinearisingWeight_mono w hθδ hw) hBT hHt₀
      (hC.landauValueNorm_transform_le h₀ hAr.le (hAa.trans ha.le))
      (haε.trans' (by gcongr)) ?_ μ
    · rwa [hMA, ← mul_assoc] at h
    · rw [hMA, ← mul_assoc]
      exact hsmall.trans' (mul_le_mul_of_nonneg_left hAa (mul_nonneg hBT hM₀))

/-! ### The source -/

/-- A source tested with forms with values in `𝔤^c` may be taken with values in `𝔤^c`. -/
theorem pair1_add_piF1 (hG : G.LieInput) {δ : Forms} (hδ : ∀ i x, δ i x ∈ G.lieC)
    (f q : Forms) :
    pair1 (aC S) δ (f + piF1 hG Set.univ q) = pair1 (aC S) δ (f + q) := by
  rw [pair1_add_right, pair1_add_right]
  simp only [pair1, pair0, piF1_univ_apply, ntr_mul_proj hG (hδ _ _)]

/-- **The constant `C_τ` of `lem:chart-source`** for a block size `L` and the constants of
`LinearisingTransposeBounds`; the factor `√N` is the cost of the projection to `𝔤^c`. -/
def chartSourceConstant (N L : ℕ) (θ a BT CD : ℝ) : ℝ :=
  Real.sqrt N * (192 * L ^ 3 * Real.exp (6 * θ) + 2 +
    CD * BT * (1 + a * (192 * L ^ 3 * Real.exp (6 * θ) + 2)))

omit [NeZero N] in
theorem chartSourceConstant_nonneg (L : ℕ) (θ : ℝ) {a BT CD : ℝ} (ha : 0 ≤ a) (hBT : 0 ≤ BT)
    (hCD : 0 ≤ CD) : 0 ≤ chartSourceConstant N L θ a BT CD := by
  unfold chartSourceConstant; positivity

/-- **The source `q'`** (Supplement, the proof of `lem:chart-source`):
`τᵀ(D^*_W K + q) = D^*_U K + q'` with `q' = q₁ - 𝔇(A)ᵀHᵀ(D^*_U K + q₁)`. -/
theorem LinearisingTransposeBounds.exists_source {θ a BT CD r : ℝ}
    (h : LinearisingTransposeBounds hG ΩD U J θ a BT CD) (hU : IsGField G U) (hθ : 0 ≤ θ)
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ RM) (ha : S.L * (3 * a) ≤ 1 / 32) (hBT : 0 ≤ BT) (hCD : 0 ≤ CD)
    {C : Forms → Rows} (hC : IsLinearisingOn hG ΩD U J r C) (hAr : 𝑣[A] < r) (hAa : 𝑣[A] ≤ a)
    {τ : Forms →ₗ[ℂ] Forms} (hτ : IsChartDerivative hG ΩD U J C A τ)
    {K : Form2 N (SequenceAverages.N0 S)} (hK : ∀ i j x, K i j x = -K j i x) (q : Forms)
    (hw : landauWeightOfRate θ w) :
    ∃ q' : Forms,
      (∀ δ, pair1 (aC S) (τ δ) (Ds2 (aC S) (landauChartField hG ΩD U J C A) K + q) =
        pair1 (aC S) δ (Ds2 (aC S) U K + q')) ∧
      𝑝[w, q'] ≤ (192 * S.L ^ 3 * Real.exp (6 * θ) + 2 +
        CD * BT * (1 + a * (192 * S.L ^ 3 * Real.exp (6 * θ) + 2))) *
          (𝑣[A] * 𝑘[w, K] + 𝑝[w, q]) := by
  have hw₀ (y : Bp S) := (hw.1 y).le
  have hTA := h.transform_le hC hAr hAa
  set C₁ : ℝ := 192 * S.L ^ 3 * Real.exp (6 * θ) + 2 with hC₁
  set u := 𝑣[A]
  set k := 𝑘[w, K]
  set p := 𝑝[w, q]
  have hC₁₀ : 0 ≤ C₁ := by positivity
  have hu₀ : 0 ≤ u := landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _
  have hk₀ : 0 ≤ k := landauValueNorm_nonneg w hw₀ _ _
  have hp₀ : 0 ≤ p := landauValueNorm_nonneg w hw₀ _ _
  -- the source `q₁` of the exponential chart
  set f := expDeriv (aC S) (-T[C] A) (Ds2 (aC S) (landauChartField hG ΩD U J C A) K + q)
  set q₁ := f - Ds2 (aC S) U K with hq₁
  have hq₁le : 𝑝[w, q₁] ≤ C₁ * (u * k + p) := by
    have h₁ := landauValueNorm_expDeriv_sub_le hU hθ hRM hw
      (ha.trans' (mul_le_mul_of_nonneg_left (hTA.trans (by gcongr)) (Nat.cast_nonneg _))) K q
    rw [expMul_eq_moveC] at h₁
    have h₂ : 0 ≤ 192 * (S.L : ℝ) ^ 3 * Real.exp (6 * θ) * p := by positivity
    have h₃ : 0 ≤ u * k := by positivity
    calc _ ≤ 64 * S.L ^ 3 * Real.exp (6 * θ) * (3 * u) * k + 2 * p := h₁.trans (by gcongr)
      _ ≤ _ := by rw [hC₁]; linarith
  -- the source `q₂ = 𝔇(A)ᵀHᵀ(D^*_U K + q₁)`
  set q₂ := retainedConstraintTranspose ΩD (fderiv ℂ C A).toLinearMap (Hᵀ f)
  have hq₂le : 𝑝[w, q₂] ≤ CD * BT * (1 + a * C₁) * (u * k + p) := by
    have h₁ := h.liftTranspose_le hw hK q₁
    rw [hq₁, add_sub_cancel] at h₁
    calc _ ≤ CD * u * (BT * (k + 𝑝[w, q₁])) :=
          (h.fderiv_transpose_le hC hAr hAa hw _).trans (by gcongr)
      _ ≤ CD * u * (BT * (k + C₁ * (u * k + p))) := by gcongr
      _ = CD * BT * (u * k + u * (C₁ * (u * k + p))) := by ring
      _ ≤ CD * BT * (u * k + p + a * (C₁ * (u * k + p))) := by
        gcongr
        exact le_add_of_nonneg_right hp₀
      _ = _ := by ring
  refine ⟨q₁ - q₂, fun δ ↦ ?_, (retainedTripleValueNorm_sub_le w hw₀ _ _ _).trans ?_⟩
  · rw [hτ.apply_eq (hC.analytic A hAr.le).differentiableAt,
      show Ds2 (aC S) U K + (q₁ - q₂) = f - q₂ by rw [hq₁]; abel]
    exact pair1_chart_derivative (fderiv ℂ C A).toLinearMap (T[C] A) δ _
  · rw [add_mul]
    exact add_le_add hq₁le hq₂le

/-- **A source in divergence form through the derivative of the chart** (Supplement,
`lem:chart-source`), at one field `U` and for any Dirichlet domain, from the bounds
`LinearisingTransposeBounds`: there is a `1`-form `q'` with `τᵀ(D^*_W K + q) = D^*_U K + q'` and
`‖ϖq'‖_{∞,(-3)} ≤ C_τ(‖A‖_{∞,(-1)}‖ϖK‖_{∞,(-2)} + ‖ϖq‖_{∞,(-3)})`, first for the pairing with all
matrix valued forms, and secondly with values in `𝔤^c`, for the pairing with the forms with values
in `𝔤^c`. -/
theorem LinearisingTransposeBounds.chart_source {θ a BT CD r : ℝ}
    (h : LinearisingTransposeBounds hG ΩD U J θ a BT CD) (hU : IsGField G U) (hθ : 0 ≤ θ)
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ RM) (ha : S.L * (3 * a) ≤ 1 / 32) (hBT : 0 ≤ BT) (hCD : 0 ≤ CD)
    {C : Forms → Rows} (hC : IsLinearisingOn hG ΩD U J r C) (hAr : 𝑣[A] < r) (hAa : 𝑣[A] ≤ a)
    {τ : Forms →ₗ[ℂ] Forms} (hτ : IsChartDerivative hG ΩD U J C A τ)
    {K : Form2 N (SequenceAverages.N0 S)} (hK : ∀ i j x, K i j x = -K j i x) (q : Forms)
    (hw : landauWeightOfRate θ w) :
    (∃ q' : Forms,
      (∀ δ, pair1 (aC S) (τ δ) (Ds2 (aC S) (landauChartField hG ΩD U J C A) K + q) =
        pair1 (aC S) δ (Ds2 (aC S) U K + q')) ∧
      𝑝[w, q'] ≤ chartSourceConstant N S.L θ a BT CD * (𝑣[A] * 𝑘[w, K] + 𝑝[w, q])) ∧
    ∃ q' : Forms, (∀ i x, q' i x ∈ G.lieC) ∧
      (∀ δ, (∀ i x, δ i x ∈ G.lieC) →
        pair1 (aC S) (τ δ) (Ds2 (aC S) (landauChartField hG ΩD U J C A) K + q) =
          pair1 (aC S) δ (Ds2 (aC S) U K + q')) ∧
      𝑝[w, q'] ≤ chartSourceConstant N S.L θ a BT CD * (𝑣[A] * 𝑘[w, K] + 𝑝[w, q]) := by
  obtain ⟨q', hpair, hbound⟩ := h.exists_source hU hθ hRM ha hBT hCD hC hAr hAa hτ hK q hw
  have hw₀ (y : Bp S) := (hw.1 y).le
  have hN : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.pos N)
  have hq'₀ : 0 ≤ 𝑝[w, q'] := landauValueNorm_nonneg w hw₀ _ _
  rw [chartSourceConstant, mul_assoc (Real.sqrt N)]
  have hbound' := mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg N)
  refine ⟨⟨q', hpair, (le_mul_of_one_le_left hq'₀ hN).trans hbound'⟩, piF1 hG Set.univ q',
    fun i x ↦ ?_, fun δ hδ ↦ (hpair δ).trans (pair1_add_piF1 hG hδ _ _).symm,
    (retainedTripleCompression_value_bound hG Set.univ w hw₀ _ _).trans hbound'⟩
  rw [piF1_univ_apply]
  exact proj_mem hG _

end CoreLean.RetainedVariational
