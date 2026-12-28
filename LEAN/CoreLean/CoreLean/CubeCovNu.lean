module

public import CoreLean.P3B2
public import CoreLean.LIIg
public import CoreLean.WilsonLoop.Core.RetainedSupportUniv
public import CoreLean.P3B8

@[expose] public section

/-! # `prop:cube-gauge`, CG7c-b1: the constraint of the trivial data under a constant transformation

Proof of `prop:cube-gauge`, "The covariance (iii)": "the constraint field being covariant under constant
transformations". At the trivial data `V₀ = id` and for a unitary constant `c`, the moved data `e^{iAd_cB}` are the
transform of the moved data `e^{iB}` by `c` (`movedData_Ad`, `expU_conj`); the layer configurations of a transform by a
constant are the transforms of the layer configurations (`layerConfig_gauge_const`, from `layerConfig_gauge_at_bond`
at the layer bonds, `id` elsewhere), and those of the trivial data are trivial (`layerConfig_one`). Where the
mean transports of the layer configurations of `V` lie in the chart of the mean, those of `V^c` are their conjugates
(`blockTransport_unitary_covariant`), the endpoint factors of the principal constraint are conjugated
(`constraintFactor_const`, `LogM_conj`), and so are the quotients and the constraint field
(`constraintField_const`).
Near `B = 0` the mean charts hold (`layerCharts_germ`: the exponents are holomorphic in `B` and vanish at `0`), so that
the background constraint of the trivial data commutes with `Ad_c` there (`backgroundConstraint_Ad_germ`).
* `layerConfig_gauge_const`, `layerConfig_one`, `movedData_Ad`, `constraintFactor_const`, `constraintField_const`,
  `layerConfig_moved_differentiableAt`, `layerCharts_germ`, `backgroundConstraint_Ad_germ`. -/

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages RelativeAverage
  RetainedVariational BlockPaths LatticePaths LevelsBridge PairConcrete SFBounds WalkLocal RetainedGauge

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable (T : SeqDom)

/-- The layer configurations of the transform of data by a constant. -/
theorem layerConfig_gauge_const (V : LBond T → GLN) (c : GLN) (j : ℕ) :
    layerConfig T (gaugeLayerData T V (fun _ => c)) j = (layerConfig T V j).gauge (fun _ => c) := by
  funext μ x
  by_cases hc : IsLayerBond T (j, levelPoint T j x, μ)
  · rw [layerConfig_gauge_at_bond T V (fun _ => c) μ x hc]; rfl
  · simp [layerConfig, hc, Config.gauge]

/-- The layer configurations of the trivial data are trivial. -/
theorem layerConfig_one {V₀ : LBond T → GLN} (hV₀ : ∀ b, V₀ b = 1) (j : ℕ) :
    layerConfig T V₀ j = oneC := by
  funext μ x
  by_cases hc : IsLayerBond T (j, levelPoint T j x, μ)
  · simp only [layerConfig, hc, dite_true, oneC]; exact hV₀ _
  · simp [layerConfig, hc, oneC]

/-- The moved trivial data by `Ad_cB` are the transform by `c` of the moved data by `B`. -/
theorem movedData_Ad {V₀ : LBond T → GLN} (hV₀ : ∀ b, V₀ b = 1) (c : GLN) (B : LBond T → Mat) :
    retainedBackgroundMovedData V₀ (fun b => Ad c (B b)) =
      gaugeLayerData T (retainedBackgroundMovedData V₀ B) (fun _ => c) := by
  funext b
  simp only [retainedBackgroundMovedData, gaugeLayerData, hV₀, mul_one]
  rw [expU_conj, Ad_smul]

/-- **The endpoint factors of the principal constraint of a transform by a unitary constant**, where the mean
transports of the layer configurations lie in the chart of the mean. -/
theorem constraintFactor_const {V₀ : LBond T → GLN} (hV₀ : ∀ b, V₀ b = 1) (V : LBond T → GLN) {c : GLN}
    (hc : IsU c)
    (hY : ∀ n < T.k, ∀ (z : Site (nn (hS T) T.mT T.k n)) (x : Pts (hS T)) i,
      ‖expsG (layerConfig T V n) z (hS T) x i‖ ≤ 1 / 512) {j : ℕ} (hj : j ≤ T.k) (y : Tor (ellT T.L T.mT)) :
    principalConstraintFactor T V₀ (gaugeLayerData T V (fun _ => c)) j y =
      c * principalConstraintFactor T V₀ V j y * c⁻¹ := by
  cases j with
  | zero => simp [principalConstraintFactor]
  | succ n =>
    simp only [principalConstraintFactor]
    split_ifs
    · simp
    · rw [layerConfig_gauge_const, layerConfig_one T hV₀]
      have hb : ∀ x : Pts (hS T), blockTransport .mean ((layerConfig T V n).gauge (fun _ => c))
          (up (hS T) T.mT T.k n (crd T (n + 1) y)) (hS T) x =
          c * blockTransport .mean (layerConfig T V n) (up (hS T) T.mT T.k n (crd T (n + 1) y)) (hS T) x * c⁻¹ :=
        fun x => RetainedChainTransport.blockTransport_unitary_covariant .mean (layerConfig T V n) (fun _ => c) _ (hS T) x hc
          (fun _ i => hY n (by omega) _ x i)
      have h1 : ∀ x : Pts (hS T), blockTransport .mean (oneC : Config N (nn (hS T) T.mT T.k n))
          (up (hS T) T.mT T.k n (crd T (n + 1) y)) (hS T) x = 1 := fun x => trans_oneC _ _ _
      simp only [hb, h1, _root_.inv_one, mul_one]
      have hlog : ∀ x : Pts (hS T), Logarithm.principalLog (((c * blockTransport .mean (layerConfig T V n)
          (up (hS T) T.mT T.k n (crd T (n + 1) y)) (hS T) x * c⁻¹ : GLN)) : Mat) =
          Ad c (Logarithm.principalLog ((blockTransport .mean (layerConfig T V n)
            (up (hS T) T.mT T.k n (crd T (n + 1) y)) (hS T) x : GLN) : Mat)) := fun x => by
        rw [Units.val_mul, Units.val_mul]; exact Logarithm.principalLog_Ad c _
      simp only [hlog, ← Ad_sum, ← Ad_smul]
      rw [← expU_conj]

/-- **The principal constraint of a transform by a unitary constant** at the trivial data. -/
theorem constraintField_const {V₀ : LBond T → GLN} (hV₀ : ∀ b, V₀ b = 1) (V : LBond T → GLN) {c : GLN}
    (hc : IsU c)
    (hY : ∀ n < T.k, ∀ (z : Site (nn (hS T) T.mT T.k n)) (x : Pts (hS T)) i,
      ‖expsG (layerConfig T V n) z (hS T) x i‖ ≤ 1 / 512) (b : LBond T) :
    principalConstraintField T (gaugeLayerData T V (fun _ => c)) V₀ b =
      Ad c (principalConstraintField T V V₀ b) := by
  unfold principalConstraintField constraintQuotientWithFactor
  rw [constraintFactor_const T hV₀ V hc hY (j := b.scale) b.property.1,
    constraintFactor_const T hV₀ V hc hY (j := b.scale) b.property.1]
  have hq : (c * principalConstraintFactor T V₀ V b.scale b.val.2.1 * c⁻¹)⁻¹ * gaugeLayerData T V (fun _ => c) b *
      (c * principalConstraintFactor T V₀ V b.scale (T.bend b.scale b.val.2.1 b.val.2.2) * c⁻¹) * (V₀ b)⁻¹ =
      c * ((principalConstraintFactor T V₀ V b.scale b.val.2.1)⁻¹ * V b *
        principalConstraintFactor T V₀ V b.scale (T.bend b.scale b.val.2.1 b.val.2.2) * (V₀ b)⁻¹) * c⁻¹ := by
    simp only [gaugeLayerData, hV₀, _root_.inv_one, mul_one]
    group
  rw [hq, Ad_smul]
  congr 1
  show Logarithm.principalLog ((c * _ * c⁻¹ : GLN) : Mat) = Ad c (Logarithm.principalLog _)
  rw [Units.val_mul, Units.val_mul]
  exact Logarithm.principalLog_Ad c _

/-- The bonds of the layer configurations of the moved data are holomorphic in `B`. -/
theorem layerConfig_moved_differentiableAt {V₀ : LBond T → GLN} (n : ℕ) (B₀ : LBond T → Mat) (μ : Fin 4)
    (z : Site (nn (hS T) T.mT T.k n)) :
    DifferentiableAt ℂ (fun B : LBond T → Mat =>
      ((layerConfig T (retainedBackgroundMovedData V₀ B) n μ z : GLN) : Mat)) B₀ := by
  by_cases hq : IsLayerBond T (n, levelPoint T n z, μ)
  · simp only [layerConfig, hq, dite_true, retainedBackgroundMovedData, Units.val_mul, expU_val]
    have h1 : DifferentiableAt ℂ (fun B : LBond T → Mat => B ⟨_, hq⟩) B₀ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond T => Mat) ⟨_, hq⟩).differentiableAt
    exact ((NormedSpace.exp_analytic _).differentiableAt.comp B₀ (h1.const_smul Complex.I)).mul
      (differentiableAt_const _)
  · simp only [layerConfig, hq, dite_false]
    exact differentiableAt_const _

/-- **The mean charts of the layer configurations of the moved trivial data hold near `B = 0`.** -/
theorem layerCharts_germ {V₀ : LBond T → GLN} (hV₀ : ∀ b, V₀ b = 1) :
    ∀ᶠ B in 𝓝 (0 : LBond T → Mat), ∀ n < T.k, ∀ (z : Site (nn (hS T) T.mT T.k n)) (x : Pts (hS T)) i,
      ‖expsG (layerConfig T (retainedBackgroundMovedData V₀ B) n) z (hS T) x i‖ ≤ 1 / 512 := by
  have h0 : ∀ n, layerConfig T (retainedBackgroundMovedData V₀ (0 : LBond T → Mat)) n = oneC := fun n => by
    have e : retainedBackgroundMovedData V₀ (0 : LBond T → Mat) = V₀ := by
      funext b; simp [retainedBackgroundMovedData]
    rw [e, layerConfig_one T hV₀]
  refine (Set.finite_Iio T.k).eventually_all.2 fun n _ => ?_
  refine eventually_all.2 fun z => eventually_all.2 fun x => eventually_all.2 fun i => ?_
  have hd := expsG_differentiableAt (fun B : LBond T → Mat => layerConfig T (retainedBackgroundMovedData V₀ B) n)
    (p₀ := 0) (fun μ w => layerConfig_moved_differentiableAt T n 0 μ w) z (hS T) x
    (fun i => by rw [h0]; simp [holG, hol_oneC])
  have hc : ContinuousAt (fun B : LBond T → Mat =>
      ‖expsG (layerConfig T (retainedBackgroundMovedData V₀ B) n) z (hS T) x i‖) 0 :=
    ((continuous_apply i).continuousAt.comp hd.continuousAt).norm
  have hlt := hc.eventually_lt continuousAt_const (show
    ‖expsG (layerConfig T (retainedBackgroundMovedData V₀ (0 : LBond T → Mat)) n) z (hS T) x i‖ < 1 / 512 by
      rw [h0, WalkFamilies.expsG_oneC]; norm_num)
  exact hlt.mono fun _ h => h.le

/-- **The background constraint of the trivial data commutes with a unitary constant near `B = 0`.** -/
theorem backgroundConstraint_Ad_germ {V₀ : LBond T → GLN} (hV₀ : ∀ b, V₀ b = 1) {c : GLN} (hc : IsU c) :
    ∀ᶠ B in 𝓝 (0 : LBond T → Mat),
      retainedBackgroundConstraint V₀ (fun b => Ad c (B b)) = fun b => Ad c (retainedBackgroundConstraint V₀ B b) := by
  filter_upwards [layerCharts_germ T hV₀] with B hB
  funext b
  unfold retainedBackgroundConstraint
  rw [movedData_Ad T hV₀]
  exact constraintField_const T hV₀ _ hc hB b

end RetainedSmallField
end CoreLean

end
