module

public import CoreLean.AverageHoloLogRel
public import CoreLean.RetainedPairSpace
public import CoreLean.WilsonLoop.Lattice.GaugeTransform
public import Mathlib.Tactic.Monotonicity.Lemmas
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # The conjugations by a configuration depend continuously on it

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy": for a family of configurations whose values depend
continuously on a parameter, the conjugations by the values and by the transports along the paths of a bounded length
are uniformly close to those at the base point, near the base point (`config_ad_eventually`): `Ad_{W'} − Ad_W` is at
most `‖W' − W‖‖W'⁻¹‖ + ‖W‖‖W'⁻¹ − W⁻¹‖` in operator norm (`ad_sub_le`), which tends to `0` (`ad_eventually_close`); the
lattice is finite and the paths of a bounded length are finitely many, and the transports are products of the values
and their inverses (`hol_continuousAt`). These are the hypotheses of `FieldBounds.of_near_config`.
The configuration of the restriction of `e^{ia₀F}U₀` to a set, read on the torus, is continuous in `F`
(`restrictMoved_continuous`).
* `ad_sub_le`, `ad_eventually_close`, `hol_continuousAt`, `config_ad_eventually`, `restrictMoved_continuous`. -/

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `‖Ad_{W'}Z − Ad_WZ‖ ≤ (‖W' − W‖‖W'⁻¹‖ + ‖W‖‖W'⁻¹ − W⁻¹‖)‖Z‖`. -/
lemma ad_sub_le (W W' : Matˣ) (Z : Mat) :
    ‖Ad W' Z - Ad W Z‖ ≤ (‖(W' : Mat) - W‖ * ‖((W'⁻¹ : Matˣ) : Mat)‖ +
      ‖(W : Mat)‖ * ‖((W'⁻¹ : Matˣ) : Mat) - ((W⁻¹ : Matˣ) : Mat)‖) * ‖Z‖ := by
  have e : Ad W' Z - Ad W Z = ((W' : Mat) - W) * Z * ((W'⁻¹ : Matˣ) : Mat) +
      (W : Mat) * Z * (((W'⁻¹ : Matˣ) : Mat) - ((W⁻¹ : Matˣ) : Mat)) := by
    unfold Ad; noncomm_ring
  rw [e]
  have h1 : ‖((W' : Mat) - W) * Z * ((W'⁻¹ : Matˣ) : Mat)‖ ≤ ‖(W' : Mat) - W‖ * ‖Z‖ * ‖((W'⁻¹ : Matˣ) : Mat)‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  have h2 : ‖(W : Mat) * Z * (((W'⁻¹ : Matˣ) : Mat) - ((W⁻¹ : Matˣ) : Mat))‖ ≤
      ‖(W : Mat)‖ * ‖Z‖ * ‖((W'⁻¹ : Matˣ) : Mat) - ((W⁻¹ : Matˣ) : Mat)‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  have e2 : (‖(W' : Mat) - W‖ * ‖((W'⁻¹ : Matˣ) : Mat)‖ +
      ‖(W : Mat)‖ * ‖((W'⁻¹ : Matˣ) : Mat) - ((W⁻¹ : Matˣ) : Mat)‖) * ‖Z‖ =
      ‖(W' : Mat) - W‖ * ‖Z‖ * ‖((W'⁻¹ : Matˣ) : Mat)‖ +
        ‖(W : Mat)‖ * ‖Z‖ * ‖((W'⁻¹ : Matˣ) : Mat) - ((W⁻¹ : Matˣ) : Mat)‖ := by ring
  rw [e2]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- **The conjugation by a continuous unit is uniformly close to that at the base point, near it.** -/
lemma ad_eventually_close {E : Type*} [TopologicalSpace E] {g : E → Matˣ} {t₀ : E} (hg : ContinuousAt g t₀)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in 𝓝 t₀, ∀ Z : Mat, ‖Ad (g t) Z - Ad (g t₀) Z‖ ≤ ε * ‖Z‖ := by
  have hv : ContinuousAt (fun t => ((g t : Matˣ) : Mat)) t₀ := Units.continuous_val.continuousAt.comp hg
  have hi : ContinuousAt (fun t => (((g t)⁻¹ : Matˣ) : Mat)) t₀ := Units.continuous_coe_inv.continuousAt.comp hg
  set c : E → ℝ := fun t => ‖((g t : Matˣ) : Mat) - g t₀‖ * ‖(((g t)⁻¹ : Matˣ) : Mat)‖ +
    ‖((g t₀ : Matˣ) : Mat)‖ * ‖(((g t)⁻¹ : Matˣ) : Mat) - (((g t₀)⁻¹ : Matˣ) : Mat)‖ with hc
  have hcc : ContinuousAt c t₀ :=
    ((hv.sub continuousAt_const).norm.mul hi.norm).add (continuousAt_const.mul (hi.sub continuousAt_const).norm)
  have hc0 : c t₀ = 0 := by simp [hc]
  have hlt : ∀ᶠ t in 𝓝 t₀, c t < ε := by
    have := hcc.eventually (Iio_mem_nhds (show c t₀ < ε by rw [hc0]; exact hε))
    exact this
  filter_upwards [hlt] with t ht Z
  exact (ad_sub_le (g t₀) (g t) Z).trans (mul_le_mul_of_nonneg_right ht.le (norm_nonneg Z))

/-- **The transports of a continuous family of configurations are continuous.** -/
lemma hol_continuousAt {n : ℕ} {E : Type*} [TopologicalSpace E] {Uf : E → Config N n} {t₀ : E}
    (hc : ∀ μ x, ContinuousAt (fun t => Uf t μ x) t₀) (γ : List (Bond n)) :
    ContinuousAt (fun t => (Uf t).hol γ) t₀ := by
  induction γ with
  | nil => exact continuousAt_const
  | cons b γ ih =>
    have hb : ContinuousAt (fun t => (Uf t).val b) t₀ := by
      unfold Config.val
      by_cases hp : b.pos
      · simp only [hp, ite_true]; exact hc _ _
      · simp only [hp]; exact (hc _ _).inv
    have e : ∀ t, (Uf t).hol (b :: γ) = (Uf t).val b * (Uf t).hol γ := fun t => by
      simp [Config.hol, List.map_cons, List.prod_cons]
    simp only [e]
    exact hb.mul ih

/-- **The conjugations by a continuous family of configurations are uniformly close to those at the base point**, on
the values and on the transports along the paths of a bounded length (see the module documentation). -/
theorem config_ad_eventually {n : ℕ} [NeZero n] {E : Type*} [TopologicalSpace E] {Uf : E → Config N n} {t₀ : E}
    (hc : ∀ μ x, ContinuousAt (fun t => Uf t μ x) t₀) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 t₀, (∀ μ x (Z : Mat), ‖Ad (Uf t μ x) Z - Ad (Uf t₀ μ x) Z‖ ≤ ε * ‖Z‖) ∧
      ∀ γ : List (Bond n), γ.length ≤ m → ∀ Z : Mat,
        ‖Ad ((Uf t).hol γ) Z - Ad ((Uf t₀).hol γ) Z‖ ≤ ε * ‖Z‖ := by
  refine Filter.Eventually.and ?_ ?_
  · refine Filter.eventually_all.2 fun μ => Filter.eventually_all.2 fun x => ?_
    exact ad_eventually_close (g := fun t => Uf t μ x) (hc μ x) hε
  · have hfin := List.finite_length_le (Bond n) m
    have h := (Filter.eventually_all_finite hfin).2 fun γ _ =>
      ad_eventually_close (g := fun t => (Uf t).hol γ) (hol_continuousAt hc γ) hε
    filter_upwards [h] with t ht γ hγ
    exact ht γ hγ

/-- **The configuration of the restriction of `e^{ia₀F}U₀` is continuous in `F`.** -/
lemma restrictMoved_continuous [NeZero N] (S : SeqDom) (X : Set (Tor (ellT S.L S.mT)))
    (U₀ : Config N (SequenceAverages.N0 S)) (J : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) :
    Continuous fun F : Form1 N (SequenceAverages.N0 S) =>
      pairConfig S (restrictPair S X (AverageHolo.moveC U₀ (PairConcrete.aC S • F)) J) μ x := by
  by_cases h : (μ, x) ∈ RetainedVariational.supportBondSet S (fineSet S X)
  · have e : (fun F : Form1 N (SequenceAverages.N0 S) =>
        pairConfig S (restrictPair S X (AverageHolo.moveC U₀ (PairConcrete.aC S • F)) J) μ x) =
        fun F => expU (Complex.I • (PairConcrete.aC S • F) μ x) * U₀ μ x := by
      funext F
      simp only [pairConfig, restrictPair, RetainedVariational.supportedConfigValue, h, dite_true,
        RetainedVariational.restrictSupport, AverageHolo.moveC]
    rw [e]
    refine (RetainedUnit.continuous_expU.comp ?_).mul continuous_const
    have hl : Continuous fun F : Form1 N (SequenceAverages.N0 S) => F μ x :=
      (continuous_apply x).comp (continuous_apply μ)
    have e2 : (fun F : Form1 N (SequenceAverages.N0 S) => Complex.I • (PairConcrete.aC S • F) μ x) =
        fun F => (Complex.I * PairConcrete.aC S) • F μ x := by
      funext F; simp only [Pi.smul_apply, smul_smul]
    rw [e2]
    exact (continuous_const (y := Complex.I * PairConcrete.aC S)).smul hl
  · have e : (fun F : Form1 N (SequenceAverages.N0 S) =>
        pairConfig S (restrictPair S X (AverageHolo.moveC U₀ (PairConcrete.aC S • F)) J) μ x) = fun _ => 1 := by
      funext F
      simp only [pairConfig, restrictPair, RetainedVariational.supportedConfigValue, h, dite_false]
    rw [e]
    exact continuous_const

end RetainedSmallField
end CoreLean
