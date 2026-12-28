module

public import CoreLean.SpaceStability
public import CoreLean.RetainedPairGeometry
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.WilsonLoop.Core.RetainedSupportUniv
public import CoreLean.P3B8
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `prop:space-stability`, SS2: the complex part of the moved pair

Proof of `prop:space-stability`(i), "The complex part": "Since `a₀‖𝐀‖_∞ ≤ ρ` and `a₀‖𝔷‖_∞ ≤ α₁` are at most `1/32`,
the `1`-form `𝔷'` with `𝔷'(b) ≔ a₀⁻¹Ψ(a₀𝐀(b), a₀𝔷(b))` is defined by Lemma `lem:product`, and
`e^{ia₀𝐀}𝐔 = e^{ia₀𝔷'}U`. By `eq:product-lipschitz` [...] `‖𝔷' − 𝔷 − 𝐀‖_∞ ≤ C_Ψa₀‖𝔷‖_∞‖𝐀‖_∞`. For the first differences
let `u ≔ U(x, x + a₀e_μ)`. By the covariance of `Ψ`, `Ad_u𝔷'_ν(x + a₀e_μ) = a₀⁻¹Ψ(X', Y')` [...] so that
`eq:product-lipschitz` gives `‖∇_U𝔷' − ∇_U𝔷 − ∇_U𝐀‖_∞ ≤ C_Ψa₀(‖𝔷‖_∞‖∇_U𝐀‖_∞ + ‖𝐀‖_∞‖∇_U𝔷‖_∞)`." Here `C_Ψ = 256`
(`psi_lipschitz`, `complex_part`).
* `psi_bond`: at a bond, `e^{ia₀𝔷'} = e^{ia₀𝐀}e^{ia₀𝔷}`, `𝔷' ∈ 𝔤^c`, `‖𝔷' − 𝔷 − 𝐀‖ ≤ 256a₀‖𝔷‖‖𝐀‖`;
* `psi_difference`: at a component of the first differences, with the transport `u ∈ G`,
  `‖d𝔷' − d𝔷 − d𝐀‖ ≤ 256(‖𝔷₂‖‖Ad_u𝐀₂ − 𝐀₁‖ + ‖𝐀₁‖‖Ad_u𝔷₂ − 𝔷₁‖)`, `d f = a₀⁻¹(Ad_u f₂ − f₁)`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- **The complex part at a bond.** -/
theorem psi_bond (hG : G.LieInput) {a₀ : ℝ} (ha : 0 < a₀) {A z : Mat} (hA : a₀ * ‖A‖ ≤ 1 / 32)
    (hz : a₀ * ‖z‖ ≤ 1 / 32) (hAl : A ∈ G.lieC) (hzl : z ∈ G.lieC) :
    expU ((Complex.I * (a₀ : ℂ)) • ((a₀ : ℂ)⁻¹ • psi ((a₀ : ℂ) • A) ((a₀ : ℂ) • z))) =
        expU ((Complex.I * (a₀ : ℂ)) • A) * expU ((Complex.I * (a₀ : ℂ)) • z) ∧
      (a₀ : ℂ)⁻¹ • psi ((a₀ : ℂ) • A) ((a₀ : ℂ) • z) ∈ G.lieC ∧
      ‖(a₀ : ℂ)⁻¹ • psi ((a₀ : ℂ) • A) ((a₀ : ℂ) • z) - z - A‖ ≤ 256 * a₀ * ‖z‖ * ‖A‖ := by
  have ha' : (a₀ : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have nA : ‖(a₀ : ℂ) • A‖ = a₀ * ‖A‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have nz : ‖(a₀ : ℂ) • z‖ = a₀ * ‖z‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hlog := log_two_gt_eighth
  refine ⟨?_, ?_, ?_⟩
  · apply Units.ext
    simp only [Units.val_mul, expU_val]
    have e1 : (Complex.I * (a₀ : ℂ)) • ((a₀ : ℂ)⁻¹ • psi ((a₀ : ℂ) • A) ((a₀ : ℂ) • z)) =
        Complex.I • psi ((a₀ : ℂ) • A) ((a₀ : ℂ) • z) := by
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ ha', mul_one]
    rw [e1, mul_smul, mul_smul]
    exact exp_I_psi (by rw [nA, nz]; linarith only [hA, hz, hlog])
  · refine (G.lieCSubmodule hG).smul_mem _ (psi_mem hG ((G.lieCSubmodule hG).smul_mem _ hAl)
      ((G.lieCSubmodule hG).smul_mem _ hzl) ?_)
    rw [nA, nz]; linarith only [hA, hz]
  · have h := SpaceStability.complex_part (X := (a₀ : ℂ) • A) (Y := (a₀ : ℂ) • z) (by rw [nA]; exact hA)
      (by rw [nz]; exact hz)
    have e : (a₀ : ℂ)⁻¹ • psi ((a₀ : ℂ) • A) ((a₀ : ℂ) • z) - z - A =
        (a₀ : ℂ)⁻¹ • (psi ((a₀ : ℂ) • A) ((a₀ : ℂ) • z) - (a₀ : ℂ) • z - (a₀ : ℂ) • A) := by
      rw [smul_sub, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ ha', one_smul, one_smul]
    rw [e, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
    rw [nA, nz] at h
    rw [inv_mul_le_iff₀ ha]
    calc ‖psi ((a₀ : ℂ) • A) ((a₀ : ℂ) • z) - (a₀ : ℂ) • z - (a₀ : ℂ) • A‖ ≤ 256 * (a₀ * ‖A‖) * (a₀ * ‖z‖) := h
      _ = a₀ * (256 * a₀ * ‖z‖ * ‖A‖) := by ring

/-- **The complex part at a component of the first differences.** -/
theorem psi_difference {a₀ : ℝ} (ha : 0 < a₀) {u : GLN} (hu : u ∈ G.carrier) {A₁ A₂ z₁ z₂ : Mat}
    (hA₁ : a₀ * ‖A₁‖ ≤ 1 / 32) (hA₂ : a₀ * ‖A₂‖ ≤ 1 / 32) (hz₁ : a₀ * ‖z₁‖ ≤ 1 / 32)
    (hz₂ : a₀ * ‖z₂‖ ≤ 1 / 32) :
    ‖(a₀ : ℂ)⁻¹ • (Ad u ((a₀ : ℂ)⁻¹ • psi ((a₀ : ℂ) • A₂) ((a₀ : ℂ) • z₂)) -
          (a₀ : ℂ)⁻¹ • psi ((a₀ : ℂ) • A₁) ((a₀ : ℂ) • z₁)) -
        (a₀ : ℂ)⁻¹ • (Ad u z₂ - z₁) - (a₀ : ℂ)⁻¹ • (Ad u A₂ - A₁)‖ ≤
      256 * (‖z₂‖ * ‖Ad u A₂ - A₁‖ + ‖A₁‖ * ‖Ad u z₂ - z₁‖) := by
  have ha' : (a₀ : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have nsm : ∀ M : Mat, ‖(a₀ : ℂ) • M‖ = a₀ * ‖M‖ := fun M => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have nAd : ∀ M : Mat, ‖Ad u M‖ = ‖M‖ := GaugeGroup.opNorm_Ad hu
  have h := psi_lipschitz (X := (a₀ : ℂ) • A₁) (Y := (a₀ : ℂ) • z₁) (X' := Ad u ((a₀ : ℂ) • A₂))
    (Y' := Ad u ((a₀ : ℂ) • z₂)) (by rw [nsm]; exact hA₁) (by rw [nsm]; exact hz₁)
    (by rw [nAd, nsm]; exact hA₂) (by rw [nAd, nsm]; exact hz₂)
  rw [← Ad_psi] at h
  simp only [Ad_smul] at h
  rw [Ad_smul]
  have e : (a₀ : ℂ)⁻¹ • ((a₀ : ℂ)⁻¹ • Ad u (psi ((a₀ : ℂ) • A₂) ((a₀ : ℂ) • z₂)) -
          (a₀ : ℂ)⁻¹ • psi ((a₀ : ℂ) • A₁) ((a₀ : ℂ) • z₁)) -
        (a₀ : ℂ)⁻¹ • (Ad u z₂ - z₁) - (a₀ : ℂ)⁻¹ • (Ad u A₂ - A₁) =
      ((a₀ : ℂ)⁻¹ * (a₀ : ℂ)⁻¹) • (Ad u (psi ((a₀ : ℂ) • A₂) ((a₀ : ℂ) • z₂)) -
        psi ((a₀ : ℂ) • A₁) ((a₀ : ℂ) • z₁) - ((a₀ : ℂ) • Ad u A₂ - (a₀ : ℂ) • A₁) -
        ((a₀ : ℂ) • Ad u z₂ - (a₀ : ℂ) • z₁)) := by
    match_scalars <;> field_simp
  rw [e, norm_smul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le, ← smul_sub, ← smul_sub]
  simp only [← smul_sub, nsm, nAd] at h
  have ha2 : 0 < a₀ * a₀ := mul_pos ha ha
  rw [← mul_inv, inv_mul_le_iff₀ ha2]
  calc _ ≤ 256 * (a₀ * ‖z₂‖ * (a₀ * ‖Ad u A₂ - A₁‖) + a₀ * ‖A₁‖ * (a₀ * ‖Ad u z₂ - z₁‖)) := h
    _ = a₀ * a₀ * (256 * (‖z₂‖ * ‖Ad u A₂ - A₁‖ + ‖A₁‖ * ‖Ad u z₂ - z₁‖)) := by ring

variable (S : SeqDom)

/-- The complex part `𝔷' = a₀⁻¹Ψ(a₀𝐀, a₀𝔷)` of a moved configuration. -/
def movedForm (A z : Form1 N (SequenceAverages.N0 S)) : Form1 N (SequenceAverages.N0 S) :=
  fun μ x => (aC S)⁻¹ • psi (aC S • A μ x) (aC S • z μ x)

/-- **The complex part of the moved pair on `X`**: `e^{ia₀𝔷'} = e^{ia₀𝐀}e^{ia₀𝔷}` and `𝔷' ∈ 𝔤^c` at the bonds of `X`,
and the condition (ii) with `α₁ + 2ρ`. -/
theorem moved_complex_part (hG : G.LieInput) {X : Set (Tor (ellT S.L S.mT))} {j : ℕ}
    (U : Config N (SequenceAverages.N0 S)) (hU : LatticeKappa.IsGField G U) (A z : Form1 N (SequenceAverages.N0 S))
    (hAl : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → A μ x ∈ G.lieC)
    (hzl : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → z μ x ∈ G.lieC) {α₁ ρ : ℝ}
    (hz1 : sp S.L S.k j * sup1On S X z ≤ α₁) (hz2 : sp S.L S.k j ^ 2 * supGradOn S X U z ≤ α₁)
    (hA1 : sp S.L S.k j * sup1On S X A ≤ ρ) (hA2 : sp S.L S.k j ^ 2 * supGradOn S X U A ≤ ρ)
    (hα : 512 * α₁ ≤ 1) (hρ : 32 * ρ ≤ 1) :
    (∀ μ x, x ∈ bondsOf (fineSet S X) μ → expU ((Complex.I * aC S) • movedForm S A z μ x) =
        expU ((Complex.I * aC S) • A μ x) * expU ((Complex.I * aC S) • z μ x)) ∧
      (∀ μ x, x ∈ bondsOf (fineSet S X) μ → movedForm S A z μ x ∈ G.lieC) ∧
      sp S.L S.k j * sup1On S X (movedForm S A z) ≤ α₁ + 2 * ρ ∧
      sp S.L S.k j ^ 2 * supGradOn S X U (movedForm S A z) ≤ α₁ + 2 * ρ := by
  have ha := a0_pos S
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  have haj : a0 S ≤ sp S.L S.k j := by
    have e : sp S.L S.k 0 = a0 S := by simp [sp, a0]
    rw [← e]; unfold sp; gcongr
    all_goals first | exact (eta_pos S.Lpos).le | exact_mod_cast S.Lpos | omega
  have hnz0 : 0 ≤ sup1On S X z := supOn_nonneg fun _ => norm_nonneg _
  have hnA0 : 0 ≤ sup1On S X A := supOn_nonneg fun _ => norm_nonneg _
  have hρ0 : 0 ≤ ρ := le_trans (mul_nonneg hsj.le hnA0) hA1
  -- the values at the bonds of `X`
  have pz : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → ‖z μ x‖ ≤ sup1On S X z := fun μ x hx =>
    le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S X) q.1)
      (f := fun q => ‖z q.1 q.2‖) (a := (μ, x)) hx
  have pA : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → ‖A μ x‖ ≤ sup1On S X A := fun μ x hx =>
    le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S X) q.1)
      (f := fun q => ‖A q.1 q.2‖) (a := (μ, x)) hx
  have a0nz : a0 S * sup1On S X z ≤ 1 / 32 := by
    have := mul_le_mul_of_nonneg_right haj hnz0
    linarith only [this, hz1, hα]
  have a0nA : a0 S * sup1On S X A ≤ 1 / 32 := by
    have := mul_le_mul_of_nonneg_right haj hnA0
    linarith only [this, hA1, hρ]
  have sz : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → a0 S * ‖z μ x‖ ≤ 1 / 32 := fun μ x hx =>
    (mul_le_mul_of_nonneg_left (pz μ x hx) ha.le).trans a0nz
  have sA : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → a0 S * ‖A μ x‖ ≤ 1 / 32 := fun μ x hx =>
    (mul_le_mul_of_nonneg_left (pA μ x hx) ha.le).trans a0nA
  have hsmall : 2 * 256 * α₁ ≤ 1 := by linarith only [hα]
  refine ⟨fun μ x hx => (psi_bond hG ha (sA μ x hx) (sz μ x hx) (hAl μ x hx) (hzl μ x hx)).1,
    fun μ x hx => (psi_bond hG ha (sA μ x hx) (sz μ x hx) (hAl μ x hx) (hzl μ x hx)).2.1, ?_, ?_⟩
  · -- the values: `‖𝔷'‖ ≤ ‖𝔷‖ + ‖𝐀‖ + 256a₀‖𝔷‖‖𝐀‖`
    have hbound : sup1On S X (movedForm S A z) ≤
        sup1On S X z + sup1On S X A + 256 * a0 S * sup1On S X z * sup1On S X A := by
      refine (supOn_le_iff (by positivity)).2 fun q hq => ?_
      have h1 := (psi_bond hG ha (sA q.1 q.2 hq) (sz q.1 q.2 hq) (hAl q.1 q.2 hq) (hzl q.1 q.2 hq)).2.2
      have h2 := norm_le_insert' ((aC S)⁻¹ • psi (aC S • A q.1 q.2) (aC S • z q.1 q.2) - z q.1 q.2)
        (A q.1 q.2)
      have h3 := norm_le_insert' ((aC S)⁻¹ • psi (aC S • A q.1 q.2) (aC S • z q.1 q.2)) (z q.1 q.2)
      have h4 := mul_le_mul (pz q.1 q.2 hq) (pA q.1 q.2 hq) (norm_nonneg _) hnz0
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 256 * a0 S)
      show ‖(aC S)⁻¹ • psi (aC S • A q.1 q.2) (aC S • z q.1 q.2)‖ ≤ _
      have e6 : 256 * a0 S * ‖z q.1 q.2‖ * ‖A q.1 q.2‖ = 256 * a0 S * (‖z q.1 q.2‖ * ‖A q.1 q.2‖) := by ring
      have e7 : 256 * a0 S * sup1On S X z * sup1On S X A = 256 * a0 S * (sup1On S X z * sup1On S X A) := by
        ring
      linarith only [h1, h2, h3, h5, e6, e7, pz q.1 q.2 hq, pA q.1 q.2 hq]
    exact SpaceStability.moved_field ha haj hnz0 hnA0 hz1 hA1 hρ0 hsmall hbound
  · -- the first differences: `‖∇𝔷'‖ ≤ ‖∇𝔷‖ + ‖∇𝐀‖ + 256a₀(‖𝔷‖‖∇𝐀‖ + ‖𝐀‖‖∇𝔷‖)`
    have hDz0 : 0 ≤ supGradOn S X U z := supOn_nonneg fun _ => norm_nonneg _
    have hDA0 : 0 ≤ supGradOn S X U A := supOn_nonneg fun _ => norm_nonneg _
    have hbound : supGradOn S X U (movedForm S A z) ≤ supGradOn S X U z + supGradOn S X U A +
        256 * a0 S * (sup1On S X z * supGradOn S X U A + sup1On S X A * supGradOn S X U z) := by
      refine (supOn_le_iff (by positivity)).2 fun q hq => ?_
      obtain ⟨h0, hμ, hν, hμν⟩ := hq
      have b1 : q.2.2 ∈ bondsOf (fineSet S X) q.2.1 := ⟨h0, hν⟩
      have b2 : q.2.2 + unit _ q.1 ∈ bondsOf (fineSet S X) q.2.1 := ⟨hμ, hμν⟩
      have gz : ‖Transports.gradU (aC S) U z (q.1, q.2.1) q.2.2‖ ≤ supGradOn S X U z := le_supOn (P := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) =>
        PlaqIn (fineSet S X) q.1 q.2.1 q.2.2) (f := fun q => ‖Transports.gradU (aC S) U z (q.1, q.2.1) q.2.2‖)
        (a := q) ⟨h0, hμ, hν, hμν⟩
      have gA : ‖Transports.gradU (aC S) U A (q.1, q.2.1) q.2.2‖ ≤ supGradOn S X U A := le_supOn (P := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) =>
        PlaqIn (fineSet S X) q.1 q.2.1 q.2.2) (f := fun q => ‖Transports.gradU (aC S) U A (q.1, q.2.1) q.2.2‖)
        (a := q) ⟨h0, hμ, hν, hμν⟩
      have hd := psi_difference ha (hU q.1 q.2.2) (sA _ _ b1) (sA _ _ b2) (sz _ _ b1) (sz _ _ b2)
      -- the difference operator at the component: `d f = a₀⁻¹(Ad_u f₂ − f₁)`, `‖Ad_u f₂ − f₁‖ = a₀‖d f‖`
      have eg : ∀ f : Form1 N (SequenceAverages.N0 S), Transports.gradU (aC S) U f (q.1, q.2.1) q.2.2 =
          (aC S)⁻¹ • (Ad (U q.1 q.2.2) (f q.2.1 (q.2.2 + unit _ q.1)) - f q.2.1 q.2.2) := fun f => rfl
      have hW : ∀ f : Form1 N (SequenceAverages.N0 S), ‖Ad (U q.1 q.2.2) (f q.2.1 (q.2.2 + unit _ q.1)) -
          f q.2.1 q.2.2‖ = a0 S * ‖Transports.gradU (aC S) U f (q.1, q.2.1) q.2.2‖ := fun f => by
        rw [eg, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le, mul_inv_cancel_left₀ ha.ne']
      rw [hW z, hW A] at hd
      show ‖Transports.gradU (aC S) U (movedForm S A z) (q.1, q.2.1) q.2.2‖ ≤ _
      rw [eg (movedForm S A z)]
      rw [eg z] at gz hd
      rw [eg A] at gA hd
      simp only [movedForm]
      generalize (aC S)⁻¹ • (Ad (U q.1 q.2.2) ((aC S)⁻¹ • psi (aC S • A q.2.1 (q.2.2 + unit _ q.1))
          (aC S • z q.2.1 (q.2.2 + unit _ q.1))) - (aC S)⁻¹ • psi (aC S • A q.2.1 q.2.2) (aC S • z q.2.1 q.2.2)) =
        P at hd ⊢
      generalize (aC S)⁻¹ • (Ad (U q.1 q.2.2) (z q.2.1 (q.2.2 + unit _ q.1)) - z q.2.1 q.2.2) = Dz at hd gz
      generalize (aC S)⁻¹ • (Ad (U q.1 q.2.2) (A q.2.1 (q.2.2 + unit _ q.1)) - A q.2.1 q.2.2) = DA at hd gA
      have h2 := norm_le_insert' (P - Dz) DA
      have h3 := norm_le_insert' P Dz
      have k1 := mul_le_mul (pz _ _ b2) gA (norm_nonneg _) hnz0
      have k2 := mul_le_mul (pA _ _ b1) gz (norm_nonneg _) hnA0
      have k3 := mul_le_mul_of_nonneg_left (add_le_add k1 k2) (by positivity : (0 : ℝ) ≤ 256 * a0 S)
      have e4 : 256 * (‖z q.2.1 (q.2.2 + unit _ q.1)‖ * (a0 S * ‖DA‖) + ‖A q.2.1 q.2.2‖ * (a0 S * ‖Dz‖)) =
          256 * a0 S * (‖z q.2.1 (q.2.2 + unit _ q.1)‖ * ‖DA‖ + ‖A q.2.1 q.2.2‖ * ‖Dz‖) := by ring
      linarith only [hd, h2, h3, k3, e4, gz, gA]
    exact SpaceStability.moved_difference ha haj hnz0 hnA0 hDz0 hDA0 hz1 hA1 hz2 hA2 hρ0 hsmall hbound

end RetainedSmallField
end CoreLean

end
