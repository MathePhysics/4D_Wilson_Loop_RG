module

public import CoreLean.WilsonLoop.Proof.StepNeighbourhood
public import CoreLean.WilsonLoop.Core.PairFamilies
public import CoreLean.WilsonLoop.Core.SmoothPairSpace
public import CoreLean.WilsonLoop.Core.MovedPairForms
public import CoreLean.WilsonLoop.GaugeGroup.Connected
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.Schwarz
import CoreLean.WilsonLoop.Core.BasePlaquettes

/-!
# Schwarz on the disc of a carried pair — [WL] `prop:one-carried`

## Main definitions

* `PairOn.stepLine` interpolates the phase and the current about a real background.
* `HasCarriedCurvature` is the plaquette estimate needed on this disc.

## Main statements

* `HasDivergenceSize.smul` scales all five numbers of the second entry.
* `PairOn.HolomorphicOn.enorm_sub_le_of_stepLine` bounds the change of a holomorphic
  function by twice the reciprocal radius times its bound on the step neighbourhood.

## Implementation notes

The reciprocal radius avoids division by a possibly zero current size. The supremum
can be infinite. For a radius at most one the two endpoint bounds suffice.

## References

[WL] `eq:complex-curvature`, `eq:carried-smallness`, `eq:carried-ratios`, `eq:excess-plain`,
`eq:excess-covariant` and Core `eq:local-divergence-size`.
-/

@[expose] public section

open Complex Metric Set
open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open LatticePaths

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {j : ℕ} {X : Finset (Site S.size)}
  {V : GField G S.size} {p q : PairOn N X} {A : Form1 N S.size} {a β cF cG r s η : ℝ}

/-- Scaling a current scales the five divergence bounds by the modulus of the scalar
([WL] `prop:one-carried`, Core `eq:local-divergence-size`). -/
theorem HasDivergenceSize.smul {U : Config N S.size} {J : bondsIn X → Matrix (Fin N) (Fin N) ℂ}
    (hG : G.LieInput) (z : ℂ) (h : HasDivergenceSize G S U X j β a J) :
    HasDivergenceSize G S U X j β (‖z‖ * a) (z • J) := by
  obtain ⟨F, hF, hsize⟩ := h
  have scale {u : ℝ} {M : Matrix (Fin N) (Fin N) ℂ} (hm : u * ‖M‖ ≤ a) :
      u * ‖z • M‖ ≤ ‖z‖ * a := by
    rw [norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hm (norm_nonneg _)
  refine ⟨z • F, hF.smul hG z, fun x hx μ ν hy ↦ scale (hsize.K_le x hx μ ν hy), ?_,
    fun x hx hy ↦ scale (hsize.ψ_le x hx hy), ?_, fun b hb ht ↦ scale (hsize.p_le b hb ht)⟩
  · rw [mul_div_assoc]
    exact hsize.K_holder.smul z
  · rw [mul_div_assoc]
    exact hsize.ψ_holder.smul z

/-- The consequence of [WL] `eq:complex-curvature` and `eq:carried-smallness` used for both
discs of `prop:one-carried`. The field uses the full radius, the differences at most
`c_F/(4 c_G)` of it. The curvature then uses at most three quarters of its budget. -/
def HasCarriedCurvature (S : Scales) (j : ℕ) (X : Finset (Site S.size))
    (U : Config N S.size) (a cF cG : ℝ) : Prop :=
  ∀ A : Form1 N S.size, (∀ b ∈ bondsIn X, S.spacing j * ‖A b.1 b.2‖ ≤ a) →
    (∀ x μ ν, plaqCorners x μ ν ⊆ X →
      4 * cG * (S.spacing j ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U μ (A ν) x‖) ≤ cF * a) →
    ∀ x μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ X →
      hs ((plaq (expMul (S.spacing 0 : ℂ) A U) μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) <
        cF * a * (S.spacing 0 / S.spacing j) ^ 2

/-- One sufficient smallness test for [WL] `eq:carried-smallness`. Apply Core
`cor:moved-plaquette` in the enlarged unit `t a_j` to exploit the smaller differences. -/
theorem hasCarriedCurvature_of_le [NeZero N] (ha : 0 < a) (hcF : cF ≤ 1)
    (hcG : 3 ≤ cG) {t : ℝ} (ht : 0 < t) (he : t * cF = 20)
    (hsmall : t * a ≤ 1 / 512) (hN : √N * (t * a) ≤ 1 / 512)
    (hV : ∀ x μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ X →
      hs ((plaq V.toConfig μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
        cF / 20 * a * (S.spacing 0 / S.spacing j) ^ 2) :
    HasCarriedCurvature S j X V.toConfig a cF cG := by
  intro A hA hd x μ ν hμν hx
  have h₀ := S.spacing_pos 0
  have hj := S.spacing_pos j
  have hunit : S.spacing 0 ≤ t * S.spacing j := by
    refine (S.spacing_monotone (Nat.zero_le j)).trans (le_mul_of_one_le_left hj.le ?_)
    nlinarith
  have hr : t * a * (S.spacing 0 / (t * S.spacing j)) ^ 2 =
      cF / 20 * a * (S.spacing 0 / S.spacing j) ^ 2 := by
    field_simp
    linarith
  have hbond (b) (hb : b ∈ bondsIn X) : t * S.spacing j * ‖A b.1 b.2‖ ≤ t * a := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA b hb) ht.le
  have hdiff (i k) (hi : plaqCorners x i k ⊆ X) :
      (t * S.spacing j) ^ 2 * ‖Dfw (S.spacing 0 : ℂ) V.toConfig i (A k) x‖ ≤ 2 * (t * a) := by
    rw [mul_pow, mul_assoc, mul_left_comm (2 : ℝ), sq t, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ht.le
    have h := mul_le_mul_of_nonneg_left (hd x i k hi) ht.le
    rw [← mul_assoc t cF, he] at h
    have hn := mul_nonneg ht.le
      (show 0 ≤ S.spacing j ^ 2 * ‖Dfw (S.spacing 0 : ℂ) V.toConfig i (A k) x‖ by positivity)
    linarith only [h, mul_le_mul_of_nonneg_right hcG hn, ha]
  have hAd (i) (Z : Matrix (Fin N) (Fin N) ℂ) : ‖Ad (V.toConfig i x) Z‖ ≤ 2 * ‖Z‖ := by
    rw [G.opNorm_Ad (V.isGField_toConfig i x)]
    linarith [norm_nonneg Z]
  obtain ⟨h₁, h₂, h₃, h₄⟩ := plaqCorners_subset_iff.1 hx
  have h₄' : x + unit _ ν + unit _ μ ∈ X := by rwa [add_right_comm]
  have hp := (hV x μ ν hμν hx).trans_eq hr.symm
  have h := MovedPlaquette.moved_plaquette_cfg NeZero.one_le V.toConfig A μ ν x h₀
    hunit (by positivity) (by positivity) (hAd μ) (hAd ν) hp
    (hbond (μ, x) (mem_bondsIn.2 ⟨h₁, h₂⟩))
    (hbond (ν, x + unit _ μ) (mem_bondsIn.2 ⟨h₂, h₄⟩))
    (hbond (μ, x + unit _ ν) (mem_bondsIn.2 ⟨h₃, h₄'⟩))
    (hbond (ν, x) (mem_bondsIn.2 ⟨h₁, h₃⟩))
    (hdiff μ ν hx) (hdiff ν μ (by rwa [plaqCorners_comm])) hN hsmall
  rw [← expMul_ofReal] at h
  refine (le_of_eq_of_le (congrArg hs (sub_add_sub_cancel _ _ _).symm) (hs_add_le _ _)).trans_lt
    ((add_le_add (h.1.trans h.2) hp).trans_lt ?_)
  rw [mul_assoc, hr]
  have hpos : 0 < cF := pos_of_mul_pos_right (by linarith : 0 < t * cF) ht.le
  linarith [show 0 < cF * a * (S.spacing 0 / S.spacing j) ^ 2 by positivity]

/-- The disc of [WL] `prop:one-carried` in the units of the run. The second entry is
`(1-z) J + z 𝐉`, independently of the exponential in the first entry. -/
def PairOn.stepLine (S : Scales) {X : Finset (Site S.size)} (U : Config N S.size)
    (A : Form1 N S.size) (p q : PairOn N X) (z : ℂ) : PairOn N X :=
  ⟨fun b ↦ expMul (S.spacing 0 : ℂ) (z • A) U b.1.1 b.1.2, (1 - z) • p.J + z • q.J⟩

namespace PairOn

variable {U : Config N S.size}

theorem stepLine_zero (hp : ∀ b, p.U b = U b.1.1 b.1.2) :
    stepLine S U A p q 0 = p := by
  refine PairOn.ext (funext fun b ↦ ?_) ?_
  · simp [stepLine, expMul, hp b]
  · simp [stepLine]

theorem stepLine_one (hq : IsStepNbhdRep G S β cF j a U q A) :
    stepLine S U A p q 1 = q := by
  refine PairOn.ext (funext fun b ↦ ?_) ?_
  · simpa [stepLine, expMul] using (hq.eq b).symm
  · simp [stepLine]

/-- The disc of [WL] `prop:one-carried` is holomorphic in the ambient space of pairs. -/
theorem differentiable_toAmbient_stepLine (S : Scales) {X : Finset (Site S.size)}
    (U : Config N S.size) (A : Form1 N S.size) (p q : PairOn N X) :
    Differentiable ℂ (toAmbient ∘ stepLine S U A p q) := by
  refine Differentiable.prodMk (differentiable_pi.2 fun b ↦ ?_)
    (((differentiable_const _).sub differentiable_id).smul_const p.J |>.add
      (differentiable_id.smul_const q.J))
  simp only [stepLine, expMul, Units.val_mul, expU_val,
    Pi.smul_apply]
  have h : Differentiable ℂ fun z : ℂ ↦ (I * (S.spacing 0 : ℂ)) • z • A b.1.1 b.1.2 :=
    by fun_prop
  exact fun z ↦ (((NormedSpace.exp_analytic _).differentiableAt).comp z (h z)).mul_const _

/-- Membership of the interpolation in the earlier neighbourhood, [WL] `prop:one-carried`.
Here `r` bounds the phase and `s` bounds the differences and both currents, relative to
the earlier radius `a`. -/
theorem stepLine_mem_stepNbhd (hG : G.LieInput) (ha : 0 < a) (hcG : 0 ≤ cG) (hcF : 0 ≤ cF)
    (hs₀ : 0 ≤ s)
    (hcurv : HasCarriedCurvature S j X U a cF cG)
    (hq : IsStepNbhdRep G S β cF j (r * a) U q A)
    (hd : ∀ x μ ν, plaqCorners x μ ν ⊆ X →
      S.spacing j ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U μ (A ν) x‖ ≤ s * a)
    (hpJ : ∀ b, p.J b ∈ G.lieC)
    (hp : HasDivergenceSize G S U X j β (s * a) p.J)
    (hqJ : HasDivergenceSize G S U X j β (s * a) q.J)
    (hr : r ≤ η) (hs : 3 * s ≤ η) (hdη : 4 * cG * s ≤ cF * η)
    (hη : 0 < η) (hη' : η ≤ 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) η⁻¹) :
    stepLine S U A p q z ∈ stepNbhd G S β cF j a U X := by
  have hz' : ‖z‖ * η < 1 := by
    rw [← lt_div_iff₀ hη, one_div]
    simpa using hz
  have hnorm := norm_nonneg z
  have hscale {u : ℝ} {M : Matrix (Fin N) (Fin N) ℂ} {v : ℝ} (hm : u * ‖M‖ ≤ v * a) :
      u * ‖z • M‖ ≤ ‖z‖ * v * a := by
    rw [norm_smul, mul_left_comm, mul_assoc ‖z‖]
    exact mul_le_mul_of_nonneg_left hm hnorm
  have hA (b) (hb : b ∈ bondsIn X) : S.spacing j * ‖(z • A) b.1 b.2‖ < a := by
    exact (hscale (hq.form_lt b hb).le).trans_lt
      (mul_lt_of_lt_one_left ha ((mul_le_mul_of_nonneg_left hr hnorm).trans_lt hz'))
  have hD (x μ ν) (hx : plaqCorners x μ ν ⊆ X) :
      S.spacing j ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U μ ((z • A) ν) x‖ ≤ ‖z‖ * s * a := by
    rw [Pi.smul_apply, ← DfwLinearMap_apply, map_smul, Pi.smul_apply]
    exact hscale (hd x μ ν hx)
  have hplaq := hcurv (z • A) (fun b hb ↦ (hA b hb).le) fun x μ ν hx ↦ by
    refine (mul_le_mul_of_nonneg_left (hD x μ ν hx) (by positivity : 0 ≤ 4 * cG)).trans ?_
    rw [← mul_assoc, mul_left_comm (4 * cG)]
    apply mul_le_mul_of_nonneg_right _ ha.le
    refine (mul_le_mul_of_nonneg_left hdη hnorm).trans ?_
    rw [mul_left_comm]
    exact mul_le_of_le_one_right hcF hz'.le
  refine ⟨z • A, fun _ ↦ rfl, fun b hb ↦ (G.lieCSubmodule hG).smul_mem z (hq.form_mem b hb),
    hA, fun x μ ν hx ↦ (hD x μ ν hx).trans_lt (mul_lt_of_lt_one_left ha ?_), ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (by linarith : s ≤ η) hnorm).trans_lt hz'
  · intro x μ ν hμν hx
    have he : EqOnBondsIn X (stepLine S U A p q z).toConfig
        (expMul (S.spacing 0 : ℂ) (z • A) U) := fun b hb ↦ toConfig_of_mem _ hb
    rw [plaq_congr_of_bondsIn he hx]
    exact hplaq x μ ν hμν hx
  · exact fun b ↦ (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).smul_mem _ (hpJ b))
      ((G.lieCSubmodule hG).smul_mem _ (hq.J_mem b))
  · refine ⟨_, by positivity, ?_, (hp.smul hG (1 - z)).add hG (hqJ.smul hG z)⟩
    rw [← add_mul, ← mul_assoc]
    apply mul_lt_of_lt_one_left ha
    have h1 : ‖1 - z‖ ≤ 1 + ‖z‖ := by simpa using norm_sub_le 1 z
    nlinarith [mul_le_mul_of_nonneg_right h1 hs₀, mul_le_mul_of_nonneg_left hs hnorm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : PairOn N X → E}

/-- Schwarz on the disc of [WL] `prop:one-carried` for a function bounded by `M`.
The inverse radius `η` can exceed one. -/
theorem HolomorphicOn.enorm_sub_le_of_stepLine [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hG : G.LieInput) (hf : HolomorphicOn G (stepNbhd G S β cF j a V.toConfig X) f)
    {M : ℝ≥0∞} (hb : ∀ y ∈ stepNbhd G S β cF j a V.toConfig X, ‖f y‖ₑ ≤ M)
    (hp : ∀ b, p.U b = V.toConfig b.1.1 b.1.2)
    (hq : IsStepNbhdRep G S β cF j r V.toConfig q A)
    (hpM : ‖f p‖ₑ ≤ M) (hqM : ‖f q‖ₑ ≤ M) (hη : 0 < η)
    (hdisc : η ≤ 1 → MapsTo (stepLine S V.toConfig A p q)
      (ball 0 η⁻¹) (stepNbhd G S β cF j a V.toConfig X)) :
    ‖f q - f p‖ₑ ≤ ENNReal.ofReal (2 * η) * M := by
  by_cases hM : M = ⊤
  · rw [hM, ENNReal.mul_top (by positivity)]
    exact le_top
  have bound {x : PairOn N X} (hx : ‖f x‖ₑ ≤ M) : ‖f x‖ ≤ M.toReal := by
    simpa using ENNReal.toReal_mono hM hx
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hM, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rcases le_total η 1 with h | h
  · have hd := hf.differentiableOn_comp
      (differentiable_toAmbient_stepLine S V.toConfig A p q).differentiableOn
      (U := ball 0 η⁻¹) fun z hz ↦ by
        obtain ⟨B, hB⟩ := hdisc h hz
        refine ⟨hdisc h hz, fun b ↦ ⟨?_, hB.J_mem b⟩⟩
        rw [hB.eq]
        exact G.complexified.mul_mem (expU_I_mul_smul_mem_complexified hG _ (hB.form_mem _ b.2))
          (G.carrier_le_complexified (V _ _).2)
    have h1 : (1 : ℂ) ∈ closedBall 0 η⁻¹ := by simpa using (one_le_inv₀ hη).2 h
    have H := Complex.norm_sub_le_two_mul_div_mul_norm_sub_of_norm_le hd (inv_pos.2 hη)
      (fun z hz ↦ bound (hb _ (hdisc h hz))) h1 (by simpa [stepLine_one hq] using bound hqM)
    simpa only [Function.comp_apply, stepLine_one hq, stepLine_zero hp, sub_zero, norm_one,
      mul_one, div_inv_eq_mul, mul_right_comm (2 : ℝ)] using H
  · refine (norm_sub_le _ _).trans ((add_le_add (bound hqM) (bound hpM)).trans ?_)
    rw [← two_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg

end PairOn

end CoreLean.WilsonLoop
