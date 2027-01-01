module

public import CoreLean.WilsonLoop.Core.ComplexifiedCovariance
public import CoreLean.WilsonLoop.Core.DivergenceSizeConj
public import CoreLean.WilsonLoop.Proof.CarriedStepBounds
import CoreLean.WilsonLoop.Core.HessianContinuous
import CoreLean.WilsonLoop.Core.MovedAverageBond

/-!
# The path of the gauge reduction in a step neighbourhood — [WL] `eq:reduced-datum`

Let `q = (𝐔, 𝐉)` be a point of `𝒮_n(U)`, in a gauge in which `U` is slowly varying on a box.  The
complex gauge transformations `u_t = e^{itω}` of [WL] `lem:gauge-reduction` lead from `q`, through
pairs of a neighbourhood with a larger radius, to the pair `(𝐔^{u_1}, R(u_1) 𝐉)`, whose form is
smaller by the factor `5δ`, `δ` being the diameter of the box in the units of the scale `n` ([WL]
`prop:one-carried`(ii), "the path").

## Main definitions

* `smallGaugeForm`: the form of the transform of a pair by a small gauge transformation.
* `reductionThreshold ρ₀ c_G`: the bound of the radius and of the phases at which the error terms
  of `lem:gauge-reduction` are absorbed.
* `LatticeBox.IsSlowGauge`: a configuration which is `e^{iζ}` on a box, with `ζ` and its
  differences small, the conclusion of `lem:background-gauge`.
* `reducedForm`: the form of the pairs along the path `u_t`.

## Main statements

* `isLocallyGaugeInvariant_stepNbhd`: `𝒮_n(U)` is invariant under the small gauge transformations.
* `ReductionConstants.reducedDatum_le`: the inequalities behind `eq:reduced-datum`.
* `IsStepNbhdRep.carriedStepBounds_reductionGauge`: the path and `eq:reduced-datum`, in the units
  of the scale `n`.

## Implementation notes

* The error terms are absorbed at the scale `n` of the datum, where all of them are `O(τ + b)` for
  the radius `τ` and the bound `b` of `ζ`.
* The curvature along the path is bounded by conjugation, with a factor `2`, and not by
  `eq:complex-curvature`; `δ_W ≤ μ_c` is not used.

## References

* [WL] `prop:one-carried`, `eq:reduced-datum`, `lem:gauge-reduction`, `lem:background-gauge`,
  `lem:complexified-covariance`, `eq:space-of-step`.
-/

@[expose] public section

open Finset Filter Complex CoreLean.LatticePaths
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The neighbourhoods of a step and the small gauge transformations -/

section LocalInvariance

variable {S : Scales} {βd cF a ρ c : ℝ} {n : ℕ} {U : Config N S.size} {X : Finset (Site S.size)}
  {q : PairOn N X} {A' : Form1 N S.size}

variable (S U A') in
/-- The form of the transform of `e^{i a₀ A'} U` by `e^{iλ}` with respect to the same `U`, from the
function `Φ` of [WL] `eq:reduction-function` at `Z = 0`: at the bond `b = ⟨x, x + e_μ⟩` the
logarithm of `e^{iλ(x)} e^{i a₀ A'(b)} e^{-i Ad_{U(b)} λ(x + e_μ)}`. -/
def smallGaugeForm (l : Form0 N S.size) : Form1 N S.size := fun μ x ↦
  (S.spacing 0 : ℂ)⁻¹ • reductionPhase
    (l x, (S.spacing 0 : ℂ) • A' μ x, 0, Ad (U μ x) (l (x + unit _ μ)) - l x)

private theorem spacing_zero_ne_zero (S : Scales) : (S.spacing 0 : ℂ) ≠ 0 :=
  ofReal_ne_zero.2 (S.spacing_pos 0).ne'

/-- The arguments of `Φ` tend to `(0, a₀ A'(b), 0, 0)` with `λ`. -/
private theorem tendsto_args (μ : Fin 4) (x : Site S.size) :
    Tendsto (fun l : Form0 N S.size ↦ (l x, (S.spacing 0 : ℂ) • A' μ x, (0 : Mat),
      Ad (U μ x) (l (x + unit _ μ)) - l x)) (𝓝 0)
      (𝓝 (0, (S.spacing 0 : ℂ) • A' μ x, 0, 0)) := by
  have h : Continuous fun l : Form0 N S.size ↦ (l x, (S.spacing 0 : ℂ) • A' μ x, (0 : Mat),
      Ad (U μ x) (l (x + unit _ μ)) - l x) := by
    unfold Ad
    fun_prop
  simpa [Ad] using h.tendsto 0

/-- Where `‖a₀ A'(b)‖ < ρ₀`, the arguments of `Φ` are in its domain for a small `λ`. -/
private theorem eventually_norm_args_lt {μ : Fin 4} {x : Site S.size}
    (hA : ‖(S.spacing 0 : ℂ) • A' μ x‖ < ρ) :
    ∀ᶠ l : Form0 N S.size in 𝓝 0, ‖(l x, (S.spacing 0 : ℂ) • A' μ x, (0 : Mat),
      Ad (U μ x) (l (x + unit _ μ)) - l x)‖ < ρ := by
  refine (tendsto_args (U := U) μ x).norm.eventually_lt_const ?_
  have hρ := (norm_nonneg _).trans_lt hA
  simp only [Prod.norm_def, norm_zero]
  exact max_lt hρ (max_lt hA (max_lt hρ hρ))

/-- The form `smallGaugeForm` is continuous at `λ = 0`, with the value `A'` there. -/
private theorem tendsto_smallGaugeForm (hc : ReductionConstants G ρ c) {μ : Fin 4}
    {x : Site S.size} (hA : ‖(S.spacing 0 : ℂ) • A' μ x‖ < ρ / 2) :
    Tendsto (fun l ↦ smallGaugeForm S U A' l μ x) (𝓝 0) (𝓝 (A' μ x)) := by
  have hρ := hc.pos
  have hlog : ‖(S.spacing 0 : ℂ) • A' μ x‖ < Real.log 2 := by
    linarith [hc.le_one, Real.log_two_gt_d9]
  have hlt : ‖((0 : Mat), (S.spacing 0 : ℂ) • A' μ x, (0 : Mat), (0 : Mat))‖ < ρ := by
    simp only [Prod.norm_def, norm_zero]
    exact max_lt hρ (max_lt (by linarith) (max_lt hρ hρ))
  have han : ContinuousAt (reductionPhase (N := N))
      (0, (S.spacing 0 : ℂ) • A' μ x, 0, 0) := by
    have h := (analyticAt_reductionRemainder (hc.norm_product_sub_one_lt _ hlt)).continuousAt
    have h' : reductionPhase (N := N) = fun w ↦ w.2.1 - w.2.2.2 + reductionRemainder w :=
      funext reductionPhase_eq
    rw [h']
    fun_prop
  have h := ((han.tendsto.comp (tendsto_args (U := U) μ x)).const_smul (S.spacing 0 : ℂ)⁻¹)
  rwa [reductionPhase_Y hlog, inv_smul_smul₀ (spacing_zero_ne_zero S)] at h

variable [NeZero N]

omit [NeZero N] in
/-- The sizes of `λ` and of its differences vanish with `λ`. -/
private theorem eventually_isFirstTwistOfSize {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l : Form0 N S.size in 𝓝 0, IsFirstTwistOfSize S U X X n ε l := by
  have h₀ (x : Site S.size) : ∀ᶠ l : Form0 N S.size in 𝓝 0, ‖l x‖ < ε := by
    have h : Continuous fun l : Form0 N S.size ↦ ‖l x‖ := by fun_prop
    exact h.tendsto' 0 0 (by simp) |>.eventually_lt_const hε
  have h₁ (b : Fin 4 × Site S.size) : ∀ᶠ l : Form0 N S.size in 𝓝 0,
      S.spacing n * ‖D0 (S.spacing 0 : ℂ) U l b.1 b.2‖ < ε := by
    have h : Continuous fun l : Form0 N S.size ↦
        S.spacing n * ‖D0 (S.spacing 0 : ℂ) U l b.1 b.2‖ := by
      unfold D0 Dfw Ad
      fun_prop
    exact h.tendsto' 0 0 (by simp [D0, Dfw, Ad]) |>.eventually_lt_const hε
  filter_upwards [eventually_all.2 h₀, eventually_all.2 h₁] with l h₀ h₁
  exact ⟨fun {x} _ _ ↦ (h₀ x).le, fun {b} _ _ _ _ _ ↦ (h₁ b).le⟩

/-- **The conditions `eq:space-of-step` about one configuration are open along the gauge
transformations with values in `G`**: if `q` satisfies them about `U`, with `a₀ A'` small, then so
does `q^{e^{iλ}}`, about the same `U`, for the small `λ` with values in `𝔤`. -/
theorem IsStepNbhdRep.eventually_gauge (h : IsStepNbhdRep G S βd cF n a U q A')
    (hc : ReductionConstants G ρ c) (hG : G.LieInput) (hU : LatticeKappa.IsGField G U)
    (hn : n ≤ S.k) (hβ₀ : 0 ≤ βd) (hβ₁ : βd ≤ 1)
    (hA : ∀ b ∈ bondsIn X, ‖(S.spacing 0 : ℂ) • A' b.1 b.2‖ < ρ / 2) :
    ∀ᶠ l : Form0 N S.size in 𝓝 0, (∀ y, l y ∈ G.lie) →
      IsStepNbhdRep G S βd cF n a U (q.gauge fun y ↦ expU (I • l y))
        (smallGaugeForm S U A' l) := by
  obtain ⟨γ, hγ, hγa, hJ⟩ := h.size
  have hargs (b) (hb : b ∈ bondsIn X) :=
    eventually_norm_args_lt (U := U) ((hA b hb).trans (half_lt_self hc.pos))
  have hform (b) (hb : b ∈ bondsIn X) : ∀ᶠ l in 𝓝 0,
      S.spacing n * ‖smallGaugeForm S U A' l b.1 b.2‖ < a :=
    ((tendsto_smallGaugeForm hc (hA b hb)).norm.const_mul _).eventually_lt_const (h.form_lt b hb)
  have hgrad (p : Site S.size × Fin 4 × Fin 4) (hp : plaqCorners p.1 p.2.1 p.2.2 ⊆ X) :
      ∀ᶠ l in 𝓝 0, S.spacing n ^ 2 *
        ‖Dfw (S.spacing 0 : ℂ) U p.2.1 (smallGaugeForm S U A' l p.2.2) p.1‖ < a := by
    obtain ⟨hx, hxμ, hxν, hxμν⟩ := plaqCorners_subset_iff.1 hp
    have h₁ := tendsto_smallGaugeForm (U := U) hc (hA (p.2.2, p.1) (mem_bondsIn.2 ⟨hx, hxν⟩))
    have h₂ := tendsto_smallGaugeForm (U := U) hc
      (hA (p.2.2, p.1 + unit _ p.2.1) (mem_bondsIn.2 ⟨hxμ, hxμν⟩))
    refine Tendsto.eventually_lt_const (h.grad_lt _ _ _ hp) (Tendsto.const_mul _ (Tendsto.norm ?_))
    exact (((h₂.const_mul _).mul_const _).sub h₁).const_smul _
  have hsize : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ≤ 1 / 128 ∧ (1 + 67 * ε) * γ < a := by
    have h₁ : Tendsto (fun ε : ℝ ↦ (1 + 67 * ε) * γ) (𝓝 0) (𝓝 γ) := by
      have h : Continuous fun ε : ℝ ↦ (1 + 67 * ε) * γ := by fun_prop
      simpa using h.tendsto 0
    exact nhdsWithin_le_nhds ((eventually_le_nhds (by norm_num)).and
      (h₁.eventually_lt_const hγa))
  obtain ⟨ε, ⟨hε₁, hε₂⟩, hε⟩ := (hsize.and self_mem_nhdsWithin).exists
  filter_upwards [(eventually_all_finset _).2 hargs, (eventually_all_finset _).2 hform,
    eventually_all.2 fun p ↦ eventually_imp_distrib_left.2 (hgrad p),
    eventually_isFirstTwistOfSize (S := S) (U := U) (X := X) (n := n) hε]
    with l hargs hform hgrad hl hlG
  have hlC (y) : l y ∈ G.lieC := GaugeGroup.lie_subset_lieC (hlG y)
  refine
    { eq := fun b ↦ ?_
      form_mem := fun b hb ↦ (G.lieCSubmodule hG).smul_mem _ <| hc.phase_mem _ (hlC _) _
        ((G.lieCSubmodule hG).smul_mem _ (h.form_mem b hb)) _ (G.lieCSubmodule hG).zero_mem _
        ((G.lieCSubmodule hG).sub_mem (GaugeGroup.Ad_mem_lieC_of_mem (hU _ _) (hlC _)) (hlC _))
        (hargs b hb)
      form_lt := hform
      grad_lt := fun x μ ν hp ↦ hgrad (x, μ, ν) hp
      plaq_lt := fun x μ ν hμν hp ↦ ?_
      J_mem := fun b ↦
        GaugeGroup.Ad_mem_lieC_of_mem (GaugeGroup.expU_I_smul_mem (hlG _)) (h.J_mem b)
      size := ⟨_, by positivity, hε₂, hJ.twist hG hU hn hβ₀ hβ₁ (fun x _ ↦ hlC x) hε₁ hl⟩ }
  · have hlt := hc.norm_product_sub_one_lt _ (hargs b.1 b.2)
    rw [PairOn.gauge_U, h.eq, smallGaugeForm, mul_smul, mul_smul,
      smul_inv_smul₀ (spacing_zero_ne_zero S)]
    have e : expU (I • reductionPhase (l b.1.2, (S.spacing 0 : ℂ) • A' b.1.1 b.1.2, 0,
        Ad (U b.1.1 b.1.2) (l (b.1.2 + unit _ b.1.1)) - l b.1.2)) =
        expU (I • l b.1.2) * expU (I • (S.spacing 0 : ℂ) • A' b.1.1 b.1.2) *
          (U b.1.1 b.1.2 * (expU (I • l (b.1.2 + unit _ b.1.1)))⁻¹ * (U b.1.1 b.1.2)⁻¹) := by
      rw [expU_inv, expU_conj, ← smul_neg, Ad_smul]
      ext1
      simp only [expU_val, Units.val_mul]
      rw [exp_I_smul_reductionPhase hlt, reductionProduct]
      simp [Ad, mul_assoc]
    rw [e]
    group
  · have e := hs_plaq_toConfig_gauge_sub_one (q := q) (p := (x, μ, ν))
      (fun y ↦ (⟨expU (I • l y), GaugeGroup.expU_I_smul_mem (hlG y)⟩ : G.carrier)) hp
    exact e.trans_lt (h.plaq_lt x μ ν hμν hp)

/-- **The set `𝒮_n(U)|_X` is invariant under the small gauge transformations with values in `G`**,
if its radius is at most `ρ₀/2` ([WL] `lem:complexified-covariance` uses the open invariant union of
these sets over the configurations `U`). -/
theorem isLocallyGaugeInvariant_stepNbhd (hc : ReductionConstants G ρ c) (hG : G.LieInput)
    (hU : LatticeKappa.IsGField G U) (hn : n ≤ S.k) (hβ₀ : 0 ≤ βd) (hβ₁ : βd ≤ 1)
    (ha : a ≤ ρ / 2) : PairOn.IsLocallyGaugeInvariant G (stepNbhd G S βd cF n a U X) := by
  rintro q ⟨A', h⟩
  refine (h.eventually_gauge hc hG hU hn hβ₀ hβ₁ fun b hb ↦ ?_).mono fun l hl hlG ↦ ⟨_, hl hlG⟩
  rw [norm_smul, norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le]
  exact ((mul_le_mul_of_nonneg_right (S.spacing_monotone n.zero_le) (norm_nonneg _)).trans_lt
    (h.form_lt b hb)).trans_le ha

end LocalInvariance

/-! ### The absorption of the error terms -/

/-- **A bound of the radius and of the phases which absorbs the error terms** of [WL]
`lem:gauge-reduction` ([WL] `prop:one-carried`(ii), "for `γ` small"): it depends on the constants
`ρ₀` and `c_G` of the group only. -/
def reductionThreshold (ρ c : ℝ) : ℝ := min (ρ / 8) (1 / (1000 * c))

theorem ReductionConstants.reductionThreshold_pos {ρ c : ℝ} (hc : ReductionConstants G ρ c) :
    0 < reductionThreshold ρ c :=
  lt_min (by linarith [hc.pos]) (by have := hc.one_le; positivity)

/-- **The reduced datum, the inequalities of the constants** ([WL] `eq:reduced-datum`): in fine
units let `η` be the inverse of the scale, `τη` and `τη²` the bounds of `α` and of its
differences, `bη` and `bη²` those of `ζ`, and `D` the side of the box, with `Dη ≤ (9/8) δ` and
`δ ≤ 1/2`.  If `τ` and `b` are at most `reductionThreshold ρ₀ c_G`, the bounds of
`lem:gauge-reduction` are at most `5δτη` for `α_1`, `3τη` for `α_t` and `2τη²` for the differences
of `α_t`, and the number `μ` of `LatticeBox.IsSlowlyVarying.hasDivergenceSize_reductionGauge` is at
most `1/128`. -/
theorem ReductionConstants.reducedDatum_le {ρ c τ b η D δ : ℝ} (hc : ReductionConstants G ρ c)
    (hτ₀ : 0 < τ) (hτ : τ ≤ reductionThreshold ρ c) (hb₀ : 0 ≤ b)
    (hb : b ≤ reductionThreshold ρ c) (hη₀ : 0 < η) (hη₁ : η ≤ 1) (hD : 1 ≤ D)
    (hDδ : D * η ≤ 9 / 8 * δ) (hδ : δ ≤ 1 / 2) :
    IsReductionSmall ρ (τ * η) (b * η) D ∧
      4 * D * plainDiffBound c (τ * η) (τ * η ^ 2) (b * η) +
        reductionErrorBound c (τ * η) (b * η) D < 5 * δ * τ * η ∧
      2 * (τ * η) + reductionErrorBound c (τ * η) (b * η) D < 3 * τ * η ∧
      reducedDiffBound c (τ * η) (τ * η ^ 2) (b * η) (b * η ^ 2) D < 2 * τ * η ^ 2 ∧
      4 * (τ * η) * D + η⁻¹ * (τ * η + 4 * (b * η) * (4 * (τ * η) * D)) ≤ 1 / 128 := by
  have hc₁ := hc.one_le
  have hc₀ : 0 < c := by linarith
  have hρ := hc.pos
  -- `p` is the side in the units of the scale, `t = cτ` and `s = cb` are small
  obtain ⟨p, hp⟩ : ∃ p, p = D * η := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = c * τ := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = c * b := ⟨_, rfl⟩
  have hsmall {y : ℝ} (hy : y ≤ reductionThreshold ρ c) : c * y ≤ 1 / 1000 := by
    have := (hy.trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have ht₁ : t ≤ 1 / 1000 := ht ▸ hsmall hτ
  have hs₁ : s ≤ 1 / 1000 := hs ▸ hsmall hb
  have ht₀ : 0 < t := by rw [ht]; positivity
  have hs₀ : 0 ≤ s := by rw [hs]; positivity
  have hηp : η ≤ p := hp ▸ le_mul_of_one_le_left hη₀.le hD
  have hp₁ : p ≤ 9 / 16 := by rw [hp]; linarith
  have hp₀ : 0 < p := hη₀.trans_le hηp
  have hτρ := hτ.trans (min_le_left _ _)
  have hbρ := hb.trans (min_le_left _ _)
  -- the remainder of second order
  have hr : reductionErrorBound c (τ * η) (b * η) D =
      τ * η * (8 * t * p + 4 * t * η + 2 * s * η + 4 * s * p) := by
    rw [reductionErrorBound, ht, hs, hp]; ring
  have key {x y q : ℝ} (hx : x ≤ 1 / 1000) (hy₀ : 0 ≤ y) (hy : y ≤ q) : x * y ≤ q / 1000 :=
    (mul_le_mul hx hy hy₀ (by norm_num)).trans_eq (by ring)
  have htp := key ht₁ hp₀.le le_rfl
  have htη := key ht₁ hη₀.le hηp
  have hsη := key hs₁ hη₀.le hηp
  have hsp := key hs₁ hp₀.le le_rfl
  have hr₁ : 8 * t * p + 4 * t * η + 2 * s * η + 4 * s * p ≤ 18 / 1000 * p := by
    linarith only [htp, htη, hsη, hsp]
  have hτη : 0 < τ * η := by positivity
  have hd : plainDiffBound c (τ * η) (τ * η ^ 2) (b * η) = τ * η ^ 2 * (1 + s) := by
    rw [plainDiffBound, hs]; ring
  have hpδ : p ≤ 9 / 8 * δ := hp ▸ hDδ
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have e : 4 * (τ * η) * D = 4 * (τ * p) := by rw [hp]; ring
    linarith only [e, mul_le_of_le_one_right hτ₀.le (hp₁.trans (by norm_num)), hτρ]
  · linarith only [mul_le_of_le_one_right hτ₀.le hη₁, hτρ, hρ]
  · linarith only [mul_le_of_le_one_right hb₀ hη₁, hbρ, hρ]
  · have e : 4 * D * plainDiffBound c (τ * η) (τ * η ^ 2) (b * η) = τ * η * (4 * p * (1 + s)) := by
      rw [hd, hp]; ring
    rw [e, hr, ← mul_add, show 5 * δ * τ * η = τ * η * (5 * δ) by ring]
    refine mul_lt_mul_of_pos_left ?_ hτη
    linarith only [hsp, hr₁, hpδ, hp₀]
  · rw [hr, show 2 * (τ * η) = τ * η * 2 by ring, ← mul_add,
      show 3 * τ * η = τ * η * 3 by ring]
    exact mul_lt_mul_of_pos_left (by linarith only [hr₁, hp₁]) hτη
  · obtain ⟨R, hR⟩ : ∃ R, R = 8 * t * p + 4 * t * η + 2 * s * η + 4 * s * p := ⟨_, rfl⟩
    have e : reducedDiffBound c (τ * η) (τ * η ^ 2) (b * η) (b * η ^ 2) D =
        τ * η ^ 2 * ((1 + s) + s * (2 + R) + (2 * t + s) +
          (4 * t * p + 2 * t * η + s * η) * (1 + s) + (4 * p + 2 * η) * s) := by
      rw [reducedDiffBound, hr, ← hR, hd, hp, ht, hs]; ring
    rw [e, show 2 * τ * η ^ 2 = τ * η ^ 2 * 2 by ring]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    have hR₀ : 0 ≤ R := by rw [hR]; positivity
    have h₁ := key hs₁ (by positivity : 0 ≤ 2 + R)
      (by linarith only [hR, hr₁, hp₁] : 2 + R ≤ 3)
    have h₂ := key hs₁ (by positivity : 0 ≤ 4 * p + 2 * η)
      (by linarith only [hp₁, hη₁] : 4 * p + 2 * η ≤ 5)
    have h₃ : (4 * t * p + 2 * t * η + s * η) * (1 + s) ≤ 7 / 1000 * 2 :=
      mul_le_mul (by linarith only [htp, htη, hsη, hp₁]) (by linarith only [hs₁]) (by positivity)
        (by norm_num)
    linarith only [h₁, h₂, h₃, ht₁, hs₁]
  · have hle {y : ℝ} (hy₀ : 0 ≤ y) (hy : y ≤ reductionThreshold ρ c) : y ≤ 1 / 1000 :=
      (le_mul_of_one_le_left hy₀ hc₁).trans (hsmall hy)
    have hτ₁ := hle hτ₀.le hτ
    have hτp := key hτ₁ hp₀.le hp₁
    have hbτp := key (hle hb₀ hb) (by positivity : 0 ≤ τ * p) hτp
    have e : 4 * (τ * η) * D + η⁻¹ * (τ * η + 4 * (b * η) * (4 * (τ * η) * D)) =
        4 * (τ * p) + τ + 16 * (b * (τ * p)) := by
      rw [hp]; field_simp; ring
    rw [e]
    linarith only [hτ₁, hτp, hbτp]

/-! ### The reduced datum -/

/-- **A gauge in which a configuration is slowly varying on a box** ([WL] `lem:background-gauge`, as
`prop:one-carried`(ii), "the gauge", uses it): `U = e^{iζ}` on the bonds of the box, with `ζ` in
`𝔤`, `‖ζ(b)‖ ≤ z` and `‖ζ(b + e) - ζ(b)‖ ≤ z'`.  These are the conditions of
`LatticeBox.IsSlowlyVarying` on the real part. -/
structure LatticeBox.IsSlowGauge {n : ℕ} (B : LatticeBox n)
    (G : GaugeGroup N) (U : Config N n) (ζ : Form1 N n) (z z' : ℝ) : Prop where
  /-- `U = e^{iζ}` on the bonds of the box. -/
  config_eq : ∀ μ x, B.IsBond ⟨x, μ, true⟩ → U μ x = expU (I • ζ μ x)
  /-- `ζ` has values in `𝔤`. -/
  zeta_mem : ∀ μ x, B.IsBond ⟨x, μ, true⟩ → ζ μ x ∈ G.lie
  /-- `‖ζ(b)‖ ≤ z`. -/
  norm_zeta_le : ∀ μ x, B.IsBond ⟨x, μ, true⟩ → ‖ζ μ x‖ ≤ z
  /-- `‖ζ(b + e) - ζ(b)‖ ≤ z'` for `b, b + e` in the box. -/
  norm_zeta_sub_le : ∀ ν μ x, B.IsBond ⟨x, μ, true⟩ → B.IsBond ⟨x + unit n ν, μ, true⟩ →
    B.IsBond ⟨x, ν, true⟩ → ‖ζ μ (x + unit n ν) - ζ μ x‖ ≤ z'

/-- Larger bounds may be used in `LatticeBox.IsSlowGauge`. -/
theorem LatticeBox.IsSlowGauge.mono {n : ℕ} {B : LatticeBox n} {U : Config N n} {ζ : Form1 N n}
    {z₁ z₁' z₂ z₂' : ℝ} (h : B.IsSlowGauge G U ζ z₁ z₁') (hz : z₁ ≤ z₂) (hz' : z₁' ≤ z₂') :
    B.IsSlowGauge G U ζ z₂ z₂' where
  config_eq := h.config_eq
  zeta_mem := h.zeta_mem
  norm_zeta_le μ x hb := (h.norm_zeta_le μ x hb).trans hz
  norm_zeta_sub_le ν μ x hb hb' hν := (h.norm_zeta_sub_le ν μ x hb hb' hν).trans hz'

/-- The trivial configuration is slowly varying in the trivial gauge. -/
theorem LatticeBox.isSlowGauge_one {n : ℕ} (B : LatticeBox n) (G : GaugeGroup N) {z z' : ℝ}
    (hz : 0 ≤ z) (hz' : 0 ≤ z') : B.IsSlowGauge G 1 0 z z' where
  config_eq _ _ _ := Units.ext (by simp)
  zeta_mem _ _ _ := G.zero_mem_lie
  norm_zeta_le _ _ _ := by simpa using hz
  norm_zeta_sub_le _ _ _ _ _ _ := by simpa using hz'

section Reduced

variable [NeZero N] {S : Scales} {βd cF ρ c τ b δ : ℝ} {n : ℕ} {U : Config N S.size}
  {X Y : Finset (Site S.size)} {q : PairOn N Y} {A' ζ : Form1 N S.size} {B : LatticeBox S.size}
  {x₀ : Site S.size}

local notation "η" => S.spacing 0 / S.spacing n

omit [NeZero N] in
private theorem norm_spacing_smul (Z : Mat) :
    ‖(S.spacing 0 : ℂ) • Z‖ = S.spacing n * ‖Z‖ * η := by
  have := (S.spacing_pos n).ne'
  rw [norm_smul, norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le]
  field_simp

omit [NeZero N] in
private theorem norm_Dfw_spacing_smul (ν : Fin 4) (f : Form0 N S.size) (x : Site S.size) :
    ‖Dfw 1 U ν (fun y ↦ (S.spacing 0 : ℂ) • f y) x‖ =
      S.spacing n ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U ν f x‖ * η ^ 2 := by
  have h₀ := S.spacing_pos 0
  have hn := (S.spacing_pos n).ne'
  have e : Dfw 1 U ν (fun y ↦ (S.spacing 0 : ℂ) • f y) x =
      (S.spacing 0 : ℂ) ^ 2 • Dfw (S.spacing 0 : ℂ) U ν f x := by
    rw [Dfw_smul', Dfw, Dfw, inv_one, one_smul, smul_smul, sq, mul_assoc,
      mul_inv_cancel₀ (spacing_zero_ne_zero S), mul_one]
  rw [e, norm_smul, norm_pow, norm_real, Real.norm_of_nonneg h₀.le]
  field_simp

omit [NeZero N] in
/-- **The hypotheses of `lem:gauge-reduction`** for a point of `𝒮_n(U)` of the radius `τ`, in a
gauge in which `U` is slowly varying on the box. -/
theorem IsStepNbhdRep.isSlowlyVarying {z z' : ℝ} (h : IsStepNbhdRep G S βd cF n τ U q A')
    (hG : G.LieInput) (hBY : ∀ x ∈ B.sites, x ∈ Y) (hU : B.IsSlowGauge G U ζ z z')
    (hx₀ : ∀ μ, B.IsBond ⟨x₀, μ, true⟩) :
    B.IsSlowlyVarying G U (fun μ x ↦ (S.spacing 0 : ℂ) • A' μ x) ζ x₀ (τ * η) (τ * η ^ 2) z z' := by
  have hη : 0 < η := div_pos (S.spacing_pos 0) (S.spacing_pos n)
  have hb {μ : Fin 4} {x : Site S.size} (hx : B.IsBond ⟨x, μ, true⟩) : (μ, x) ∈ bondsIn Y :=
    mem_bondsIn.2 ⟨hBY _ hx.site_mem, hBY _ (by simpa [Bond.plus] using hx.plus_mem)⟩
  refine ⟨hx₀, hU.config_eq, hU.zeta_mem, fun μ x hx ↦ (G.lieCSubmodule hG).smul_mem _
    (h.form_mem _ (hb hx)), fun μ x hx ↦ ?_, fun ν μ x hx hx' hν ↦ ?_, hU.norm_zeta_le,
    hU.norm_zeta_sub_le⟩
  · rw [norm_spacing_smul (n := n)]
    exact mul_le_mul_of_nonneg_right (h.form_lt _ (hb hx)).le hη.le
  · rw [norm_Dfw_spacing_smul (n := n)]
    refine mul_le_mul_of_nonneg_right (h.grad_lt x ν μ ?_).le (by positivity)
    obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 (hb hx)
    obtain ⟨h₃, h₄⟩ := mem_bondsIn.1 (hb hx')
    exact plaqCorners_subset_iff.2 ⟨h₁, h₃, h₂, h₄⟩

variable (S B A' ζ x₀) in
/-- The form of the pair `(𝐔^{u_t}, R(u_t) 𝐉)` with respect to `U`: `α_t / a₀`, for the field `α_t`
of [WL] `lem:gauge-reduction`. -/
def reducedForm (t : ℝ) : Form1 N S.size := fun μ x ↦ (S.spacing 0 : ℂ)⁻¹ •
  B.reducedField (fun μ x ↦ (S.spacing 0 : ℂ) • A' μ x) ζ x₀ t μ x

omit [NeZero N] in
private theorem smul_reducedForm (t : ℝ) (μ : Fin 4) (x : Site S.size) :
    (S.spacing 0 : ℂ) • reducedForm S A' ζ B x₀ t μ x =
      B.reducedField (fun μ x ↦ (S.spacing 0 : ℂ) • A' μ x) ζ x₀ t μ x :=
  smul_inv_smul₀ (spacing_zero_ne_zero S) _

/-- **The pairs along the path of the gauge reduction** ([WL] `prop:one-carried`(ii), "the path" and
`eq:reduced-datum`), in the units of the scale `n` of the datum: let `q` lie in `𝒮_n(U)` with the
radius `τ`, let `U` be slowly varying on a box of the side `D`, `D a₀/a_n ≤ (9/8) δ`, with `τ` and
the bounds of `ζ` at most `reductionThreshold ρ₀ c_G`.  Then on a set `X` in the box the transforms
by `u_t`, `t ∈ [0, 1]`, satisfy the conditions with the radius `3τ` of the form and `2τ` of the
differences, the plaquettes and the second entry, about the same `U`; and the form at `t = 1` is
less than `5δτ`.  The curvature is bounded by that of `q`, by conjugation, in place of
`eq:complex-curvature`; so `δ_W ≤ μ_c` is not used. -/
theorem IsStepNbhdRep.carriedStepBounds_reductionGauge (h : IsStepNbhdRep G S βd cF n τ U q A')
    (hG : G.LieInput) (hc : ReductionConstants G ρ c) (hUG : LatticeKappa.IsGField G U)
    (hn : n ≤ S.k) (hβ₀ : 0 ≤ βd) (hβ₁ : βd ≤ 1) (hcF : 0 ≤ cF) (hXY : X ⊆ Y)
    (hBY : ∀ x ∈ B.sites, x ∈ Y) (hXB : ∀ x ∈ X, x ∈ B.sites)
    (hXb : ∀ b ∈ bondsIn X, B.IsBond ⟨b.2, b.1, true⟩) (hx₀ : ∀ μ, B.IsBond ⟨x₀, μ, true⟩)
    (hU : B.IsSlowGauge G U ζ (b * η) (b * η ^ 2)) (hτ : τ ≤ reductionThreshold ρ c)
    (hb₀ : 0 ≤ b) (hb : b ≤ reductionThreshold ρ c) (hδ : δ ≤ 1 / 2)
    (hD : B.side * η ≤ 9 / 8 * δ) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, CarriedStepBounds G S βd cF n (3 * τ) (2 * τ) U
      ((q.restrict hXY).gauge (B.reductionGauge (fun μ x ↦ (S.spacing 0 : ℂ) • A' μ x) x₀ t))
        (reducedForm S A' ζ B x₀ t)) ∧
      ∀ e ∈ bondsIn X, S.spacing n * ‖reducedForm S A' ζ B x₀ 1 e.1 e.2‖ < 5 * δ * τ := by
  have hη₀ : 0 < η := div_pos (S.spacing_pos 0) (S.spacing_pos n)
  have hη₁ : η ≤ 1 := (div_le_one (S.spacing_pos n)).2 (S.spacing_monotone n.zero_le)
  have hη : η⁻¹ = S.spacing n / S.spacing 0 := inv_div _ _
  obtain ⟨γ, hγ, hγτ, hJ⟩ := h.size
  have hτ₀ : 0 < τ := hγ.trans_lt hγτ
  have hsv := h.isSlowlyVarying hG hBY hU hx₀
  have hD₁ : (1 : ℝ) ≤ B.side := by exact_mod_cast LatticeBox.one_le_side_of_isBond (hx₀ 0)
  obtain ⟨hsm, h₁, h₂, h₃, h₄⟩ := hc.reducedDatum_le hτ₀ hτ hb₀ hb hη₀ hη₁ hD₁ hD hδ
  -- the bounds of the fields in the units of the scale
  have hform {y : ℝ} {t : ℝ} {e : Fin 4 × Site S.size}
      (hy : ‖B.reducedField (fun μ x ↦ (S.spacing 0 : ℂ) • A' μ x) ζ x₀ t e.1 e.2‖ < y * η) :
      S.spacing n * ‖reducedForm S A' ζ B x₀ t e.1 e.2‖ < y := by
    rw [← smul_reducedForm, norm_spacing_smul (n := n)] at hy
    exact lt_of_mul_lt_mul_right hy hη₀.le
  refine ⟨fun t ht ↦ ?_, fun e he ↦ hform
    ((hsv.norm_reducedField_one_le hc hsm (hXb e he)).trans_lt h₁)⟩
  have hlt : ∀ e ∈ bondsIn X, S.spacing n * ‖reducedForm S A' ζ B x₀ t e.1 e.2‖ < 3 * τ :=
    fun e he ↦ hform ((hsv.norm_reducedField_le hc hsm ht (hXb e he)).trans_lt h₂)
  have hgrad (x μ ν) (hp : plaqCorners x μ ν ⊆ X) :
      S.spacing n ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U μ (reducedForm S A' ζ B x₀ t ν) x‖ < 2 * τ := by
    obtain ⟨hx, hxμ, hxν, hxμν⟩ := plaqCorners_subset_iff.1 hp
    have h := (hsv.norm_Dfw_reducedField_le hG hc hsm ht
      (hXb (ν, x) (mem_bondsIn.2 ⟨hx, hxν⟩)) (hXb (ν, x + unit _ μ) (mem_bondsIn.2 ⟨hxμ, hxμν⟩))
      (hXb (μ, x) (mem_bondsIn.2 ⟨hx, hxμ⟩))).trans_lt h₃
    rw [show B.reducedField (fun μ x ↦ (S.spacing 0 : ℂ) • A' μ x) ζ x₀ t ν =
      fun y ↦ (S.spacing 0 : ℂ) • reducedForm S A' ζ B x₀ t ν y from
        funext fun y ↦ (smul_reducedForm t ν y).symm, norm_Dfw_spacing_smul (n := n)] at h
    exact lt_of_mul_lt_mul_right h (by positivity)
  have hplaq (x μ ν) (hμν : μ ≠ ν) (hp : plaqCorners x μ ν ⊆ X) :
      hs ((plaq ((q.restrict hXY).gauge (B.reductionGauge
        (fun μ x ↦ (S.spacing 0 : ℂ) • A' μ x) x₀ t)).toConfig μ ν x : Mat) - 1) <
          cF * (2 * τ) * η ^ 2 := by
    have hq := h.plaq_lt x μ ν hμν (hp.trans hXY)
    have hω : ‖I • t • B.reductionField (fun μ x ↦ (S.spacing 0 : ℂ) • A' μ x) x₀ x‖ ≤ 1 / 8 := by
      have hx := hsv.norm_reductionField_le (hXB x (plaqCorners_subset_iff.1 hp).1)
      have hμ : 0 ≤ η⁻¹ * (τ * η + 4 * (b * η) * (4 * (τ * η) * B.side)) := by positivity
      rw [norm_smul, norm_I, one_mul, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (by linarith only [hx, hμ, h₄])
    obtain ⟨hu, hu'⟩ := norm_expU_le_of_le hω
    have huu := mul_le_mul hu hu' (norm_nonneg _) (by norm_num)
    rw [plaq_congr_of_bondsIn (PairOn.eqOnBondsIn_toConfig_gauge _ _) hp]
    refine (hs_plaq_gauge_le _ _ μ ν x).trans_lt ?_
    rw [plaq_congr_of_bondsIn (PairOn.toConfig_restrict hXY q) hp]
    refine (mul_le_mul_of_nonneg_right (huu.trans (by norm_num : (_ : ℝ) ≤ 2))
      (hs_nonneg _)).trans_lt ?_
    linarith only [hq]
  have hsize : HasDivergenceSize G S U X n βd (2 * γ) ((q.restrict hXY).gauge (B.reductionGauge
      (fun μ x ↦ (S.spacing 0 : ℂ) • A' μ x) x₀ t)).J := by
    rw [hη] at h₄
    refine (hsv.hasDivergenceSize_reductionGauge hXB hXb ht (hJ.restrict hXY) hG hUG hn hβ₀ hβ₁
      h₄).mono_const (mul_le_mul_of_nonneg_right ?_ hγ)
    linarith only [h₄]
  have h23 : 2 * τ ≤ 3 * τ := by linarith only [hτ₀]
  have hγ2 : 2 * γ < 2 * τ := by linarith only [hγτ]
  refine ⟨⟨fun e ↦ ?_, fun e he ↦ (G.lieCSubmodule hG).smul_mem _
    (hsv.reducedField_mem hG hc hsm ht (hXb e he)), hlt,
    fun x μ ν hp ↦ (hgrad x μ ν hp).trans_le h23,
    fun x μ ν hμν hp ↦ (hplaq x μ ν hμν hp).trans_le (by gcongr), fun e ↦ ?_,
    ⟨2 * γ, by positivity, hγ2.trans_le h23, hsize⟩⟩, hgrad, hplaq,
    ⟨2 * γ, by positivity, hγ2, hsize⟩⟩
  · have e₁ := hsv.gauge_eq hc hsm ht (hXb e.1 e.2)
    rw [PairOn.gauge_U, PairOn.restrict_U, h.eq, mul_smul, mul_smul, smul_reducedForm, ← e₁]
    rfl
  · exact GaugeGroup.Ad_mem_lieC hG
      (hsv.reductionGauge_mem_complexified hG t _) (h.J_mem _)

end Reduced

end CoreLean.WilsonLoop
