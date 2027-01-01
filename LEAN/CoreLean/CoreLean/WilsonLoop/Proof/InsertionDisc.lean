module

public import CoreLean.WilsonLoop.Proof.StepNeighbourhood
import CoreLean.DA2

/-!
# The complex line through the trivial pair — [WL] `prop:new-deviation`

## Main statements

* `isStepNbhdRep_expMul_one_of_le` verifies `eq:space-of-step` for a form and a current
  bounded in the units of scale `n`, given a bound on the first differences of the form.
* `mem_stepNbhd_expMul_smul_one` puts the line used in the Schwarz estimate in the
  neighbourhood on `X` for every `z` with `‖z‖ x < R`. This includes `x = 0`.

## Implementation notes

The bounds are local to the bonds and plaquettes of `X`. Core `cor:moved-plaquette` at
the trivial field gives the curvature bound with coefficient `10` for size at most `1/512`.
For the radius `R = min (3/4) (c_F / (2 c_G)) a` of `eq:cauchy-constants`, the condition
`10 R ≤ c_F a` holds when `c_G ≥ 5`. The current is the remainder in the divergence form,
so its first differences do not enter.

## References

[WL] `eq:space-of-step`, `eq:cauchy-constants`, `prop:new-deviation`, `eq:complex-curvature`.
Core `cor:moved-plaquette`, `def:local-divergence-form`.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The local curvature estimate of [WL] `prop:new-deviation` at the trivial configuration.
Core `cor:moved-plaquette` uses just the four bonds and both forward differences of this
plaquette in the role of `eq:complex-curvature`. -/
private theorem hs_plaq_expMul_one_le (G : GaugeGroup N) {S : Scales}
    {X : Finset (Site S.size)} {n : ℕ} {δ : ℝ} {A : Form1 N S.size}
    (hδ : 0 ≤ δ) (hsmall : δ ≤ 1 / 512)
    (hA : ∀ b ∈ bondsIn X, S.spacing n * ‖A b.1 b.2‖ ≤ δ)
    (hD : ∀ y μ ν, plaqCorners y μ ν ⊆ X →
      S.spacing n ^ 2 * ‖Dfw (S.spacing 0 : ℂ) 1 μ (A ν) y‖ ≤ δ)
    {y : Site S.size} {μ ν : Fin 4} (hp : plaqCorners y μ ν ⊆ X) :
    hs ((plaq (expMul (S.spacing 0 : ℂ) A 1) μ ν y : Mat) - 1) ≤
      10 * δ * (S.spacing 0 / S.spacing n) ^ 2 := by
  obtain ⟨hy, hyμ, hyν, hyμν⟩ := plaqCorners_subset_iff.mp hp
  have hp' : plaqCorners y ν μ ⊆ X := (plaqCorners_comm y ν μ).symm ▸ hp
  have hyνμ := (plaqCorners_subset_iff.mp hp').2.2.2
  have h := MovedPlaquette.moved_plaquette G (NeZero.pos N) (1 : Config N S.size)
    (fun _ _ ↦ G.carrier.one_mem) A μ ν y (S.spacing_pos 0)
    (S.spacing_monotone (Nat.zero_le n)) (α₀ := 0) le_rfl hδ
    (by rw [plaq_one, Units.val_one, sub_self, SupportCont.hs_zero, zero_mul])
    (hA (μ, y) (mem_bondsIn.mpr ⟨hy, hyμ⟩))
    (hA (ν, y + unit _ μ) (mem_bondsIn.mpr ⟨hyμ, hyμν⟩))
    (hA (μ, y + unit _ ν) (mem_bondsIn.mpr ⟨hyν, hyνμ⟩))
    (hA (ν, y) (mem_bondsIn.mpr ⟨hy, hyν⟩))
    (hD y μ ν hp) (hD y ν μ hp') (by norm_num) hsmall
  rw [DirectAction.move_eq_expMul, plaq_one, Units.val_one] at h
  exact h.1.trans h.2

/-- **Local bounds imply the step conditions at the trivial configuration** ([WL]
`eq:space-of-step`, `prop:new-deviation`). The representative is the given form `A`.
The current has divergence size `δ` with both potentials zero, for every exponent `β`. -/
theorem isStepNbhdRep_expMul_one_of_le {G : GaugeGroup N} {S : Scales}
    {X : Finset (Site S.size)} {n : ℕ} {β cF a δ : ℝ} {A J : Form1 N S.size}
    (hδ : 0 ≤ δ) (ha : δ < a) (hsmall : δ ≤ 1 / 512) (hcurv : 10 * δ < cF * a)
    (hA : ∀ b ∈ bondsIn X, A b.1 b.2 ∈ G.lieC ∧ S.spacing n * ‖A b.1 b.2‖ ≤ δ)
    (hD : ∀ y μ ν, plaqCorners y μ ν ⊆ X →
      S.spacing n ^ 2 * ‖Dfw (S.spacing 0 : ℂ) 1 μ (A ν) y‖ ≤ δ)
    (hJ : ∀ b ∈ bondsIn X, J b.1 b.2 ∈ G.lieC ∧ S.spacing n ^ 3 * ‖J b.1 b.2‖ ≤ δ) :
    IsStepNbhdRep G S β cF n a 1 (PairOn.ofConfig X (expMul (S.spacing 0 : ℂ) A 1) J) A where
  eq b := by rw [PairOn.ofConfig_U, expMul]
  form_mem b hb := (hA b hb).1
  form_lt b hb := (hA b hb).2.trans_lt ha
  grad_lt y μ ν hp := (hD y μ ν hp).trans_lt ha
  plaq_lt y μ ν _ hp := by
    rw [plaq_congr_of_bondsIn (PairOn.toConfig_ofConfig _ _) hp]
    have hratio := div_pos (S.spacing_pos 0) (S.spacing_pos n)
    exact (hs_plaq_expMul_one_le G hδ hsmall (fun b hb ↦ (hA b hb).2) hD hp).trans_lt
      (mul_lt_mul_of_pos_right hcurv (pow_pos hratio 2))
  J_mem b := by
    rw [PairOn.ofConfig_J]
    exact (hJ b.val b.property).1
  size := by
    refine ⟨δ, hδ, ha, HasDivergenceSize.of_norm_le hδ ?_⟩
    intro b hb
    rw [PairOn.ofConfig_J]
    exact hJ b (innerBondsIn_subset_bondsIn X hb)

/-- **The Schwarz disc lies in the step neighbourhood** ([WL] `prop:new-deviation`,
`eq:cauchy-constants`). A common bound `x` on the form, its first differences and the
current in the units of scale `n` puts the restricted pair in `𝒮_n(1)|_X` throughout
`‖z‖ x < R`, under the explicit size and curvature conditions on `R`. -/
theorem mem_stepNbhd_expMul_smul_one (G : GaugeGroup N) (S : Scales)
    (X : Finset (Site S.size)) (n : ℕ) (β cF a R x : ℝ) (A J : Form1 N S.size)
    (hG : G.LieInput) (hx : 0 ≤ x) (_hR : 0 < R) (hRa : R ≤ a) (hsmall : R ≤ 1 / 512)
    (hcurv : 10 * R ≤ cF * a)
    (hA : ∀ b ∈ bondsIn X, A b.1 b.2 ∈ G.lieC ∧ S.spacing n * ‖A b.1 b.2‖ ≤ x)
    (hD : ∀ y μ ν, plaqCorners y μ ν ⊆ X →
      S.spacing n ^ 2 * ‖Dfw (S.spacing 0 : ℂ) 1 μ (A ν) y‖ ≤ x)
    (hJ : ∀ b ∈ bondsIn X, J b.1 b.2 ∈ G.lieC ∧ S.spacing n ^ 3 * ‖J b.1 b.2‖ ≤ x)
    (z : ℂ) (hz : ‖z‖ * x < R) :
    PairOn.ofConfig X (expMul (S.spacing 0 : ℂ) (z • A) 1) (z • J) ∈
      stepNbhd G S β cF n a 1 X := by
  have hδ := mul_nonneg (norm_nonneg z) hx
  have hδF : 10 * (‖z‖ * x) < cF * a :=
    (mul_lt_mul_of_pos_left hz (by norm_num : (0 : ℝ) < 10)).trans_le hcurv
  have hnorm {t : ℝ} {B : Mat} (h : t * ‖B‖ ≤ x) : t * ‖z • B‖ ≤ ‖z‖ * x := by
    rw [norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg z)
  have hbond {t : ℝ} {B : Mat} (h : B ∈ G.lieC ∧ t * ‖B‖ ≤ x) :
      z • B ∈ G.lieC ∧ t * ‖z • B‖ ≤ ‖z‖ * x :=
    ⟨(G.lieCSubmodule hG).smul_mem z h.1, hnorm h.2⟩
  refine ⟨z • A, isStepNbhdRep_expMul_one_of_le hδ (hz.trans_le hRa)
    (hz.le.trans hsmall) hδF (fun b hb ↦ hbond (hA b hb)) ?_ (fun b hb ↦ hbond (hJ b hb))⟩
  intro y μ ν hp
  rw [Dfw_smul_form]
  exact hnorm (hD y μ ν hp)

end CoreLean.WilsonLoop
