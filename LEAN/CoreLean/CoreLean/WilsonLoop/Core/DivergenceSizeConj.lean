module

public import CoreLean.WilsonLoop.Core.AverageOrderMoved
public import CoreLean.WilsonLoop.Core.AxialLift
public import CoreLean.WilsonLoop.Core.TwistForms
public import CoreLean.WilsonLoop.Lattice.GaugeReduction

/-!
# The size of a second entry under a slowly varying complex gauge transformation

[WL] `prop:one-carried`(ii), the path: a complex gauge transformation `u = e^{iω}` acts on the
complex part of a pair and keeps the gauge field `U`, and if `𝐉 = D^*_U K + D_U ψ + p` at the
interior bonds of `X`, then `Ad_u 𝐉` has the forms `Ad_u K`, `Ad_u ψ` and `Ad_u p + r` with respect
to the same `U` (`SecondEntryForms.twist`).  The five numbers `eq:local-divergence-size` grow by a
factor `1 + 67 μ`, where `μ` bounds `‖ω‖` and the covariant differences of `ω` in the units of the
scale.

## Main statements

* `HasDivergenceSize.twist`: the size of `Ad_u 𝐉`, from the bounds of `ω` and of its covariant
  differences.
* `HasDivergenceSize.twist_of_norm_sub_le`: the same from the plain differences of `ω`, in a gauge
  with `U = e^{iζ}`.
* `LatticeBox.IsSlowlyVarying.hasDivergenceSize_reductionGauge`: the gauge transformations `u_t` of
  [WL] `lem:gauge-reduction`.

## Implementation notes

The estimates of the forms are those of Core `lem:membership-twist`(ii) (`Core/TwistForms.lean`).
They ask for `μ ≤ 1/128`, and [WL] uses the bound for small `μ` only.  The Hölder exponent is at
most one: the change of `ω` along a path of the length `ℓ ≤ a_j` is of the order `ℓ/a_j`, which is
at most `(ℓ/a_j)^β` for `β ≤ 1`.

## References

* [WL] `prop:one-carried`, `lem:gauge-reduction`.
* Core `def:local-divergence-form`, `lem:membership-twist`(ii).
-/

@[expose] public section

open Finset Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticePaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `‖e^{iY} - 1‖ ≤ 2 ‖Y‖` if `e^{iY}` is unitary, without a bound of `Y`. -/
theorem norm_expU_I_smul_sub_one_le_of_isU {Y : Mat} (hY : IsU (expU (I • Y))) :
    ‖((expU (I • Y) : (Mat)ˣ) : Mat) - 1‖ ≤ 2 * ‖Y‖ := by
  rcases le_total ‖Y‖ 1 with h | h
  · exact norm_expU_I_smul_sub_one_le_two_mul h
  · exact (norm_sub_le _ _).trans (by linarith [norm_le_one_of_isU hY, opNorm_one_le (N := N)])

variable [NeZero N] {G : GaugeGroup N} {S : Scales} {U : Config N S.size}
  {X : Finset (Site S.size)} {j : ℕ} {β γ : ℝ} {J : bondsIn X → Matrix (Fin N) (Fin N) ℂ}

/-- **The size of a second entry under a complex gauge transformation which keeps `U`** ([WL]
`prop:one-carried`(ii), Core `lem:membership-twist`(ii)): if `𝐉` is of the size `γ` with respect to
`U`, then `Ad_u 𝐉`, `u = e^{iω}` with `ω` in `𝔤^c`, is of the size `(1 + 67 μ) γ` with respect to
the same `U`, if `‖ω‖` and `a_j ‖D_U ω‖` are at most `μ ≤ 1/128` on `X`.  Here `U` has values in
`G` on the torus, `0 ≤ β ≤ 1` and `j ≤ k`. -/
theorem HasDivergenceSize.twist {m : ℝ} {ω : Form0 N S.size}
    (h : HasDivergenceSize G S U X j β γ J) (hG : G.LieInput) (hU : LatticeKappa.IsGField G U)
    (hj : j ≤ S.k) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hω : ∀ x ∈ X, ω x ∈ G.lieC) (hm : m ≤ 1 / 128)
    (hsize : IsFirstTwistOfSize S U X X j m ω) :
    HasDivergenceSize G S U X j β ((1 + 67 * m) * γ) fun b ↦ Ad (expU (I • ω b.1.2)) (J b) :=
  let ⟨F, hF, hs⟩ := h
  ⟨F.twist (S.spacing 0 : ℂ) U fun x ↦ expU (I • ω x), hF.twist hG hU hω,
    hs.twist_of_isFirstTwistOfSize hU subset_rfl hj hβ₀ hβ₁ hm hsize⟩

/-- **The size of a second entry under a slowly varying complex gauge transformation** ([WL]
`prop:one-carried`(ii), the path): let `U = e^{iζ}` with `‖ζ‖ ≤ z` on the bonds of `X`, and let `ω`
have values in `𝔤^c`, with `‖ω‖ ≤ w` on `X` and `‖ω(x + e_μ) - ω(x)‖ ≤ d` along the bonds of `X`.
If `𝐉` is of the size `γ` at the scale `j`, then `Ad_{e^{iω}} 𝐉` is of the size `(1 + 67 μ) γ` with
respect to the same `U`, with `μ = w + (a_j/a₀)(d + 4 z w)`, if `μ ≤ 1/128`.  The term `4 z w`
bounds the difference of `ω` and its transport by `U`.  Here `U` has values in
`G` on the torus, `0 ≤ β ≤ 1` and `j ≤ k`. -/
theorem HasDivergenceSize.twist_of_norm_sub_le {ω : Form0 N S.size} {ζ : Form1 N S.size}
    {w d z : ℝ} (h : HasDivergenceSize G S U X j β γ J) (hG : G.LieInput)
    (hU : LatticeKappa.IsGField G U) (hj : j ≤ S.k) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hω : ∀ x ∈ X, ω x ∈ G.lieC) (hw : ∀ x ∈ X, ‖ω x‖ ≤ w) (hd₀ : 0 ≤ d) (hz₀ : 0 ≤ z)
    (hd : ∀ b ∈ bondsIn X, ‖ω (b.2 + unit _ b.1) - ω b.2‖ ≤ d)
    (hζ : ∀ b ∈ bondsIn X, U b.1 b.2 = expU (I • ζ b.1 b.2) ∧ ‖ζ b.1 b.2‖ ≤ z)
    (hm : w + S.spacing j / S.spacing 0 * (d + 4 * z * w) ≤ 1 / 128) :
    HasDivergenceSize G S U X j β
      ((1 + 67 * (w + S.spacing j / S.spacing 0 * (d + 4 * z * w))) * γ)
      fun b ↦ Ad (expU (I • ω b.1.2)) (J b) := by
  have h₀ := S.spacing_pos 0
  have hj₀ := S.spacing_pos j
  refine h.twist hG hU hj hβ₀ hβ₁ hω hm ⟨fun {x} hx _ ↦ ?_, fun {b} hb _ _ _ _ ↦ ?_⟩
  · have hw₀ := (norm_nonneg _).trans (hw x hx)
    exact (hw x hx).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨hx, hxμ⟩ := mem_bondsIn.1 hb
  have hw₀ := (norm_nonneg _).trans (hw _ hx)
  obtain ⟨hUb, hz⟩ := hζ b hb
  have hunit : IsU (U b.1 b.2) := G.unitary _ (hU _ _)
  have h₁ : ‖((U b.1 b.2 : (Mat)ˣ) : Mat) - 1‖ ≤ 2 * z := by
    rw [hUb] at hunit ⊢
    linarith [norm_expU_I_smul_sub_one_le_of_isU hunit]
  have hcov : ‖Ad (U b.1 b.2) (ω (b.2 + unit _ b.1)) - ω b.2‖ ≤ d + 4 * z * w :=
    calc _ ≤ ‖Ad (U b.1 b.2) (ω (b.2 + unit _ b.1)) - ω (b.2 + unit _ b.1)‖ +
          ‖ω (b.2 + unit _ b.1) - ω b.2‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * (2 * z) * w + d := by
        refine add_le_add ((norm_Ad_sub_le_of_isU hunit _).trans ?_) (hd b hb)
        gcongr
        exact hw _ hxμ
      _ = _ := by ring
  rw [D0, Dfw, norm_smul, norm_inv, norm_real, Real.norm_of_nonneg h₀.le]
  calc _ ≤ S.spacing j * ((S.spacing 0)⁻¹ * (d + 4 * z * w)) := by gcongr
    _ = S.spacing j / S.spacing 0 * (d + 4 * z * w) := by ring
    _ ≤ _ := le_add_of_nonneg_left hw₀

/-- **The size of the second entry along the path of the gauge reduction** ([WL]
`prop:one-carried`(ii), the path): for the gauge transformations `u_t = e^{itω}`, `t ∈ [0, 1]`, of
`lem:gauge-reduction` on a box of side `D` which contains the sites and the bonds of `X`, the second
entry `R(u_t) 𝐉` is of the size `(1 + 67 μ) γ` with respect to the same `U`, with
`μ = 4aD + (a_j/a₀)(a + 4z · 4aD)`, if `μ ≤ 1/128`.  [WL] has a multiple of `|ω| + a_j a`, in
fine units; the last term comes from the transports of `U`, and is at most a multiple of the first
one when `z a_j/a₀ ≤ 1`, as it is there.  Here `U` has values in
`G` on the torus, `0 ≤ β ≤ 1` and `j ≤ k`. -/
theorem LatticeBox.IsSlowlyVarying.hasDivergenceSize_reductionGauge {B : LatticeBox S.size}
    {α ζ : Form1 N S.size} {x₀ : Site S.size} {a a' z z' t : ℝ}
    (hB : B.IsSlowlyVarying G U α ζ x₀ a a' z z') (hX : ∀ x ∈ X, x ∈ B.sites)
    (hXb : ∀ b ∈ bondsIn X, B.IsBond ⟨b.2, b.1, true⟩) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h : HasDivergenceSize G S U X j β γ J) (hG : G.LieInput) (hU : LatticeKappa.IsGField G U)
    (hj : j ≤ S.k) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hm : 4 * a * B.side + S.spacing j / S.spacing 0 * (a + 4 * z * (4 * a * B.side)) ≤ 1 / 128) :
    HasDivergenceSize G S U X j β
      ((1 + 67 * (4 * a * B.side +
        S.spacing j / S.spacing 0 * (a + 4 * z * (4 * a * B.side)))) * γ)
      fun b ↦ Ad (B.reductionGauge α x₀ t b.1.2) (J b) := by
  have key (Y : Mat) : ‖t • Y‖ ≤ ‖Y‖ := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  refine h.twist_of_norm_sub_le (ω := fun x ↦ t • B.reductionField α x₀ x) (ζ := ζ) hG hU hj hβ₀ hβ₁
    (fun x _ ↦ (G.lieCSubmodule hG).smul_of_tower_mem t (hB.reductionField_mem hG x))
    (fun x hx ↦ (key _).trans (hB.norm_reductionField_le (hX x hx))) hB.nonneg_a hB.nonneg_z
    (fun b hb ↦ ?_) (fun b hb ↦ ⟨hB.config_eq _ _ (hXb b hb), hB.norm_zeta_le _ _ (hXb b hb)⟩) hm
  rw [LatticeBox.reductionField_add_unit (hXb b hb), smul_add, add_sub_cancel_left]
  exact (key _).trans (hB.norm_alpha_le _ _ (hB.isBond_base _))

end CoreLean.WilsonLoop
