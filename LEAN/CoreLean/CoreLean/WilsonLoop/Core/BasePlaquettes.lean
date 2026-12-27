module

public import CoreLean.RelativeAverageOrder
public import CoreLean.WilsonLoop.Core.ProductForm
public import CoreLean.WilsonLoop.Core.ReferenceFieldLemmas

/-!
# The plaquettes of a configuration over a base

Let `W₀ = e^{ia₀𝐒}U` be a base over a reference field `U` (`eq:base` of the Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`).  The configurations of the chain are
`(e^{ia₀𝔶}W₀)^k` with a form `𝔶` whose norms `N(𝔶; x)` are small (`prop:first-configuration`,
`prop:second-configuration`).  Their plaquettes are those of the move of `U` by one form, the form
of the product, so that they are small by `cor:moved-plaquette`.

## Main statements

* `CoreLean.WilsonLoop.hs_plaq_expMul_sub_one_le`: a plaquette of a move of a gauge field, from the
  norm `N(A; x)` at its base point.
* `CoreLean.WilsonLoop.IsBaseRep.hs_plaq_expMul_sub_one_le`: a plaquette of `e^{ia₀𝔶}W₀`.

## References

* Core, `cor:moved-plaquette`, `eq:base`, `eq:unit-norms`, `lem:product`,
  `prop:second-configuration`, the proof of `lem:component-hypotheses`(ii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths LatticeKappa

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales}

/-- **A plaquette of a move of a gauge field, in a unit** (Core, `cor:moved-plaquette`): let `U` be
a gauge field whose plaquette `p = p_{μν}(x)` is at most `α (a₀/a)²`, and `A` a form with `N(A; x) ≤
ρ` in the unit `a ≥ a₀`.  Then the plaquette `p` of `e^{ia₀A}U` is at most `(α + 10ρ)(a₀/a)²`.  The
norm at `x` bounds `A` at the other bonds of `p` too, through the first differences. -/
theorem hs_plaq_expMul_sub_one_le {U : Config N S.size} (hU : IsGField G U) {A : Form1 N S.size}
    {a α ρ : ℝ} (ha : S.spacing 0 ≤ a) (hα : 0 ≤ α) (hαN : √N * α ≤ 1 / 512) (hρ : ρ ≤ 1 / 512)
    {x : Site S.size} {μ ν : Fin 4}
    (hp : hs (((plaq U μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
      α * (S.spacing 0 / a) ^ 2)
    (hA : unitNorm U A a x ≤ ρ) :
    hs (((plaq (expMul (S.spacing 0 : ℂ) A U) μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ) - 1) ≤ (α + 10 * ρ) * (S.spacing 0 / a) ^ 2 := by
  have h₀ := S.spacing_pos 0
  have ha' : 0 ≤ a := h₀.le.trans ha
  have hρ₀ : 0 ≤ ρ := (unitNorm_nonneg ha').trans hA
  have hAd (σ : Fin 4) (Z : Matrix (Fin N) (Fin N) ℂ) : ‖Ad (U σ x) Z‖ ≤ 2 * ‖Z‖ := by
    rw [G.opNorm_Ad (hU σ x)]
    linarith [norm_nonneg Z]
  have hD (i : Fin 4 × Fin 4) : a ^ 2 * ‖gradU (S.spacing 0 : ℂ) U A i x‖ ≤ 2 * ρ :=
    ((sq_mul_norm_gradU_le_unitNorm ha' i).trans hA).trans (by linarith)
  have h := MovedPlaquette.moved_plaquette_cfg (Nat.one_le_iff_ne_zero.2 (NeZero.ne N)) U A μ ν x
    h₀ ha hα hρ₀ (hAd μ) (hAd ν) hp ((mul_norm_le_unitNorm ha' μ).trans hA)
    ((mul_norm_add_unit_le hU ha μ ν).trans hA) ((mul_norm_add_unit_le hU ha ν μ).trans hA)
    ((mul_norm_le_unitNorm ha' ν).trans hA) (hD (μ, ν)) (hD (ν, μ)) hαN hρ
  rw [← expMul_ofReal] at h
  refine (le_of_eq_of_le (congrArg hs (sub_add_sub_cancel _ _ _).symm) (hs_add_le _ _)).trans
    ((add_le_add (h.1.trans h.2) hp).trans_eq (by ring))

variable {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} {𝔖 : LocalisedSetting he R he' R'}
  {hG : G.LieInput}

/-- **A plaquette of a configuration over a base** (Core, `cor:moved-plaquette`, `lem:product`): let
`W = e^{ia₀𝐒}U` be a base with the constant `τ` over a gauge field `U`, and `𝔶` a form with
`N(𝔶; x) ≤ m`.  If the plaquette `p_{μν}(x)` in the domain `i` of the given sequence is at most
`t (a₀/a_i)²` for `U`, it is at most `(t + 20(τ + m))(a₀/a_i)²` for `e^{ia₀𝔶}W`. -/
theorem IsBaseRep.hs_plaq_expMul_sub_one_le {βd τ t m : ℝ} {U W : Config N S.size}
    {A y : Form1 N S.size} (h : IsBaseRep 𝔖 hG βd τ U A W) (hU : IsGField G U) (ht : 0 ≤ t)
    (htN : √N * t ≤ 1 / 512) (hτm : τ + m ≤ 1 / 1024) {i : ℕ} {x : Site S.size} {μ ν : Fin 4}
    (hx : plaqCorners x μ ν ⊆ 𝔖.Y ∩ 𝔖.D.Ω i)
    (hp : hs (((plaq U μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
      t * (S.spacing 0 / S.spacing i) ^ 2)
    (hy : unitNorm U y (𝔖.D.spacingAt x) x ≤ m) :
    hs (((plaq (expMul (S.spacing 0 : ℂ) y W) μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ) - 1) ≤ (t + 20 * (τ + m)) * (S.spacing 0 / S.spacing i) ^ 2 := by
  have h₀ := S.spacing_pos 0
  have hi : S.spacing 0 ≤ S.spacing i := S.spacing_monotone (Nat.zero_le i)
  obtain ⟨hxY, hxΩ⟩ := mem_inter.1 (hx (mem_plaqCorners_self x μ ν))
  have hle : S.spacing i ≤ 𝔖.D.spacingAt x := S.spacing_monotone
    ((𝔖.D.toDomSeq.mem_iff x _).1 (𝔖.D.mem_toDomSeq_Ω.2 hxΩ))
  have hy' := (unitNorm_mono_unit (U := U) (c := y) (x := x) (h₀.le.trans hi) hle).trans hy
  have hA' := (unitNorm_mono_unit (U := U) (c := A) (x := x) (h₀.le.trans hi) hle).trans
    (h.unitNorm_le x hxY)
  have hy₀ := unitNorm_nonneg (U := U) (c := y) (x := x) (h₀.le.trans hi)
  have hA₀ := unitNorm_nonneg (U := U) (c := A) (x := x) (h₀.le.trans hi)
  have hz := unitNorm_movedForm_le hU hi (A := y) (A' := A) (x := x) (by linarith) (by linarith)
  -- the product of the two moves is one move on the bonds of the plaquette
  have hprod : plaq (expMul (S.spacing 0 : ℂ) y W) μ ν x =
      plaq (expMul (S.spacing 0 : ℂ) (movedForm (S.spacing 0) y A) U) μ ν x := by
    obtain ⟨hx₀, hxμ, hxν, hxμν⟩ := plaqCorners_subset_iff.1
      ((hx.trans inter_subset_left).trans 𝔖.Y_subset_X)
    have hxνμ : x + unit _ ν + unit _ μ ∈ 𝔖.X := by rwa [add_right_comm]
    have small {M : Matrix (Fin N) (Fin N) ℂ} {m' : ℝ} (hM : S.spacing i * ‖M‖ ≤ m')
        (hm' : m' ≤ 1 / 32) : ‖(S.spacing 0 : ℂ) • M‖ ≤ 1 / 32 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀.le]
      exact ((mul_le_mul_of_nonneg_right hi (norm_nonneg _)).trans hM).trans hm'
    have hbond {σ : Fin 4} {z : Site S.size} (hz₀ : z ∈ 𝔖.X) (hz₁ : z + unit _ σ ∈ 𝔖.X)
        (h₁ : ‖(S.spacing 0 : ℂ) • y σ z‖ ≤ 1 / 32) (h₂ : ‖(S.spacing 0 : ℂ) • A σ z‖ ≤ 1 / 32) :
        expMul (S.spacing 0 : ℂ) y W σ z =
          expMul (S.spacing 0 : ℂ) (movedForm (S.spacing 0) y A) U σ z := by
      have hW : W σ z = _ := h.eq (σ, z) (mem_bondsIn.2 ⟨hz₀, hz₁⟩)
      rw [expMul, hW, expMul, expMul, movedForm_apply, mul_smul, mul_smul, mul_smul, smul_inv_smul₀
        (by exact_mod_cast h₀.ne'), ← (RelativeAverage.expU_mul_psi h₁ h₂).1, mul_assoc]
    have b₀ (σ : Fin 4) (h₁ : x + unit _ σ ∈ 𝔖.X) := hbond (σ := σ) hx₀ h₁
      (small ((mul_norm_le_unitNorm (h₀.le.trans hi) σ).trans hy') (by linarith))
      (small ((mul_norm_le_unitNorm (h₀.le.trans hi) σ).trans hA') (by linarith))
    have b₁ (σ κ : Fin 4) (h₁ : x + unit _ σ ∈ 𝔖.X) (h₂ : x + unit _ σ + unit _ κ ∈ 𝔖.X) :=
      hbond h₁ h₂ (small ((mul_norm_add_unit_le hU hi σ κ).trans hy') (by linarith))
        (small ((mul_norm_add_unit_le hU hi σ κ).trans hA') (by linarith))
    rw [plaq_eq, plaq_eq, b₀ μ hxμ, b₀ ν hxν, b₁ μ ν hxμ hxμν, b₁ ν μ hxν hxνμ]
  rw [hprod]
  exact (WilsonLoop.hs_plaq_expMul_sub_one_le hU hi ht htN (by linarith) hp hz).trans
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

end CoreLean.WilsonLoop
