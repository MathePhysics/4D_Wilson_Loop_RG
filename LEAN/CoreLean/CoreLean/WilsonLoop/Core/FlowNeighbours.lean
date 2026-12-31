module

public import CoreLean.WilsonLoop.Core.ChainFieldDecay
public import CoreLean.WilsonLoop.Core.ChainFirstSetting
public import CoreLean.WilsonLoop.Core.CollarFlow
public import CoreLean.WilsonLoop.Core.ProductForm

/-!
# The field of a link next to its domain

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `sec:chain-estimates`: `lem:collar-flow` bounds its
field `𝔶` at the sites of the domain `Y'`, and `𝔶 = 𝒜` on the bonds which are not bonds of `Y'`.  At a
site next to `Y'` which lies in the layer `0` of the given sequence these two facts bound `𝔶` in the
norms of the setting: a component at the site is a component of `𝒜`, and a component at a neighbour is
one of `𝒜` or belongs to a site of `Y'`.  The next link of a chain reads `𝔶` at such sites when the
domain of the first link is the part of a union of cubes in the support of a label.

## Main statements

* `LocalisedSetting.exp_mul_unitNormOn_le`, `LocalisedSetting.exp_mul_bondDecay_le`: the weighted
  suprema grow at most by the factor `e^{δ d(x, y)}` from one site to another.
* `LocalisedSetting.IsCollarFlow.unitNorm_le_boundFactor_mul`: the bound of `𝔶` next to `Y'`.

## References

* Core, `lem:collar-flow`, `eq:flow`, `eq:unit-norms`, `eq:weighted-length`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticeKappa

variable {N : ℕ}

/-- The factor of the bound of the field of a link at the sites of its domain and next to it, for the
constant `C_fl` of `lem:collar-flow` (Core) and the block size `L`. -/
def FlowNumbers.boundFactor (ν : FlowNumbers) (L : ℕ) (Cfl : ℝ) : ℝ :=
  8 * Real.exp (8 * L * ν.rate) * (1 + Cfl)

/-- The factor is not smaller than the factor `2C_fl` of `eq:flow`. -/
theorem FlowNumbers.two_mul_le_boundFactor {ν : FlowNumbers} {L : ℕ} {Cfl : ℝ} (hδ : 0 ≤ ν.rate)
    (hCfl : 0 ≤ Cfl) : 2 * Cfl ≤ ν.boundFactor L Cfl := by
  have h : (1 : ℝ) ≤ Real.exp (8 * L * ν.rate) := Real.one_le_exp (by positivity)
  calc 2 * Cfl ≤ 8 * 1 * (1 + Cfl) := by linarith
    _ ≤ _ := by unfold FlowNumbers.boundFactor; gcongr

theorem FlowNumbers.boundFactor_nonneg {ν : FlowNumbers} {L : ℕ} {Cfl : ℝ} (hCfl : 0 ≤ Cfl) :
    0 ≤ ν.boundFactor L Cfl := by
  unfold FlowNumbers.boundFactor; positivity

namespace LocalisedSetting

section Growth

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R']
  {𝔖 : LocalisedSetting he R he' R'} {δ : ℝ}

/-- The triangle inequality for the weights `e^{-δ d'(x, y)}` of `eq:unit-norms`. -/
theorem exp_mul_exp_siteDist_le (hδ : 0 ≤ δ) (x y z : Site S.size) :
    Real.exp (-δ * 𝔖.D'.siteDist x y) * Real.exp (-δ * 𝔖.D'.siteDist y z) ≤
      Real.exp (-δ * 𝔖.D'.siteDist x z) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left (𝔖.D'.siteDist_triangle x y z) hδ
  linarith

/-- A weighted supremum `sup_{z ∈ T} e^{-δ d'(·, z)} N(c; z)` grows at most by the factor
`e^{δ d'(x, y)}` from one site to another. -/
theorem exp_mul_unitNormOn_le (hδ : 0 ≤ δ) {T : Finset (Site S.size)} {U : Config N S.size}
    {c : Form1 N S.size} (x y : Site S.size) :
    Real.exp (-δ * 𝔖.D'.siteDist x y) * 𝔖.unitNormOn T δ U c y ≤ 𝔖.unitNormOn T δ U c x := by
  have h := (unitNormOn_le_iff (𝔖 := 𝔖) (T := T) (δ := δ) (U := U) (c := c) (x := x)
    unitNormOn_nonneg).1 le_rfl
  rw [← le_div_iff₀' (Real.exp_pos _)]
  refine (unitNormOn_le_iff (div_nonneg unitNormOn_nonneg (Real.exp_nonneg _))).2 fun z hz ↦ ?_
  rw [le_div_iff₀' (Real.exp_pos _), ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (exp_mul_exp_siteDist_le hδ x y z)
    (unitNorm_nonneg (𝔖.D.spacingAt_pos z).le)).trans (h z hz)

/-- `sup_{c ∈ T} e^{-δ d'(·, c_-)}` grows at most by the factor `e^{δ d'(x, y)}`. -/
theorem exp_mul_bondDecay_le (hδ : 0 ≤ δ) {n : ℕ} {hn : n ≤ S.k}
    {T : Finset (Fin 4 × Site (S.cellNum n))} (x y : Site S.size) :
    Real.exp (-δ * 𝔖.D'.siteDist x y) * 𝔖.bondDecay δ hn T y ≤ 𝔖.bondDecay δ hn T x := by
  rw [← le_div_iff₀' (Real.exp_pos _)]
  refine Real.sSup_le ?_ (div_nonneg bondDecay_nonneg (Real.exp_nonneg _))
  rintro _ ⟨b, hb, rfl⟩
  rw [le_div_iff₀' (Real.exp_pos _)]
  exact (exp_mul_exp_siteDist_le hδ x y _).trans (exp_le_bondDecay hb)

end Growth

variable [NeZero N] {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {G : GaugeGroup N} [CompactSpace G.carrier]
  {hG : G.LieInput} {ν : FlowNumbers} {Cfl cg : ℝ} {Cβ : ℝ → ℝ} {U : SupportField G 𝔖.X}
  {Z : MinimiserCentre G S} {t τ₀ : ℝ} {I : FlowArgument N S} {y : Form1 N S.size}
  {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {x x₀ : Site S.size}

/-- **The field of `lem:collar-flow` at a site outside the domain**, in the unit `a₀`: at most three
times a bound of `𝒜` at the site and of the field itself at the neighbours in the domain. -/
theorem IsCollarFlow.unitNorm_le_three_mul
    (h : 𝔖.IsCollarFlow hG ν Cfl cg Cβ U Z t τ₀ I y g) (hX : ∀ z, dinf z x ≤ 2 → z ∈ 𝔖.X)
    (hx : x ∉ 𝔖.Y) {m : ℝ}
    (hA : unitNorm (U.extend 1).toConfig I.move (S.spacing 0) x ≤ m)
    (hy : ∀ μ, x + unit _ μ ∈ 𝔖.Y →
      unitNorm (U.extend 1).toConfig y (𝔖.D.spacingAt (x + unit _ μ)) (x + unit _ μ) ≤ m) :
    unitNorm (U.extend 1).toConfig y (S.spacing 0) x ≤ 3 * m := by
  have ha : 0 < S.spacing 0 := S.spacing_pos 0
  have hU : IsGField G (U.extend 1).toConfig := (U.extend 1).isGField_toConfig
  have hm : 0 ≤ m := (unitNorm_nonneg ha.le).trans hA
  have hx₁ (μ : Fin 4) : dinf (x + unit _ μ) x ≤ 1 := dinf_add_unit x μ
  have hx₂ (μ ρ : Fin 4) : dinf (x + unit _ μ + unit _ ρ) x ≤ 2 :=
    (dinf_triangle _ (x + unit _ μ) x).trans (Nat.add_le_add (dinf_add_unit _ ρ) (hx₁ μ))
  -- the components at the site are those of the move
  have h₀ (ρ : Fin 4) : S.spacing 0 * ‖y ρ x‖ ≤ m := by
    have hb : (ρ, x) ∈ bondsIn 𝔖.X := mem_bondsIn.2 ⟨hX x ((dinf_self x).trans_le (Nat.zero_le 2)),
      hX (x + unit _ ρ) ((hx₁ ρ).trans one_le_two)⟩
    rw [h.form_eq (ρ, x) hb fun hbY ↦ absurd (mem_bondsIn.1 hbY).1 hx]
    exact (mul_norm_le_unitNorm ha.le ρ).trans hA
  -- the components at a neighbour
  have h₁ (μ ρ : Fin 4) : S.spacing 0 * ‖y ρ (x + unit _ μ)‖ ≤ m := by
    by_cases hbY : (ρ, x + unit _ μ) ∈ bondsIn 𝔖.Y
    · have hμ : x + unit _ μ ∈ 𝔖.Y := (mem_bondsIn.1 hbY).1
      exact ((mul_le_mul_of_nonneg_right (S.spacing_monotone (Nat.zero_le _))
        (norm_nonneg _)).trans (mul_norm_le_unitNorm (𝔖.D.spacingAt_pos _).le ρ)).trans (hy μ hμ)
    · have hb : (ρ, x + unit _ μ) ∈ bondsIn 𝔖.X :=
        mem_bondsIn.2 ⟨hX _ ((hx₁ μ).trans one_le_two), hX _ (hx₂ μ ρ)⟩
      rw [h.form_eq (ρ, x + unit _ μ) hb fun h ↦ absurd h hbY]
      exact (mul_norm_add_unit_le hU le_rfl μ ρ).trans hA
  refine (unitNorm_le_add ha.le hm (by positivity : 0 ≤ 2 * m) h₀ fun i ↦ ?_).trans_eq (by ring)
  have h₂ := norm_sub_le (Ad ((U.extend 1).toConfig i.1 x) (y i.2 (x + unit _ i.1))) (y i.2 x)
  rw [G.opNorm_Ad (hU i.1 x), norm_Ad_sub_eq] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ ha.le
  rw [← mul_assoc, ← sq, mul_add] at h₃
  linarith [h₀ i.2, h₁ i.1 i.2]

/-- **The bound of the field of `lem:collar-flow` next to its domain**: at a site `x ∉ Y'` of the
layer `0` with `|x - x₀| ≤ 1` for a site `x₀` of `Y'`, for a function `q` which grows at most by the
factor `e^{δ_⋆ d'}`, with `n_𝒜 ≤ 2q` and the bound `2C_fl q` of the field on `Y'`. -/
theorem IsCollarFlow.unitNorm_le_boundFactor_mul
    (h : 𝔖.IsCollarFlow hG ν Cfl cg Cβ U Z t τ₀ I y g) (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl)
    (hR : (1 + 1) * S.L ≤ R' * S.L ^ e') {q : Site S.size → ℝ} (hq₀ : ∀ z, 0 ≤ q z)
    (hq : ∀ z w, Real.exp (-ν.rate * 𝔖.D'.siteDist z w) * q w ≤ q z)
    (hA : ∀ z ∈ 𝔖.Y, 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig I.move z ≤ 2 * q z)
    (hy : ∀ z ∈ 𝔖.Y, unitNorm (U.extend 1).toConfig y (𝔖.D.spacingAt z) z ≤ 2 * Cfl * q z)
    (hx₀ : x₀ ∈ 𝔖.Y) (hd : dinf x x₀ ≤ 1) (hx : x ∉ 𝔖.Y) (hsc : 𝔖.D.toDomSeq.sc x = 0)
    (hX : ∀ z, dinf z x₀ ≤ 3 → z ∈ 𝔖.X) :
    unitNorm (U.extend 1).toConfig y (𝔖.D.spacingAt x) x ≤ ν.boundFactor S.L Cfl * q x := by
  set F : ℝ := Real.exp (4 * S.L * ν.rate) with hF
  have hF₁ : 1 ≤ F := Real.one_le_exp (by positivity)
  have hFsq : Real.exp (8 * S.L * ν.rate) = F * F := by rw [hF, ← Real.exp_add]; ring_nf
  -- the growth from a site to one within the distance one
  have hgrow : ∀ z w : Site S.size, dinf z w ≤ 1 → ∀ {p p' : ℝ}, 0 ≤ p →
      Real.exp (-ν.rate * 𝔖.D'.siteDist z w) * p ≤ p' → p ≤ F * p' := fun z w hzw p p' hp hpp ↦ by
    have h₁ : 𝔖.D'.siteDist z w ≤ 4 * (1 : ℕ) * S.L := 𝔖.D'.siteDist_le_of_dinf_le (c := 1) hR
      (hzw.trans ((Nat.one_le_pow _ _ S.L_pos).trans_eq (one_mul _).symm))
    rw [Nat.cast_one, mul_one] at h₁
    have h₂ : F⁻¹ ≤ Real.exp (-ν.rate * 𝔖.D'.siteDist z w) := by
      rw [hF, ← Real.exp_neg]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left h₁ hδ
      linarith
    exact (inv_mul_le_iff₀ (by positivity)).1 ((mul_le_mul_of_nonneg_right h₂ hp).trans hpp)
  have hspx : 𝔖.D.spacingAt x = S.spacing 0 := congrArg S.spacing hsc
  have hd' : dinf x₀ x ≤ 1 := (dinf_comm x₀ x).trans_le hd
  have hqx : q x₀ ≤ F * q x := hgrow x x₀ hd (hq₀ x₀) (hq x x₀)
  have hxp : x ∈ 𝔖.plusSites :=
    mem_inter.2 ⟨hX x (hd.trans (by norm_num)), mem_siteNbhd.2 ⟨x₀, hx₀, hd⟩⟩
  -- the move at the site
  have hA' : unitNorm (U.extend 1).toConfig I.move (S.spacing 0) x ≤ 2 * F * F * q x := by
    have h₁ := (LocalisedSetting.weightedUnitNorm_le_iff (by have := hq₀ x₀; positivity)).1
      (hA x₀ hx₀) x hxp
    rw [hspx] at h₁
    refine (hgrow x₀ x hd' (unitNorm_nonneg (S.spacing_pos 0).le) h₁).trans ?_
    calc F * (2 * q x₀) ≤ F * (2 * (F * q x)) := by gcongr
      _ = _ := by ring
  have hqx₀ := hq₀ x
  have hle₁ : 2 * F * F * q x ≤ 2 * (1 + Cfl) * (F * F) * q x := by
    have : 0 ≤ Cfl * (F * F) * q x := by positivity
    linarith
  have hle₂ : 2 * Cfl * (F * q x) ≤ 2 * (1 + Cfl) * (F * F) * q x := by
    have h₁ : F * q x ≤ F * F * q x := by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hF₁
    have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2 * Cfl)
    have : 0 ≤ F * F * q x := by positivity
    linarith
  rw [hspx]
  refine (h.unitNorm_le_three_mul (m := 2 * (1 + Cfl) * (F * F) * q x)
    (fun z hz ↦ hX z ((dinf_triangle z x x₀).trans (Nat.add_le_add hz hd))) hx
    (hA'.trans hle₁) fun μ hμ ↦ ?_).trans ?_
  · have hμ' : dinf x (x + unit _ μ) ≤ 1 := (dinf_comm _ _).trans_le (dinf_add_unit x μ)
    exact ((hy _ hμ).trans (mul_le_mul_of_nonneg_left (hgrow x _ hμ' (hq₀ _) (hq x _))
      (by positivity))).trans hle₂
  · rw [FlowNumbers.boundFactor, hFsq]
    have : 0 ≤ (1 + Cfl) * (F * F) * q x := by positivity
    linarith

end LocalisedSetting

end CoreLean.WilsonLoop
