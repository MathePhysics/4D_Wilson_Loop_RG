module

public import CoreLean.WilsonLoop.Core.ChainFieldDecay
public import CoreLean.WilsonLoop.Core.FlowNeighbours
public import CoreLean.WilsonLoop.Core.OuterRowRadii
public import CoreLean.WilsonLoop.Core.ProductFormDifference

/-!
# The conditions of a base for the form of a product

Core, `lem:collar-flow`, "The continuity argument": the field `𝔶` of the flow changes by many small
factors `e^{ia₀X}`.  Each of them changes the first and the third condition of `eq:base` by a
multiple of the bounds of `X`.  The third condition at a site `x` needs the norms at all sites
within the spacing of `x`; they follow from those at the sites of `Y'` and from the form which `𝔶`
is on the bonds outside `Y'`.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.unitNorm_spacing_near_le`: the norm in the unit of the
  spacing at the sites near a site of `Y'`.
* `CoreLean.WilsonLoop.LocalisedSetting.isFormBoundAt_movedForm_sub`: the conditions for the
  difference of the form of a product and its second factor.

## References

* Core `lem:collar-flow`, `eq:base`, `eq:unit-norms`, `lem:product`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open Finset Blocks LatticeKappa LatticePaths Transports

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT}
  {he' : e' ≤ S.mT} {R R' : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The factor in the bounds near a site, for the rate `δ` of the weights and the block size. -/
def nearFactor (L : ℕ) (δ : ℝ) : ℝ := 3 * ((L : ℝ) ^ 2 * (Real.exp (4 * L * δ) * Real.exp (4 * L * δ)))

theorem nearFactor_nonneg (L : ℕ) (δ : ℝ) : 0 ≤ nearFactor L δ := by
  unfold nearFactor; positivity

/-- **The norm of a form near a site, in the unit of the spacing** (Core, `lem:collar-flow`, the
bounds at the sites `x'` with `|x' - x|₁ ≤ b(x)`): let `q` grow at most by the factor `e^{δd'}`, let
`N(y; z) ≤ q(z)` at the sites of `Y'`, and on the bonds which are not bonds of `Y'` let `y` be a form
`A` with `n_A ≤ q`.  Then in the unit `b(x)` the norm of `y` is at most a multiple of `(b/a)q(x)` at
the sites `p` with `|p - x|₁ ≤ b(x)`. -/
theorem unitNorm_spacing_near_le [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {δ : ℝ}
    (hδ : 0 ≤ δ) (hRM : S.L ≤ R * S.L ^ e) (hRM' : (1 + 1) * S.L ≤ R' * S.L ^ e')
    (hX : ∀ x ∈ 𝔖.Y, ∀ z, dinf z x ≤ 3 → z ∈ 𝔖.X)
    (hsc : ∀ x ∈ 𝔖.Y, ∀ p, d1 x p ≤ S.L ^ 𝔖.D'.toDomSeq.sc x → p ∉ 𝔖.Y → 𝔖.D'.toDomSeq.sc x = 0)
    {U : Config N S.size} (hU : IsGField G U) {y A : Form1 N S.size}
    (hyA : ∀ b ∈ bondsIn 𝔖.X, b ∉ bondsIn 𝔖.Y → y b.1 b.2 = A b.1 b.2) {q : Site S.size → ℝ}
    (hq₀ : ∀ z, 0 ≤ q z) (hq : ∀ z w, Real.exp (-δ * 𝔖.D'.siteDist z w) * q w ≤ q z)
    (hA : ∀ z ∈ 𝔖.Y, 𝔖.weightedUnitNorm δ U A z ≤ q z)
    (hy : ∀ z ∈ 𝔖.Y, unitNorm U y (𝔖.D.spacingAt z) z ≤ q z)
    {x p : Site S.size} (hx : x ∈ 𝔖.Y) (hp : d1 x p ≤ S.L ^ 𝔖.D'.toDomSeq.sc x) :
    unitNorm U y (𝔖.D'.spacingAt x) p ≤
      nearFactor S.L δ * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) * q x := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = Real.exp (4 * S.L * δ) := ⟨_, rfl⟩
  have hF₁ : 1 ≤ F := by rw [hF]; exact Real.one_le_exp (by positivity)
  have hF₀ : 0 < F := zero_lt_one.trans_le hF₁
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hb : 0 < 𝔖.D'.spacingAt x := 𝔖.D'.spacingAt_pos x
  have ha : 0 < 𝔖.D.spacingAt x := 𝔖.D.spacingAt_pos x
  have hba : 𝔖.D'.spacingAt x ≤ 𝔖.D.spacingAt x := 𝔖.spacingAt_le x
  have hqx := hq₀ x
  -- the growth of the weights between two sites within the spacing
  have hexp {z w : Site S.size} (hzw : dinf z w ≤ S.L ^ 𝔖.D'.toDomSeq.sc z) {r s : ℝ} (hr : 0 ≤ r)
      (h : Real.exp (-δ * 𝔖.D'.siteDist z w) * r ≤ s) : r ≤ F * s := by
    have h₁ : 𝔖.D'.siteDist z w ≤ 4 * (1 : ℕ) * S.L :=
      𝔖.D'.siteDist_le_of_dinf_le (c := 1) hRM' (by rwa [one_mul])
    rw [Nat.cast_one, mul_one] at h₁
    have h₂ : F⁻¹ ≤ Real.exp (-δ * 𝔖.D'.siteDist z w) := by
      rw [hF, ← Real.exp_neg]
      refine Real.exp_le_exp.2 ?_
      have h₃ := mul_le_mul_of_nonneg_left h₁ hδ
      linarith only [h₃]
    exact (inv_mul_le_iff₀ hF₀).1 ((mul_le_mul_of_nonneg_right h₂ hr).trans h)
  have hone (z : Site S.size) (D₁ : ℕ) : 1 ≤ S.L ^ D₁ := Nat.one_le_pow D₁ S.L S.L_pos
  have hxp : dinf x p ≤ S.L ^ 𝔖.D'.toDomSeq.sc x := (dinf_le_d1 x p).trans hp
  have hpx : dinf p x ≤ S.L ^ 𝔖.D.toDomSeq.sc x :=
    (dinf_comm p x).trans_le (hxp.trans (Nat.pow_le_pow_right S.L_pos (𝔖.sc_le x)))
  have hax : 𝔖.D.spacingAt x ≤ S.L * 𝔖.D.spacingAt p := 𝔖.D.spacingAt_le_mul_spacingAt hRM hpx
  have hap : 0 < 𝔖.D.spacingAt p := 𝔖.D.spacingAt_pos p
  by_cases hpY : p ∈ 𝔖.Y
  · -- a site of `Y'`
    have h₁ : q p ≤ F * q x := hexp hxp (hq₀ p) (hq x p)
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = S.L * 𝔖.D.spacingAt p := ⟨_, rfl⟩
    have hc₀ : 0 < c := by rw [hc]; positivity
    have hbc : 𝔖.D'.spacingAt x ≤ c := by rw [hc]; exact hba.trans hax
    have h₂ : unitNorm U y (𝔖.D'.spacingAt x) p ≤ 𝔖.D'.spacingAt x / c * unitNorm U y c p := by
      have h := unitNorm_mul_unit_le (U := U) (c := y) (x := p) (a := c)
        (t := 𝔖.D'.spacingAt x / c) (div_nonneg hb.le hc₀.le) ((div_le_one hc₀).2 hbc)
      rwa [div_mul_cancel₀ _ hc₀.ne'] at h
    have h₃ : unitNorm U y c p ≤ (S.L : ℝ) ^ 2 * unitNorm U y (𝔖.D.spacingAt p) p := by
      rw [hc, unitNorm, unitNorm, mul_add, mul_pow]
      refine add_le_add ?_ (le_of_eq (by ring))
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_self_pow₀ hL₁ two_ne_zero) hap.le) (norm_nonneg _)
    have h₄ : 𝔖.D'.spacingAt x / c ≤ 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x :=
      div_le_div_of_nonneg_left hb.le ha (by rw [hc]; exact hax)
    have h₅ : 0 ≤ 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x := div_nonneg hb.le ha.le
    calc unitNorm U y (𝔖.D'.spacingAt x) p
        ≤ 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x * ((S.L : ℝ) ^ 2 * (F * q x)) := by
          refine h₂.trans (mul_le_mul h₄ (h₃.trans (mul_le_mul_of_nonneg_left
            ((hy p hpY).trans h₁) (by positivity))) (unitNorm_nonneg hc₀.le) h₅)
      _ ≤ 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x * (3 * ((S.L : ℝ) ^ 2 * (F * F)) * q x) := by
          refine mul_le_mul_of_nonneg_left ?_ h₅
          have h₆ : F * q x ≤ 3 * (F * F) * q x := by
            have h₇ : F * 1 ≤ F * F := mul_le_mul_of_nonneg_left hF₁ hF₀.le
            have h₈ : 0 ≤ F * F := by positivity
            exact mul_le_mul_of_nonneg_right (by linarith only [h₇, h₈]) hqx
          have h₉ := mul_le_mul_of_nonneg_left h₆ (by positivity : 0 ≤ (S.L : ℝ) ^ 2)
          linarith only [h₉]
      _ = nearFactor S.L δ * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) * q x := by
          rw [nearFactor, ← hF]; ring
  -- a site next to `Y'`, where the spacing is `a₀`
  have hsc₀ : 𝔖.D'.toDomSeq.sc x = 0 := hsc x hx p hp hpY
  have hbx : 𝔖.D'.spacingAt x = S.spacing 0 := congrArg S.spacing hsc₀
  have hs₀ : 0 < S.spacing 0 := S.spacing_pos 0
  have hpx₁ : dinf p x ≤ 1 := by
    rw [dinf_comm]; exact hxp.trans_eq (by rw [hsc₀, pow_zero])
  have hpX : p ∈ 𝔖.X := hX x hx p (hpx₁.trans (by norm_num))
  have hpplus : p ∈ 𝔖.plusSites :=
    mem_plusSites.2 ⟨hpX, (infDinf_le hx).trans (by exact_mod_cast hpx₁)⟩
  have hp₁ (μ : Fin 4) : dinf (p + unit _ μ) x ≤ 2 :=
    (dinf_triangle _ p x).trans (Nat.add_le_add (dinf_add_unit p μ) hpx₁)
  have hp₂ (μ κ : Fin 4) : dinf (p + unit _ μ + unit _ κ) x ≤ 3 :=
    (dinf_triangle _ (p + unit _ μ) x).trans (Nat.add_le_add (dinf_add_unit _ κ) (hp₁ μ))
  have hAp : unitNorm U A (𝔖.D.spacingAt p) p ≤ F * q x := by
    refine hexp hxp (unitNorm_nonneg hap.le) ?_
    exact (le_weightedUnitNorm (𝔖 := 𝔖) (δ := δ) (U := U) (c := A) (x := x) hpplus).trans (hA x hx)
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = S.spacing 0 / 𝔖.D.spacingAt x * ((S.L : ℝ) ^ 2 * (F * F) * q x) :=
    ⟨_, rfl⟩
  have hr₀ : 0 ≤ S.spacing 0 / 𝔖.D.spacingAt x := div_nonneg hs₀.le ha.le
  have hm₀ : 0 ≤ m := by rw [hm]; positivity
  -- a value with a bound in the unit of a site at which the unit is not much smaller
  have hval {M : Mat} {c r : ℝ} (hc : 0 < c) (hxc : 𝔖.D.spacingAt x ≤ (S.L : ℝ) ^ 2 * c)
      (hM : c * ‖M‖ ≤ r) (hr : r ≤ F * F * q x) : S.spacing 0 * ‖M‖ ≤ m := by
    have h₁ : 𝔖.D.spacingAt x * ‖M‖ ≤ (S.L : ℝ) ^ 2 * (F * F * q x) := by
      refine (mul_le_mul_of_nonneg_right hxc (norm_nonneg M)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hM.trans hr) (by positivity)
    rw [hm]
    have h₂ : S.spacing 0 * ‖M‖ = S.spacing 0 / 𝔖.D.spacingAt x * (𝔖.D.spacingAt x * ‖M‖) := by
      have := ha.ne'
      field_simp
    rw [h₂, mul_assoc]
    exact mul_le_mul_of_nonneg_left h₁ hr₀
  have hFF : F * q x ≤ F * F * q x := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hF₁
  have haxp : 𝔖.D.spacingAt x ≤ (S.L : ℝ) ^ 2 * 𝔖.D.spacingAt p :=
    hax.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hL₁ two_ne_zero) hap.le)
  have hv₀ (κ : Fin 4) : S.spacing 0 * ‖y κ p‖ ≤ m := by
    have hbX : (κ, p) ∈ bondsIn 𝔖.X :=
      mem_bondsIn.2 ⟨hpX, hX x hx (p + unit _ κ) ((hp₁ κ).trans (by norm_num))⟩
    have h : y κ p = A κ p := hyA (κ, p) hbX fun h ↦ hpY (mem_bondsIn.1 h).1
    rw [h]
    exact hval hap haxp ((mul_norm_le_unitNorm hap.le κ).trans hAp) hFF
  have hv₁ (μ κ : Fin 4) : S.spacing 0 * ‖y κ (p + unit _ μ)‖ ≤ m := by
    by_cases hbY : (κ, p + unit _ μ) ∈ bondsIn 𝔖.Y
    · have hz : p + unit _ μ ∈ 𝔖.Y := (mem_bondsIn.1 hbY).1
      have hpz : dinf p (p + unit _ μ) ≤ S.L ^ 𝔖.D'.toDomSeq.sc p :=
        (dinf_comm _ _).trans_le ((dinf_add_unit p μ).trans (hone p _))
      have haz : 𝔖.D.spacingAt p ≤ S.L * 𝔖.D.spacingAt (p + unit _ μ) :=
        𝔖.D.spacingAt_le_mul_spacingAt hRM ((dinf_add_unit p μ).trans (hone p _))
      have h₁ : q (p + unit _ μ) ≤ F * (F * q x) :=
        (hexp hpz (hq₀ _) (hq p _)).trans
          (mul_le_mul_of_nonneg_left (hexp hxp (hq₀ p) (hq x p)) hF₀.le)
      refine hval (𝔖.D.spacingAt_pos (p + unit _ μ)) ?_
        ((mul_norm_le_unitNorm (𝔖.D.spacingAt_pos _).le κ).trans (hy _ hz)) (h₁.trans_eq (by ring))
      refine hax.trans ((mul_le_mul_of_nonneg_left haz hL₀.le).trans_eq (by ring))
    · have hbX : (κ, p + unit _ μ) ∈ bondsIn 𝔖.X :=
        mem_bondsIn.2 ⟨hX x hx _ ((hp₁ μ).trans (by norm_num)), hX x hx _ (hp₂ μ κ)⟩
      have h : y κ (p + unit _ μ) = A κ (p + unit _ μ) := hyA (κ, p + unit _ μ) hbX hbY
      rw [h]
      exact hval hap haxp ((mul_norm_add_unit_le hU (S.spacing_monotone (Nat.zero_le _)) μ κ).trans
        hAp) hFF
  have h₁ : unitNorm U y (S.spacing 0) p ≤ m + 2 * m := by
    refine unitNorm_le_add hs₀.le hm₀ (by positivity) hv₀ fun i ↦ ?_
    have h₂ := norm_sub_le (Ad (U i.1 p) (y i.2 (p + unit _ i.1))) (y i.2 p)
    rw [G.opNorm_Ad (hU i.1 p), norm_Ad_sub_eq] at h₂
    have h₃ := mul_le_mul_of_nonneg_left h₂ hs₀.le
    rw [← mul_assoc, ← sq, mul_add] at h₃
    have h₄ := hv₀ i.2
    have h₅ := hv₁ i.1 i.2
    linarith only [h₃, h₄, h₅]
  rw [hbx]
  refine h₁.trans_eq ?_
  rw [hm, nearFactor, ← hF]
  ring

omit [NeZero N] in
/-- **The conditions of a base for the change by a small factor** (Core, `lem:collar-flow`, "up to
commutators"): let `𝔷` be the form of the product `e^{ia₀X}e^{ia₀Y}`.  If `X` satisfies the first and
the third condition of `eq:base` at `x` with the constant `q`, and `Y` with the constant `1/128`, and
in the unit of the spacing the two forms are at most `(b/a)q` and `1/128` at the sites within `b(x)`
of `x`, then `𝔷 - Y` satisfies the conditions with the constant `11000q`. -/
theorem isFormBoundAt_movedForm_sub [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {βd : ℝ}
    (hβ₁ : βd < 1) {U : Config N S.size} (hU : IsGField G U) {X Y : Form1 N S.size}
    {q : ℝ} (hq₀ : 0 ≤ q) (hq : q ≤ 1 / 128) {x : Site S.size}
    (hX : 𝔖.IsFormBoundAt βd U X x x q) (hY : 𝔖.IsFormBoundAt βd U Y x x (1 / 128))
    (hXp : ∀ p, d1 x p ≤ S.L ^ 𝔖.D'.toDomSeq.sc x →
      unitNorm U X (𝔖.D'.spacingAt x) p ≤ 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x * q)
    (hYp : ∀ p, d1 x p ≤ S.L ^ 𝔖.D'.toDomSeq.sc x →
      unitNorm U Y (𝔖.D'.spacingAt x) p ≤ 1 / 128) :
    𝔖.IsFormBoundAt βd U (movedForm (S.spacing 0) X Y - Y) x x (11000 * q) := by
  have hb : 0 < 𝔖.D'.spacingAt x := 𝔖.D'.spacingAt_pos x
  have ha : 0 < 𝔖.D.spacingAt x := 𝔖.D.spacingAt_pos x
  have hba : 𝔖.D'.spacingAt x ≤ 𝔖.D.spacingAt x := 𝔖.spacingAt_le x
  have hs₀ : 0 < S.spacing 0 := S.spacing_pos 0
  refine ⟨(unitNorm_movedForm_sub_right_le hU (S.spacing_monotone (Nat.zero_le _)) hq hX.1
    hY.1).trans (mul_le_mul_of_nonneg_right (by norm_num) hq₀), fun z hz γ hγ hd ↦ ?_⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x := ⟨_, rfl⟩
  have hρ₀ : 0 < ρ := by rw [hρ]; positivity
  have hρ₁ : ρ ≤ 1 := by rw [hρ]; exact (div_le_one ha).2 hba
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ,
    ω = ((d1 x z : ℝ) / (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc x) ^ ((1 + βd) / 2) := ⟨_, rfl⟩
  have hLp : (0 : ℝ) < (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc x := pow_pos (by exact_mod_cast S.L_pos) _
  have hd₀ : (0 : ℝ) ≤ (d1 x z : ℝ) / (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc x := by positivity
  have hd₁ : (d1 x z : ℝ) / (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc x ≤ 1 :=
    (div_le_one hLp).2 (by exact_mod_cast hd)
  have hω₀ : 0 ≤ ω := by rw [hω]; exact Real.rpow_nonneg hd₀ _
  have hsq (c : ℝ) : 𝔖.D'.spacingAt x ^ 2 * c =
      ρ * (𝔖.D.spacingAt x * 𝔖.D'.spacingAt x * c) := by
    rw [hρ]
    have := ha.ne'
    field_simp
  have hdω : S.spacing 0 * d1 x z / 𝔖.D'.spacingAt x ≤ ω := by
    have h : S.spacing 0 * d1 x z / 𝔖.D'.spacingAt x =
        (d1 x z : ℝ) / (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc x := by
      rw [DomainSeq.spacingAt, S.spacing_eq_pow_mul (𝔖.D'.toDomSeq.sc x)]
      have := hs₀.ne'
      field_simp
    rw [h, hω]
    exact Real.self_le_rpow_of_le_one hd₀ hd₁ (by linarith only [hβ₁])
  have hXi := hX.2 z hz γ hγ hd
  have hYi := hY.2 z hz γ hγ hd
  rw [← hω] at hXi hYi ⊢
  have h := sq_mul_gradIncrement_movedForm_sub_right_le (X := X) (Y := Y) (q := ρ * q)
    (a := 𝔖.D'.spacingAt x) (ω := ω) hU (S.spacing_monotone (Nat.zero_le _)) hγ (by positivity)
    ((mul_le_of_le_one_left hq₀ hρ₁).trans hq) (fun p hp ↦ by rw [hρ]; exact hXp p (hp.trans hd))
    (fun p hp ↦ hYp p (hp.trans hd)) hdω
    (by rw [hsq]; exact (mul_le_mul_of_nonneg_left hXi hρ₀.le).trans_eq (mul_assoc ρ q ω).symm)
    (by
      rw [hsq]
      refine (mul_le_mul_of_nonneg_left hYi hρ₀.le).trans ?_
      have h₁ : ρ * (1 / 128 * ω) ≤ 1 * (1 / 128 * ω) :=
        mul_le_mul_of_nonneg_right hρ₁ (by positivity)
      linarith only [h₁, hω₀])
  rw [hsq] at h
  have h₂ : 11000 * (ρ * q * ω) = ρ * (11000 * q * ω) := by ring
  rw [h₂] at h
  exact le_of_mul_le_mul_left h hρ₀

end CoreLean.WilsonLoop.LocalisedSetting
