module

public import CoreLean.WilsonLoop.Core.FormBoundsNear
public import CoreLean.WilsonLoop.Core.FlowNeighbours
public import CoreLean.WilsonLoop.Core.TwoMovesCurl

/-!
# The product of a form of the flow with a second form

A form of the flow is bounded by a multiple of `n̄ = n_𝒜 + e_E`, and off the bonds of `Y'` it is a
multiple of `𝒜`.  For the form `𝔷` of the product with the exponential of a second small form `Y`, the
difference `𝔷 - Y` satisfies the conditions of `eq:base` with a constant times `n̄` (Core,
`lem:collar-flow`, `lem:link-product`).  This is used for a step of the flow, where `Y = 𝔶_s`, and for the
form of `W_s` over the reference field, where `Y = 𝐒₀`.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exp_mul_sourceNorm_le`: the growth of `n̄`.
* `CoreLean.WilsonLoop.LocalisedSetting.unitNorm_near_le_of_values`.
* `CoreLean.WilsonLoop.LocalisedSetting.isFormBoundAt_movedForm_flow`.
* `CoreLean.WilsonLoop.LocalisedSetting.exists_isFormBoundAt_of_values`.

## References

* Core `lem:collar-flow`, `eq:weighted-sum`, `lem:link-product`, `eq:base`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open Finset Blocks Lattices LatticeKappa LatticePaths SmallFieldBlocks Transports

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT}
  {he' : e' ≤ S.mT} {R R' : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- The sum of two forms satisfies the conditions with the sum of the constants. -/
theorem IsFormBoundAt.add [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {βd : ℝ}
    {U : Config N S.size} {c c' : Form1 N S.size} {x x' : Site S.size} {τ τ' : ℝ}
    (h : 𝔖.IsFormBoundAt βd U c x x' τ) (h' : 𝔖.IsFormBoundAt βd U c' x x' τ') :
    𝔖.IsFormBoundAt βd U (c + c') x x' (τ + τ') := by
  have ha : 0 < 𝔖.D.spacingAt x := 𝔖.D.spacingAt_pos x
  have hb : 0 < 𝔖.D'.spacingAt x := 𝔖.D'.spacingAt_pos x
  have e : c + c' = c - -c' := (sub_neg_eq_add c c').symm
  refine ⟨?_, fun z hz γ hγ hd ↦ ?_⟩
  · have h₁ := unitNorm_sub_le (U := U) (c := c) (c' := -c') (x := x') ha.le
    rw [unitNorm_neg, ← e] at h₁
    exact h₁.trans (add_le_add h.1 h'.1)
  · have h₁ := gradIncrement_sub_le (U := U) (c := c) (c' := -c') (x := x') (z := z) (γ := γ)
    rw [gradIncrement_neg, ← e] at h₁
    have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg ha.le hb.le)
    rw [add_mul]
    linarith only [h₂, h.2 z hz γ hγ hd, h'.2 z hz γ hγ hd]

omit [NeZero N] in
/-- **The growth of `n̄ = n_𝒜 + e_E`** (Core, `eq:weighted-sum`): it changes by at most the factor
`e^{δd'(z, w)}` between two sites. -/
theorem exp_mul_sourceNorm_le [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {δ : ℝ} (hδ : 0 ≤ δ)
    (U : Config N S.size) (A : Form1 N S.size) (E : LayerValues Mat S) (z w : Site S.size) :
    Real.exp (-δ * 𝔖.D'.siteDist z w) * (𝔖.weightedUnitNorm δ U A w + 𝔖.dataNorm δ E w) ≤
      𝔖.weightedUnitNorm δ U A z + 𝔖.dataNorm δ E z := by
  have hexp : 0 < Real.exp (-δ * 𝔖.D'.siteDist z w) := Real.exp_pos _
  have key {u r s : ℝ} {y : Site S.size} (hr : 0 ≤ r)
      (h : Real.exp (-δ * 𝔖.D'.siteDist z y) * r ≤ s) (hu : u = Real.exp (-δ * 𝔖.D'.siteDist w y) * r) :
      u ≤ (Real.exp (-δ * 𝔖.D'.siteDist z w))⁻¹ * s := by
    rw [hu, le_inv_mul_iff₀ hexp, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (exp_mul_exp_siteDist_le (𝔖 := 𝔖) hδ z w y) hr).trans h
  have h₁ : 𝔖.weightedUnitNorm δ U A w ≤
      (Real.exp (-δ * 𝔖.D'.siteDist z w))⁻¹ * 𝔖.weightedUnitNorm δ U A z :=
    (weightedUnitNorm_le_iff (mul_nonneg (inv_nonneg.2 hexp.le) weightedUnitNorm_nonneg)).2
      fun y hy ↦ key (unitNorm_nonneg (𝔖.D.spacingAt_pos y).le) (le_weightedUnitNorm hy) rfl
  have h₂ : 𝔖.dataNorm δ E w ≤ (Real.exp (-δ * 𝔖.D'.siteDist z w))⁻¹ * 𝔖.dataNorm δ E z :=
    (dataNorm_le_iff (mul_nonneg (inv_nonneg.2 hexp.le) dataNorm_nonneg)).2 fun i hi b hb hbY ↦
      key (norm_nonneg _) ((dataNorm_le_iff dataNorm_nonneg).1 le_rfl i hi b hb hbY) rfl
  rw [mul_add]
  exact add_le_add ((le_inv_mul_iff₀ hexp).1 h₁) ((le_inv_mul_iff₀ hexp).1 h₂)

/-- The factor of the sites near a site is at least `1`. -/
theorem one_le_nearFactor {L : ℕ} (hL : 1 ≤ L) {δ : ℝ} (hδ : 0 ≤ δ) : 1 ≤ nearFactor L δ := by
  have h₁ : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hL)
  have h₂ : 1 ≤ Real.exp (4 * L * δ) := Real.one_le_exp (by positivity)
  have h₃ : 1 ≤ (L : ℝ) ^ 2 * (Real.exp (4 * L * δ) * Real.exp (4 * L * δ)) :=
    one_le_mul_of_one_le_of_one_le h₁ (one_le_mul_of_one_le_of_one_le h₂ h₂)
  unfold nearFactor
  linarith only [h₃]

omit [NeZero N] in
/-- **The norm near a site, in the unit of the spacing** (Core, `lem:link-product`): if a form is at most
`q` in the unit at the sites of `Y'`, and at most `q/a₀` on the bonds of `X`, then in the unit `b(x)` of a
site `x` of `Y'` it is at most `3L²q` at the sites within `b(x)` of `x`. -/
theorem unitNorm_near_le_of_values [NeZero R'] {𝔖 : LocalisedSetting he R he' R'}
    (hRM : S.L ≤ R * S.L ^ e) (hX : ∀ x ∈ 𝔖.Y, ∀ z, dinf z x ≤ 3 → z ∈ 𝔖.X)
    (hsc : ∀ x ∈ 𝔖.Y, ∀ p, d1 x p ≤ S.L ^ 𝔖.D'.toDomSeq.sc x → p ∉ 𝔖.Y → 𝔖.D'.toDomSeq.sc x = 0)
    {U : Config N S.size} (hU : IsGField G U) {c : Form1 N S.size} {q : ℝ} (hq : 0 ≤ q)
    (hc : ∀ z ∈ 𝔖.Y, unitNorm U c (𝔖.D.spacingAt z) z ≤ q)
    (hc' : ∀ b ∈ bondsIn 𝔖.X, S.spacing 0 * ‖c b.1 b.2‖ ≤ q) {x p : Site S.size} (hx : x ∈ 𝔖.Y)
    (hp : d1 x p ≤ S.L ^ 𝔖.D'.toDomSeq.sc x) :
    unitNorm U c (𝔖.D'.spacingAt x) p ≤ 3 * (S.L : ℝ) ^ 2 * q := by
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hL₂ : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ hL₁
  have hb : 0 < 𝔖.D'.spacingAt x := 𝔖.D'.spacingAt_pos x
  have hxp : dinf x p ≤ S.L ^ 𝔖.D'.toDomSeq.sc x := (dinf_le_d1 x p).trans hp
  by_cases hpY : p ∈ 𝔖.Y
  · have hap : 0 < 𝔖.D.spacingAt p := 𝔖.D.spacingAt_pos p
    have hpx : dinf p x ≤ S.L ^ 𝔖.D.toDomSeq.sc x :=
      (dinf_comm p x).trans_le (hxp.trans (Nat.pow_le_pow_right S.L_pos (𝔖.sc_le x)))
    have hbc : 𝔖.D'.spacingAt x ≤ S.L * 𝔖.D.spacingAt p :=
      (𝔖.spacingAt_le x).trans (𝔖.D.spacingAt_le_mul_spacingAt hRM hpx)
    have h₃ : unitNorm U c (S.L * 𝔖.D.spacingAt p) p ≤
        (S.L : ℝ) ^ 2 * unitNorm U c (𝔖.D.spacingAt p) p := by
      rw [unitNorm, unitNorm, mul_add, mul_pow]
      refine add_le_add ?_ (le_of_eq (by ring))
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_self_pow₀ hL₁ two_ne_zero) hap.le) (norm_nonneg _)
    have h₄ := mul_le_mul_of_nonneg_left (hc p hpY) (by positivity : 0 ≤ (S.L : ℝ) ^ 2)
    have h₅ : 0 ≤ (S.L : ℝ) ^ 2 * q := by positivity
    linarith only [(unitNorm_mono_unit hb.le hbc).trans h₃, h₄, h₅]
  · have hsc₀ : 𝔖.D'.toDomSeq.sc x = 0 := hsc x hx p hp hpY
    have hbx : 𝔖.D'.spacingAt x = S.spacing 0 := congrArg S.spacing hsc₀
    have hs₀ : 0 < S.spacing 0 := S.spacing_pos 0
    have hpx₁ : dinf p x ≤ 1 := by
      rw [dinf_comm]; exact hxp.trans_eq (by rw [hsc₀, pow_zero])
    have hp₁ (μ : Fin 4) : dinf (p + unit _ μ) x ≤ 2 :=
      (dinf_triangle _ p x).trans (Nat.add_le_add (dinf_add_unit p μ) hpx₁)
    have hp₂ (μ κ : Fin 4) : dinf (p + unit _ μ + unit _ κ) x ≤ 3 :=
      (dinf_triangle _ (p + unit _ μ) x).trans (Nat.add_le_add (dinf_add_unit _ κ) (hp₁ μ))
    have hv₀ (κ : Fin 4) : S.spacing 0 * ‖c κ p‖ ≤ q :=
      hc' (κ, p) (mem_bondsIn.2 ⟨hX x hx p (hpx₁.trans (by norm_num)),
        hX x hx (p + unit _ κ) ((hp₁ κ).trans (by norm_num))⟩)
    have hv₁ (μ κ : Fin 4) : S.spacing 0 * ‖c κ (p + unit _ μ)‖ ≤ q :=
      hc' (κ, p + unit _ μ) (mem_bondsIn.2 ⟨hX x hx _ ((hp₁ μ).trans (by norm_num)),
        hX x hx _ (hp₂ μ κ)⟩)
    have h₁ : unitNorm U c (S.spacing 0) p ≤ q + 2 * q := by
      refine unitNorm_le_add hs₀.le hq (by positivity) hv₀ fun i ↦ ?_
      have h₂ := norm_sub_le (Ad (U i.1 p) (c i.2 (p + unit _ i.1))) (c i.2 p)
      rw [G.opNorm_Ad (hU i.1 p), norm_Ad_sub_eq] at h₂
      have h₃ := mul_le_mul_of_nonneg_left h₂ hs₀.le
      rw [← mul_assoc, ← sq, mul_add] at h₃
      linarith only [h₃, hv₀ i.2, hv₁ i.1 i.2]
    rw [hbx]
    have h₂ := mul_le_mul_of_nonneg_right hL₂ hq
    linarith only [h₁, h₂]

/-- **The product of a form of the flow with a second form** (Core, `lem:collar-flow`,
`lem:link-product`).  Let `X` be a form which on the bonds of `X` off `Y'` is `s𝒜` with `|s| ≤ C`, and
which satisfies the first and the third condition of `eq:base` with the constant `C n̄(z)` at every `z` in
`Y'`, where `n̄ = n_𝒜 + e_E`.  Let `Y` be a form which satisfies them at `x` with the constant `1/128`,
and which is at most `1/128` in the unit `b(x)` at the sites within `b(x)` of `x`.  If `C₁Cn̄(x) ≤ 1/128`
for the factor `C₁ = nearFactor`, then the form `𝔷` of the product `e^{ia₀X}e^{ia₀Y}` is such that `𝔷 - Y`
satisfies the conditions at `x` with the constant `11000C₁Cn̄(x)`. -/
theorem isFormBoundAt_movedForm_flow [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {δ βd : ℝ}
    (hδ : 0 ≤ δ) (hβ₁ : βd < 1) (hRM : S.L ≤ R * S.L ^ e) (hRM' : (1 + 1) * S.L ≤ R' * S.L ^ e')
    (hX : ∀ x ∈ 𝔖.Y, ∀ z, dinf z x ≤ 3 → z ∈ 𝔖.X)
    (hsc : ∀ x ∈ 𝔖.Y, ∀ p, d1 x p ≤ S.L ^ 𝔖.D'.toDomSeq.sc x → p ∉ 𝔖.Y → 𝔖.D'.toDomSeq.sc x = 0)
    {U : Config N S.size} (hU : IsGField G U) {y Y A : Form1 N S.size} {E : LayerValues Mat S}
    {s : ℂ} {C : ℝ} (hsC : ‖s‖ ≤ C)
    (hyA : ∀ b ∈ bondsIn 𝔖.X, b ∉ bondsIn 𝔖.Y → y b.1 b.2 = s • A b.1 b.2)
    (hy : ∀ z ∈ 𝔖.Y, 𝔖.IsFormBoundAt βd U y z z
      (C * (𝔖.weightedUnitNorm δ U A z + 𝔖.dataNorm δ E z))) {x : Site S.size} (hx : x ∈ 𝔖.Y)
    (hsmall : nearFactor S.L δ * (C * (𝔖.weightedUnitNorm δ U A x + 𝔖.dataNorm δ E x)) ≤ 1 / 128)
    (hY : 𝔖.IsFormBoundAt βd U Y x x (1 / 128))
    (hYp : ∀ p, d1 x p ≤ S.L ^ 𝔖.D'.toDomSeq.sc x → unitNorm U Y (𝔖.D'.spacingAt x) p ≤ 1 / 128) :
    𝔖.IsFormBoundAt βd U (movedForm (S.spacing 0) y Y - Y) x x
      (11000 * (nearFactor S.L δ * (C * (𝔖.weightedUnitNorm δ U A x + 𝔖.dataNorm δ E x)))) := by
  have hC₀ : 0 ≤ C := (norm_nonneg s).trans hsC
  have hn₀ (z : Site S.size) : 0 ≤ 𝔖.weightedUnitNorm δ U A z + 𝔖.dataNorm δ E z :=
    add_nonneg weightedUnitNorm_nonneg dataNorm_nonneg
  have hF := one_le_nearFactor (L := S.L) S.L_pos hδ
  have hq₀ (z : Site S.size) : 0 ≤ C * (𝔖.weightedUnitNorm δ U A z + 𝔖.dataNorm δ E z) :=
    mul_nonneg hC₀ (hn₀ z)
  have hle : C * (𝔖.weightedUnitNorm δ U A x + 𝔖.dataNorm δ E x) ≤
      nearFactor S.L δ * (C * (𝔖.weightedUnitNorm δ U A x + 𝔖.dataNorm δ E x)) :=
    le_mul_of_one_le_left (hq₀ x) hF
  have hsA (z : Site S.size) : 𝔖.weightedUnitNorm δ U (s • A) z ≤
      C * (𝔖.weightedUnitNorm δ U A z + 𝔖.dataNorm δ E z) := by
    refine (weightedUnitNorm_le_iff (hq₀ z)).2 fun w hw ↦ ?_
    have h₁ := unitNorm_smul_le (U := U) (c := A) (x := w) (𝔖.D.spacingAt_pos w).le s
    have h₂ := mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (-δ * 𝔖.D'.siteDist z w)).le
    have h₃ := mul_le_mul_of_nonneg_left (le_weightedUnitNorm (𝔖 := 𝔖) (δ := δ) (U := U) (c := A)
      (x := z) hw) (norm_nonneg s)
    have h₄ : ‖s‖ * 𝔖.weightedUnitNorm δ U A z ≤
        C * (𝔖.weightedUnitNorm δ U A z + 𝔖.dataNorm δ E z) :=
      mul_le_mul hsC (le_add_of_nonneg_right dataNorm_nonneg) weightedUnitNorm_nonneg hC₀
    linarith only [h₂, h₃, h₄]
  refine isFormBoundAt_movedForm_sub hβ₁ hU ((hq₀ x).trans hle) hsmall ((hy x hx).mono hle) hY
    (fun p hp ↦ ?_) hYp
  have h := unitNorm_spacing_near_le (𝔖 := 𝔖) (δ := δ) hδ hRM hRM' hX hsc hU (y := y) (A := s • A)
    hyA (q := fun z ↦ C * (𝔖.weightedUnitNorm δ U A z + 𝔖.dataNorm δ E z)) hq₀
    (fun z w ↦ by
      have h₁ := mul_le_mul_of_nonneg_left (exp_mul_sourceNorm_le (𝔖 := 𝔖) hδ U A E z w) hC₀
      linarith only [h₁])
    (fun z _ ↦ hsA z) (fun z hz ↦ (hy z hz).1) hx hp
  refine h.trans_eq ?_
  ring

omit [NeZero N] in
/-- **The conditions of a base from a bound of the values**, with a constant which depends on the setting:
there is a number `C` such that a form with `a₀‖c‖ ≤ q` on the bonds of `X` satisfies the first and the third
condition of `eq:base` with the constant `Cq` at every site of `Y'`.  In the flow this is used for the
errors of a step, which are of the second order in its length, so that the size of `C` does not matter. -/
theorem exists_isFormBoundAt_of_values [NeZero R'] (𝔖 : LocalisedSetting he R he' R') {βd : ℝ}
    (hβ₁ : βd < 1) (hX : ∀ x ∈ 𝔖.Y, ∀ z, dinf z x ≤ 3 → z ∈ 𝔖.X)
    (hsc : ∀ x ∈ 𝔖.Y, ∀ p, d1 x p ≤ S.L ^ 𝔖.D'.toDomSeq.sc x → p ∉ 𝔖.Y → 𝔖.D'.toDomSeq.sc x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {U : Config N S.size}, IsGField G U → ∀ {c : Form1 N S.size} {q : ℝ}, 0 ≤ q →
      (∀ b ∈ bondsIn 𝔖.X, S.spacing 0 * ‖c b.1 b.2‖ ≤ q) → ∀ x ∈ 𝔖.Y, 𝔖.IsFormBoundAt βd U c x x (C * q) := by
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = (S.L : ℝ) ^ S.k := ⟨_, rfl⟩
  have hΛ₁ : 1 ≤ Λ := by rw [hΛ]; exact one_le_pow₀ hL₁
  have hΛ₀ : 0 < Λ := zero_lt_one.trans_le hΛ₁
  refine ⟨7 * Λ ^ 3, by positivity, fun {U} hU {c q} hq hc x hx ↦ ?_⟩
  have h₀ := S.spacing_pos 0
  have hpow {j : ℕ} (hj : j ≤ S.k) : (S.L : ℝ) ^ j ≤ Λ := by rw [hΛ]; exact pow_le_pow_right₀ hL₁ hj
  have hsp {j : ℕ} (hj : j ≤ S.k) : S.spacing j ≤ Λ * S.spacing 0 := by
    rw [S.spacing_eq_pow_mul j]
    exact mul_le_mul_of_nonneg_right (hpow hj) h₀.le
  have ha : 𝔖.D.spacingAt x ≤ Λ * S.spacing 0 := hsp (𝔖.D.toDomSeq.sc_le x)
  have hb : 𝔖.D'.spacingAt x ≤ Λ * S.spacing 0 := hsp (𝔖.D'.toDomSeq.sc_le x)
  have ha₀ : 0 < 𝔖.D.spacingAt x := 𝔖.D.spacingAt_pos x
  have hb₀ : 0 < 𝔖.D'.spacingAt x := 𝔖.D'.spacingAt_pos x
  -- the first differences
  have key {p : Site S.size} (hp : ∀ z, dinf z p ≤ 2 → z ∈ 𝔖.X) (i : Fin 4 × Fin 4) :
      S.spacing 0 ^ 2 * ‖gradU (S.spacing 0 : ℂ) U c i p‖ ≤ 2 * q := by
    have h₁ : dinf (p + unit S.size i.1) p ≤ 1 := dinf_add_unit p i.1
    have h₂ : dinf (p + unit S.size i.2) p ≤ 1 := dinf_add_unit p i.2
    have h₃ : dinf (p + unit S.size i.1 + unit S.size i.2) p ≤ 2 :=
      (dinf_triangle _ (p + unit S.size i.1) p).trans (Nat.add_le_add (dinf_add_unit _ i.2) h₁)
    have e₁ := hc (i.2, p) (mem_bondsIn.2
      ⟨hp p ((dinf_self p).trans_le (by norm_num)), hp _ (h₂.trans (by norm_num))⟩)
    have e₂ := hc (i.2, p + unit S.size i.1)
      (mem_bondsIn.2 ⟨hp _ (h₁.trans (by norm_num)), hp _ h₃⟩)
    have h₄ := norm_sub_le (Ad (U i.1 p) (c i.2 (p + unit _ i.1))) (c i.2 p)
    rw [G.opNorm_Ad (hU i.1 p), norm_Ad_sub_eq] at h₄
    have h₅ := mul_le_mul_of_nonneg_left h₄ h₀.le
    rw [← mul_assoc, ← sq, mul_add] at h₅
    linarith only [h₅, e₁, e₂]
  have hx₂ (z : Site S.size) (hz : dinf z x ≤ 2) : z ∈ 𝔖.X := hX x hx z (hz.trans (by norm_num))
  have hΛ₂ : Λ ≤ Λ ^ 3 := le_self_pow₀ hΛ₁ (by norm_num)
  have hΛ₃ : Λ ^ 2 ≤ Λ ^ 3 := pow_le_pow_right₀ hΛ₁ (by norm_num)
  refine ⟨?_, fun z hz γ hγ hd ↦ ?_⟩
  · have h₁ : unitNorm U c (𝔖.D.spacingAt x) x ≤ Λ * q + Λ ^ 2 * (2 * q) := by
      refine unitNorm_le_add ha₀.le (by positivity) (by positivity) (fun μ ↦ ?_) fun i ↦ ?_
      · have h₂ := hc (μ, x) (mem_bondsIn.2 ⟨𝔖.Y_subset_X hx, 𝔖.add_unit_mem_X hx μ⟩)
        calc 𝔖.D.spacingAt x * ‖c μ x‖ ≤ Λ * S.spacing 0 * ‖c μ x‖ :=
              mul_le_mul_of_nonneg_right ha (norm_nonneg _)
          _ = Λ * (S.spacing 0 * ‖c μ x‖) := mul_assoc _ _ _
          _ ≤ Λ * q := mul_le_mul_of_nonneg_left h₂ hΛ₀.le
      · calc 𝔖.D.spacingAt x ^ 2 * ‖gradU (S.spacing 0 : ℂ) U c i x‖
            ≤ (Λ * S.spacing 0) ^ 2 * ‖gradU (S.spacing 0 : ℂ) U c i x‖ :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha₀.le ha 2) (norm_nonneg _)
          _ = Λ ^ 2 * (S.spacing 0 ^ 2 * ‖gradU (S.spacing 0 : ℂ) U c i x‖) := by ring
          _ ≤ Λ ^ 2 * (2 * q) := mul_le_mul_of_nonneg_left (key hx₂ i) (by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hΛ₂ hq
    have h₃ := mul_le_mul_of_nonneg_right hΛ₃ hq
    have h₄ : 0 ≤ Λ ^ 3 * q := by positivity
    linarith only [h₁, h₂, h₃, h₄]
  · rcases Nat.eq_zero_or_pos (d1 x z) with h | h
    · rw [gradIncrement_of_d1_eq_zero hγ h, mul_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
    have hz₂ (w : Site S.size) (hw : dinf w z ≤ 2) : w ∈ 𝔖.X := by
      by_cases hzY : z ∈ 𝔖.Y
      · exact hX z hzY w (hw.trans (by norm_num))
      · have h₁ : d1 x z ≤ 1 := hd.trans_eq (by rw [hsc x hx z hd hzY, pow_zero])
        have h₂ : dinf z x ≤ 1 := (dinf_comm z x).trans_le ((dinf_le_d1 x z).trans h₁)
        exact hX x hx w ((dinf_triangle w z x).trans (Nat.add_le_add hw h₂))
    have h₁ : S.spacing 0 ^ 2 * gradIncrement U c x z γ ≤ 4 * q := by
      have h₂ : gradIncrement U c x z γ ≤ 4 * q / S.spacing 0 ^ 2 := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
        rw [le_div_iff₀' (by positivity)]
        have h₃ := norm_sub_le (Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U c i z))
          (gradU (S.spacing 0 : ℂ) U c i x)
        rw [G.opNorm_Ad (hU.hol_mem γ)] at h₃
        have h₄ := mul_le_mul_of_nonneg_left h₃ (sq_nonneg (S.spacing 0))
        linarith only [h₄, key hz₂ i, key hx₂ i]
      rwa [le_div_iff₀' (by positivity)] at h₂
    have hLp : (0 : ℝ) < (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc x := pow_pos (by exact_mod_cast S.L_pos) _
    obtain ⟨ω, hω⟩ : ∃ ω : ℝ, ω = (d1 x z : ℝ) / (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc x := ⟨_, rfl⟩
    have hω₀ : 0 ≤ ω := by rw [hω]; positivity
    have hω₁ : ω ≤ 1 := by rw [hω]; exact (div_le_one hLp).2 (by exact_mod_cast hd)
    have hωΛ : 1 ≤ Λ * ω := by
      rw [hω, ← mul_div_assoc, one_le_div hLp]
      exact (hpow (𝔖.D'.toDomSeq.sc_le x)).trans
        (le_mul_of_one_le_right hΛ₀.le (by exact_mod_cast h))
    have hωr : ω ≤ ω ^ ((1 + βd) / 2) :=
      Real.self_le_rpow_of_le_one hω₀ hω₁ (by linarith only [hβ₁])
    rw [← hω]
    have h₂ : 𝔖.D.spacingAt x * 𝔖.D'.spacingAt x * gradIncrement U c x z γ ≤ Λ ^ 2 * (4 * q) :=
      calc 𝔖.D.spacingAt x * 𝔖.D'.spacingAt x * gradIncrement U c x z γ
          ≤ (Λ * S.spacing 0) * (Λ * S.spacing 0) * gradIncrement U c x z γ :=
            mul_le_mul_of_nonneg_right (mul_le_mul ha hb hb₀.le (by positivity)) gradIncrement_nonneg
        _ = Λ ^ 2 * (S.spacing 0 ^ 2 * gradIncrement U c x z γ) := by ring
        _ ≤ Λ ^ 2 * (4 * q) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    have h₃ : Λ ^ 2 * (4 * q) ≤ Λ ^ 2 * (4 * q) * (Λ * ω) :=
      le_mul_of_one_le_right (by positivity) hωΛ
    have h₄ : 7 * Λ ^ 3 * q * ω ≤ 7 * Λ ^ 3 * q * ω ^ ((1 + βd) / 2) :=
      mul_le_mul_of_nonneg_left hωr (by positivity)
    have h₅ : 0 ≤ Λ ^ 3 * q * ω := by positivity
    linarith only [h₂, h₃, h₄, h₅]

end CoreLean.WilsonLoop.LocalisedSetting
