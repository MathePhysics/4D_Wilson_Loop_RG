module

public import CoreLean.LieAlgebra
public import CoreLean.SmallPlaquettes
public import CoreLean.SpaceStability
public import CoreLean.WilsonLoop.Core.ConeMeanTransports
public import CoreLean.WilsonLoop.Core.CurlAverage
public import CoreLean.WilsonLoop.Core.PairQuad
public import CoreLean.WilsonLoop.Core.StraightFaceLift
public import CoreLean.WilsonLoop.Core.TwoRunMovedAverage
public import CoreLean.WilsonLoop.GaugeGroup.UnitaryLogarithm

/-!
# Reading a real pair at its own gauge field

## Main definitions

* `ChangeOfBase.Data` records the two grids, the local gauge and the fine forms.
* `ChangeOfBase.averageForms` uses the torus lift in the divergence source map.
* `ChangeOfBase.Data.Comparison` compares the pulled-back current and the new quadruple.

## Main statements

* `norm_changeOfBaseE_add_commutator_le` and `norm_changeOfBaseE_le` estimate the
  change of transport, with `E = -efun`.
* `pow_three_mul_norm_Ds2_add_D0_sub_expMul_le` is part (ii) at one bond `(μ, x)`: it reads the
  link and the form at `(μ, x)`, the three backward links `U_ν(x - e_ν)` and values
  `A_ν(x - e_ν)` (`ν ≠ μ`), the three plaquette values `K_{νμ}(x - e_ν)` and `ψ(x + e_μ)`;
  `pow_three_mul_norm_changeOfBase_p_sub_le` estimates the third form at interior bonds.
* `hs_plaq_expMul_sub_one_le_add_four_mul_of_plaqIn` keeps coefficient one on the old plaquette
  of a region, reading the field and the form on the bonds of the region only;
  `hs_plaq_expMul_sub_one_le_add_four_mul` is its form for a gauge field on the whole torus.
* `exists_norm_siteFactor_sub_one_le`: the site factor at the centre of a block is within `C b` of
  `1` for a field which is at most `b` on the bonds of the block.
* `exists_average_nbhd` and `exists_average` are part (i), at the sites of `S` and next to it.

## Implementation notes

The spacings in the pointwise estimates are independent of the torus. The comparison
uses the fine and coarse torus of the first step of run B, in the same coordinates
as `Q2step` and `straightLift`.

## References

Supplement `lem:change-of-base`, `eq:change-of-base-commutator`, `eq:pull-back`.
Core `def:differences`, `lem:product-plaquette`, `prop:relative-average`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator
open Finset Complex

namespace CoreLean.WilsonLoop

open SpaceStability LatticePaths LatticeKappa Transports BlockHolonomies

variable {N n : ℕ} {G : GaugeGroup N} {a r ρ γ : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

private theorem norm_bracket_le (X Z : Mat) : ‖X * Z - Z * X‖ ≤ 2 * ‖X‖ * ‖Z‖ := by
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq ?_)
  ring

/-- In Supplement `eq:change-of-base-commutator` the two Taylor errors contribute
one unit each and the product of the two increments contributes four. -/
private theorem norm_Ad_expU_sub_linear_le {Y : Mat} (hY : ‖Y‖ ≤ 1) (Z : Mat) :
    ‖Ad (expU Y) Z - Z - (Y * Z - Z * Y)‖ ≤ 6 * ‖Y‖ ^ 2 * ‖Z‖ := by
  have h (W : Mat) (hw : ‖W‖ ≤ 1) : ‖(expU W : Mat) - 1‖ ≤ 2 * ‖W‖ :=
    (norm_expU_sub_one_le W).1.trans (exp_sub_one_le_two_mul' (norm_nonneg _) hw)
  have hn : ‖-Y‖ ≤ 1 := by rwa [norm_neg]
  have e : Ad (expU Y) Z - Z - (Y * Z - Z * Y) =
      ((expU Y : Mat) - 1 - Y) * Z + Z * ((expU (-Y) : Mat) - 1 - -Y) +
      ((expU Y : Mat) - 1) * Z * ((expU (-Y) : Mat) - 1) := by
    rw [Ad, expU_inv]
    noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_mul_le _ _)).trans ?_)
  have h₁ := norm_exp_sub_one_sub_le Y hY
  have h₂ := norm_exp_sub_one_sub_le (-Y) hn
  have h₃ := h (-Y) hn
  rw [norm_neg] at h₂ h₃
  calc
    _ ≤ ‖Y‖ ^ 2 * ‖Z‖ + ‖Z‖ * ‖Y‖ ^ 2 + 2 * ‖Y‖ * ‖Z‖ * (2 * ‖Y‖) := by
      gcongr
      · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
      · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
      · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (h Y hY) (norm_nonneg _))
    _ = _ := by ring

/-- The first-order error in Supplement `eq:change-of-base-commutator`. -/
theorem norm_changeOfBaseE_add_commutator_le (ha : 0 < a) {X : Mat} (hX : 2 * a * ‖X‖ ≤ 1)
    (Z : Mat) : ‖-efun a X Z + I • (X * Z - Z * X)‖ ≤ 6 * a * ‖X‖ ^ 2 * ‖Z‖ := by
  let Y := I • (a • X)
  have hY : ‖Y‖ = a * ‖X‖ := by rw [norm_I_smul, norm_smul, Real.norm_of_nonneg ha.le]
  have h := norm_Ad_expU_sub_linear_le (Y := Y) (by rw [hY]; linarith) Z
  have e : -efun a X Z + I • (X * Z - Z * X) =
      -(a⁻¹ • (Ad (expU Y) Z - Z - (Y * Z - Z * Y))) := by
    rw [show Y * Z - Z * Y = a • I • (X * Z - Z * X) by
      simp only [Y, smul_mul_assoc, mul_smul_comm, smul_sub, smul_comm I a],
      smul_sub a⁻¹, inv_smul_smul₀ ha.ne', neg_sub]
    unfold efun Y
    abel
  rw [e, norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg ha.le]
  rw [hY] at h
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ha.le)).trans_eq ?_
  field_simp

/-- The transport bound of Supplement `eq:change-of-base-commutator`. -/
theorem norm_changeOfBaseE_le (ha : 0 < a) {X : Mat} (hX : 2 * a * ‖X‖ ≤ 1) (Z : Mat) :
    ‖efun a X Z‖ ≤ (2 + 6 * a * ‖X‖) * ‖X‖ * ‖Z‖ := by
  have h := norm_changeOfBaseE_add_commutator_le ha hX Z
  rw [← norm_neg, ← add_sub_cancel_right (-efun a X Z) (I • (X * Z - Z * X))]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_I_smul]
  exact (add_le_add h (norm_bracket_le X Z)).trans_eq (by ring)

/-- Backward links multiply the inverse exponential on the right
(Supplement `lem:change-of-base`(ii), Core `eq:backward-difference`). -/
theorem Ds2_sub_Ds2_expMul (a : ℝ) (U : Config N n) (A : Form1 N n) (K : Form2 N n)
    (μ : Fin 4) (x : Site n) :
    Ds2 a U K μ x - Ds2 a (expMul a A U) K μ x =
      ∑ ν ∈ univ.erase μ, Ad (U.val ⟨x, ν, false⟩)
        (-efun a (-A ν (x - unit n ν)) (K ν μ (x - unit n ν))) := by
  simp only [Ds2, ← sum_filter, filter_ne', ← sum_sub_distrib]
  refine sum_congr rfl fun ν _ ↦ ?_
  simp only [Dbw, Config.val, Bool.false_eq_true, ite_false, expMul, mul_inv_rev,
    expU_inv, Ad_mul, efun, Ad_neg, ← Complex.coe_smul, Complex.ofReal_inv,
    Ad_smul, Ad_sub, smul_neg, mul_smul, smul_sub]
  abel

/-- Forward links multiply on the left (Supplement `lem:change-of-base`(ii),
Core `eq:forward-difference`). -/
theorem D0_sub_D0_expMul (a : ℝ) (U : Config N n) (A : Form1 N n) (ψ : Form0 N n)
    (μ : Fin 4) (x : Site n) :
    D0 a U ψ μ x - D0 a (expMul a A U) ψ μ x =
      -efun a (A μ x) (Ad (U μ x) (ψ (x + unit n μ))) := by
  simp only [D0, Dfw, expMul, Ad_mul, efun, ← Complex.coe_smul, Complex.ofReal_inv,
    mul_smul, smul_sub]
  abel

/-- One direction in Supplement `lem:change-of-base`(ii), in units of the scale `r`. -/
private theorem scaled_efun_le (ha : 0 < a) (har : a ≤ r) (hρ : ρ ≤ 1 / 18)
    {X Z : Mat} (hX : r * ‖X‖ ≤ ρ) (hZ : r ^ 2 * ‖Z‖ ≤ γ) :
    r ^ 3 * ‖efun a X Z‖ ≤ (7 / 3) * ρ * γ := by
  have hr := ha.trans_le har
  have hx := (mul_le_mul_of_nonneg_right har (norm_nonneg X)).trans hX
  have hρ₀ := (mul_nonneg ha.le (norm_nonneg X)).trans hx
  calc
    _ ≤ r ^ 3 * ((2 + 6 * a * ‖X‖) * ‖X‖ * ‖Z‖) :=
      mul_le_mul_of_nonneg_left (norm_changeOfBaseE_le ha (by linarith) Z) (by positivity)
    _ = (2 + 6 * a * ‖X‖) * (r * ‖X‖) * (r ^ 2 * ‖Z‖) := by ring
    _ ≤ _ := by gcongr; linarith

/-- Supplement `lem:change-of-base`(ii) at one bond `(μ, x)`: the change of
`D^*_U K + D_U ψ` under `U ↦ e^{iaA}U`. Only these values are read: the link `U_μ(x)` and the
value `A_μ(x)`; for the three directions `ν ≠ μ`, the backward links `U_ν(x - e_ν)`, the values
`A_ν(x - e_ν)` and the plaquette values `K_{νμ}(x - e_ν)`; and the value `ψ(x + e_μ)`. -/
theorem pow_three_mul_norm_Ds2_add_D0_sub_expMul_le (ha : 0 < a) (har : a ≤ r)
    (hρ : ρ ≤ 1 / 18) {U : Config N n} {A : Form1 N n} {K : Form2 N n} {ψ : Form0 N n}
    {μ : Fin 4} {x : Site n} (hUμ : U μ x ∈ G.carrier)
    (hUν : ∀ ν, ν ≠ μ → U ν (x - unit n ν) ∈ G.carrier)
    (hAμ : r * ‖A μ x‖ ≤ ρ) (hAν : ∀ ν, ν ≠ μ → r * ‖A ν (x - unit n ν)‖ ≤ ρ)
    (hK : ∀ ν, ν ≠ μ → r ^ 2 * ‖K ν μ (x - unit n ν)‖ ≤ γ)
    (hψ : r ^ 2 * ‖ψ (x + unit n μ)‖ ≤ γ) :
    r ^ 3 * ‖Ds2 a U K μ x - Ds2 a (expMul a A U) K μ x +
      (D0 a U ψ μ x - D0 a (expMul a A U) ψ μ x)‖ ≤ 10 * ρ * γ := by
  have hr := ha.trans_le har
  rw [Ds2_sub_Ds2_expMul, D0_sub_D0_expMul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  rw [mul_add, norm_neg]
  refine (add_le_add (b := 7 * ρ * γ) (d := 3 * ρ * γ) ?_ ?_).trans_eq (by ring)
  · refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine (sum_le_card_nsmul _ _ (7 / 3 * ρ * γ) ?_).trans_eq ?_
    · intro ν hν
      have hν' := (mem_erase.mp hν).1
      have hval : U.val ⟨x, ν, false⟩ ∈ G.carrier := by
        simpa only [Config.val, Bool.false_eq_true, ite_false] using
          G.carrier.inv_mem (hUν ν hν')
      rw [SmallPlaquettes.norm_Ad_unitary G hval, norm_neg]
      exact scaled_efun_le ha har hρ (by rw [norm_neg]; exact hAν ν hν') (hK ν hν')
    · rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      norm_num [nsmul_eq_mul]
      ring
  · have hγ := (mul_nonneg (sq_nonneg _) (norm_nonneg _)).trans hψ
    have hρ₀ := (mul_nonneg hr.le (norm_nonneg _)).trans hAμ
    refine (scaled_efun_le (γ := γ) ha har hρ hAμ ?_).trans ?_
    · rwa [SmallPlaquettes.norm_Ad_unitary G hUμ]
    · gcongr
      norm_num

/-- Supplement `lem:change-of-base`(ii) on every interior bond of the fine set. -/
theorem pow_three_mul_norm_changeOfBase_p_sub_le {S : Scales} {j : ℕ} {β : ℝ}
    {X : Finset (Site S.size)} {U : Config N S.size} {A : Form1 N S.size}
    {F : SecondEntryForms N S.size} {J : bondsIn X → Matrix (Fin N) (Fin N) ℂ}
    (hU : IsGField G U) (hA : ∀ μ x, S.spacing j * ‖A μ x‖ ≤ ρ) (hρ : ρ ≤ 1 / 18)
    (hf : F.IsFormOf G (S.spacing 0) U X J) (hs : F.IsOfSizeOn U X X j β γ)
    {b : Fin 4 × Site S.size} (hb : b ∈ innerBondsIn X) :
    S.spacing j ^ 3 * ‖(F.withConfig (S.spacing 0) (expMul (S.spacing 0) A U) X J).p b.1 b.2 -
      F.p b.1 b.2‖ ≤ 10 * ρ * γ := by
  have hx := (mem_bondsIn.mp (innerBondsIn_subset_bondsIn X hb)).2
  rw [hf.withConfig_p hb, add_assoc, add_sub_cancel_left]
  refine pow_three_mul_norm_Ds2_add_D0_sub_expMul_le (S.spacing_pos 0)
    (S.spacing_monotone (Nat.zero_le j)) hρ (hU _ _) (fun _ _ ↦ hU _ _) (hA _ _)
    (fun _ _ ↦ hA _ _) (fun ν hν ↦ ?_) (hs.ψ_le _ hx hx)
  have hp := (mem_innerBondsIn.mp hb ν hν).2
  exact hs.K_le _ (plaqCorners_subset_iff.mp hp).1 _ _ hp

/-- Separate the old plaquette from the defect in Supplement `lem:change-of-base`(iv).
Right translation by `v * t` reduces the defect to `u * s - v * t`. -/
private theorem hs_product_le [NeZero N] {u v s t : GLN} (hu : IsU u) (hv : IsU v)
    (hs' : IsU s) (ht : IsU t) (P : GLN) :
    hs (((u * s * P * t⁻¹ * v⁻¹ : GLN) : Mat) - 1) ≤ hs ((P : Mat) - 1) +
      (‖(s : Mat) - v‖ + 2 * ‖(u : Mat) - 1‖ * ‖(v : Mat) - 1‖ + ‖(t : Mat) - u‖) := by
  have e : ((u * s * P * t⁻¹ * v⁻¹ : GLN) : Mat) - 1 =
      ((u * s : GLN) : Mat) * ((P : Mat) - 1) * ((t⁻¹ * v⁻¹ : GLN) : Mat) +
      ((u : Mat) * s - (v : Mat) * t) * ((t⁻¹ * v⁻¹ : GLN) : Mat) := by
    simp only [Units.val_mul, mul_sub, sub_mul, mul_one, ← mul_assoc]
    rw [mul_assoc (v : Mat) (t : Mat), Units.mul_inv, mul_one, Units.mul_inv]
    abel
  rw [e]
  refine (hs_add_le _ _).trans ?_
  rw [hs_unitary_mul _ _ _ (hu.mul hs') (ht.inv.mul hv.inv)]
  refine add_le_add le_rfl ((hs_le_opNorm (NeZero.pos N) _).trans ?_)
  rw [CStarRing.norm_mul_mem_unitary _ (ht.inv.mul hv.inv)]
  have he : (u : Mat) * s - (v : Mat) * t =
      (u : Mat) * ((s : Mat) - v) +
        ((u - 1 : Mat) * (v - 1 : Mat) - (v - 1 : Mat) * (u - 1 : Mat)) -
        (v : Mat) * ((t : Mat) - u) := by noncomm_ring
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [CStarRing.norm_mem_unitary_mul _ hu, CStarRing.norm_mem_unitary_mul _ hv]
  exact add_le_add (add_le_add le_rfl (norm_bracket_le _ _)) le_rfl

/-- Supplement `lem:change-of-base`(iv), with the explicit constant four, at a plaquette of a
region `R`. The links of `U` and the values of `A` are read on the four bonds of the plaquette;
they are asked on the bonds of `R` only. `hs_plaq_expMul_sub_one_le_add_four_mul` is the case
`R = univ`. -/
theorem hs_plaq_expMul_sub_one_le_add_four_mul_of_plaqIn [NeZero N] [NeZero n]
    {U : Config N n} {A : Form1 N n} {R : Set (Site n)}
    {α : ℝ} (ha : 0 < a) (hr : 0 < r) (hρ : ρ ≤ 1)
    (hU : ∀ i z, z ∈ R → z + unit n i ∈ R → U i z ∈ G.carrier)
    (hA : ∀ i z, z ∈ R → z + unit n i ∈ R → A i z ∈ G.lie)
    (hb : ∀ i z, z ∈ R → z + unit n i ∈ R → r * ‖A i z‖ ≤ ρ)
    {μ ν : Fin 4} {x : Site n} (hx : PlaqIn R μ ν x)
    (hμ : r ^ 2 * ‖gradU a U A (μ, ν) x‖ ≤ ρ)
    (hν : r ^ 2 * ‖gradU a U A (ν, μ) x‖ ≤ ρ)
    (hp : hs ((plaq U μ ν x : Mat) - 1) ≤ α * (a / r) ^ 2) :
    hs ((plaq (expMul a A U) μ ν x : Mat) - 1) ≤ (α + 4 * ρ) * (a / r) ^ 2 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := hx
  have h₃' : x + unit n ν + unit n μ ∈ R := by rwa [add_right_comm]
  have hρ₀ := (mul_nonneg hr.le (norm_nonneg _)).trans (hb μ x h₀ h₁)
  have unitary {Z : Mat} (hZ : Z ∈ G.lie) : IsU (expU ((I * a) • Z)) :=
    G.unitary _ (hZ.2 a)
  have small {i : Fin 4} (hi : x + unit n i ∈ R) :
      ‖(expU ((I * a) • A i x) : Mat) - 1‖ ≤ a / r * ρ := by
    rw [mul_smul]
    refine (norm_expU_I_smul_sub_one_le (G.smul_mem_lie (hA i x h₀ hi) a).1).trans ?_
    rw [norm_smul, norm_real, Real.norm_of_nonneg ha.le, div_mul_eq_mul_div, le_div_iff₀ hr]
    nlinarith [mul_le_mul_of_nonneg_left (hb i x h₀ hi) ha.le]
  have diff {i j : Fin 4} (hi : x + unit n i ∈ R) (hj : x + unit n j ∈ R)
      (hij : x + unit n i + unit n j ∈ R) (h : r ^ 2 * ‖gradU a U A (i, j) x‖ ≤ ρ) :
      ‖(expU ((I * a) • Ad (U i x) (A j (x + unit n i))) : Mat) -
        expU ((I * a) • A j x)‖ ≤ (a / r) ^ 2 * ρ := by
    simp only [mul_smul]
    refine (norm_expU_sub_expU_le
      (G.smul_mem_lie (GaugeGroup.Ad_mem_lie (hU i x h₀ hi) (hA j _ hi hij)) a).1
      (G.smul_mem_lie (hA j x h₀ hj) a).1).trans ?_
    rw [← smul_sub, norm_smul, norm_real, Real.norm_of_nonneg ha.le]
    rw [gradU, Dfw, norm_smul, norm_inv, norm_real, Real.norm_of_nonneg ha.le] at h
    field_simp at h ⊢
    exact h
  rw [plaq_expMul, Ad_neg, smul_neg, smul_neg, ← expU_inv, ← expU_inv]
  refine (hs_product_le (unitary (hA μ x h₀ h₁)) (unitary (hA ν x h₀ h₂))
    (unitary (GaugeGroup.Ad_mem_lie (hU μ x h₀ h₁) (hA ν _ h₁ h₃)))
    (unitary (GaugeGroup.Ad_mem_lie (hU ν x h₀ h₂) (hA μ _ h₂ h₃'))) _).trans ?_
  refine (add_le_add hp (add_le_add (add_le_add (diff h₁ h₂ h₃ hμ)
    (mul_le_mul (mul_le_mul_of_nonneg_left (small h₁) (by norm_num)) (small h₂)
      (norm_nonneg _) (by positivity))) (diff h₂ h₁ h₃' hν))).trans ?_
  nlinarith [mul_nonneg (sq_nonneg (a / r)) (mul_nonneg hρ₀ (sub_nonneg.mpr hρ))]

/-- Supplement `lem:change-of-base`(iv), with the explicit constant four, for a gauge field and a
form in `𝔤` on the whole torus. -/
theorem hs_plaq_expMul_sub_one_le_add_four_mul [NeZero N] [NeZero n]
    {U : Config N n} {A : Form1 N n}
    {α : ℝ} (ha : 0 < a) (hr : 0 < r) (hρ : ρ ≤ 1) (hU : IsGField G U)
    (hA : ∀ μ x, A μ x ∈ G.lie) (hb : ∀ μ x, r * ‖A μ x‖ ≤ ρ)
    {μ ν : Fin 4} {x : Site n}
    (hμ : r ^ 2 * ‖gradU a U A (μ, ν) x‖ ≤ ρ)
    (hν : r ^ 2 * ‖gradU a U A (ν, μ) x‖ ≤ ρ)
    (hp : hs ((plaq U μ ν x : Mat) - 1) ≤ α * (a / r) ^ 2) :
    hs ((plaq (expMul a A U) μ ν x : Mat) - 1) ≤ (α + 4 * ρ) * (a / r) ^ 2 :=
  hs_plaq_expMul_sub_one_le_add_four_mul_of_plaqIn (R := Set.univ) ha hr hρ
    (fun i z _ _ ↦ hU i z) (fun i z _ _ ↦ hA i z) (fun i z _ _ ↦ hb i z)
    ⟨trivial, trivial, trivial, trivial⟩ hμ hν hp

open MultiscaleAverages RelativeAverage AverageHolo RegularAverages ConcretePairing

namespace ChangeOfBase

variable {h m k : ℕ}

/-- The local gauge in Supplement `lem:change-of-base`, with radius in fine lattice units. -/
def LocalGauge (G : GaugeGroup N) (U : Config N n) (R : Set (Site n)) (a r c : ℝ) : Prop :=
  ∃ (u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) (B : Form1 N n),
    (∀ z, u z ∈ G.carrier) ∧ ∀ μ x, x ∈ R → x + unit n μ ∈ R →
      B μ x ∈ G.lie ∧ r * ‖B μ x‖ ≤ c ∧ U.gauge u μ x = expU ((I * a) • B μ x)

/-- If in some gauge the links in a region are unitary and within `ε` of `1`, the plaquettes of
the region are within `4ε` of `1`, as Core `prop:relative-average` asks (Supplement
`lem:change-of-base`). -/
theorem plaqBoundHS_of_norm_gauge_sub_one_le [NeZero N] [NeZero n] {U : Config N n}
    {R : Set (Site n)} {u : Site n → GLN} {ε : ℝ} (hu : ∀ z, IsU (u z))
    (hb : ∀ i z, z ∈ R → z + unit n i ∈ R →
      IsU (U.gauge u i z) ∧ ‖(U.gauge u i z : Mat) - 1‖ ≤ ε) :
    PlaqBoundHS U R (4 * ε) := by
  intro μ ν x hx
  obtain ⟨h₁, b₁⟩ := hb μ x hx.1 hx.2.1
  obtain ⟨h₂, b₂⟩ := hb ν _ hx.2.1 hx.2.2.2
  obtain ⟨h₃, b₃⟩ := hb μ _ hx.2.2.1 hx.swap.2.2.2
  obtain ⟨h₄, b₄⟩ := hb ν x hx.1 hx.2.2.1
  refine (hs_le_opNorm (NeZero.pos N) _).trans ?_
  rw [← norm_conj_sub_one' (g := u x) (hu x), ← plaq_gauge, plaq_eq]
  refine (norm_mul_sub_one_le ((h₁.mul h₂).mul h₃.inv)).trans ?_
  rw [norm_inv_sub_one' h₄]
  refine (add_le_add (b := ε + ε + ε) ((norm_mul_sub_one_le (h₁.mul h₂)).trans ?_) b₄).trans_eq ?_
  · rw [norm_inv_sub_one' h₃]
    exact add_le_add ((norm_mul_sub_one_le h₁).trans (add_le_add b₁ b₂)) b₃
  · ring

/-- Small bonds in a local gauge suffice for the plaquette hypothesis of
Core `prop:relative-average` (Supplement `lem:change-of-base`). -/
theorem LocalGauge.plaqBoundHS [NeZero N] [NeZero n] {U : Config N n} {R : Set (Site n)}
    {c : ℝ} (hg : LocalGauge G U R a r c) (ha : 0 < a) (har : a ≤ r) :
    PlaqBoundHS U R (4 * c) := by
  obtain ⟨u, B, hu, hB⟩ := hg
  refine plaqBoundHS_of_norm_gauge_sub_one_le (fun z ↦ G.unitary _ (hu z)) fun i z hz hz' ↦ ?_
  obtain ⟨hm, hb, he⟩ := hB i z hz hz'
  rw [he]
  refine ⟨G.unitary _ (hm.2 a), ?_⟩
  rw [mul_smul]
  refine (norm_expU_I_smul_sub_one_le (G.smul_mem_lie hm a).1).trans ?_
  rw [norm_smul, norm_real, Real.norm_of_nonneg ha.le]
  exact (mul_le_mul_of_nonneg_right har (norm_nonneg _)).trans hb

/-- Site-factor part of Core `prop:relative-average`(vi) for Supplement
`lem:change-of-base`(i), at either end of a bond. For a unitary site factor the
coefficient of the logarithmic estimate is unchanged. -/
theorem exists_siteFactor_bound (h : ℕ) [NeZero N] :
    ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧ ∀ {n : ℕ} [NeZero n], 4 * h + 4 ≤ n →
      ∀ (U : Config N n), U.IsGaugeField → ∀ (y : Site n) (μ : Fin 4),
      PlaqBoundHS U (boxR y (loD h) (hiD h μ μ)) d →
      ∀ B : Form1 N n, ‖B‖ < d → ∀ b : Bool,
        ‖(siteFactor U B (ofs y (endW h μ b)) h : Mat) - 1‖ ≤ 2 * C * ‖B‖ ∧
        (IsU (siteFactor U B (ofs y (endW h μ b)) h) →
          ‖(siteFactor U B (ofs y (endW h μ b)) h : Mat) - 1‖ ≤ C * ‖B‖) := by
  classical
  obtain ⟨d, C, hd, hC, H⟩ := relative_average_site_uniform (N := N) h
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let δ := min d (Real.log 2 / (C + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ d := min_le_left _ _
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro n _ hn U hU y μ hp B hB b
  have h₀ : ∀ i z, BoxBond y h μ i z → ‖(0 : Form1 N n) i z‖ ≤ 0 :=
    fun _ _ _ ↦ norm_zero.le
  have hs := H μ b U hU hn y δ 0 hδ.le le_rfl hd' hd.le hp 0 h₀ B
    ((norm_restrictF_le _ _).trans_lt (hB.trans_le hd'))
  have hb := hs.trans (mul_le_mul_of_nonneg_left (norm_restrictF_le _ _) hC)
  rw [AverageHolo.moveC_zero] at hb
  have hsmall : C * ‖B‖ < Real.log 2 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans_lt
      ((lt_div_iff₀' (by positivity : 0 < C + 1)).mp (hB.trans_le (min_le_right _ _)))
  have hn := hb.trans_lt hsmall
  rw [siteFactor_eq_sExp, mul_assoc]
  refine ⟨(norm_expU_sub_one_le _).1.trans ?_, fun hu ↦ ?_⟩
  · have h₁ := hn.le.trans (by linarith [Real.log_two_lt_d9] : Real.log 2 ≤ 1)
    exact (exp_sub_one_le_two_mul' (norm_nonneg _) h₁).trans
      (mul_le_mul_of_nonneg_left hb (by norm_num))
  · refine (norm_sub_one_le_norm_logM hu ?_).trans ?_
    · rw [expU_val]
      exact norm_exp_sub_one_lt_one hn
    rwa [expU_val, LogM_exp hn]

open AxialReference in
/-- **The site factor for a field which is small on the block**. For one step, Core
`prop:relative-average-order`(iv) bounds the logarithm of the site factor. Here we bound
`‖v - 1‖ ≤ C b` if `‖B‖ ≤ b` on the bonds of the block, with no restriction on `B` elsewhere. -/
theorem _root_.CoreLean.MultiscaleAverages.exists_norm_siteFactor_sub_one_le
    (N h : ℕ) [NeZero N] :
    ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧ ∀ {n : ℕ} [NeZero n], 4 * h + 4 ≤ n →
      ∀ (U : Config N n), U.IsGaugeField → ∀ (y : Site n) (μ : Fin 4),
      PlaqBoundHS U (boxR y (loD h) (hiD h μ μ)) d →
      ∀ (B : Form1 N n) {b : ℝ}, 0 ≤ b → b < d →
      (∀ ν z, Bm y h z → Bm y h (z + unit n ν) → ‖B ν z‖ ≤ b) →
        ‖(siteFactor U B y h : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ C * b := by
  classical
  obtain ⟨d, C, hd, hC, H⟩ := ChangeOfBase.exists_siteFactor_bound (N := N) h
  refine ⟨d, 2 * C, hd, by positivity, ?_⟩
  intro n _ hn U hU y μ hP B b hb hbd hB
  have hr := norm_restrictF_le_of hb hB
  have hs := (H hn U hU y μ hP _ (hr.trans_lt hbd) false).1
  rw [show ofs y (endW h μ false) = y by simp [endW, ofs_zero], siteFactor_eq_sExp,
    ← sExp_local (by omega), ← siteFactor_eq_sExp] at hs
  exact hs.trans (by gcongr)

/-- The grid of a run with blocking factor `2h+1` (Core `def:lattices`). -/
def grid (h m k : ℕ) [NeZero h] [NeZero m] : Scales where
  L := 2 * h + 1
  odd_L := ⟨h, rfl⟩
  three_le_L := by have := NeZero.pos h; omega
  k := k
  mT := m
  one_le_mT := NeZero.pos m

local notation "Fine" => nn h m (k + 1) 0
local notation "Coarse" => nn h m (k + 1) 1
local notation "liftSite" => up h m (k + 1) 0
local notation "L" => (2 * h + 1 : ℕ)

/-- The three averaged forms in Supplement `eq:pull-back`. The transpose of the torus
lift of `lem:form-lift`(iv) has coarse and fine pairing weights `L⁴` and `1`. -/
def averageForms (W : Config N Fine) (F : SecondEntryForms N Fine) :
    SecondEntryForms N Coarse where
  K := Q2step h m (k + 1) 0 W F.K
  ψ := SequenceOperators.QpStep h m (k + 1) 0 W F.ψ
  p := transpose (pairForm1 ((L : ℝ) : ℂ)) (pairForm1 1)
    (pairForm1_nondegenerate (by positivity : (0 : ℝ) < L))
    (straightLift W (Nat.succ_pos k) ⊤) F.p

variable [NeZero h] [NeZero m]

local notation "fine" => grid h m (k + 1)
local notation "coarse" => grid h m k
local notation "avg" => firstAverage (fun _ ↦ True) (fun W ↦ LogM (W : Mat))

/-- The data of Supplement `lem:change-of-base` at fixed smallness threshold `c`.
`X` contains the six-block neighbourhood of `S`. Take the identity extension of
the gauge field and the zero extension of the move outside `X`. Only gradients
inside `X` are tested. The fine index of scale `j` is `j+1`. -/
structure Data (G : GaugeGroup N) (β c : ℝ) where
  j : ℕ
  hj : 1 ≤ j
  S : Finset (Site Coarse)
  X : Finset (Site Fine)
  U : Config N Fine
  A : Form1 N Fine
  F : SecondEntryForms N Fine
  J : bondsIn X → Matrix (Fin N) (Fin N) ℂ
  ρ : ℝ
  γ : ℝ
  ρ_le : ρ ≤ c
  γ_nonneg : 0 ≤ γ
  gauge : IsGField G U
  near : ∀ y ∈ S, boxR (liftSite y) (fun _ ↦ -(6 * (L : ℤ))) (fun _ ↦ 6 * (L : ℤ)) ⊆ X ∧
    LocalGauge G U (boxR (liftSite y) (fun _ ↦ -(6 * (L : ℤ))) (fun _ ↦ 6 * (L : ℤ)))
      ((fine).spacing 0) ((fine).spacing (j + 1)) c
  real : ∀ μ x, A μ x ∈ G.lie
  move : (fine).spacing (j + 1) * ‖A‖ ≤ ρ
  grad : ∀ μ ν x, PlaqIn X μ ν x →
    (fine).spacing (j + 1) ^ 2 * ‖gradU ((fine).spacing 0) U A (μ, ν) x‖ ≤ ρ
  forms : F.IsFormOf G ((fine).spacing 0) U X J
  size : F.IsOfSizeOn (S := fine) U X X (j + 1) β γ

namespace Data

variable {β c : ℝ} (D : ChangeOfBase.Data (h := h) (m := m) (k := k) G β c)

/-- The moved fine field in Supplement `lem:change-of-base`. -/
def moved : Config N Fine := expMul ((fine).spacing 0) D.A D.U

/-- The relative site factors in Supplement `eq:pull-back`. -/
def v (y : Site Coarse) : GLN := siteFactor D.U (((fine).spacing 0 : ℂ) • D.A) (liftSite y) h

/-- The configuration of Supplement `eq:pull-back` before the change of gauge. -/
def V : Config N Coarse := expMul ((coarse).spacing 0)
  (firstMovedField D.U ((fine).spacing 0) D.A) (avg D.U)

/-- The sites of `S` and their neighbours: the sites at which the second entry at a bond
based in `S` reads the coarse forms (Supplement `lem:change-of-base`(iii)). -/
def nbhd : Finset (Site Coarse) :=
  D.S ∪ univ.biUnion fun ν ↦ D.S.image (· + unit _ ν) ∪ D.S.image (· - unit _ ν)

/-- A site of `S` is in the neighbourhood. -/
theorem mem_nbhd {y : Site Coarse} (hy : y ∈ D.S) : y ∈ D.nbhd := mem_union_left _ hy

/-- The next site in a positive direction is in the neighbourhood. -/
theorem add_mem_nbhd {y : Site Coarse} (hy : y ∈ D.S) (ν : Fin 4) : y + unit _ ν ∈ D.nbhd :=
  mem_union_right _ (mem_biUnion.2 ⟨ν, mem_univ ν, mem_union_left _ (mem_image_of_mem _ hy)⟩)

/-- The next site in a negative direction is in the neighbourhood. -/
theorem sub_mem_nbhd {y : Site Coarse} (hy : y ∈ D.S) (ν : Fin 4) : y - unit _ ν ∈ D.nbhd :=
  mem_union_right _ (mem_biUnion.2 ⟨ν, mem_univ ν, mem_union_right _ (mem_image_of_mem _ hy)⟩)

/-- A site of the neighbourhood is a translate by at most `L` fine bonds in each direction. -/
theorem exists_ofs_of_mem_nbhd {z : Site Coarse} (hz : z ∈ D.nbhd) :
    ∃ y ∈ D.S, ∃ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (L : ℤ)) ∧ liftSite z = ofs (liftSite y) w := by
  have hs (ν : Fin 4) (s : ℤ) (hs : |s| = L) (i : Fin 4) :
      |(Pi.single ν s : Fin 4 → ℤ) i| ≤ (L : ℤ) := by
    rw [Pi.single_apply]
    split_ifs
    · exact hs.le
    · exact abs_zero.trans_le (by positivity)
  have hL : |((2 * h + 1 : ℕ) : ℤ)| = (2 * h + 1 : ℕ) := abs_of_nonneg (by positivity)
  rw [nbhd, mem_union, mem_biUnion] at hz
  obtain hz | ⟨ν, -, hz⟩ := hz
  · exact ⟨z, hz, 0, fun i ↦ abs_zero.trans_le (by positivity), (ofs_zero _).symm⟩
  obtain hz | hz := mem_union.1 hz <;> obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
  · exact ⟨y, hy, _, hs ν L hL,
      (SFCov.ofs_up_single h m (k + 1) 0 (Nat.succ_pos k) y ν).symm⟩
  · refine ⟨y, hy, Pi.single ν (-(L : ℤ)), hs ν _ ((abs_neg _).trans hL), ?_⟩
    have e := SFCov.ofs_up_single h m (k + 1) 0 (Nat.succ_pos k) (y - unit _ ν) ν
    rw [sub_add_cancel] at e
    rw [← e, ofs_ofs, ← Pi.single_add, add_neg_cancel, Pi.single_zero, ofs_zero]

/-- The boxes of the averages at the sites of the neighbourhood lie in `X`, and the local
gauge is defined there (Supplement `lem:change-of-base`). -/
theorem near_nbhd {z : Site Coarse} (hz : z ∈ D.nbhd) :
    boxR (liftSite z) (fun _ ↦ -(5 * (L : ℤ))) (fun _ ↦ 5 * (L : ℤ)) ⊆ D.X ∧
      LocalGauge G D.U (boxR (liftSite z) (fun _ ↦ -(5 * (L : ℤ))) (fun _ ↦ 5 * (L : ℤ)))
        ((fine).spacing 0) ((fine).spacing (D.j + 1)) c := by
  obtain ⟨y, hy, w, hw, e⟩ := D.exists_ofs_of_mem_nbhd hz
  have hsub : boxR (liftSite z) (fun _ ↦ -(5 * (L : ℤ))) (fun _ ↦ 5 * (L : ℤ)) ⊆
      boxR (liftSite y) (fun _ ↦ -(6 * (L : ℤ))) (fun _ ↦ 6 * (L : ℤ)) := by
    rintro _ ⟨v, hv, rfl⟩
    rw [e, ofs_ofs]
    refine ⟨w + v, fun i ↦ ?_, rfl⟩
    have h₁ := abs_le.1 (hw i)
    have h₂ := hv i
    simp only [Pi.add_apply] at h₂ ⊢
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  obtain ⟨u, B, hu, hB⟩ := (D.near y hy).2
  exact ⟨hsub.trans (D.near y hy).1, u, B, hu, fun μ x hx hx' ↦ hB μ x (hsub hx) (hsub hx')⟩

/-- The local small-field bound at a coarse bond (Supplement `lem:change-of-base`). -/
theorem plaqBoundHS [NeZero N] {y : Site (nn h m (k + 1) 1)} (hy : y ∈ D.nbhd) (μ : Fin 4) :
    PlaqBoundHS D.U (boxR (liftSite y) (loD h) (hiD h μ μ)) (4 * c) := by
  refine ((D.near_nbhd hy).2.plaqBoundHS ((fine).spacing_pos 0)
    ((fine).spacing_monotone (Nat.zero_le _))).mono ?_ le_rfl
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨z, fun i ↦ ?_, rfl⟩
  have hi := hz i
  simp only [loD, hiD] at hi
  dsimp only
  split_ifs at hi <;> omega

/-- The change of gauge in Supplement `lem:change-of-base`(i), at one bond. -/
theorem gauge_eq {y : Site (nn h m (k + 1) 1)} {μ : Fin 4} {C₂ C₃ : ℝ}
    (H : MovedAverageAt G D.U ((fine).spacing 0) ((fine).spacing (D.j + 1)) D.A μ y C₂ C₃) :
    avg D.moved μ y = D.V.gauge D.v μ y := by
  have ha : (coarse).spacing 0 = (L : ℝ) * (fine).spacing 0 := by
    rw [show (coarse).spacing 0 = (fine).spacing 1 by
      simp only [Scales.spacing, grid, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
      congr 1
      ring]
    exact (fine).spacing_succ 0
  have e := H.move
  rw [cPlus_up (Nat.succ_pos k)] at e
  rw [moved, RetainedSmallField.SignedPerm.expMul_eq_moveC, Config.gauge, V]
  simp only [expMul, ha, Complex.ofReal_mul, Complex.ofReal_natCast, mul_smul, ← mul_assoc]
  simp only [mul_smul] at e
  exact e

/-- The run A forms read at the new base (Supplement `lem:change-of-base`(iii)). -/
def movedForms : SecondEntryForms N Coarse :=
  averageForms D.moved (D.F.withConfig ((fine).spacing 0) D.moved D.X D.J)

/-- Supplement `lem:change-of-base`(iii). The last three identities give the
quadruple of Core `lem:activity-term`(b), with its third form read at `V`. -/
def Comparison (C : ℝ) : Prop :=
  ∃ (Δ : SecondEntryForms N Coarse) (Jv : Form1 N Coarse),
    Δ.IsFormOf G ((coarse).spacing 0) (avg D.U) univ
      (fun b ↦ Δ.secondEntry ((coarse).spacing 0) (avg D.U) b.1.1 b.1.2) ∧
    Δ.IsOfSizeOn (S := coarse) (avg D.U) univ univ D.j β
      (C * ((coarse).spacing 0 / (coarse).spacing D.j) ^ min β (1 - β) * D.ρ * D.γ) ∧
    ∀ y ∈ D.S, ∀ μ,
      D.movedForms.secondEntry ((coarse).spacing 0) (avg D.moved) μ y = Ad (D.v y) (Jv μ y) ∧
      Jv μ y - (averageForms D.U D.F).secondEntry ((coarse).spacing 0) (avg D.U) μ y =
        Δ.secondEntry ((coarse).spacing 0) (avg D.U) μ y ∧
      (∀ ν, D.movedForms.K μ ν y = Ad (D.v y) ((averageForms D.U D.F + Δ).K μ ν y)) ∧
      D.movedForms.ψ y = Ad (D.v y) ((averageForms D.U D.F + Δ).ψ y) ∧
      D.movedForms.p μ y = Ad (D.v y) (((averageForms D.U D.F + Δ).withConfig
        ((coarse).spacing 0) D.V univ (fun b ↦ Jv b.1.1 b.1.2)).p μ y)

end Data

/-- Supplement `lem:change-of-base`(i) uniformly below a positive radius, at the sites of `S`
and their neighbours. -/
theorem exists_average_nbhd [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    (h : ℕ) [NeZero h] :
    ∃ d C₁ : ℝ, 0 < d ∧ 0 ≤ C₁ ∧ ∀ {c β : ℝ}, 0 < c → c ≤ d →
      ∀ {m k : ℕ} [NeZero m] (D : Data (h := h) (m := m) (k := k) G β c),
      ∀ y ∈ D.nbhd, D.v y ∈ G.carrier ∧
        ‖(D.v y : Mat) - 1‖ ≤ C₁ * (grid h m (k + 1)).spacing 0 * ‖D.A‖ ∧
        ∀ μ, firstAverage (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) D.moved μ y =
          D.V.gauge D.v μ y := by
  obtain ⟨d, C₁, hd, hC₁, H⟩ := exists_siteFactor_bound (N := N) h
  obtain ⟨b, C₂, C₃, hb, -, -, M⟩ := exists_movedAverageAt G hG h (NeZero.pos h)
  refine ⟨min d b / 4, C₁, by positivity, hC₁, ?_⟩
  intro c β hc hc' m k _ D y hy
  have hd' : 4 * c ≤ d := by linarith [min_le_left d b]
  have hb' : 4 * c ≤ b := by linarith [min_le_right d b]
  have ha := (grid h m (k + 1)).spacing_pos 0
  have ht := (grid h m (k + 1)).spacing_pos (D.j + 1)
  have hm : 1 ≤ m + k := by have := NeZero.pos m; omega
  have hA : ‖((grid h m (k + 1)).spacing 0 : ℂ) • D.A‖ < 4 * c := by
    rw [norm_smul, norm_real, Real.norm_of_nonneg ha.le]
    exact (mul_le_mul_of_nonneg_right ((grid h m (k + 1)).spacing_monotone (Nat.zero_le _))
      (norm_nonneg _)).trans_lt (D.move.trans_lt (D.ρ_le.trans_lt (by linarith)))
  have hmoved (μ : Fin 4) := M hm D.U D.gauge _ _ (D.plaqBoundHS hy μ) hb' _ _ ha ht D.A
    (hA.trans_le hb') μ y (Set.Subset.refl _)
  have hn : 4 * h + 4 ≤ nn h m (k + 1) 0 := by
    simpa only [nn, Nat.sub_zero, Nat.add_assoc] using
      four_mul_add_four_le_nn (NeZero.pos h) hm (Nat.succ_pos 0)
  have hleft := (H hn D.U D.gauge.gauge _ 0
    ((D.plaqBoundHS hy 0).mono (Set.Subset.refl _) hd') _ (hA.trans_le hd') false).2
  have h₀ := ((hmoved 0).real D.real).2.1
  simp only [endW, Bool.false_eq_true, ite_false, ofs_zero, norm_smul, norm_real,
    Real.norm_of_nonneg ha.le, ← mul_assoc] at hleft
  exact ⟨h₀, hleft (G.unitary _ h₀), fun μ ↦ D.gauge_eq (hmoved μ)⟩

/-- Supplement `lem:change-of-base`(i) uniformly below a positive radius. -/
theorem exists_average [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    (h : ℕ) [NeZero h] :
    ∃ d C₁ : ℝ, 0 < d ∧ 0 ≤ C₁ ∧ ∀ {c β : ℝ}, 0 < c → c ≤ d →
      ∀ {m k : ℕ} [NeZero m] (D : Data (h := h) (m := m) (k := k) G β c),
      ∀ y ∈ D.S, D.v y ∈ G.carrier ∧
        ‖(D.v y : Mat) - 1‖ ≤ C₁ * (grid h m (k + 1)).spacing 0 * ‖D.A‖ ∧
        ∀ μ, D.v (y + unit _ μ) ∈ G.carrier ∧
          ‖(D.v (y + unit _ μ) : Mat) - 1‖ ≤ C₁ * (grid h m (k + 1)).spacing 0 * ‖D.A‖ ∧
          firstAverage (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) D.moved μ y = D.V.gauge D.v μ y := by
  obtain ⟨d, C₁, hd, hC₁, H⟩ := exists_average_nbhd G hG h
  refine ⟨d, C₁, hd, hC₁, fun hc hc' _ _ _ D y hy ↦ ?_⟩
  obtain ⟨h₀, h₁, h₂⟩ := H hc hc' D y (D.mem_nbhd hy)
  exact ⟨h₀, h₁, fun μ ↦ ⟨(H hc hc' D _ (D.add_mem_nbhd hy μ)).1,
    (H hc hc' D _ (D.add_mem_nbhd hy μ)).2.1, h₂ μ⟩⟩

end ChangeOfBase

end CoreLean.WilsonLoop
