module

public import CoreLean.WilsonLoop.Core.LayerBoundsOn

/-!
# The explicit conditions for the twisted pairs

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) `lem:membership-twist`: the transform of a pair of
several scales by a complex gauge transformation `s = e^{iλ}`, for `λ` close to zero with its
differences, satisfies the explicit conditions (E1), (E3), (E4) of `def:evaluation-pairs` with the
same gauge field `U` and with bounds which exceed those of the pair by a multiple of the size of
`λ`.

## Main definitions

* `LayerBounds.twist bd μ`: the bounds `(1 + C_tw μ_i) bd` for the plaquettes and the second entry,
  `bd + C_tw μ_i` for the form, and the radii of `bd` for the gauges on the cubes; `C_tw = 2¹⁴`.
* `IsTwistableOn C βd T i b m q U A' F lam`: the hypotheses of the lemma at the sites of a set `T`.

## Main statements

* `IsTwistableOn.gauge_U`, `.isFieldOfSizeOn`, `.hasLayerBoundsOn`: the lemma at the sites of `T`,
  without (E2).
* `twistField_spec_of_hasLayerBoundsOn`: part (i) on all layers without (E2).
* `IsLayerPairRep.twistField_spec`: its specialisation to a pair of several scales.
* `HasLayerBoundsOn.pow_mul_norm_gaugeDefect_le` and `IsLayerPairRep.pow_mul_norm_gaugeDefect_le`
  bound the remainder `r` in part (ii) on a set of first sites and on a whole layer.
* `IsLayerPairRep.twist`: the part (ii), for all the conditions of `IsLayerPairRep`.
* `IsLayerPairRep.twist_of_forall_mem`: the same with bounds of the pair and of `λ` which depend on
  the site.
* `hs_plaq_gauge_expU_sub_one_le`: (E1) at one plaquette.

## Implementation notes

`IsLayerPairRep` contains (E2), the gauges on the cubes, which the Core does not assume in the
lemma.  (E2) speaks of the gauge field `U` alone, and `U` and the radii are not changed; so it
passes to the transform as it is.  The statements for `IsTwistableOn` do not use it.

## References

* Core `lem:membership-twist`, `eq:twist-size`, `def:evaluation-pairs`, `def:pair-space-layers`.
-/

@[expose] public section

open Finset Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticePaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The bounds of the transform of a pair by `s = e^{iλ}`** (Core `lem:membership-twist`(ii)),
with the numbers `μ_i` of `λ` and `C_tw = 2¹⁴`. -/
def LayerBounds.twist (bd : LayerBounds) (μ : ℕ → ℝ) : LayerBounds where
  plaq i := (1 + 2 ^ 14 * μ i) * bd.plaq i
  size i := (1 + 2 ^ 14 * μ i) * bd.size i
  box := bd.box
  form i := bd.form i + 2 ^ 14 * μ i

/-- **(E1) of the twisted configuration at a plaquette** (Core `lem:membership-twist`(ii)): the
plaquettes of `𝐔^s` are the conjugates by `s` of those of `𝐔`, so that their distances from `1` grow
at most by the factor `1 + 6 ‖λ(x)‖`. -/
theorem hs_plaq_gauge_expU_sub_one_le {n : ℕ} [NeZero n] {X : Finset (Site n)} (q : PairOn N X)
    (lam : Form0 N n) {x : Site n} {μ ν : Fin 4} (hx : ‖lam x‖ ≤ 1 / 32)
    (hp : plaqCorners x μ ν ⊆ X) :
    hs (((plaq (q.gauge fun x ↦ expU (I • lam x)).toConfig μ ν x : GLN) : Mat) - 1) ≤
      (1 + 6 * ‖lam x‖) * hs (((plaq q.toConfig μ ν x : GLN) : Mat) - 1) := by
  rw [plaq_congr_of_bondsIn (PairOn.eqOnBondsIn_toConfig_gauge q _) hp, plaq_gauge_sub_one]
  exact hs_Ad_expU_le hx _

section Pair

variable {C : CubeSystem} {G : GaugeGroup N} {βd Br : ℝ} {Ω : ℕ → Finset (Site C.size)}
  {i j : ℕ} {X T : Finset (Site C.size)} {bd bd' b : LayerBounds} {q : PairOn N X}
  {U : SupportField G X} {A' : Form1 N C.size} {F : SecondEntryForms N C.size} {m : ℝ} {μ : ℕ → ℝ}
  {lam : Form0 N C.size}

/-! ### One part of a layer -/

/-- **The hypotheses of `lem:membership-twist` at the sites of `T`**: the conditions (E1), (E3) and
(E4) with the bounds `b`, for a bound of the form which is at most `1/64`, and `eq:twist-size` near
`T` with a number `m ∈ [0, 1/128]`. -/
structure IsTwistableOn (C : CubeSystem) {G : GaugeGroup N} (βd : ℝ) {X : Finset (Site C.size)}
    (T : Finset (Site C.size)) (i : ℕ) (b : LayerBounds) (m : ℝ) (q : PairOn N X)
    (U : SupportField G X) (A' : Form1 N C.size) (F : SecondEntryForms N C.size)
    (lam : Form0 N C.size) : Prop where
  /-- (E1), (E3) and (E4) at the sites of `T`. -/
  bounds : HasLayerBoundsOn C βd T i b q U A' F
  /-- The bound of the form is at most `1/64`. -/
  form_le : b.form i ≤ 1 / 64
  /-- `0 ≤ m`. -/
  nonneg : 0 ≤ m
  /-- `m ≤ 1/128`. -/
  le_one_div_128 : m ≤ 1 / 128
  /-- `eq:twist-size` near `T`. -/
  twistSize : IsTwistOfSize C.toScales (U.extend 1).toConfig X T i m lam

namespace IsTwistableOn

/-- The gauge field of a pair, continued by `1`, has its values in `G`. -/
private theorem isGField (U : SupportField G X) : LatticeKappa.IsGField G (U.extend 1).toConfig :=
  fun κ y ↦ (U.extend 1 κ y).2

/-- The two values of `λ` at a bond are small, the second one with the transport of the pair. -/
theorem norm_le (h : IsTwistableOn C βd T i b m q U A' F lam)
    (hq : ∀ b ∈ bondsIn X, q.toConfig b.1 b.2 =
      expU ((I * C.spacing 0) • A' b.1 b.2) * (U.extend 1).toConfig b.1 b.2)
    {c : Fin 4 × Site C.size} (hc : c ∈ bondsIn X) (hcT : c.2 ∈ T) : ‖lam c.2‖ ≤ 1 / 48 ∧
      ‖Ad (q.toConfig c.1 c.2) (lam (c.2 + unit _ c.1))‖ ≤ 1 / 48 := by
  have h1 := h.twistSize.norm_le_self (mem_bondsIn.1 hc).1 hcT
  exact ⟨h1.trans (h.le_one_div_128.trans (by norm_num)),
    (spacing_zero_mul_norm_twistField_le (hq c hc) h.le_one_div_128 h1
      (h.twistSize.mul_norm_D0_le_self hc hcT)
      ((h.bounds.field.A_le c hc hcT).trans (h.form_le.trans (by norm_num)))).2⟩

/-- **`𝐔^s = e^{ia₀𝐀}𝐔`** at a bond which begins in `T` (Core `lem:membership-twist`(i)). -/
theorem gauge_U (h : IsTwistableOn C βd T i b m q U A' F lam)
    (hq : ∀ b ∈ bondsIn X, q.toConfig b.1 b.2 =
      expU ((I * C.spacing 0) • A' b.1 b.2) * (U.extend 1).toConfig b.1 b.2)
    (c : bondsIn X) (hcT : c.1.2 ∈ T) : (q.gauge fun x ↦ expU (I • lam x)).U c =
      expU ((I * C.spacing 0) • twistField (C.spacing 0) q.toConfig lam c.1.1 c.1.2) * q.U c := by
  obtain ⟨h1, h2⟩ := h.norm_le hq c.2 hcT
  rw [PairOn.gauge_U, ← PairOn.toConfig_of_mem q c.2, expU_twistField_mul (C.spacing_pos 0).ne'
    (by linarith [Real.log_two_gt_d9])]

/-- `𝐀` has its values in `𝔤^c` at the bonds which begin in `T`. -/
theorem twistField_mem (h : IsTwistableOn C βd T i b m q U A' F lam)
    (hq : ∀ b ∈ bondsIn X, q.toConfig b.1 b.2 =
      expU ((I * C.spacing 0) • A' b.1 b.2) * (U.extend 1).toConfig b.1 b.2)
    (hG : G.LieInput) (hA' : ∀ b ∈ bondsIn X, A' b.1 b.2 ∈ G.lieC)
    (hlamC : ∀ x ∈ X, lam x ∈ G.lieC) {c : Fin 4 × Site C.size} (hc : c ∈ bondsIn X)
    (hcT : c.2 ∈ T) : twistField (C.spacing 0) q.toConfig lam c.1 c.2 ∈ G.lieC := by
  obtain ⟨h1, h2⟩ := h.norm_le hq hc hcT
  obtain ⟨hx, hxμ⟩ := mem_bondsIn.1 hc
  refine twistField_mem_lieC hG (hlamC _ hx) ?_ (by linarith)
  rw [hq c hc, Ad_mul, mul_smul]
  exact GaugeGroup.Ad_expU_mem hG ((GaugeGroup.lieCSubmodule hG).smul_mem _ (hA' c hc))
    (GaugeGroup.Ad_mem_lieC_of_mem (isGField U _ _) (hlamC _ hxμ))

/-- **The size of `𝐀` on `T`** (Core `lem:membership-twist`(i)): at most `C_tw m`, with
`C_tw = 2¹⁴`. -/
theorem isFieldOfSizeOn (h : IsTwistableOn C βd T i b m q U A' F lam)
    (hq : ∀ b ∈ bondsIn X, q.toConfig b.1 b.2 =
      expU ((I * C.spacing 0) • A' b.1 b.2) * (U.extend 1).toConfig b.1 b.2) :
    IsFieldOfSizeOn C.toScales (U.extend 1).toConfig X T i (2 ^ 14 * m)
      (twistField (C.spacing 0) q.toConfig lam) :=
  (isFieldOfSizeOn_twistField (isGField U) hq h.bounds.field h.form_le h.nonneg h.le_one_div_128
    h.twistSize).mono_const (by linarith [h.nonneg])

/-- `a₀‖𝐀‖ ≤ 1/32` at the bonds which begin in `T`. -/
theorem mul_norm_twistField_le (h : IsTwistableOn C βd T i b m q U A' F lam)
    (hq : ∀ b ∈ bondsIn X, q.toConfig b.1 b.2 =
      expU ((I * C.spacing 0) • A' b.1 b.2) * (U.extend 1).toConfig b.1 b.2)
    {c : Fin 4 × Site C.size} (hc : c ∈ bondsIn X) (hcT : c.2 ∈ T) :
    C.spacing 0 * ‖twistField (C.spacing 0) q.toConfig lam c.1 c.2‖ ≤ 1 / 32 :=
  (mul_le_mul_of_nonneg_right (C.spacing_monotone (Nat.zero_le i)) (norm_nonneg _)).trans
    ((spacing_mul_norm_twistField_le hq h.bounds.field (h.form_le.trans (by norm_num))
      h.le_one_div_128 h.twistSize hc hcT).trans (by linarith [h.le_one_div_128]))

/-- **The product `e^{ia₀𝐀}e^{ia₀A'} = e^{ia₀A''}`** at a bond which begins in `T`, with `A''` in
`𝔤^c`. -/
theorem expU_movedForm [NeZero N] (h : IsTwistableOn C βd T i b m q U A' F lam)
    (hq : ∀ b ∈ bondsIn X, q.toConfig b.1 b.2 =
      expU ((I * C.spacing 0) • A' b.1 b.2) * (U.extend 1).toConfig b.1 b.2)
    (hG : G.LieInput) (hA' : ∀ b ∈ bondsIn X, A' b.1 b.2 ∈ G.lieC)
    (hlamC : ∀ x ∈ X, lam x ∈ G.lieC) {c : Fin 4 × Site C.size} (hc : c ∈ bondsIn X)
    (hcT : c.2 ∈ T) :
    expU ((I * C.spacing 0) •
        movedForm (C.spacing 0) (twistField (C.spacing 0) q.toConfig lam) A' c.1 c.2) =
      expU ((I * C.spacing 0) • twistField (C.spacing 0) q.toConfig lam c.1 c.2) *
        expU ((I * C.spacing 0) • A' c.1 c.2) ∧
    movedForm (C.spacing 0) (twistField (C.spacing 0) q.toConfig lam) A' c.1 c.2 ∈ G.lieC := by
  have h0i := C.spacing_monotone (Nat.zero_le i)
  have h1 : C.spacing i * ‖A' c.1 c.2‖ ≤ 1 / 32 :=
    (h.bounds.field.A_le c hc hcT).trans (h.form_le.trans (by norm_num))
  have h3 := RetainedSmallField.psi_bond hG (C.spacing_pos 0)
    (h.mul_norm_twistField_le hq hc hcT)
    ((mul_le_mul_of_nonneg_right h0i (norm_nonneg _)).trans h1)
    (h.twistField_mem hq hG hA' hlamC hc hcT) (hA' c hc)
  exact ⟨h3.1, h3.2.1⟩

/-- **The explicit conditions of the transform on a part of a layer** (Core
`lem:membership-twist`(ii)): (E1), (E3) and (E4) at the sites of `T`, with the bounds
`(1 + C_tw m) b` and `b + C_tw m`, the same gauge field `U`, the form `A''` and the forms `Ad_s K`,
`Ad_s ψ`, `Ad_s p + r`. -/
theorem hasLayerBoundsOn [NeZero N] (h : IsTwistableOn C βd T i b m q U A' F lam)
    (hq : ∀ b ∈ bondsIn X, q.toConfig b.1 b.2 =
      expU ((I * C.spacing 0) • A' b.1 b.2) * (U.extend 1).toConfig b.1 b.2)
    (hTX : T ⊆ X) (hi : i ≤ C.k) (hβ₀ : 0 ≤ βd) (hβ : βd ≤ 1) :
    HasLayerBoundsOn C βd T i (b.twist fun _ ↦ m) (q.gauge fun x ↦ expU (I • lam x)) U
      (movedForm (C.spacing 0) (twistField (C.spacing 0) q.toConfig lam) A')
      (F.twist (C.spacing 0 : ℂ) (U.extend 1).toConfig fun x ↦ expU (I • lam x)) := by
  have hm := h.nonneg
  have near {x : Site C.size} (hx : x ∈ T) : ‖lam x‖ ≤ m := h.twistSize.norm_le_self (hTX hx) hx
  have grow {c b : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) : (1 + 6 * m) * c ≤ (1 + 2 ^ 14 * m) * b := by
    gcongr
    norm_num
  refine ⟨fun x hx κ ν hκν hp ↦ ?_, fun x hx κ ν hκν hp ↦ ?_, ?_, ?_⟩
  · have h1 := h.bounds.plaq_le x hx κ ν hκν hp
    have h3 : (0 : ℝ) ≤ plaqDev (U.extend 1) (x, κ, ν) := NNReal.coe_nonneg _
    have h2 := grow h3 h1
    simp only [LayerBounds.twist]
    nlinarith
  · have h1 := h.bounds.plaq_pair_le x hx κ ν hκν hp
    refine (hs_plaq_gauge_expU_sub_one_le q lam
      ((near hx).trans (h.le_one_div_128.trans (by norm_num))) hp).trans ?_
    refine le_trans ?_ ((grow (hs_nonneg _) h1).trans_eq (mul_assoc _ _ _).symm)
    gcongr
    · exact hs_nonneg _
    · exact near hx
  · refine (isFieldOfSizeOn_movedForm_twistField (isGField U) hq h.bounds.field h.form_le hm
      h.le_one_div_128 h.twistSize).mono_const ?_
    simp only [LayerBounds.twist]
    linarith
  · refine .of_forall_mem fun x hx ↦ ⟨_, hx, (h.bounds.size.twist (isGField U) hTX hi hβ₀ hβ
      h.le_one_div_128 h.twistSize).mono_const ?_⟩
    have h2 := h.bounds.size.nonneg hx (hTX hx)
    simp only [LayerBounds.twist]
    gcongr
    norm_num

end IsTwistableOn

/-- **The gauge defect at a bond beginning in `T`** (Core, `lem:membership-twist`(ii)).
The bound on the forms at these first sites suffices, even when the other end lies outside
`T`. The factor `64` comes from the estimate on the second entry alone. -/
theorem HasLayerBoundsOn.pow_mul_norm_gaugeDefect_le [NeZero N]
    (h : HasLayerBoundsOn C βd T i b q U A' F) (hβ : 0 ≤ βd) (hm : m ≤ 1 / 128)
    (hlam : IsTwistOfSize C.toScales (U.extend 1).toConfig X T i m lam)
    {c : Fin 4 × Site C.size} (hc : c ∈ innerBondsIn X) (hx : c.2 ∈ T) :
    C.spacing i ^ 3 * ‖F.gaugeDefect (C.spacing 0 : ℂ) (U.extend 1).toConfig
      (fun x ↦ expU (I • lam x)) c.1 c.2‖ ≤ 64 * m * b.size i :=
  h.size.pow_mul_norm_gaugeDefect_le (IsTwistableOn.isGField U) hβ hm hlam hc hx

/-! ### The pairs of several scales -/

namespace IsLayerPairRep

/-- `𝐔 = e^{ia₀A'} U` on the bonds of `X`, for the configurations of the torus. -/
theorem toConfig_eq (h : IsLayerPairRep C G βd Br Ω j bd q U A' F) :
    ∀ b ∈ bondsIn X, q.toConfig b.1 b.2 =
      expU ((I * C.spacing 0) • A' b.1 b.2) * (U.extend 1).toConfig b.1 b.2 := fun b hb ↦ by
  rw [PairOn.toConfig_of_mem q hb, h.eq, GField.toConfig_apply, SupportField.extend_of_mem 1 U hb]

end IsLayerPairRep

/-- A site of `X ⊆ Ω₀` lies in a layer of the decreasing sequence `Ω`
(Core, `def:pair-space-layers`, the pointwise form of `biUnion_layerOf`). -/
theorem exists_mem_layerOf {n : ℕ} {Ω : ℕ → Finset (Site n)} {X : Finset (Site n)} {j : ℕ}
    (hΩ : Antitone Ω) (hX : X ⊆ Ω 0) {x : Site n} (hx : x ∈ X) :
    ∃ i ≤ j, x ∈ layerOf Ω j X i := by
  have h : x ∈ X ∩ Ω 0 := mem_inter.2 ⟨hx, hX hx⟩
  rw [← biUnion_layerOf hΩ j] at h
  simpa only [mem_biUnion, mem_range, Nat.lt_succ_iff] using h

/-- **The field of the transform** (Core `lem:membership-twist`(i)) without the gauges of (E2).
The field `𝐀 = twistField a₀ 𝐔 λ`, a holomorphic function of `λ` and `A'` (`analyticAt_twistField`),
has `𝐔^s = e^{ia₀𝐀}𝐔` and values in `𝔤^c` on the bonds of `X`, and `a_i ‖𝐀‖`, `a_i² ‖∇_U 𝐀‖` are at
most `C_tw μ_i` on the layers, `C_tw = 2¹⁴`. -/
theorem twistField_spec_of_hasLayerBoundsOn
    (hq : ∀ b ∈ bondsIn X, q.toConfig b.1 b.2 =
      expU ((I * C.spacing 0) • A' b.1 b.2) * (U.extend 1).toConfig b.1 b.2)
    (hA' : ∀ b ∈ bondsIn X, A' b.1 b.2 ∈ G.lieC)
    (hbds : ∀ i ≤ j, HasLayerBoundsOn C βd (layerOf Ω j X i) i bd q U A' F) (hG : G.LieInput)
    (hΩ : Antitone Ω) (hX : X ⊆ Ω 0) (hf : ∀ i ≤ j, bd.form i ≤ 1 / 64)
    (hμ₀ : ∀ i ≤ j, 0 ≤ μ i) (hμ : ∀ i ≤ j, μ i ≤ 1 / 128) (hlamC : ∀ x ∈ X, lam x ∈ G.lieC)
    (hlam : ∀ i ≤ j,
      IsTwistOfSize C.toScales (U.extend 1).toConfig X (layerOf Ω j X i) i (μ i) lam) :
    (∀ b : bondsIn X, (q.gauge fun x ↦ expU (I • lam x)).U b =
        expU ((I * C.spacing 0) • twistField (C.spacing 0) q.toConfig lam b.1.1 b.1.2) * q.U b) ∧
      (∀ b ∈ bondsIn X, twistField (C.spacing 0) q.toConfig lam b.1 b.2 ∈ G.lieC) ∧
      ∀ i ≤ j, IsFieldOfSizeOn C.toScales (U.extend 1).toConfig X (layerOf Ω j X i) i
        (2 ^ 14 * μ i) (twistField (C.spacing 0) q.toConfig lam) := by
  have key (i : ℕ) (hi : i ≤ j) : IsTwistableOn C βd (layerOf Ω j X i) i bd (μ i) q U A' F lam :=
    ⟨hbds i hi, hf i hi, hμ₀ i hi, hμ i hi, hlam i hi⟩
  refine ⟨fun b ↦ ?_, fun b hb ↦ ?_, fun i hi ↦ (key i hi).isFieldOfSizeOn hq⟩
  · obtain ⟨i, hi, hx⟩ := exists_mem_layerOf (j := j) hΩ hX (mem_bondsIn.1 b.2).1
    exact (key i hi).gauge_U hq b hx
  · obtain ⟨i, hi, hx⟩ := exists_mem_layerOf (j := j) hΩ hX (mem_bondsIn.1 hb).1
    exact (key i hi).twistField_mem hq hG hA' hlamC hb hx

namespace IsLayerPairRep

/-- Core `lem:membership-twist`(i) for a pair with all the explicit conditions. -/
theorem twistField_spec (h : IsLayerPairRep C G βd Br Ω j bd q U A' F) (hG : G.LieInput)
    (hΩ : Antitone Ω) (hX : X ⊆ Ω 0) (hf : ∀ i ≤ j, bd.form i ≤ 1 / 64)
    (hμ₀ : ∀ i ≤ j, 0 ≤ μ i) (hμ : ∀ i ≤ j, μ i ≤ 1 / 128) (hlamC : ∀ x ∈ X, lam x ∈ G.lieC)
    (hlam : ∀ i ≤ j,
      IsTwistOfSize C.toScales (U.extend 1).toConfig X (layerOf Ω j X i) i (μ i) lam) :
    (∀ b : bondsIn X, (q.gauge fun x ↦ expU (I • lam x)).U b =
        expU ((I * C.spacing 0) • twistField (C.spacing 0) q.toConfig lam b.1.1 b.1.2) * q.U b) ∧
      (∀ b ∈ bondsIn X, twistField (C.spacing 0) q.toConfig lam b.1 b.2 ∈ G.lieC) ∧
      ∀ i ≤ j, IsFieldOfSizeOn C.toScales (U.extend 1).toConfig X (layerOf Ω j X i) i
        (2 ^ 14 * μ i) (twistField (C.spacing 0) q.toConfig lam) :=
  twistField_spec_of_hasLayerBoundsOn h.toConfig_eq h.form_mem (fun _ ↦ h.hasLayerBoundsOn)
    hG hΩ hX hf hμ₀ hμ hlamC hlam

/-- **The remainder `r` on a layer** (Core `lem:membership-twist`(ii)). At an interior bond
beginning in `X_i`, the defect in the transformed second entry satisfies
`a_i³ ‖r‖ ≤ C_tw μ_i d_i ρ_{0,i} / C_J`, with `C_tw = 2¹⁴` and `bd.size i = d_i ρ_{0,i} / C_J`. -/
theorem pow_mul_norm_gaugeDefect_le [NeZero N] (h : IsLayerPairRep C G βd Br Ω j bd q U A' F)
    (hi : i ≤ j) (hβ : 0 ≤ βd) (hμ : μ i ≤ 1 / 128)
    (hlam : IsTwistOfSize C.toScales (U.extend 1).toConfig X (layerOf Ω j X i) i (μ i) lam)
    {c : Fin 4 × Site C.size} (hc : c ∈ innerBondsIn X) (hx : c.2 ∈ layerOf Ω j X i) :
    C.spacing i ^ 3 * ‖F.gaugeDefect (C.spacing 0 : ℂ) (U.extend 1).toConfig
      (fun x ↦ expU (I • lam x)) c.1 c.2‖ ≤ 2 ^ 14 * μ i * bd.size i := by
  have hxX := layerOf_subset Ω j X i hx
  have hm := (norm_nonneg _).trans (hlam.norm_le_self hxX hx)
  have hb := h.hasLayerBoundsOn hi
  have hs := hb.size.nonneg hx hxX
  refine (hb.pow_mul_norm_gaugeDefect_le hβ hμ hlam hc hx).trans ?_
  gcongr
  norm_num

/-- **The explicit conditions for the twisted pairs, with bounds which depend on the site** (the
form of Core `lem:membership-twist`(ii) which the proof of `prop:lumped-rotations` uses): the
transform of a pair of several scales by `s = e^{iλ}` satisfies the conditions with the bounds
`bd'`, if each site of the layer `i` lies in a set `T` on which the pair has bounds `b` and `λ` a
number `m` such that `(1 + C_tw m) b` and `b + C_tw m` are at most the bounds of `bd'` of the index
`i`.  The radii of the gauges on the cubes are those of the pair. -/
theorem twist_of_forall_mem [NeZero N] (h : IsLayerPairRep C G βd Br Ω j bd q U A' F)
    (hG : G.LieInput) (hj : j ≤ C.k) (hβ₀ : 0 ≤ βd) (hβ : βd ≤ 1) (hΩ : Antitone Ω)
    (hX : X ⊆ Ω 0) (hlamC : ∀ x ∈ X, lam x ∈ G.lieC) (hbox : bd'.box = bd.box)
    (hT : ∀ i ≤ j, ∀ x ∈ layerOf Ω j X i, ∃ T b m, x ∈ T ∧ T ⊆ X ∧
      IsTwistableOn C βd T i b m q U A' F lam ∧ (b.twist fun _ ↦ m).LeAt i bd') :
    IsLayerPairRep C G βd Br Ω j bd' (q.gauge fun x ↦ expU (I • lam x)) U
      (movedForm (C.spacing 0) (twistField (C.spacing 0) q.toConfig lam) A')
      (F.twist (C.spacing 0 : ℂ) (U.extend 1).toConfig fun x ↦ expU (I • lam x)) := by
  have hU : LatticeKappa.IsGField G (U.extend 1).toConfig := fun κ y ↦ (U.extend 1 κ y).2
  have bond {c : Fin 4 × Site C.size} (hc : c ∈ bondsIn X) : ∃ i T b m, c.2 ∈ T ∧
      IsTwistableOn C βd T i b m q U A' F lam :=
    let ⟨i, hi, hx⟩ := exists_mem_layerOf (j := j) hΩ hX (mem_bondsIn.1 hc).1
    let ⟨T, b, m, hxT, _, h', _⟩ := hT i hi c.2 hx
    ⟨i, T, b, m, hxT, h'⟩
  have key (i : ℕ) (hi : i ≤ j) := HasLayerBoundsOn.of_forall_mem (T := layerOf Ω j X i)
    fun x hx ↦ let ⟨T, _, _, hxT, hTX, h', hb⟩ := hT i hi x hx
      ⟨T, hxT, (h'.hasLayerBoundsOn h.toConfig_eq hTX (hi.trans hj) hβ₀ hβ).mono_const hb⟩
  exact
  { toHasLayerGauges := hbox ▸ h.toHasLayerGauges
    eq := fun c ↦ by
      obtain ⟨_, _, _, _, hcT, h'⟩ := bond c.2
      rw [h'.gauge_U h.toConfig_eq c hcT, h.eq c, ← mul_assoc,
        (h'.expU_movedForm h.toConfig_eq hG h.form_mem hlamC c.2 hcT).1]
    forms := h.forms.twist hG hU hlamC
    J_mem := fun c ↦ GaugeGroup.Ad_expU_mem hG (hlamC _ (mem_bondsIn.1 c.2).1) (h.J_mem c)
    plaq_le := fun i hi x κ ν hκν hp hx ↦ (key i hi).plaq_le x hx κ ν hκν hp
    plaq_pair_le := fun i hi x κ ν hκν hp hx ↦ (key i hi).plaq_pair_le x hx κ ν hκν hp
    size := fun i hi ↦ (key i hi).size
    form_mem := fun c hc ↦
      have ⟨_, _, _, _, hcT, h'⟩ := bond hc
      (h'.expU_movedForm h.toConfig_eq hG h.form_mem hlamC hc hcT).2
    form_le := fun i hi ↦ (key i hi).field.A_le
    grad_le := fun i hi ↦ (key i hi).field.grad_le }

/-- **The explicit conditions for the twisted pairs** (Core `lem:membership-twist`(ii)): the
transform `(𝐔^s, Ad_s 𝐉)` of a pair of several scales by `s = e^{iλ}` satisfies the conditions with
the bounds `bd.twist μ`, the same gauge field `U`, the form `A''` with
`e^{ia₀A''} = e^{ia₀𝐀}e^{ia₀A'}`, and the forms `Ad_s K`, `Ad_s ψ`, `Ad_s p + r` of the second
entry. -/
theorem twist [NeZero N] (h : IsLayerPairRep C G βd Br Ω j bd q U A' F) (hG : G.LieInput)
    (hj : j ≤ C.k) (hβ₀ : 0 ≤ βd) (hβ : βd ≤ 1) (hΩ : Antitone Ω) (hX : X ⊆ Ω 0)
    (hf : ∀ i ≤ j, bd.form i ≤ 1 / 64) (hμ₀ : ∀ i ≤ j, 0 ≤ μ i) (hμ : ∀ i ≤ j, μ i ≤ 1 / 128)
    (hlamC : ∀ x ∈ X, lam x ∈ G.lieC)
    (hlam : ∀ i ≤ j,
      IsTwistOfSize C.toScales (U.extend 1).toConfig X (layerOf Ω j X i) i (μ i) lam) :
    IsLayerPairRep C G βd Br Ω j (bd.twist μ) (q.gauge fun x ↦ expU (I • lam x)) U
      (movedForm (C.spacing 0) (twistField (C.spacing 0) q.toConfig lam) A')
      (F.twist (C.spacing 0 : ℂ) (U.extend 1).toConfig fun x ↦ expU (I • lam x)) :=
  h.twist_of_forall_mem hG hj hβ₀ hβ hΩ hX hlamC rfl fun i hi _ hx ↦
    ⟨_, bd, μ i, hx, layerOf_subset Ω j X i,
      ⟨h.hasLayerBoundsOn hi, hf i hi, hμ₀ i hi, hμ i hi, hlam i hi⟩, le_rfl, le_rfl, le_rfl⟩

end IsLayerPairRep

end Pair

end CoreLean.WilsonLoop
