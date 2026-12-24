module

public import CoreLean.NC2a

@[expose] public section

/-! # `lem:near-cancellation`, Step 2 (part 2): the gauged data and `ξ̂`

Proof of `lem:near-cancellation`, Step 2: "For every edge `c` the element `v(c₋)e^{iB(c)}v(c₊)^{−1}` is within
`e^{129Rhα} − 1 ≤ 2⁹Rhα ≤ ½` of `id`, so that `B̂ ≔ T_vB` is defined, with `‖B̂‖_∞ ≤ 2^{10}Rhα ≤ ¼r`
[...] `ξ̂ ≔ (d/dt)(1/i)log(e^{i(Y_μ + tξ)}e^{−iY_μ})|_{t=0}`. The map `(Y, ξ) ↦ …` is holomorphic for `‖Y‖ < ¼`, linear
in `ξ`, and the identity at `Y = 0`, so that by the lemma of Schwarz `‖ξ̂ − ξ‖ ≤ C‖Y_μ‖‖ξ‖ ≤ Chα‖ξ‖` and `‖ξ̂‖ ≤ 2‖ξ‖`."

* The gauge map `T_v` on the functions with values in `𝔤^c` (`gaugeMap`): `Ψ(Ψ(λ(c₋), B''(c)), −λ(c₊))` where the three
  arguments have norms at most `1/64` (then the value lies in `𝔤^c`, `psi_mem`, and equals `T_vB''(c)`,
  `gaugeMap_coe`), and `B''(c)` elsewhere; `‖T_vB''(c)‖ ≤ (3/2)((3/2)(‖λ(c₋)‖ + ‖B''(c)‖) + ‖λ(c₊)‖)`
  (`gaugeMap_norm`, `norm_psi_le_mul` twice), so `‖B̂‖ ≤ 256Rhα` for the data of the lemma (`hatB_norm`; the core's
  `2^{10}Rhα` with `‖λ‖ ≤ 36Rhα`); `B̂(b) = Ψ(Ψ(0, Y_μ), −Y_μ) = 0` (`hatB_b`).
* `ξ̂` (`xiHat`): the derivative of `t ↦ Ψ(Y + tξ, −Y)` at `0`. By `eq:product-lipschitz` (`psi_lipschitz`) and
  `Ψ(Y, −Y) = 0`, `‖Ψ(Y + tξ, −Y) − tξ‖ ≤ 256‖Y‖|t|‖ξ‖`, so `‖ξ̂ − ξ‖ ≤ 256‖Y‖‖ξ‖` (`xiHat_sub`, the constant of the core's
  `C`); `ξ̂ ∈ 𝔤^c` as a limit of slopes in the closed subspace `𝔤^c` (`xiHat_mem`).
* `gaugeMap`, `gaugeMap_coe`, `gaugeMap_norm`, `hatB_norm`, `hatB_b`, `xiHat`, `xiHat_hasDerivAt`, `xiHat_sub`,
  `xiHat_mem`. -/

open Metric Filter NormedSpace
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace RetainedNear

open VanishingMoments NearCancellationR

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {q : P} {R : ℝ} {Ed : Type*}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The smallness under which the gauge is formed at an edge. -/
def GaugeSmall (L Y L' : Mat) : Prop := ‖L‖ ≤ 1 / 64 ∧ ‖Y‖ ≤ 1 / 64 ∧ ‖L'‖ ≤ 1 / 64

theorem gauge_value_mem (hG : G.LieInput) {L Y L' : Mat} (hL : L ∈ G.lieC) (hY : Y ∈ G.lieC) (hL' : L' ∈ G.lieC)
    (h : GaugeSmall L Y L') : psi (psi L Y) (-L') ∈ G.lieC ∧
      ‖psi (psi L Y) (-L')‖ ≤ 3 / 2 * (3 / 2 * (‖L‖ + ‖Y‖) + ‖L'‖) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hi := norm_psi_le_mul (X := L) (Y := Y) (by linarith only [h1, h2])
  have hin : psi L Y ∈ G.lieC := psi_mem hG hL hY (by linarith only [h1, h2])
  have ho := norm_psi_le_mul (X := psi L Y) (Y := -L') (by rw [norm_neg]; linarith only [hi, h1, h2, h3])
  rw [norm_neg] at ho
  refine ⟨psi_mem hG hin ((G.lieCSubmodule hG).neg_mem hL') (by rw [norm_neg]; linarith only [hi, h1, h2, h3]), ?_⟩
  have := mul_le_mul_of_nonneg_left (add_le_add_right hi ‖L'‖) (by norm_num : (0 : ℝ) ≤ 3 / 2)
  linarith only [ho, this]

variable (Γ : NCGraph q R Ed)

open Classical in
/-- **The gauge map `B'' ↦ T_vB''`** on the functions with values in `𝔤^c`. -/
def gaugeMap (lam : P → gc hG) (B'' : V hG Ed) : V hG Ed := fun c =>
  if h : GaugeSmall (lam (Γ.src c) : Mat) (B'' c) (lam (Γ.tgt c)) then
    ⟨psi (psi (lam (Γ.src c)) (B'' c)) (-(lam (Γ.tgt c) : Mat)),
      (gauge_value_mem hG (lam (Γ.src c)).2 (B'' c).2 (lam (Γ.tgt c)).2 h).1⟩
  else B'' c

theorem gaugeMap_coe (lam : P → gc hG) (B'' : V hG Ed) (c : Ed)
    (h : GaugeSmall (lam (Γ.src c) : Mat) (B'' c) (lam (Γ.tgt c))) :
    ((gaugeMap Γ lam B'' c : gc hG) : Mat) = psi (psi (lam (Γ.src c)) (B'' c)) (-(lam (Γ.tgt c) : Mat)) := by
  unfold gaugeMap; rw [dite_eq_left_of_eq_true (eq_true h)]

/-- `T_vB''(c)` is the gauge map at the small edges. -/
theorem gaugeMap_eq_Tv (lam : P → gc hG) (B'' : V hG Ed) (c : Ed)
    (h : GaugeSmall (lam (Γ.src c) : Mat) (B'' c) (lam (Γ.tgt c))) :
    ((gaugeMap Γ lam B'' c : gc hG) : Mat) = Tv Γ lam B'' c := by
  rw [gaugeMap_coe Γ lam B'' c h, Tv_eq_psi Γ lam B'' c (h.1.trans (by norm_num)) (h.2.1.trans (by norm_num))]

theorem gaugeMap_norm (lam : P → gc hG) (B'' : V hG Ed) (c : Ed)
    (h : GaugeSmall (lam (Γ.src c) : Mat) (B'' c) (lam (Γ.tgt c))) :
    ‖((gaugeMap Γ lam B'' c : gc hG) : Mat)‖ ≤
      3 / 2 * (3 / 2 * (‖(lam (Γ.src c) : Mat)‖ + ‖(B'' c : Mat)‖) + ‖(lam (Γ.tgt c) : Mat)‖) := by
  rw [gaugeMap_coe Γ lam B'' c h]
  exact (gauge_value_mem hG (lam (Γ.src c)).2 (B'' c).2 (lam (Γ.tgt c)).2 h).2

/-- The data of the lemma are at most `hα` at every edge. -/
theorem data_norm_le {h α β : ℝ} {B : V hG Ed} (hB : DataBounds Γ h α β B) (hha : 0 ≤ h * α) (c : Ed) :
    ‖(B c : Mat)‖ ≤ h * α := by
  by_cases hc : ∃ b, Γ.bond b = c
  · obtain ⟨b, rfl⟩ := hc
    have h1 := hB.first b.1.1 b.1.2 b.2
    have e : Bz Γ B b.1.1 b.1.2 = (B (Γ.bond b) : Mat) := by
      classical
      unfold Bz; rw [dite_eq_left_of_eq_true (eq_true b.2)]; rfl
    rwa [e] at h1
  · push Not at hc
    rw [hB.out c hc]; simpa using hha

/-- **`‖B̂‖ ≤ 256Rhα`** and the smallness of the gauge at every edge, for the data of the lemma. -/
theorem hatB_norm (hR : 2 ≤ R) {h α β : ℝ} {B : V hG Ed} (hB : DataBounds Γ h α β B) (hha : 0 ≤ h * α)
    (hsmall : 2 ^ 12 * R * (h * α) ≤ 1) {x : Z4} (hx : lpt x ∈ cube q R) (c : Ed) :
    GaugeSmall (lamB Γ B x (Γ.src c) : Mat) (B c) (lamB Γ B x (Γ.tgt c)) ∧
      ‖((gaugeMap Γ (lamB Γ B x) B c : gc hG) : Mat)‖ ≤ 256 * R * (h * α) := by
  have hl1 := lamB_norm Γ hR hB hx (Γ.inside c).1
  have hl2 := lamB_norm Γ hR hB hx (Γ.inside c).2
  have hb := data_norm_le Γ hB hha c
  have hRha : 0 ≤ R * (h * α) := mul_nonneg (by linarith only [hR]) hha
  have hha' : h * α ≤ R * (h * α) / 2 := by nlinarith only [hR, hha]
  have hS : GaugeSmall (lamB Γ B x (Γ.src c) : Mat) (B c) (lamB Γ B x (Γ.tgt c)) := by
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith only [hl1, hl2, hb, hsmall, hRha, hha']
  refine ⟨hS, (gaugeMap_norm Γ _ B c hS).trans ?_⟩
  nlinarith only [hl1, hl2, hb, hRha, hha']

/-- **`B̂(b) = 0`** at the bond `b = ⟨x, x + e_μ⟩`. -/
theorem hatB_b (hR : 2 ≤ R) {h α β : ℝ} {B : V hG Ed} (hB : DataBounds Γ h α β B) (hha : 0 ≤ h * α)
    (hsmall : 2 ^ 12 * R * (h * α) ≤ 1) {x : Z4} (hx : lpt x ∈ cube q R) (b0 : BondQ q R) (hb0 : b0.1.1 = x) :
    gaugeMap Γ (lamB Γ B x) B (Γ.bond b0) = 0 := by
  apply Subtype.ext
  rw [gaugeMap_coe Γ _ B _ (hatB_norm Γ hR hB hha hsmall hx _).1, Γ.src_bond, Γ.tgt_bond, hb0, lamB_x]
  have hY : (B (Γ.bond b0) : Mat) = Bz Γ B x b0.1.2 := by
    classical
    have hin : InCube q (4 * R) (x, b0.1.2) := by rw [← hb0]; exact b0.2
    have hb' : (⟨(x, b0.1.2), hin⟩ : BondQ q R) = b0 := Subtype.ext (Prod.ext hb0.symm rfl)
    unfold Bz; rw [dite_eq_left_of_eq_true (eq_true hin), hb']
  rw [lamB_xe, ← hY]
  have hn : ‖(B (Γ.bond b0) : Mat)‖ < 1 / 4 := by
    have := data_norm_le Γ hB hha (Γ.bond b0)
    have hRha : 0 ≤ R * (h * α) := mul_nonneg (by linarith only [hR]) hha
    nlinarith only [this, hsmall, hR, hha, hRha]
  simp only [Submodule.coe_zero, psi_zero_left hn, psi_neg_self]

/-- **`ξ̂`**: the derivative of `t ↦ Ψ(Y + tξ, −Y)` at `t = 0`. -/
def xiHat (Y ξ : Mat) : Mat := deriv (fun t : ℂ => psi (Y + t • ξ) (-Y)) 0

theorem xiHat_hasDerivAt {Y : Mat} (hY : ‖Y‖ ≤ 1 / 64) (ξ : Mat) :
    HasDerivAt (fun t : ℂ => psi (Y + t • ξ) (-Y)) (xiHat Y ξ) 0 := by
  have hlog := log_two_gt_eighth
  have hmem : ((Y, -Y) : Mat × Mat) ∈ {v : Mat × Mat | ‖v.1‖ + ‖v.2‖ < Real.log 2} := by
    show ‖Y‖ + ‖-Y‖ < Real.log 2
    rw [norm_neg]; linarith only [hY, hlog]
  have hA := analyticOnNhd_psi (N := N) (Y, -Y) hmem
  have hline : AnalyticAt ℂ (fun t : ℂ => ((Y + t • ξ, -Y) : Mat × Mat)) 0 :=
    (analyticAt_const.add (analyticAt_id.smul analyticAt_const)).prod analyticAt_const
  have h0 : ((Y + (0 : ℂ) • ξ, -Y) : Mat × Mat) = (Y, -Y) := Prod.ext (by rw [zero_smul, add_zero]) rfl
  have hc := hA.comp_of_eq hline h0
  dsimp only [Function.comp_def] at hc
  exact hc.differentiableAt.hasDerivAt

/-- `‖Ψ(Y + tξ, −Y) − tξ‖ ≤ 256‖Y‖|t|‖ξ‖` for small arguments. -/
theorem psi_line_le {Y ξ : Mat} (hY : ‖Y‖ ≤ 1 / 64) {t : ℂ} (ht : ‖t • ξ‖ ≤ 1 / 64) :
    ‖psi (Y + t • ξ) (-Y) - t • ξ‖ ≤ 256 * ‖Y‖ * (‖t‖ * ‖ξ‖) := by
  have h := psi_lipschitz (X := Y) (Y := -Y) (X' := Y + t • ξ) (Y' := -Y) (by linarith only [hY])
    (by rw [norm_neg]; linarith only [hY]) ((norm_add_le _ _).trans (by linarith only [hY, ht]))
    (by rw [norm_neg]; linarith only [hY])
  simp only [psi_neg_self, sub_zero, add_sub_cancel_left, sub_self, norm_zero, mul_zero, add_zero, norm_neg,
    norm_smul] at h
  linarith only [h]

/-- **`‖ξ̂ − ξ‖ ≤ 256‖Y‖‖ξ‖`**. -/
theorem xiHat_sub {Y : Mat} (hY : ‖Y‖ ≤ 1 / 64) (ξ : Mat) : ‖xiHat Y ξ - ξ‖ ≤ 256 * ‖Y‖ * ‖ξ‖ := by
  have hd := (xiHat_hasDerivAt hY ξ).sub ((hasDerivAt_id (0 : ℂ)).smul_const ξ)
  simp only [one_smul] at hd
  have hslope := hd.tendsto_slope_zero
  -- the slopes are at most `256‖Y‖‖ξ‖` near `0`
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖t⁻¹ • ((psi (Y + (0 + t) • ξ) (-Y) - (0 + t) • ξ) -
      (psi (Y + (0 : ℂ) • ξ) (-Y) - (0 : ℂ) • ξ))‖ ≤ 256 * ‖Y‖ * ‖ξ‖ := by
    have hsm : ∀ᶠ t in 𝓝 (0 : ℂ), ‖t • ξ‖ ≤ 1 / 64 := by
      have hc : Continuous fun t : ℂ => ‖t • ξ‖ := (continuous_id.smul continuous_const).norm
      exact (hc.tendsto 0).eventually (ge_mem_nhds (by simp))
    filter_upwards [nhdsWithin_le_nhds hsm, self_mem_nhdsWithin] with t ht htne
    rw [zero_add, zero_smul, add_zero, psi_neg_self, sub_zero, sub_zero, norm_smul, norm_inv]
    have hl := psi_line_le hY ht
    have htpos : 0 < ‖t‖ := norm_pos_iff.2 htne
    rw [inv_mul_le_iff₀ htpos]
    linarith only [hl]
  exact le_of_tendsto hslope.norm hev

theorem xiHat_norm {Y : Mat} (hY : ‖Y‖ ≤ 1 / 256) (ξ : Mat) : ‖xiHat Y ξ‖ ≤ 2 * ‖ξ‖ := by
  have h := xiHat_sub (hY.trans (by norm_num)) ξ
  have h2 := norm_le_insert' (xiHat Y ξ) ξ
  have h3 : 256 * ‖Y‖ * ‖ξ‖ ≤ ‖ξ‖ := by nlinarith only [hY, norm_nonneg ξ, norm_nonneg Y]
  linarith only [h, h2, h3]

/-- **`ξ̂ ∈ 𝔤^c`**. -/
theorem xiHat_mem (hG : G.LieInput) {Y ξ : Mat} (hYm : Y ∈ G.lieC) (hξ : ξ ∈ G.lieC) (hY : ‖Y‖ ≤ 1 / 64) :
    xiHat Y ξ ∈ G.lieC := by
  have hcl : IsClosed ((G.lieCSubmodule hG : Submodule ℂ Mat) : Set Mat) := Submodule.isClosed_of_finiteDimensional _
  have hslope := (xiHat_hasDerivAt hY ξ).tendsto_slope_zero
  refine hcl.mem_of_tendsto hslope ?_
  have hsm : ∀ᶠ t in 𝓝 (0 : ℂ), ‖t • ξ‖ ≤ 1 / 64 := by
    have hc : Continuous fun t : ℂ => ‖t • ξ‖ := (continuous_id.smul continuous_const).norm
    exact (hc.tendsto 0).eventually (ge_mem_nhds (by simp))
  filter_upwards [nhdsWithin_le_nhds hsm] with t ht
  rw [zero_add, zero_smul, add_zero, psi_neg_self, sub_zero]
  have hY' : Y + t • ξ ∈ G.lieC := (G.lieCSubmodule hG).add_mem hYm ((G.lieCSubmodule hG).smul_mem t hξ)
  exact (G.lieCSubmodule hG).smul_mem _ (psi_mem hG hY' ((G.lieCSubmodule hG).neg_mem hYm)
    (by rw [norm_neg]; linarith only [(norm_add_le Y (t • ξ)).trans (add_le_add hY ht), hY]))

end RetainedNear
end CoreLean

end
