module

public import CoreLean.NC6f

@[expose] public section

/-! # `lem:near-cancellation`, Step 6 (part 7): the bound at a bond

Proof of `lem:near-cancellation`, Step 6: the bound of `I_b + II_b + III_b + IV_b` at one bond. With `u = hα`,
`g = h^{2+β}`, `ε_R = ϑ + e^{−δR/64}`, and the target `T = u(g + Rε_R)` (`tgtNC`): by `bond_identity`, `eta_B_bound`
(with `‖ξ̂ − ξ‖ ≤ 256u‖ξ‖`, `xiHat_sub`), `zeta_Nin_bound` (with `‖ξ̂‖ ≤ 2‖ξ‖`), `weighted_terms`, and `expansion`,
`|D𝔚(B)[ξ1_b] − D²𝔚(0)[ξ1_b, B]| ≤ C(1 + C_Φ/r)⁴Φ⁰‖ξ‖T` with
`C = 5C_w + 256(4M¹_δ + 4M_δ(2)) + 2(2^{20}M²_δ + 2^{26}M_δ(3))` (`bond_bound`). The arithmetic is `bond_arith`: it uses
`u ≤ R`, `e^{−δR} + ϑ ≤ ε_R`, `(1 + ϑ)gα ≤ g + Rε_R` (`g, α ≤ 1`, `R ≥ 1`), and `(C_Φ/r)² ≤ (1 + C_Φ/r)⁴`.
* `bond_arith`, `bond_bound`. -/

open Metric Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedNear

open NearCancellationR VanishingMoments

universe u v

/-- **The arithmetic of the bound at a bond.** -/
lemma bond_arith {A cr Φ0 z uu g α ϑ E E' R Mc1 Mc2 M2 M3 Cw zη zh t1 t2 w1 w2 w4 : ℝ} (hA : 0 ≤ A)
    (hAc : A ≤ (1 + cr) ^ 4 * Φ0) (hz : 0 ≤ z) (hu : 0 ≤ uu) (huR : uu ≤ R) (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hϑ : 0 ≤ ϑ) (hE'0 : 0 ≤ E') (hE' : E' ≤ E) (hϑE : ϑ ≤ E) (hR1 : 1 ≤ R)
    (hM1 : 0 ≤ Mc1) (hM2 : 0 ≤ Mc2) (hP2 : 0 ≤ M2) (hP3 : 0 ≤ M3) (hzη : zη ≤ 256 * uu * z)
    (hzh : zh ≤ 2 * z) (hcr : 0 ≤ cr) (hΦ0 : 0 ≤ Φ0) (hCw : 0 ≤ Cw)
    (ht1 : t1 ≤ A * zη * (E' * (4 * Mc1 * uu) + 4 * (1 + ϑ) * (g * α) * M2))
    (ht2 : t2 ≤ A * zh * (E' * (4 * Mc2 * (2 ^ 18 * (uu * uu))) + 4 * (1 + ϑ) * (2 ^ 24 * (uu * (g * α))) * M3))
    (hw1 : w1 ≤ Cw * (1 + cr) ^ 4 * Φ0 * zh * (uu * g + E * (R * uu)))
    (hw2 : w2 ≤ Cw * (1 + cr) ^ 4 * Φ0 * zh * (uu * g + E * (R * uu)))
    (hw4 : w4 ≤ Cw * (1 + cr) ^ 4 * Φ0 * zh * (uu * g + E * (R * uu))) :
    t1 + t2 + w1 + w2 / 2 + w4 ≤ (5 * Cw + 256 * (4 * Mc1 + 4 * M2) + 2 * (4 * Mc2 * 2 ^ 18 + 4 * 2 ^ 24 * M3)) *
      ((1 + cr) ^ 4 * Φ0 * z * (uu * g + E * (R * uu))) := by
  obtain ⟨T, hT⟩ : ∃ T, T = uu * g + E * (R * uu) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (1 + cr) ^ 4 * Φ0 * z * T := ⟨_, rfl⟩
  rw [← hT] at hw1 hw2 hw4 ⊢
  rw [← hP]
  have hE0 : 0 ≤ E := hϑ.trans hϑE
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  -- `E'u² ≤ T` and `(1 + ϑ)u·gα ≤ T`
  have huu : uu * uu ≤ R * uu := mul_le_mul_of_nonneg_right huR hu
  have a1 : E' * (uu * uu) ≤ T := by
    have := mul_le_mul hE' huu (mul_nonneg hu hu) hE0
    have h2 : 0 ≤ uu * g := mul_nonneg hu hg0
    rw [hT]; linarith only [this, h2]
  have hgα : g * α ≤ g := mul_le_of_le_one_right hg0 hα1
  have hgα1 : g * α ≤ 1 := hgα.trans hg1
  have hgα0 : 0 ≤ g * α := mul_nonneg hg0 hα0
  have a2 : (1 + ϑ) * (uu * (g * α)) ≤ T := by
    have b1 : ϑ * (g * α) ≤ R * E := by
      have := mul_le_mul_of_nonneg_left hgα1 hϑ
      have := mul_le_mul hR1 hϑE hϑ (by linarith only [hR1])
      nlinarith only [this, ‹ϑ * (g * α) ≤ ϑ * 1›]
    have b2 : (1 + ϑ) * (g * α) ≤ g + R * E := by nlinarith only [b1, hgα]
    have := mul_le_mul_of_nonneg_left b2 hu
    rw [hT]; nlinarith only [this]
  -- the five terms in the units of `P`
  have hAP : ∀ {Y : ℝ}, 0 ≤ Y → A * Y ≤ (1 + cr) ^ 4 * Φ0 * Y := fun hY => mul_le_mul_of_nonneg_right hAc hY
  have k1 : t1 ≤ 256 * (4 * Mc1 + 4 * M2) * P := by
    have i0 : 0 ≤ E' * (4 * Mc1 * uu) + 4 * (1 + ϑ) * (g * α) * M2 := by positivity
    have i1 : uu * (E' * (4 * Mc1 * uu) + 4 * (1 + ϑ) * (g * α) * M2) ≤ (4 * Mc1 + 4 * M2) * T := by
      have e : uu * (E' * (4 * Mc1 * uu) + 4 * (1 + ϑ) * (g * α) * M2) =
          4 * Mc1 * (E' * (uu * uu)) + 4 * M2 * ((1 + ϑ) * (uu * (g * α))) := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_left a1 (by positivity : (0 : ℝ) ≤ 4 * Mc1)
      have := mul_le_mul_of_nonneg_left a2 (by positivity : (0 : ℝ) ≤ 4 * M2)
      linarith
    have i2 : zη * (E' * (4 * Mc1 * uu) + 4 * (1 + ϑ) * (g * α) * M2) ≤ 256 * z * ((4 * Mc1 + 4 * M2) * T) := by
      have := mul_le_mul_of_nonneg_right hzη i0
      have h3 := mul_le_mul_of_nonneg_left i1 (by positivity : (0 : ℝ) ≤ 256 * z)
      nlinarith only [this, h3]
    have i3 := mul_le_mul_of_nonneg_left i2 hA
    have i4 := hAP (by positivity : (0 : ℝ) ≤ 256 * z * ((4 * Mc1 + 4 * M2) * T))
    rw [hP]
    nlinarith only [ht1, i3, i4]
  have k2 : t2 ≤ 2 * (4 * Mc2 * 2 ^ 18 + 4 * 2 ^ 24 * M3) * P := by
    have i0 : 0 ≤ E' * (4 * Mc2 * (2 ^ 18 * (uu * uu))) + 4 * (1 + ϑ) * (2 ^ 24 * (uu * (g * α))) * M3 := by
      positivity
    have i1 : E' * (4 * Mc2 * (2 ^ 18 * (uu * uu))) + 4 * (1 + ϑ) * (2 ^ 24 * (uu * (g * α))) * M3 ≤
        (4 * Mc2 * 2 ^ 18 + 4 * 2 ^ 24 * M3) * T := by
      have e : E' * (4 * Mc2 * (2 ^ 18 * (uu * uu))) + 4 * (1 + ϑ) * (2 ^ 24 * (uu * (g * α))) * M3 =
          4 * Mc2 * 2 ^ 18 * (E' * (uu * uu)) + 4 * 2 ^ 24 * M3 * ((1 + ϑ) * (uu * (g * α))) := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_left a1 (by positivity : (0 : ℝ) ≤ 4 * Mc2 * 2 ^ 18)
      have := mul_le_mul_of_nonneg_left a2 (by positivity : (0 : ℝ) ≤ 4 * 2 ^ 24 * M3)
      linarith
    have i2 := mul_le_mul hzh i1 i0 (by positivity)
    have i3 := mul_le_mul_of_nonneg_left i2 hA
    have i4 := hAP (by positivity : (0 : ℝ) ≤ 2 * z * ((4 * Mc2 * 2 ^ 18 + 4 * 2 ^ 24 * M3) * T))
    rw [hP]
    nlinarith only [ht2, i3, i4]
  have kw : ∀ {w : ℝ}, w ≤ Cw * (1 + cr) ^ 4 * Φ0 * zh * T → w ≤ 2 * Cw * P := fun hw => by
    have := mul_le_mul_of_nonneg_left hzh (by positivity : (0 : ℝ) ≤ Cw * (1 + cr) ^ 4 * Φ0 * T)
    rw [hP]
    nlinarith only [hw, this]
  have m1 := kw hw1
  have m2 := kw hw2
  have m4 := kw hw4
  nlinarith only [k1, k2, m1, m2, m4]


/-- **The bound at a bond.** -/
theorem bond_bound {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C > 0, C = 5 * (weightedC δ * 3329 ^ 3) + 256 * (4 * Mc1 δ + 4 * momP δ 2) +
      2 * (4 * Mc2 δ * 2 ^ 18 + 4 * 2 ^ 24 * momP δ 3) ∧ ∀ {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {q : P} {R : ℝ} {Ed : Type u} [Fintype Ed]
      [DecidableEq Ed] {Γ : NCGraph q R Ed} {ι : Type v} [Fintype ι] {r CΦ Φ0 ϑ : ℝ} {Xs : ι → Set P}
      {Wf : ι → V hG Ed → ℂ} {Φx : ι → ℝ}, NCHyp hG Γ δ r CΦ Φ0 ϑ Xs Wf Φx → 2 ≤ R → 0 ≤ CΦ → 0 < r → r ≤ 1 →
      0 ≤ Φ0 → 0 ≤ ϑ → ∀ {h α β : ℝ} {B : V hG Ed}, DataBounds Γ h α β B → 0 < h → h ≤ 1 → 0 ≤ α → α ≤ 1 →
      0 ≤ β → β ≤ 1 → 2 ^ 12 * R * (h * α) ≤ r → ∀ (b0 : BondQ q R), lpt b0.1.1 ∈ cube q R → ∀ ξ : gc hG,
      ‖fderiv ℂ (Wsum Wf) B (Pi.single (Γ.bond b0) ξ) -
          fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond b0) ξ) B‖ ≤
        C * (1 + CΦ / r) ^ 4 * Φ0 * ‖ξ‖ * tgtNC h α β R ϑ δ := by
  obtain ⟨Cw, hCw, hCwe, hWT⟩ := weighted_terms.{u, v} hδ hδ1
  have hM1 := Mc1_nonneg δ
  have hM2 := Mc2_nonneg δ
  have hP2 := momP_nonneg hδ 2
  have hP3 := momP_nonneg hδ 3
  refine ⟨5 * Cw + 256 * (4 * Mc1 δ + 4 * momP δ 2) + 2 * (4 * Mc2 δ * 2 ^ 18 + 4 * 2 ^ 24 * momP δ 3),
    by positivity, by rw [hCwe], ?_⟩
  intro N G hG q R Ed _ _ Γ ι _ r CΦ Φ0 ϑ Xs Wf Φx H hR hCΦ hr hr1 hΦ0 hϑ h α β B hB h0 h1 hα0 hα1 hβ0 hβ1 hsm
    b0 hb0 ξ
  have hha : 0 ≤ h * α := mul_nonneg h0.le hα0
  have hR1 : 1 ≤ R := by linarith only [hR]
  have hRha : R * (h * α) ≤ 1 / 4096 := by nlinarith only [hsm, hr1]
  have hsm1 : 2 ^ 12 * R * (h * α) ≤ 1 := hsm.trans hr1
  have hu : h * α ≤ 1 / 8192 := by nlinarith only [hRha, hR, hha]
  have hcr : 0 ≤ CΦ / r := div_nonneg hCΦ hr.le
  -- the kernel (c) at the bond `b₀`
  obtain ⟨K, hKb, hKm, ε, hε⟩ := H.kernel
  have hker : ∀ c : BondQ q R, (∀ X' Y' : gc hG,
      fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond b0) X') (Pi.single (Γ.bond c) Y') =
        (K b0.1.2 c.1.2 (c.1.1 - b0.1.1) + ε b0 c) *
          ntr ((X' : Matrix (Fin N) (Fin N) ℂ) * (Y' : Matrix (Fin N) (Fin N) ℂ))) ∧
      ‖ε b0 c‖ ≤ ϑ * ((CΦ / r) ^ 2 * Φ0) * Real.exp (-δ * n1 (c.1.1 - b0.1.1)) := fun c => by
    obtain ⟨e1, e2⟩ := hε b0 c hb0
    refine ⟨fun X' Y' => ?_, e2.trans_eq (by ring)⟩
    have := e1 X' Y'
    rw [iteratedFDeriv_two_apply] at this
    simpa using this
  obtain ⟨ξh, hξh, hid⟩ := bond_identity Γ H hR hr hr1 hB hha hsm b0 hb0 ξ
  rw [hid]
  -- `‖ξ̂ − ξ‖ ≤ 256hα‖ξ‖` and `‖ξ̂‖ ≤ 2‖ξ‖`
  have hBb : ‖(B (Γ.bond b0) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ h * α := data_norm_le Γ hB hha _
  have hBb' : ‖(B (Γ.bond b0) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 1 / 64 := hBb.trans (by linarith only [hu])
  have hη : ‖((ξh - ξ : gc hG) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 256 * (h * α) * ‖ξ‖ := by
    rw [Submodule.coe_sub, hξh, ← Submodule.norm_coe ξ]
    refine (xiHat_sub hBb' _).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBb (by norm_num)) (norm_nonneg _)
  have hξh2 : ‖ξh‖ ≤ 2 * ‖ξ‖ := by
    have e : (ξh : Matrix (Fin N) (Fin N) ℂ) =
        (ξ : Matrix (Fin N) (Fin N) ℂ) + ((ξh - ξ : gc hG) : Matrix (Fin N) (Fin N) ℂ) := by
      rw [Submodule.coe_sub]; abel
    rw [← Submodule.norm_coe, e]
    refine (norm_add_le _ _).trans ?_
    rw [Submodule.norm_coe]
    have := mul_le_mul_of_nonneg_right (show 256 * (h * α) ≤ 1 by linarith only [hu]) (norm_nonneg ξ)
    linarith only [hη, this]
  -- the five terms
  have t1 := eta_B_bound Γ hR hδ hϑ hKb hKm b0 hb0 hker hB h0 h1 hα0 (ξh - ξ)
  have t2 := zeta_Nin_bound Γ hR hδ hϑ hKb hKm b0 hb0 hker hB h0 h1 hα0 hα1 hβ1 hsm1 ξh
  rw [show h ^ 2 * α ^ 2 = (h * α) * (h * α) by ring, show h * h ^ (2 + β) * α ^ 2 = (h * α) * (h ^ (2 + β) * α) by
    ring, Submodule.norm_coe] at t2
  obtain ⟨w1, w2, w3⟩ := hWT H hR hCΦ hr hr1 hΦ0 hϑ hB h0 h1 hα0 hα1 hβ1 hsm b0 hb0 ξh
  have hBs : ‖gaugeMap Γ (lamB Γ B b0.1.1) B‖ ≤ r :=
    (hatB_sup Γ hR hB hha hsm1 hb0).trans (by nlinarith only [hsm, hha, hR])
  have w4 := expansion Γ H hr hBs w3
  have hT : tgtNC h α β R ϑ δ = h * α * h ^ (2 + β) + (ϑ + Real.exp (-δ * R / 64)) * (R * (h * α)) := by
    unfold tgtNC; ring
  rw [hT] at w1 w2 w4
  -- the norm of the sum
  have hn : ∀ a b c d e : ℂ, ‖a + b + c + d / 2 + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ / 2 + ‖e‖ := fun a b c d e => by
    have h1 := norm_add_le (a + b + c + d / 2) e
    have h2 := norm_add_le (a + b + c) (d / 2)
    have h3 := norm_add_le (a + b) c
    have h4 := norm_add_le a b
    have h5 : ‖d / 2‖ = ‖d‖ / 2 := by rw [norm_div]; norm_num
    linarith only [h1, h2, h3, h4, h5]
  refine (hn _ _ _ _ _).trans ?_
  have hg0 : 0 ≤ h ^ (2 + β) := Real.rpow_nonneg h0.le _
  have hg1 : h ^ (2 + β) ≤ 1 := Real.rpow_le_one h0.le h1 (by linarith only [hβ0])
  have hE' : Real.exp (-δ * R) + ϑ ≤ ϑ + Real.exp (-δ * R / 64) := by
    have : Real.exp (-δ * R) ≤ Real.exp (-δ * R / 64) := Real.exp_le_exp.mpr (by nlinarith only [hδ, hR])
    linarith only [this]
  have key := bond_arith (A := (CΦ / r) ^ 2 * Φ0) (cr := CΦ / r) (z := ‖ξ‖) (uu := h * α) (g := h ^ (2 + β))
    (α := α) (ϑ := ϑ) (E := ϑ + Real.exp (-δ * R / 64)) (E' := Real.exp (-δ * R) + ϑ) (R := R)
    (mul_nonneg (by positivity) hΦ0) (mul_le_mul_of_nonneg_right (pow_le_one_add_four hcr (by norm_num)) hΦ0)
    (norm_nonneg _) hha (by linarith only [hu, hR1]) hg0 hg1 hα0 hα1 hϑ (by positivity) hE'
    (by linarith only [(Real.exp_pos (-δ * R / 64)).le]) hR1 hM1 hM2 hP2 hP3 hη hξh2 hcr hΦ0 hCw.le t1 t2 w1 w2 w4
  rw [hT]
  refine key.trans_eq ?_
  ring

end RetainedNear
end CoreLean

end
