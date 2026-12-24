/-
`lem:near-cancellation` of BALABAN_CORE.tex (`caba3218c234`, line 8863; `7b1bc7ee4571`, line 8882): the relevant part
of a function of slowly varying data. The setting and the hypotheses (a), (b), (c) are those of
`RetainedNearSetting.lean`; the proof assembles its Steps 1–7 (`RetainedNearWeighted`, `NC2a`–`NC8a`): Step 6 at
each bond (`bond_bound`) summed over the at most `4(2R + 5)⁴` bonds which carry `δB` (`first_order_split`), and the
bilinear term as `T` plus the errors of the kernel (`bilinear_split`, `T_bound`, `eps_part`), collected by
`final_arith`.
-/
module

public import CoreLean.NC8a

@[expose] public section

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedNear

open VanishingMoments NearCancellationR

universe u v

/-- The conclusion `eq:near-cancellation` of `lem:near-cancellation` with the number `C_nc`, for the rate `δ`. -/
def NearCancellationBound (δ Cnc : ℝ) : Prop :=
  ∀ {N : ℕ} (G : GaugeGroup N) (hG : G.LieInput) (q : P) (R h r CΦ Φ0 ϑ α α' β : ℝ) {Ed : Type u} [Fintype Ed]
    [DecidableEq Ed] (Γ : NCGraph q R Ed) {ι : Type v} [Fintype ι] (Xs : ι → Set P) (Wf : ι → V hG Ed → ℂ)
    (Φx : ι → ℝ), 2 ≤ R → 0 < h → h ≤ 1 → 0 < r → r ≤ 1 → 1 ≤ CΦ → 0 < Φ0 → 0 ≤ ϑ →
    NCHyp hG Γ δ r CΦ Φ0 ϑ Xs Wf Φx → 0 < α → α ≤ 1 → 0 < α' → α' ≤ 1 → 0 < β → β ≤ 1 →
    2 ^ 12 * R * h * α ≤ r → ∀ B δB : V hG Ed, DataBounds Γ h α β B → DataBounds Γ h α' β δB →
    (∀ b : BondQ q R, lpt b.1.1 ∉ cube q R → δB (Γ.bond b) = 0) →
    ‖fderiv ℂ (Wsum Wf) B δB‖ ≤
      Cnc * (1 + CΦ / r) ^ 4 * Φ0 * R ^ 4 * h ^ 2 * α * α' * (h ^ (2 + β) + R * (ϑ + Real.exp (-δ * R / 64)))

/-- The number `C_nc` of `lem:near-cancellation` at the rate `δ`. -/
noncomputable def ncC (δ : ℝ) : ℝ :=
  2500 * (5 * (weightedC δ * 3329 ^ 3) + 256 * (4 * Mc1 δ + 4 * momP δ 2) +
      2 * (4 * Mc2 δ * 2 ^ 18 + 4 * 2 ^ 24 * momP δ 3)) +
    16 * 256 * (24 * qd δ ^ 5) ^ 4 * 625 * (momC (2 * δ) 0 + 4 * Real.exp (δ / 2) * momC δ 0) +
    10000 * momC (2 * δ) 0

/-- **`lem:near-cancellation`**: for every `δ ∈ (0, 1]` there is a number `C_nc` such that, in the setting of the
lemma, with its hypotheses (a), (b), (c), with `R ≥ 2`, `h ∈ (0, 1]`, `r ∈ (0, 1]`, `C_Φ ≥ 1`, `Φ⁰ > 0`, `ϑ ≥ 0`,
`α, α', β ∈ (0, 1]` with `2¹²Rhα ≤ r`, and for functions `B`, `δB` on the edges which vanish outside the bonds of
`Q`, `δB` also at the bonds whose first end is not in `Q₂`, and satisfy `eq:near-cancellation-data` with `α` and `α'`,
`|D𝔚(B)[δB]| ≤ C_nc(1 + C_Φ/r)⁴Φ⁰R⁴h²αα'(h^{2+β} + R(ϑ + e^{-δR/64}))`. The number `C_nc` depends on `δ` only. -/
theorem retained_near_cancellation {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ Cnc : ℝ, Cnc = ncC δ ∧ NearCancellationBound.{u, v} δ Cnc := by
  classical
  obtain ⟨Cb, hCb, hCbe, hBB⟩ := bond_bound.{u, v} hδ0 hδ1
  have hm1 := momC_nonneg δ 0
  have hm2 := momC_nonneg (2 * δ) 0
  have hqd := qd_ge_one hδ0
  refine ⟨2500 * Cb + 16 * 256 * (24 * qd δ ^ 5) ^ 4 * 625 * (momC (2 * δ) 0 + 4 * Real.exp (δ / 2) * momC δ 0) +
    10000 * momC (2 * δ) 0, by rw [hCbe]; rfl, ?_⟩
  intro N G hG q R h r CΦ Φ0 ϑ α α' β Ed _ _ Γ ι _ Xs Wf Φx hR h0 h1 hr hr1 hCΦ hΦ0 hϑ H hα0 hα1 hα'0 hα'1 hβ0
    hβ1 hsm B δB hB hδB hQ2
  have hsm' : 2 ^ 12 * R * (h * α) ≤ r := by rw [← mul_assoc]; exact hsm
  have hha : 0 ≤ h * α := by positivity
  have hha' : 0 ≤ h * α' := by positivity
  have hR0 : 0 ≤ R := by linarith only [hR]
  have hcr : 0 ≤ CΦ / r := div_nonneg (by linarith only [hCΦ]) hr.le
  have hg0 : 0 ≤ h ^ (2 + β) := Real.rpow_nonneg h0.le _
  have hgh : h ^ (2 + β) ≤ h ^ 2 := by
    have := Real.rpow_le_rpow_of_exponent_ge h0 h1 (show (2 : ℝ) ≤ 2 + β by linarith only [hβ0])
    rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  -- the kernel (c)
  obtain ⟨K, hKb, hKm, ε, hε⟩ := H.kernel
  have hker : ∀ b c : BondQ q R, lpt b.1.1 ∈ cube q R → ∀ X' Y' : gc hG,
      fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond b) X') (Pi.single (Γ.bond c) Y') =
        (K b.1.2 c.1.2 (c.1.1 - b.1.1) + ε b c) *
          ntr ((X' : Matrix (Fin N) (Fin N) ℂ) * (Y' : Matrix (Fin N) (Fin N) ℂ)) := fun b c hb X' Y' => by
    have := (hε b c hb).1 X' Y'
    rw [iteratedFDeriv_two_apply] at this
    simpa using this
  have hεb : ∀ b c : BondQ q R, lpt b.1.1 ∈ cube q R →
      ‖ε b c‖ ≤ ϑ * ((CΦ / r) ^ 2 * Φ0) * Real.exp (-δ * n1 (c.1.1 - b.1.1)) := fun b c hb =>
    (hε b c hb).2.trans_eq (by ring)
  have hA : 0 ≤ (CΦ / r) ^ 2 * Φ0 := by positivity
  have hAP : (CΦ / r) ^ 2 * Φ0 ≤ (1 + CΦ / r) ^ 4 * Φ0 :=
    mul_le_mul_of_nonneg_right (pow_le_one_add_four hcr (by norm_num)) hΦ0.le
  -- the decomposition
  have hsplit := first_order_split Γ Wf (B := B) hδB.out
  have hbil := bilinear_split Γ hker hB.out hδB.out hQ2
  rw [show fderiv ℂ (Wsum Wf) B δB = (fderiv ℂ (Wsum Wf) B δB - fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 δB B) +
    fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 δB B by ring, hsplit, hbil]
  -- Step 6, summed over the bonds
  have hc6 : 0 ≤ Cb * ((1 + CΦ / r) ^ 4 * Φ0) * (h * α') *
      (h * α * (h ^ (2 + β) + R * (ϑ + Real.exp (-δ * R / 64)))) := by positivity
  have hterm : ∀ μ y, ‖(if h : InCube q (4 * R) (y, μ) then
      fderiv ℂ (Wsum Wf) B (Pi.single (Γ.bond ⟨(y, μ), h⟩) (δB (Γ.bond ⟨(y, μ), h⟩))) -
        fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond ⟨(y, μ), h⟩) (δB (Γ.bond ⟨(y, μ), h⟩))) B
      else 0)‖ ≤ if y ∈ boxQ2 q R then Cb * ((1 + CΦ / r) ^ 4 * Φ0) * (h * α') *
        (h * α * (h ^ (2 + β) + R * (ϑ + Real.exp (-δ * R / 64)))) else 0 := by
    intro μ y
    by_cases hy : InCube q (4 * R) (y, μ)
    · rw [dite_eq_left_of_eq_true (eq_true hy)]
      by_cases hyQ : lpt y ∈ cube q R
      · have hyb : y ∈ boxQ2 q R := by
          rw [mem_boxQ2]; intro i; have := hyQ i; simp only [lpt_apply] at this; linarith only [this]
        rw [ite_eq_left hyb]
        have hb := hBB H hR (by linarith only [hCΦ]) hr hr1 hΦ0.le hϑ hB h0 h1 hα0.le hα1 hβ0.le hβ1 hsm'
          ⟨(y, μ), hy⟩ hyQ (δB (Γ.bond ⟨(y, μ), hy⟩))
        have hn : ‖δB (Γ.bond ⟨(y, μ), hy⟩)‖ ≤ h * α' := by
          rw [← Submodule.norm_coe]; exact data_norm_le Γ hδB hha' _
        refine hb.trans ?_
        have ht : 0 ≤ tgtNC h α β R ϑ δ := by unfold tgtNC; positivity
        calc Cb * (1 + CΦ / r) ^ 4 * Φ0 * ‖δB (Γ.bond ⟨(y, μ), hy⟩)‖ * tgtNC h α β R ϑ δ ≤
              Cb * (1 + CΦ / r) ^ 4 * Φ0 * (h * α') * tgtNC h α β R ϑ δ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by positivity)) ht
          _ = _ := by unfold tgtNC; ring
      · have h0' : δB (Γ.bond ⟨(y, μ), hy⟩) = 0 := hQ2 ⟨(y, μ), hy⟩ hyQ
        rw [h0']
        have hz : fderiv ℂ (Wsum Wf) B (Pi.single (Γ.bond ⟨(y, μ), hy⟩) 0) -
            fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond ⟨(y, μ), hy⟩) 0) B = 0 := by simp
        rw [hz, norm_zero]
        split_ifs
        · exact hc6
        · exact le_rfl
    · rw [dite_eq_right_of_eq_false (eq_false hy), norm_zero]
      split_ifs
      · exact hc6
      · exact le_rfl
  have hμ : ∀ μ : Fin 4, ‖∑ y ∈ boxQ2 q (4 * R), (if h : InCube q (4 * R) (y, μ) then
      fderiv ℂ (Wsum Wf) B (Pi.single (Γ.bond ⟨(y, μ), h⟩) (δB (Γ.bond ⟨(y, μ), h⟩))) -
        fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond ⟨(y, μ), h⟩) (δB (Γ.bond ⟨(y, μ), h⟩))) B
      else 0)‖ ≤ (2 * R + 5) ^ 4 * (Cb * ((1 + CΦ / r) ^ 4 * Φ0) * (h * α') *
        (h * α * (h ^ (2 + β) + R * (ϑ + Real.exp (-δ * R / 64))))) := fun μ => by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun y _ => hterm μ y).trans ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (((boxQ2 q (4 * R)).filter (· ∈ boxQ2 q R)).card : ℝ) ≤ (2 * R + 5) ^ 4 := by
      refine le_trans ?_ (card_boxQ2 q hR0)
      exact_mod_cast Finset.card_le_card fun y hy => (Finset.mem_filter.1 hy).2
    exact mul_le_mul_of_nonneg_right hcard hc6
  have hS6 : ‖∑ μ, ∑ y ∈ boxQ2 q (4 * R), (if h : InCube q (4 * R) (y, μ) then
      fderiv ℂ (Wsum Wf) B (Pi.single (Γ.bond ⟨(y, μ), h⟩) (δB (Γ.bond ⟨(y, μ), h⟩))) -
        fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond ⟨(y, μ), h⟩) (δB (Γ.bond ⟨(y, μ), h⟩))) B
      else 0)‖ ≤ 4 * (2 * R + 5) ^ 4 * (Cb * ((1 + CΦ / r) ^ 4 * Φ0) * (h * α') *
        (h * α * (h ^ (2 + β) + R * (ϑ + Real.exp (-δ * R / 64))))) := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _μ : Fin 4, (2 * R + 5) ^ 4 * (Cb * ((1 + CΦ / r) ^ 4 * Φ0) * (h * α') *
          (h * α * (h ^ (2 + β) + R * (ϑ + Real.exp (-δ * R / 64))))) := Finset.sum_le_sum fun μ _ => hμ μ
      _ = _ := by simp; ring
  -- `T` and the errors
  have hT := fun μ ν => T_bound Γ hR hδ0 (hKb μ ν) (hKm μ ν) hB hδB h0 hα0.le hα'0.le hQ2 μ ν
  have hE := fun μ ν => eps_part Γ hR hδ0 (mul_nonneg hϑ hA) hεb hB hδB hha hha' hQ2 μ ν
  have hsum : ‖∑ μ, ∑ ν, (∑' z, K μ ν z * PM (fun y => Bz Γ δB y μ) (fun w => Bz Γ B w ν) z +
      ∑ y ∈ boxQ2 q (4 * R), ∑ w ∈ boxQ2 q (4 * R), εz ε μ ν y w * ntr (Bz Γ δB y μ * Bz Γ B w ν))‖ ≤
      ∑ μ, ∑ ν, ‖∑' z, K μ ν z * PM (fun y => Bz Γ δB y μ) (fun w => Bz Γ B w ν) z‖ +
        ∑ μ, ∑ ν, ‖∑ y ∈ boxQ2 q (4 * R), ∑ w ∈ boxQ2 q (4 * R),
          εz ε μ ν y w * ntr (Bz Γ δB y μ * Bz Γ B w ν)‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun μ _ => (norm_sum_le _ _).trans ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun ν _ => norm_add_le _ _
  have hTs : ∑ μ, ∑ ν, ‖∑' z, K μ ν z * PM (fun y => Bz Γ δB y μ) (fun w => Bz Γ B w ν) z‖ ≤
      16 * (256 * ((24 * qd δ ^ 5) ^ 4 * ((CΦ / r) ^ 2 * Φ0)) * (2 * R + 5) ^ 4 *
        (h ^ (2 + β) * α') * (h ^ (2 + β) * α * momC (2 * δ) 0 + 4 * (h * α) *
          (Real.exp (δ / 2) * Real.exp (-δ * R / 2)) * momC δ 0)) := by
    calc _ ≤ ∑ _μ : Fin 4, ∑ _ν : Fin 4, 256 * ((24 * qd δ ^ 5) ^ 4 * ((CΦ / r) ^ 2 * Φ0)) * (2 * R + 5) ^ 4 *
          (h ^ (2 + β) * α') * (h ^ (2 + β) * α * momC (2 * δ) 0 + 4 * (h * α) *
            (Real.exp (δ / 2) * Real.exp (-δ * R / 2)) * momC δ 0) :=
          Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => hT μ ν
      _ = _ := by simp; ring
  have hEs : ∑ μ, ∑ ν, ‖∑ y ∈ boxQ2 q (4 * R), ∑ w ∈ boxQ2 q (4 * R),
      εz ε μ ν y w * ntr (Bz Γ δB y μ * Bz Γ B w ν)‖ ≤
      16 * ((2 * R + 5) ^ 4 * (ϑ * ((CΦ / r) ^ 2 * Φ0)) * (h * α') * (h * α) * momC (2 * δ) 0) := by
    calc _ ≤ ∑ _μ : Fin 4, ∑ _ν : Fin 4, (2 * R + 5) ^ 4 * (ϑ * ((CΦ / r) ^ 2 * Φ0)) * (h * α') * (h * α) *
          momC (2 * δ) 0 := Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => hE μ ν
      _ = _ := by simp; ring
  have hee : Real.exp (-δ * R / 2) ≤ Real.exp (-δ * R / 64) :=
    Real.exp_le_exp.mpr (by nlinarith only [hδ0, hR])
  have key := final_arith (E := ϑ + Real.exp (-δ * R / 64)) (e64 := Real.exp (-δ * R / 64))
    hR h0 h1 hα0.le hα'0.le hg0 hgh hϑ rfl (Real.exp_pos _).le hee (Real.exp_pos _).le hA hAP hCb.le hm1 hm2
    (by positivity) hS6 hTs hEs
  refine (norm_add_le _ _).trans ((add_le_add le_rfl hsum).trans ?_)
  refine (le_of_eq (by ring)).trans (key.trans_eq ?_)
  ring

end RetainedNear
end CoreLean

end
