/-
`lem:jet-cancellation` of BALABAN_CORE.tex (`caba3218c234`, line 8988; `7b1bc7ee4571`, after `lem:near-cancellation`):
the terms of the orders two to four at data of any size, with the number `C_nc` of `lem:near-cancellation`. The proof
applies `JetCancellation` to `g(ε) = D𝔚(εB)[δB]` on the disc of the radius `ε₁ = r/(hα)`: its Cauchy coefficients
are the `p_m` (`cf_eq_jet`), `|g| ≤ 2^{12}(C_Φ/r)Φ⁰R⁴hα'` there (`D1_bound`), and `|g(ε)| ≤ εA` for
`0 < ε ≤ min{1, r/(2^{12}Rhα)}` by `lem:near-cancellation` at `εB` (`DataBounds.smul`).
-/
module

public import CoreLean.RetainedNearCancellation
public import CoreLean.JC3

@[expose] public section

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace CoreLean
namespace RetainedNear

open VanishingMoments

universe u v

/-- `p_{k+1} = (1/k!)D^{k+1}𝔚(0)[δB, B, …, B]`, with `k` arguments `B`. -/
def pTerm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (W : E → ℂ) (B δB : E) (k : ℕ) : ℂ :=
  ((k.factorial : ℂ))⁻¹ * iteratedFDeriv ℂ (k + 1) W 0 (Fin.cons δB fun _ : Fin k => B)

/-- The conclusions `eq:jet-cancellation` and `eq:jet-remainder` of `lem:jet-cancellation` with the number `C_nc`. -/
def JetCancellationBound (δ Cnc : ℝ) : Prop :=
  ∀ {N : ℕ} (G : GaugeGroup N) (hG : G.LieInput) (q : P) (R h r CΦ Φ0 ϑ α α' β : ℝ) {Ed : Type u} [Fintype Ed]
    [DecidableEq Ed] (Γ : NCGraph q R Ed) {ι : Type v} [Fintype ι] (Xs : ι → Set P) (Wf : ι → V hG Ed → ℂ)
    (Φx : ι → ℝ), 2 ≤ R → 0 < h → h ≤ 1 → 0 < r → r ≤ 1 → 1 ≤ CΦ → 0 < Φ0 → 0 ≤ ϑ →
    NCHyp hG Γ δ r CΦ Φ0 ϑ Xs Wf Φx → 0 < α → α ≤ 1 → 0 < α' → α' ≤ 1 → 0 < β → β ≤ 1 →
    ∀ B δB : V hG Ed, DataBounds Γ h α β B → DataBounds Γ h α' β δB →
    (∀ b : BondQ q R, lpt b.1.1 ∉ cube q R → δB (Γ.bond b) = 0) →
    ‖pTerm (Wsum Wf) B δB 1 + pTerm (Wsum Wf) B δB 2 + pTerm (Wsum Wf) B δB 3‖ ≤
      41 * max 1 ((2 ^ 12 * R * h * α / r) ^ 2) *
        (Cnc * (1 + CΦ / r) ^ 4 * Φ0 * R ^ 4 * h ^ 2 * α * α' * (h ^ (2 + β) + R * (ϑ + Real.exp (-δ * R / 64))) +
          CΦ / r ^ 2 * Φ0 * R * h ^ 2 * α * α') ∧
    (h * α ≤ r / 2 → ‖fderiv ℂ (Wsum Wf) B δB - (pTerm (Wsum Wf) B δB 1 + pTerm (Wsum Wf) B δB 2 +
      pTerm (Wsum Wf) B δB 3)‖ ≤ 2 ^ 13 * (CΦ / r) * Φ0 * R ^ 4 * h * α' * (h * α / r) ^ 4)

/-- **`lem:jet-cancellation`**, with the number `C_nc` of `lem:near-cancellation`: for every `δ ∈ (0, 1]` there is a
number `C_nc` for which `eq:near-cancellation` holds under the hypotheses of `lem:near-cancellation`, and for which,
without the condition `2¹²Rhα ≤ r`, `|p₂ + p₃ + p₄|` satisfies `eq:jet-cancellation` and, if `hα ≤ r/2`, the
remainder satisfies `eq:jet-remainder`. -/
theorem retained_jet_cancellation {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ Cnc : ℝ, Cnc = ncC δ ∧ NearCancellationBound.{u, v} δ Cnc ∧ JetCancellationBound.{u, v} δ Cnc := by
  obtain ⟨Cnc, hCe, hNC⟩ := retained_near_cancellation.{u, v} hδ0 hδ1
  refine ⟨Cnc, hCe, hNC, ?_⟩
  intro N G hG q R h r CΦ Φ0 ϑ α α' β Ed _ _ Γ ι _ Xs Wf Φx hR h0 h1 hr hr1 hCΦ hΦ0 hϑ H hα0 hα1 hα'0 hα'1 hβ0
    hβ1 B δB hB hδB hQ2
  have hha : 0 < h * α := mul_pos h0 hα0
  have hha' : 0 ≤ h * α' := by positivity
  have hR0 : 0 < R := by linarith only [hR]
  have hBn : ‖B‖ ≤ h * α := (pi_norm_le_iff_of_nonneg hha.le).2 fun c => by
    rw [← Submodule.norm_coe]; exact data_norm_le Γ hB hha.le c
  -- the radius `ε₁ = r/(hα)`
  set ε₁ : ℝ≥0 := ⟨r / (h * α), by positivity⟩ with hε₁
  have hε₁v : (ε₁ : ℝ) = r / (h * α) := rfl
  have hε₁pos : 0 < ε₁ := by rw [← NNReal.coe_pos, hε₁v]; positivity
  have hρB : (ε₁ : ℝ) * ‖B‖ ≤ r := by
    rw [hε₁v]
    calc r / (h * α) * ‖B‖ ≤ r / (h * α) * (h * α) := mul_le_mul_of_nonneg_left hBn (by positivity)
      _ = r := by field_simp
  have hd := g_diff Γ H hr B δB hρB
  have hg0 := g_zero Γ H B δB
  have hb : ∀ z ∈ Metric.sphere (0 : ℂ) ε₁, ‖(fun ε : ℂ => fderiv ℂ (Wsum Wf) (ε • B) δB) z‖ ≤
      2 ^ 12 * (CΦ / r) * Φ0 * R ^ 4 * (h * α') := fun z hz =>
    D1_bound Γ H hR hr hδ0 (by linarith only [hCΦ]) hΦ0.le hδB hha' hQ2 (by
      rw [norm_smul]; rw [mem_sphere_zero_iff_norm] at hz; rw [hz]; exact hρB)
  have hcf : ∀ k, Jet.cf (fun ε : ℂ => fderiv ℂ (Wsum Wf) (ε • B) δB) ε₁ k = pTerm (Wsum Wf) B δB k := fun k => by
    rw [cf_eq_jet (Wsum_analyticOnNhd Γ H) B δB hε₁pos (lt_of_le_of_lt hρB (by linarith only [hr])) k]
    rfl
  have hG0 : 0 ≤ 2 ^ 12 * (CΦ / r) * Φ0 * R ^ 4 * (h * α') := by
    have : 0 ≤ CΦ / r := div_nonneg (by linarith only [hCΦ]) hr.le
    positivity
  refine ⟨?_, fun hsmall => ?_⟩
  · -- `eq:jet-cancellation`: the small factors `0 < ε ≤ ε₀`
    set c := r / (2 ^ 12 * R * h * α) with hc
    have hc0 : 0 < c := by positivity
    set ε₀ := min 1 c with hε₀
    have hε₀pos : 0 < ε₀ := lt_min one_pos hc0
    have hε₀1 : ε₀ ≤ 1 := min_le_left _ _
    have hε₀c : ε₀ ≤ c := min_le_right _ _
    have hε₀2 : ε₀ ≤ (ε₁ : ℝ) / 2 := by
      refine hε₀c.trans ?_
      rw [hc, hε₁v, div_div]
      exact div_le_div_of_nonneg_left hr.le (by positivity) (by nlinarith only [hR, hha])
    set A := Cnc * (1 + CΦ / r) ^ 4 * Φ0 * R ^ 4 * h ^ 2 * α * α' *
      (h ^ (2 + β) + R * (ϑ + Real.exp (-δ * R / 64))) with hAdef
    have hA : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ‖(fun ε : ℂ => fderiv ℂ (Wsum Wf) (ε • B) δB) ε‖ ≤ ε * A := by
      intro ε hε hεε₀
      have hεc : ε * (2 ^ 12 * R * h * α) ≤ r := by
        have := (hεε₀.trans hε₀c)
        rw [hc, le_div_iff₀ (by positivity)] at this
        exact this
      have := hNC G hG q R h r CΦ Φ0 ϑ (ε * α) α' β Γ Xs Wf Φx hR h0 h1 hr hr1 hCΦ hΦ0 hϑ H (by positivity)
        (by nlinarith only [hεε₀, hε₀1, hα1, hα0, hε]) hα'0 hα'1 hβ0 hβ1 (by linarith only [hεc])
        ((ε : ℂ) • B) δB (hB.smul Γ hε.le) hδB hQ2
      refine this.trans_eq ?_
      rw [hAdef]; ring
    have hJ := Jet.jet_cancellation hε₁pos hd hb hg0 hε₀pos hε₀1 hε₀2 hA
    rw [hcf, hcf, hcf] at hJ
    refine hJ.trans ?_
    -- `A ≥ 0`
    have hA0 : 0 ≤ A := by
      have := (norm_nonneg _).trans (hA ε₀ hε₀pos le_rfl)
      exact nonneg_of_mul_nonneg_right (by linarith only [this]) hε₀pos
    -- `2Gε₀³ε₁^{-4} ≤ (C_Φ/r²)Φ⁰Rh²αα'`
    have hX : 2 * (2 ^ 12 * (CΦ / r) * Φ0 * R ^ 4 * (h * α')) * ε₀ ^ 3 / (ε₁ : ℝ) ^ 4 ≤
        CΦ / r ^ 2 * Φ0 * R * h ^ 2 * α * α' := by
      have hc3 : ε₀ ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ hε₀pos.le hε₀c 3
      have heq : 2 * (2 ^ 12 * (CΦ / r) * Φ0 * R ^ 4 * (h * α')) * c ^ 3 / (ε₁ : ℝ) ^ 4 =
          CΦ / r ^ 2 * Φ0 * R * h ^ 2 * α * α' / 2 ^ 23 := by
        rw [hc, hε₁v]; field_simp
      have hY0 : 0 ≤ CΦ / r ^ 2 * Φ0 * R * h ^ 2 * α * α' := by
        have : 0 ≤ CΦ := by linarith only [hCΦ]
        positivity
      calc 2 * (2 ^ 12 * (CΦ / r) * Φ0 * R ^ 4 * (h * α')) * ε₀ ^ 3 / (ε₁ : ℝ) ^ 4 ≤
            2 * (2 ^ 12 * (CΦ / r) * Φ0 * R ^ 4 * (h * α')) * c ^ 3 / (ε₁ : ℝ) ^ 4 := by
            gcongr
        _ = CΦ / r ^ 2 * Φ0 * R * h ^ 2 * α * α' / 2 ^ 23 := heq
        _ ≤ CΦ / r ^ 2 * Φ0 * R * h ^ 2 * α * α' := div_le_self hY0 (by norm_num)
    -- `ε₀^{-2} ≤ max{1, (2¹²Rhα/r)²}`
    have hM : 1 / ε₀ ^ 2 ≤ max 1 ((2 ^ 12 * R * h * α / r) ^ 2) := by
      rcases le_total 1 c with h1c | h1c
      · rw [hε₀, min_eq_left h1c]; simp
      · rw [hε₀, min_eq_right h1c, hc]
        refine le_trans (le_of_eq ?_) (le_max_right _ _)
        field_simp
    have hX0 : 0 ≤ 2 * (2 ^ 12 * (CΦ / r) * Φ0 * R ^ 4 * (h * α')) * ε₀ ^ 3 / (ε₁ : ℝ) ^ 4 := by positivity
    calc 41 * (A + 2 * (2 ^ 12 * (CΦ / r) * Φ0 * R ^ 4 * (h * α')) * ε₀ ^ 3 / (ε₁ : ℝ) ^ 4) / ε₀ ^ 2 =
          41 * (A + 2 * (2 ^ 12 * (CΦ / r) * Φ0 * R ^ 4 * (h * α')) * ε₀ ^ 3 / (ε₁ : ℝ) ^ 4) * (1 / ε₀ ^ 2) := by
          ring
      _ ≤ 41 * (A + CΦ / r ^ 2 * Φ0 * R * h ^ 2 * α * α') * max 1 ((2 ^ 12 * R * h * α / r) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl hX) (by norm_num)) hM (by positivity)
            (by have := (add_nonneg hA0 hX0).trans (add_le_add le_rfl hX); positivity)
      _ = _ := by rw [hAdef]; ring
  · -- `eq:jet-remainder`
    have hε₁2 : 2 ≤ (ε₁ : ℝ) := by
      rw [hε₁v, le_div_iff₀ hha]; linarith only [hsmall]
    have hrem := Jet.jet_remainder hε₁pos hε₁2 hd hb hg0
    rw [hcf, hcf, hcf] at hrem
    simp only [one_smul] at hrem
    refine hrem.trans_eq ?_
    rw [hε₁v]
    field_simp

end RetainedNear
end CoreLean

end
