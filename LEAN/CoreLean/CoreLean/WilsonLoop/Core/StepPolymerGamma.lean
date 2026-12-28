module

public import CoreLean.WilsonLoop.Core.StepInnerNums
public import CoreLean.WilsonLoop.Core.StepPotentialNums

@[expose] public section

/-!
# The numbers of the inner integral and of the outer potentials for one small `γ`

Core (`BALABAN_CORE.tex`), the proof of `thm:step-density` ("The conditions which hold for small `γ`"): the numbers of the inner integral with the potentials of a density, of the shifted data, and
of the outer potentials, in the form of `HasPart.densityPolymer`.

* `outerPotentialConst_mono`: the constant of the outer potentials grows with the bound of the outer field.
* `exists_gamma_polymerNums`: **the numbers for one small `γ`.**
-/

open Finset Filter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices WalkFamilies

/-- The constant of the outer potentials grows with the bound of the outer field. -/
theorem outerPotentialConst_mono {𝔫 : FluctNums} {M tin y T : ℝ} (hC : 0 ≤ 𝔫.C₁₀) (hε : 0 ≤ 𝔫.εf) (hM : 0 ≤ M) (ht : 0 ≤ tin) (hy : 0 ≤ y) (hyT : y ≤ T) :
    outerPotentialConst 𝔫 M tin y ≤ outerPotentialConst 𝔫 M tin T := by
  unfold outerPotentialConst
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 := mul_le_mul hyT (add_le_add_right hyT tin) (by positivity) (hy.trans hyT)
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 64 * M ^ 8)
  linarith only [h2]

/-- **The numbers of the inner integral and of the outer potentials for one small `γ`**, in the form of `HasPart.densityPolymer`. The threshold is `ε^f = (8/3 + 2K₂)ϑ_n`, the outer field is at
most `T₂ = 2K₂E + 1` with `E = ϑ_n/g_n`, the number `ε'_V` is small against the constants, the old terms are at most `ε₂ ≤ τ`, and `β'` bounds the outer potentials. -/
theorem exists_gamma_polymerNums (D : ThresholdData) (hp₀ : 0 < D.p₀) (hq₀ : 0 ≤ D.q₀) (hq₁ : D.q₁ = D.q₀) {F : ActNums} {N d L eM : ℕ} {cA CA Cr κ E₀ CW K₁ K₂ cR β Kte Ce : ℝ}
    (𝔫 : FluctNums) (hC₁₀ : 0 < 𝔫.C₁₀) (hE₀ : 1 ≤ E₀) (hc : ActConst F N d cA CA Cr) (hL : 49 ≤ L) (hκ10 : 10 * (2 ^ 9 * (6 * Real.log 2 + 2)) ≤ κ)
    (hκM : 2 ^ 17 * (4 * κ + 1) ≤ F.δI * (L : ℝ) ^ eM) (hexp : CA * Real.exp (32 * (4 * κ + 1)) * Real.exp (-cA * (L : ℝ) ^ eM) ≤ cA * (((L : ℝ) ^ eM) ^ (4 : ℕ))⁻¹) (hCW : 0 < CW)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 < K₂) (hW : 4 * (CW * K₁) ≤ 1) (hcR : 0 < cR) (hβ : 0 < β) (hKte : 0 ≤ Kte) (hCe : 0 ≤ Ce) :
    ∃ η τ₀ c₀ : ℝ, 0 < η ∧ 0 < τ₀ ∧ 0 < c₀ ∧ ∀ {ε' cθ ch β' εm : ℝ}, 0 < ε' → ε' ≤ τ₀ → 0 < cθ → cθ ≤ c₀ → 0 < ch → ch ≤ c₀ → 0 < β' → 0 < εm →
    ∃ τ γ₅ : ℝ, 0 < τ ∧ 0 < γ₅ ∧ γ₅ < 1 ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ → ∀ {s : StepNumbers} {C : CubeSystem}, s.IsAdmissible { D with γ := γ, γ_pos := hγ } C → C.L = L →
      ∀ {n : ℕ}, n < C.k → ∀ {E θ δ y εf : ℝ}, E = s.ϑ n / s.g n → θ = s.turnRadius C.k cθ (n + 1) → δ = 2 * s.bdFieldRadius C.k ch (n + 1) →
        y = (1 + θ) * (K₂ * E + 5 * ((s.g n)⁻¹ * δ)) → εf = (8 / 3 + 2 * K₂) * s.ϑ n →
        (0 < E ∧ 0 < θ ∧ θ ≤ 1 ∧ 0 < δ ∧ δ ≤ 1 / 32 ∧ 0 < y ∧ y ≤ 2 * K₂ * E + 1) ∧ (0 < εf ∧ εf ≤ εm ∧ s.g n * (5 / 3 * E) ≤ εf ∧ s.g n * y ≤ εf) ∧
        2 ^ 11 * PolymerGrid.C7 * epsHm cA E₀ ε' κ L ((L : ℝ) ^ eM) E (thM F N Cr ((L : ℝ) ^ eM) η) ≤ β ∧
        ∀ {S T : SeqDom} {CD Dd rr ε₂ : ℝ}, S.L = L → S.mM = eM → F.meanBd T CD ≤ CW → cR * C.R (n + 1) ≤ F.δI / 8 * Dd → tailEpsCst F T CD ((L : ℝ) ^ eM) κ ≤ Kte →
          Real.exp (-(F.δI / 16 * rr)) ≤ Ce * Real.exp (-(cR * C.R (n + 1))) → 0 ≤ ε₂ → ε₂ ≤ τ →
          InnerNums F S T N d CD cA CA Cr κ E₀ θ (K₁ * E) (K₂ * E) ((s.g n)⁻¹ * δ) Dd E (2 * K₂ * E + 1) η (E ^ 2 + CA * ((L : ℝ) ^ eM) ^ (4 : ℕ)) ε' ∧
          ∃ E₁ : ℝ, 1 ≤ E₁ ∧ E₀ * outerPotentialConst (𝔫.withThreshold εf) ((L : ℝ) ^ eM) (5 / 3 * E) y ≤ E₁ * (𝔫.C₁₀ * εf * ((L : ℝ) ^ eM) ^ 𝔫.q) ∧
            0 ≤ 𝔫.C₁₀ * εf * ((L : ℝ) ^ eM) ^ 𝔫.q + (𝔫.C₁₀ * E₀ * εf * ((L : ℝ) ^ eM) ^ 𝔫.q + ε₂) / E₁ ∧
            𝔫.C₁₀ * εf * ((L : ℝ) ^ eM) ^ 𝔫.q + (𝔫.C₁₀ * E₀ * εf * ((L : ℝ) ^ eM) ^ 𝔫.q + ε₂) / E₁ + F.tailEps T CD ((L : ℝ) ^ eM) κ rr E (2 * K₂ * E + 1) ≤ ε' ∧
            (E₁ + 32 * ((L : ℝ) ^ eM) ^ (8 : ℕ) * E ^ 2) *
              (𝔫.C₁₀ * εf * ((L : ℝ) ^ eM) ^ 𝔫.q + (𝔫.C₁₀ * E₀ * εf * ((L : ℝ) ^ eM) ^ 𝔫.q + ε₂) / E₁ + F.tailEps T CD ((L : ℝ) ^ eM) κ rr E (2 * K₂ * E + 1)) ≤ E₀ * ε' ∧
            0 ≤ E₀ * outerPotentialConst (𝔫.withThreshold εf) ((L : ℝ) ^ eM) (5 / 3 * E) y + (𝔫.C₁₀ * E₀ * εf * ((L : ℝ) ^ eM) ^ 𝔫.q + ε₂) ∧
            E₀ * outerPotentialConst (𝔫.withThreshold εf) ((L : ℝ) ^ eM) (5 / 3 * E) y + (𝔫.C₁₀ * E₀ * εf * ((L : ℝ) ^ eM) ^ 𝔫.q + ε₂) ≤ β' := by
  obtain ⟨η, τ₀, c₀, hη, hτ₀, hc₀, H⟩ := exists_gamma_innerNums D hp₀ hq₀ hq₁ hc hL hκ10 hκM hexp hCW hK₁ hK₂ hW hcR hβ (E₀ := E₀)
  obtain ⟨c₁, hc₁, H₃⟩ := exists_gamma_mean D hp₀ hq₀ hq₁ hCW hK₁ hK₂ hη hW hcR
  refine ⟨η, τ₀, min c₀ c₁, hη, hτ₀, lt_min hc₀ hc₁, fun {ε' cθ ch β' εm} hε' hε'τ hcθ hcθc hch hchc hβ' hεm => ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  obtain ⟨M, hM⟩ : ∃ M, M = (L : ℝ) ^ eM := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; exact one_le_pow₀ hL1
  rw [← hM] at H ⊢
  obtain ⟨γ₁, g1, g1', H₁⟩ := H hε' hε'τ hcθ (hcθc.trans (min_le_left _ _)) hch (hchc.trans (min_le_left _ _))
  obtain ⟨γ₃, g3, -, H₃⟩ := H₃ hcθ (hcθc.trans (min_le_right _ _)) hch (hchc.trans (min_le_right _ _))
  -- one number `σ` for both conditions on the potentials
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = min ε' β' := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; exact lt_min hε' hβ'
  have hσε : σ ≤ ε' := hσ ▸ min_le_left _ _
  have hσβ : σ ≤ β' := hσ ▸ min_le_right _ _
  obtain ⟨γ₂, g2, -, H₂⟩ := exists_gamma_potential D hp₀ hq₁ 𝔫 hC₁₀ hM1 hE₀ hK₂ (Kt := Kte * Ce) (mul_nonneg hKte hCe) hcR hεm hσ0
  refine ⟨σ / 8, min γ₁ (min γ₂ γ₃), by positivity, lt_min g1 (lt_min g2 g3), (min_le_left _ _).trans_lt g1', ?_⟩
  intro γ hγ hγ5 s C hs hCL n hn E θ δ y εf hE hθ hδ hy hεf
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7⟩ := H₁ γ hγ (hγ5.trans (min_le_left _ _)) hs hCL hn hE hθ hδ
  obtain ⟨⟨k1, k2, k3, k4⟩, k5⟩ := H₂ γ hγ (hγ5.trans ((min_le_right _ _).trans (min_le_left _ _))) hs hn hE rfl hεf
  obtain ⟨-, h8, -⟩ := H₃ γ hγ (hγ5.trans ((min_le_right _ _).trans (min_le_right _ _))) hs (by omega) hn hE hθ hδ (lam := 0) (R := E ^ 2) le_rfl (Real.exp_pos _).le (hE ▸ le_rfl)
  have hg0 : 0 < s.g n := (hs.ĝ_pos n hn.le).trans_le (hs.ĝ_le_g n hn.le)
  have hy0 : 0 < y := by rw [hy]; positivity
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hyT : y ≤ 2 * K₂ * E + 1 := hy.trans_le h8.le
  have hout : outerPotentialConst (𝔫.withThreshold εf) M (5 / 3 * E) y ≤ outerPotentialConst (𝔫.withThreshold εf) M (5 / 3 * E) (2 * K₂ * E + 1) :=
    outerPotentialConst_mono hC₁₀.le k1.le hM0 (by positivity) hy0.le hyT
  have hout0 : 0 ≤ outerPotentialConst (𝔫.withThreshold εf) M (5 / 3 * E) y := by
    have a1 : 0 ≤ (𝔫.withThreshold εf).C₁₀ := hC₁₀.le
    have a2 : 0 ≤ (𝔫.withThreshold εf).εf := k1.le
    unfold outerPotentialConst
    positivity
  have hE0 : 0 ≤ E₀ := zero_le_one.trans hE₀
  refine ⟨⟨h1, h2, h3, h4, h5, hy0, hyT⟩, ⟨k1, k2, ?_, (mul_le_mul_of_nonneg_left hyT hg0.le).trans k3⟩, h6, fun {S T CD Dd rr ε₂} hSL hSM hCWT hDd hKT hrr hε₂ hε₂τ =>
    ⟨h7 hSL hSM hCWT hDd, ?_⟩⟩
  · refine (mul_le_mul_of_nonneg_left ?_ hg0.le).trans k4
    have b1 : 0 ≤ 2 * K₂ * E + 1 := by positivity
    linarith only [b1]
  obtain ⟨te, hte⟩ : ∃ te, te = Kte * Ce * Real.exp (-(cR * C.R (n + 1))) * (2 * K₂ * E + 1) * E := ⟨_, rfl⟩
  have hT0 : 0 ≤ 2 * K₂ * E + 1 := by positivity
  have hte0 : 0 ≤ te := by rw [hte]; positivity
  have hteb : F.tailEps T CD M κ rr E (2 * K₂ * E + 1) ≤ te := by
    refine (F.tailEps_le T CD M κ rr h1.le hT0).trans ?_
    have b1 := mul_le_mul hKT hrr (Real.exp_pos _).le hKte
    have b2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b1 hT0) h1.le
    rw [hte]
    exact b2.trans (le_of_eq (by ring))
  obtain ⟨E₁, a1, a2, a3, a4, a5, a6⟩ := k5 hε₂ hε₂τ hte0 hte.le
  refine ⟨E₁, a1, (mul_le_mul_of_nonneg_left hout hE0).trans a2, a3, (add_le_add_right hteb _).trans (a4.trans hσε), ?_, by positivity,
    (add_le_add_left (mul_le_mul_of_nonneg_left hout hE0) _).trans (a6.trans hσβ)⟩
  exact (mul_le_mul_of_nonneg_left (add_le_add_right hteb _) (by positivity)).trans (a5.trans (mul_le_mul_of_nonneg_left hσε hE0))

end CoreLean.WilsonLoop

end
