module

public import CoreLean.WilsonLoop.Core.StepPotentialNums
public import CoreLean.WilsonLoop.Core.StepTurnRadii

@[expose] public section

/-!
# The numbers of the inner integral of a step for small `γ`

Core (`BALABAN_CORE.tex`), the proof of `thm:step-density`: the conditions of the terms `𝖤^ã(X)` on the thresholds, the radii of the rotations and of the boundary field, the
constants of the activities, and the number `ε'_V` of the shifted data hold together for all small `γ`.

* `InnerNums`: the numbers of the inner integral.
* `exists_gamma_innerNums`: **they hold for small `γ`, with a fixed number `ε'_V`, and the bound of `𝖤^ã(X)` is at most a given number `β`.**
-/

open Filter
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedUnit RetainedSmallField WalkBridge WalkLocal PartitionUnity MultiscaleAverages WalkFamilies

namespace WilsonLoop

/-- **The numbers of the inner integral of a step** in the form of `HasPart.innerPolymer`: the radius `R` of the parameters of the walks, the bounds `φ₁`, `φ₂` of the outer variable near the
inner bonds and everywhere, `y = g⁻¹δ` of the boundary field, `1 + θ` of the rotations, the thresholds `t` and `T₂`, the radius `η` of the imaginary part of the mean, and the constant
`ε'` of the shifted data. -/
structure InnerNums (F : ActNums) (S : SeqDom) (Tw : SeqDom) (N d : ℕ) (CD cA CA Cr κ E₀ θ φ₁ φ₂ y D t T₂ η R ε' : ℝ) : Prop where
  CA_ge : 1 ≤ CA * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ)
  CA_le : CA * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ) ≤ R
  one_lt : 1 < R
  φ₁_nonneg : 0 ≤ φ₁
  φ₂_nonneg : 0 ≤ φ₂
  θ_nonneg : 0 ≤ θ
  θ_le : θ ≤ 1
  outer : (1 + θ) * (φ₂ + 5 * y) < T₂
  mean : F.meanBd Tw CD * ((1 + θ) * (φ₁ + 5 * y) + Real.exp (-(F.δI / 8 * D)) * ((1 + θ) * (φ₂ + 5 * y))) < 1 / 3 * t
  im : F.meanBd Tw CD * ((1 + θ) * (φ₁ + 5 * y) + Real.exp (-(F.δI / 8 * D)) * ((1 + θ) * (φ₂ + 5 * y))) / R +
    F.meanBd Tw CD * ((6 * θ * φ₂ + 10 * y) + Real.exp (-(F.δI / 8 * D)) * (6 * θ * φ₂ + 10 * y)) < η
  const : ActConst F N d cA CA Cr
  η_nonneg : 0 ≤ η
  cond : ActCond F S cA CA κ ε' (4 / 3 * t)
  thM_le : thM F N Cr ((S.L : ℝ) ^ S.mM) η ≤ 1
  epsHm_le : 2 ^ 11 * epsHm cA E₀ ε' κ S.L ((S.L : ℝ) ^ S.mM) t (thM F N Cr ((S.L : ℝ) ^ S.mM) η) ≤ PolymerGrid.c7 * Real.exp (-(15 / 4 * κ))

/-- **The numbers of the inner integral for small `γ`.** The constants are chosen in this order: the constants `c_A`, `C_A`, `C_r` of the activities, the bound `C_W` of the mean, the
bounds `K₁ϑ/g`, `K₂ϑ/g` of the outer variable with `4C_WK₁ ≤ 1`, the radius `η`, the number `ε'_V ≤ τ`, the constants `c_θ`, `c_h ≤ c₀` of the radii, and then `γ`. The radius of the
parameters of the walks is `R = (ϑ_n/g_n)² + C_AM⁴`. -/
theorem exists_gamma_innerNums (D : ThresholdData) (hp₀ : 0 < D.p₀) (hq₀ : 0 ≤ D.q₀) (hq₁ : D.q₁ = D.q₀) {F : ActNums} {N d L eM : ℕ} {cA CA Cr κ E₀ CW K₁ K₂ cR β : ℝ}
    (hc : ActConst F N d cA CA Cr) (hL : 49 ≤ L) (hκ10 : 10 * (2 ^ 9 * (6 * Real.log 2 + 2)) ≤ κ) (hκM : 2 ^ 17 * (4 * κ + 1) ≤ F.δI * (L : ℝ) ^ eM)
    (hexp : CA * Real.exp (32 * (4 * κ + 1)) * Real.exp (-cA * (L : ℝ) ^ eM) ≤ cA * (((L : ℝ) ^ eM) ^ (4 : ℕ))⁻¹) (hCW : 0 < CW) (hK₁ : 0 ≤ K₁) (hK₂ : 0 < K₂)
    (hW : 4 * (CW * K₁) ≤ 1) (hcR : 0 < cR) (hβ : 0 < β) :
    ∃ η τ c₀ : ℝ, 0 < η ∧ 0 < τ ∧ 0 < c₀ ∧ ∀ {ε' cθ ch : ℝ}, 0 < ε' → ε' ≤ τ → 0 < cθ → cθ ≤ c₀ → 0 < ch → ch ≤ c₀ → ∃ γ₅ : ℝ, 0 < γ₅ ∧ γ₅ < 1 ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ →
      ∀ {s : StepNumbers} {C : CubeSystem}, s.IsAdmissible { D with γ := γ, γ_pos := hγ } C → C.L = L → ∀ {n : ℕ}, n < C.k → ∀ {t θ δ : ℝ}, t = s.ϑ n / s.g n →
        θ = s.turnRadius C.k cθ (n + 1) → δ = 2 * s.bdFieldRadius C.k ch (n + 1) →
        (0 < t ∧ 0 < θ ∧ θ ≤ 1 ∧ 0 < δ ∧ δ ≤ 1 / 32) ∧ 2 ^ 11 * PolymerGrid.C7 * epsHm cA E₀ ε' κ L ((L : ℝ) ^ eM) t (thM F N Cr ((L : ℝ) ^ eM) η) ≤ β ∧
          ∀ {S T : SeqDom} {CD Dd : ℝ}, S.L = L → S.mM = eM → F.meanBd T CD ≤ CW → cR * C.R (n + 1) ≤ F.δI / 8 * Dd →
            InnerNums F S T N d CD cA CA Cr κ E₀ θ (K₁ * t) (K₂ * t) ((s.g n)⁻¹ * δ) Dd t (2 * K₂ * t + 1) η (t ^ 2 + CA * ((L : ℝ) ^ eM) ^ (4 : ℕ)) ε' := by
  have hc' := hc
  obtain ⟨hcA, -, hCA, hCr, -⟩ := hc'
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast le_trans (by norm_num) hL
  obtain ⟨M, hM⟩ : ∃ M, M = (L : ℝ) ^ eM := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; exact one_le_pow₀ hL1
  have hM0 : 0 < M := one_pos.trans_le hM1
  have hCAM : 2 ≤ CA * M ^ (4 : ℕ) := hCA.trans (le_mul_of_one_le_right (by linarith only [hCA]) (one_le_pow₀ hM1))
  obtain ⟨Cθ, hCθ⟩ : ∃ Cθ, Cθ = Cr * ((F.C₀ N + F.γf / 8) ^ (2 : ℕ) * (8 * M ^ (4 : ℕ))) := ⟨_, rfl⟩
  have hCθ0 : 0 ≤ Cθ := by rw [hCθ]; positivity
  have hth : ∀ η, thM F N Cr M η = Cθ * η ^ 2 := fun η => by rw [hCθ]; unfold thM; ring
  obtain ⟨η, τ, hη, hτ, h1, h2⟩ := exists_inner_nums (E₀ := E₀) (κ := κ) (L := (L : ℝ)) hcA (one_pos.trans_le hL1) hM0 zero_le_one hCθ0 hβ
  obtain ⟨c₀, hc₀, h3⟩ := exists_gamma_mean D hp₀ hq₀ hq₁ hCW hK₁ hK₂ hη hW hcR
  refine ⟨η, τ, c₀, hη, hτ, hc₀, fun {ε' cθ ch} hε0 hετ hcθ0 hcθ hch0 hch => ?_⟩
  obtain ⟨γ₁, g1, g1', H₁⟩ := h3 hcθ0 hcθ hch0 hch
  obtain ⟨E₁, hE₁⟩ := exists_wM_le hcA hM0 hε0
  obtain ⟨γ₂, g2, -, H₂⟩ := exists_gamma_outer D hp₀ hq₁ (E₁ := E₁) (cR := cR) (Ct := 0) (Cs := 0) (cs := 1) hcR le_rfl le_rfl one_pos
  obtain ⟨h4, h5⟩ := h2 ε' hε0 hετ
  refine ⟨min γ₁ γ₂, lt_min g1 g2, (min_le_left _ _).trans_lt g1', fun γ hγ hγ5 {s C} hs hCL {n} hn {t θ δ} ht hθ hδ => ?_⟩
  have h6 := (hE₁ t (ht ▸ (H₂ γ hγ (hγ5.trans (min_le_right _ _)) hs hn).1)).trans_eq (one_mul ε').symm
  obtain ⟨h7, h8⟩ := h5 t h6
  have h9 := fun {lam : ℝ} => H₁ γ hγ (hγ5.trans (min_le_left _ _)) hs (by omega) hn (lam := lam) (R := t ^ 2 + CA * M ^ (4 : ℕ)) ht hθ hδ
  have hR0 : t ^ 2 ≤ t ^ 2 + CA * M ^ (4 : ℕ) := le_add_of_nonneg_right (by linarith only [hCAM])
  have k0 := (h9 le_rfl (Real.exp_pos _).le hR0).1
  rw [← hM, hth]
  refine ⟨k0, h8, fun {S T CD Dd} hSL hSM hWB hDd => ?_⟩
  obtain ⟨ht0, hθ0, hθ1, hδ0, -⟩ := k0
  obtain ⟨-, m1, m2, m3⟩ := h9 (Real.exp_pos (-(F.δI / 8 * Dd))).le (Real.exp_le_exp.2 (neg_le_neg hDd)) hR0
  have hSM' : (S.L : ℝ) ^ S.mM = M := by rw [hSL, hSM, hM]
  have hy : 0 ≤ (s.g n)⁻¹ * δ := mul_nonneg (inv_nonneg.2 ((hs.ĝ_pos n hn.le).trans_le (hs.ĝ_le_g n hn.le)).le) hδ0.le
  have hE := (Real.exp_pos (-(F.δI / 8 * Dd))).le
  have b1 : 0 ≤ (1 + θ) * (K₁ * t + 5 * ((s.g n)⁻¹ * δ)) + Real.exp (-(F.δI / 8 * Dd)) * ((1 + θ) * (K₂ * t + 5 * ((s.g n)⁻¹ * δ))) := by positivity
  have b2 : 0 ≤ (6 * θ * (K₂ * t) + 10 * ((s.g n)⁻¹ * δ)) + Real.exp (-(F.δI / 8 * Dd)) * (6 * θ * (K₂ * t) + 10 * ((s.g n)⁻¹ * δ)) := by positivity
  have hRp : 0 < t ^ 2 + CA * M ^ (4 : ℕ) := by linarith only [hCAM, sq_nonneg t]
  exact {
    CA_ge := by rw [hSM']; linarith only [hCAM]
    CA_le := by rw [hSM']; exact le_add_of_nonneg_left (sq_nonneg t)
    one_lt := by linarith only [hCAM, sq_nonneg t]
    φ₁_nonneg := mul_nonneg hK₁ ht0.le
    φ₂_nonneg := mul_nonneg hK₂.le ht0.le
    θ_nonneg := hθ0.le
    θ_le := hθ1
    outer := m1
    mean := (mul_le_mul_of_nonneg_right hWB b1).trans_lt m2
    im := (add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hWB b1) hRp.le) (mul_le_mul_of_nonneg_right hWB b2)).trans_lt m3
    const := hc
    η_nonneg := hη.le
    cond := {
      L49 := hSL ▸ hL
      κ10 := hκ10
      κM := by rw [hSM', hM]; exact hκM
      exp := by rw [hSM', hM]; exact hexp
      εV0 := hε0
      t0 := by positivity
      εA := by rw [hSM']; exact h4 }
    thM_le := by rw [hSM', hth]; exact h1
    epsHm_le := by rw [hSM', hSL, hth]; exact h7 }

end WilsonLoop

end CoreLean

end
