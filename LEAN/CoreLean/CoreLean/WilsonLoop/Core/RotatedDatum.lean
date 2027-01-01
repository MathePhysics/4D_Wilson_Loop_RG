module

public import CoreLean.WilsonLoop.Core.ComparisonAverages
public import CoreLean.WilsonLoop.Core.FlowDatum
public import CoreLean.WilsonLoop.Core.MovedAverageBond
public import CoreLean.WilsonLoop.Core.ProductLipschitz

/-!
# The datum of the flow after a rotation of the field

Let `W` and `Γ` be two configurations near a gauge field whose averages on a bond `c` of a layer are related by
`M(W)(c) = θ(c₋) e^{isE(c)} M(Γ)(c) θ(c₊)⁻¹`, and let `ĝ = e^{if}` be a transformation of the fine lattice with small
covariant differences.  The quotient `ϖ = θĝ⁻¹` then changes little along the bond, and the remainder of the
datum formed with the rotated field `Ad_ĝ𝒜` is small with `ϖ - 1`, with `E`, and with the difference of `W` and `Γ`
(Core, `lem:collar-flow`, `eq:gauge-oscillation`, `eq:flow-datum`, `eq:flow-remainder`).

Both follow from the configuration `𝐔 = Γ^ĝ`.  It is near `W`, its average is `ĝ(c₋)M(Γ)(c)ĝ(c₊)⁻¹`, and
the derivative of its average in the direction `Ad_ĝ𝒜` is `Ad_{ĝ(c₋)}` of that of `Γ` in the direction `𝒜`.

## Main statements

* `CoreLean.WilsonLoop.exists_expU_rotated`: the form of `Γ^ĝ` at a bond.
* `CoreLean.WilsonLoop.exists_rotated_datum_le`.

## References

* Core `lem:collar-flow`, `prop:relative-average-order`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages PairConcrete RetainedGauge
  RetainedVariational RetainedUnit BlockPaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### Products of matrices near `1` -/

theorem norm_mul_sub_one_le [NeZero N] {X Y : Mat} {a b : ℝ} (ha : 0 ≤ a) (hX : ‖X - 1‖ ≤ a) (hY : ‖Y - 1‖ ≤ b) :
    ‖X * Y - 1‖ ≤ a + b + a * b := by
  have h₁ : X * Y - 1 = (X - 1) * Y + (Y - 1) := by rw [sub_mul, one_mul]; abel
  have h₂ : ‖Y‖ ≤ 1 + b := by
    have h₃ := norm_add_le (Y - 1) (1 : Mat)
    rw [sub_add_cancel, norm_one] at h₃
    linarith only [h₃, hY]
  rw [h₁]
  refine (norm_add_le _ _).trans ?_
  have h₃ := (norm_mul_le (X - 1) Y).trans (mul_le_mul hX h₂ (norm_nonneg _) ha)
  linarith only [h₃, hY]

/-- Conjugation by a matrix near `1`. -/
theorem norm_Ad_sub_le_of_near [NeZero N] {V : (Mat)ˣ} {δ : ℝ} (hδ : δ ≤ 1 / 2) (hV : ‖(V : Mat) - 1‖ ≤ δ)
    (X : Mat) : ‖Ad V X - X‖ ≤ 4 * δ * ‖X‖ := by
  have hδ₀ : 0 ≤ δ := (norm_nonneg _).trans hV
  have h₁ := Units.norm_inv_sub_one_le_two_mul V hV hδ
  have h₂ : ‖((V⁻¹ : (Mat)ˣ) : Mat)‖ ≤ 2 := by
    have h₃ := norm_add_le (((V⁻¹ : (Mat)ˣ) : Mat) - 1) (1 : Mat)
    rw [sub_add_cancel, norm_one] at h₃
    linarith only [h₁, h₃, hδ]
  refine (norm_Ad_sub_le V X).trans ?_
  have h₃ : 2 * ‖(V : Mat) - 1‖ * ‖X‖ ≤ 2 * δ * ‖X‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV zero_le_two) (norm_nonneg X)
  refine (mul_le_mul h₃ h₂ (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem expU_I_smul_psi_of_lt {X Y : Mat} (hX : ‖X‖ < 1 / 4) (hY : ‖Y‖ < 1 / 4) :
    expU (Complex.I • psi X Y) = expU (Complex.I • X) * expU (Complex.I • Y) := by
  refine Units.ext ?_
  rw [Units.val_mul, expU_val, expU_val, expU_val]
  exact exp_I_psi (norm_add_norm_lt_log_two hX hY)

/-- **The form of a rotated bond**: `e^{if}e^{iY}e^{-if'} = e^{iT}` with `‖T - Y‖ ≤ 2‖f - f'‖ + 200 φ ‖Y‖` for
`‖f‖, ‖f'‖ ≤ φ ≤ 1/512` and `‖Y‖ ≤ 1/512`. -/
theorem exists_expU_rotated {f f' Y : Mat} {φ : ℝ} (hφ : φ ≤ 1 / 512) (hf : ‖f‖ ≤ φ) (hf' : ‖f'‖ ≤ φ)
    (hY : ‖Y‖ ≤ 1 / 512) :
    ∃ T : Mat, expU (Complex.I • T) = expU (Complex.I • f) * expU (Complex.I • Y) * (expU (Complex.I • f'))⁻¹ ∧
      ‖T - Y‖ ≤ 2 * ‖f - f'‖ + 200 * (φ * ‖Y‖) := by
  have hφ₀ : 0 ≤ φ := (norm_nonneg f).trans hf
  have h₀ : ‖(0 : Mat)‖ ≤ 1 / 8 := by rw [norm_zero]; norm_num
  have hYn := norm_nonneg Y
  have hfY : φ * ‖Y‖ ≤ 1 / 512 * ‖Y‖ := mul_le_mul_of_nonneg_right hφ hYn
  have e₁ := norm_psi_sub_psi_sub_sub_le (X := (0 : Mat)) (Y := (0 : Mat)) (X' := f) (Y' := Y) h₀ h₀
    (by linarith only [hf, hφ]) (by linarith only [hY])
  have h₁ : psi (0 : Mat) (0 : Mat) = 0 := psi_zero_right (by rw [norm_zero]; norm_num)
  rw [h₁, sub_zero, sub_zero, sub_zero, norm_zero, zero_mul, add_zero] at e₁
  have e₂ : ‖Y‖ * ‖f‖ ≤ φ * ‖Y‖ := (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right hf hYn)
  have e₃ : ‖psi f Y - f - Y‖ ≤ 64 * (φ * ‖Y‖) := e₁.trans (mul_le_mul_of_nonneg_left e₂ (by norm_num))
  obtain ⟨P, hP⟩ : ∃ P : Mat, P = psi f Y := ⟨_, rfl⟩
  rw [← hP] at e₃
  have e₄ : ‖P - f‖ ≤ 9 / 8 * ‖Y‖ := by
    have h₂ := norm_add_le (P - f - Y) Y
    rw [sub_add_cancel] at h₂
    linarith only [h₂, e₃, hfY]
  have e₅ : ‖P‖ ≤ 1 / 128 := by
    have h₂ := norm_add_le (P - f) f
    rw [sub_add_cancel] at h₂
    linarith only [h₂, e₄, hY, hf, hφ]
  have h₂ : psi f (-f) = 0 := by
    have h₃ := RetainedUnit.psi_neg_self (X := -f)
    rwa [neg_neg] at h₃
  have e₆ := norm_psi_sub_psi_sub_sub_le (X := f) (Y := -f) (X' := P) (Y' := -f')
    (by linarith only [hf, hφ]) (by rw [norm_neg]; linarith only [hf, hφ]) (by linarith only [e₅])
    (by rw [norm_neg]; linarith only [hf', hφ])
  rw [h₂, sub_zero, norm_neg] at e₆
  have h₃ : (-f' - -f : Mat) = f - f' := by abel
  rw [h₃] at e₆
  refine ⟨psi P (-f'), ?_, ?_⟩
  · rw [expU_I_smul_psi_of_lt (by linarith only [e₅]) (by rw [norm_neg]; linarith only [hf', hφ]), hP,
      expU_I_smul_psi_of_lt (by linarith only [hf, hφ]) (by linarith only [hY]), smul_neg, CoreLean.expU_inv]
  · have h₄ : psi P (-f') - Y = (psi P (-f') - (P - f) - (f - f')) + (P - f - Y) + (f - f') := by abel
    rw [h₄]
    have h₅ := (norm_add_le (psi P (-f') - (P - f) - (f - f') + (P - f - Y)) (f - f')).trans
      (add_le_add (norm_add_le (psi P (-f') - (P - f) - (f - f')) (P - f - Y)) le_rfl)
    have h₆ : ‖f'‖ * ‖P - f‖ ≤ φ * (9 / 8 * ‖Y‖) := mul_le_mul hf' e₄ (norm_nonneg _) hφ₀
    have h₇ : ‖f‖ * ‖f - f'‖ ≤ 1 / 512 * ‖f - f'‖ := mul_le_mul_of_nonneg_right (hf.trans hφ) (norm_nonneg _)
    have h₈ := norm_nonneg (f - f')
    have h₉ : 0 ≤ φ * ‖Y‖ := mul_nonneg hφ₀ hYn
    linarith only [h₅, h₆, h₇, h₈, h₉, e₆, e₃]

/-- The quotient of two exponentials: `e^{iX}(e^{iY})⁻¹ = e^{iH}` with `‖H‖ ≤ 2‖X - Y‖` for `‖X‖, ‖Y‖ ≤ 1/64`. -/
theorem exists_expU_quotient {X Y : Mat} (hX : ‖X‖ ≤ 1 / 64) (hY : ‖Y‖ ≤ 1 / 64) :
    ∃ H : Mat, expU (Complex.I • H) = expU (Complex.I • X) * (expU (Complex.I • Y))⁻¹ ∧ ‖H‖ ≤ 2 * ‖X - Y‖ := by
  have h₂ : psi Y (-Y) = 0 := by
    have h₃ := RetainedUnit.psi_neg_self (X := -Y)
    rwa [neg_neg] at h₃
  have e₁ := norm_psi_sub_psi_sub_sub_le (X := Y) (Y := -Y) (X' := X) (Y' := -Y) (by linarith only [hY])
    (by rw [norm_neg]; linarith only [hY]) (by linarith only [hX]) (by rw [norm_neg]; linarith only [hY])
  rw [h₂, sub_zero, sub_self, sub_zero, norm_zero, mul_zero, add_zero, norm_neg] at e₁
  refine ⟨psi X (-Y), ?_, ?_⟩
  · rw [expU_I_smul_psi_of_lt (by linarith only [hX]) (by rw [norm_neg]; linarith only [hY]), smul_neg, CoreLean.expU_inv]
  · have h₃ := norm_add_le (psi X (-Y) - (X - Y)) (X - Y)
    rw [sub_add_cancel] at h₃
    have h₄ := mul_le_mul_of_nonneg_right hY (norm_nonneg (X - Y))
    linarith only [h₃, h₄, e₁]

/-- The derivative of the average at a bond reads the configuration on the two blocks of the bond. -/
theorem averageDeriv_congr_of_blocks [NeZero N] {S : SeqDom} (hmT : 2 ≤ S.mT) {n : ℕ} (hn : n ≤ S.k)
    {Q : Set (Site (SequenceAverages.N0 S))} {μ : Fin 4} {y : Site (nn (hS S) S.mT S.k n)}
    (hy : blockN S n y ⊆ Q) (hy' : blockN S n (y + unit _ μ) ⊆ Q) {V V' : Config N (SequenceAverages.N0 S)}
    (hV : ∀ ρ x, x ∈ Q → x + unit _ ρ ∈ Q → V ρ x = V' ρ x) (H : Form1 N (SequenceAverages.N0 S)) :
    averageDeriv S V n μ y H = averageDeriv S V' n μ y H := by
  have h₁ : (fun H : Form1 N (SequenceAverages.N0 S) ↦ (averaged S (AverageHolo.moveC V H) n μ y : Mat)) =
      fun H ↦ (averaged S (AverageHolo.moveC V' H) n μ y : Mat) := by
    funext H
    refine congrArg Units.val (averaged_congr_of_blocks S hmT hn hy hy' fun ρ x hx hx' ↦ ?_)
    simp only [AverageHolo.moveC]
    rw [hV ρ x hx hx']
  rw [averageDeriv_apply, averageDeriv_apply, h₁, averaged_congr_of_blocks S hmT hn hy hy' hV]

/-- **The datum of the flow after a rotation** (Core, `lem:collar-flow`, `eq:gauge-oscillation`,
`eq:flow-remainder`).  There are numbers `c₀ > 0` and `C > 0`, which depend on the block size and `G` only, with the
following property.  Let `U` be a gauge field with `|U(∂p) - 1| ≤ c₀ L^{-2n}` on a set `Q` which contains the two
blocks of a bond `c` of the layer `n`, with the spacing `b`; let `W = e^{ia₀A₁}U` and `Γ = e^{ia₀A₂}U` with
`b‖A₁‖ ≤ c₀`, `b‖A₂‖ ≤ τ`, and `b‖A₁ - A₂‖ ≤ u` on `Q`; let `f` be a function with `‖f‖ ≤ φ` and with the
covariant differences at most `w` in the spacing `b`; and let `M(W)(c) = θ(c₋)e^{isE(c)}M(Γ)(c)θ(c₊)⁻¹`.  Then the
quotient `ϖ = θe^{-if}` satisfies `‖ϖ(c₊) - 1‖ ≤ q‖ϖ(c₋) - 1‖ + C(ε + u + w + τφ)`, where `q` bounds the
conjugations by `M(W)(c)^{±1}`, and the same with the two ends exchanged, and the remainder of the datum for the field
`K = Ad_{e^{if}}𝒜` is at most `C(ℓε + (ε + ‖ϖ(c₋) - 1‖ + u + w + τφ)t)` for `b‖𝒜‖ ≤ t`. -/
theorem exists_rotated_datum_le [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ S : SeqDom, hS S = h → 2 ≤ S.mT →
      ∀ (Q : Set (Site (SequenceAverages.N0 S))) (U : Config N (SequenceAverages.N0 S)),
      LatticeKappa.IsGField G U → ∀ c : LBond S,
      (∀ μ ν x, x ∈ Q → x + unit _ μ ∈ Q → x + unit _ ν ∈ Q → x + unit _ μ + unit _ ν ∈ Q →
        hs ((plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ c₀ * (((S.L : ℝ) ^ 2)⁻¹) ^ c.scale) →
      blockN S c.scale (crd S c.scale c.val.2.1) ⊆ Q →
      blockN S c.scale (crd S c.scale c.val.2.1 + unit _ c.val.2.2) ⊆ Q →
      ∀ {A₁ A₂ A : Form1 N (SequenceAverages.N0 S)} {f : Form0 N (SequenceAverages.N0 S)} {τ u w φ t : ℝ},
      0 ≤ τ → τ ≤ c₀ → 0 ≤ u → u ≤ c₀ → 0 ≤ w → w ≤ c₀ → φ ≤ c₀ → 0 ≤ t →
      (∀ ρ x, x ∈ Q → x + unit _ ρ ∈ Q → sp S.L S.k c.scale * ‖A₁ ρ x‖ ≤ c₀) →
      (∀ ρ x, x ∈ Q → x + unit _ ρ ∈ Q → sp S.L S.k c.scale * ‖A₂ ρ x‖ ≤ τ) →
      (∀ ρ x, x ∈ Q → x + unit _ ρ ∈ Q → sp S.L S.k c.scale * ‖A₁ ρ x - A₂ ρ x‖ ≤ u) →
      (∀ ρ x, x ∈ Q → x + unit _ ρ ∈ Q → sp S.L S.k c.scale * ‖A ρ x‖ ≤ t) →
      (∀ x, ‖f x‖ ≤ φ) →
      (∀ ρ x, x ∈ Q → x + unit _ ρ ∈ Q → (S.L : ℝ) ^ c.scale * ‖Ad (U ρ x) (f (x + unit _ ρ)) - f x‖ ≤ w) →
      ∀ {θ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
        {E : LBond S → Matrix (Fin N) (Fin N) ℂ} {s : ℂ} {ℓ ε q : ℝ}, ℓ ≤ 1 / 8 → 0 ≤ ε → ε ≤ c₀ → ‖s‖ ≤ 1 →
      1 ≤ q → q ≤ 2 → ‖(θ (bondStart c) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ℓ →
      ‖(θ (bondEnd c) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ℓ → ‖E c‖ ≤ ε →
      (∀ X, ‖Ad (layerData S (AverageHolo.moveC U (aC S • A₁)) c) X‖ ≤ q * ‖X‖ ∧
        ‖Ad (layerData S (AverageHolo.moveC U (aC S • A₁)) c)⁻¹ X‖ ≤ q * ‖X‖) →
      layerData S (AverageHolo.moveC U (aC S • A₁)) c = θ (bondStart c) *
        (expU (s • Complex.I • E c) * layerData S (AverageHolo.moveC U (aC S • A₂)) c) * (θ (bondEnd c))⁻¹ →
      ∀ {ϖ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      (∀ y, ϖ y = θ y * (expU (Complex.I • f y))⁻¹) →
      ‖(ϖ (bondEnd c) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
          q * ‖(ϖ (bondStart c) : Matrix (Fin N) (Fin N) ℂ) - 1‖ + C * (ε + (u + w + τ * φ)) ∧
      ‖(ϖ (bondStart c) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
          q * ‖(ϖ (bondEnd c) : Matrix (Fin N) (Fin N) ℂ) - 1‖ + C * (ε + (u + w + τ * φ)) ∧
      ‖flowRemainder S (AverageHolo.moveC U (aC S • A₂)) (AverageHolo.moveC U (aC S • A₁)) θ A
          (AdF1 (fun x ↦ expU (Complex.I • f x)) A) E s c‖ ≤
        C * (ℓ * ε + (ε + ‖(ϖ (bondStart c) : Matrix (Fin N) (Fin N) ℂ) - 1‖ + (u + w + τ * φ)) * t) := by
  obtain ⟨cA, CA, hcA, hCA, hder⟩ := exists_averageDeriv_bounds (N := N) G hGc h hh
  obtain ⟨cB, CB, hcB, hCB, hav⟩ := exists_averaged_move (N := N) G hGc h hh
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = 4 + 800 * CB := ⟨_, rfl⟩
  have hC₁p : 0 < C₁ := by rw [hC₁]; positivity
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = min (min cA cB / 2048) (min (1 / 2 ^ 16) (1 / (64 * C₁))) := ⟨_, rfl⟩
  have hc₀p : 0 < c₀ := by rw [hc₀]; positivity
  have hcAB : 2048 * c₀ ≤ min cA cB := by
    have h₁ : c₀ ≤ min cA cB / 2048 := hc₀ ▸ min_le_left _ _
    linarith only [h₁]
  have hcA' : 2048 * c₀ ≤ cA := hcAB.trans (min_le_left _ _)
  have hcB' : 2048 * c₀ ≤ cB := hcAB.trans (min_le_right _ _)
  have hc₁ : c₀ ≤ 1 / 2 ^ 16 := hc₀ ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hc₂ : C₁ * c₀ ≤ 1 / 64 := by
    have h₁ : c₀ ≤ 1 / (64 * C₁) := hc₀ ▸ (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h₁
    linarith only [h₁]
  norm_num at hc₁
  refine ⟨c₀, 4 + 464 * CA + 6 * C₁, hc₀p, by positivity, ?_⟩
  intro S hSh hmT Q U hU c hP hy hy' A₁ A₂ A f τ u w φ t hτ hτc hu huc hw hwc hφc ht hA₁ hA₂ hA₁₂ hA hf hdf
    θ E s ℓ ε q hℓ hε hεc hs₁ hq₁ hq₂ hθ hθ' hE hq hdata ϖ hϖ
  have hφ : 0 ≤ φ := (norm_nonneg _).trans (hf (bondStart c))
  have hck : c.scale ≤ S.k := c.property.1
  have hLn : (1 : ℝ) ≤ (S.L : ℝ) ^ c.scale := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hLn₀ : (0 : ℝ) < (S.L : ℝ) ^ c.scale := zero_lt_one.trans_le hLn
  have ha₀ := a0_pos S
  have hsc (X : Mat) : (S.L : ℝ) ^ c.scale * ‖aC S • X‖ = sp S.L S.k c.scale * ‖X‖ := by
    rw [norm_aC_smul, ← mul_assoc]; rfl
  have hone (X : Mat) : ‖aC S • X‖ ≤ sp S.L S.k c.scale * ‖X‖ := by
    rw [← hsc]; exact le_mul_of_one_le_left (norm_nonneg _) hLn
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = u + w + τ * φ := ⟨_, rfl⟩
  have hτφ : 0 ≤ τ * φ := mul_nonneg hτ hφ
  have hσ₀ : 0 ≤ σ := by rw [hσ]; positivity
  have hσc : σ ≤ 3 * c₀ := by
    have h₁ : τ * φ ≤ c₀ * 1 := mul_le_mul hτc (by linarith only [hφc, hc₁]) hφ hc₀p.le
    rw [hσ]; linarith only [h₁, huc, hwc]
  rw [← hσ]
  -- the rotated configuration at the bonds of `Q`
  obtain ⟨g, hg⟩ : ∃ g : Site (SequenceAverages.N0 S) → (Mat)ˣ, ∀ x, g x = expU (Complex.I • f x) :=
    ⟨fun x ↦ expU (Complex.I • f x), fun _ ↦ rfl⟩
  have hex (ρ : Fin 4) (x : Site (SequenceAverages.N0 S)) : ∃ T : Mat, x ∈ Q → x + unit _ ρ ∈ Q →
      (AverageHolo.moveC U (aC S • A₂)).gauge g ρ x = expU (Complex.I • T) * U ρ x ∧
        (S.L : ℝ) ^ c.scale * ‖T - aC S • A₂ ρ x‖ ≤ 200 * σ := by
    by_cases hx : x ∈ Q ∧ x + unit _ ρ ∈ Q
    · obtain ⟨hx, hx'⟩ := hx
      obtain ⟨f', hf'⟩ : ∃ f' : Mat, f' = Ad (U ρ x) (f (x + unit _ ρ)) := ⟨_, rfl⟩
      have h₁ : ‖f'‖ ≤ φ := by rw [hf', G.opNorm_Ad (hU ρ x)]; exact hf _
      have h₂ : ‖aC S • A₂ ρ x‖ ≤ 1 / 512 := by
        linarith only [hone (A₂ ρ x), hA₂ ρ x hx hx', hτc, hc₁]
      obtain ⟨T, hT, hTn⟩ := exists_expU_rotated (f := f x) (f' := f') (Y := aC S • A₂ ρ x) (φ := φ)
        (by linarith only [hφc, hc₁]) (hf x) h₁ h₂
      refine ⟨T, fun _ _ ↦ ⟨?_, ?_⟩⟩
      · rw [hT, hf', Config.gauge, hg, hg, ← Ad_smul, RelativeAverage.expU_Ad]
        change _ * (expU (Complex.I • aC S • A₂ ρ x) * U ρ x) * _ = _
        group
      · have h₃ := mul_le_mul_of_nonneg_left hTn hLn₀.le
        have h₄ := hdf ρ x hx hx'
        rw [← hf', norm_sub_rev] at h₄
        have h₅ : (S.L : ℝ) ^ c.scale * (φ * ‖aC S • A₂ ρ x‖) ≤ τ * φ := by
          rw [mul_left_comm, hsc, mul_comm]
          exact mul_le_mul_of_nonneg_right (hA₂ ρ x hx hx') hφ
        rw [hσ]
        linarith only [h₃, h₄, h₅, hu, hw, hτφ]
    · exact ⟨0, fun h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ hx⟩
  choose T hT using hex
  obtain ⟨A₃, hA₃⟩ : ∃ A₃ : Form1 N (SequenceAverages.N0 S), ∀ ρ x, aC S • A₃ ρ x = T ρ x :=
    ⟨fun ρ x ↦ (aC S)⁻¹ • T ρ x, fun ρ x ↦ smul_inv_smul₀ (PairConcrete.aC_ne (S := S)) _⟩
  have hΓ₃ : ∀ ρ x, x ∈ Q → x + unit _ ρ ∈ Q →
      (AverageHolo.moveC U (aC S • A₂)).gauge g ρ x = AverageHolo.moveC U (aC S • A₃) ρ x := fun ρ x hx hx' ↦ by
    rw [(hT ρ x hx hx').1, ← hA₃]; rfl
  have hA₃₂ : ∀ ρ x, x ∈ Q → x + unit _ ρ ∈ Q → sp S.L S.k c.scale * ‖A₃ ρ x - A₂ ρ x‖ ≤ 200 * σ :=
    fun ρ x hx hx' ↦ by
      rw [← hsc, smul_sub, hA₃]; exact (hT ρ x hx hx').2
  have hsp : 0 < sp S.L S.k c.scale := Lattices.sp_pos S.Lpos _
  have hA₃₁ : ∀ ρ x, x ∈ Q → x + unit _ ρ ∈ Q → sp S.L S.k c.scale * ‖A₃ ρ x - A₁ ρ x‖ ≤ 201 * σ :=
    fun ρ x hx hx' ↦ by
      have h₁ := mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub (A₃ ρ x) (A₂ ρ x) (A₁ ρ x)) hsp.le
      rw [norm_sub_rev (A₂ ρ x)] at h₁
      have h₂ : u ≤ σ := by rw [hσ]; linarith only [hw, hτφ]
      linarith only [h₁, h₂, hA₃₂ ρ x hx hx', hA₁₂ ρ x hx hx']
  have hA₃c : ∀ ρ x, x ∈ Q → x + unit _ ρ ∈ Q → sp S.L S.k c.scale * ‖A₃ ρ x‖ ≤ 601 * c₀ := fun ρ x hx hx' ↦ by
    have h₁ := mul_le_mul_of_nonneg_left (norm_le_norm_sub_add (A₃ ρ x) (A₂ ρ x)) hsp.le
    linarith only [h₁, hA₃₂ ρ x hx hx', hA₂ ρ x hx hx', hτc, hσc]
  -- the average of the rotated configuration
  have hMav : layerData S ((AverageHolo.moveC U (aC S • A₂)).gauge g) c = layerData S (AverageHolo.moveC U (aC S • A₃)) c :=
    averaged_congr_of_blocks S hmT hck hy hy' hΓ₃
  have hMg : layerData S ((AverageHolo.moveC U (aC S • A₂)).gauge g) c =
      g (bondStart c) * layerData S (AverageHolo.moveC U (aC S • A₂)) c * (g (bondEnd c))⁻¹ :=
    congrFun (layerData_gauge S (AverageHolo.moveC U (aC S • A₂)) g) c
  obtain ⟨MW, hMW⟩ : ∃ MW : (Mat)ˣ, MW = layerData S (AverageHolo.moveC U (aC S • A₁)) c := ⟨_, rfl⟩
  obtain ⟨MΓ, hMΓ⟩ : ∃ MΓ : (Mat)ˣ, MΓ = layerData S (AverageHolo.moveC U (aC S • A₂)) c := ⟨_, rfl⟩
  obtain ⟨M₃, hM₃⟩ : ∃ M₃ : (Mat)ˣ, M₃ = layerData S (AverageHolo.moveC U (aC S • A₃)) c := ⟨_, rfl⟩
  rw [← hM₃] at hMav
  rw [← hMΓ, hMav] at hMg
  rw [← hMW] at hq hdata
  rw [← hMΓ] at hdata
  have hY₀ : ‖((M₃ * MW⁻¹ : (Mat)ˣ) : Mat) - 1‖ ≤ CB * (402 * σ) := by
    have hex₂ (ρ : Fin 4) (x : Site (SequenceAverages.N0 S)) : ∃ H : Mat, x ∈ Q → x + unit _ ρ ∈ Q →
        AverageHolo.moveC U (aC S • A₃) ρ x = expU (Complex.I • H) * AverageHolo.moveC U (aC S • A₁) ρ x ∧
          (S.L : ℝ) ^ c.scale * ‖H‖ ≤ 402 * σ := by
      by_cases hx : x ∈ Q ∧ x + unit _ ρ ∈ Q
      · obtain ⟨hx, hx'⟩ := hx
        obtain ⟨H, hH, hHn⟩ := exists_expU_quotient (X := aC S • A₃ ρ x) (Y := aC S • A₁ ρ x)
          (by linarith only [hone (A₃ ρ x), hA₃c ρ x hx hx', hc₁])
          (by linarith only [hone (A₁ ρ x), hA₁ ρ x hx hx', hc₁])
        refine ⟨H, fun _ _ ↦ ⟨?_, ?_⟩⟩
        · rw [hH]
          change expU (Complex.I • aC S • A₃ ρ x) * U ρ x = _ * (expU (Complex.I • aC S • A₁ ρ x) * U ρ x)
          group
        · have h₁ := mul_le_mul_of_nonneg_left hHn hLn₀.le
          have h₂ := hA₃₁ ρ x hx hx'
          rw [← hsc, smul_sub] at h₂
          linarith only [h₁, h₂]
      · exact ⟨0, fun h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ hx⟩
    choose H hH using hex₂
    have h₁ := (hav S hSh c.scale hck Q U hU (aC S • A₁) H c₀ c₀ (402 * σ) hc₀p.le (by linarith only [hcB', hc₀p])
      hc₀p.le (by linarith only [hcB', hc₀p]) (by positivity) (by linarith only [hcB', hσc, hc₀p]) hP
      (fun ρ x hx hx' ↦ (hsc (A₁ ρ x)).trans_le (hA₁ ρ x hx hx')) (fun ρ x hx hx' ↦ (hH ρ x hx hx').2)
      c.val.2.2 (crd S c.scale c.val.2.1) hy hy').1
    have h₂ : averaged S (AverageHolo.moveC (AverageHolo.moveC U (aC S • A₁)) H) c.scale c.val.2.2
        (crd S c.scale c.val.2.1) = M₃ := by
      rw [hM₃]
      exact averaged_congr_of_blocks S hmT hck hy hy' fun ρ x hx hx' ↦ (hH ρ x hx hx').1.symm
    rw [h₂] at h₁
    rw [hMW]; exact h₁
  -- the factors near `1`
  have hgn (x : Site (SequenceAverages.N0 S)) : ‖(g x : Mat) - 1‖ ≤ 2 * φ := by
    rw [hg, expU_val]
    have h₁ : ‖Complex.I • f x‖ ≤ φ := by rw [norm_smul, Complex.norm_I, one_mul]; exact hf x
    exact (RetainedSmallField.norm_exp_sub_one_le_two (h₁.trans (by linarith only [hφc, hc₁]))).trans
      (mul_le_mul_of_nonneg_left h₁ zero_le_two)
  have hgAd (x : Site (SequenceAverages.N0 S)) (X : Mat) : ‖Ad (g x) X‖ ≤ 2 * ‖X‖ := by
    have h₁ := norm_Ad_sub_le_of_near (by linarith only [hφc, hc₁] : 2 * φ ≤ 1 / 2) (hgn x) X
    have h₂ := norm_add_le (Ad (g x) X - X) X
    rw [sub_add_cancel] at h₂
    have h₃ := mul_le_mul_of_nonneg_right (by linarith only [hφc, hc₁] : 4 * (2 * φ) ≤ 1) (norm_nonneg X)
    linarith only [h₁, h₂, h₃]
  have hginv (x : Site (SequenceAverages.N0 S)) : ‖(((g x)⁻¹ : (Mat)ˣ) : Mat) - 1‖ ≤ 1 / 8 :=
    (Units.norm_inv_sub_one_le_two_mul (g x) (hgn x) (by linarith only [hφc, hc₁])).trans
      (by linarith only [hφc, hc₁])
  have hϖ₁ (y : Site (SequenceAverages.N0 S)) (hy : ‖(θ y : Mat) - 1‖ ≤ ℓ) : ‖(ϖ y : Mat) - 1‖ ≤ 17 / 64 := by
    rw [hϖ, ← hg, Units.val_mul]
    exact (norm_mul_sub_one_le (by norm_num) (hy.trans hℓ) (hginv y)).trans (by norm_num)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ = bondStart c := ⟨_, rfl⟩
  obtain ⟨x₁, hx₁⟩ : ∃ x₁, x₁ = bondEnd c := ⟨_, rfl⟩
  have hp := hϖ₁ _ hθ
  have hp' := hϖ₁ _ hθ'
  rw [← hx₀] at hθ hp hdata hMg ⊢
  rw [← hx₁] at hθ' hp' hdata hMg ⊢
  obtain ⟨e, he⟩ : ∃ e : (Mat)ˣ, e = expU (s • Complex.I • E c) := ⟨_, rfl⟩
  rw [← he] at hdata
  have hen : ‖(e : Mat) - 1‖ ≤ 2 * ε := by
    have h₁ : ‖s • Complex.I • E c‖ ≤ ε := by
      rw [norm_smul, norm_smul, Complex.norm_I, one_mul]
      exact (mul_le_mul hs₁ hE (norm_nonneg _) zero_le_one).trans_eq (one_mul ε)
    rw [he, expU_val]
    exact (RetainedSmallField.norm_exp_sub_one_le_two (h₁.trans (by linarith only [hεc, hc₁]))).trans
      (mul_le_mul_of_nonneg_left h₁ zero_le_two)
  obtain ⟨X₀, hX₀⟩ : ∃ X₀ : (Mat)ˣ, X₀ = g x₀ * e * (g x₀)⁻¹ := ⟨_, rfl⟩
  have hX₀n : ‖(X₀ : Mat) - 1‖ ≤ 4 * ε := by
    have h₁ : (X₀ : Mat) - 1 = Ad (g x₀) ((e : Mat) - 1) := by
      rw [Ad_sub, hX₀, Ad, Ad, mul_one, Units.val_mul, Units.val_mul, Units.mul_inv]
    rw [h₁]
    exact (hgAd x₀ _).trans (by linarith only [hen])
  obtain ⟨Z, hZ⟩ : ∃ Z : (Mat)ˣ, Z = X₀ * (M₃ * MW⁻¹) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = C₁ * (ε + σ) := ⟨_, rfl⟩
  have hz₀ : 0 ≤ z := by rw [hz]; positivity
  have hz₁ : z ≤ 1 / 16 := by
    have h₁ : C₁ * (ε + σ) ≤ C₁ * (4 * c₀) := mul_le_mul_of_nonneg_left (by linarith only [hεc, hσc]) hC₁p.le
    rw [hz]; linarith only [h₁, hc₂]
  have hCBσ : 0 ≤ CB * σ := by positivity
  have hZn : ‖(Z : Mat) - 1‖ ≤ z := by
    rw [hZ, Units.val_mul]
    refine (norm_mul_sub_one_le (by positivity) hX₀n hY₀).trans ?_
    have h₁ := mul_le_mul_of_nonneg_right (by linarith only [hεc, hc₁] : 4 * ε ≤ 1 / 2)
      (by positivity : 0 ≤ CB * (402 * σ))
    have h₂ : z = 4 * ε + 4 * σ + 800 * (CB * ε) + 800 * (CB * σ) := by rw [hz, hC₁]; ring
    have h₃ : 0 ≤ CB * ε := by positivity
    linarith only [h₁, h₂, h₃, hσ₀, hCBσ]
  -- the relation of the two ends
  have hrel : MW * ϖ x₁ * MW⁻¹ = ϖ x₀ * Z := by
    have h₁ : θ x₁ = MW⁻¹ * (θ x₀ * (e * MΓ)) := by rw [hdata]; group
    rw [hϖ, hϖ, ← hg, ← hg, hZ, hX₀, hMg, h₁]
    group
  have hAdd (V X : (Mat)ˣ) : ((V * X * V⁻¹ : (Mat)ˣ) : Mat) - 1 = Ad V ((X : Mat) - 1) := by
    rw [Ad_sub, Ad, Ad, mul_one, Units.val_mul, Units.val_mul, Units.mul_inv]
  obtain ⟨p, hpd⟩ : ∃ p : ℝ, p = ‖(ϖ x₀ : Mat) - 1‖ := ⟨_, rfl⟩
  obtain ⟨p', hpd'⟩ : ∃ p' : ℝ, p' = ‖(ϖ x₁ : Mat) - 1‖ := ⟨_, rfl⟩
  have hp₀ : 0 ≤ p := by rw [hpd]; exact norm_nonneg _
  have hp₀' : 0 ≤ p' := by rw [hpd']; exact norm_nonneg _
  rw [← hpd] at hp ⊢
  rw [← hpd'] at hp' ⊢
  have hCz : 6 * z ≤ (4 + 464 * CA + 6 * C₁) * (ε + σ) := by
    have h₁ : 0 ≤ (4 + 464 * CA) * (ε + σ) := by positivity
    have h₂ : (4 + 464 * CA + 6 * C₁) * (ε + σ) = (4 + 464 * CA) * (ε + σ) + 6 * z := by rw [hz]; ring
    linarith only [h₁, h₂]
  refine ⟨?_, ?_, ?_⟩
  · have h₁ : (ϖ x₁ : Mat) - 1 = Ad MW⁻¹ (((ϖ x₀ * Z : (Mat)ˣ) : Mat) - 1) := by
      rw [← hrel, hAdd, Ad_inv_Ad]
    have h₂ := (hq (((ϖ x₀ * Z : (Mat)ˣ) : Mat) - 1)).2
    rw [← h₁, ← hpd'] at h₂
    have h₃ : ‖((ϖ x₀ * Z : (Mat)ˣ) : Mat) - 1‖ ≤ p + 2 * z := by
      rw [Units.val_mul]
      refine (norm_mul_sub_one_le hp₀ hpd.ge hZn).trans ?_
      have h₄ := mul_le_mul_of_nonneg_right (by linarith only [hp] : p ≤ 1) hz₀
      linarith only [h₄]
    have h₄ := h₂.trans (mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans hq₁))
    have h₅ := mul_le_mul_of_nonneg_right hq₂ hz₀
    linarith only [h₄, h₅, hCz, hz₀]
  · have h₁ : ϖ x₀ = MW * ϖ x₁ * MW⁻¹ * Z⁻¹ := by rw [hrel]; group
    have h₂ : ‖((MW * ϖ x₁ * MW⁻¹ : (Mat)ˣ) : Mat) - 1‖ ≤ q * p' := by
      rw [hAdd, hpd']; exact (hq _).1
    have h₃ := Units.norm_inv_sub_one_le_two_mul Z hZn (by linarith only [hz₁])
    have hqp : 0 ≤ q * p' := mul_nonneg (zero_le_one.trans hq₁) hp₀'
    have h₄ : p ≤ q * p' + 2 * z + q * p' * (2 * z) := by
      rw [hpd, h₁, Units.val_mul]
      exact norm_mul_sub_one_le hqp h₂ h₃
    have h₅ : q * p' ≤ 1 := (mul_le_mul hq₂ hp' hp₀' zero_le_two).trans (by norm_num)
    have h₆ := mul_le_mul_of_nonneg_right h₅ (by positivity : 0 ≤ 2 * z)
    linarith only [h₄, h₆, hCz, hz₀]
  · -- the remainder
    obtain ⟨n, hn⟩ : ∃ n, n = c.scale := ⟨_, rfl⟩
    have hPA : ∀ μ ν x, x ∈ Q → x + unit _ μ ∈ Q → x + unit _ ν ∈ Q → x + unit _ μ + unit _ ν ∈ Q →
        hs ((plaq U μ ν x : Mat) - 1) ≤ cA * (((S.L : ℝ) ^ 2)⁻¹) ^ c.scale := fun μ ν x h₁ h₂ h₃ h₄ ↦
      (hP μ ν x h₁ h₂ h₃ h₄).trans (mul_le_mul_of_nonneg_right (by linarith only [hcA', hc₀p]) (by positivity))
    have hD := (hder S hSh c.scale hck Q U hU hPA c.val.2.2 (crd S c.scale c.val.2.1) hy hy').2
    obtain ⟨K, hK⟩ : ∃ K : Form1 N (SequenceAverages.N0 S), K = AdF1 g A := ⟨_, rfl⟩
    have hKg : AdF1 (fun x ↦ expU (Complex.I • f x)) A = K := by
      rw [hK]; exact congrArg (fun v ↦ AdF1 v A) (funext fun x ↦ (hg x).symm)
    have hKn : ∀ ρ x, x ∈ Q → x + unit _ ρ ∈ Q → (S.L : ℝ) ^ c.scale * ‖(aC S • K) ρ x‖ ≤ 2 * t :=
      fun ρ x hx hx' ↦ by
        have h₁ := mul_le_mul_of_nonneg_left (hgAd x (A ρ x)) hsp.le
        rw [Pi.smul_apply, Pi.smul_apply, hsc, hK]
        change sp S.L S.k c.scale * ‖Ad (g x) (A ρ x)‖ ≤ _
        linarith only [h₁, hA ρ x hx hx']
    obtain ⟨-, hD₃⟩ := hD (aC S • A₃) (fun ρ x hx hx' ↦ (hsc (A₃ ρ x)).trans_le
      ((hA₃c ρ x hx hx').trans (by linarith only [hcA', hc₀p])))
    obtain ⟨hm₃, hlip⟩ := hD₃ (aC S • K) (2 * t) (by positivity) hKn
    have hm₃₁ := hlip (aC S • A₁) (201 * σ) (by positivity)
      (fun ρ x hx hx' ↦ (hsc (A₁ ρ x)).trans_le ((hA₁ ρ x hx hx').trans (by linarith only [hcA', hc₀p])))
      (fun ρ x hx hx' ↦ by
        rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, ← smul_sub, hsc]
        exact hA₃₁ ρ x hx hx')
    obtain ⟨m₃, hm₃d⟩ : ∃ m₃ : Mat, m₃ = averageDeriv S (AverageHolo.moveC U (aC S • A₃)) c.scale c.val.2.2
      (crd S c.scale c.val.2.1) (aC S • K) := ⟨_, rfl⟩
    obtain ⟨mΓ, hmΓ⟩ : ∃ mΓ : Mat, mΓ = averageDeriv S (AverageHolo.moveC U (aC S • A₂)) c.scale c.val.2.2
      (crd S c.scale c.val.2.1) (aC S • A) := ⟨_, rfl⟩
    obtain ⟨m₁, hm₁⟩ : ∃ m₁ : Mat, m₁ = averageDeriv S (AverageHolo.moveC U (aC S • A₁)) c.scale c.val.2.2
      (crd S c.scale c.val.2.1) (aC S • K) := ⟨_, rfl⟩
    rw [← hm₃d] at hm₃ hm₃₁
    rw [← hm₁] at hm₃₁
    have hcov : m₃ = Ad (g x₀) mΓ := by
      have hd := (hD (aC S • A₂) (fun ρ x hx hx' ↦ (hsc (A₂ ρ x)).trans_le
        ((hA₂ ρ x hx hx').trans (by linarith only [hcA', hc₀p, hτc])))).1.differentiableAt
      have h₁ := averageDeriv_gauge (S := S) (V := AverageHolo.moveC U (aC S • A₂)) hck hd g (aC S • A)
      have h₂ : SFCov.ups (hS S) S.mT S.k c.scale (crd S c.scale c.val.2.1) = x₀ := by
        rw [hx₀]; exact ups_crd S hck c.property.2.1
      have h₃ : AdF1 g (aC S • A) = aC S • K := by
        rw [hK]; funext ρ x; exact Ad_smul _ _ _
      rw [h₂, h₃, ← hmΓ] at h₁
      rw [hm₃d, ← h₁]
      exact (averageDeriv_congr_of_blocks hmT hck hy hy' hΓ₃ (aC S • K)).symm
    have hR : flowRemainder S (AverageHolo.moveC U (aC S • A₂)) (AverageHolo.moveC U (aC S • A₁)) θ A K E s c =
        (Ad (θ x₀) (E c) - E c) + ((Ad (ϖ x₀ * X₀) m₃ - m₃) + (m₃ - m₁)) := by
      have h₁ : Ad (ϖ x₀ * X₀) m₃ = Ad (θ x₀) (Ad e mΓ) := by
        rw [hcov, ← Ad_mul, ← Ad_mul]
        congr 1
        rw [hϖ, ← hg, hX₀]; group
      rw [h₁, flowRemainder, ← hmΓ, ← hm₁, ← he, ← hx₀]
      abel
    rw [hKg, hR]
    have h₁ := norm_Ad_sub_le_of_near (by linarith only [hℓ] : ℓ ≤ 1 / 2) hθ (E c)
    have hℓ₀ : 0 ≤ ℓ := (norm_nonneg _).trans hθ
    have h₁' : 4 * ℓ * ‖E c‖ ≤ 4 * ℓ * ε := mul_le_mul_of_nonneg_left hE (by positivity)
    have h₂ : ‖((ϖ x₀ * X₀ : (Mat)ˣ) : Mat) - 1‖ ≤ p + 8 * ε := by
      rw [Units.val_mul]
      refine (norm_mul_sub_one_le hp₀ hpd.ge hX₀n).trans ?_
      have h₃ := mul_le_mul_of_nonneg_right (by linarith only [hp] : p ≤ 1) (by positivity : 0 ≤ 4 * ε)
      linarith only [h₃]
    have h₃ := norm_Ad_sub_le_of_near (by linarith only [hp, hεc, hc₁] : p + 8 * ε ≤ 1 / 2) h₂ m₃
    have h₄ := mul_le_mul_of_nonneg_left hm₃ (by positivity : 0 ≤ 4 * (p + 8 * ε))
    have h₅ := norm_add_le (Ad (θ x₀) (E c) - E c) ((Ad (ϖ x₀ * X₀) m₃ - m₃) + (m₃ - m₁))
    have h₆ := norm_add_le (Ad (ϖ x₀ * X₀) m₃ - m₃) (m₃ - m₁)
    have h₇ : (4 + 464 * CA + 6 * C₁) * (ℓ * ε + (ε + p + σ) * t) =
        4 * ℓ * ε + 4 * (p + 8 * ε) * (CA * (2 * t)) + CA * (201 * σ) * (2 * t) +
          ((464 * CA + 6 * C₁) * (ℓ * ε) + (4 + 6 * C₁) * ((ε + p + σ) * t) +
            CA * (400 * (ε * t) + 456 * (p * t) + 62 * (σ * t))) := by ring
    have h₈ : 0 ≤ (464 * CA + 6 * C₁) * (ℓ * ε) + (4 + 6 * C₁) * ((ε + p + σ) * t) +
        CA * (400 * (ε * t) + 456 * (p * t) + 62 * (σ * t)) := by positivity
    rw [h₇]
    linarith only [h₁, h₁', h₃, h₄, h₅, h₆, h₈, hm₃₁]

end CoreLean.WilsonLoop

end

end
