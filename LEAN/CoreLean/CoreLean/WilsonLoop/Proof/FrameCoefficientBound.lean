module

public import CoreLean.NearBeta
public import CoreLean.WilsonLoop.Core.StepDensity

/-!
# The bound of the reference coefficients of a frame

Core (`BALABAN_CORE.tex`), `def:reference-coefficient` with `prop:polarisation`(i): a reference coefficient of a family of the scale `j` with the bound `E` is at most a multiple of `E`, since the
kernel of the polarisation decays and the error of the reference length is a multiple of `E`.  For the second family this is `|β^c_j| ≤ C E^c_j`, which `prop:lower-scale-chain` uses.

* `StepFrame.exists_abs_coefficient_le`: the bound for the coefficients of a frame of the construction.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedUnit RetainedSmallField PairConcrete WalkFamilies _root_.CoreLean.Cover

variable {N : ℕ} {G : GaugeGroup N}

/-- **The reference coefficients of a frame are bounded by the bound of their family** (Core `def:reference-coefficient`, `prop:polarisation`(i)). -/
theorem StepFrame.exists_abs_coefficient_le [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG : G.LieInput) (hsimple : SimpleLie hG) (R₀ : SeqDom) {P₀ : DerivedConstants hG R₀.L}
    (hP₀ : P₀.Good) (eM : ℕ) (ref : RefNumbers) (hδ : 0 ≤ ref.δ₆) {ᾱ₀ ᾱ₁ : ℝ} (hᾱ₀ : 0 < ᾱ₀) (hᾱ₁ : 0 < ᾱ₁) :
    ∃ Cβ : ℝ, 0 ≤ Cβ ∧ ∀ C : CubeSystem, C.L = R₀.L → C.eM = eM → ∀ Φ : StepFrame C G, Φ.Q₀.P.SameNumbers P₀ → Φ.Q₀.P.ϱ ≤ Φ.Q₀.layer.ϱb → 2 * (27 + C.L) * C.L ^ Φ.Q₀.mc ≤ C.L ^ C.eM →
      Φ.Q₀.βd ≤ Φ.Q₀.P.βb → Φ.ref = ref → Φ.c.ᾱ₀ = ᾱ₀ → Φ.c.ᾱ₁ = ᾱ₁ → 0 ≤ Φ.ℓr → 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ Φ.c.κ →
      ∀ {E : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj)} {E₀ β : ℝ} {j : ℕ} {hj : j ≤ Φ.D₀.toSeqDom.k}, 1 ≤ j → 0 < E₀ → Φ.IsCoefficient E E₀ β j hj → |β| ≤ Cβ * E₀ := by
  obtain ⟨a₆, C₂₀, δ, Ct, ha₆, hC₂₀, hδ0, hCt, hpol⟩ := prop_polarisation_property G hG G.isClosed_mats G.isConnected_carrier R₀ P₀ hP₀ hsimple
  have hL0 : (0 : ℝ) < R₀.L := by exact_mod_cast R₀.Lpos
  obtain ⟨M, hM, hM0⟩ : ∃ M : ℝ, M = (R₀.L : ℝ) ^ eM ∧ 0 < M := ⟨_, rfl, pow_pos hL0 _⟩
  obtain ⟨ρ, hρ, hρ0⟩ : ∃ ρ, ρ = min δ M⁻¹ / 4 ∧ 0 < ρ := ⟨_, rfl, div_pos (lt_min hδ0 (inv_pos.2 hM0)) (by norm_num)⟩
  obtain ⟨W, hW⟩ : ∃ W, W = Ct * ((C₂₀ / min (min ᾱ₀ a₆) (min ᾱ₁ a₆)) ^ 2 * Real.exp (3 / 2) * (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) * (2 / (1 - Real.exp (-(min δ M⁻¹ / 2 / 4)))) ^ 4) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by
    have h1 : 0 < min δ M⁻¹ := lt_min hδ0 (inv_pos.2 hM0)
    have h2 : 0 < 1 - Real.exp (-(min δ M⁻¹ / 2 / 4)) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith only [h1]))
    rw [hW]
    positivity
  obtain ⟨T, hT⟩ : ∃ T, T = ref.Cs * M ^ 6 * polC9 ref.a₆ ref.C₂₀ ref.δ₆ ref.Ct ᾱ₀ ᾱ₁ 1 M := ⟨_, rfl⟩
  obtain ⟨V, hV, hV0⟩ : ∃ V, V = (4 / ρ) ^ 2 * (2 / (1 - Real.exp (-(ρ / 2 / 4)))) ^ 4 ∧ 0 ≤ V := by
    have h2 : 0 < 1 - Real.exp (-(ρ / 2 / 4)) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith only [hρ0]))
    exact ⟨_, rfl, by positivity⟩
  refine ⟨N * (|T| + W * V), by positivity, ?_⟩
  intro C hCL hCe Φ hSame hϱ hMc hβ href h0 h1 hℓ hκ E E₀ β j hj hj1 hE₀ hc
  obtain ⟨F, -, ch, -, hF⟩ := hc
  have hMS : (Φ.D₀.toSeqDom.L : ℝ) ^ Φ.D₀.toSeqDom.mM = M := by
    show (C.L : ℝ) ^ C.eM = M
    rw [hM, hCL, hCe]
  obtain ⟨P, hP, -, hdec, -⟩ := hpol Φ.D₀.toSeqDom Φ.Q₀ hCL hSame hϱ hMc hβ hj1 hj ch (h0 ▸ hᾱ₀) (h1 ▸ hᾱ₁) hE₀ hκ F
  have h2 := hF P hP
  rw [hMS, href, h0, h1] at h2
  rw [hMS, h0, h1, ← hρ] at hdec
  have h3 := polBeta_le Φ.D₀.toSeqDom Φ.Q₀ hj P (C := W * E₀) (mul_nonneg hW0 hE₀.le) hρ0 fun b b' => (hdec b b').trans_eq (by rw [hW]; congr 1 <;> ring_nf)
  have h4 : ref.Cs * M ^ 6 * polC9 ref.a₆ ref.C₂₀ ref.δ₆ ref.Ct ᾱ₀ ᾱ₁ E₀ M * Real.exp (-(min ref.δ₆ M⁻¹ / 4) * (Φ.ℓr / (4 * sp Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.k j))) ≤ |T| * E₀ := by
    have k1 : Real.exp (-(min ref.δ₆ M⁻¹ / 4) * (Φ.ℓr / (4 * sp Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.k j))) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_mul]
      have k2 := Lattices.sp_pos (k := Φ.D₀.toSeqDom.k) Φ.D₀.toSeqDom.Lpos j
      have k3 : 0 ≤ min ref.δ₆ M⁻¹ := le_min hδ (inv_pos.2 hM0).le
      exact neg_nonpos.2 (by positivity)
    have k2 : ref.Cs * M ^ 6 * polC9 ref.a₆ ref.C₂₀ ref.δ₆ ref.Ct ᾱ₀ ᾱ₁ E₀ M = T * E₀ := by
      rw [hT]
      unfold polC9
      ring
    rw [k2]
    calc T * E₀ * _ ≤ |T| * E₀ * _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self T) hE₀.le) (Real.exp_pos _).le
      _ ≤ |T| * E₀ := mul_le_of_le_one_right (by positivity) k1
  have h5 := norm_add_le (((β / N : ℝ) : ℂ) - polBeta Φ.D₀.toSeqDom Φ.Q₀ hj P) (polBeta Φ.D₀.toSeqDom Φ.Q₀ hj P)
  rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, abs_div, Nat.abs_cast] at h5
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h6 : |β| / N ≤ |T| * E₀ + W * E₀ * V := h5.trans (add_le_add (h2.trans h4) (h3.trans_eq (by rw [hV, mul_assoc])))
  rw [div_le_iff₀' hN] at h6
  exact h6.trans_eq (by ring)

end CoreLean.WilsonLoop

end
