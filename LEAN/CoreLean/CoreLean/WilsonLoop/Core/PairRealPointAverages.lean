module

public import CoreLean.WilsonLoop.Core.RealPointMembership
public import CoreLean.WilsonLoop.Core.PairLayerAverages
public import CoreLean.Psi

/-!
# The averages at a pair and its real point

## Main statements

* `exists_pairAverageBound` compares two pairs with the same gauge field on the bonds
  whose blocks are in the top layer. Only (E1) and (E3) enter the comparison.
* `HasRealPoint.exists_averageBound` applies this to the real point of the formation.

## References

Core `lem:real-point`, last assertion, `prop:relative-average-order`(vi), `lem:product`.
-/

@[expose] public section

open Finset Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {r : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The average comparison in Core `lem:real-point`, also for a complex comparison
pair. The threshold `c` is that of `prop:relative-average-order`(vi). We take the
deviation constant `C₃ ≥ 2K` for its exponent constant `K` (see
`GaugeGroup.IsMoveOn.norm_mul_inv_sub_one_le`). The logarithm of the quotient of
the two moves is given by `ψ(B, -B₀)` of `lem:product`. -/
theorem exists_pairAverageBound (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c C₃ : ℝ, 0 < c ∧ 0 < C₃ ∧ ∀ {C : CubeSystem}, C.L = L →
      ∀ {P : PairSpaceParams N C G} {R : EvaluationRadii} {Ω : ℕ → Finset (Site C.size)}
      {n : ℕ} (hn : n ≤ C.k) {X : Finset (Site C.size)} {q p : PairOn N X} {U : SupportField G X}
      {T : Finset (Fin 4 × Site (C.cellNum n))},
      HasExplicitConditions P Ω (R.plusBounds P.β n) n q U →
      HasExplicitConditions P Ω (R.plusBounds P.β n) n p U →
      R.ρ₀ n ≤ c → R.ρ₁ n ≤ c → C₃ * R.ρ₁ n ≤ 1 / 8 →
      (∀ b ∈ T, C.bondCells hn b ⊆ layerOf Ω n X n) →
      ∃ B : T → Mat, ‖B‖ ≤ 3 * C₃ * R.ρ₁ n ∧ ∀ b : T,
        C.complexAverage n hn q.toConfig b.1.1 b.1.2 =
          expU (I • B b) * C.complexAverage n hn p.toConfig b.1.1 b.1.2 := by
  obtain ⟨c, K, hc, hK, H⟩ := exists_isMoveOn_fieldAverage_bondCells hr hG L
  set C₃ := max 1 (2 * K)
  have hC₃ : 0 < C₃ := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨c, C₃, hc, hC₃, ?_⟩
  intro C hL P R Ω n hn X q p U T hq hp hα hτ ht hT
  have hX (b) (hb : b ∈ T) := (hT b hb).trans (layerOf_subset Ω n X n)
  have hf := layerFactorPlus_le_one R.θ_pos.le R.θ_lt_one.le P.β_pos.le P.β_lt_one.le n n
  have h₁ := R.ρ₁_pos n
  have move {w : PairOn N X} (hw : HasExplicitConditions P Ω (R.plusBounds P.β n) n w U) :
      G.IsMoveOn T (fieldAverage C.toScales hr n hn (U.extend 1)).toConfig (K * R.ρ₁ n)
        (C.complexAverage n hn w.toConfig) := by
    obtain ⟨A, _, ha⟩ := hw
    have key := H hL C.two_le_mT (hn := hn) (U := U.extend 1) (A := A) (T := T)
      (R.ρ₀_pos n).le hα hτ (fun b hb ↦ ?_) fun b hb d hd ↦ ?_
    · intro b hb
      obtain ⟨B, hB, hBn, e⟩ := key b hb
      refine ⟨B, hB, hBn, Eq.trans (Scales.complexAverage_congr fun d hd ↦ ?_) e⟩
      have hd' := bondsIn_mono (hX b hb) hd
      rw [PairOn.toConfig_of_mem w hd', ha.eq ⟨d, hd'⟩, moveC, Pi.smul_apply, Pi.smul_apply,
        smul_smul, SupportField.toConfig_extend_of_mem U hd']
    · refine (Scales.plaqLeOnBlocks_iff_forall_mem_plaquettesIn (R.ρ₀_pos n).le).2 ?_
      rintro ⟨x, μ, ν⟩ hx
      obtain ⟨hlt, hx⟩ := mem_plaquettesIn.1 hx
      exact (ha.plaq_le n le_rfl x μ ν hlt.ne (hx.trans (hX b hb))
        (hT b hb (hx (mem_plaqCorners_self x μ ν)))).trans
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (R.ρ₀_pos n).le hf) (sq_nonneg _))
    · have hd' := bondsIn_mono (hX b hb) hd
      exact ⟨ha.form_mem d hd', (ha.form_le n le_rfl d hd' (hT b hb (mem_bondsIn.1 hd).1)).trans
        (mul_le_of_le_one_left h₁.le hf)⟩
  obtain ⟨B, hB, e⟩ := (move hq).exists_form hG (by positivity)
  obtain ⟨B₀, hB₀, e₀⟩ := (move hp).exists_form hG (by positivity)
  have hs (b : T) : ‖(B b : Mat)‖ + ‖-(B₀ b : Mat)‖ ≤ C₃ * R.ρ₁ n := by
    rw [norm_neg]
    have h := mul_le_mul_of_nonneg_right (show 2 * K ≤ C₃ from le_max_right _ _) h₁.le
    exact (add_le_add ((norm_le_pi_norm B b).trans hB)
      ((norm_le_pi_norm B₀ b).trans hB₀)).trans (by linarith)
  refine ⟨fun b ↦ psi (B b) (-(B₀ b : Mat)), (pi_norm_le_iff_of_nonneg (by positivity)).2
    (fun b ↦ ?_), fun b ↦ ?_⟩
  · refine (norm_psi_le_mul ((hs b).trans (by linarith))).trans ?_
    linarith only [hs b, mul_pos hC₃ h₁]
  · have eψ : expU (I • psi (B b) (-(B₀ b : Mat))) =
        expU (I • (B b : Mat)) * expU (I • (-(B₀ b : Mat))) :=
      Units.ext (exp_I_psi (((hs b).trans ht).trans_lt log_two_gt_eighth))
    rw [e b, e₀ b, eψ, smul_neg, ← expU_inv, mul_assoc, inv_mul_cancel_left]

/-- The comparison with the real point itself in Core `lem:real-point`, including when
the last chain has order `n` and only large-set membership is available. -/
theorem HasRealPoint.exists_averageBound (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c C₃ : ℝ, 0 < c ∧ 0 < C₃ ∧ ∀ {C : CubeSystem}, C.L = L →
      ∀ {P : PairSpaceParams N C G} {D R} {𝓚 : ConstructionClasses C G} {𝓡 : 𝓚.RealRoots}
      {o κ Ω} {n : ℕ} (hn : n ≤ C.k) {X : Finset (Site C.size)} {q p : PairOn N X} {U 𝔄}
      {T : Finset (Fin 4 × Site (C.cellNum n))},
      HasRealPoint P D R 𝓡 o κ Ω n X q U 𝔄 p → 𝓡.Conditions P D R →
      R.IsValidForBaseCurrent P.β C.L C.k → RadiusGrowth R.ρ₁ →
      R.ρ₀ n ≤ c → R.ρ₁ n ≤ c → C₃ * R.ρ₁ n ≤ 1 / 8 →
      (∀ b ∈ T, C.bondCells hn b ⊆ layerOf Ω n X n) →
      ∃ B : T → Mat, ‖B‖ ≤ 3 * C₃ * R.ρ₁ n ∧ ∀ b : T,
        C.complexAverage n hn q.toConfig b.1.1 b.1.2 =
          expU (I • B b) * C.complexAverage n hn p.toConfig b.1.1 b.1.2 := by
  obtain ⟨c, C₃, hc, hC₃, H⟩ := exists_pairAverageBound hr hG L
  refine ⟨c, C₃, hc, hC₃, ?_⟩
  intro C hL P D R 𝓚 𝓡 o κ Ω n hn X q p U 𝔄 T h hroot hR h₁
  exact H hL hn h.isConstructionPair.hasExplicitConditions
    (h.realPoint hroot hR h₁).2.1.hasExplicitConditions

end CoreLean.WilsonLoop
