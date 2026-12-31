module

public import CoreLean.WilsonLoop.Core.EvaluationPairs
public import CoreLean.WilsonLoop.Core.ExplicitLayerBounds

/-!
# The allowance for the joined divergence forms

Core `prop:membership-chain`(b),(c) and `eq:excess-room`. These are the
bounds for the maximum and the error of the cut-off in the last step of
the proof, prior to any contraction for a rotation.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

variable {C : CubeSystem} {ρ : StepRadii} {N j h i l : ℕ} {θb K B b u : ℝ}

/-- The three radii in the proof of `prop:membership-chain`, and the final
maximum of the two bounds of (E4). The last inequality keeps one third of
the gap, in units of the least layer factor, in reserve. Here `B = C₃₂`,
`b = 𝔢_h` in (b), and `u = 𝔢_l` in (c). -/
theorem innerCoreNumbers (hv : ρ.IsValid N C.L) (hθ : θb ∈ Set.Icc 0 ρ.θ)
    (hK : 0 < K) (hBK : B ≤ K)
    (hcut : 192 * (C.L : ℝ) * ρ.Cα ≤ (ρ.θ - θb) * (1 - ρ.β) * C.M * C.R (h + 1))
    (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hb' : C.spacing i / C.spacing h * b ≤ (layerMargin ρ.β ρ.θ / (6 * K * ρ.CJ * ρ.Cα)) * ρ.ρ₀ i)
    (hu' : C.spacing i / C.spacing l * u ≤ (ρ.θ - θb) *
      (layerMargin ρ.β ρ.θ / (6 * K * ρ.CJ * ρ.Cα)) * ρ.ρ₀ i) :
    let κ := layerMargin ρ.β ρ.θ
    let c := layerFactor ρ.β j i
    let δ := ρ.θ - θb
    let e := 64 * (C.L : ℝ) * ρ.Cα / ((C.M : ℝ) * C.R (h + 1))
    (∀ r ∈ ({ρ.ρ₀ i, ρ.ρ₁ i, ρ.ρ₀ i / ρ.CJ} : Set ℝ),
      B * (C.spacing i / C.spacing h * b) ≤ κ / 6 * r ∧
      2 * B * (C.spacing i / C.spacing l * u) ≤ δ * κ / 3 * r ∧
      θb * c * r + 2 * B * (C.spacing i / C.spacing l * u) ≤ (θb + δ / 3) * c * r) ∧
    e ≤ δ * (1 - ρ.β) / 3 ∧
    max ((θb + δ / 3) * c) (κ / 6) + e + δ * (1 - ρ.β) / 3 ≤ ρ.θ * c := by
  intro κ c δ e
  have hJ := one_pos.trans_le hv.one_le_CJ
  have hα := one_pos.trans_le hv.one_le_Cα
  have hδ : 0 ≤ δ := sub_nonneg.2 hθ.2
  have hκ : 0 ≤ κ := layerMargin_nonneg hv.β_nonneg (hv.β_le.trans (by norm_num))
    (hθ.1.trans hθ.2) hv.lt_one.le
  have hκ' : κ ≤ 1 / 8 :=
    (min_le_left _ _).trans (by
      linarith only [(mul_le_of_le_one_right hv.β_nonneg hv.lt_one.le).trans hv.β_le])
  have hc : 1 - ρ.β ≤ c := one_sub_le_layerFactor hv.β_nonneg j i
  have hc' : 3 / 4 ≤ c := by linarith only [hv.β_le, hc]
  have he : e ≤ δ * (1 - ρ.β) / 3 := by
    have hM : 0 < C.M := pow_pos C.L_pos _
    have hR : 0 < C.R (h + 1) := pow_pos C.L_pos _
    unfold e δ
    rw [div_le_iff₀ (by positivity)]
    linarith only [hcut]
  have hsum := mul_le_mul_of_nonneg_left hc hδ
  refine ⟨?_, he, ?_⟩
  · intro r hr
    have hrr : 0 ≤ r ∧ ρ.ρ₀ i ≤ ρ.CJ * ρ.Cα * r := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl | rfl
      · exact ⟨hv.ρ₀_nonneg i, le_mul_of_one_le_left (hv.ρ₀_nonneg i)
          (one_le_mul_of_one_le_of_one_le hv.one_le_CJ hv.one_le_Cα)⟩
      · rw [mul_assoc]
        exact ⟨hv.ρ₁_nonneg i, (hv.ρ₀_le i).trans
          (le_mul_of_one_le_left (mul_nonneg hα.le (hv.ρ₁_nonneg i)) hv.one_le_CJ)⟩
      · rw [mul_comm ρ.CJ, mul_assoc, mul_div_cancel₀ _ hJ.ne']
        exact ⟨div_nonneg (hv.ρ₀_nonneg i) hJ.le,
          le_mul_of_one_le_left (hv.ρ₀_nonneg i) hv.one_le_Cα⟩
    have key {t v : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v)
        (h : v ≤ t * (κ / (6 * K * ρ.CJ * ρ.Cα)) * ρ.ρ₀ i) : B * v ≤ t * κ / 6 * r := by
      have hν : 0 ≤ (κ / (6 * K * ρ.CJ * ρ.Cα)) := div_nonneg hκ (by positivity)
      refine (mul_le_mul hBK h hv hK.le).trans ?_
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hrr.2 (mul_nonneg ht hν)) hK.le).trans_eq ?_
      field_simp
    have h₁ := key (t := 1) zero_le_one
      (mul_nonneg (div_pos (C.spacing_pos i) (C.spacing_pos h)).le hb) (by rwa [one_mul])
    have h₂ := key hδ (mul_nonneg (div_pos (C.spacing_pos i) (C.spacing_pos l)).le hu) hu'
    have h₃ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show κ ≤ c by linarith only [hκ', hc']) hδ) hrr.1
    unfold δ at h₂ h₃ ⊢
    exact ⟨by linarith only [h₁], by linarith only [h₂], by linarith only [h₂,h₃]⟩
  · rw [← le_sub_iff_add_le, ← le_sub_iff_add_le, max_le_iff]
    have ht := mul_le_mul_of_nonneg_right hv.half_le (show 0 ≤ c by linarith only [hc'])
    have hb' := mul_nonneg hθ.1 (show 0 ≤ c by linarith only [hc'])
    unfold δ at he hsum ⊢
    constructor <;> linarith only [ht, hb', hκ', hc', he, hsum]

end CoreLean.WilsonLoop
