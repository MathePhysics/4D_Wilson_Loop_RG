module

public import CoreLean.NearPartSplitBound
public import CoreLean.NearPartBound
public import CoreLean.RetainedJetCancellation
public import CoreLean.NearFunction

@[expose] public section

/-! # `lem:near-part-space`: the three parts at one point

BALABAN_CORE.tex (`959793639893`), proof of `lem:near-part-space`, "The split" and "The jet and the remainder": with
`B = B_Q + B_o` and `δB = δB_Q + δB_o`,
`|DΦ_□(B)[δB]| ⩽ |p₂ + p₃ + p₄| + |ρ| + |DΦ_□(B)[δB] − DΦ_□(B_Q)[δB_Q]|`, the first two bounded by
`lem:jet-cancellation` (`eq:jet-cancellation` and `eq:jet-remainder`) at the data `B_Q`, `δB_Q`, and the last by the
split (`near_split`).

`near_part_raw`: under the hypotheses of `lem:near-cancellation` on `Φ_□ = Σ_i𝔚_i` (`NCHyp`), the conclusions of
`prop:near-derivatives`(iv) for its terms, and the conclusions of `lem:jet-cancellation` (`JetCancellationBound`), for
functions `B`, `δB` on the edges whose restrictions to the bonds of `Q` satisfy `eq:near-cancellation-data` and the
support condition, `Φ_□` is holomorphic at `B` and `‖DΦ_□(B)[δB]‖` is at most the sum of the three bounds. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet RetainedNear

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hG : G.LieInput}

open Classical in
/-- **The three parts at one point** (see the module documentation). -/
theorem near_part_raw (Q : PairSetting hG S) {n : ℕ} (hnk : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ}
    (hjn : j ≤ n) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT)
    (Wf : NFIdx S (hjn.trans hnk) n k → (LBond (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) → gc hG) → ℂ)
    (Φx : NFIdx S (hjn.trans hnk) n k → ℝ) {δ Cnc h r CΦ Φ0 ϑ α α' β c₂₀ mm C₂₀ ρ δ₆ : ℝ}
    (hNC : NCHyp hG (nearGraph (k := k) Q hnk hjn hM hℓ) δ r CΦ Φ0 ϑ (nfX k) Wf Φx)
    (hJ : JetCancellationBound.{0, 0} δ Cnc)
    (hh0 : 0 < h) (hh1 : h ≤ 1) (hr0 : 0 < r) (hr1 : r ≤ 1) (hCΦ : 1 ≤ CΦ) (hΦ0 : 0 < Φ0) (hϑ : 0 ≤ ϑ)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hα'0 : 0 < α') (hα'1 : α' ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hhα : h * α ≤ r / 2)
    (hc : 0 < c₂₀ * mm) (hrc : r ≤ c₂₀ * mm) (hρ : 0 < ρ) (hK : 0 ≤ C₂₀ / mm) (hδ₆ : 0 ≤ δ₆)
    (H4 : ∀ i, (∀ B, ‖restrictBonds (nearBonds (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) (nfXt S i)
          (gridSide S (S.L ^ S.mM) n / 2)) B‖ < 2 * c₂₀ * mm → ‖B‖ < 2 * ρ →
        AnalyticAt ℂ (Wf i) B ∧ ‖Wf i B‖ ≤ Φx i) ∧
      ∀ m, 1 ≤ m → m ≤ 5 → ∀ B,
        ‖restrictBonds (nearBonds (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) (nfXt S i)
          (gridSide S (S.L ^ S.mM) n / 2)) B‖ ≤ c₂₀ * mm → ‖B‖ ≤ ρ →
        ∀ (v : Fin m → LBond (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) → gc hG) (i₀ : Fin m),
          ‖iteratedFDeriv ℂ m (Wf i) B v‖ ≤ (C₂₀ / mm) ^ m * Φx i *
            Real.exp (-δ₆ * supportDist (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) (nfXt S i) j (v i₀)) *
            ∏ l, ‖v l‖)
    (B dB : LBond (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) → gc hG)
    (hBQ : DataBounds (nearGraph (k := k) Q hnk hjn hM hℓ) h α β (restrQ (nearGraph (k := k) Q hnk hjn hM hℓ) B))
    (hdQ : DataBounds (nearGraph (k := k) Q hnk hjn hM hℓ) h α' β (restrQ (nearGraph (k := k) Q hnk hjn hM hℓ) dB))
    (hvan : ∀ b : BondQ nq (ngR S n j), lpt b.1.1 ∉ RetainedNear.cube nq (ngR S n j) →
      restrQ (nearGraph (k := k) Q hnk hjn hM hℓ) dB ((nearGraph (k := k) Q hnk hjn hM hℓ).bond b) = 0)
    (hBρ : ‖B‖ ≤ ρ) :
    AnalyticAt ℂ (Wsum Wf) B ∧
      ‖fderiv ℂ (Wsum Wf) B dB‖ ≤
        41 * max 1 ((2 ^ 12 * ngR S n j * h * α / r) ^ 2) *
          (Cnc * (1 + CΦ / r) ^ 4 * Φ0 * ngR S n j ^ 4 * h ^ 2 * α * α' *
            (h ^ (2 + β) + ngR S n j * (ϑ + Real.exp (-δ * ngR S n j / 64))) +
            CΦ / r ^ 2 * Φ0 * ngR S n j * h ^ 2 * α * α') +
        2 ^ 13 * (CΦ / r) * Φ0 * ngR S n j ^ 4 * h * α' * (h * α / r) ^ 4 +
        (∑ i, Φx i) * (C₂₀ / mm * ‖dB - restrQ (nearGraph (k := k) Q hnk hjn hM hℓ) dB‖ +
          (C₂₀ / mm) ^ 2 * (‖B - restrQ (nearGraph (k := k) Q hnk hjn hM hℓ) B‖ *
            ‖restrQ (nearGraph (k := k) Q hnk hjn hM hℓ) dB‖)) * Real.exp (-δ₆ * (ngR S n j - 4)) := by
  set Γ := nearGraph (k := k) Q hnk hjn hM hℓ with hΓ
  set bQ := restrQ Γ B with hbQd
  set dQ := restrQ Γ dB with hdQd
  have hR2 : 2 ≤ ngR S n j := by linarith [ngR_ge_54 Q n j hM]
  -- the jet and the remainder at `B_Q`, `δB_Q`
  obtain ⟨hJ1, hJ2⟩ := hJ G hG nq (ngR S n j) h r CΦ Φ0 ϑ α α' β Γ (nfX k) Wf Φx hR2 hh0 hh1 hr0 hr1 hCΦ hΦ0 hϑ
    hNC hα0 hα1 hα'0 hα'1 hβ0 hβ1 bQ dQ hBQ hdQ hvan
  have hJ2' := hJ2 hhα
  have hjet : ‖fderiv ℂ (Wsum Wf) bQ dQ‖ ≤
      41 * max 1 ((2 ^ 12 * ngR S n j * h * α / r) ^ 2) *
          (Cnc * (1 + CΦ / r) ^ 4 * Φ0 * ngR S n j ^ 4 * h ^ 2 * α * α' *
            (h ^ (2 + β) + ngR S n j * (ϑ + Real.exp (-δ * ngR S n j / 64))) +
            CΦ / r ^ 2 * Φ0 * ngR S n j * h ^ 2 * α * α') +
        2 ^ 13 * (CΦ / r) * Φ0 * ngR S n j ^ 4 * h * α' * (h * α / r) ^ 4 := by
    have e : fderiv ℂ (Wsum Wf) bQ dQ = (pTerm (Wsum Wf) bQ dQ 1 + pTerm (Wsum Wf) bQ dQ 2 + pTerm (Wsum Wf) bQ dQ 3) +
        (fderiv ℂ (Wsum Wf) bQ dQ - (pTerm (Wsum Wf) bQ dQ 1 + pTerm (Wsum Wf) bQ dQ 2 + pTerm (Wsum Wf) bQ dQ 3)) := by
      ring
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add hJ1 hJ2')
  -- the split
  have hbo : ∀ b, (B - bQ) (nBond Q hnk k hjn hM b) = 0 := fun b => by
    show B (Γ.bond b) - restrQ Γ B (Γ.bond b) = 0
    rw [restrQ_bond, sub_self]
  have hdO : ∀ b, (dB - dQ) (nBond Q hnk k hjn hM b) = 0 := fun b => by
    show dB (Γ.bond b) - restrQ Γ dB (Γ.bond b) = 0
    rw [restrQ_bond, sub_self]
  have hbQn : ‖bQ‖ ≤ c₂₀ * mm := by
    have hha : 0 ≤ h * α := by positivity
    refine (pi_norm_le_iff_of_nonneg hc.le).2 fun c => ?_
    rw [← Submodule.norm_coe]
    exact (data_norm_le Γ hBQ hha c).trans (by linarith)
  have hseg : ∀ s ∈ segment ℝ (0 : ℂ) 1, ‖bQ + s • (B - bQ)‖ ≤ ρ := fun s hs => by
    have hs1 : ‖s‖ ≤ 1 := by
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hs
      simp only [smul_zero, zero_add]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb, norm_one, mul_one]
      linarith
    refine (pi_norm_le_iff_of_nonneg hρ.le).2 fun c => ?_
    have hc' : ‖B c‖ ≤ ρ := (norm_le_pi_norm B c).trans hBρ
    by_cases hcq : ∃ b, Γ.bond b = c
    · obtain ⟨b, rfl⟩ := hcq
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, hbQd, restrQ_bond, sub_self, smul_zero, add_zero]
      exact hc'
    · have h0 : bQ c = 0 := restrQ_out Γ B c fun b hb => hcq ⟨b, hb⟩
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, h0, sub_zero, zero_add, norm_smul]
      calc ‖s‖ * ‖B c‖ ≤ 1 * ‖B c‖ := mul_le_mul_of_nonneg_right hs1 (norm_nonneg _)
        _ = ‖B c‖ := one_mul _
        _ ≤ ρ := hc'
  have hΦx := hNC.Φx_nonneg
  obtain ⟨hanB, hsplit⟩ := near_split Q hnk k hjn hM hℓ Wf Φx hc hρ hK hδ₆ hΦx H4 bQ (B - bQ) dQ (dB - dQ) hbo hdO
    hbQn hseg
  have eB : bQ + (B - bQ) = B := add_sub_cancel bQ B
  have edB : dQ + (dB - dQ) = dB := add_sub_cancel dQ dB
  rw [eB, edB] at hsplit
  rw [eB] at hanB
  refine ⟨hanB, ?_⟩
  have e : fderiv ℂ (Wsum Wf) B dB = fderiv ℂ (Wsum Wf) bQ dQ + (fderiv ℂ (Wsum Wf) B dB - fderiv ℂ (Wsum Wf) bQ dQ) := by
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have := add_le_add hjet hsplit
  linarith

end RetainedSmallField
end CoreLean

end
