module

public import CoreLean.CoverCoeff

@[expose] public section

/-! # The kernels of the two polarisations

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `lem:polarisation-covering`: "`Π(b, b') = Σ_{r ∈ 𝒫}Π'(b̃, rb̃') + ε(b, b')` …
with `t₀ε(b, b') = ∂_s∂_t(Φ_l − N^{−4}Φ'_l)|_{s=t=0}`" (`eq:covering-polarisation`).

The sum of the terms is the sum over the small domains and the sum over the others (`polPhi_split`), so the
polarisation is the sum of their second derivatives (`polForm_split`). At the single bonds `T₀𝟏_{⟨0,e_μ⟩}`,
`T₀𝟏_{⟨x,x+e_ν⟩}` the polarisation of `𝕋` is `t₀Π_{μν}(x)`, `t₀ = tr T₀²`, and that of `𝕋'` at the lifts is
`t₀DΣ_{py' = x}Π'_{μν}(y')` (`coeff_single`, `coeff_lift_single`, `fibre_double_sum`); the parts over the small
domains are related by `cover_small_D2`. Hence (`kernel_cover`)
`t₀(Π_{μν}(x) − Σ_{py' = x}Π'_{μν}(y')) = D²Φ_l(0)[T₀𝟏, T₀𝟏'] − D^{−1}D²Φ'_l(0)[(T₀𝟏) ∘ p, (T₀𝟏') ∘ p]`.
* `polPhi_split`, `polForm_split`, `kernel_cover`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace Cover

open Lattices DomainGrid SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages RetainedVariational
  RetainedSmallField PairConcrete Polarisation Matrix

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

lemma polPhi_split (S : SeqDom) {hG : G.LieInput} {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k}
    (c : ZoneChart S Q univ j hj) (E : TermFamily (N := N) S) (ℓ₀ : ℝ) :
    polPhi S c E = polPhiSm S c E ℓ₀ + polPhiLg S c E ℓ₀ := by
  classical
  funext B
  rw [polPhi_eq_sum, Pi.add_apply]
  unfold polPhiSm polPhiLg
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_filter_add_sum_filter_not]

lemma polForm_split (S : SeqDom) {hG : G.LieInput} {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k}
    (c : ZoneChart S Q univ j hj) (E : TermFamily (N := N) S) (ℓ₀ : ℝ)
    (hs : ContDiffAt ℂ 2 (polPhiSm S c E ℓ₀) 0) (hl : ContDiffAt ℂ 2 (polPhiLg S c E ℓ₀) 0)
    (B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) :
    polForm S c E B₁ B₂ = iteratedFDeriv ℂ 2 (polPhiSm S c E ℓ₀) 0 ![B₁, B₂] +
      iteratedFDeriv ℂ 2 (polPhiLg S c E ℓ₀) 0 ![B₁, B₂] := by
  unfold polForm
  rw [polPhi_split S c E ℓ₀, iteratedFDeriv_add_apply hs hl]
  rfl

variable {S S' : SeqDom} {d : ℕ} {hG : G.LieInput} (Q : PairSetting hG S) (Q' : PairSetting hG S') {j : ℕ}
  (hj : j ≤ S.k) (hj' : j ≤ S'.k)

open Classical in
/-- **The kernel of `𝕋` is the sum of the kernel of `𝕋'` over a fibre, up to the domains which are not small.** -/
theorem kernel_cover (hc : IsCover S S' d) (c : ZoneChart S Q univ j hj) (c' : ZoneChart S' Q' univ j hj')
    (E : TermFamily (N := N) S) (E' : TermFamily (N := N) S') (ℓ₀ : ℝ)
    (P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ) (P' : LBond (zoneT S' Q' univ j hj') → LBond (zoneT S' Q' univ j hj') → ℂ)
    (hexp : ∀ B₁ B₂, polForm S c E B₁ B₂ = ∑ b, ∑ b', P b b' * trace ((B₁ b : Mat) * (B₂ b' : Mat)))
    (hexp' : ∀ B₁ B₂, polForm S' c' E' B₁ B₂ = ∑ b, ∑ b', P' b b' * trace ((B₁ b : Mat) * (B₂ b' : Mat)))
    (hT : ∀ (k y₁ y₂ : Site (nn (hS S') S'.mT S'.k j)) (μ ν : Fin 4),
      P' (zoneBond S' Q' hj' (y₁ + k) μ) (zoneBond S' Q' hj' (y₂ + k) ν) =
        P' (zoneBond S' Q' hj' y₁ μ) (zoneBond S' Q' hj' y₂ ν))
    (hD2 : ∀ B₁ B₂, iteratedFDeriv ℂ 2 (polPhiSm S' c' E' ℓ₀) 0
        ![liftDataL Q Q' hj hj' hc B₁, liftDataL Q Q' hj hj' hc B₂] =
      ((Finset.univ.filter fun y' : Site (nn (hS S') S'.mT S'.k j) =>
        criticalRegularPeriodReduction (coverDvd hc j) y' = 0).card : ℂ) *
        iteratedFDeriv ℂ 2 (polPhiSm S c E ℓ₀) 0 ![B₁, B₂])
    (hs : ContDiffAt ℂ 2 (polPhiSm S c E ℓ₀) 0) (hl : ContDiffAt ℂ 2 (polPhiLg S c E ℓ₀) 0)
    (hs' : ContDiffAt ℂ 2 (polPhiSm S' c' E' ℓ₀) 0) (hl' : ContDiffAt ℂ 2 (polPhiLg S' c' E' ℓ₀) 0)
    (T₀ : G.lieCSubmodule hG) (μ ν : Fin 4) (x : Site (nn (hS S) S.mT S.k j)) :
    trace ((T₀ : Mat) * (T₀ : Mat)) * (polK S Q hj P μ ν x -
      ∑ y' ∈ Finset.univ.filter (fun y' => criticalRegularPeriodReduction (coverDvd hc j) y' = x),
        polK S' Q' hj' P' μ ν y') =
    iteratedFDeriv ℂ 2 (polPhiLg S c E ℓ₀) 0 ![Pi.single (zoneBond S Q hj 0 μ) T₀, Pi.single (zoneBond S Q hj x ν) T₀] -
      (((Finset.univ.filter fun y' : Site (nn (hS S') S'.mT S'.k j) =>
        criticalRegularPeriodReduction (coverDvd hc j) y' = 0).card : ℂ))⁻¹ *
      iteratedFDeriv ℂ 2 (polPhiLg S' c' E' ℓ₀) 0
        ![liftDataL Q Q' hj hj' hc (Pi.single (zoneBond S Q hj 0 μ) T₀),
          liftDataL Q Q' hj hj' hc (Pi.single (zoneBond S Q hj x ν) T₀)] := by
  set D : ℂ := ((Finset.univ.filter fun y' : Site (nn (hS S') S'.mT S'.k j) =>
    criticalRegularPeriodReduction (coverDvd hc j) y' = 0).card : ℂ) with hDd
  have hD : D ≠ 0 := by
    rw [hDd, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
    exact ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, red_zero _⟩⟩
  set s₁ := (Pi.single (zoneBond S Q hj 0 μ) T₀ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG)
  set s₂ := (Pi.single (zoneBond S Q hj x ν) T₀ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG)
  set t₀ := trace ((T₀ : Mat) * (T₀ : Mat)) with ht₀
  set A := iteratedFDeriv ℂ 2 (polPhiSm S c E ℓ₀) 0 ![s₁, s₂] with hA
  set Bl := iteratedFDeriv ℂ 2 (polPhiLg S c E ℓ₀) 0 ![s₁, s₂] with hBl
  set Bl' := iteratedFDeriv ℂ 2 (polPhiLg S' c' E' ℓ₀) 0
    ![liftDataL Q Q' hj hj' hc s₁, liftDataL Q Q' hj hj' hc s₂] with hBl'
  set Sf := ∑ y' ∈ Finset.univ.filter (fun y' => criticalRegularPeriodReduction (coverDvd hc j) y' = x),
    polK S' Q' hj' P' μ ν y' with hSf
  -- the polarisation of `𝕋` at the single bonds
  have hP1 : P (zoneBond S Q hj 0 μ) (zoneBond S Q hj x ν) * t₀ = A + Bl := by
    rw [← coeff_single (polForm S c E) P hexp, polForm_split S c E ℓ₀ hs hl]
  -- the polarisation of `𝕋'` at the lifts
  have hP2 : D * Sf * t₀ = D * A + Bl' := by
    rw [← fibre_double_sum Q Q' hj hj' hc P' hT μ ν x,
      ← coeff_lift_single Q Q' hj hj' hc (polForm S' c' E') P' hexp', polForm_split S' c' E' ℓ₀ hs' hl', hD2]
  have hDinv : D⁻¹ * D = 1 := inv_mul_cancel₀ hD
  show t₀ * (P (zoneBond S Q hj 0 μ) (zoneBond S Q hj x ν) - Sf) = Bl - D⁻¹ * Bl'
  linear_combination hP1 - D⁻¹ * hP2 + (Sf * t₀ - A) * hDinv

end Cover
end CoreLean

end
