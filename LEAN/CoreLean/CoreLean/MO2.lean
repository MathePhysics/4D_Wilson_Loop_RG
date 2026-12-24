module

public import CoreLean.MO1
public import CoreLean.RetainedMinimalOrbitFinish

@[expose] public section

/-! # `thm:minimiser`(ii): the minimal configurations form the orbit

`thm:minimiser`(ii): "[...] and the minimal configurations in this set form the same orbit." The clause in the form
`RetainedMinimalCriticalAt` (a minimal configuration of the data fibre is critical; with the first clause of (ii), the
equivalence of `RetainedMinimalOrbitAt`, it lies in the orbit), the theorem `thm:minimiser` with it
(`RetainedMinimalOrbitTheoremM`), and its proof at the final truncation under the hypotheses of
`retained_minimal_orbit_final_fields` (`retained_minimal_orbit_final_minimal_critical`): for `k = 0` the fibre is the
point `U`, and otherwise `retained_minimal_orbit_minimal_critical` with the candidate equal to `U`.
* `RetainedMinimalCriticalAt`, `RetainedMinimalOrbitTheoremM`, `RetainedMinimalOrbitTheoremM.toTheorem`,
  `minimal_critical_transport`, `retained_minimal_orbit_final_minimal_critical`. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal
  RetainedAxialRepresentative PairConcrete RelativeAverage BlockFormDirichlet
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The second clause of `thm:minimiser`(ii)**: the minimal configurations of `𝔘(a^v₀) ∩ 𝔙(V)` are critical. -/
def RetainedMinimalCriticalAt (hG : G.LieInput) (S : SeqDom) (aV0 : ℝ) (V : LBond S → Matˣ) : Prop :=
  ∀ W : Config N (SequenceAverages.N0 S), MinimalField S hG aV0 V W → CriticalField S hG W

/-- `thm:minimiser` with both clauses of (ii). -/
def RetainedMinimalOrbitTheoremM (hG : G.LieInput) (L m₁ R₁ : ℕ)
    (ρb c4 c5Box Cpf c5 a5 cb CJ B5 C3 : ℝ) (CInterior : ℝ → ℝ) : Prop :=
  let M₁ := L ^ m₁
  ∃ (R₂ : ℕ) (aV0 aV1 B₃ : ℝ), R₁ ≤ R₂ ∧ ρb ≤ ((R₂ * M₁ : ℕ) : ℝ) ∧
    0 < aV0 ∧ 0 < aV1 ∧ 1 ≤ B₃ ∧ 2 * B₃ * aV1 ≤ aV0 ∧ aV0 ≤ c4 / (L : ℝ)^2 ∧
    B₃ * aV1 ≤ cb ∧ (20 * (L : ℝ) + 3 * R₁) * M₁ * (L : ℝ)^3 * aV0 ≤ c5Box ∧
    2 * ((M₁ : ℝ) + 1) * Cpf * aV0 ≤ min c5 a5 ∧
    2 * (L : ℝ)^3 * (1 + CJ) * (1 + 10 * B5) * Cpf * aV1 ≤ aV0 ∧
    2 * (1 + 10 * B5) * Cpf * aV1 ≤ cb ∧
    1024 * (B5 + Real.sqrt N * Cpf) * Cpf * aV1 ≤ 1 ∧
    4 * (L : ℝ) * B5 * Cpf * aV1 ≤ min (c4 / 2) (2 * C3)⁻¹ ∧
    ∀ (S : SeqDom), S.L = L → S.mM = m₁ → R₂ ≤ S.R →
      10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (V : LBond S → Matˣ), (∀ c, V c ∈ G.carrier) →
    ∀ ε₁ : ℝ, 0 ≤ ε₁ → ε₁ ≤ aV1 → RegularData S V ε₁ →
    RetainedMinimalOrbitAt hG S L m₁ R₂ aV0 aV1 B₃ ε₁ V CInterior ∧ RetainedMinimalCriticalAt hG S aV0 V

omit [NeZero N] in
theorem RetainedMinimalOrbitTheoremM.toTheorem {hG : G.LieInput} {L m₁ R₁ : ℕ}
    {ρb c4 c5Box Cpf c5 a5 cb CJ B5 C3 : ℝ} {CInterior : ℝ → ℝ}
    (h : RetainedMinimalOrbitTheoremM hG L m₁ R₁ ρb c4 c5Box Cpf c5 a5 cb CJ B5 C3 CInterior) :
    RetainedMinimalOrbitTheorem hG L m₁ R₁ ρb c4 c5Box Cpf c5 a5 cb CJ B5 C3 CInterior := by
  obtain ⟨R₂, aV0, aV1, B₃, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hS⟩ := h
  exact ⟨R₂, aV0, aV1, B₃, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    fun S a b c d V hV ε e f g => (hS S a b c d V hV ε e f g).1⟩

omit [NeZero N] in
theorem minimal_critical_transport (hG : G.LieInput) {S T : SeqDom} (e : T = S) (V : LBond S → Matˣ) {aV0 : ℝ} :
    RetainedMinimalCriticalAt (N := N) hG T aV0 (e.symm ▸ V) → RetainedMinimalCriticalAt hG S aV0 V := by
  cases e
  exact id

variable {S : SeqDom}

local notation "Cfg" => Config N (SequenceAverages.N0 S)

/-- **The minimal configurations are critical**, under the hypotheses of `retained_minimal_orbit_final_fields`. -/
theorem retained_minimal_orbit_final_minimal_critical (hG : G.LieInput) (hComplex : G.carrier ≤ G.complexified)
    (V : LBond S → Matˣ) (U : Cfg) {α αlc Cpf a₄ B_H C₆ a₅ B₅ CJ δ aV0 B₂ : ℝ}
    (hCrit : CriticalField S hG U)
    (hReg : RegularField S hG U αlc) (hRegBudget : αlc ≤ aV0) (hPrior : α ≤ aV0)
    (hRM : S.L ≤ S.R * S.L ^ S.mM) (hGauge : RetainedMinimalOrbitGaugeAt hG S aV0)
    (hLast : S.k = 0 ∨ MinimalOrbitLastMove hG S V α Cpf a₄ B_H C₆ a₅ B₅ CJ δ U)
    (hInitial : S.k = 0 → ∀ W ∈ DataFibre S G V, W = U)
    (hδ : 0 ≤ δ) (ha₄ : 0 ≤ a₄) (hBH : 0 ≤ B_H)
    (hLift : B_H * (480 * (S.L : ℝ) * δ) ≤ a₄ / 4)
    (hSmall : B₂ * (Cpf * aV0 + δ) ≤ min a₅ (a₄ / 4))
    (hLandau : ∀ (U W : Cfg) (ε : ℝ), 0 ≤ ε → ε ≤ δ →
      RegularField S hG U aV0 → RegularField S hG W aV0 → InAxialGauge S .mean U W →
      (∀ c, ‖((layerData S W c * (layerData S U c)⁻¹ : Matˣ) : Mat) - 1‖ ≤ ε) →
      RetainedLandauGaugeAt S hG (Set.univ : Set (Tor (ellT S.L S.mT))) U W (Cpf * aV0 + ε) B₂) :
    RetainedMinimalCriticalAt hG S aV0 V := by
  intro W hW
  have hUReg := retained_regularField_mono hG S U hRegBudget hReg
  rcases hLast with hZero | hMove
  · rw [hInitial hZero W hW.1]
    exact hCrit
  obtain ⟨U₀, v, hReg₀, hv, d, hMin, hPre, hDataBound, hReal, hB, hNear, hEq⟩ := hMove
  have hLandau' (W : Cfg) (hWF : W ∈ DataFibre S G (gaugeLayerData S V v))
      (hWR : RegularField S hG W aV0) (hWA : InAxialGauge S .mean U₀ W) :=
    hLandau U₀ W δ hδ le_rfl (retained_regularField_mono hG S U₀ hPrior hReg₀) hWR hWA
      (fun c => by rw [hWF.2]; exact hDataBound c)
  have hLift' := (mul_le_mul_of_nonneg_left hB hBH).trans hLift
  have hCandReg : RegularField S hG (retainedMinimalOrbitCandidate d V v) aV0 := hEq ▸ hUReg
  have hCandCrit : CriticalField S hG (retainedMinimalOrbitCandidate d V v) := hEq ▸ hCrit
  exact retained_minimal_orbit_minimal_critical hG hComplex d V v hv hRM ha₄ hGauge
    (retained_regularField_mono hG S U₀ hPrior hReg₀) hPre hMin hNear hLift'
    (hSmall.trans (min_le_left _ _)) (hSmall.trans (min_le_right _ _)) hLandau' hReal hCandReg hCandCrit hW

end

end CoreLean.RetainedVariational
