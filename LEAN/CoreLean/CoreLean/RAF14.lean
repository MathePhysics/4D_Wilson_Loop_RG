module

public import CoreLean.RAF13
public import CoreLean.RetainedFunctional

@[expose] public section

/-! # `prop:action-fluctuation`, RAF14: the functional at the first fixed point

Proof of `prop:action-fluctuation`, *the functional*: with `𝔄 = H₁𝔟` and `B_* = 𝒜₁ + 𝔄`, `𝒜₁ = 𝒜₁(𝔄)`, the solution is
`𝓗₁(𝔟) = T(B_*) = B_* − H_π(D(B_*))`. Since `RD^*𝓗₁(𝔟) = 0` and `RD^*H_π = 0` (the Landau clauses), `RD^*B_* = 0`, and
`lem:functional` at `𝐉 = J = J(U)`, with its last statement, gives
`A(e^{ia₀𝓗₁(𝔟)}U) = A(U) + ⟨B_*, J⟩ + ½⟨B_*, ΓB_*⟩ + 𝖵_π(B_*)`, `Γ = Δ(U) − Δ'_π − Δ^{(2)}_π`, where
`⟨B_*, Δ'_πB_*⟩ = 0`.
* `expMul_eq_moveC`, `action_expansion_chart`. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  BlockFormDirichlet RetainedGauge RetainedVariational SFBounds ConcretePairing
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Ω" => (Set.univ : Set Torus)
local notation "Rows" => (retainedLayerBonds S Ω → Mat)

omit [NeZero N] in
theorem expMul_eq_moveC (U : Cfg) (A : Forms) : expMul (aC S) A U = AverageHolo.moveC U (aC S • A) := by
  funext μ x
  simp only [expMul, AverageHolo.moveC, Pi.smul_apply, smul_smul]

/-- **`A(e^{ia₀𝓗₁(𝔟)}U) = A(U) + ⟨B_*, J⟩ + ½⟨B_*, ΓB_*⟩ + 𝖵_π(B_*)`.** -/
theorem action_expansion_chart (hG : G.LieInput) {U : Cfg} {α₀ a₄ B_H C₆ r : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (hFunc : RetainedFunctionalAtBackground hG Ω U (current (aC S) hG U) r d.D)
    (hCurrent : RetainedLandauCurrentClauses hG Ω U (current (aC S) hG U)) (b : Rows)
    (hK : retainedFunctionalGauge hG Ω U (retainedCriticalSolutionOne d b) = 0)
    (hl : ∀ i x, (d.F₁ (retainedLieProjection hG (retainedCriticalLiftOne hG U b)) +
      retainedCriticalLiftOne hG U b) i x ∈ G.lieC)
    (hs : landauValueNorm (fun _ => 1) (-1) (d.F₁ (retainedLieProjection hG (retainedCriticalLiftOne hG U b)) +
      retainedCriticalLiftOne hG U b) ≤ r) :
    action (AverageHolo.moveC U (aC S • retainedCriticalSolutionOne d b)) =
      action U + pairForm1 (aC S) (d.F₁ (retainedLieProjection hG (retainedCriticalLiftOne hG U b)) +
          retainedCriticalLiftOne hG U b) (current (aC S) hG U) +
        (1 / 2 : ℂ) * pairForm1 (aC S) (d.F₁ (retainedLieProjection hG (retainedCriticalLiftOne hG U b)) +
          retainedCriticalLiftOne hG U b)
          ((hessLin (aC S) hG (aC_ne S) U - dirichletDeltaPi S hG (retainedFunctionalData Ω U (current (aC S) hG U)) -
            dirichletDelta2pi hG Ω U (current (aC S) hG U))
            (d.F₁ (retainedLieProjection hG (retainedCriticalLiftOne hG U b)) + retainedCriticalLiftOne hG U b)) +
        retainedPotentialPi hG Ω U (current (aC S) hG U) d.D
          (d.F₁ (retainedLieProjection hG (retainedCriticalLiftOne hG U b)) + retainedCriticalLiftOne hG U b) := by
  set J := current (aC S) hG U with hJdef
  set Bs := d.F₁ (retainedLieProjection hG (retainedCriticalLiftOne hG U b)) + retainedCriticalLiftOne hG U b with hBsdef
  set Γ := hessLin (aC S) hG (aC_ne S) U - dirichletDeltaPi S hG (retainedFunctionalData Ω U J) -
    dirichletDelta2pi hG Ω U J with hΓdef
  set H := retainedLinearisingHpi hG Ω U J with hHdef
  have hA : retainedCriticalSolutionOne d b = Bs - H (d.D Bs) := rfl
  obtain ⟨h1, h2, h3⟩ := hFunc.1 Bs hl hs
  have hKBs : retainedFunctionalGauge hG Ω U Bs = 0 := by
    have e : Bs = retainedCriticalSolutionOne d b + H (d.D Bs) := by rw [hA]; abel
    rw [e, map_add, hK, retainedFunctional_Hpi_gauge hG Ω U J hCurrent rfl, add_zero]
  obtain ⟨-, hdiff, hΔ₂⟩ := h3 rfl hKBs
  have h4 := (hFunc.2 Bs Bs hKBs hKBs).1
  rw [hdiff] at h2
  rw [← expMul_eq_moveC, hA]
  have hJ0 : pairForm1 (aC S) (Bs - H (d.D Bs)) (J - current (aC S) hG U) = 0 := by
    rw [sub_self, map_zero]
  rw [hJ0, add_zero] at h1
  rw [h1]
  have hΓ : pairForm1 (aC S) Bs (Γ Bs) = pairForm1 (aC S) Bs (hessLin (aC S) hG (aC_ne S) U Bs) -
      pairForm1 (aC S) Bs (dirichletDeltaPi S hG (retainedFunctionalData Ω U J) Bs) -
      pairForm1 (aC S) Bs (dirichletDelta2pi hG Ω U J Bs) := by
    simp only [Γ, LinearMap.sub_apply, map_sub]
  have hΔ : pairForm1 (aC S) Bs ((hessLin (aC S) hG (aC_ne S) U - dirichletDelta2 hG Ω U J) Bs) =
      pairForm1 (aC S) Bs (hessLin (aC S) hG (aC_ne S) U Bs) - pairForm1 (aC S) Bs (dirichletDelta2 hG Ω U J Bs) := by
    simp only [LinearMap.sub_apply, map_sub]
  rw [hΔ, hΓ, hΔ₂, h4, sub_eq_zero.mp h2]
  ring

end

end CoreLean.WalkLocal
