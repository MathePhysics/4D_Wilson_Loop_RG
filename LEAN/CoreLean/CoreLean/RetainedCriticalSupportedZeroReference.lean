module

public import CoreLean.RetainedCriticalSupportedZeroSlice
public import CoreLean.RetainedCriticalSupportedReferenceConsequences

@[expose] public section

/-! The strict zero slice at the actual supported reference packet. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge
  WalkLocal PairConcrete BlockFormDirichlet SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "v[" A "]" => landauValueNorm (fun _ => 1) (-1) A

/-- The exact zero-data slice follows from the actual fixed-point maps of
the continued reference, independently of a nonlinear reconstruction. -/
theorem retained_supported_zero_slice_of_reference_packet (hG : G.LieInput) (hGc : IsClosed G.mats)
    (Ω : Set Torus) (U : Cfg) (p : Forms)
    (hU : LatticeKappa.IsGField G U) (hUc : ∀ μ x, U μ x ∈ G.complexified)
    (hAlg : RetainedCriticalSupportedOperatorAlgebra hG Ω U)
    (hWide : S.IsWide Ω) (hCollar : SupportCollar S (S.ef ⁻¹' Ω))
    (hm : 2 ≤ S.mM) (hRM : 2*S.L ≤ S.R*S.L^S.mM)
    (hp : ∀ μ x, x ∈ nearD S (S.ef ⁻¹' Ω) → current (aC S) hG U μ x = p μ x)
    {α δ Bg θ Bd κRef γb CT β CQ c₄ κ κ' a₃' a₄ C₄ C₆ r₃ C₂ C₃ C_Q C_Q' t : ℝ}
    (hBd : 1 ≤ Bd) (ha₄ : 0 < a₄) (hθ : 0 < θ) (hθδ : θ ≤ δ/16) (hδ : 0 ≤ δ)
    (hc₄ : 0 < c₄) (hκ : 0 < κ) (hκ' : 0 < κ') (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hκeq : κ = (C₂+1)*(S.L : ℝ)^2)
    (hκ'eq : κ' = (C₃+1)*(S.L : ℝ)*retainedAverageWeightLoss S δ)
    (hRem : RetainedConstraintRemainderAt Ω U δ c₄ r₃ C₂ C₃ C_Q C_Q')
    (hOp : RetainedDivergenceOperatorsAt hG Ω U 0 0 0 p δ Bg θ Bd κRef γb CT 0 β ((S.L : ℝ)^3*α) CQ)
    (hF : RetainedDivergenceFixedPointsAt hG Ω U 0 0 0 p
      β ((S.L : ℝ)^3*α) Bd (θ/2) c₄ κ κ' a₃' a₄ C₄ C₆)
    (hCurrent : (S.L : ℝ)^3*α ≤ a₄/C₆)
    (hQreal : ∀ A : Forms, (∀ μ x, A μ x ∈ G.lie) → ∀ c, Qseq S (fun _ => True) logM U A c ∈ G.lie)
    (hQcomplex : ∀ A : Forms, piF1 hG (S.ef ⁻¹' Ω) A = A →
      ∀ c : retainedLayerBonds S Ω, Qseq S (fun _ => True) logM U A c.val ∈ G.lieC)
    (ht : 0 < t)
    (hCreal : ∀ A : Forms, (∀ μ x, A μ x ∈ G.lie) → v[A] < t →
      ∀ c, retainedConstraintRemainder Ω U A c ∈ G.lie)
    (hr : 2*a₄ < retainedLinearisingRadius S.L c₄ κ κ' Bd)
    (hCritical : SupportedCriticalField S hG (S.ef ⁻¹' Ω) (restrictSupport S (S.ef ⁻¹' Ω) U)) :
    RetainedSupportedZeroSliceAt hG Ω U a₄ (t/2) := by
  let r := retainedLinearisingRadius S.L c₄ κ κ' Bd
  have hrpos : 0 < r := (mul_pos (by norm_num : (0 : ℝ) < 2) ha₄).trans hr
  have hWF := (retained_landau_wide_domain_conditions Ω hWide).1
  have hRMℝ : 2*(S.L : ℝ) ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  obtain ⟨D,F₀,F₁,hLin,hPair,hFixed,_,_⟩ :=
    retained_critical_supported_fixed_reference hG Ω U p hWF hm hRMℝ hp hCurrent hF
  obtain ⟨hHBound,_⟩ := retained_critical_supported_lift_bounds hG Ω U p hWF hm hRMℝ hp hθ.le hBd hOp
  obtain ⟨hFunc,hPot,hPotPi⟩ := retained_critical_functional_and_potentials_on_domain hG Ω U D hδ hc₄ hC₃
    hκ.le hrpos hAlg.units hUc hRem hLin hPair hAlg.currentClauses
  have hθδ' : θ / 2 ≤ δ / 8 := by linarith only [hθδ, hδ]
  have hD (A : Forms) (hA : ∀ i x, A i x ∈ G.lie) (hv : v[A] < r) : ∀ c, D A c ∈ G.lie :=
    (retained_critical_reference_transform_real_on_domain hG hGc Ω U D hBd (half_pos hθ) hθδ'
      hc₄ hC₂ hC₃ hκeq hκ'eq hRem hCreal ht hLin hPair hHBound hAlg.liftPiReal A hA hv).1
  have hZero := retained_critical_supported_reference_zero hG Ω U hAlg D F₀ hWide hCollar hRM hrpos.le ha₄.le
    hLin hPot hQreal hQcomplex (fun A hA => (hFixed A hA).1) hCritical
  exact retained_supported_zero_slice_of_reference hG hGc Ω U D F₁ hU hAlg ha₄ hr (half_pos ht) hWF hRM
    hLin hFunc hPotPi hD hQcomplex hQreal (fun A hA => (hFixed A hA).2) hZero.1
    (fun A _ hA hAt => hCreal A hA (hAt.trans_lt (half_lt_self ht)))

end

end CoreLean.RetainedVariational