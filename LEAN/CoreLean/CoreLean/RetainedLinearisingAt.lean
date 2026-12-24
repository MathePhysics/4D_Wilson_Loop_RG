module

public import CoreLean.RetainedLinearisingStatement
public import CoreLean.RetainedLinearisingOperators
public import CoreLean.RetainedLinearisingLieFixedPoint

@[expose] public section

/-! The linearising conclusions at the actual supported first Landau lift. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete SmallFieldBlocks SFBounds BlockFormDirichlet
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "V[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "logUnit" => (fun U : Matˣ => LogM (U : Mat))

private theorem retainedLinearising_decay_le (y z : Bp S) {θ δ : ℝ} (hδ : δ ≤ θ) :
    Real.exp (-(θ * dB S y z)) ≤ Real.exp (-(δ * dB S y z)) :=
  Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hδ (S.dF_nonneg _ _)))

/-- Use the ambient contraction and restrict its physical solution to the
complex Lie space before applying the actual layer right inverse. -/
theorem retainedLinearisingAt_of_Hpi (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (X J : Forms)
    {B θ δ δ₂ c₄ η C₂ C₃ C_Q C_K : ℝ} (hB : 1 ≤ B) (hθ : 0 < θ) (hθδ : θ ≤ δ / 8)
    (hδ₂ : δ₂ ≤ θ) (hc₄ : 0 < c₄) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) :
    let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
    let H := retainedLinearisingHpi hG ΩD V J
    ∀ (hH : RetainedLinearisingHBound ΩD V H B θ)
      (hR : RetainedConstraintRemainderAt ΩD V δ c₄ η C₂ C₃ C_Q C_K),
    (∀ A : Forms, (∀ i x, A i x ∈ G.lieC) → (S.L : ℝ) * V[A] ≤ c₄ →
      ∀ c, retainedConstraintRemainder ΩD V A c ∈ G.lieC) →
    (∀ ν : Rows[ΩD], (∀ c, ν c ∈ G.lieC) → retainedLinearisingAverage ΩD V (H ν) = ν) →
    let P := retainedLinearisingData ΩD H (zero_le_one.trans hB) hθ.le hθδ hc₄ hC₂ hC₃ hH hR
    let C₅ := (1 + P.κ') * (1 + B) * (2 * P.κ + 18 * P.κ' + 72 * S.L / c₄)
    RetainedLinearisingAt hG ΩD U X J P.a₃ δ₂ C₅ (retainedLinearisingFixedPoint ΩD P) := by
  intro V H hH hR hRLie hQH P C₅
  let D := retainedLinearisingFixedPoint ΩD P
  let T := fun A : Forms => A - H (D A)
  let C := retainedConstraintRemainder ΩD V
  have hHLie (ν : Rows[ΩD]) (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : H ν i x ∈ G.lieC :=
    retainedLinearisingHpi_mem hG ΩD V J ν i x
  have hPair : RetainedLinearisingPairAt ΩD V H B θ c₄ P.κ P.κ' D :=
    retainedLinearisingPairAt_fixedPoint ΩD H hB hθ hθδ hc₄ hC₂ hC₃ hH hR
  have hD (A : Forms) (hA : ∀ i x, A i x ∈ G.lieC) (hn : V[A] ≤ P.a₃) :
      ∀ c, D A c ∈ G.lieC :=
    retainedLinearisingFixedPoint_mem_lie hG ΩD H P.B_nonneg hθ.le hθδ hc₄ hC₂ hC₃ hH hR hHLie hRLie A hA hn
  have hSol (A : Forms) (hA : V[A] ≤ P.a₃) : D A = C (T A) := (hPair.solves A hA).2
  have hK₀ : 0 ≤ 18 * P.κ' + 72 * (S.L : ℝ) / c₄ := by positivity [P.κ'_nonneg]
  have hC₅' : 2 * P.κ ≤ C₅ := by
    have hu : 1 ≤ (1 + P.κ') * (1 + B) := by
      calc
        (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ _ := mul_le_mul (le_add_of_nonneg_right P.κ'_nonneg) (le_add_of_nonneg_right P.B_nonneg)
          zero_le_one (add_nonneg zero_le_one P.κ'_nonneg)
    have h₀ : 0 ≤ 2 * P.κ + 18 * P.κ' + 72 * S.L / c₄ := by positivity [P.κ_nonneg, P.κ'_nonneg]
    refine (show 2 * P.κ ≤ 2 * P.κ + 18 * P.κ' + 72 * S.L / c₄ from ?_).trans (le_mul_of_one_le_left h₀ hu)
    linarith only [hK₀]
  have hC₅₀ : 0 ≤ C₅ := (mul_nonneg (by norm_num) P.κ_nonneg).trans hC₅'
  unfold RetainedLinearisingAt
  change (∀ A : Forms, (∀ i x, A i x ∈ G.lieC) → V[A] ≤ P.a₃ → _) ∧ _
  refine ⟨?_, hPair.analytic, ?_, ?_, ?_, ?_⟩
  · intro A hA hn
    have hBound := (hPair.value_bound A hn).trans (mul_le_mul_of_nonneg_right hC₅' (sq_nonneg _))
    have hT (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : T A i x ∈ G.lieC :=
      (GaugeGroup.lieCSubmodule hG).sub_mem (hA i x) (hHLie (D A) i x)
    exact ⟨hPair.fixed A hn, (hPair.solves A hn).1, hSol A hn, hD A hA hn, hT, hBound, hPair.zero_layer A hn⟩
  · intro A hA hn
    refine ⟨?_, (hPair.transform_bound A hn).1⟩
    let Q := retainedLinearisingAverage ΩD V
    have hId : Q (T A) + D A = Q A := by
      change Q (A - H (D A)) + D A = Q A
      rw [map_sub, show Q (H (D A)) = D A from hQH (D A) (hD A hA hn), sub_add_cancel]
    have hEq : retainedLinearisingConstraint ΩD V (T A) = Q A :=
      (congrArg (fun ν : Rows[ΩD] => Q (T A) + ν) (hSol A hn).symm).trans hId
    simpa only [Q,T,V,H,D,P,retainedLinearisingHpi] using hEq
  · intro A hA A' hA' heq
    exact hPair.injective hA.2 hA'.2 heq
  · intro A hA hn
    obtain ⟨A', hA', hPre, hV', hStar⟩ := hPair.preimage A hn
    have hPre' : T A' = A := hPre
    have hr : D A' = C A := (hSol A' hA').trans (congrArg C hPre')
    have hEq : A' = A + H (C A) := by
      change A' - H (D A') = A at hPre'
      rw [hr] at hPre'
      exact eq_add_of_sub_eq hPre'
    have hA'Lie (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : A' i x ∈ G.lieC := by
      rw [hEq]
      exact (GaugeGroup.lieCSubmodule hG).add_mem (hA i x) (hHLie (C A) i x)
    exact ⟨A', hA'Lie, hA', hPre, hV', hStar⟩
  · intro A hA hn y Z hZ hSupport c
    have h := hPair.local_derivative A hn y Z hSupport c
    have hExp := retainedLinearising_decay_le (layerInitialCenter c.val) y hδ₂
    have hs : 0 ≤ vectorBlockSpacing S y.val := (vectorBlockSpacing_pos S y.val).le
    have hz : 0 ≤ ‖Z‖ := norm_nonneg _
    have hl : 0 ≤ V[A] := retainedLinearisingValue_nonneg (fun _ => 1) (fun _ => zero_le_one) A
    have hRate := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hExp hs) hz
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_left hRate (mul_nonneg hC₅₀ hl)),
      h.2.trans (mul_le_mul_of_nonneg_left hRate (mul_nonneg hC₅₀ (sq_nonneg _)))⟩

end

end CoreLean.WalkLocal
