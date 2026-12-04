import CoreLean.RetainedLandauOperatorsLocal
import CoreLean.RetainedLandauOperatorsWeightedPair

/-! The transposed-current bound feeds the local quadratic estimate. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  BlockFormDirichlet SmallFieldBlocks SFBounds MultiscaleAverages
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
set_option quotPrecheck false in
local notation "block[" S "," p "]" =>
  Blk (SeqDom.toDomSeq S) ((SeqDom.toDomSeq S).sc (p : Bp S).1) p.1
local notation "spacing[" S "," p "]" => (a0 S * aB S p)
local notation "RM[" S "]" => ((SeqDom.R S * SeqDom.L S ^ SeqDom.mM S : ℕ) : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2300000 in
-- The weight of the current is evaluated at rate zero.
/-- The common weighted pair data bound the transposed first-order current. -/
theorem retained_landau_transpose_current_bound_of_pair {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)} {J : Forms[S]}
    {ρ θ B C BH CQ γ : ℝ} (hPair : RetainedLandauWeightedPairData hG ΩD V J ρ θ B C BH CQ)
    (hρ : 0 ≤ ρ) (hθ : 0 < θ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hγ : 0 ≤ γ)
    (hRM : 18 * (S.L : ℝ) ≤ RM[S]) (hSum : S.toContSeq.r1 1 (θ / 2) ≤ RM[S])
    (hRow : ∀ (A : Forms[S]) (q : ℕ × Site (SequenceAverages.N0 S) × Fin 4), q ∈ QB S →
      ‖Qat S V A q‖ ≤ 2 * (((S.L : ℝ)^q.1)^4)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖)
    (hJw : ∀ i x, vectorBlockSpacing S x^3 * ‖J i x‖ ≤ γ) :
    let c₁ := 8 * Real.exp ((θ / 2) * (S.L + 2)) * S.toContSeq.c1 1 (θ / 2)
    let H := C * c₁ * (Real.sqrt N * (8 * 2 * averagingWeightLoss S 0 * B))
    ∀ b, b.ac ^ 3 * ‖dirichletHpiTransposeCurrent hG ΩD V J b‖ ≤ H * γ := by
  intro c₁ H b
  let p₀ : Bp S := ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩
  let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), V, J, 1, S.ef ⁻¹' ΩD⟩
  let Fπ := dirichletGpi S hG d
  have hWeightJ (i : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      fineAveragingWeight S 0 3 p₀ x * ‖J i x‖ ≤ γ := by
    simpa only [fineAveragingWeight, zero_mul, Real.exp_zero, one_mul, Real.rpow_ofNat] using hJw i x
  have hGJ : dirichletWeightedFieldNorm V 0 p₀ (Fπ J) ≤ B * γ :=
    (hPair.fineWeighted 0 le_rfl hρ p₀ J γ hγ hWeightJ).1
  have hVal (i : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      fineAveragingWeight S 0 1 p₀ x * ‖Fπ J i x‖ ≤ B * γ := by
    let p : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    have hx : x ∈ block[S,p] := mem_blk_bc S x
    rw [fineAveragingWeight_eq_of_mem_block hx 0 1 p₀, Real.rpow_one]
    exact ((dirichletWeightedFieldNorm_le_iff V 0 p₀ (Fπ J)).mp hGJ).1 p i x hx
  have h := dirichletHpiTransposeCurrent_le hG ΩD V J p₀ hθ hC hB
    (by norm_num : (0 : ℝ) ≤ 2) hγ hRM hSum hRow hPair.units.1 hPair.units.2.1 hPair.firstUnit
    hPair.firstLayer.1 hPair.firstLayer.2 hVal b
  exact h.trans_eq (by dsimp only [H, c₁]; ring)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
/-- The `5L` local quadratic estimate at an actual wide pair with the
weight bounds from the common Landau inverse theorem. -/
theorem retained_landau_quadratic_local_of_weighted_wide (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L)
    {ρ θ B C BH CQ cθ : ℝ} (hρ : 0 ≤ ρ) (hθ : 0 < θ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hcθ : 0 ≤ cθ) :
    ∃ a K : ℝ, 0 < a ∧ 0 ≤ K ∧ ∀ S : SeqDom, S.L = L → 21 * S.L ≤ S.R →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      S.toContSeq.c1 1 (θ / 2) = cθ →
      18 * (S.L : ℝ) ≤ RM[S] → S.toContSeq.r1 1 (θ / 2) ≤ RM[S] →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))}, WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ → LatticeKappa.IsGField G U →
        S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      ∀ (X J : Forms[S]) (α₁ γ : ℝ), 0 ≤ α₁ → 0 ≤ γ →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ →
        (∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X i x ∈ G.lieC) →
        (S.L : ℝ)^S.mM * α₀ + α₁ ≤ a →
        (∀ i x, vectorBlockSpacing S x^3 * ‖J i x‖ ≤ γ) →
        let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
        RetainedLandauWeightedPairData hG ΩD V J ρ θ B C BH CQ →
        (∀ (A : Forms[S]) (q : ℕ × Site (SequenceAverages.N0 S) × Fin 4), q ∈ QB S →
          ‖Qat S V A q‖ ≤ 2 * (((S.L : ℝ)^q.1)^4)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖) →
        ∀ (y : Bp S) (i : Fin 4) (x : Site (SequenceAverages.N0 S)), x ∈ block[S,y] →
        ∀ (A : Forms[S]) (M : ℝ), 0 ≤ M →
          (∀ (p : Bp S) j z, dB S y p ≤ 5 * S.L → z ∈ block[S,p] → ‖A j z‖ ≤ M) →
          ‖dirichletDelta2 hG ΩD V J A i x‖ ≤ K * γ * spacing[S,y]⁻¹ ^ 2 * M := by
  obtain ⟨a, K₀, ha, hK₀, hLocal⟩ := retained_landau_quadratic_vertex_of_wide_regular G hGc hG hconn L hL
  let c₁ := 8 * Real.exp ((θ / 2) * (L + 2)) * cθ
  let H := C * c₁ * (Real.sqrt N * (8 * 2 * (L : ℝ)^3 * B))
  have hH : 0 ≤ H := by dsimp only [H, c₁]; positivity
  refine ⟨a, K₀ * H, ha, mul_nonneg hK₀ hH, ?_⟩
  intro S hSL hR hn hcEq hRM hSum ΩD hWide U α₀ hα₀ hU hReg X J α₁ γ hα₁ hγ
    hX hXc hSize hJw V hPair hRow y i x hx A M hM hA
  have hTransposed := retained_landau_transpose_current_bound_of_pair
    hG hPair hρ hθ hB hC hγ hRM hSum hRow hJw
  have hCurrent (b : LBond S) : b.ac ^ 3 * ‖dirichletHpiTransposeCurrent hG ΩD V J b‖ ≤ H * γ := by
    simpa only [H, c₁, hcEq, averagingWeightLoss, hSL, zero_mul, Real.exp_zero, mul_one] using hTransposed b
  have h := hLocal S hSL hR hn hWide U α₀ hα₀ hU hReg X α₁ hα₁ hX hXc hSize J
    hPair.units.1 hPair.units.2.1 hPair.firstUnit hPair.firstLayer.1 (H * γ) (mul_nonneg hH hγ)
    hCurrent y i x hx A M hM hA
  exact h.trans_eq (by ring)

end

end CoreLean.WalkLocal
