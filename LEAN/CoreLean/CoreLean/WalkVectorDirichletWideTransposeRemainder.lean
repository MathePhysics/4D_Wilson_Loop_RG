import CoreLean.WalkVectorDirichletWideTranspose
import CoreLean.WalkVectorDirichletTransposeSum

/-! The transposed remainder norm and its uniform weighted profile. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SFBounds SequenceOperators
  CompressedInverse BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 4500 in
set_option maxHeartbeats 3200000 in
/-- The actual transposed remainder has an inverse-large-block profile
and is contractive in the supremum norm, under wide-field regularity. -/
theorem retained_vector_walk_transposed_remainder
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ e₀ m_w : ℕ, 2 ≤ m₀ ∧ 3 ≤ m_w ∧
      ∃ a_w τ B c : ℝ, 0 < a_w ∧ 0 < τ ∧ 0 ≤ B ∧ 0 ≤ c ∧
      ∀ S : SeqDom, S.L = L →
        ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
          {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
          10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → m_w ≤ S.mM →
          21 * L ≤ S.L ^ (e - m') →
          (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
          21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
          ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
          ∀ (U₀ : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
            LatticeKappa.IsGField G U₀ →
            (S.toDomSeq).RegWide G S.mM U₀ α₀ (dirichletRegularSites S ΩD) →
            ∀ (A : Form1 N (SequenceAverages.N0 S)),
              (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
              ∀ α₁ : ℝ, 0 ≤ α₁ →
              RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U₀ A α₁ →
              ∀ U : Config N (SequenceAverages.N0 S),
              (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = expU (Complex.I • A μ x) * U₀ μ x) →
              (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a_w →
              ∃ V : Config N (SequenceAverages.N0 S),
                V = (fun μ x => expU (Complex.I • truncD S (S.ef ⁻¹' ΩD) A μ x) * U₀ μ x) ∧
                (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = V μ x) ∧
                (∀ μ x, V μ x ∈ G.complexified) ∧
                let D := S.ef ⁻¹' ΩD
                let Forms := Form1 N (SequenceAverages.N0 S)
                let Op := Module.End ℂ Forms
                let P : Op := piF1 hG D
                let Vt := vectorDirichletFactorT hG hM hR hme heM hD V
                let Rt : Op := ∑ q, P * Vt q * P
                let b := B / (S.L : ℝ) ^ S.mM
                (b * (S.L : ℝ) * c ≤ 1 / 2) ∧
                ‖LinearMap.toContinuousLinearMap Rt‖ ≤ 1 / 2 ∧
                (∀ y : Bp S, ∑ z : Bp S, Real.exp (-(τ / 2 * dB S y z)) ≤ c) ∧
                (∀ (p : Bp S) (J : Forms) (m : ℝ), (∀ i x, ‖J i x‖ ≤ m) →
                  (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
                  ∀ i x, ‖Rt J i x‖ ≤ b * Real.exp (-(τ * S.dF (bc S.toDomSeq x) p.1)) * m) := by
  obtain ⟨m₀, e₀, mwF, hm₀, hmwF, aw, τ, Bf, haw, hτ, hBf, hFactor⟩ :=
    retained_vector_walk_transposed_factor G hGc hG hconn L hL
  have hτ₂ : 0 < τ / 2 := by positivity
  obtain ⟨R₀, c, _, hc, hSum⟩ := exists_vector_mixed_summation_threshold L hL hτ hτ₂
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  obtain ⟨mSum, hmSum⟩ := pow_unbounded_of_one_lt R₀ hL'
  let B := 48 * (Real.sqrt N * Bf)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  obtain ⟨mHalf, hmHalf⟩ := pow_unbounded_of_one_lt (2 * B * (L : ℝ) * c) hL'
  let mw := max mwF (max mSum mHalf)
  refine ⟨m₀, e₀, mw, hm₀, hmwF.trans (le_max_left _ _), aw, τ, B, c, haw, hτ, hB, hc, ?_⟩
  intro S hSL hM hR e m' hme heM hTor he hm' he₀ hmw hRe hn hRM ΩD hD hW
    U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hSmall
  have hwF : mwF ≤ S.mM := (le_max_left _ _).trans hmw
  have hw : max mSum mHalf ≤ S.mM := (le_max_right _ _).trans hmw
  obtain ⟨V, hV, hAgree, hGroup, hF⟩ :=
    hFactor S hSL hM hR hme heM hTor he hm' he₀ hwF hRe hn hRM hD hW U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hSmall
  let M := (S.L : ℝ) ^ S.mM
  have hMpos : 0 < M := pow_pos (by exact_mod_cast S.Lpos) _
  have hPow (n : ℕ) (hn : n ≤ S.mM) : (L : ℝ) ^ n ≤ M := by
    dsimp only [M]
    rw [hSL]
    exact pow_le_pow_right₀ hL'.le hn
  have hSize : R₀ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow]
    exact hmSum.le.trans ((hPow _ ((le_max_left _ _).trans hw)).trans
      (le_mul_of_one_le_left hMpos.le (by exact_mod_cast S.one_le_R)))
  have hHalf : (B / M) * (S.L : ℝ) * c ≤ 1 / 2 := by
    have hh := hmHalf.le.trans (hPow _ ((le_max_right _ _).trans hw))
    calc
      _ = (B * (L : ℝ) * c) / M := by rw [hSL]; ring
      _ ≤ _ := (div_le_iff₀ hMpos).2 (by linarith only [hh])
  have hSumS := (hSum S hSL hSize).2
  have hMain := vector_dirichlet_transposed_remainder_of_factors hG hM hR hme heM hD V
    (hmwF.trans hwF) (div_nonneg hBf hMpos.le) hc
    (hSumS τ (by linarith only [hτ])) hF
  have hEq : 48 * (Real.sqrt N * (Bf / M)) = B / M := by dsimp only [B]; ring
  rw [hEq] at hMain
  have hLc : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hCmp : (B / M) * c ≤ (B / M) * (S.L : ℝ) * c :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (div_nonneg hB hMpos.le) hLc) hc
  exact ⟨V, hV, hAgree, hGroup, hHalf, hMain.2.trans (hCmp.trans hHalf), hSumS _ le_rfl, hMain.1⟩

end CoreLean.WalkLocal
