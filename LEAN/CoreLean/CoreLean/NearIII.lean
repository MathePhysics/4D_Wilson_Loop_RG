module

public import CoreLean.NearStep7b
public import CoreLean.NearStep8
public import CoreLean.NearP1
public import CoreLean.NearIIIArith

@[expose] public section

/-! # `prop:near-pairs`, the condition (iii): steps 6, 7 and 8 combined

* `nearB_zero_eq_nearBj`: `B(0) = B_j`, the data of `e^{ia₀𝔥}` on `𝖲_j` (`A(0) = 𝔥` for `a₀‖𝔥‖ < 1/4`, `nearA_zero`).
* `near_sum_sup`: `Σ_c e^{−(δ/2)d_j(y, c)}‖Δ(c)‖ ⩽ 8c₁(½, δ/2)‖Δ‖_∞` (`near_far_sum` with every bond near).
* `near_iii_bounds`: for `B'' = B₂` and the data `B₀` of `𝖲_j`, with `P₁` bounding the plaquettes (in the units
  `(a₀/a_j)²`) and `a_j³` times the current of `e^{ia₀𝓗(B₀)}` on `□^{∼2}`, the plaquettes and the current of
  `e^{ia₀𝓗(B'')}` on `□^{∼2}` are bounded by `P₁ + C_E(S₀² + 8c₁‖B'' − τB₀‖_∞)`: the interpolation in `τ` (step 7,
  `near_step7`), the moved field (step 8, `near_step8`, with the pointwise bounds of `near_pointwise`), and
  `iii_plaq_arith`, `iii_current_arith`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  RetainedInteriorParentChain RetainedChainTransport RetainedAxialRepresentative RetainedAdmissiblePair StepCubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- **`B(0) = B_j`**: the data on `𝖲_j` of `e^{ia₀A(0)}` and of `e^{ia₀𝔥}` agree, `A(0) = 𝔥` at the bonds of `□₀` for
`a₀‖𝔥‖ < 1/4` (`nearA_zero`). -/
theorem nearB_zero_eq_nearBj {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ} {hn : n + 1 ≤ S.k}
    {k : Fin 4 → Fin (stepQ S n)} (c₀ : CubeChart Q n hn k) (j : ℕ) (hj : j ≤ S.k)
    (Bc : LBond (cubeT S Q n hn k) → Mat)
    (hsmall : ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ → a0 S * ‖c₀.hB Bc μ x‖ < 1 / 4) :
    nearB Q n k j hj (c₀.hB Bc) 0 = nearBj c₀ j hj Bc := by
  unfold nearB nearBj
  congr 1
  rw [← restrict_move_eq_nearZr]
  funext b
  show expU (Complex.I • (aC S • nearA (c₀.hB Bc) 0 b.val.1 b.val.2)) * 1 =
    expU (Complex.I • (aC S • c₀.hB Bc b.val.1 b.val.2)) * 1
  rw [nearA_zero S _ _ _ (hsmall _ _ b.2)]

/-- **`Σ_c e^{−(δ/2)d_j(y, c)}‖Δ(c)‖ ⩽ 8c₁(½, δ/2)‖Δ‖_∞`** on `𝖲_j` (`near_far_sum`, every bond near). -/
theorem near_sum_sup {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S) (hR₂2 : 2 ≤ Q.P.R₂)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) {n : ℕ} (hn : n + 1 ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hj : j ≤ S.k) (Δ : LBond (nearT S Q n k j hj) → Mat)
    (y : Bp (nearT S Q n k j hj)) :
    ∑ cb, Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
        (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖Δ cb‖ ≤
      8 * ((nearT S Q n k j hj).toContSeq).c1 (1 / 2) (Q.P.δ / 2) * ‖Δ‖ := by
  obtain ⟨-, hRMT, -⟩ := near_seq_facts S Q hR₂2 hM hϱ hn k hj
  have hRM' : (nearT S Q n k j hj).L ≤ (nearT S Q n k j hj).R * (nearT S Q n k j hj).L ^ (nearT S Q n k j hj).mM := by
    have := hRMT; omega
  have hSum := near_r1_le Q n k hj (near_star_le Q)
  have h := near_far_sum (nearT S Q n k j hj) Q.P.δ_pos hRM' hSum y (fun _ => True) (fun cb => ‖Δ cb‖)
    (A := ‖Δ‖) (B := 0) (D := 0) (norm_nonneg _) le_rfl (fun cb _ => norm_le_pi_norm Δ cb)
    (fun cb hc => absurd trivial hc)
  rw [zero_mul, add_zero] at h
  exact h

open Classical in
/-- **The plaquettes and the current of `e^{ia₀𝓗(B'')}` on `□^{∼2}`** (see the module documentation). -/
theorem near_iii_bounds {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hR₁₂ : 22 + 5 * Q.P.R₁ ≤ Q.P.R₂) (hR₂2 : 2 ≤ Q.P.R₂)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} {hj : j ≤ S.k}
    (hjn : j ≤ n) (c : NearChart S Q n k j hj) (B₀ B₂ : LBond (nearT S Q n k j hj) → Mat)
    (h0l : ∀ d, B₀ d ∈ G.lieC) (h2l : ∀ d, B₂ d ∈ G.lieC) (h0n : ‖B₀‖ ≤ Q.P.C_d * cubeEps S Q / 2)
    (h2n : ‖B₂‖ ≤ Q.P.C_d * cubeEps S Q) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) {S0 P₁ : ℝ} (hS0 : 0 ≤ S0)
    (hS1 : S0 ≤ 1)
    (hSD1 : 8 * ((nearT S Q n k j hj).toContSeq).c1 (1 / 2) (Q.P.δ / 2) * ‖B₂ - (τ : ℂ) • B₀‖ ≤ 1)
    (hX : Q.P.B₆ * S0 + 2 * Q.P.B₆ / (Q.P.C_d * cubeEps S Q) * S0 ^ 2 +
      Q.P.B₆ * (8 * ((nearT S Q n k j hj).toContSeq).c1 (1 / 2) (Q.P.δ / 2) * ‖B₂ - (τ : ℂ) • B₀‖) ≤
        1 / (48 * Real.sqrt N))
    (hSig0 : ∀ y : Bp (nearT S Q n k j hj), S.ef y.val ∈ cube3 S n k →
      ∑ cb, Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
        (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖B₀ cb‖ ≤ S0)
    (hP1 : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S (cube2 S n k)) μ ν x →
      hs ((plaq (nearE (S := S) c B₀) μ ν x : Mat) - 1) ≤ P₁ * (a0 S / sp S.L S.k j) ^ 2)
    (hJ1 : ∀ μ x, SupportCont.Six (PlaqIn (fineSet S (cube2 S n k))) μ x →
      sp S.L S.k j ^ 3 * ‖current (aC S) hG (nearE (S := S) c B₀) μ x‖ ≤ P₁) :
    (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S (cube2 S n k)) μ ν x →
      hs ((plaq (nearE (S := S) c B₂) μ ν x : Mat) - 1) ≤
        (P₁ + 10000 * N * (1 + Q.P.B₆ + 2 * Q.P.B₆ / (Q.P.C_d * cubeEps S Q)) ^ 2 *
          (S0 ^ 2 + 8 * ((nearT S Q n k j hj).toContSeq).c1 (1 / 2) (Q.P.δ / 2) * ‖B₂ - (τ : ℂ) • B₀‖)) *
          (a0 S / sp S.L S.k j) ^ 2) ∧
    (∀ μ x, SupportCont.Six (PlaqIn (fineSet S (cube2 S n k))) μ x →
      sp S.L S.k j ^ 3 * ‖current (aC S) hG (nearE (S := S) c B₂) μ x‖ ≤
        P₁ + 10000 * N * (1 + Q.P.B₆ + 2 * Q.P.B₆ / (Q.P.C_d * cubeEps S Q)) ^ 2 *
          (S0 ^ 2 + 8 * ((nearT S Q n k j hj).toContSeq).c1 (1 / 2) (Q.P.δ / 2) * ‖B₂ - (τ : ℂ) • B₀‖)) := by
  classical
  have hB₆ := Q.P.B₆_nonneg
  have hCdε : 0 < Q.P.C_d * cubeEps S Q :=
    mul_pos (zero_lt_one.trans_le Q.P.one_le_C_d) (div_pos Q.P.aV1'_pos Q.P.C_d'_pos)
  have ha := a0_pos S
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have ha0j : a0 S ≤ sp S.L S.k j := by
    have e : a0 S = sp S.L S.k 0 := by
      show eta S.L S.k = (S.L : ℝ) ^ 0 * eta S.L S.k
      rw [pow_zero, one_mul]
    rw [e]; exact sp_mono (S := S) (Nat.zero_le j)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hsqN : 1 ≤ Real.sqrt N := by rw [Real.one_le_sqrt]; exact hN1
  have h48 : 1 / (48 * Real.sqrt N) ≤ 1 / 48 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith only [hsqN]
  -- `Q = B₆/(C_dε − ‖B₀‖) ⩽ 2B₆/(C_dε)`
  set Qv := Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B₀‖) with hQv
  set Qm := 2 * Q.P.B₆ / (Q.P.C_d * cubeEps S Q) with hQm
  have hR' : Q.P.C_d * cubeEps S Q / 2 ≤ Q.P.C_d * cubeEps S Q - ‖B₀‖ := by linarith only [h0n]
  have hR'0 : 0 < Q.P.C_d * cubeEps S Q - ‖B₀‖ := lt_of_lt_of_le (by linarith only [hCdε]) hR'
  have hQv0 : 0 ≤ Qv := div_nonneg hB₆ hR'0.le
  have hQvm : Qv ≤ Qm := by
    rw [hQv, hQm, div_le_div_iff₀ hR'0 hCdε]
    nlinarith only [hR', hB₆]
  -- the sum of `B'' − τB₀`
  set SD := 8 * ((nearT S Q n k j hj).toContSeq).c1 (1 / 2) (Q.P.δ / 2) * ‖B₂ - (τ : ℂ) • B₀‖ with hSDd
  have hc1 : 0 ≤ ((nearT S Q n k j hj).toContSeq).c1 (1 / 2) (Q.P.δ / 2) := by
    unfold Summation.ContSeq.c1
    have := Q.P.δ_pos
    positivity
  have hSD0 : 0 ≤ SD := by positivity
  have hSigD : ∀ y : Bp (nearT S Q n k j hj), S.ef y.val ∈ cube3 S n k →
      ∑ cb, Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
        (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖(B₂ - (τ : ℂ) • B₀) cb‖ ≤ SD :=
    fun y _ => near_sum_sup S Q hR₂2 hM hϱ hn k hj (B₂ - (τ : ℂ) • B₀) y
  -- the sizes `X = B₆S₀ + QS₀²` and `X + B₆S_D`
  set X := Q.P.B₆ * S0 + Qv * S0 ^ 2 with hXd
  have hX0 : 0 ≤ X := by positivity
  have hXm : X ≤ Q.P.B₆ * S0 + Qm * S0 ^ 2 := by
    have := mul_le_mul_of_nonneg_right hQvm (sq_nonneg S0)
    linarith only [this]
  have hXY : X + Q.P.B₆ * SD ≤ 1 / (48 * Real.sqrt N) := by linarith only [hXm, hX]
  have hXY0 : 0 ≤ Q.P.B₆ * SD := mul_nonneg hB₆ hSD0
  have hX48 : X ≤ 1 / (48 * Real.sqrt N) := by linarith only [hXY, hXY0]
  have hr1 : a0 S / sp S.L S.k j ≤ 1 := (div_le_one hspj).2 ha0j
  have hsm (Y : ℝ) (hY0 : 0 ≤ Y) (hY : Y ≤ 1 / (48 * Real.sqrt N)) :
      4 * a0 S * Y ≤ sp S.L S.k j ∧ a0 S * (Y / sp S.L S.k j) ≤ 1 / (48 * Real.sqrt N) := by
    refine ⟨?_, ?_⟩
    · have h1 : Y ≤ 1 / 48 := hY.trans h48
      have h2 : 4 * a0 S * Y ≤ 4 * a0 S * (1 / 48) := mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith only [h2, ha0j, ha]
    · have e : a0 S * (Y / sp S.L S.k j) = (a0 S / sp S.L S.k j) * Y := by ring
      rw [e]
      exact (mul_le_of_le_one_left hY0 hr1).trans hY
  -- step 7: the interpolation in `τ`
  have h0n' : ‖B₀‖ < Q.P.C_d * cubeEps S Q := lt_of_le_of_lt h0n (by linarith only [hCdε])
  obtain ⟨h7P, h7J⟩ := near_step7 Q hM hR₁₂ hn k hjn c B₀ h0l h0n' hS0 hSig0 (hsm X hX0 hX48).1
    (hsm X hX0 hX48).2 hτ0 hτ1
  -- the pointwise bounds of `𝓗(τB₀)` on `□^{∼2}`
  have hY : ∀ z, S.ef z ∈ cube2 S n k → sp S.L S.k j * ‖evalX z (nearφ c (nearPi c ((τ : ℂ) • B₀)))‖ ≤ X ∧
      sp S.L S.k j ^ 2 * ‖gradX (aC S) (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) z
        (nearφ c (nearPi c ((τ : ℂ) • B₀)))‖ ≤ X := fun z hz => by
    obtain ⟨l1, l2, -, r1, r2, -⟩ := near_pointwise Q hM hn k hjn c B₀ h0l h0n' hSig0 z z hz
      (by rw [dist_self]; positivity) hτ0 hτ1
    have hτn : ‖(τ : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hτ0]; exact hτ1
    rw [nearPi_smul]
    set ℓ := fderiv ℂ (nearφ c) 0 (nearPi c B₀)
    have e : nearφ c ((τ : ℂ) • nearPi c B₀) = (nearφ c ((τ : ℂ) • nearPi c B₀) - (τ : ℂ) • ℓ) + (τ : ℂ) • ℓ := by
      abel
    rw [e, map_add, map_add, map_smul, map_smul]
    constructor
    · calc sp S.L S.k j * ‖evalX z (nearφ c ((τ : ℂ) • nearPi c B₀) - (τ : ℂ) • ℓ) + (τ : ℂ) • evalX z ℓ‖
          ≤ sp S.L S.k j * ‖evalX z (nearφ c ((τ : ℂ) • nearPi c B₀) - (τ : ℂ) • ℓ)‖ +
              ‖(τ : ℂ)‖ * (sp S.L S.k j * ‖evalX z ℓ‖) := by
            rw [← mul_assoc, mul_comm ‖(τ : ℂ)‖, mul_assoc, ← norm_smul, ← mul_add]
            exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hspj.le
        _ ≤ Qv * S0 ^ 2 + 1 * (Q.P.B₆ * S0) :=
            add_le_add r1 (mul_le_mul hτn l1 (by positivity) zero_le_one)
        _ = X := by rw [hXd]; ring
    · calc sp S.L S.k j ^ 2 * ‖gradX (aC S) (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) z
            (nearφ c ((τ : ℂ) • nearPi c B₀) - (τ : ℂ) • ℓ) +
            (τ : ℂ) • gradX (aC S) (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) z ℓ‖
          ≤ sp S.L S.k j ^ 2 * ‖gradX (aC S) (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) z
              (nearφ c ((τ : ℂ) • nearPi c B₀) - (τ : ℂ) • ℓ)‖ +
              ‖(τ : ℂ)‖ * (sp S.L S.k j ^ 2 *
                ‖gradX (aC S) (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) z ℓ‖) := by
            rw [← mul_assoc, mul_comm ‖(τ : ℂ)‖, mul_assoc, ← norm_smul, ← mul_add]
            exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
        _ ≤ Qv * S0 ^ 2 + 1 * (Q.P.B₆ * S0) :=
            add_le_add r2 (mul_le_mul hτn l2 (by positivity) zero_le_one)
        _ = X := by rw [hXd]; ring
  -- step 8: the moved field
  have h1l : ∀ d, ((τ : ℂ) • B₀) d ∈ G.lieC := fun d => (G.lieCSubmodule hG).smul_mem _ (h0l d)
  have h1n : ‖(τ : ℂ) • B₀‖ ≤ Q.P.C_d * cubeEps S Q := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ0]
    have := mul_le_mul hτ1 h0n (norm_nonneg _) zero_le_one
    linarith only [this, hCdε]
  have hXY' : 0 ≤ X + Q.P.B₆ * SD := add_nonneg hX0 hXY0
  obtain ⟨h8P, h8J⟩ := near_step8 Q hM hR₁₂ hn k hjn c ((τ : ℂ) • B₀) B₂ h1l h2l h1n h2n hX0 hSD0 hY hSigD
    (hsm _ hXY' hXY).1 (hsm _ hXY' hXY).2
  have hXY1 : X + Q.P.B₆ * SD ≤ 1 := hXY.trans (h48.trans (by norm_num))
  have hSD1' : SD ≤ 1 := hSD1
  refine ⟨fun μ ν x hμν hP => ?_, fun μ x hx => ?_⟩
  · exact iii_plaq_arith hB₆ hQv0 hQvm hS0 hS1 hSD0 hSD1' hN1 (hP1 μ ν x hμν hP) (h7P μ ν x hP)
      (h8P μ ν x hP)
  · exact iii_current_arith ha.le ha0j hspj hB₆ hQv0 hQvm hS0 hS1 hSD0 hSD1' hN1 hXY1 (hJ1 μ x hx) (h7J μ x hx)
      (h8J μ x hx)

end RetainedSmallField
end CoreLean

end
