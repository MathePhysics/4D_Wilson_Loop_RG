module

public import CoreLean.WilsonLoop.Core.PlaquetteActionExpansion
public import CoreLean.WilsonLoop.Core.Circulation
public import CoreLean.BlockFormBumpSameScale
public import CoreLean.BlockFormBumpEntries
public import CoreLean.CurrentExpansion

/-!
# Averages and curvatures at a field near the trivial one

A form `A` is averaged with the transports of a field `U`, and its curvature is taken with the covariant differences of `U`. If `U` is near `1`, both are near those at `U = 1`
(Core, the step (4) of the proof of `lem:box-shells-action`).

* `exists_norm_Qseq_sub_oneC_le`: the averages.
* `sq_norm_bondCurvature_le`: the curvature.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex SequenceAverages SequenceOperators SFBounds SFComponents BlockFormDirichlet BlockFormDirichlet.LayerBump RetainedSmallField

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-- **The averages at a field near `1`** (Core, `lem:average-kernels`): there are numbers `δ > 0` and `C`, depending on `L` and `G` only, with the following property. Let the field `U`
be `e^{iX}` with `‖X‖ ≤ ε L^{-j}`, `ε ≤ δ`, on the fine bonds in and between the blocks of a bond `c` of the layer `j`, and let the form `A` be at most `m` on them. Then the
averages of `A` at `c` with the transports of `U` and of the trivial field differ by at most `C ε m`. -/
theorem exists_norm_Qseq_sub_oneC_le {G : GaugeGroup N} (hGc : IsClosed G.mats) {L : ℕ} (hL : 3 ≤ L) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ S : SeqDom, S.L = L → ∀ (c : LBond S) (U : Config N (SequenceAverages.N0 S)) (ε : ℝ), 0 ≤ ε → ε ≤ δ →
      (∀ e ∈ Bq S c.scale (initialFine S c) c.1.2.2, ∃ X : Mat, U e.2 e.1 = expU (Complex.I • X) ∧ ‖X‖ ≤ ε * ((S.L : ℝ) ^ c.scale)⁻¹) →
      ∀ (A : Form1 N (SequenceAverages.N0 S)) (m : ℝ), 0 ≤ m → (∀ e ∈ Bq S c.scale (initialFine S c) c.1.2.2, ‖A e.2 e.1‖ ≤ m) →
      ‖Qseq S (fun _ => True) logM U A c - Qseq S (fun _ => True) logM RelativeAverage.oneC A c‖ ≤ C * ε * m := by
  obtain ⟨δ, C, hδ, hC, h⟩ := Qat_diff_le_of_box_logs_uniform_active G hGc NeZero.one_le L hL
  refine ⟨δ, 8 * C, hδ, by positivity, fun S hSL c U ε h0 hε hU A m hm hA => ?_⟩
  have h1 := h S hSL (fun l hl => RetainedInteriorAveragesStep.level_size S hl) (rowIndex_mem S c) U h0 hε hU A
  have hcard : ((Bq S c.scale (initialFine S c) c.1.2.2).card : ℝ) ≤ 8 * ((S.L : ℝ) ^ c.scale) ^ 4 := by
    exact_mod_cast card_Bq S c.property.1 (initialFine_inLat S c) c.1.2.2
  have hLp : (0 : ℝ) < ((S.L : ℝ) ^ c.scale) ^ 4 := pow_pos (pow_pos (Nat.cast_pos.2 S.Lpos) _) _
  have h2 : ∑ e ∈ Bq S c.scale (initialFine S c) c.1.2.2, ‖A e.2 e.1‖ ≤ 8 * ((S.L : ℝ) ^ c.scale) ^ 4 * m := by
    refine (sum_le_card_nsmul _ _ m hA).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard hm
  rw [qseq_rowIndex, qseq_rowIndex]
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_))
  rw [show C * ε * (((S.L : ℝ) ^ c.scale) ^ 4)⁻¹ * (8 * ((S.L : ℝ) ^ c.scale) ^ 4 * m) = 8 * C * ε * m * ((((S.L : ℝ) ^ c.scale) ^ 4)⁻¹ * ((S.L : ℝ) ^ c.scale) ^ 4) by ring,
    inv_mul_cancel₀ hLp.ne', mul_one]

/-- **The curvature at a field near `1`**: if a form `A` satisfies `a‖A‖ ≤ ρ` at the bonds of a plaquette and the field `U` with values in `G` is within `τ` of `1` at its two first
bonds, then the square of the curvature of `ηA` is at most `2N(η²|D_U A|)² + 32(τηρ/a)²`. -/
theorem sq_norm_bondCurvature_le {G : GaugeGroup N} {n : ℕ} {U : Config N n} (hU : ∀ μ x, U μ x ∈ G.carrier) {A : Form1 N n} {η a ρ : ℝ} (hη : 0 < η) (ha : 0 < a) {μ ν : Fin 4}
    {x : Site n} (hA : IsPlaquetteFormBound U A η a ρ μ ν x) {τ : ℝ} (hμ : ‖(U μ x : Mat) - 1‖ ≤ τ) (hν : ‖(U ν x : Mat) - 1‖ ≤ τ) :
    ‖bondCurvature (fun b : Fin 4 × Site n => (η : ℂ) • A b.1 b.2) μ ν x‖ ^ 2 ≤ 2 * (N * (η ^ 2 * hs (D1 (η : ℂ) U A μ ν x)) ^ 2) + 32 * (τ * η * ρ / a) ^ 2 := by
  have hηc : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  have hτ : 0 ≤ τ := (norm_nonneg _).trans hμ
  have key : bondCurvature (fun b : Fin 4 × Site n => (η : ℂ) • A b.1 b.2) μ ν x =
      (η : ℂ) ^ 2 • D1 (η : ℂ) U A μ ν x - ((η : ℂ) • (Ad (U μ x) (A ν (x + unit n μ)) - A ν (x + unit n μ)) - (η : ℂ) • (Ad (U ν x) (A μ (x + unit n ν)) - A μ (x + unit n ν))) := by
    simp only [bondCurvature, D1, Dfw, ← smul_sub, smul_smul]
    rw [show (η : ℂ) ^ 2 * (η : ℂ)⁻¹ = η by field_simp, ← smul_sub]
    congr 1
    simp only [unit]
    abel
  have hAd : ∀ (κ : Fin 4) (Y : Mat), ‖(U κ x : Mat) - 1‖ ≤ τ → a * ‖Y‖ ≤ ρ → ‖(η : ℂ) • (Ad (U κ x) Y - Y)‖ ≤ 2 * (τ * η * ρ / a) := fun κ Y h1 h2 => by
    have h3 : ‖Ad (U κ x) Y - Y‖ ≤ 2 * τ * ‖Y‖ := by
      refine (norm_Ad_sub_le (U κ x) Y).trans ?_
      have h4 : ‖(((U κ x)⁻¹ : (Mat)ˣ) : Mat)‖ ≤ 1 := (CStarRing.norm_of_mem_unitary (G.unitary _ (G.carrier.inv_mem (hU κ x)))).le
      calc 2 * ‖(U κ x : Mat) - 1‖ * ‖Y‖ * ‖(((U κ x)⁻¹ : (Mat)ˣ) : Mat)‖ ≤ 2 * τ * ‖Y‖ * 1 := by gcongr
        _ = _ := mul_one _
    have h5 : ‖Y‖ ≤ ρ / a := by rw [le_div_iff₀ ha]; linarith only [h2]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hη.le]
    calc η * ‖Ad (U κ x) Y - Y‖ ≤ η * (2 * τ * (ρ / a)) := by gcongr; exact h3.trans (by gcongr)
      _ = _ := by ring
  have hB := (norm_sub_le _ _).trans (add_le_add (hAd μ _ hμ hA.snd) (hAd ν _ hν hA.trd))
  have hD : ‖(η : ℂ) ^ 2 • D1 (η : ℂ) U A μ ν x‖ ^ 2 ≤ N * (η ^ 2 * hs (D1 (η : ℂ) U A μ ν x)) ^ 2 := by
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hη.le, mul_pow, mul_pow, hs, Real.sq_sqrt (hs2_nonneg _)]
    calc (η ^ 2) ^ 2 * ‖D1 (η : ℂ) U A μ ν x‖ ^ 2 ≤ (η ^ 2) ^ 2 * (N * hs2 (D1 (η : ℂ) U A μ ν x)) := by gcongr; exact RetainedUnit.norm_sq_le_hs2 _
      _ = _ := by ring
  rw [key]
  have h6 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ((η : ℂ) ^ 2 • D1 (η : ℂ) U A μ ν x)
    ((η : ℂ) • (Ad (U μ x) (A ν (x + unit n μ)) - A ν (x + unit n μ)) - (η : ℂ) • (Ad (U ν x) (A μ (x + unit n ν)) - A μ (x + unit n ν)))) 2
  refine h6.trans (add_sq_le.trans ?_)
  have h7 := pow_le_pow_left₀ (norm_nonneg _) hB 2
  linarith only [hD, h7]

end CoreLean.WilsonLoop
