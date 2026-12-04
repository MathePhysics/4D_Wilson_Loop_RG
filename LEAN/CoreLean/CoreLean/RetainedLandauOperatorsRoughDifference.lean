import CoreLean.RetainedLandauOperatorsWeightedPair
import CoreLean.RetainedLandauOperatorsRoughResolvent

/-! The correction differences on the full weighted field space. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete CompressedInverse SmallFieldBlocks SFBounds
  BlockFormDirichlet
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "spacing[" p "]" => (a0 S * aB S p)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
-- The resolvent identity puts the uncorrected response next to the rough source.
/-- Control of both corrections on the uncorrected response gives the
full weighted norm of each corrected-minus-uncorrected response. -/
theorem retained_landau_rough_differences_of_pair {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)} (J : Forms)
    {ρ θ B C BH CQ σ Mπ M₂ : ℝ} (hPair : RetainedLandauWeightedPairData hG ΩD V J ρ θ B C BH CQ)
    (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ) (base : Bp S) (f : Forms) :
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let F := GsD S hG (fun _ => True) logM V 1 d.ΩD (aC_ne S)
    let Fπ := dirichletGpi S hG d
    let F₁ := dirichletG1 hG ΩD V J
    let A := F f
    let size := dirichletWeightedFieldNorm V σ base
    size (F (dirichletDeltaPi S hG d A)) ≤ Mπ →
    size (F (dirichletDelta2pi hG ΩD V J A)) ≤ M₂ →
    size (Fπ f - A) ≤ 2 * Mπ ∧ size (F₁ f - A) ≤ 2 * (Mπ + M₂) := by
  intro d F Fπ F₁ A size hπ h₂
  let P := piF1 hG d.ΩD
  let T := DeltaAD S hG (fun _ => True) logM V 1 d.ΩD (aC_ne S)
  let Cπ := dirichletDeltaPi S hG d
  let C₂ := dirichletDelta2pi hG ΩD V J
  have hFirst : size (Fπ f - A) ≤ 2 * size (F (Cπ A)) :=
    retained_landau_rough_correction_difference P T Cπ (piF1_idem hG d.ΩD)
      hPair.units.2.2 hPair.firstUnit size (hPair.firstRelative σ hσ hσρ base) f
  have hFull : size (F₁ f - A) ≤ 2 * size (F ((Cπ + C₂) A)) :=
    retained_landau_rough_correction_difference P T (Cπ + C₂) (piF1_idem hG d.ΩD)
      hPair.units.2.2 hPair.fullUnit size (hPair.relative σ hσ hσρ base) f
  have hSum : size (F ((Cπ + C₂) A)) ≤ Mπ + M₂ := by
    rw [LinearMap.add_apply, map_add F]
    exact (dirichletWeightedFieldNorm_add_le V σ base _ _).trans (add_le_add hπ h₂)
  exact ⟨hFirst.trans (mul_le_mul_of_nonneg_left hπ (by norm_num)),
    hFull.trans (mul_le_mul_of_nonneg_left hSum (by norm_num))⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
-- The correction loses two factors of the source spacing when converted to a pointwise estimate.
/-- Remove the weights for a divergence-source correction whose input
bound has two powers of the source spacing. -/
theorem retained_landau_rough_difference_pointwise (V : Config N (SequenceAverages.N0 S))
    (A : Forms) {σ δ B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hScale : 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ σ - δ)
    (y p : Bp S) (x : Fine) (hx : x ∈ block[y]) (b : Bool) (i κ : Fin 4)
    (hA : dirichletWeightedFieldNorm V σ p A ≤ B * spacing[p]^2 * M) :
    ‖A i x‖ ≤ B * (S.L : ℝ)^2 * Real.exp (-(δ * dB S y p)) * (spacing[y] * M) ∧
    ‖vectorSignedDiff b (aC S) V κ A i x‖ ≤ B * (S.L : ℝ)^2 * Real.exp (-(δ * dB S y p)) * M := by
  let a := spacing[y]
  let c := spacing[p]
  let d := dB S y p
  let w := Real.exp (σ * d)
  have ha : 0 < a := mul_pos (a0_pos S) (aB_pos S y)
  have hc : 0 < c := mul_pos (a0_pos S) (aB_pos S p)
  have hw : 0 < w := Real.exp_pos _
  obtain ⟨hv, hg⟩ := (dirichletWeightedFieldNorm_le_iff V σ p A).mp hA
  have hRatio : c ≤ a * S.L * Real.exp ((Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) * d) := by
    refine (mul_le_mul_of_nonneg_left (aB_up S y p) (a0_pos S).le).trans_eq ?_
    dsimp only [a, d]
    ring
  have hExp : Real.exp ((2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) * d) ≤
      Real.exp ((σ - δ) * d) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hScale (dB_nonneg S y p))
  have hSquare : c^2 ≤ a^2 * (S.L : ℝ)^2 * Real.exp ((σ - δ) * d) := by
    refine (pow_le_pow_left₀ hc.le hRatio 2).trans ?_
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (le_of_eq (by congr 1; push_cast; ring)).trans hExp
  have hWeight : Real.exp ((σ - δ) * d) = w * Real.exp (-δ * d) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hWeight] at hSquare
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSquare hB) hM
  constructor
  · apply le_of_mul_le_mul_left _ (mul_pos hw ha)
    refine (hv y i x hx).trans (hh.trans_eq ?_)
    dsimp only [a, w, d]
    rw [neg_mul]
    ring
  · apply le_of_mul_le_mul_left _ (mul_pos hw (pow_pos ha 2))
    refine (hg y b i κ x hx).trans (hh.trans_eq ?_)
    dsimp only [a, w, d]
    rw [neg_mul]
    ring

end

end CoreLean.WalkLocal
