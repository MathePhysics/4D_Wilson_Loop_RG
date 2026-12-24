module

public import CoreLean.RetainedComplexCurrentPointwise

@[expose] public section

/-! The complex-current lemma with its uniform weighted Lipschitz estimate. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex
  BlockFormDirichlet LayerBump PairConcrete WalkLocal SFBounds SmallFieldBlocks BlockHolonomies
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Form[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Layer[" S "]" => LBond S → Mat
local notation "logUnit" => (fun W : Matˣ => LogM (W : Mat))

private theorem complexCurrent_inverse_eq (S : SeqDom) (U : Cfg[S]) (A : Form[S])
    (T : Module.End ℂ Layer[S]) :
    let V := AverageHolo.moveC U (aC S • A)
    let M := (Qseq S (fun _ => True) logUnit V).comp (complexCurrentTestField S U)
    (∀ ξ, M (T ξ) = ξ) → (∀ ν, T (M ν) = ν) → retainedComplexTestInverse S U A = T := by
  intro V M hRight hLeft
  let e : (Module.End ℂ Layer[S])ˣ :=
    ⟨M, T, LinearMap.ext hRight, LinearMap.ext hLeft⟩
  exact Ring.inverse_unit e

theorem complexCurrent_lipschitz_smallness {r B E : ℝ}
    (hr : 0 ≤ r) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hrB : r ≤ 1 / (4096 * (B + 1))) (hrE : r ≤ 1 / (512 * (E + 1))) :
    B * r ≤ 1 / 4096 ∧ E * r ≤ 1 / 512 := by
  have hb := (le_div_iff₀ (show 0 < 4096 * (B + 1) by positivity)).mp hrB
  have he := (le_div_iff₀ (show 0 < 512 * (E + 1) by positivity)).mp hrE
  exact ⟨by nlinarith only [hb, hr], by nlinarith only [he, hr]⟩

/-- The current near a real gauge field, including the weighted
Lipschitz estimate at the physical order minus three. -/
theorem retained_complex_current (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) : RetainedComplexCurrentTheorem hG hGc L hL := by
  obtain ⟨ri, _, _, hri, _, _, hriBlock, hPart⟩ := retained_complex_current_analytic_inverse hG hGc L hL
  obtain ⟨rI, θ, CI, hrI, hθ, hCI, hInverse⟩ := complexCurrent_weighted_test_inverse hG hGc L hL
  let δ := 8 * θ
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  obtain ⟨rQ, Cq, hrQ, hCq, hRow⟩ := complexCurrent_weighted_average_control hGc L hL hδ
  let B := (L : ℝ)^2 * Real.exp ((δ / 8) * (8 * L + 7))
  let K := (L : ℝ)^3 * Real.exp (δ * L)
  let E := Real.sqrt N * (L : ℝ)^2
  let rB := 1 / (4096 * (B + 1))
  let rE := 1 / (512 * (E + 1))
  let r := min (min ri (min rI rQ)) (min rB rE)
  let C := (N : ℝ) * (128000 * CI * (24 * K + 24 * 1280 * K^2 * (CI * (72 * K))) * Cq +
    12800000 * B * (CI * (72 * K)))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hr : 0 < r := lt_min (lt_min hri (lt_min hrI hrQ))
    (lt_min (by dsimp [rB]; positivity) (by dsimp [rE]; positivity))
  have hri' : r ≤ ri := (min_le_left _ _).trans (min_le_left _ _)
  have hrI' : r ≤ rI := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrQ' : r ≤ rQ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδθ : δ / 8 = θ := by dsimp [δ]; ring
  have ⟨hrSmall, hrPlaq⟩ := complexCurrent_lipschitz_smallness hr.le hB hE
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨r, θ, C, hr, hθ, by dsimp [C]; positivity, hri'.trans hriBlock, ?_⟩
  intro S hSL hRM U hU ε hε hεr hP
  let T (A : lieCForms S hG) := retainedComplexTestInverse S U A.val
  refine ⟨T, ?_⟩
  intro F Jhat good
  constructor
  · intro A hA
    change landauFieldNorm U (fun _ => 1) A.val ≤ r at hA
    obtain ⟨hM, _, hHol, hCrit⟩ :=
      hPart S hSL hRM U hU hε (hεr.trans hri') hP A (hA.trans hri')
    exact ⟨hM, hHol, hCrit⟩
  · intro w hw A A' hA hA'
    change landauFieldNorm U (fun _ => 1) A.val ≤ r at hA
    change landauFieldNorm U (fun _ => 1) A'.val ≤ r at hA'
    have hwδ : RetainedAverageWeight S δ w := by
      unfold RetainedAverageWeight
      rw [hδθ]
      exact hw
    have epsSmall : Real.sqrt N * ((S.L : ℝ)^2 * ε) ≤ 1 / 512 := by
      rw [hSL, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_left hεr hE).trans hrPlaq
    have hBsmall (X : Form[S]) (hX : landauFieldNorm U (fun _ => 1) X ≤ r) :
        (S.L : ℝ)^2 * Real.exp ((δ / 8) * (8 * S.L + 7)) * landauFieldNorm U (fun _ => 1) X ≤ 1 / 4096 := by
      rw [hSL]
      exact (mul_le_mul_of_nonneg_left hX hB).trans hrSmall
    let V := AverageHolo.moveC U (aC S • A.val)
    let V' := AverageHolo.moveC U (aC S • A'.val)
    obtain ⟨T₀, hR, hL, hI⟩ :=
      hInverse S hSL hRM U hU hε (hεr.trans hrI') hP A.val (hA.trans hrI')
    obtain ⟨T₁, hR', hL', hI'⟩ :=
      hInverse S hSL hRM U hU hε (hεr.trans hrI') hP A'.val (hA'.trans hrI')
    have hT := complexCurrent_inverse_eq S U A.val T₀ hR hL
    have hT' := complexCurrent_inverse_eq S U A'.val T₁ hR' hL'
    obtain ⟨hq, hqDiff⟩ :=
      hRow S hSL hRM U hU hε (hεr.trans hrQ') hP A.val A'.val (hA.trans hrQ') (hA'.trans hrQ')
    have hFlux (ν : Layer[S]) := complexCurrent_test_pair_bounds S hG hRM U hU hε epsSmall hδ hP
      hwδ A.val A'.val ν (hBsmall _ hA) (hBsmall _ hA')
    have hWeight (u : Bp S → ℝ) (hu : RetainedAverageWeight S δ u) : landauWeightOfRate θ u := by
      unfold RetainedAverageWeight at hu
      rw [hδθ] at hu
      exact hu
    have h := complexCurrent_weighted_pointwise S hG hRM U hU A.val A'.val hδ hCI hCq
      (B := (S.L : ℝ)^2 * Real.exp ((δ / 8) * (8 * S.L + 7))) (by positivity) hwδ
      (by simpa only [hT, LinearMap.comp_apply] using hR)
      (by simpa only [hT', LinearMap.comp_apply] using hR')
      (by simpa only [hT', LinearMap.comp_apply] using hL')
      (fun u hu ξ => by simpa only [hT] using hI u (hWeight u hu) ξ)
      (fun u hu ξ => by simpa only [hT'] using hI' u (hWeight u hu) ξ)
      (fun b F => by simpa only [mul_assoc] using hq b F)
      (fun b F => by simpa only [mul_assoc] using hqDiff w hwδ b F)
      hFlux
    simpa only [Jhat, T, C, B, K, retainedAverageWeightLoss, hSL] using h

end

end CoreLean.RetainedVariational
