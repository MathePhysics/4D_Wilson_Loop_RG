module

public import CoreLean.RetainedBackgroundWeightedRemainder
public import CoreLean.RetainedBackgroundResponse

@[expose] public section

/-! The physical second differences of the background response. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators SmallFieldBlocks
  RetainedGauge WalkLocal PairConcrete SFBounds LatticeKappa Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Lie[" hG "]" => lieCForms S hG
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))

private theorem background_weighted_sub (w : Bp S → ℝ) (hw : ∀ y, 0 < w y)
    (A B : Forms) {a b : ℝ} (hA : landauValueNorm w (-3) A ≤ a)
    (hB : landauValueNorm w (-3) B ≤ b) : landauValueNorm w (-3) (A - B) ≤ a + b := by
  apply landauValueNorm_le
  intro i x
  let s := landauSiteWeight w x * vectorBlockSpacing S x ^ (-(-3 : ℝ))
  have hs : 0 ≤ s := mul_nonneg (hw _).le (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)
  have ha := (landauValue_sample_le w (-3) A i x).trans hA
  have hb := (landauValue_sample_le w (-3) B i x).trans hB
  change s * ‖A i x - B i x‖ ≤ a + b
  exact (mul_le_mul_of_nonneg_left (norm_sub_le (A i x) (B i x)) hs).trans
    (by rw [mul_add]; exact add_le_add ha hb)

private theorem background_weighted_add (w : Bp S → ℝ) (hw : ∀ y, 0 < w y)
    (A B : Forms) {a b : ℝ} (hA : landauValueNorm w (-3) A ≤ a)
    (hB : landauValueNorm w (-3) B ≤ b) : landauValueNorm w (-3) (A + B) ≤ a + b := by
  apply landauValueNorm_le
  intro i x
  let s := landauSiteWeight w x * vectorBlockSpacing S x ^ (-(-3 : ℝ))
  have hs : 0 ≤ s := mul_nonneg (hw _).le (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)
  have ha := (landauValue_sample_le w (-3) A i x).trans hA
  have hb := (landauValue_sample_le w (-3) B i x).trans hB
  change s * ‖A i x + B i x‖ ≤ a + b
  exact (mul_le_mul_of_nonneg_left (norm_add_le (A i x) (B i x)) hs).trans
    (by rw [mul_add]; exact add_le_add ha hb)

private theorem background_second_differences_bound (U : Cfg) (K F J : Forms)
    (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) {Cj Cf Cdiv Ck : ℝ}
    (hEq : ∀ i x, Ds2 (aC S) U (D1 (aC S) U K) i x = J i x - F i x)
    (hJ : landauValueNorm w (-3) J ≤ Cj) (hF : landauValueNorm w (-3) F ≤ Cf)
    (hDiv : landauValueNorm w (-3) (fun i => Dfw (aC S) U i (Ds1 (aC S) U K)) ≤ Cdiv)
    (hKop : landauValueNorm w (-3) (Kop (aC S) U K) ≤ Ck) :
    landauValueNorm w (-3) (Ds2 (aC S) U (D1 (aC S) U K)) ≤ Cj + Cf ∧
    landauValueNorm w (-3) (fun i => Lap (aC S) U (K i)) ≤ Cj + Cf + Cdiv + Ck := by
  let D := Ds2 (aC S) U (D1 (aC S) U K)
  let V : Forms := fun i => Dfw (aC S) U i (Ds1 (aC S) U K)
  let T := Kop (aC S) U K
  have he : D = J - F := by funext i x; exact hEq i x
  have hSec : landauValueNorm w (-3) D ≤ Cj + Cf := he ▸ background_weighted_sub w hw J F hJ hF
  have hLap : (fun i => Lap (aC S) U (K i)) = (D + V) - T := by
    funext i x
    change Lap (aC S) U (K i) x = (D i x + V i x) - ((D i x + V i x) - Lap (aC S) U (K i) x)
    exact (sub_sub_cancel _ _).symm
  change landauValueNorm w (-3) D ≤ _ ∧ landauValueNorm w (-3) (fun i => Lap (aC S) U (K i)) ≤ _
  rw [hLap]
  exact ⟨hSec, background_weighted_sub w hw (D + V) T (background_weighted_add w hw D V hSec hDiv) hKop⟩

/-- The two second differences of the actual line derivative,
controlled by its weighted first-order norm. -/
theorem retained_background_second_differences (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (U : Cfg)
    (φ : ℂ → Forms) (K : Forms) (hφ : HasDerivAt φ K 0)
    (hA : ∀ i x, φ 0 i x ∈ G.lieC) (hK : ∀ i x, K i x ∈ G.lieC)
    (hGauge : InLandauGauge S hG Ω U K)
    {α ρ R : ℝ} (hα : 0 ≤ α) (hρ : 0 < ρ)
    (hαs : α ≤ 1 / (48 * Real.sqrt N)) (hρs : 2 * ρ ≤ 1 / (48 * Real.sqrt N))
    (hReg : RegularField S hG U α)
    (hRM : 8 * (S.L : ℝ)^2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hSmall : (S.L : ℝ)^2 * landauFieldNorm U (fun _ => 1) (φ 0) ≤ ρ)
    (hCurrent : landauFieldNorm U (fun _ => 1) (φ 0) < R)
    (Jhat : Lie[hG] → Forms)
    (hJ : AnalyticAt ℂ Jhat (retainedBackgroundLieCompress hG (φ 0)))
    (hId : (fun t => current (aC S) hG (AverageHolo.moveC U (aC S • φ t))) =ᶠ[𝓝 0]
           fun t => Jhat (retainedBackgroundLieCompress hG (φ t)))
    (w : Bp S → ℝ) {δ r B C : ℝ} (hδ : 0 ≤ δ) (hδr : δ ≤ r / 8)
    (hw : landauWeightOfRate δ w) (hC : 0 ≤ C)
    (hLip : ∀ X Y : Lie[hG], landauFieldNorm U (fun _ => 1) X.val ≤ R →
      landauFieldNorm U (fun _ => 1) Y.val ≤ R →
      landauValueNorm w (-3) (Jhat X - Jhat Y) ≤ C * landauFieldNorm U w (X.val - Y.val))
    (hGreen : RetainedGlobalGreenClaims hG Ω U r B) :
    let E := Real.exp (6 * δ)
    let C_rem := 512 * N * (3 * (2 * ρ) * (2 * ρ) + 3 * (2 * ρ) * α + (2 * ρ)^3) / ρ
    let C_D := C + C_rem * ((S.L : ℝ)^5 * E)
    let C_Δ := C_D + B * (4 * (S.L : ℝ)^2 * E) + (60 * Real.sqrt N * α) * ((S.L : ℝ)^5 * E)
    landauValueNorm w (-3) (Ds2 (aC S) U (D1 (aC S) U K)) ≤ C_D * landauFieldNorm U w K ∧
    landauValueNorm w (-3) (fun i => Lap (aC S) U (K i)) ≤ C_Δ * landauFieldNorm U w K := by
  intro E C_rem C_D C_Δ
  let P := landauFieldNorm U w K
  let A := retainedBackgroundLieCompress hG (φ 0)
  let K' : Lie[hG] := ⟨K, hK⟩
  have hAc : landauFieldNorm U (fun _ => 1) A.val < R := by
    simpa only [A, retainedBackgroundLieCompress_eq hG _ hA] using hCurrent
  have hJ' := retained_background_current_line_derivative hG U Jhat A K' w hw.1 hC hAc hJ
    (fun X hX => hLip X A hX hAc.le)
  obtain ⟨hRem, hKop⟩ := retained_background_weighted_remainder hG hGc hconn U (φ 0) K hA hK
    hα hρ hδ hαs hρs hReg hRM hSmall w hw
  have hDiv := retained_background_divergence_gradient hG U hReg.1
    (AverageHolo.carrier_le_complexified G hGc hconn) K hK hGauge w hδ hδr hw hRM hGreen
  let J := fderiv ℂ Jhat A K'
  let F : Forms := fun i x => fderiv ℂ (retainedBackgroundCurrentRemainder hG U i x) (φ 0) K
  have hEq (i : Fin 4) (x : Fine) : Ds2 (aC S) U (D1 (aC S) U K) i x = J i x - F i x :=
    retained_background_current_second_eq hG U φ K hφ hK Jhat hJ hId i x
  let q := (S.L : ℝ)^5 * E
  have hRem' : landauValueNorm w (-3) F ≤ (C_rem * q) * P := by
    rw [mul_assoc]
    exact hRem
  have hKop' : landauValueNorm w (-3) (Kop (aC S) U K) ≤ ((60 * Real.sqrt N * α) * q) * P := by
    rw [mul_assoc]
    exact hKop
  have hD' : landauValueNorm w (-3) (fun i => Dfw (aC S) U i (Ds1 (aC S) U K)) ≤ B * (4 * (S.L : ℝ)^2 * E) * P := by
    rw [mul_assoc]
    exact hDiv
  obtain ⟨h1, h2⟩ := background_second_differences_bound U K F J w hw.1 hEq hJ' hRem' hD' hKop'
  change _ ≤ (C + C_rem * q) * P ∧
    _ ≤ (C + C_rem * q + B * (4 * (S.L : ℝ)^2 * E) + (60 * Real.sqrt N * α) * q) * P
  simp only [add_mul]
  exact ⟨h1, h2⟩

/-- The physical second differences of a small background value.
The change of current uses its holomorphic critical-current estimate. -/
theorem retained_background_second_difference_values (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (U : Cfg) (A : Forms)
    (hA : ∀ i x, A i x ∈ G.lieC) (hGauge : InLandauGauge S hG Ω U A)
    {α ρ r B C : ℝ} (hα : 0 ≤ α) (hρ : 0 < ρ) (hr : 0 ≤ r)
    (hαs : α ≤ 1 / (48 * Real.sqrt N)) (hρs : 2 * ρ ≤ 1 / (48 * Real.sqrt N))
    (hReg : RegularField S hG U α)
    (hRM : 8 * (S.L : ℝ)^2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hSmall : (S.L : ℝ)^2 * landauFieldNorm U (fun _ => 1) A ≤ ρ)
    (hCurrent : landauValueNorm (fun _ => 1) (-3)
      (current (aC S) hG (AverageHolo.moveC U (aC S • A)) - current (aC S) hG U) ≤
      C * landauFieldNorm U (fun _ => 1) A)
    (hGreen : RetainedGlobalGreenClaims hG Ω U r B) :
    let C_D := C + 512 * (N : ℝ) * (3 * ρ + 3 * α + ρ^2) * (S.L : ℝ)^5
    let C_Δ := C_D + B * (4 * (S.L : ℝ)^2) + (60 * Real.sqrt N * α) * (S.L : ℝ)^5
    landauValueNorm (fun _ => 1) (-3) (Ds2 (aC S) U (D1 (aC S) U A)) ≤
      C_D * landauFieldNorm U (fun _ => 1) A ∧
    landauValueNorm (fun _ => 1) (-3) (fun i => Lap (aC S) U (A i)) ≤
      C_Δ * landauFieldNorm U (fun _ => 1) A := by
  intro C_D C_Δ
  let J := current (aC S) hG (AverageHolo.moveC U (aC S • A)) - current (aC S) hG U
  let F (i : Fin 4) (x : Fine) := retainedBackgroundCurrentRemainder hG U i x A
  have hEq (i : Fin 4) (x : Fine) : Ds2 (aC S) U (D1 (aC S) U A) i x = J i x - F i x := by
    change Ds2 (aC S) U (D1 (aC S) U A) i x = J i x - (J i x - Ds2 (aC S) U (D1 (aC S) U A) i x)
    exact (sub_sub_cancel _ _).symm
  have hw : landauWeightOfRate (S := S) 0 (fun _ => 1) := by simp [landauWeightOfRate]
  have hRem := retained_background_remainder_value hG hGc hconn U A hA hα hαs
    (by linarith only [hρs,hρ]) hReg hRM hSmall
  have hKop := (retained_background_weighted_remainder hG hGc hconn U A A hA hA
    hα hρ le_rfl hαs hρs hReg hRM hSmall (fun _ => 1) hw).2
  have hDiv := retained_background_divergence_gradient hG U hReg.1
    (AverageHolo.carrier_le_complexified G hGc hconn) A hA hGauge (fun _ => 1) le_rfl
    (div_nonneg hr (by norm_num)) hw hRM hGreen
  simp only [mul_zero, Real.exp_zero, mul_one] at hKop hDiv
  obtain ⟨h₁,h₂⟩ := background_second_differences_bound U A F J (fun _ => 1) hw.1 hEq hCurrent hRem hDiv hKop
  refine ⟨?_,?_⟩
  · simpa only [C_D, add_mul] using h₁
  · simpa only [C_Δ, C_D, add_mul, mul_assoc] using h₂

end

end CoreLean.RetainedVariational
