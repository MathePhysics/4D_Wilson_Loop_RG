module

public import CoreLean.RetainedLandauGaugeAverageRemainder
public import CoreLean.RetainedLandauGaugeAmbientGreen

@[expose] public section

/-! Assembly of the a priori Landau estimate on the full fine lattice. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
open WalkLocal WalkBridge SFBounds BlockFormDirichlet
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logUnit" => (fun W : Matˣ => LogM (W : Mat))

/-- A threshold ensuring the chart, current and absorption conditions for the a priori proof. -/
def aprioriCutoff (L N : ℕ) (B c₂ : ℝ) : ℝ :=
  min c₂ (min (min 1 (1 / (48 * Real.sqrt N)))
    (1 / (4 * (B * (L : ℝ) ^ 3 * (512 * N) * 3) + 1)))

theorem aprioriCutoff_pos (L : ℕ) {B c₂ : ℝ} (hB : 0 ≤ B) (hc : 0 < c₂) :
    0 < aprioriCutoff L N B c₂ := by
  have hsN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  unfold aprioriCutoff
  positivity

/-- The coefficient in the first-order estimate including the exterior source. -/
def aprioriAmbientCoefficient (L N : ℕ) (B C_Q : ℝ) : ℝ :=
  2 * (B * ((L : ℝ) ^ 3 * (3 + 16 * N * C_Q * (480 * L)) +
    exteriorSourceCoefficient L N B C_Q * (2 * (480 * L))) + 2 * (480 * L))

/-- The a priori estimate for a fine form throughout the torus. -/
theorem gauge_apriori_ambient {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hRM' : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {ΩD : Set (Tor (ellT S.L S.mT))} (hWide : S.IsWide ΩD)
    (hWideF : WideDom S (S.ef ⁻¹' ΩD))
    (U₀ : Cfg) (A : Forms) (hA : ∀ μ x, A μ x ∈ G.lieC)
    {α₀ α₁ α₂ C_Q C_R c₂ δ B : ℝ}
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hSmall₀ : α₀ ≤ min 1 (1 / (48 * Real.sqrt N)))
    (hSmall₂ : α₂ ≤ aprioriCutoff S.L N B c₂)
    (hC_R : 0 ≤ C_R) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hQuad : (aprioriSourceCoefficients S N C_Q C_R).2 * (α₀ + α₂) * α₂ ≤ α₀ + α₁)
    (hU₀ : RegularField S hG U₀ α₀)
    (hMoved : RegularField S hG (AverageHolo.moveC U₀ (aC S • A)) α₀)
    (hGauge : InLandauGauge S hG ΩD U₀ A)
    (hVal : ∀ j ≤ S.k, ∀ μ x, S.ef x ∈ S.Ω j → sp S.L S.k j * ‖A μ x‖ ≤ α₂)
    (hLocal : RetainedAverageLocalBounds S U₀ C_Q)
    (hAverage : ∀ c : LBond S, c.ac * ‖relativeAverage S U₀ A c‖ ≤ 480 * S.L * α₁)
    (hRemainder : α₂ ≤ c₂ → ∀ c : LBond S,
      ‖RemainderLink.Cseq S (fun _ => True) logUnit U₀ c A‖ ≤ C_R * α₂ ^ 2)
    (hInv : RetainedPropagatorInvertible hG ΩD U₀)
    (hGreen : RetainedGlobalGreenClaims hG ΩD U₀ δ B) :
    let K := aprioriAmbientCoefficient S.L N B C_Q
    RegionalGaugeBounds S U₀ A (aprioriRegionalCoefficient S.L N B K * (α₀ + α₁)) := by
  let K := aprioriAmbientCoefficient S.L N B C_Q
  let C_E := exteriorSourceCoefficient S.L N B C_Q
  let ε := α₀ + α₁
  let M := (S.L : ℝ) ^ 3 * (aprioriSourceCoefficients S N C_Q C_R).1 * ε
  let F := 2 * (480 * (S.L : ℝ)) * ε
  have hε : 0 ≤ ε := add_nonneg hα₀ hα₁
  have hK : 0 ≤ K := by
    dsimp only [K, aprioriAmbientCoefficient, exteriorSourceCoefficient]
    positivity [hLocal.nonneg]
  have hM : 0 ≤ M := by
    dsimp only [M, aprioriSourceCoefficients, Prod.fst]
    positivity [hLocal.nonneg]
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hE : 0 ≤ C_E * F := by
    dsimp only [C_E, exteriorSourceCoefficient]
    positivity [hLocal.nonneg]
  have hSmall₀' := hSmall₀.trans (min_le_right _ _)
  have hChart : α₂ ≤ c₂ := hSmall₂.trans (min_le_left _ _)
  have hCurrent : α₂ ≤ min 1 (1 / (48 * Real.sqrt N)) :=
    hSmall₂.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hGamma := hSmall₂.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hAbs := (le_div_iff₀ (show
    0 < 4 * (B * (S.L : ℝ) ^ 3 * (512 * N) * 3) + 1 by positivity)).1 hGamma
  have hAbsorb : B * ((S.L : ℝ) ^ 3 * (512 * N) * (3 * α₂)) ≤ 1 / 4 := by
    nlinarith only [hAbs, hα₂]
  have hQuad' : (4 * (512 * N : ℝ)) * (α₀ + α₂) * α₂ ≤ α₀ + α₁ := by
    refine le_trans ?_ hQuad
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (add_nonneg hα₀ hα₂)) hα₂
    dsimp only [aprioriSourceCoefficients, Prod.snd]
    have h : 0 ≤ 252 * ((N : ℝ) * Real.sqrt N) + 16 * N * C_Q * C_R := by
      positivity [hLocal.nonneg]
    linarith only [h]
  have hSource := gauge_apriori_source_of_remainder_bound hG hGc hconn hRM ΩD U₀ A
    hα₀ hα₁ hα₂ hSmall₀' hCurrent hC_R hQuad
    hA hU₀ hMoved hGauge hVal hLocal hAverage (hRemainder hChart)
  have hExterior := gauge_exterior_field_norm hG hWide U₀ hU₀.1 A hA
    (by positivity : 0 ≤ (480 : ℝ) * S.L * α₁) hAverage
  have hExteriorF : landauFieldNorm U₀ (fun _ => 1) (A - piF1 hG (S.ef ⁻¹' ΩD) A) ≤ F := by
    refine hExterior.trans ?_
    have h := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hα₀ : α₁ ≤ ε)
      (show 0 ≤ 2 * (480 * (S.L : ℝ)) by positivity)
    dsimp only [F]
    nlinarith only [h]
  have hExteriorSource := gauge_exterior_source_bound hG hWide hWideF hRM hRM'
    (AverageHolo.carrier_le_complexified G hGc hconn) U₀ A hA hα₀
    (hSmall₀.trans (min_le_left _ _)) hSmall₀' hF hδ hU₀ hLocal hGreen hExteriorF
  have hFirst : landauFieldNorm U₀ (fun _ => 1) A ≤ K * (α₀ + α₁) := by
    refine (gauge_ambient_field_norm_of_source hG hGreen hInv hδ hB hM hE hF
      hAbsorb A hSource hExteriorF hExteriorSource).trans_eq ?_
    dsimp only [K, aprioriAmbientCoefficient, M, aprioriSourceCoefficients, Prod.fst, C_E, F, ε]
    ring
  exact gauge_apriori_regional_of_first_order hG hGc hconn hRM hRM' hWide U₀ A hA
    hα₀ hα₁ hα₂ hSmall₀' hCurrent hQuad' hδ hK hU₀ hMoved hGauge hVal hGreen hFirst
-- The layer rows and remainders use the same base chart on every bond.
/-- Part (i) of the induction, with the retained propagator estimates at the base field. -/
theorem retained_landau_apriori_of_global_green (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (h : ℕ) (hh : 1 ≤ h) {δ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B) :
    ∃ cₐ Cₐ B₂ : ℝ, 0 < cₐ ∧ 0 ≤ Cₐ ∧ 0 ≤ B₂ ∧
    ∀ S : SeqDom, hS S = h → 21 * S.L ≤ S.R → 1 ≤ S.mM →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
    ∀ (ΩD : Set (Tor (ellT S.L S.mT))), S.IsWide ΩD → WideDom S (S.ef ⁻¹' ΩD) →
    ∀ (U₀ : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
      RegularField S hG U₀ α₀ →
      S.toDomSeq.RegWide G S.mM U₀ α₀ (dirichletRegularSites S ΩD) →
      ((S.L : ℝ) ^ S.mM + 1) * α₀ ≤ cₐ →
      RetainedPropagatorInvertible hG ΩD U₀ →
      RetainedGlobalGreenClaims hG ΩD U₀ δ B →
      RetainedLandauAprioriAt S hG ΩD U₀ α₀ cₐ Cₐ B₂ := by
  obtain ⟨c₀, c₂, C_R, hc₀, hc₂, hC_R, hLayer⟩ := gauge_apriori_layer_data G hGc hconn h hh
  let L := 2 * h + 1
  let cₐ := min c₀ (min (min 1 (1 / (48 * Real.sqrt N))) (aprioriCutoff L N B c₂))
  let Cₐ := 4 * (512 * N : ℝ) + 252 * ((N : ℝ) * Real.sqrt N) + 16 * N * 2 * C_R
  let K := aprioriAmbientCoefficient L N B 2
  let B₂ := aprioriRegionalCoefficient L N B K
  have hsN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hcₐ : 0 < cₐ :=
    lt_min hc₀ (lt_min (lt_min zero_lt_one (one_div_pos.mpr (mul_pos (by norm_num) hsN)))
      (aprioriCutoff_pos (N := N) L hB hc₂))
  refine ⟨cₐ, Cₐ, B₂, hcₐ, by dsimp only [Cₐ]; positivity, ?_, ?_⟩
  · exact (show 0 ≤ K by
      dsimp only [K, aprioriAmbientCoefficient, exteriorSourceCoefficient]
      positivity).trans (le_max_left _ _)
  intro S hS' hR hM hn ΩD hWide hWide' U₀ α₀ hα₀ hU₀ hReg hSize hInv hGreen
  have hL : S.L = L := by rw [L_eq S, hS']
  have hSize' : (S.L : ℝ) ^ S.mM * α₀ ≤ c₀ := by
    refine (mul_le_mul_of_nonneg_right ?_ hα₀).trans (hSize.trans (min_le_left _ _))
    exact le_add_of_nonneg_right zero_le_one
  obtain ⟨hLocal, hRem⟩ := hLayer S hS' hR hn ΩD hWide' U₀ α₀ hα₀ hU₀.1 hReg hSize'
  have hα₀c : α₀ ≤ cₐ := by
    have hFactor : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM + 1 := le_add_of_nonneg_left (by positivity)
    have h := mul_le_mul_of_nonneg_right hFactor hα₀
    simpa only [one_mul] using h.trans hSize
  have hRM : 4 * S.L ≤ S.R * S.L ^ S.mM :=
    (show 4 * S.L ≤ S.R by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hRM' : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h : 8 * S.L ^ 2 ≤ S.R * S.L ^ S.mM := calc
      _ = (8 * S.L) * S.L := by ring
      _ ≤ _ := Nat.mul_le_mul (by omega)
        (by simpa only [pow_one] using Nat.pow_le_pow_right S.Lpos hM)
    exact_mod_cast h
  intro A α₁ α₂ hα₁ hα₂ _ hα₂c hA hMoved hGauge hVal hAvg hQuad
  have hSmall₀ : α₀ ≤ min 1 (1 / (48 * Real.sqrt N)) :=
    hα₀c.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hSmall₂ : α₂ ≤ aprioriCutoff S.L N B c₂ := by
    rw [hL]
    exact hα₂c.trans ((min_le_right _ _).trans (min_le_right _ _))
  have H := gauge_apriori_ambient hG hGc hconn hRM hRM' hWide hWide' U₀ A
    (fun μ x => GaugeGroup.lie_subset_lieC (hA μ x))
    hα₀ hα₁ hα₂ hSmall₀ hSmall₂ hC_R hδ hB hQuad hU₀ hMoved hGauge
    hVal hLocal hAvg (fun h => hRem A α₂ hα₂ h hVal) hInv hGreen
  simpa only [aprioriSourceCoefficients, hL, B₂, K] using H

end

end CoreLean.RetainedGauge
