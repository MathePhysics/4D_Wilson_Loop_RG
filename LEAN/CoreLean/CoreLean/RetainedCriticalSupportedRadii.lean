module

public import CoreLean.RetainedCriticalSupportedEstimates

@[expose] public section

/-! Uniform radii and linear bounds for the continued critical move. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  PairConcrete RetainedGauge BlockFormDirichlet WalkLocal SFBounds Set
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- The continued plaquette, current and second-order estimates
use one positive radius before the sequence is chosen. -/
theorem retained_critical_supported_move_budget (L N : ℕ) (hL : 0 < L) (hN : 0 < N)
    {c C : ℝ} (hc : 0 < c) (hC : 1 ≤ C) :
    ∃ η : ℝ, 0 < η ∧ ∀ α ρ : ℝ, 0 ≤ α → 0 ≤ ρ → α ≤ η → ρ ≤ η →
      let β := Real.sqrt N*α+10*((L : ℝ)^2*ρ)
      let u := α+C*β
      Real.sqrt N*α ≤ 1/512 ∧ (L : ℝ)^2*ρ ≤ 1/512 ∧ β ≤ c ∧
      u ≤ 1/(48*Real.sqrt N) ∧ ρ ≤ min 1 (1/(48*Real.sqrt N)) ∧
      4*(512*N : ℝ)*ρ ≤ 1 := by
  let l := (L : ℝ)^2
  let s := Real.sqrt N
  let U := 1+C*(s+10*l)
  have hLp : 0 < (L : ℝ) := by exact_mod_cast hL
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  have hs : 0 < s := Real.sqrt_pos.2 hNp
  have hl : 0 < l := by dsimp [l]; positivity
  have hsL : 0 < s+10*l := by positivity
  have hU : 1 ≤ U := le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hC) hsL.le)
  let τ := 1/(48*s)
  have hτ : 0 < τ := by positivity
  let η := min (1/(512*s)) (min (1/(512*l)) (min (c/(s+10*l))
    (min (τ/U) (min 1 (1/(4*(512*N : ℝ)))))))
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η,hη,?_⟩
  intro α ρ hα hρ ha hρe β u
  have hBeta : β ≤ (s+10*l)*η := by
    change s*α+10*(l*ρ) ≤ _
    rw [add_mul,←mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left ha hs.le)
      (mul_le_mul_of_nonneg_left hρe (mul_nonneg (by norm_num) hl.le))
  have hEta : u ≤ U*η := by
    change α+C*β ≤ (1+C*(s+10*l))*η
    rw [add_mul,one_mul,mul_assoc]
    exact add_le_add ha (mul_le_mul_of_nonneg_left hBeta (zero_le_one.trans hC))
  have hη₀ : η ≤ 1/(512*s) := min_le_left _ _
  have hη₁ : η ≤ 1/(512*l) := (min_le_right _ _).trans (min_le_left _ _)
  have hη₂ : η ≤ c/(s+10*l) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη₃ : η ≤ τ/U := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hη₄ : η ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hη₅ : η ≤ 1/(4*(512*N : ℝ)) := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hE : U*η ≤ τ := by rw [mul_comm]; exact (le_div_iff₀ (zero_lt_one.trans_le hU)).1 hη₃
  have hητ : η ≤ τ := (le_mul_of_one_le_left hη.le hU).trans hE
  refine ⟨?_,?_,hBeta.trans ?_,hEta.trans hE,le_min (hρe.trans hη₄) (hρe.trans hητ),?_⟩
  · have h := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 512) hs)).1 (ha.trans hη₀)
    change s*α ≤ 1/512
    linarith only [h]
  · have h := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 512) hl)).1 (hρe.trans hη₁)
    change l*ρ ≤ 1/512
    linarith only [h]
  · rw [mul_comm]
    exact (le_div_iff₀ hsL).1 hη₂
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 4*(512*N : ℝ))).1 (hρe.trans hη₅)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The three supported physical norms are bounded by one coefficient
times the reference radius plus the datum norm. -/
theorem retained_critical_supported_linear_norm_estimates (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (L : ℕ) (hL : 3 ≤ L) {C₆ B : ℝ} (hC₆ : 0 ≤ C₆) :
    ∃ η B₅ : ℝ, 0 < η ∧ 0 ≤ B₅ ∧
    ∀ (S : SeqDom), S.L = L → 4*S.L ≤ S.R*S.L^S.mM →
      8*(S.L : ℝ)^2 ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) →
      ∀ (ΩD : Set (Tor (ellT S.L S.mT))) (Z : Set (Site (SequenceAverages.N0 S))),
      S.IsWide ΩD → SupportCollar S (S.ef ⁻¹' ΩD) →
      ∀ (m₁ R₁ : ℕ), RetainedBaseNeighbourhood S m₁ R₁ ΩD Z →
      ∀ (U : Config N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S))
        (α α' b r : ℝ), 0 ≤ α → α ≤ α' → α ≤ η → 0 ≤ b → 0 ≤ r →
      (∀ μ x, SupportCont.BondOf Z μ x → U μ x ∈ G.carrier) →
      RetainedBaseFieldBounds (S := S) hG Z U α →
      let V := retainedBaseGaugeExtension (S := S) Z U
      let W := S.ef ⁻¹' ΩD
      let P := piF1 hG W
      let ρ := C₆*((S.L : ℝ)^3*α+b)
      RetainedGlobalGreenClaims hG ΩD V r B →
      (∀ μ x, A μ x ∈ G.lie) → InLandauGauge S hG ΩD V A →
      SupportedCriticalField S hG W (restrictSupport S W (AverageHolo.moveC V (aC S • A))) →
      landauFieldNorm V (fun _ => 1) A ≤ ρ → ρ ≤ η →
      landauFieldNorm V (fun _ => 1) A +
        landauValueNorm (fun _ => 1) (-3) (P (Ds2 (aC S) V (D1 (aC S) V A))) +
        landauValueNorm (fun _ => 1) (-3) (P (fun μ => Lap (aC S) V (A μ))) ≤ B₅*(α'+b) := by
  obtain ⟨c,C,hc,hC,hMoved⟩ := retained_critical_supported_moved_base_bounds hG hGc L hL
  have hL₀ : 0 < L := by omega
  obtain ⟨η,hη,hBudget⟩ := retained_critical_supported_move_budget L N hL₀ (NeZero.pos N) hc hC
  let K := C₆*(L : ℝ)^3
  let Cη := 1+C*(Real.sqrt N+10*(L : ℝ)^2*K)
  let D := 2*Real.sqrt N*aprioriRegionalCoefficient L N B 1
  let B₅ := K+D*(Cη+K)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hCη : 0 ≤ Cη := by dsimp only [Cη]; positivity
  have hD : 0 ≤ D := by unfold D aprioriRegionalCoefficient; positivity
  have hB₅ : 0 ≤ B₅ := by dsimp only [B₅]; positivity
  refine ⟨η,B₅,hη,hB₅,?_⟩
  intro S hSL hRM hRM' ΩD Z hWide hCollar m₁ R₁ hZ U A α α' b r hα hα' hαs hb hr hU hBase
    V W P ρ hGreen hA hGauge hCrit hAn hρs
  let β := Real.sqrt N*α+10*((S.L : ℝ)^2*ρ)
  let u := α+C*β
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; positivity
  obtain ⟨hαs',hρs',hβc,huS,hρSmall,hQuad⟩ := hBudget α ρ hα hρ hαs hρs
  have hV := retained_plaquette_extension_gauge S Z U hU
  have hVW : W ⊆ Z := retained_plaquette_neighbourhood_contains_support S m₁ R₁ ΩD Z hZ
  have hP (j : ℕ) (hj : j ≤ S.k) :
      BlockHolonomies.PlaqBoundHS V (Z ∩ S.toDomSeq.Ω j) (α*(a0 S/sp S.L S.k j)^2) := by
    intro μ ν x hx
    have hz : LatticePaths.PlaqIn Z μ ν x := ⟨hx.1.1,hx.2.1.1,hx.2.2.1.1,hx.2.2.2.1⟩
    rw [retained_plaquette_extension_agree S Z U hz]
    exact (hBase j hj).1 μ ν x hx
  have hρsL : (S.L : ℝ)^2*ρ ≤ 1/512 := by rw [hSL]; exact hρs'
  have hβc' : β ≤ c := by dsimp only [β]; rw [hSL]; exact hβc
  have hBmove := hMoved S hSL hRM W Z hCollar hVW V A α ρ hV hA hα hρ hAn hP hαs' hρsL hβc' hCrit
  have hβ : 0 ≤ β := by dsimp only [β]; positivity
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have hBaseU : RetainedBaseFieldBounds (S := S) hG Z U u :=
    plaquette_base_bounds_mono hG Z U (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hC) hβ)) hBase
  have hBaseV : RetainedBaseFieldBounds (S := S) hG Z (AverageHolo.moveC V (aC S • A)) u :=
    plaquette_base_bounds_mono hG Z (AverageHolo.moveC V (aC S • A)) (le_add_of_nonneg_left hα) hBmove
  have huS' : u ≤ 1/(48*Real.sqrt N) := by dsimp only [u,β]; rw [hSL]; exact huS
  have hNorm := retained_critical_supported_three_norms hG hGc hconn ΩD hWide hRM hRM'
    Z hZ U A hu hρ hr huS' hρSmall hQuad hU hBaseU
    (fun μ x => G.lie_subset_lieC (hA μ x)) hGauge hGreen hBaseV hAn
  have hρB : ρ ≤ K*(α+b) := by
    have hLone : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Nat.one_le_of_lt hL₀)
    have h := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hb (one_le_pow₀ hLone : 1 ≤ (L : ℝ)^3)) hC₆
    unfold ρ K
    rw [hSL]
    nlinarith only [h]
  have hαb : α ≤ α+b := le_add_of_nonneg_right hb
  have hβB : β ≤ (Real.sqrt N+10*(L : ℝ)^2*K)*(α+b) := by
    have h := add_le_add (mul_le_mul_of_nonneg_left hαb (Real.sqrt_nonneg N))
      (mul_le_mul_of_nonneg_left hρB (by positivity : 0 ≤ 10*(L : ℝ)^2))
    dsimp only [β]
    rw [hSL]
    linarith only [h]
  have huB : u ≤ Cη*(α+b) := by
    have h := add_le_add hαb (mul_le_mul_of_nonneg_left hβB (zero_le_one.trans hC))
    unfold u Cη
    linarith only [h]
  have hFinal : ρ+D*(u+ρ) ≤ B₅*(α'+b) := by
    calc
      _ ≤ K*(α+b)+D*(Cη*(α+b)+K*(α+b)) :=
        add_le_add hρB (mul_le_mul_of_nonneg_left (add_le_add huB hρB) hD)
      _ = B₅*(α+b) := by dsimp only [B₅]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hα' le_rfl) hB₅
  have hD' : D = 2*Real.sqrt N*aprioriRegionalCoefficient S.L N B 1 := by unfold D; rw [hSL]
  apply hNorm.trans
  rw [hD'] at hFinal
  convert hFinal using 1 <;> ring

end

end CoreLean.RetainedVariational
