import CoreLean.RetainedFluctuationPropagatorDivergence
import CoreLean.RetainedFluctuationPropagatorBoundsAssembly

/-! The weighted response to the gauge term of the fluctuation projection. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SmallFieldBlocks SFBounds
  ConcretePairing PairConcrete VecUnits Transports CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "a₀" => a0 S
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "spacing[" p "]" => (a₀ * aB S p)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "weight[" ρ "," y "," p "]" => Real.exp (ρ * dB S y p)
local notation "Green[" hG "," V "," ΩD "]" =>
  GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)

set_option maxRecDepth 4096 in
/-- The range of the scalar gauge remainder is supported. -/
theorem retainedFluctuation_RsD_supported {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (ψ : Scalars) :
    let P := piF0 hG (S.ef ⁻¹' ΩD)
    let R := RsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
    P (R ψ) = R ψ := by
  intro P R
  let D := S.ef ⁻¹' ΩD
  let G₀ := Gp S hG (fun _ => True) logM V 1 D
  let Q := Qpseq S (fun _ => True) logM V
  let Qs := QpseqStar S (fun _ => True) logM V
  change P (P ψ - Xop (piB S hG D) G₀ Q Qs ψ) = P ψ - Xop (piB S hG D) G₀ Q Qs ψ
  rw [map_sub, piF0_idem, Xop_apply, (Gp_supp S hG V 1 D (fun _ => True) logM _).1]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3100000 in
/-- The C₇ weighted bound for the actual scalar-remainder correction to
a supported fine response with a backward-gradient cutoff estimate. -/
theorem retainedFluctuation_gauge_term_weighted {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β₀ ε B₀ Bβ B'₀ B'β c C M H α : ℝ}
    (hPhys : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hProj : RetainedProjectionKernelClaims hG V ΩD r B₀)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ (r / 2) / 8)
    (hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hTrans : ∀ p : Bp S, VectorBlockTransports S V p C)
    (hC : 1 ≤ C) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀)
    (hε : 0 ≤ ε) (hε₀ : ε ≤ β₀) (hε₁ : ε ≤ 1) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hU : LatticeKappa.IsGField G U)
    (X : Forms) (hα : 0 ≤ α) (hαs : 32 * (S.L : ℝ) * α ≤ 1)
    (hReg : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α)
    (hMove : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X))
    (J : Forms) (hV : ∀ i x, V i x ∈ G.complexified)
    (base : Bp S) (v : Forms) (hv : piF1 hG (S.ef ⁻¹' ΩD) v = v)
    (hSize : dirichletWeightedFieldNorm V ρ base v ≤ M)
    (hCut : ∀ p : Bp S, ∀ i : Fin 4, weight[ρ,p,base] *
      scalarCutoffNorm V p ε (determiningCutoff p) (vectorSignedDiff false (aC S) V i v i) ≤
        spacing[p] ^ (-2 : ℝ) * H) :
    let F := dirichletG1 hG ΩD V J
    let R := RsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
    let ψ := R (retainedFluctuationDs hG ΩD V v)
    let B := (S.L : ℝ) ^ (4 : ℝ) * B₀ * c
    let Zβ := 2 ^ 15 * (S.L : ℝ)^2
    let Bcut := (1 + C * Zβ) * (S.L : ℝ)^2 + C^2 * (S.L : ℝ)^3
    let Mψ := (1 + 12 * (S.L : ℝ) * α) *
      (4 * H + Real.exp (ρ * (8 * S.L + 2)) * Bcut * (B * (4 * M)))
    (∀ A : Forms, dirichletWeightedFieldNorm V ρ base (F A) ≤
      2 * dirichletWeightedFieldNorm V ρ base (Green[hG,V,ΩD] A)) →
    dirichletWeightedFieldNorm V ρ base (F (retainedFluctuationD hG ΩD V ψ)) ≤
      2 * ((S.L : ℝ) ^ (4 : ℝ) * max (768 * Bβ * (1 + Zβ)) (2 * B'₀) * c) * Mψ := by
  intro F R ψ B Zβ Bcut Mψ hRel
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hSum base)
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hMψ : 0 ≤ Mψ := by dsimp only [Mψ, B, Bcut, Zβ]; positivity
  have hψP : piF0 hG (S.ef ⁻¹' ΩD) ψ = ψ :=
    retainedFluctuation_RsD_supported hG ΩD V (retainedFluctuationDs hG ΩD V v)
  have hρ' : ρ ≤ r / 8 := hρr.trans (by linarith)
  have hScale' : 4 * Real.log S.L ≤ (r / 8) * RM :=
    hScale.trans (mul_le_mul_of_nonneg_right (by linarith) S.RMS_pos.le)
  have hSum' (p : Bp S) : (∑ q : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S p q))) ≤ c := by
    refine (Finset.sum_le_sum fun q _ => ?_).trans (hSum p)
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (dB_nonneg S p q)))
  have hRM' : 3 * (S.L : ℝ) ≤ RM := by
    have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    nlinarith only [hRM, hL]
  have hΨ (p : Bp S) : weight[ρ,p,base] * scalarCutoffNorm U p ε (determiningCutoff p) ψ ≤
      spacing[p] ^ (-2 : ℝ) * Mψ := by
    let Ft := 1 + 12 * (S.L : ℝ) * α
    have hFt : 0 ≤ Ft := by dsimp only [Ft]; positivity
    have hζ := determiningCutoff_holder hRM p hε hε₁
    have hComp := scalarCutoffNorm_background_le G hWide hRM' U hU X hα hαs hReg p hε₁
      (determiningCutoff p) hζ ψ
    rw [← hMove] at hComp
    change scalarCutoffNorm U p ε (determiningCutoff p) ψ ≤
      Ft * scalarCutoffNorm V p ε (determiningCutoff p) ψ at hComp
    have hBound := retainedFluctuation_RDs_cutoff_bound hG ΩD V hV hProj hρ hρr hScale hRM
      hTrans hC hB₀ hε hε₁ hM hSum base v hv hSize hCut p
    calc
      _ ≤ weight[ρ,p,base] * (Ft * scalarCutoffNorm V p ε (determiningCutoff p) ψ) :=
        mul_le_mul_of_nonneg_left hComp (Real.exp_pos _).le
      _ = Ft * (weight[ρ,p,base] * scalarCutoffNorm V p ε (determiningCutoff p) ψ) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hBound hFt).trans_eq (by dsimp only [Mψ, Ft]; ring)
  exact retainedFluctuation_weighted_gradient_response hG J hPhys.vector hρ hρ' hScale'
    hRM (hε.trans hε₀) hBβ hB'₀ hSum' base ψ hψP hMψ hΨ hRel

end

end CoreLean.WalkLocal
