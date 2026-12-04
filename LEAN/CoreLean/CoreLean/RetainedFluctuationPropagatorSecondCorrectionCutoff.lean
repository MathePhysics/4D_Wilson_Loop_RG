import CoreLean.RetainedFluctuationPropagatorGradientAssembly

/-! Cutoff estimates for the projected quadratic Landau response. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SmallFieldBlocks SFBounds
  ConcretePairing PairConcrete VecUnits Transports CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "a₀" => a0 S
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "spacing[" p "]" => (a₀ * aB S p)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "weight[" ρ "," y "," p "]" => Real.exp (ρ * dB S y p)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1
local notation "Green[" hG "," V "," ΩD "]" =>
  GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4300000 in
/-- Cutoff Hölder gain for the vector response to the transposed
gauge projection of a weighted source of order minus three. -/
theorem retainedFluctuation_PcalT_cutoff {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β β₀ ε B₀ Bβ B'₀ B'β c C M α : ℝ}
    (hP : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ (r / 2) / 8)
    (hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hTrans : ∀ p : Bp S, VectorBlockTransports S V p C)
    (hC : 1 ≤ C) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'β : 0 ≤ B'β)
    (hε : 0 ≤ ε) (hβ : 0 ≤ β) (hβε₀ : β + ε ≤ β₀) (hβε₁ : β + ε ≤ 1)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hU : LatticeKappa.IsGField G U)
    (X : Forms) (hα : 0 ≤ α) (hαs : 32 * (S.L : ℝ) * α ≤ 1)
    (hReg : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α)
    (hMove : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X))
    (A J : Forms) (hM : 0 ≤ M) (hLie : ∀ i x, A i x ∈ G.lieC) (base y : Bp S)
    (hA : ∀ p : Bp S, ∀ i x, x ∈ block[p] →
      weight[ρ,p,base] * ‖A i x‖ ≤ spacing[p] ^ (-3 : ℤ) * M) (b : Bool) (i κ : Fin 4) :
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let u := Green[hG,V,ΩD] (dirichletPcalT hG d A)
    let L₄ := (S.L : ℝ) ^ (4 : ℝ) * c
    let B := L₄ * B₀
    let Z := 2 ^ 15 * (S.L : ℝ)^2
    let H := L₄ * (Bβ * (1 + Z))
    let E := Real.exp (ρ * (8 * S.L + 2))
    let Bcut := (1 + C * Z) * (S.L : ℝ)^2 + 1 * C^2 * (S.L : ℝ)^3
    let Kψ := (1 + 12 * (S.L : ℝ) * α) * (E * Bcut * B^2 + H)
    let K := H + L₄ * (2 * B'β * (1 + Z)) * Kψ
    weight[ρ,y,base] * scalarCutoffNorm V y β (determiningCutoff y)
      (vectorSignedDiff b (aC S) V κ u i) ≤ spacing[y] ^ (-2 : ℝ) * (K * M) := by
  intro d u L₄ B Z H E Bcut Kψ K
  let ψ := RsD S hG d.inN d.log V 1 d.ΩD
    (Gp S hG d.inN d.log V 1 d.ΩD (Ds1L (aC S) V A))
  let u₀ := Green[hG,V,ΩD] A
  let u₁ := Green[hG,V,ΩD] (D0L (aC S) V ψ)
  let cutoff := scalarCutoffNorm V y β (determiningCutoff y)
  let T := LinearMap.proj i ∘ₗ vectorSignedDiff b (aC S) V κ
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hSum y)
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hKψ : 0 ≤ Kψ := by dsimp only [Kψ, E, Bcut, B, H, L₄]; positivity
  have hRM' : 3 * (S.L : ℝ) ≤ RM := by
    have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    nlinarith only [hRM, hL]
  have hρ' : ρ ≤ r / 8 := hρr.trans (by linarith)
  have hScale' : 4 * Real.log S.L ≤ (r / 8) * RM :=
    hScale.trans (mul_le_mul_of_nonneg_right (by linarith) S.RMS_pos.le)
  have hSum' (p : Bp S) : (∑ q : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S p q))) ≤ c := by
    refine (Finset.sum_le_sum fun q _ => ?_).trans (hSum p)
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (dB_nonneg S p q)))
  have hβ' : 0 ≤ β + ε := add_nonneg hβ hε
  have hβ₀ : β ≤ β₀ := (le_add_of_nonneg_right hε).trans hβε₀
  have hβ₁ : β ≤ 1 := (le_add_of_nonneg_right hε).trans hβε₁
  have hψ (p : Bp S) : weight[ρ,p,base] * scalarCutoffNorm U p (β + ε) (determiningCutoff p) ψ ≤
      spacing[p] ^ (-2 : ℝ) * (Kψ * M) := by
    let w := weight[ρ,p,base]
    let Ft := 1 + 12 * (S.L : ℝ) * α
    have hw : 0 < w := Real.exp_pos _
    have hFt : 0 ≤ Ft := by dsimp only [Ft]; positivity
    have hζ := determiningCutoff_holder hRM p hβ' hβε₁
    have hCompare := scalarCutoffNorm_background_le G hWide hRM' U hU X hα hαs hReg p hβε₁
      (determiningCutoff p) hζ ψ
    rw [← hMove] at hCompare
    change scalarCutoffNorm U p (β + ε) (determiningCutoff p) ψ ≤
      Ft * scalarCutoffNorm V p (β + ε) (determiningCutoff p) ψ at hCompare
    have hScalar := retained_dirichlet_scalar_response_weighted_holder hG hP hr hρ hρr hScale hSum
      hRM hTrans hC hB₀ hBβ hβ' hβε₀ hβε₁ p base (determiningCutoff p) zero_le_one
      hZ hζ 0 A (M₀ := 0) le_rfl hM (fun _ => (GaugeGroup.lieCSubmodule hG).zero_mem)
      hLie (fun q i hi => by simp) hA
    let Q := E * Bcut * (B^2 * M) + H * M
    have hQ : scalarCutoffNorm V p (β + ε) (determiningCutoff p) ψ ≤
        (spacing[p] ^ (-2 : ℤ) / w) * Q := by
      simp only [zero_add, mul_zero, LinearMap.zero_apply, one_mul] at hScalar
      refine hScalar.trans_eq ?_
      dsimp only [Q, E, Bcut, B, H, L₄, w]
      ring
    calc
      _ ≤ w * (Ft * ((spacing[p] ^ (-2 : ℤ) / w) * Q)) :=
        mul_le_mul_of_nonneg_left (hCompare.trans (mul_le_mul_of_nonneg_left hQ hFt)) hw.le
      _ = _ := by
        rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
        dsimp only [Kψ, Q]
        field_simp [hw.ne']
        <;> ring
  have hA' (p : Bp S) (j : Fin 4) (x : Fine) (hx : x ∈ block[p]) :
      weight[ρ,p,base] * ‖A j x‖ ≤ spacing[p] ^ (-3 : ℝ) * M := by
    rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    exact hA p j x hx
  have h₀ := retainedFluctuation_vector_plain_weighted_cutoff hG hP.vector hr hρ hρ' hScale'
    hRM hBβ hβ hβ₀ hβ₁ base y (hSum' y) A hM hLie hA' b i κ
  have h₁ := retainedFluctuation_vector_scalar_gradient_cutoff hG hP.vector hρ hρ' hScale'
    hRM hB'β hβ hβ₀ hβ₁ hβε₁ base y (hSum' y) ψ (mul_nonneg hKψ hM) hψ b i κ
  have hSplit : T u = T u₀ - T u₁ := by
    change T (Green[hG,V,ΩD] (A - D0L (aC S) V ψ)) = _
    rw [map_sub, map_sub]
  have hNeg : cutoff (-T u₁) ≤ cutoff (T u₁) := by
    simpa only [neg_one_smul, norm_neg, norm_one, one_mul] using
      retainedFluctuation_cutoffNorm_smul_le V y β (determiningCutoff y) (-1 : ℂ) (T u₁)
  change weight[ρ,y,base] * cutoff (T u) ≤ _
  rw [hSplit, sub_eq_add_neg]
  calc
    _ ≤ weight[ρ,y,base] * (cutoff (T u₀) + cutoff (T u₁)) :=
      mul_le_mul_of_nonneg_left
        ((retainedFluctuation_cutoffNorm_add_le V y β _ _ _).trans (add_le_add le_rfl hNeg))
        (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_add]
      exact (add_le_add h₀ h₁).trans_eq (by dsimp only [K, H, L₄, Z]; ring)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1700000 in
/-- The actual projected quadratic source has order minus three in the
physical weights and gives the same vector Green response. -/
theorem retainedFluctuation_delta2pi_projected_source {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J A : Forms)
    (hUnit : RetainedPropagatorInvertible hG ΩD V) (hV : ∀ i x, V i x ∈ G.complexified)
    (base : Bp S) {ρ M : ℝ} :
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let F := dirichletDelta2 hG ΩD V J (dirichletPcal hG d A)
    let f := piF1 hG Set.univ F
    (∀ i x, fineAveragingWeight S ρ 3 base x * ‖F i x‖ ≤ M) →
    Green[hG,V,ΩD] (dirichletDelta2pi hG ΩD V J A) = Green[hG,V,ΩD] (dirichletPcalT hG d f) ∧
    (∀ p : Bp S, ∀ i x, x ∈ block[p] →
      weight[ρ,p,base] * ‖f i x‖ ≤ spacing[p] ^ (-3 : ℤ) * (Real.sqrt N * M)) := by
  intro d F f hF
  constructor
  · change Green[hG,V,ΩD] (dirichletPcalT hG d F) =
      Green[hG,V,ΩD] (dirichletPcalT hG d (piF1 hG Set.univ F))
    exact (dirichlet_G_PcalT_compress_source hG d hUnit.1 hUnit.2.1 hUnit.2.2 hV F).symm
  · intro p i x hx
    have hRaw := hF i x
    rw [fineAveragingWeight_eq_of_mem_block hx, Real.rpow_ofNat] at hRaw
    have hProj : ‖f i x‖ ≤ Real.sqrt N * ‖F i x‖ := by
      change ‖piF1 hG Set.univ F i x‖ ≤ _
      rw [piF1_univ_apply S hG]
      exact opNorm_proj_le hG _
    have hs : 0 < spacing[p] := mul_pos (a0_pos S) (aB_pos S p)
    rw [zpow_neg]
    apply (le_inv_mul_iff₀ (pow_pos hs 3)).mpr
    calc
      _ ≤ spacing[p]^3 * (weight[ρ,p,base] * (Real.sqrt N * ‖F i x‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hProj (Real.exp_pos _).le)
          (pow_nonneg hs.le 3)
      _ = Real.sqrt N * (weight[ρ,p,base] * spacing[p]^3 * ‖F i x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hRaw (Real.sqrt_nonneg _)

end

end CoreLean.WalkLocal
