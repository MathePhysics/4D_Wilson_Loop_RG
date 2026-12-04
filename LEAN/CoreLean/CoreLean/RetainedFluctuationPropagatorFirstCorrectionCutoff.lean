import CoreLean.RetainedFluctuationPropagatorGradientAssembly

/-! The cutoff estimate of the first-order Landau response. -/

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
set_option maxHeartbeats 4400000 in
/-- The first-order vector correction gains the local gradient Hölder
bound from its weighted value source and scalar potential. -/
theorem retainedFluctuation_first_order_cutoff {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β β₀ ε B₀ Bβ B'₀ B'β c C M γ α : ℝ}
    (hP : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hUnit : RetainedPropagatorInvertible hG ΩD V)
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
    (A J : Forms) (hM : 0 ≤ M) (hγ : 0 ≤ γ)
    (hV : ∀ i x, V i x ∈ G.complexified)
    (hA : ∀ i x, A i x ∈ G.lieC) (hJ : ∀ i x, J i x ∈ G.lieC) (base y : Bp S)
    (hAw : ∀ p : Bp S, ∀ i x, x ∈ block[p] →
      weight[ρ,p,base] * spacing[p] * ‖A i x‖ ≤ M)
    (hForward : ∀ p : Bp S, ∀ i x, x ∈ block[p] →
      weight[ρ,p,base] * ‖Dfw (aC S) V i (A i) x‖ ≤ spacing[p] ^ (-2 : ℤ) * M)
    (hJw : ∀ p : Bp S, ∀ i x, x ∈ block[p] → spacing[p]^3 * ‖J i x‖ ≤ γ)
    (b : Bool) (i κ : Fin 4) :
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let u := Green[hG,V,ΩD] (dirichletDeltaPi S hG d A)
    let L₄ := (S.L : ℝ) ^ (4 : ℝ) * c
    let B := L₄ * B₀
    let Z := 2 ^ 15 * (S.L : ℝ)^2
    let H := L₄ * (Bβ * (1 + Z))
    let E := Real.exp (ρ * (8 * S.L + 2))
    let Bcut := (1 + C * Z) * (S.L : ℝ)^2 + 1 * C^2 * (S.L : ℝ)^3
    let Dg := 4 * C * (S.L : ℝ)^2 * Real.exp ((2 * (Real.log S.L / RM) + ρ) * (S.L + 4))
    let F := 1 + B * (1 + B) * Dg
    let Kψ := (1 + 12 * (S.L : ℝ) * α) * (E * Bcut * (B + 2 * B^2) + H) * (24 * F)
    let K := (H * (Real.sqrt N * (6 * F)) + L₄ * (2 * B'β * (1 + Z)) * Kψ) / 2
    weight[ρ,y,base] * scalarCutoffNorm V y β (determiningCutoff y)
      (vectorSignedDiff b (aC S) V κ u i) ≤ spacing[y] ^ (-2 : ℝ) * (K * γ * M) := by
  intro d u L₄ B Z H E Bcut Dg F Kψ K
  let l := dirichletGaugeFunction S hG d A
  let ψ := RsD S hG d.inN d.log V 1 d.ΩD (Gp S hG d.inN d.log V 1 d.ΩD (currentVertexSource S d A l))
  let m := mVert (aC S) V J l
  let u₀ := Green[hG,V,ΩD] m
  let u₁ := Green[hG,V,ΩD] (D0L (aC S) V ψ)
  let cutoff := scalarCutoffNorm V y β (determiningCutoff y)
  let T := LinearMap.proj i ∘ₗ vectorSignedDiff b (aC S) V κ
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hSum y)
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hF : 0 ≤ F := by dsimp only [F, B, L₄, Dg]; positivity
  have hKψ : 0 ≤ Kψ := by dsimp only [Kψ, E, Bcut, B, H, L₄]; positivity
  have hMψ : 0 ≤ Kψ * (γ * M) := by positivity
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
  have hSources (p : Bp S) := retained_dirichlet_current_vertex_weighted_bounds hG hP hr hρ hρr
    hScale hSum hRM hTrans hC hB₀ hBβ hβ' hβε₀ hβε₁ p base (determiningCutoff p) zero_le_one
    hZ (determiningCutoff_holder hRM p hβ' hβε₁) A J hM hM hγ hV hA hJ hAw hForward hJw
  have hm (p : Bp S) (j : Fin 4) (x : Fine) (hx : x ∈ block[p]) :
      weight[ρ,p,base] * ‖m j x‖ ≤ spacing[p] ^ (-3 : ℝ) * (6 * F * (γ * M)) := by
    refine ((hSources y).2 p j x hx).trans_eq ?_
    rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    dsimp only [F, B, Dg, L₄]
    ring
  have hψ (p : Bp S) : weight[ρ,p,base] * scalarCutoffNorm U p (β + ε) (determiningCutoff p) ψ ≤
      spacing[p] ^ (-2 : ℝ) * (Kψ * (γ * M)) := by
    let w := weight[ρ,p,base]
    let Ft := 1 + 12 * (S.L : ℝ) * α
    have hw : 0 < w := Real.exp_pos _
    have hFt : 0 ≤ Ft := by dsimp only [Ft]; positivity
    have hCompare := scalarCutoffNorm_background_le G hWide hRM' U hU X hα hαs hReg p hβε₁
      (determiningCutoff p) (determiningCutoff_holder hRM p hβ' hβε₁) ψ
    rw [← hMove] at hCompare
    change scalarCutoffNorm U p (β + ε) (determiningCutoff p) ψ ≤
      Ft * scalarCutoffNorm V p (β + ε) (determiningCutoff p) ψ at hCompare
    have hPhys := (hSources p).1
    let Mv := 24 * γ * (M + B * (1 + B) * (Dg * M))
    let Q := E * Bcut * (B * Mv + B^2 * (Mv + Mv)) + H * Mv
    have hQ : scalarCutoffNorm V p (β + ε) (determiningCutoff p) ψ ≤
        (spacing[p] ^ (-2 : ℤ) / w) * Q := by
      refine hPhys.trans_eq ?_
      dsimp only [Mv, Q, E, Bcut, H, B, Dg, L₄, w]
      ring
    calc
      _ ≤ w * (Ft * ((spacing[p] ^ (-2 : ℤ) / w) * Q)) :=
        mul_le_mul_of_nonneg_left (hCompare.trans (mul_le_mul_of_nonneg_left hQ hFt)) hw.le
      _ = _ := by
        rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
        dsimp only [Kψ, Q, Mv, F]
        field_simp [hw.ne']
        <;> ring
  have h₀ := retainedFluctuation_vector_plain_weighted_cutoff_any hG hP.vector hr hρ hρ' hScale'
    hRM hBβ hβ hβ₀ hβ₁ base y (hSum' y) m (by positivity) hm b i κ
  have h₁ := retainedFluctuation_vector_scalar_gradient_cutoff hG hP.vector hρ hρ' hScale'
    hRM hB'β hβ hβ₀ hβ₁ hβε₁ base y (hSum' y) ψ hMψ hψ b i κ
  have hSplit : (2 : ℂ) • T u = T u₀ + T u₁ := by
    have h := dirichletDeltaPi_current_vertex S hG d hUnit.1 hUnit.2.1 A
    change (2 : ℂ) • dirichletDeltaPi S hG d A = m + D0L (aC S) V ψ at h
    have he := congrArg (fun A : Forms => T (Green[hG,V,ΩD] A)) h
    simpa only [map_smul, map_add] using he
  have he : T u = (2 : ℂ)⁻¹ • (T u₀ + T u₁) := by
    rw [← hSplit, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  change weight[ρ,y,base] * cutoff (T u) ≤ _
  rw [he]
  have hw : 0 ≤ weight[ρ,y,base] := (Real.exp_pos _).le
  have hMul := retainedFluctuation_cutoffNorm_smul_le V y β (determiningCutoff y)
    (2 : ℂ)⁻¹ (T u₀ + T u₁)
  rw [norm_inv, Complex.norm_ofNat] at hMul
  calc
    _ ≤ weight[ρ,y,base] * ((2 : ℝ)⁻¹ * cutoff (T u₀ + T u₁)) :=
      mul_le_mul_of_nonneg_left hMul hw
    _ ≤ (2 : ℝ)⁻¹ * (weight[ρ,y,base] * cutoff (T u₀) + weight[ρ,y,base] * cutoff (T u₁)) := by
      rw [← mul_add, mul_left_comm]
      gcongr
      exact retainedFluctuation_cutoffNorm_add_le V y β _ _ _
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (add_le_add h₀ h₁) (by norm_num)).trans_eq ?_
      dsimp only [K, H, L₄, Z]
      ring

end

end CoreLean.WalkLocal
