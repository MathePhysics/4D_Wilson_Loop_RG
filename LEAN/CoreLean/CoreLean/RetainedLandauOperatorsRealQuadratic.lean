import CoreLean.PairDirichletQuadraticAnalytic
import CoreLean.QLie

/-! Reality of second derivatives along real averaging rays. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete Filter Asymptotics
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

set_option maxHeartbeats 1300000 in
-- Divide the second Taylor remainder by the square of the real parameter.
private theorem iteratedDeriv_two_mem_lie_real_ray (hG : G.LieInput) (hGc : IsClosed G.mats)
    {g : ℂ → Mat} (hAn : AnalyticAt ℂ g 0)
    (hReal : ∀ᶠ t : ℝ in 𝓝 0, g (t : ℂ) ∈ G.lie) :
    iteratedDeriv 2 g 0 ∈ G.lie := by
  have hSub (X Y : Mat) (hX : X ∈ G.lie) (hY : Y ∈ G.lie) : X - Y ∈ G.lie := by
    simpa only [sub_eq_add_neg] using hG.add_mem X hX (-Y) (G.neg_mem_lie hY)
  have h0 : g 0 ∈ G.lie := by simpa using hReal.self_of_nhds
  have h1 : deriv g 0 ∈ G.lie := by
    have h := QLie.fderiv_mem_real g (GaugeGroup.isClosed_lie hGc) G.zero_mem_lie
      (fun X hX Y hY => hSub X Y hX hY) (fun r X hX => G.smul_mem_lie hX r) (1 : ℂ)
      (by simpa only [smul_eq_mul, mul_one] using hReal)
    rwa [fderiv_apply_one_eq_deriv] at h
  obtain ⟨H, hH, hTaylor⟩ := hAn.exists_eventuallyEq_sum_add_pow_mul 3
  let D := iteratedDeriv 2 g 0
  let X : Mat := (2 : ℂ)⁻¹ • D
  have hLift : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using
      ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
  have hReal' : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), X + (t : ℂ) • H (t : ℂ) ∈ G.lie := by
    filter_upwards [nhdsWithin_le_nhds hReal, hLift.eventually hTaylor, self_mem_nhdsWithin] with t ht hT ht₀
    have ht' : t ≠ 0 := ht₀
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht'
    have hRem : g (t : ℂ) - g 0 - (t : ℂ) • deriv g 0 ∈ G.lie :=
      hSub _ _ (hSub _ _ ht h0) (G.smul_mem_lie h1 t)
    have hDiv := G.smul_mem_lie hRem (t ^ 2)⁻¹
    have hT' : g (t : ℂ) = g 0 + (t : ℂ) • deriv g 0 +
        ((t : ℂ) ^ 2 / 2) • D + (t : ℂ) ^ 3 • H (t : ℂ) := by
      simpa [Finset.sum_range_succ, Nat.factorial, iteratedDeriv_one, D] using hT
    have hEq : (((t ^ 2)⁻¹ : ℝ) : ℂ) • (g (t : ℂ) - g 0 - (t : ℂ) • deriv g 0) =
        X + (t : ℂ) • H (t : ℂ) := by
      rw [hT']
      simp only [Complex.ofReal_inv, Complex.ofReal_pow, X]
      have h₁ : ((t : ℂ) ^ 2)⁻¹ * ((t : ℂ) ^ 2 / 2) = (2 : ℂ)⁻¹ := by
        field_simp
      have h₂ : ((t : ℂ) ^ 2)⁻¹ * (t : ℂ) ^ 3 = (t : ℂ) := by
        field_simp
      have hRemEq : g 0 + (t : ℂ) • deriv g 0 + ((t : ℂ) ^ 2 / 2) • D +
          (t : ℂ) ^ 3 • H (t : ℂ) - g 0 - (t : ℂ) • deriv g 0 =
          ((t : ℂ) ^ 2 / 2) • D + (t : ℂ) ^ 3 • H (t : ℂ) := by abel
      rw [hRemEq, smul_add, smul_smul, smul_smul, h₁, h₂]
    exact hEq ▸ hDiv
  have hK : Tendsto (fun t : ℝ => X + (t : ℂ) • H (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝 X) := by
    have h := Filter.Tendsto.const_add X (hLift.smul (hH.continuousAt.tendsto.comp hLift))
    simpa only [zero_smul, add_zero, Function.comp_apply] using h
  have hX := (GaugeGroup.isClosed_lie hGc).mem_of_tendsto hK hReal'
  have hD := G.smul_mem_lie hX 2
  simpa [X, smul_smul] using hD

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2100000 in
-- Identify the real-ray coefficient with the iterated complex Fréchet derivative.
/-- A quadratic coefficient of the supported average is real on real
Lie forms whenever the nonlinear remainder is real along the real
lines through zero. -/
theorem retained_landau_C2_mem_lie_of_real_rays (hG : G.LieInput) (hGc : IsClosed G.mats)
    (V : Config N (SequenceAverages.N0 S)) (c : LBond S)
    (hAn : AnalyticAt ℂ (remMap S (fun _ => True) logM V c) 0)
    (hReal : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) →
      ∀ᶠ t : ℝ in 𝓝 0, remMap S (fun _ => True) logM V c ((t : ℂ) • A) ∈ G.lie)
    (A B : Forms) (hA : ∀ i x, A i x ∈ G.lie) (hB : ∀ i x, B i x ∈ G.lie) :
    C2 S (fun _ => True) logM V A B c ∈ G.lie := by
  let F := remMap S (fun _ => True) logM V c
  let Q := C2 S (fun _ => True) logM V
  have hDiag (X : Forms) (hX : ∀ i x, X i x ∈ G.lie) : Q X X c ∈ G.lie := by
    let g (s : ℂ) := F (s • X)
    have hg : AnalyticAt ℂ g 0 := by
      have hX₀ : AnalyticAt ℂ (fun s : ℂ => s • X) 0 := analyticAt_id.smul analyticAt_const
      exact hAn.comp_of_eq hX₀ (zero_smul ℂ X)
    have hReal' : ∀ᶠ t : ℝ in 𝓝 0, g (t : ℂ) ∈ G.lie := hReal X hX
    have h₂Real := iteratedDeriv_two_mem_lie_real_ray hG hGc hg hReal'
    have hG' : deriv g =ᶠ[𝓝 (0 : ℂ)] fun s => fderiv ℂ F (s • X) X := by
      have hDiff : ∀ᶠ p in 𝓝 (0 : Forms), DifferentiableAt ℂ F p :=
        hAn.eventually_analyticAt.mono (fun _ h => h.differentiableAt)
      have hLin : Tendsto (fun s : ℂ => s • X) (𝓝 0) (𝓝 0) := by
        have hc : Continuous (fun s : ℂ => s • X) := continuous_id.smul continuous_const
        simpa only [zero_smul] using hc.tendsto (0 : ℂ)
      filter_upwards [hLin.eventually hDiff] with s hs
      have hc : HasDerivAt (fun t : ℂ => t • X) X s := by
        simpa using (hasDerivAt_id s).smul_const X
      exact (hs.hasFDerivAt.comp_hasDerivAt s hc).deriv
    have hDL : HasDerivAt (fun s : ℂ => fderiv ℂ F (s • X)) ((fderiv ℂ (fderiv ℂ F) 0) X) 0 := by
      have hc : HasDerivAt (fun t : ℂ => t • X) X 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).smul_const X
      exact hAn.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (zero_smul ℂ X).symm
    have hEval : HasDerivAt (fun s : ℂ => fderiv ℂ F (s • X) X)
        ((fderiv ℂ (fderiv ℂ F) 0) X X) 0 := by
      simpa only [map_zero, add_zero] using hDL.clm_apply (hasDerivAt_const (0 : ℂ) X)
    have hEq : iteratedDeriv 2 g 0 = (fderiv ℂ (fderiv ℂ F) 0) X X := by
      change iteratedDeriv (1+1) g 0 = _
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact hG'.deriv.self_of_nhds.trans hEval.deriv
    rw [hEq] at h₂Real
    change (↑(2 * c.ac) : ℂ)⁻¹ • (fderiv ℂ (fderiv ℂ F) 0) X X ∈ G.lie
    exact_mod_cast G.smul_mem_lie h₂Real (2 * c.ac)⁻¹
  have hAB : ∀ i x, (A + B) i x ∈ G.lie := fun i x => hG.add_mem _ (hA i x) _ (hB i x)
  have hBAS : Q B A c = Q A B c :=
    RemainderLink.C2_symm S _ _ V c hAn.contDiffAt B A
  have hSum := hDiag (A + B) hAB
  have hAA := hDiag A hA
  have hBB := hDiag B hB
  simp only [map_add, LinearMap.add_apply, Pi.add_apply] at hSum
  have hTwo : Q A B c + Q A B c ∈ G.lie := by
    rw [hBAS] at hSum
    have hsub (X Y : Mat) (hX : X ∈ G.lie) (hY : Y ∈ G.lie) : X - Y ∈ G.lie := by
      simpa only [sub_eq_add_neg] using hG.add_mem X hX (-Y) (G.neg_mem_lie hY)
    have h := hsub _ _ (hsub _ _ hSum hAA) hBB
    convert h using 1 <;> abel
  have h := G.smul_mem_lie hTwo (1/2)
  convert h using 1 <;> module

end

end CoreLean.WalkLocal
