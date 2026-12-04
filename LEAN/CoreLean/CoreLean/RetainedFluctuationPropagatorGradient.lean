import CoreLean.RetainedFluctuationPropagatorDivergence

/-! Weighted cutoff estimates for the vector Green responses. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SmallFieldBlocks SFBounds
  ConcretePairing PairConcrete VecUnits Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "a₀" => a0 S
local notation "spacing[" p "]" => (a₀ * aB S p)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "weight[" ρ "," y "," p "]" => Real.exp (ρ * dB S y p)
local notation "Green[" hG "," V "," ΩD "]" =>
  GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)

set_option maxHeartbeats 1800000 in
/-- Weighted cutoff bound for each signed gradient of a plain vector
Green response, using the physical cutoff kernel bound. -/
theorem retainedFluctuation_vector_plain_weighted_cutoff {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β β₀ ε B₀ Bβ B'₀ B'β c M : ℝ}
    (hP : VectorPhysicalPropagatorClaims hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ r / 8) (hScale : 4 * Real.log S.L ≤ (r / 8) * RM)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hBβ : 0 ≤ Bβ) (hβ : 0 ≤ β) (hβ₀ : β ≤ β₀)
    (hβ₁ : β ≤ 1) (base y : Bp S)
    (hSum : (∑ p : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S y p))) ≤ c)
    (f : Forms) (hM : 0 ≤ M) (hfG : ∀ i x, f i x ∈ G.lieC)
    (hf : ∀ p : Bp S, ∀ i x, x ∈ block[p] →
      weight[ρ,p,base] * ‖f i x‖ ≤ spacing[p] ^ (-3 : ℝ) * M) (b : Bool) (i κ : Fin 4) :
    let Z := 2 ^ 15 * (S.L : ℝ)^2
    weight[ρ,y,base] * scalarCutoffNorm V y β (determiningCutoff y)
      (vectorSignedDiff b (aC S) V κ (Green[hG,V,ΩD] f) i) ≤
        (S.L : ℝ) ^ (4 : ℝ) * (Bβ * (1 + Z)) * c * spacing[y] ^ (-2 : ℝ) * M := by
  intro Z
  let T : Forms →ₗ[ℂ] Scalars := LinearMap.proj i ∘ₗ
    vectorSignedDiff b (aC S) V κ ∘ₗ Green[hG,V,ΩD]
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hζ : BlockHolderCutoff S y β (determiningCutoff y) 1 Z :=
    determiningCutoff_holder hRM y hβ hβ₁
  have hCut := weighted_scalar_cutoff_holder_of_blocks hG T y base (determiningCutoff y)
    (σ := -3) (q := 1) hr hρ hρr hScale (by norm_num) hSum
    (mul_nonneg hBβ (add_nonneg zero_le_one hZ)) hM (fun p F A hA _ hSupp hNorm => by
      have h := hP.outputHolder y p β hβ hβ₀ (determiningCutoff y) 1 Z zero_le_one hZ hζ
        b i κ F A hA hSupp hNorm
      convert h using 1
      · rfl
      · rw [Real.rpow_one]
        ring) f hfG hf
  rw [show (-3 : ℝ) + 1 = -2 by norm_num] at hCut
  have hw : 0 < weight[ρ,y,base] := Real.exp_pos _
  rw [mul_comm (weight[ρ,y,base])]
  exact (le_div_iff₀ hw).mp hCut.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2300000 in
/-- Weighted cutoff Hölder bound for the gradient of the vector Green
response to a scalar gradient. The scalar source uses the larger exponent
required by the mixed vector kernel estimate. -/
theorem retainedFluctuation_vector_scalar_gradient_cutoff {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β β₀ ε B₀ Bβ B'₀ B'β c M : ℝ}
    (hP : VectorPhysicalPropagatorClaims hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hρ : 0 ≤ ρ) (hρr : ρ ≤ r / 8) (hScale : 4 * Real.log S.L ≤ (r / 8) * RM)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hB'β : 0 ≤ B'β)
    (hβ : 0 ≤ β) (hβ₀ : β ≤ β₀) (hβ₁ : β ≤ 1) (hβε : β + ε ≤ 1)
    (base y : Bp S)
    (hSum : (∑ p : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S y p))) ≤ c)
    (ψ : Scalars) (hM : 0 ≤ M)
    (hψ : ∀ p : Bp S, weight[ρ,p,base] * scalarCutoffNorm U p (β + ε) (determiningCutoff p) ψ ≤
      spacing[p] ^ (-2 : ℝ) * M) (b : Bool) (i κ : Fin 4) :
    let Z := 2 ^ 15 * (S.L : ℝ)^2
    let v := Green[hG,V,ΩD] (D0L (aC S) V ψ)
    weight[ρ,y,base] * scalarCutoffNorm V y β (determiningCutoff y)
      (vectorSignedDiff b (aC S) V κ v i) ≤
      (S.L : ℝ) ^ (4 : ℝ) * (2 * B'β * (1 + Z)) * c * spacing[y] ^ (-2 : ℝ) * M := by
  intro Z v
  let w (p : Bp S) := weight[ρ,p,base]
  let Λ (p : Bp S) := spacing[p] ^ (-2 : ℝ) * M / w p
  let ψp (p : Bp S) := hmulL (determiningCutoff p) ψ
  let J (p : Bp S) := scalarGradientSource (ψp p)
  let vp (p : Bp S) := Green[hG,V,ΩD] (D0L (aC S) V (ψp p))
  let g (p : Bp S) := vectorSignedDiff b (aC S) V κ (vp p) i
  have hw (p : Bp S) : 0 < w p := Real.exp_pos _
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hΛ (p : Bp S) : 0 ≤ Λ p := by
    dsimp only [Λ]
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (mul_pos (a0_pos S) (aB_pos S p)).le _) hM)
      (hw p).le
  have hCut (p : Bp S) : holderNorm S.L (S.toDomSeq.sc p.1) U (β + ε)
      (fun (_ : Unit) => ψp p) + ‖ψp p‖ ≤ Λ p :=
    (le_div_iff₀ (hw p)).mpr (by rw [mul_comm]; exact hψ p)
  have hSup (p : Bp S) (ν j : Fin 4) (z : Fine) : ‖J p ν j z‖ ≤ Λ p := by
    by_cases h : ν = j
    · have hn := (le_add_of_nonneg_left holderNorm_nonneg).trans (hCut p)
      simpa only [J, scalarGradientSource, h, ite_eq_left] using (norm_le_pi_norm (ψp p) z).trans hn
    · simp [J, scalarGradientSource, h, hΛ p]
  have hSupp (p : Bp S) (ν j : Fin 4) (z : Fine) (hz : aB S p ≤ (Blocks.dinf z p.1 : ℝ)) :
      J p ν j z = 0 := by
    have h := (determiningCutoff_holder hRM p (β := 0) le_rfl (by norm_num)).supported z
      (by dsimp only [aB] at hz; exact_mod_cast hz)
    by_cases hν : ν = j
    · change (scalarGradientSource (ψp p) ν j) z = 0
      simp [scalarGradientSource, hν, ψp, hmulL, hmul, h]
    · simp [J, scalarGradientSource, hν]
  have hHold (p : Bp S) (ν j : Fin 4) : holderNorm S.L (S.toDomSeq.sc p.1) U (β + ε)
      (fun (_ : Unit) => J p ν j) ≤ Λ p := by
    by_cases h : ν = j
    · simpa only [J, scalarGradientSource, h, ite_eq_left] using
        (le_add_of_nonneg_right (norm_nonneg (ψp p))).trans (hCut p)
    · refine (holderNorm_le_iff (hΛ p)).mpr fun _ z z' γ hne hd hp => ?_
      simp [J, scalarGradientSource, h, Ad, hΛ p]
  have hVsource (p : Bp S) :
      Green[hG,V,ΩD] (physicalVectorDivergence true (aC S) V (J p)) = vp p := by
    change Green[hG,V,ΩD] (physicalVectorDivergence true (a₀ : ℂ) V (scalarGradientSource (ψp p))) = _
    rw [scalarGradientSource_divergence]
  let C := 2 * B'β * (1 + Z)
  have hRows (p : Bp S) : scalarCutoffNorm V y β (determiningCutoff y) (g p) ≤
      C * spacing[y] ^ (0 : ℝ) * Real.exp (-(r * dB S y p)) * Λ p := by
    have hζ := determiningCutoff_holder hRM y hβ hβ₁
    have h := (hP.sourceHolder y p β hβ hβ₀ (determiningCutoff y) 1 Z zero_le_one hZ hζ
      b true i κ (J p) (Λ p) (hΛ p) (hSupp p) (hSup p)).2 hβε (Λ p) (hΛ p) (hHold p)
    rw [hVsource p] at h
    exact h.1.trans_eq (by dsimp only [C]; rw [Real.rpow_zero]; ring)
  have hSplit : ∑ p : Bp S, ψp p = ψ := by
    funext z
    rw [Finset.sum_apply]
    change (∑ p : Bp S, ((determiningCutoff p z : ℝ) : ℂ) • ψ z) = ψ z
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, determiningCutoff_sum, Complex.ofReal_one, one_smul]
  have hVsplit : v = ∑ p : Bp S, vp p := by
    change Green[hG,V,ΩD] (D0L (aC S) V ψ) = _
    conv_lhs => rw [← hSplit, map_sum, map_sum]
  have hGsplit : vectorSignedDiff b (aC S) V κ v i = ∑ p : Bp S, g p := by
    rw [hVsplit, map_sum, Finset.sum_apply]
  have hWeighted : ∀ p, w p * Λ p ≤ spacing[p] ^ (-2 : ℝ) * M := by
    intro p
    dsimp only [Λ]
    field_simp [(hw p).ne'] <;> rfl
  have hNorm : scalarCutoffNorm V y β (determiningCutoff y) (∑ p : Bp S, g p) ≤
      ∑ p : Bp S, C * spacing[y] ^ (0 : ℝ) * Real.exp (-(r * dB S y p)) * Λ p :=
    (retainedFluctuation_scalarCutoffNorm_sum_le V y β _ Finset.univ g).trans
      (Finset.sum_le_sum fun p _ => hRows p)
  rw [hGsplit]
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have h := retained_block_weighted_sum y base Λ hρ hρr hScale (by norm_num : |(-2 : ℝ)| ≤ 4)
    hSum hC hM hΛ hWeighted hNorm
  simpa only [add_zero, C] using h

set_option maxRecDepth 4096 in
/-- The plain vector cutoff estimate for arbitrary matrix-valued sources,
using the full-lattice Lie projection absorbed by the supported inverse. -/
theorem retainedFluctuation_vector_plain_weighted_cutoff_any {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β β₀ ε B₀ Bβ B'₀ B'β c M : ℝ}
    (hP : VectorPhysicalPropagatorClaims hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ r / 8) (hScale : 4 * Real.log S.L ≤ (r / 8) * RM)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hBβ : 0 ≤ Bβ) (hβ : 0 ≤ β) (hβ₀ : β ≤ β₀)
    (hβ₁ : β ≤ 1) (base y : Bp S)
    (hSum : (∑ p : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S y p))) ≤ c)
    (f : Forms) (hM : 0 ≤ M)
    (hf : ∀ p : Bp S, ∀ i x, x ∈ block[p] →
      weight[ρ,p,base] * ‖f i x‖ ≤ spacing[p] ^ (-3 : ℝ) * M) (b : Bool) (i κ : Fin 4) :
    let Z := 2 ^ 15 * (S.L : ℝ)^2
    weight[ρ,y,base] * scalarCutoffNorm V y β (determiningCutoff y)
      (vectorSignedDiff b (aC S) V κ (Green[hG,V,ΩD] f) i) ≤
        (S.L : ℝ) ^ (4 : ℝ) * (Bβ * (1 + Z)) * c * spacing[y] ^ (-2 : ℝ) *
          (Real.sqrt N * M) := by
  intro Z
  let D := S.ef ⁻¹' ΩD
  let Δ := DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S)
  let P := piF1 hG D
  let P' : Module.End ℂ Forms := piF1 hG Set.univ
  have hEq : Green[hG,V,ΩD] (P' f) = Green[hG,V,ΩD] f := by
    change CompressedInverse.cinv P Δ (P' f) = CompressedInverse.cinv P Δ f
    rw [← CompressedInverse.cinv_P (T := Δ) (piF1_idem hG D) (P' f), piF1_D_univ,
      CompressedInverse.cinv_P (T := Δ) (piF1_idem hG D)]
  rw [← hEq]
  refine retainedFluctuation_vector_plain_weighted_cutoff hG hP hr hρ hρr hScale hRM hBβ
    hβ hβ₀ hβ₁ base y hSum (P' f) (mul_nonneg (Real.sqrt_nonneg _) hM)
    (QLieC.piF1_mem hG Set.univ f) ?_ b i κ
  intro p j x hx
  have hProj : ‖P' f j x‖ ≤ Real.sqrt N * ‖f j x‖ := by
    change ‖piF1 hG Set.univ f j x‖ ≤ _
    rw [piF1_univ_apply S hG]
    exact opNorm_proj_le hG _
  calc
    _ ≤ weight[ρ,p,base] * (Real.sqrt N * ‖f j x‖) :=
      mul_le_mul_of_nonneg_left hProj (Real.exp_pos _).le
    _ = Real.sqrt N * (weight[ρ,p,base] * ‖f j x‖) := by ring
    _ ≤ Real.sqrt N * (spacing[p] ^ (-3 : ℝ) * M) :=
      mul_le_mul_of_nonneg_left (hf p j x hx) (Real.sqrt_nonneg _)
    _ = _ := by ring

end

end CoreLean.WalkLocal
