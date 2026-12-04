import CoreLean.DeterminingBlockCutoff
import CoreLean.PairDirichletVertexWeighted

/-! The vector Green response to a covariant scalar gradient. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds SequenceAverages SequenceOperators Transports VecUnits
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Form" => Fine → Mat
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "a₀" => SequenceAverages.a0 S
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" y "]" => (a₀ * aB S y)
local notation "weight[" ρ "," y "," p "]" => Real.exp (ρ * dB S y p)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1
local notation "Green[" hG "," V "," ΩD "]" =>
  GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD) (PairConcrete.aC_ne S)

/-- The diagonal tensor whose forward source contraction is a scalar gradient. -/
def scalarGradientSource (ψ : Form) : Fin 4 → Forms := fun ν i => if ν = i then ψ else 0

/-- The forward signed source contraction of the diagonal scalar tensor
is exactly the physical covariant gradient. -/
theorem scalarGradientSource_divergence (V : Config N (SequenceAverages.N0 S)) (ψ : Form) :
    physicalVectorDivergence true (a₀ : ℂ) V (scalarGradientSource ψ) = D0L (a₀ : ℂ) V ψ := by
  funext i x
  rw [physicalVectorDivergence_apply, D0L_apply]
  rw [Finset.sum_eq_single i]
  · simp [scalarGradientSource, signedDiff, D0]
  · intro ν _ hν
    simp [scalarGradientSource, hν, signedDiff, Dfw, Ad]
  · simp

set_option maxHeartbeats 2600000 in
-- Sum the diagonal tensor of the localized scalar sources with the physical forward-source estimates.
/-- The supported vector Green response to a scalar gradient, using
the weighted cutoff Hölder sizes of that scalar function. The output
has orders minus one for values and minus two for either signed
gradient. -/
theorem retained_vector_scalar_gradient_weighted {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β₀ ε B₀ Bβ B'₀ B'β c M : ℝ}
    (hP : VectorPhysicalPropagatorClaims hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hρ : 0 ≤ ρ) (hρr : ρ ≤ r / 8) (hScale : 4 * Real.log S.L ≤ (r / 8) * RM)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hβ₀ : 0 ≤ β₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀)
    (y base : Bp S) (x : Fine) (hx : x ∈ block[y])
    (hSum : (∑ p : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S y p))) ≤ c)
    (ψ : Form) (hM : 0 ≤ M)
    (hψ : ∀ p : Bp S, weight[ρ,p,base] * scalarCutoffNorm U p ε (determiningCutoff p) ψ ≤
      spacing[p] ^ (-2 : ℝ) * M) (i : Fin 4) :
    let C := 768 * Bβ * (1 + 2 ^ 15 * (S.L : ℝ)^2)
    let v := Green[hG,V,ΩD] (D0L (a₀ : ℂ) V ψ)
    weight[ρ,y,base] * ‖v i x‖ ≤ (S.L : ℝ) ^ (4 : ℝ) * C * c * spacing[y] ^ (-1 : ℝ) * M ∧
      ∀ b κ, weight[ρ,y,base] * ‖vectorSignedDiff b (a₀ : ℂ) V κ v i x‖ ≤
        (S.L : ℝ) ^ (4 : ℝ) * (2 * B'₀) * c * spacing[y] ^ (-2 : ℝ) * M := by
  classical
  intro C v
  let Zβ := 2 ^ 15 * (S.L : ℝ)^2
  let w (p : Bp S) := weight[ρ,p,base]
  let Λ (p : Bp S) := spacing[p] ^ (-2 : ℝ) * M / w p
  let ψp (p : Bp S) : Form := hmulL (determiningCutoff p) ψ
  let J (p : Bp S) := scalarGradientSource (ψp p)
  let vq (p : Bp S) := Green[hG,V,ΩD] (D0L (a₀ : ℂ) V (ψp p))
  have hw (p : Bp S) : 0 < w p := Real.exp_pos _
  have ha (p : Bp S) : 0 < spacing[p] := mul_pos (a0_pos S) (aB_pos S p)
  have hZβ : 0 ≤ Zβ := by dsimp only [Zβ]; positivity
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) hBβ) (by positivity)
  have hΛ (p : Bp S) : 0 ≤ Λ p :=
    div_nonneg (mul_nonneg (Real.rpow_nonneg (ha p).le _) hM) (hw p).le
  have hCut (p : Bp S) : holderNorm S.L (S.toDomSeq.sc p.1) U ε (fun (_ : Unit) => ψp p) +
      ‖ψp p‖ ≤ Λ p := (le_div_iff₀ (hw p)).mpr (by rw [mul_comm]; exact hψ p)
  have hNorm (p : Bp S) : ‖ψp p‖ ≤ Λ p :=
    (le_add_of_nonneg_left holderNorm_nonneg).trans (hCut p)
  have hSup (p : Bp S) (ν j : Fin 4) (z : Fine) : ‖J p ν j z‖ ≤ Λ p := by
    by_cases h : ν = j
    · simpa only [J, scalarGradientSource, h, if_pos] using (norm_le_pi_norm (ψp p) z).trans (hNorm p)
    · simp [J, scalarGradientSource, h, hΛ p]
  have hSupp (p : Bp S) (ν j : Fin 4) (z : Fine) (hz : aB S p ≤ (Blocks.dinf z p.1 : ℝ)) :
      J p ν j z = 0 := by
    have h := (determiningCutoff_holder hRM p (β := 0) le_rfl (by norm_num)).supported z
      (by dsimp only [aB] at hz; exact_mod_cast hz)
    by_cases hν : ν = j
    · change (scalarGradientSource (ψp p) ν j) z = 0
      simp [scalarGradientSource, hν, ψp, hmulL, hmul, h]
    · simp [J, scalarGradientSource, hν]
  have hHold (p : Bp S) (ν j : Fin 4) :
      holderNorm S.L (S.toDomSeq.sc p.1) U ε (fun (_ : Unit) => J p ν j) ≤ Λ p := by
    by_cases h : ν = j
    · simpa only [J, scalarGradientSource, h, if_pos] using
        (le_add_of_nonneg_right (norm_nonneg (ψp p))).trans (hCut p)
    · refine (holderNorm_le_iff (hΛ p)).mpr fun _ z z' γ hne hd hp => ?_
      simp [J, scalarGradientSource, h, Ad, hΛ p]
  have hSplit : ∑ p : Bp S, ψp p = ψ := by
    funext z
    rw [Finset.sum_apply]
    change (∑ p : Bp S, ((determiningCutoff p z : ℝ) : ℂ) • ψ z) = ψ z
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, determiningCutoff_sum, Complex.ofReal_one, one_smul]
  have hVsplit : v = ∑ p : Bp S, vq p := by
    change Green[hG,V,ΩD] (D0L (a₀ : ℂ) V ψ) = _
    conv_lhs => rw [← hSplit, map_sum, map_sum]
  have hVsource (p : Bp S) :
      Green[hG,V,ΩD] (physicalVectorDivergence true (a₀ : ℂ) V (J p)) = vq p := by
    change Green[hG,V,ΩD] (physicalVectorDivergence true (a₀ : ℂ) V (scalarGradientSource (ψp p))) = _
    rw [scalarGradientSource_divergence]
  have hRows (p : Bp S) : ‖vq p i x‖ ≤ C * spacing[y] ^ (1 : ℝ) * Real.exp (-(r * dB S y p)) * Λ p := by
    have hcut := determiningCutoff_holder hRM y (β := 0) le_rfl (by norm_num)
    have h := (hP.sourceHolder y p 0 le_rfl hβ₀ (determiningCutoff y) 1 Zβ
      (by norm_num) hZβ hcut false true i 0 (J p) (Λ p) (hΛ p) (hSupp p) (hSup p)).1
    rw [hVsource p] at h
    have hnorm : ‖fun z => (determiningCutoff y z : ℂ) • vq p i z‖ ≤
        (Bβ * Real.exp (-(r * dB S y p))) * (spacing[y] * ((1 + Zβ) * Λ p)) :=
      (le_add_of_nonneg_left holderNorm_nonneg).trans h.1
    have hpoint := (norm_le_pi_norm _ x).trans hnorm
    have hc := determiningCutoff_lower hRM y x hx
    have hz : 0 ≤ determiningCutoff y x := (by norm_num : 0 ≤ (1 : ℝ) / 768).trans hc
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hz] at hpoint
    have hh := (mul_le_mul_of_nonneg_right hc (norm_nonneg (vq p i x))).trans hpoint
    rw [Real.rpow_one]
    dsimp only [C]
    linarith only [hh]
  have hDrows (b : Bool) (κ : Fin 4) (p : Bp S) :
      ‖vectorSignedDiff b (a₀ : ℂ) V κ (vq p) i x‖ ≤
        (2 * B'₀) * spacing[y] ^ (0 : ℝ) * Real.exp (-(r * dB S y p)) * Λ p := by
    have h := (hP.sourcePointwise y p x hx b true i κ (J p) (Λ p) (hΛ p) (hSup p)).2
      (hSupp p) (Λ p) (hΛ p) (hHold p)
    rw [hVsource p] at h
    exact h.trans_eq (by rw [Real.rpow_zero]; ring)
  have hMass (p : Bp S) : w p * Λ p ≤ spacing[p] ^ (-2 : ℝ) * M := by
    dsimp only [Λ]
    field_simp [(hw p).ne'] <;> rfl
  constructor
  · rw [hVsplit, Finset.sum_apply, Finset.sum_apply]
    have h := retained_block_weighted_sum y base Λ hρ hρr hScale (by norm_num : |(-2 : ℝ)| ≤ 4)
      hSum hC hM hΛ hMass ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => hRows p))
    simpa only [show (-2 : ℝ) + 1 = -1 by norm_num] using h
  · intro b κ
    have hsum : vectorSignedDiff b (a₀ : ℂ) V κ v = ∑ p : Bp S, vectorSignedDiff b (a₀ : ℂ) V κ (vq p) := by
      rw [hVsplit, map_sum]
    rw [hsum, Finset.sum_apply, Finset.sum_apply]
    have h := retained_block_weighted_sum y base Λ hρ hρr hScale (by norm_num : |(-2 : ℝ)| ≤ 4)
      hSum (mul_nonneg (by norm_num) hB'₀) hM hΛ hMass
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => hDrows b κ p))
    simpa only [add_zero] using h

set_option maxHeartbeats 1400000 in
-- The complex-to-real transport comparison applies to each supported scalar cutoff.
/-- Transfer a scalar cutoff bound from the moved Dirichlet
configuration to the real background used by the vector source
estimate. -/
theorem scalarCutoffNorm_background_le (G : GaugeGroup N)
    {D : Set Fine} (hWide : WideDom S D) (hRM : 3 * (S.L : ℝ) ≤ RM)
    (U : Config N (SequenceAverages.N0 S)) (hU : LatticeKappa.IsGField G U)
    (A : Forms) {α : ℝ} (hα : 0 ≤ α) (hαs : 32 * (S.L : ℝ) * α ≤ 1)
    (hReg : RegCovFieldOn S (nearD S D) U A α)
    (p : Bp S) {β Z₀ Zβ : ℝ} (hβ₁ : β ≤ 1)
    (ζ : Fine → ℝ) (hζ : BlockHolderCutoff S p β ζ Z₀ Zβ)
    (ψ : Form) :
    scalarCutoffNorm U p β ζ ψ ≤
      (1 + 12 * (S.L : ℝ) * α) *
        scalarCutoffNorm (AverageHolo.moveC U (truncD S D A)) p β ζ ψ := by
  let F := hmulL ζ ψ
  let C := 12 * (S.L : ℝ) * α
  have hCs : 0 ≤ C := by dsimp only [C]; positivity
  have hSupp (x : Fine) (hx : S.L ^ S.toDomSeq.sc p.1 ≤ Blocks.dinf x p.1) : F x = 0 := by
    change (ζ x : ℂ) • ψ x = 0
    rw [hζ.supported x hx, Complex.ofReal_zero, zero_smul]
  have h := (retained_walk_holder_compare_truncD S G hWide hRM U hU A hα hαs hReg p hβ₁
    (norm_nonneg F) F (norm_le_pi_norm F) hSupp).2
  let H := holderNorm S.L (S.toDomSeq.sc p.1) (AverageHolo.moveC U (truncD S D A)) β (fun (_ : Unit) => F)
  change holderNorm S.L (S.toDomSeq.sc p.1) U β (fun (_ : Unit) => F) ≤ H + C * ‖F‖ at h
  change holderNorm S.L (S.toDomSeq.sc p.1) U β (fun (_ : Unit) => F) + ‖F‖ ≤ (1 + C) * (H + ‖F‖)
  refine (add_le_add h le_rfl).trans ?_
  have hH : 0 ≤ H := holderNorm_nonneg
  nlinarith only [mul_nonneg hCs hH]

set_option maxHeartbeats 2900000 in
-- The actual current response supplies the scalar profile at the exponent required by the mixed kernel.
/-- The weighted value and signed-gradient estimate for the vector
Green operator on the gradient of the supported scalar current
response. -/
theorem retained_dirichlet_current_gradient_weighted {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β₀ ε B₀ Bβ B'₀ B'β c C M_A M_grad γ α : ℝ}
    (hP : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ (r / 2) / 8)
    (hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hTrans : ∀ p : Bp S, VectorBlockTransports S V p C)
    (hC : 1 ≤ C) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀)
    (hε : 0 ≤ ε) (hε₀ : ε ≤ β₀) (hε₁ : ε ≤ 1)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hU : LatticeKappa.IsGField G U)
    (X : Forms) (hα : 0 ≤ α) (hαs : 32 * (S.L : ℝ) * α ≤ 1)
    (hReg : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α)
    (hMove : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X))
    (A J : Forms) (hMA : 0 ≤ M_A) (hMG : 0 ≤ M_grad) (hγ : 0 ≤ γ)
    (hV : ∀ i x, V i x ∈ G.complexified)
    (hA : ∀ i x, A i x ∈ G.lieC) (hJ : ∀ i x, J i x ∈ G.lieC) (base : Bp S)
    (hAw : ∀ (p : Bp S) i x, x ∈ block[p] →
      weight[ρ,p,base] * spacing[p] * ‖A i x‖ ≤ M_A)
    (hForward : ∀ (p : Bp S) i x, x ∈ block[p] →
      weight[ρ,p,base] * ‖Dfw (a₀ : ℂ) V i (A i) x‖ ≤ spacing[p] ^ (-2 : ℤ) * M_grad)
    (hJw : ∀ (p : Bp S) i x, x ∈ block[p] → spacing[p]^3 * ‖J i x‖ ≤ γ)
    (y : Bp S) (x : Fine) (hx : x ∈ block[y]) (i : Fin 4) :
    let d : PairConcrete.Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), V, J, 1, S.ef ⁻¹' ΩD⟩
    let l := PairConcrete.dirichletGaugeFunction S hG d A
    let ψ := RsD S hG d.inN d.log d.U d.aa d.ΩD
      (Gp S hG d.inN d.log d.U d.aa d.ΩD (PairConcrete.currentVertexSource S d A l))
    let v := Green[hG,V,ΩD] (D0L (a₀ : ℂ) V ψ)
    let B := (S.L : ℝ) ^ (4 : ℝ) * B₀ * c
    let Zβ := 2 ^ 15 * (S.L : ℝ)^2
    let Bcut := (1 + C * Zβ) * (S.L : ℝ)^2 + 1 * C^2 * (S.L : ℝ)^3
    let H := (S.L : ℝ) ^ (4 : ℝ) * (Bβ * (1 + Zβ)) * c
    let ε_D := Real.log S.L / RM
    let M_D := 4 * C * (S.L : ℝ)^2 * Real.exp ((2 * ε_D + ρ) * (S.L + 4)) * M_grad
    let M := 24 * γ * (M_A + B * (1 + B) * M_D)
    let Mψ := (1 + 12 * (S.L : ℝ) * α) *
      (Real.exp (ρ * (8 * S.L + 2)) * Bcut * (B * M + B^2 * (M + M)) + H * M)
    let Cv := 768 * Bβ * (1 + Zβ)
    weight[ρ,y,base] * ‖v i x‖ ≤ (S.L : ℝ) ^ (4 : ℝ) * Cv * c * spacing[y] ^ (-1 : ℝ) * Mψ ∧
      ∀ b κ, weight[ρ,y,base] * ‖vectorSignedDiff b (a₀ : ℂ) V κ v i x‖ ≤
        (S.L : ℝ) ^ (4 : ℝ) * (2 * B'₀) * c * spacing[y] ^ (-2 : ℝ) * Mψ := by
  intro d l ψ v B Zβ Bcut H ε_D M_D M Mψ Cv
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hL₀ : (0 : ℝ) ≤ S.L := by linarith
  have hRM' : 3 * (S.L : ℝ) ≤ RM := by nlinarith only [hRM, hL]
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hSum y)
  have hZβ : 0 ≤ Zβ := by dsimp only [Zβ]; positivity
  have hMψ : 0 ≤ Mψ := by
    dsimp only [Mψ, B, Bcut, H, M, M_D, Zβ]
    positivity
  have hρr' : ρ ≤ r / 8 := hρr.trans (by linarith)
  have hScale' : 4 * Real.log S.L ≤ (r / 8) * RM := hScale.trans
    (mul_le_mul_of_nonneg_right (by linarith) S.RMS_pos.le)
  have hSum' : (∑ p : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S y p))) ≤ c := by
    refine (Finset.sum_le_sum fun p _ => ?_).trans (hSum y)
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (dB_nonneg S y p)))
  refine retained_vector_scalar_gradient_weighted hG hP.vector hρ hρr' hScale' hRM (hε.trans hε₀)
    hBβ hB'₀ y base x hx hSum' ψ hMψ ?_ i
  intro p
  have hζ := determiningCutoff_holder hRM p hε hε₁
  have hBound := retained_dirichlet_current_vertex_weighted_holder hG hP hr hρ hρr hScale hSum
    hRM hTrans hC hB₀ hBβ hε hε₀ hε₁ p base (determiningCutoff p) (by norm_num) hZβ hζ
    A J hMA hMG hγ hV hA hJ hAw hForward hJw
  have hCompare := scalarCutoffNorm_background_le G hWide hRM' U hU X hα hαs hReg p hε₁
    (determiningCutoff p) hζ ψ
  rw [← hMove] at hCompare
  let F := 1 + 12 * (S.L : ℝ) * α
  let Q := Real.exp (ρ * (8 * S.L + 2)) * Bcut * (B * M + B^2 * (M + M)) + H * M
  let w := weight[ρ,p,base]
  have hw : 0 < w := Real.exp_pos _
  change scalarCutoffNorm U p ε (determiningCutoff p) ψ ≤
    F * scalarCutoffNorm V p ε (determiningCutoff p) ψ at hCompare
  change scalarCutoffNorm V p ε (determiningCutoff p) ψ ≤
    (spacing[p] ^ (-2 : ℤ) / w) * Q at hBound
  calc
    _ ≤ w * (F * scalarCutoffNorm V p ε (determiningCutoff p) ψ) :=
      mul_le_mul_of_nonneg_left hCompare hw.le
    _ ≤ w * (F * ((spacing[p] ^ (-2 : ℤ) / w) * Q)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBound (by dsimp only [F]; positivity)) hw.le
    _ = _ := by
      have hPower : spacing[p] ^ (-2 : ℝ) = spacing[p] ^ (-2 : ℤ) := by
        rw [← Real.rpow_intCast]
        norm_num
      rw [hPower]
      change _ = spacing[p] ^ (-2 : ℤ) * (F * Q)
      field_simp [hw.ne'] <;> ring

end

end CoreLean.WalkLocal
