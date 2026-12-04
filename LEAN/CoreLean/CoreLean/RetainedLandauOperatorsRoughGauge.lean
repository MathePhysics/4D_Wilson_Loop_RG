import CoreLean.PropagatorsCorScalarProjectionWeighted
import CoreLean.PairDirichletVertexWeighted
import CoreLean.DeterminingBlockCutoff

/-! The gauge function at a bounded divergence source. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  CompressedInverse SmallFieldBlocks SFBounds Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Form" => Fine → Mat
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" p "]" => (a0 S * aB S p)
local notation "wt[" ρ "," y "," p "]" => Real.exp (ρ * dB S y p)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3300000 in
-- Use the mixed entry of the projection, with the derivative on the kernel.
/-- The determining-site projection of a divergence can be bounded without
first differences of its input. -/
theorem retained_landau_projection_divergence_weighted {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)}
    {r ρ B₀ σ c M : ℝ} (hP : RetainedProjectionKernelClaims hG V ΩD r B₀)
    (hρ : 0 ≤ ρ) (hρr : ρ ≤ (r / 2) / 8) (hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM)
    (hσ : |σ| ≤ 4) (hB₀ : 0 ≤ B₀) (hM : 0 ≤ M) (y base : Bp S) (x : Fine) (hx : x ∈ block[y])
    (hSum : (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c)
    (A : Forms) (hA : ∀ i z, A i z ∈ G.lieC)
    (hW : ∀ p : Bp S, ∀ i z, z ∈ block[p] → wt[ρ,p,base] * ‖A i z‖ ≤ spacing[p]^σ * M) :
    let P := PsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
    wt[ρ,y,base] * ‖P (Ds1L (aC S) V A) x‖ ≤
      (S.L : ℝ) ^ (4 : ℝ) * (4 * B₀) * c * spacing[y]^(σ - 1) * M := by
  classical
  intro P
  rw [sub_eq_add_neg]
  let T := P ∘ₗ Ds1L (aC S) V
  have hZero : (0 : Mat) ∈ G.lieC := (GaugeGroup.lieCSubmodule hG).zero_mem
  refine retained_pointwise_weighted_of_blocks hG T y base x hρ hρr hScale hσ hSum
    (by positivity : 0 ≤ 4 * B₀) hM ?_ A hA hW
  intro p f K hK hf hs hNorm
  let C := B₀ * spacing[y]⁻¹ * Real.exp (-((r / 2) * dB S y p))
  let E (i : Fin 4) := LinearMap.single ℂ (fun _ : Fin 4 => Form) i
  have hC : 0 ≤ C := mul_nonneg
    (mul_nonneg hB₀ (inv_nonneg.mpr (mul_nonneg (a0_pos S).le (aB_pos S y).le))) (Real.exp_pos _).le
  have hSumF : f = ∑ i : Fin 4, E i (f i) := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp [E]
    · intro j _ hji
      simp [E, LinearMap.single_apply, Pi.single_eq_of_ne hji.symm]
    · simp
  have hEntry (i : Fin 4) (z : Fine) (hz : z ∈ block[p]) (Z : Mat) (hZ : Z ∈ G.lieC) :
      ‖((a0 S ^ (-4 : ℤ) : ℝ) : ℂ) • (T ∘ₗ E i) (Pi.single z Z) x‖ ≤
        C * spacing[p] ^ (-4 : ℤ) * ‖Z‖ := by
    let J : Fin 4 → Mat := Pi.single i Z
    have hJ (j : Fin 4) : J j ∈ G.lieC := by
      by_cases hj : j = i
      · simpa [J, hj] using hZ
      · simpa [J, Pi.single_eq_of_ne hj] using hZero
    have hIn : (fun j => Pi.single z (J j)) = E i (Pi.single z Z) := by
      funext j
      by_cases hj : j = i
      · simp [J, E, hj]
      · simp [J, E, LinearMap.single_apply, Pi.single_eq_of_ne hj]
    have h := (hP.2 y p 0 hZero J hJ x hx z hz).2.2.1
    have hNormJ : ‖J‖ = ‖Z‖ := by
      change ‖(Pi.single i Z : Fin 4 → Mat)‖ = ‖Z‖
      exact Pi.norm_single (G := fun _ : Fin 4 => Mat) (i := i) Z
    rw [hIn, hNormJ] at h
    rw [zpow_neg_one] at h
    exact h.trans_eq (by dsimp only [C]; ring)
  have hLocal (i : Fin 4) : ‖T (E i (f i)) x‖ ≤ C * K :=
    scalar_block_row_of_physical_entries (G := G) (T ∘ₗ E i) p x hC hK (hEntry i)
      (f i) (hf i) (hs i) (hNorm i)
  rw [Real.rpow_neg_one]
  calc
    ‖T f x‖ = ‖∑ i : Fin 4, T (E i (f i)) x‖ := by
      conv_lhs => rw [hSumF, map_sum, Finset.sum_apply]
    _ ≤ ∑ _i : Fin 4, C * K := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hLocal i)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; dsimp only [C]; ring

set_option maxRecDepth 4096 in
/-- Separate the raw divergence and its projected contribution in the gauge function. -/
theorem retained_landau_gauge_function_split {G : GaugeGroup N} (hG : G.LieInput)
    (d : Data S N) (A : Forms) :
    let F := Gp S hG d.inN d.log d.U d.aa d.ΩD
    let P := PsD S hG d.inN d.log d.U d.aa d.ΩD
    let f := Ds1L (aC S) d.U A
    dirichletGaugeFunction S hG d A = F f - F (P f) := by
  intro F P f
  change F (piF0 hG d.ΩD f - P f) = F f - F (P f)
  rw [map_sub, (Gp_supp S hG d.U d.aa d.ΩD d.inN d.log f).2]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2700000 in
-- Apply the rough divergence estimate directly to the first term and the plain estimate to the projected term.
/-- The gauge value and the projected part of its signed gradient are
controlled by values of the source, without derivatives of that source. -/
theorem retained_landau_gauge_rough_value {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β₀ ε B₀ Bβ B'₀ B'β c M : ℝ}
    (hProp : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hρ : 0 ≤ ρ) (hρr : ρ ≤ (r / 2) / 8) (hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM)
    (hr : 0 ≤ r) (hB₀ : 0 ≤ B₀)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c)
    (y base : Bp S) (x : Fine) (hx : x ∈ block[y])
    (A J : Forms) (hM : 0 ≤ M) (hA : ∀ i z, A i z ∈ G.lieC)
    (hW : ∀ p : Bp S, ∀ i z, z ∈ block[p] → wt[ρ,p,base] * ‖A i z‖ ≤ spacing[p] ^ (-1 : ℝ) * M) :
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let F := Gp S hG d.inN d.log V 1 d.ΩD
    let P := PsD S hG d.inN d.log V 1 d.ΩD
    let B := (S.L : ℝ) ^ (4 : ℝ) * B₀ * c
    wt[ρ,y,base] * ‖dirichletGaugeFunction S hG d A x‖ ≤ (B + 4 * B ^ 2) * M ∧
    ∀ b κ, wt[ρ,y,base] * ‖physicalScalarDifference S V b κ (F (P (Ds1L (aC S) V A))) x‖ ≤
      spacing[y]⁻¹ * (4 * B ^ 2 * M) := by
  intro d F P B
  let f := Ds1L (aC S) V A
  let g := P f
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hSum y)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hρr' : ρ ≤ r / 8 := hρr.trans (by linarith)
  have hScale' : 4 * Real.log S.L ≤ (r / 8) * RM := hScale.trans
    (mul_le_mul_of_nonneg_right (by linarith) S.RMS_pos.le)
  have hSum' : (∑ p : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S y p))) ≤ c := by
    refine (Finset.sum_le_sum fun p _ => ?_).trans (hSum y)
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (dB_nonneg S y p)))
  have hRaw : wt[ρ,y,base] * ‖F f x‖ ≤ B * M := by
    have hv := retained_scalar_divergence_weighted_pointwise hG hProp.scalar hρ hρr' hScale'
      (by norm_num : |(-1 : ℝ)| ≤ 4) hB₀ y base x hx hSum' A hM hA hW
    simpa only [show (-1 : ℝ) + 1 = 0 by norm_num, Real.rpow_zero, mul_one, B] using hv
  have hgW (p : Bp S) (z : Fine) (hz : z ∈ block[p]) :
      wt[ρ,p,base] * ‖g z‖ ≤ spacing[p]^(-2 : ℝ) * (4 * B * M) := by
    have hv := retained_landau_projection_divergence_weighted hG hProp.projection hρ hρr hScale
      (by norm_num : |(-1 : ℝ)| ≤ 4) hB₀ hM p base z hz (hSum p) A hA hW
    change wt[ρ,p,base] * ‖g z‖ ≤ _ at hv
    rw [show (-1 : ℝ) - 1 = -2 by norm_num] at hv
    exact hv.trans_eq (by dsimp only [B]; ring)
  have hgSupp : piF0 hG d.ΩD g = g := by
    dsimp only [g, P, PsD]
    rw [Xop_apply]
    exact (Gp_supp S hG V 1 d.ΩD d.inN d.log _).1
  have hgLie (z : Fine) : g z ∈ G.lieC := by
    rw [← hgSupp]
    by_cases hz : z ∈ d.ΩD
    · simpa [piF0, hz] using proj_mem hG (g z)
    · rw [show piF0 hG d.ΩD g z = 0 by simp [piF0, hz]]
      exact (GaugeGroup.lieCSubmodule hG).zero_mem
  obtain ⟨hGval, hGgrad⟩ := retained_scalar_plain_weighted_pointwise hG hProp.scalar
    hρ hρr' hScale' (by norm_num : |(-2 : ℝ)| ≤ 4) hB₀ y base x hx hSum' g
      (by positivity : 0 ≤ 4 * B * M) hgLie hgW
  constructor
  · rw [retained_landau_gauge_function_split, Pi.sub_apply]
    change wt[ρ,y,base] * ‖F f x - F g x‖ ≤ _
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le).trans ?_
    rw [mul_add]
    have hh : wt[ρ,y,base] * ‖F g x‖ ≤ 4 * B^2 * M := by
      change wt[ρ,y,base] * ‖F g x‖ ≤ _ at hGval
      rw [show (-2 : ℝ) + 2 = 0 by norm_num, Real.rpow_zero, mul_one] at hGval
      exact hGval.trans_eq (by dsimp only [B]; ring)
    exact (add_le_add hRaw hh).trans_eq (by ring)
  · intro b κ
    have hh := hGgrad b κ
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one] at hh
    exact hh.trans_eq (by dsimp only [B]; ring)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3300000 in
-- Sum the actual mixed kernel bound on the same determining partition as the rough value.
/-- The mixed scalar Green gradient in a weighted norm with cutoff
Hölder input. This controls the remaining term in the rough gauge gradient. -/
theorem retained_landau_scalar_mixed_weighted {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β₀ ε B₀ Bβ B'₀ B'β σ c M : ℝ}
    (hP : ScalarPhysicalPropagatorClaims hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hρ : 0 ≤ ρ) (hρr : ρ ≤ r / 8) (hScale : 4 * Real.log S.L ≤ (r / 8) * RM)
    (hσ : |σ| ≤ 4) (hB'₀ : 0 ≤ B'₀) (hRM : 8 * (S.L : ℝ)^2 ≤ RM)
    (y base : Bp S) (x : Fine) (hx : x ∈ block[y])
    (hSum : (∑ p : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S y p))) ≤ c)
    (A : Forms) (hM : 0 ≤ M) (hA : ∀ i z, A i z ∈ G.lieC)
    (hHolder : ∀ p : Bp S, ∀ i,
      wt[ρ,p,base] * scalarCutoffNorm U p ε (determiningCutoff p) (A i) ≤ spacing[p]^σ * M)
    (b : Bool) (κ : Fin 4) :
    let F := Gp S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
    wt[ρ,y,base] * ‖physicalScalarDifference S V b κ (F (Ds1L (aC S) V A)) x‖ ≤
      (S.L : ℝ) ^ (4 : ℝ) * (2 * B'₀) * c * spacing[y]^σ * M := by
  classical
  intro F
  let T := physicalScalarDifference S V b κ ∘ₗ F ∘ₗ Ds1L (aC S) V
  let Aₚ (p : Bp S) : Forms := fun i => hmulL (determiningCutoff p) (A i)
  let Λ (p : Bp S) := spacing[p]^σ * M / wt[ρ,p,base]
  have hΛ (p : Bp S) : 0 ≤ Λ p :=
    div_nonneg (mul_nonneg (Real.rpow_nonneg (mul_nonneg (a0_pos S).le (aB_pos S p).le) _) hM)
      (Real.exp_pos _).le
  have hCut (p : Bp S) (i : Fin 4) :
      holderNorm S.L (S.toDomSeq.sc p.1) U ε (fun (_ : Unit) => Aₚ p i) + ‖Aₚ p i‖ ≤ Λ p :=
    (le_div_iff₀ (Real.exp_pos _)).2 (by rw [mul_comm]; exact hHolder p i)
  have hVal (p : Bp S) (i : Fin 4) (z : Fine) : ‖Aₚ p i z‖ ≤ Λ p :=
    (norm_le_pi_norm _ z).trans ((le_add_of_nonneg_left holderNorm_nonneg).trans (hCut p i))
  have hHold (p : Bp S) (i : Fin 4) : holderNorm S.L (S.toDomSeq.sc p.1) U ε (fun (_ : Unit) => Aₚ p i) ≤ Λ p :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hCut p i)
  have hSupp (p : Bp S) (i : Fin 4) (z : Fine) (hz : aB S p ≤ (Blocks.dinf z p.1 : ℝ)) : Aₚ p i z = 0 := by
    have h := (determiningCutoff_holder hRM p (β := 0) le_rfl (by norm_num)).supported z
      (by dsimp only [aB] at hz; exact_mod_cast hz)
    simp [Aₚ, hmulL, hmul, h]
  have hLie (p : Bp S) (i : Fin 4) (z : Fine) : Aₚ p i z ∈ G.lieC :=
    (GaugeGroup.lieCSubmodule hG).smul_mem _ (hA i z)
  have hSplit : ∑ p : Bp S, Aₚ p = A := by
    funext i z
    simp only [Finset.sum_apply]
    change (∑ p : Bp S, (determiningCutoff p z : ℂ) • A i z) = A i z
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, determiningCutoff_sum, Complex.ofReal_one, one_smul]
  have hRows (p : Bp S) : ‖T (Aₚ p) x‖ ≤
      (2 * B'₀) * spacing[y]^(0 : ℝ) * Real.exp (-(r * dB S y p)) * Λ p := by
    have h := (hP.sourcePointwise y p x hx b false κ (Aₚ p) (Λ p) (hΛ p) (hLie p) (hVal p)).2
      (hSupp p) (Λ p) (hΛ p) (hHold p)
    rw [physicalScalarDivergence_backward] at h
    exact h.trans_eq (by rw [Real.rpow_zero]; ring)
  have hMass (p : Bp S) : wt[ρ,p,base] * Λ p ≤ spacing[p]^σ * M := by
    change wt[ρ,p,base] * (spacing[p]^σ * M / wt[ρ,p,base]) ≤ _
    exact le_of_eq (by field_simp [(Real.exp_pos _).ne'])
  change wt[ρ,y,base] * ‖T A x‖ ≤ _
  rw [← hSplit, map_sum, Finset.sum_apply]
  have h := retained_block_weighted_sum y base Λ hρ hρr hScale hσ hSum
    (mul_nonneg (by norm_num) hB'₀) hM hΛ hMass
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => hRows p))
  simpa only [add_zero] using h

end

end CoreLean.WalkLocal
