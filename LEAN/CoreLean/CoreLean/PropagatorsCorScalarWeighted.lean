import CoreLean.PropagatorsCorPhysicalAssembly
import CoreLean.GlobalBounds

/-! Weighted scalar cutoff estimates from the retained physical propagator. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds Transports SequenceAverages SequenceOperators
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "a₀" => SequenceAverages.a0 S
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" y "]" => (a₀ * aB S y)
local notation "weight[" ρ "," y "," p "]" => Real.exp (ρ * dB S y p)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1
local notation "Gp[" hG "," V "," ΩD "]" =>
  Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD)

set_option maxHeartbeats 1500000 in
-- Apply the existing weighted kernel bound to the determining sites of the discrete torus.
/-- The retained block sum with a physical spacing gain at the output. -/
theorem retained_block_weighted_sum (y base : Bp S) (Λ : Bp S → ℝ)
    {r ρ σ q C c M v : ℝ} (hρ : 0 ≤ ρ) (hρr : ρ ≤ r / 8)
    (hScale : 4 * Real.log S.L ≤ (r / 8) * RM) (hσ : |σ| ≤ 4)
    (hSum : (∑ p : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S y p))) ≤ c)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hΛ : ∀ p, 0 ≤ Λ p)
    (hWeight : ∀ p, weight[ρ,p,base] * Λ p ≤ spacing[p] ^ σ * M)
    (hv : v ≤ ∑ p : Bp S, C * spacing[y] ^ q * Real.exp (-(r * dB S y p)) * Λ p) :
    weight[ρ,y,base] * v ≤ (S.L : ℝ) ^ (4 : ℝ) * C * c * spacing[y] ^ (σ + q) * M := by
  let w (p : Bp S) := weight[ρ,p,base]
  have hDist (p p' : Bp S) : w p ≤ Real.exp (r / 8 * dB S p p') * w p' := by
    dsimp only [w]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have ht := mul_le_mul_of_nonneg_left (S.dF_triangle p.1 p'.1 base.1) hρ
    have hε := mul_le_mul_of_nonneg_right hρr (dB_nonneg S p p')
    change ρ * dB S p base ≤ ρ * (dB S p p' + dB S p' base) at ht
    linarith
  have hMass (p : Bp S) : w p * Λ p ≤ ((S.L : ℝ) ^ S.toDomSeq.sc p.1 * a₀) ^ σ * M := by
    simpa only [mul_comm a₀, aB] using hWeight p
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hs := GlobalBounds.weighted_kernel_bound (Finset.univ : Finset (Bp S))
    (fun p => S.toDomSeq.sc p.1) (dB S) w Λ
    (δ := r) (θ := r / 8) (B₀ := C) (p := q) hL (a0_pos S) S.RMS_pos hScale hσ hC hM
    (dB_nonneg S) (fun p p' => sc_sub_le_dF S p.1 p'.1) hDist (fun _ => (Real.exp_pos _).le) hΛ
    (fun p _ => hMass p) (y := y) hSum (v := v) (by simpa only [mul_comm a₀, aB] using hv)
  simpa only [mul_comm a₀, aB] using hs

set_option maxHeartbeats 2000000 in
-- Restrict to the determining blocks and use the global kernel sum for both cutoff norms.
/-- Sum physical block responses in both cutoff Hölder norms. -/
theorem weighted_scalar_cutoff_holder_of_blocks {ι : Type*} [Fintype ι]
    {G : GaugeGroup N} (hG : G.LieInput) (T : (ι → Form) →ₗ[ℂ] Form)
    {U V : Config N (SequenceAverages.N0 S)} (y base : Bp S) (ζ : Fine → ℝ)
    {r ρ β σ q C c M : ℝ} (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ r / 8)
    (hScale : 4 * Real.log S.L ≤ (r / 8) * RM) (hσ : |σ| ≤ 4)
    (hSum : (∑ p : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S y p))) ≤ c)
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hRow : ∀ (p : Bp S) (F : ι → Form) (A : ℝ), 0 ≤ A →
      (∀ i x, F i x ∈ G.lieC) → (∀ i x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → F i x = 0) →
      (∀ i x, ‖F i x‖ ≤ A) →
      ScalarCutoffHolderBound U V y β (fun x => (ζ x : ℂ) • T F x)
        (C * spacing[y] ^ q * Real.exp (-(r * dB S y p)) * A))
    (F : ι → Form) (hF : ∀ i x, F i x ∈ G.lieC)
    (hWeight : ∀ (p : Bp S) i x, x ∈ block[p] →
      weight[ρ,p,base] * ‖F i x‖ ≤ spacing[p] ^ σ * M) :
    ScalarCutoffHolderBound U V y β (fun x => (ζ x : ℂ) • T F x)
      ((S.L : ℝ) ^ (4 : ℝ) * C * c * spacing[y] ^ (σ + q) * M / weight[ρ,y,base]) := by
  classical
  let w (p : Bp S) := weight[ρ,p,base]
  let center (x : Fine) : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let Fp (p : Bp S) := WalkGSeries.rst center p F
  let Λ (p : Bp S) := spacing[p] ^ σ * M / w p
  have hSpacing (p : Bp S) : 0 < spacing[p] := mul_pos (a0_pos S) (aB_pos S p)
  have hw (p : Bp S) : 0 < w p := Real.exp_pos _
  have hΛ (p : Bp S) : 0 ≤ Λ p := div_nonneg (mul_nonneg (Real.rpow_nonneg (hSpacing p).le _) hM) (hw p).le
  let term (p : Bp S) := C * spacing[y] ^ q * Real.exp (-(r * dB S y p)) * Λ p
  have hRows (p : Bp S) : ScalarCutoffHolderBound U V y β
      (fun x => (ζ x : ℂ) • T (Fp p) x) (term p) := by
    refine hRow p (Fp p) (Λ p) (hΛ p) ?_ ?_ ?_
    · intro i x
      dsimp only [Fp, WalkGSeries.rst]
      split_ifs
      · exact hF i x
      · exact (GaugeGroup.lieCSubmodule hG).zero_mem
    · intro i x hx
      dsimp only [Fp, WalkGSeries.rst]
      refine ite_eq_right fun hc => ?_
      have hm : x ∈ block[p] := by
        have he : bc S.toDomSeq x = p.1 := congrArg Subtype.val hc
        simpa only [he] using mem_blk_bc S x
      exact (not_lt.mpr hx) (dinf_lt_of_blk S hm)
    · intro i x
      dsimp only [Fp, WalkGSeries.rst]
      split_ifs with hc
      · have he : bc S.toDomSeq x = p.1 := congrArg Subtype.val hc
        have hm : x ∈ block[p] := by simpa only [he] using mem_blk_bc S x
        exact (le_div_iff₀ (hw p)).mpr (by rw [mul_comm]; exact hWeight p i x hm)
      · rw [norm_zero]
        exact hΛ p
  let g (p : Bp S) (x : Fine) := (ζ x : ℂ) • T (Fp p) x
  have hsplit : (fun x => (ζ x : ℂ) • T F x) = fun x => ∑ p, g p x := by
    funext x
    dsimp only [g]
    conv_lhs => rw [← WalkGSeries.sum_rst center F]
    rw [map_sum, Finset.sum_apply, Finset.smul_sum]
  have hLocal : ScalarCutoffHolderBound U V y β (fun x => ∑ p, g p x) (∑ p, term p) := by
    have hn : ‖fun x => ∑ p, g p x‖ ≤ ∑ p, ‖g p‖ := by
      rw [show (fun x => ∑ p, g p x) = ∑ p, g p from by funext x; simp only [Finset.sum_apply]]
      exact norm_sum_le _ _
    constructor
    · refine (add_le_add (holderNorm_sum_le S Finset.univ g) hn).trans ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun p _ => (hRows p).1
    · refine (holderNorm_sum_le S Finset.univ g).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p _ => (hRows p).2
  have hMass (p : Bp S) : w p * Λ p ≤ spacing[p] ^ σ * M := by
    dsimp only [Λ]
    field_simp [(hw p).ne'] <;> rfl
  have hTerm : (∑ p, term p) ≤
      (S.L : ℝ) ^ (4 : ℝ) * C * c * spacing[y] ^ (σ + q) * M / w y := by
    refine (le_div_iff₀ (hw y)).mpr ?_
    rw [mul_comm]
    exact retained_block_weighted_sum y base Λ hρ hρr hScale hσ hSum hC hM hΛ hMass le_rfl
  rw [hsplit]
  exact ⟨hLocal.1.trans hTerm,
    hLocal.2.trans (mul_le_mul_of_nonneg_left hTerm (Real.rpow_nonneg (hSpacing y).le _))⟩

set_option maxHeartbeats 1300000 in
-- Apply the common weighted sum to the physical backward source difference.
/-- The retained scalar Green response to a divergence gains one order
in the weighted cutoff Hölder norms. The source is a full fine-lattice
one-form, with no Dirichlet support assumption. -/
theorem retained_scalar_divergence_weighted_holder {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β β₀ ε B₀ Bβ B'₀ B'β σ c M Z₀ Zβ : ℝ}
    (hP : ScalarPhysicalPropagatorClaims hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ r / 8)
    (hScale : 4 * Real.log S.L ≤ (r / 8) * RM) (hσ : |σ| ≤ 4) (hBβ : 0 ≤ Bβ)
    (hβ : 0 ≤ β) (hβ₀ : β ≤ β₀) (y base : Bp S) (ζ : Fine → ℝ)
    (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (hSum : (∑ p : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S y p))) ≤ c)
    (F : Fin 4 → Form) (hM : 0 ≤ M) (hF : ∀ i x, F i x ∈ G.lieC)
    (hWeight : ∀ (p : Bp S) i x, x ∈ block[p] →
      weight[ρ,p,base] * ‖F i x‖ ≤ spacing[p] ^ σ * M) :
    ScalarCutoffHolderBound U V y β
      (fun x => (ζ x : ℂ) • Gp[hG,V,ΩD] (Ds1L (a₀ : ℂ) V F) x)
      ((S.L : ℝ) ^ (4 : ℝ) * (Bβ * (Z₀ + Zβ)) * c * spacing[y] ^ (σ + 1) * M /
        weight[ρ,y,base]) := by
  refine weighted_scalar_cutoff_holder_of_blocks hG
    (Gp[hG,V,ΩD] ∘ₗ Ds1L (a₀ : ℂ) V) y base ζ hr hρ hρr hScale hσ hSum
    (mul_nonneg hBβ (add_nonneg hZ₀ hZβ)) hM ?_ F hF hWeight
  intro p F' A hA hF' hFS hNorm
  have h := (hP.sourceHolder y p β hβ hβ₀ ζ Z₀ Zβ hZ₀ hZβ hζ false false 0 F' A hA hF' hFS hNorm).1
  rw [physicalScalarDivergence_backward] at h
  convert h using 1
  rw [Real.rpow_one]
  ring

set_option maxHeartbeats 1300000 in
-- Use the same weighted sum for the two signed output derivatives.
/-- The signed gradient of the retained scalar Green response gains one
order in the weighted cutoff Hölder norms. -/
theorem retained_scalar_difference_weighted_holder {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β β₀ ε B₀ Bβ B'₀ B'β σ c M Z₀ Zβ : ℝ}
    (hP : ScalarPhysicalPropagatorClaims hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ r / 8)
    (hScale : 4 * Real.log S.L ≤ (r / 8) * RM) (hσ : |σ| ≤ 4) (hBβ : 0 ≤ Bβ)
    (hβ : 0 ≤ β) (hβ₀ : β ≤ β₀) (y base : Bp S) (ζ : Fine → ℝ)
    (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (hSum : (∑ p : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S y p))) ≤ c)
    (f : Form) (hM : 0 ≤ M) (hf : ∀ x, f x ∈ G.lieC)
    (hWeight : ∀ (p : Bp S) x, x ∈ block[p] →
      weight[ρ,p,base] * ‖f x‖ ≤ spacing[p] ^ σ * M) (b : Bool) (κ : Fin 4) :
    ScalarCutoffHolderBound U V y β
      (fun x => (ζ x : ℂ) • physicalScalarDifference S V b κ (Gp[hG,V,ΩD] f) x)
      ((S.L : ℝ) ^ (4 : ℝ) * (Bβ * (Z₀ + Zβ)) * c * spacing[y] ^ (σ + 1) * M /
        weight[ρ,y,base]) := by
  refine weighted_scalar_cutoff_holder_of_blocks hG
    (physicalScalarDifference S V b κ ∘ₗ Gp[hG,V,ΩD] ∘ₗ LinearMap.proj ()) y base ζ
    hr hρ hρr hScale hσ hSum (mul_nonneg hBβ (add_nonneg hZ₀ hZβ)) hM ?_
    (fun (_ : Unit) => f) (fun _ => hf) (fun p _ => hWeight p)
  intro p F A hA hF hFS hNorm
  have h := hP.outputHolder y p β hβ hβ₀ ζ Z₀ Zβ hZ₀ hZβ hζ b κ
    (F ()) A hA (hF ()) (hFS ()) (hNorm ())
  convert h using 1
  · rfl
  · rw [Real.rpow_one]
    ring

set_option maxHeartbeats 1600000 in
-- The restricted sources share the same block partition used by the cutoff estimate.
/-- Sum the pointwise block estimates in an arbitrary determining-block
weight. The kernel decay and weight rate can be chosen independently. -/
theorem retained_pointwise_weighted_of_blocks_in_weight {ι : Type*} [Fintype ι]
    (good : Mat → Prop) (hZero : good 0) (T : (ι → Form) →ₗ[ℂ] Form)
    (y : Bp S) (x : Fine) (w : Bp S → ℝ)
    {r ρ σ q C c M : ℝ} (hw : ∀ p, 0 < w p)
    (hRate : ∀ p p', w p ≤ Real.exp (ρ * dB S p p') * w p')
    (hScale : 4 * Real.log S.L ≤ ρ * RM) (hσ : |σ| ≤ 4)
    (hSum : (∑ p : Bp S, Real.exp (-((r - 2 * ρ) * dB S y p))) ≤ c)
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hRow : ∀ (p : Bp S) (F : ι → Form) (A : ℝ), 0 ≤ A →
      (∀ i z, good (F i z)) → (∀ i z, z ∉ block[p] → F i z = 0) →
      (∀ i z, ‖F i z‖ ≤ A) → ‖T F x‖ ≤ C * spacing[y] ^ q * Real.exp (-(r * dB S y p)) * A)
    (F : ι → Form) (hF : ∀ i z, good (F i z))
    (hWeight : ∀ (p : Bp S) i z, z ∈ block[p] →
      w p * ‖F i z‖ ≤ spacing[p] ^ σ * M) :
    w y * ‖T F x‖ ≤ (S.L : ℝ) ^ (4 : ℝ) * C * c * spacing[y] ^ (σ + q) * M := by
  classical
  let center (z : Fine) : Bp S := ⟨bc S.toDomSeq z, bc_mem_detB S z⟩
  let Fp (p : Bp S) := WalkGSeries.rst center p F
  let Λ (p : Bp S) := spacing[p] ^ σ * M / w p
  have hSpacing (p : Bp S) : 0 < spacing[p] := mul_pos (a0_pos S) (aB_pos S p)
  have hΛ (p : Bp S) : 0 ≤ Λ p :=
    div_nonneg (mul_nonneg (Real.rpow_nonneg (hSpacing p).le _) hM) (hw p).le
  have hzBlock (p : Bp S) (z : Fine) (hc : center z = p) : z ∈ block[p] := by
    have he : bc S.toDomSeq z = p.1 := congrArg Subtype.val hc
    simpa only [he] using mem_blk_bc S z
  have hBound (p : Bp S) : ‖T (Fp p) x‖ ≤ C * spacing[y] ^ q * Real.exp (-(r * dB S y p)) * Λ p := by
    refine hRow p (Fp p) (Λ p) (hΛ p) ?_ ?_ ?_
    · intro i z
      dsimp only [Fp, WalkGSeries.rst]
      split_ifs
      · exact hF i z
      · exact hZero
    · intro i z hz
      exact ite_eq_right fun hc => hz (hzBlock p z hc)
    · intro i z
      dsimp only [Fp, WalkGSeries.rst]
      split_ifs with hc
      · exact (le_div_iff₀ (hw p)).mpr (by rw [mul_comm]; exact hWeight p i z (hzBlock p z hc))
      · rw [norm_zero]
        exact hΛ p
  have hMass (p : Bp S) : w p * Λ p ≤ spacing[p] ^ σ * M := by
    dsimp only [Λ]
    field_simp [(hw p).ne'] <;> rfl
  have hSplit : T F x = ∑ p : Bp S, T (Fp p) x := by
    conv_lhs => rw [← WalkGSeries.sum_rst center F]
    rw [map_sum, Finset.sum_apply]
  have hValue : ‖T F x‖ ≤ ∑ p : Bp S, C * spacing[y] ^ q * Real.exp (-(r * dB S y p)) * Λ p := by
    rw [hSplit]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => hBound p)
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have h := GlobalBounds.weighted_kernel_bound (Finset.univ : Finset (Bp S))
    (fun p => S.toDomSeq.sc p.1) (dB S) w Λ
    (δ := r) (θ := ρ) (B₀ := C) (p := q) hL (a0_pos S) S.RMS_pos hScale hσ hC hM
    (dB_nonneg S) (fun p p' => sc_sub_le_dF S p.1 p'.1) hRate (fun p => (hw p).le) hΛ
    (fun p _ => by simpa only [mul_comm a₀, aB] using hMass p) (y := y) hSum
    (by simpa only [mul_comm a₀, aB] using hValue)
  simpa only [mul_comm a₀, aB] using h

/-- The weighted pointwise estimate for an exponential weight centred
at a determining site. -/
theorem retained_pointwise_weighted_of_blocks_for {ι : Type*} [Fintype ι]
    (good : Mat → Prop) (hZero : good 0) (T : (ι → Form) →ₗ[ℂ] Form)
    (y base : Bp S) (x : Fine)
    {r ρ σ q C c M : ℝ} (hρ : 0 ≤ ρ) (hρr : ρ ≤ r / 8)
    (hScale : 4 * Real.log S.L ≤ (r / 8) * RM) (hσ : |σ| ≤ 4)
    (hSum : (∑ p : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S y p))) ≤ c)
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hRow : ∀ (p : Bp S) (F : ι → Form) (A : ℝ), 0 ≤ A →
      (∀ i z, good (F i z)) → (∀ i z, z ∉ block[p] → F i z = 0) →
      (∀ i z, ‖F i z‖ ≤ A) → ‖T F x‖ ≤ C * spacing[y] ^ q * Real.exp (-(r * dB S y p)) * A)
    (F : ι → Form) (hF : ∀ i z, good (F i z))
    (hWeight : ∀ (p : Bp S) i z, z ∈ block[p] →
      weight[ρ,p,base] * ‖F i z‖ ≤ spacing[p] ^ σ * M) :
    weight[ρ,y,base] * ‖T F x‖ ≤ (S.L : ℝ) ^ (4 : ℝ) * C * c * spacing[y] ^ (σ + q) * M := by
  refine retained_pointwise_weighted_of_blocks_in_weight good hZero T y x
    (fun p => weight[ρ,p,base]) (fun _ => Real.exp_pos _) ?_
    hScale hσ hSum hC hM hRow F hF hWeight
  intro p p'
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have ht := mul_le_mul_of_nonneg_left (S.dF_triangle p.1 p'.1 base.1) hρ
  have hε := mul_le_mul_of_nonneg_right hρr (dB_nonneg S p p')
  change ρ * dB S p base ≤ ρ * (dB S p p' + dB S p' base) at ht
  linarith

/-- The weighted pointwise estimate restricted to complexified Lie-algebra sources. -/
theorem retained_pointwise_weighted_of_blocks {ι : Type*} [Fintype ι]
    {G : GaugeGroup N} (hG : G.LieInput) (T : (ι → Form) →ₗ[ℂ] Form)
    (y base : Bp S) (x : Fine)
    {r ρ σ q C c M : ℝ} (hρ : 0 ≤ ρ) (hρr : ρ ≤ r / 8)
    (hScale : 4 * Real.log S.L ≤ (r / 8) * RM) (hσ : |σ| ≤ 4)
    (hSum : (∑ p : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S y p))) ≤ c)
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hRow : ∀ (p : Bp S) (F : ι → Form) (A : ℝ), 0 ≤ A →
      (∀ i z, F i z ∈ G.lieC) → (∀ i z, z ∉ block[p] → F i z = 0) →
      (∀ i z, ‖F i z‖ ≤ A) → ‖T F x‖ ≤ C * spacing[y] ^ q * Real.exp (-(r * dB S y p)) * A)
    (F : ι → Form) (hF : ∀ i z, F i z ∈ G.lieC)
    (hWeight : ∀ (p : Bp S) i z, z ∈ block[p] →
      weight[ρ,p,base] * ‖F i z‖ ≤ spacing[p] ^ σ * M) :
    weight[ρ,y,base] * ‖T F x‖ ≤ (S.L : ℝ) ^ (4 : ℝ) * C * c * spacing[y] ^ (σ + q) * M :=
  retained_pointwise_weighted_of_blocks_for (fun Z => Z ∈ G.lieC)
    (GaugeGroup.lieCSubmodule hG).zero_mem T y base x hρ hρr hScale hσ hSum hC hM hRow F hF hWeight

set_option maxHeartbeats 1500000 in
-- Use the same weighted sum for a value and either signed physical difference.
/-- Weighted pointwise estimates for the scalar Green response to a
plain source. The value gains two orders and either signed derivative
gains one. -/
theorem retained_scalar_plain_weighted_pointwise {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β₀ ε B₀ Bβ B'₀ B'β σ c M : ℝ}
    (hP : ScalarPhysicalPropagatorClaims hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hρ : 0 ≤ ρ) (hρr : ρ ≤ r / 8) (hScale : 4 * Real.log S.L ≤ (r / 8) * RM)
    (hσ : |σ| ≤ 4) (hB₀ : 0 ≤ B₀) (y base : Bp S) (x : Fine) (hx : x ∈ block[y])
    (hSum : (∑ p : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S y p))) ≤ c)
    (f : Form) (hM : 0 ≤ M) (hf : ∀ z, f z ∈ G.lieC)
    (hWeight : ∀ (p : Bp S) z, z ∈ block[p] →
      weight[ρ,p,base] * ‖f z‖ ≤ spacing[p] ^ σ * M) :
    weight[ρ,y,base] * ‖Gp[hG,V,ΩD] f x‖ ≤
      (S.L : ℝ) ^ (4 : ℝ) * B₀ * c * spacing[y] ^ (σ + 2) * M ∧
    ∀ b κ, weight[ρ,y,base] * ‖physicalScalarDifference S V b κ (Gp[hG,V,ΩD] f) x‖ ≤
      (S.L : ℝ) ^ (4 : ℝ) * B₀ * c * spacing[y] ^ (σ + 1) * M := by
  constructor
  · refine retained_pointwise_weighted_of_blocks hG (Gp[hG,V,ΩD] ∘ₗ LinearMap.proj ()) y base x
      hρ hρr hScale hσ hSum hB₀ hM ?_ (fun (_ : Unit) => f) (fun _ => hf) (fun p _ => hWeight p)
    intro p F A hA hF hSupp hNorm
    have h := (hP.pointwise y p x hx (F ()) A hA (hF ()) (hSupp ()) (hNorm ())).1
    refine h.trans_eq ?_
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  · intro b κ
    refine retained_pointwise_weighted_of_blocks hG
      (physicalScalarDifference S V b κ ∘ₗ Gp[hG,V,ΩD] ∘ₗ LinearMap.proj ()) y base x
      hρ hρr hScale hσ hSum hB₀ hM ?_ (fun (_ : Unit) => f) (fun _ => hf) (fun p _ => hWeight p)
    intro p F A hA hF hSupp hNorm
    have h := (hP.pointwise y p x hx (F ()) A hA (hF ()) (hSupp ()) (hNorm ())).2.1 b κ
    refine h.trans_eq ?_
    rw [Real.rpow_one]
    ring

set_option maxHeartbeats 1300000 in
-- The backward source contraction has the pointwise order of one derivative.
/-- Weighted pointwise values of the scalar Green response to a full
fine-lattice divergence source. -/
theorem retained_scalar_divergence_weighted_pointwise {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β₀ ε B₀ Bβ B'₀ B'β σ c M : ℝ}
    (hP : ScalarPhysicalPropagatorClaims hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hρ : 0 ≤ ρ) (hρr : ρ ≤ r / 8) (hScale : 4 * Real.log S.L ≤ (r / 8) * RM)
    (hσ : |σ| ≤ 4) (hB₀ : 0 ≤ B₀) (y base : Bp S) (x : Fine) (hx : x ∈ block[y])
    (hSum : (∑ p : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S y p))) ≤ c)
    (F : Fin 4 → Form) (hM : 0 ≤ M) (hF : ∀ i z, F i z ∈ G.lieC)
    (hWeight : ∀ (p : Bp S) i z, z ∈ block[p] →
      weight[ρ,p,base] * ‖F i z‖ ≤ spacing[p] ^ σ * M) :
    weight[ρ,y,base] * ‖Gp[hG,V,ΩD] (Ds1L (a₀ : ℂ) V F) x‖ ≤
      (S.L : ℝ) ^ (4 : ℝ) * B₀ * c * spacing[y] ^ (σ + 1) * M := by
  refine retained_pointwise_weighted_of_blocks hG (Gp[hG,V,ΩD] ∘ₗ Ds1L (a₀ : ℂ) V) y base x
    hρ hρr hScale hσ hSum hB₀ hM ?_ F hF hWeight
  intro p F' A hA hF' hSupp hNorm
  have h := (hP.sourcePointwise y p x hx false false 0 F' A hA hF' hNorm).1 hSupp
  rw [physicalScalarDivergence_backward] at h
  refine h.trans_eq ?_
  rw [Real.rpow_one]
  ring

end

end CoreLean.WalkLocal
