module

public import CoreLean.WalkVectorDirichletFactors
public import CoreLean.WalkGRemainder
public import CoreLean.WalkCount

@[expose] public section

/-! Summation of the vector factors over the retained walk cubes. -/

namespace CoreLean
namespace WalkGSeries

open BlockInterp
open scoped Matrix.Norms.L2Operator

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {X ι β D : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
  [Fintype β] [DecidableEq β] [Fintype D]

/-- The sum for a family supported in its output blocks. The multiplicity
is taken at the block of the output site. -/
theorem sum_blocks_on_output (Tq : D → Module.End ℂ (ι → X → Mat))
    (pts : D → Finset β) (bl : X → β) (d : β → β → ℝ) {δ b : ℝ} (hb : 0 ≤ b)
    (hcount : ∀ y, (Finset.univ.filter fun q => y ∈ pts q).card ≤ 48)
    (hout : ∀ q f i x, bl x ∉ pts q → Tq q f i x = 0)
    (hT : ∀ q y' f M, (∀ i x, ‖f i x‖ ≤ M) → (∀ i x, bl x ≠ y' → f i x = 0) →
      ∀ i x, ‖Tq q f i x‖ ≤ b * Real.exp (-(δ * d (bl x) y')) * M)
    (y' : β) (f : ι → X → Mat) (M : ℝ) (hf : ∀ i x, ‖f i x‖ ≤ M)
    (hs : ∀ i x, bl x ≠ y' → f i x = 0) (i : ι) (x : X) :
    ‖(∑ q, Tq q) f i x‖ ≤ 48 * b * Real.exp (-(δ * d (bl x) y')) * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hf i x)
  let cubes := Finset.univ.filter fun q => bl x ∈ pts q
  let bound := b * Real.exp (-(δ * d (bl x) y')) * M
  have hsum : (∑ q, Tq q) f i x = ∑ q ∈ cubes, Tq q f i x := by
    rw [LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply]
    refine (Finset.sum_filter_of_ne fun q _ hq => ?_).symm
    by_contra h
    exact hq (hout q f i x h)
  calc
    ‖(∑ q, Tq q) f i x‖ = ‖∑ q ∈ cubes, Tq q f i x‖ := by rw [hsum]
    _ ≤ ∑ q ∈ cubes, ‖Tq q f i x‖ := norm_sum_le _ _
    _ ≤ ∑ _q ∈ cubes, bound := Finset.sum_le_sum fun q _ => hT q y' f M hf hs i x
    _ = (cubes.card : ℝ) * bound := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 48 * bound := mul_le_mul_of_nonneg_right (by exact_mod_cast hcount (bl x)) (by
      dsimp only [bound]
      positivity)
    _ = _ := by dsimp only [bound]; ring

/-- The (L^2) remainder estimate with input support on the forward
factors and output support on the transposed factors. -/
theorem remainder_L2_of_transpose_output [NeZero N] (a4 : ℝ) (ha : 0 ≤ a4)
    (Tq Tqt : D → Module.End ℂ (ι → X → Mat))
    (hpair : ∀ f φ, ∑ x, ∑ i, ntr ((∑ q, Tq q) f i x * φ i x) =
      ∑ x', ∑ i', ntr (f i' x' * (∑ q, Tqt q) φ i' x'))
    (pts : D → Finset β) (bl : X → β) (d : β → β → ℝ) {δ b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hcount : ∀ y, (Finset.univ.filter fun q => y ∈ pts q).card ≤ 48)
    (hsum : ∀ y, ∑ y', Real.exp (-(δ * d y y')) ≤ c)
    (hT : ∀ q y' f M, (∀ i x, ‖f i x‖ ≤ M) → (∀ i x, bl x ≠ y' → f i x = 0) →
      (y' ∉ pts q → Tq q f = 0) ∧ ∀ i x, ‖Tq q f i x‖ ≤ b * Real.exp (-(δ * d (bl x) y')) * M)
    (hout : ∀ q f i x, bl x ∉ pts q → Tqt q f i x = 0)
    (hTt : ∀ q y' f M, (∀ i x, ‖f i x‖ ≤ M) → (∀ i x, bl x ≠ y' → f i x = 0) →
      ∀ i x, ‖Tqt q f i x‖ ≤ b * Real.exp (-(δ * d (bl x) y')) * M)
    (f : ι → X → Mat) :
    ∑ x, a4 * ∑ i, hs2 ((∑ q, Tq q) f i x) ≤
      (N : ℝ) ^ 3 * (48 * b * c) * (48 * b * c) * ∑ x, a4 * ∑ i, hs2 (f i x) :=
  L2_of_blocks a4 ha _ _ hpair bl d (by positivity : (0 : ℝ) ≤ 48 * b) hc hsum
    (fun y' f M hf hs i x => sum_blocks Tq pts bl d hb hcount hT y' f M hf hs i x)
    (fun y' f M hf hs i x => sum_blocks_on_output Tqt pts bl d hb hcount hout hTt y' f M hf hs i x) f

end WalkGSeries

namespace WalkLocal

open Lattices WalkBridge PartitionUnity SFBounds SmallFieldBlocks CompressedInverse SequenceOperators
open scoped Matrix.Norms.L2Operator

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The actual vector factor before projecting its output. -/
noncomputable def vectorDirichletFactor (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) : Module.End ℂ Forms :=
  let A := Asop S hG U
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (S.ef ⁻¹' ΩD)
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  let H : Module.End ℂ Forms := HL (hWDir S hM hR hD q)
  WalkIdentities.Wfac A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U q) H *
    vectorCubeGreen hM hR hme heM hD hG U q * H

/-- A nonzero retained cutoff lies in a block of the walk support. -/
lemma dir_cutoff_block_mem {q : (WalkBridge.toScales S hM hR).Idx} {x : Fine}
    (hn : hWDir S hM hR hD q x ≠ 0) :
    (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) ∈ ptsB hM hR q := by
  classical
  rw [mem_ptsB]
  exact Finset.mem_filter.mpr ⟨bc_mem_detB S x, x, rfl, x,
    by rw [dinf_self'' S]; omega, dir_cutoff_ne_zero hM hR hD hn⟩

/-- A source block outside the torus support set cannot contribute to a
clipped vector factor, via its initial cutoff. -/
theorem vector_dirichlet_factor_vanish (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) {y : Bp S} (hy : y ∉ ptsB hM hR q)
    (J : Forms) (hJ : ∀ i x, (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) ≠ y → J i x = 0) :
    vectorDirichletFactor hM hR hme heM hD hG U q J = 0 := by
  have hzero : HL (hWDir S hM hR hD q) J = 0 := by
    funext i x
    change (hWDir S hM hR hD q x : ℂ) • J i x = 0
    by_cases h : (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) = y
    · have hh : hWDir S hM hR hD q x = 0 := by
        by_contra hn
        exact hy (h ▸ dir_cutoff_block_mem hM hR hD hn)
      simp [hh]
    · rw [hJ i x h, smul_zero]
  unfold vectorDirichletFactor
  simp only [mul_apply_eq_comp, hzero, map_zero]

/-- The final cutoff confines a transposed factor to its output blocks. -/
theorem vector_dirichlet_transpose_vanish (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (J : Forms) (i : Fin 4) (x : Fine)
    (hx : (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) ∉ ptsB hM hR q) :
    vectorDirichletFactorT hG hM hR hme heM hD U q J i x = 0 := by
  have h0 : hWDir S hM hR hD q x = 0 := by
    by_contra hn
    exact hx (dir_cutoff_block_mem hM hR hD hn)
  have hz (f : Forms) : HL (hWDir S hM hR hD q) f i x = 0 := by
    change (hWDir S hM hR hD q x : ℂ) • f i x = 0
    simp [h0]
  unfold vectorDirichletFactorT
  simp only [mul_apply_eq_comp]
  exact hz _
-- The summation theorem is instantiated at the compressed endomorphisms.
/-- The retained vector remainder is contractive once the individual
factor bounds have the stated decay and size. Projection of the input
costs at most `√N`, and each source block meets at most 48 cutoffs. -/
theorem vector_remainder_compressed_norm_lt_one (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {δ b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : ∀ y : Bp S, ∑ y' : Bp S, Real.exp (-(δ * S.dF y.1 y'.1)) ≤ c)
    (hbound : ∀ q (y' : Bp S) (J : Forms) (M : ℝ), (∀ i x, ‖J i x‖ ≤ M) →
      (∀ i x, (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) ≠ y' → J i x = 0) →
      ∀ i x, ‖(piF1 hG (S.ef ⁻¹' ΩD) *
        vectorDirichletFactor hM hR hme heM hD hG U q) J i x‖ ≤
        b * Real.exp (-(δ * S.dF (bc S.toDomSeq x) y'.1)) * M)
    (hsmall : 48 * b * c * Real.sqrt N < 1) :
    let P : Module.End ℂ Forms := piF1 hG (S.ef ⁻¹' ΩD)
    let A := Asop S hG U
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (S.ef ⁻¹' ΩD)
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let H : (WalkBridge.toScales S hM hR).Idx → Module.End ℂ Forms :=
      fun q => HL (hWDir S hM hR hD q)
    let R := WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H
      (vectorCubeGreen hM hR hme heM hD hG U)
    ‖LinearMap.toContinuousLinearMap ((P * R) * P)‖ < 1 := by
  classical
  dsimp only
  let D := S.ef ⁻¹' ΩD
  let P : Module.End ℂ Forms := piF1 hG D
  let A := Asop S hG U
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  let H (q : (WalkBridge.toScales S hM hR).Idx) : Module.End ℂ Forms :=
    HL (hWDir S hM hR hD q)
  let F := vectorDirichletFactor hM hR hme heM hD hG U
  let Tq (q : (WalkBridge.toScales S hM hR).Idx) := P * F q
  let bl (x : Fine) : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let d (y y' : Bp S) := S.dF y.1 y'.1
  let R := WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U)
    H (vectorCubeGreen hM hR hme heM hD hG U)
  have hP (J : Forms) (M : ℝ) (hJ : ∀ i x, ‖J i x‖ ≤ M) (i : Fin 4) (x : Fine) :
      ‖P J i x‖ ≤ Real.sqrt N * M := by
    have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hJ i x)
    change ‖(bondsOf D i).indicator (fun z => piProj hG (J i z)) x‖ ≤ _
    by_cases hx : x ∈ bondsOf D i
    · rw [Set.indicator_of_mem hx]
      exact (WalkGSeries.norm_piProj_le hG (J i x)).trans
        (mul_le_mul_of_nonneg_left (hJ i x) (Real.sqrt_nonneg _))
    · rw [Set.indicator_of_notMem hx, norm_zero]
      positivity
  have hsumR : ∑ q, Tq q = P * R := by
    dsimp only [R, WalkIdentities.RG, Tq]
    rw [Finset.mul_sum]
    rfl
  have hn := WalkGSeries.remainder_small Tq P (ptsB hM hR) bl d hb hc (Real.sqrt_nonneg N)
    (card_ptsB_le hM hR hM3) hsum (fun q y' J M hJ₀ hJ => ⟨fun hy => ?_, hbound q y' J M hJ₀ hJ⟩)
    hP hsmall
  · rw [hsumR] at hn
    exact hn
  · change P (F q J) = 0
    rw [vector_dirichlet_factor_vanish hM hR hme heM hD hG U q hy J hJ, map_zero]

end WalkLocal
end CoreLean
