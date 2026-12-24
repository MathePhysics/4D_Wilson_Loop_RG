/-
`prop:sf-vector-lower` of BALABAN_CORE.tex for a Dirichlet domain `Ω_D ⊃ Ω_1`, the step "The variational problem": at
the trivial configuration the projection of the domain is dominated by that of the torus, `‖P_Df‖ ≤ ‖P_𝕋f‖`, so that
the lower bound of the vector form on the torus (`vector_lower_torus`) holds for the form of `Ω_D`.

If `P_𝕋g = 0`, then `λ = G'_𝕋g` lies in the null space of `Q'`, hence vanishes at the sites of the layer `Γ_0`, where
the blocks are single sites, and so outside `Ω_1 ⊂ Ω_D`; and `g = D^*Dλ`, so that `G'_Dg = λ` (`Gp_null`) and
`P_Dg = 0`. Two Hermitian idempotents with nested kernels compare as `proj_le_of_ker`.

* `cen_zero`, `null_vanish`, `blk_zero_of_null`;
* `Pop_dir_le`, `formAD`, `vector_lower_dir`.
-/
module

public import CoreLean.SFCubeData
public import CoreLean.SFTwoLayers

@[expose] public section

open Finset Matrix

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SmallFieldDecay SmallFieldCoercivity
  SequenceOperators CompressedInverse SFLocal ConcretePairing SFBox SFBox.SeqDomBox PartitionUnity

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "NF" => SequenceAverages.N0 S
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
local notation "jj" => (S.toDomSeq).sc

/-- The centre of the block of the scale `0` of a site is the site. -/
lemma cen_zero (x : Site NF) : Blocks.cen S.L 0 x = x := by
  funext ν
  have h0 : Blocks.half S.L 0 = 0 := by simp [Blocks.half]
  simp only [Blocks.cen, Blocks.cen1, pow_zero, one_mul, Nat.div_one, h0, add_zero, ZMod.natCast_zmod_val]

/-- **The null space of `Q'` at the trivial configuration vanishes outside `Ω_1`**: at a site of the layer `Γ_0` the
block is the site itself. -/
theorem null_vanish {lam : Site NF → Mat}
    (hz : ∀ y ∈ detB S.toDomSeq, avgW S.toDomSeq (W1 S) y lam = 0) (x : Site NF) (hx : S.ef x ∉ S.Ω 1) :
    lam x = 0 := by
  have hsc : jj x = 0 := by
    by_contra h
    have := ((S.toDomSeq).mem_iff x 1).2 (by omega)
    rw [S.mem_toDomSeq_Ω] at this
    exact hx this
  have hbc : bc S.toDomSeq x = x := by
    show Blocks.cen S.L (jj x) x = x
    rw [hsc]; exact cen_zero S x
  have hy : x ∈ detB S.toDomSeq := hbc ▸ bc_mem_detB S x
  have h := (avgW_triv_eq_zero_iff S S.toDomSeq hy lam).1 (hz x hy)
  rw [hsc] at h
  have hB : Blk S.toDomSeq 0 x = {x} := by
    ext x'
    simp only [Blk, mem_filter, mem_univ, true_and, mem_singleton]
    show Blocks.cen S.L 0 x' = x ↔ x' = x
    rw [cen_zero]
  rw [hB, sum_singleton] at h
  exact h

/-- If `Q'h` vanishes on `𝐁`, then its restriction to `𝐁_D` vanishes. -/
lemma blk_zero_of_null (D : SeqDom) (ΩD : Set (Site (SequenceAverages.N0 D)))
    (W : Site (SequenceAverages.N0 D) → Site (SequenceAverages.N0 D) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (h : Site (SequenceAverages.N0 D) → Mat) (hz : ∀ y ∈ detB D.toDomSeq, avgW D.toDomSeq W y h = 0) :
    blkL D ΩD (avgL D W h) = 0 := by
  ext1 c
  simp only [blkL, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
  show emb (avgW D.toDomSeq W c.1 h) = _
  rw [hz _ ((BD_sub D ΩD) c.2)]
  ext p; simp [emb, vecOf]

/-- **The projection of a Dirichlet domain is dominated by that of the torus** at the trivial configuration:
`‖P_Df‖² ≤ ‖P_𝕋f‖²` for `Ω_D ⊃ Ω_1`. -/
theorem Pop_dir_le [NeZero N] (ΩD : Set (Site NF)) (hD : ∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩD) (f : Site NF → Mat) :
    ∑ x, hs2 (Pop S (X0 S) (W1 S) ΩD f x) ≤ ∑ x, hs2 (Pop S (X0 S) (W1 S) Set.univ f x) := by
  have hbT := hb_triv (N := N) (S := S) Set.univ
  have hbD := hb_triv (N := N) (S := S) ΩD
  refine proj_le_of_ker S (Pop S (X0 S) (W1 S) Set.univ) (Pop S (X0 S) (W1 S) ΩD)
    (Pop_idem S _ _ _ hbT) (Pop_idem S _ _ _ hbD) (Pop_herm_triv S ΩD hbD) (Pop_norm_triv S ΩD hbD)
    (fun g hg => ?_) f
  set lam := Gp' S.toDomSeq (cfgX (X0 S)) (W1 S) Set.univ g
  have h1 : ∀ y ∈ detB S.toDomSeq, avgW S.toDomSeq (W1 S) y lam = 0 :=
    (blk_zero_iff S (W1 S) lam).1 ((Pop_eq_zero_iff S _ _ _ hbT g).1 hg)
  -- `D^*Dλ = g`
  have hDD : Ds1L a1 (cfgX (X0 S)) (D0L a1 (cfgX (X0 S)) lam) = g := by
    have hN : Ncon S.toDomSeq (W1 S) lam = 0 := by
      funext x
      unfold Ncon
      rw [h1 _ (bc_mem_detB S x)]
      simp only [Ad, Matrix.mul_zero, Matrix.zero_mul, smul_zero, Pi.zero_apply]
    have hT : piD Set.univ (DeltaS S.toDomSeq (cfgX (X0 S)) (W1 S) lam) = piD Set.univ g :=
      P_T_cinv (P := piD Set.univ) (T := DeltaS S.toDomSeq (cfgX (X0 S)) (W1 S)) (piD_idem _)
        (hK_triv S Set.univ) g
    rw [piD_univ, piD_univ, DeltaS_eq, hN, add_zero] at hT
    exact hT
  -- `λ` vanishes outside `Ω_D`
  have hlamD : piD ΩD lam = lam := by
    funext x
    rw [piD_apply]
    by_cases hx : x ∈ ΩD
    · simp [Set.indicator_apply, hx]
    · have : S.ef x ∉ S.Ω 1 := fun h => hx (hD x h)
      simp [Set.indicator_apply, hx, null_vanish S h1 x this]
  have hG : Gp' S.toDomSeq (cfgX (X0 S)) (W1 S) ΩD g = lam := by
    rw [← hDD]
    exact Gp_null S (X0 S) (W1 S) ΩD (hK_triv S ΩD) hlamD h1
  refine (Pop_eq_zero_iff S _ _ _ hbD g).2 ?_
  rw [hG]
  exact blk_zero_of_null S ΩD (W1 S) lam h1

/-- **The vector form of the trivial configuration with the Dirichlet domain `Ω_D`**:
`⟨A^*, Δ^F_𝖺A⟩ - ⟨(∂^*A)^*, P_D∂^*A⟩`. -/
def formAD [NeZero N] (ΩD : Set (Site NF)) (A : Fin 4 → Site NF → Mat) : ℝ :=
  formF S A - N * ∑ x, hs2 (Pop S (X0 S) (W1 S) ΩD (Ds1L a1 (cfgX (X0 S)) A) x)

lemma formA_le_formAD [NeZero N] (ΩD : Set (Site NF)) (hD : ∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩD)
    (A : Fin 4 → Site NF → Mat) : formA S A ≤ formAD S ΩD A := by
  have h := Pop_dir_le S ΩD hD (Ds1L a1 (cfgX (X0 S)) A)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  unfold formA formAD
  nlinarith [mul_le_mul_of_nonneg_left h hN]

/-- **`prop:sf-vector-lower` for a Dirichlet domain `Ω_D ⊃ Ω_1`**: `formF(A) ≤ 2C_loc formA_D(A)`, from the bound on the
torus and `Pop_dir_le`. -/
theorem vector_lower_dir [NeZero N] (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {δ : ℝ}
    (H : ScalarHyp (N := N) S (X0 S) 0 (W1 S) 0 Set.univ δ)
    (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ RMS) (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ RMS)
    (hsmallT : CTd S N δ 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ gammaB N / 4)
    (hRMθs : 32 * Real.log S.L / (thetaB S N δ / 2) ≤ RMS)
    (hRMθc : (S.toContSeq).r1 (1 / 2) (7 / 16 * thetaB S N δ) ≤ RMS)
    (hRMsum : (S.toContSeq).r1 (1 / 2) (7 / 32 * thetaB S N δ) ≤ RMS)
    (hRMsum2 : (S.toContSeq).r1 (1 / 2) (7 / 32 * thetaB S N δ / 2) ≤ RMS)
    (hRMss : 32 * Real.log S.L / (2 * (7 / 32 * thetaB S N δ)) ≤ RMS)
    (hR1 : 1 ≤ S.R) (hRM2 : 2 * (S.L : ℝ) ≤ RMS) (hRMn : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hcutS : 8 * Real.exp (-(2 * (kap0 S N δ * (((S.L ^ S.mM : ℕ) : ℝ) / S.L)))) *
      Kbar S.L (kap0 S N δ) (CIone S N δ (kap0 S N δ)) Cbump ≤ 1 / 16)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1) (hΘ : ThetaIMS S N δ (Cloc S.L) ε ≤ 1 / 2)
    (ΩD : Set (Site NF)) (hD : ∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩD) (A : Fin 4 → Site NF → Mat) :
    formF S A ≤ 2 * Cloc S.L * formAD S ΩD A := by
  have h := vector_lower_torus S hM hR H hRMb hRMs4 hsmallT hRMθs hRMθc hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS
    hε0 hε hΘ A
  have hC : 0 ≤ 2 * Cloc S.L := by have := Cloc_nonneg S.L; linarith
  exact h.trans (mul_le_mul_of_nonneg_left (formA_le_formAD S ΩD hD A) hC)

end SFBounds
end CoreLean

end
