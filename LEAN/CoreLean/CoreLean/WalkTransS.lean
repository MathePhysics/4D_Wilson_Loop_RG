/-
`lem:walk-units`(i) as block bounds of the factor `F𝒟` (BALABAN_CORE.tex, the proof of `thm:walks`(iv) for the transposed
terms `G'^T_ω𝒟'`, whose last factor on the side of the argument is `h_{□₀}G'_{□₀}h_{□₀}𝒟'`).

* `FD_vanish`: `F_□𝒟μ` vanishes on the blocks of the points outside `ptsB`;
* `FDfac_bound`: on `ptsB`, `[F_□𝒟μ]_y ≤ √N Cuw1 a_{j(y)} Σ_{z ∈ ptsB} e^{-(7/8)δd(y, z)}[μ]_z`.
-/
module

public import CoreLean.WalkUnitsW
public import CoreLean.WalkUnitsL2SW2

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
  (heM : e + 1 ≤ S.mM)

/-- **`F𝒟` vanishes on the blocks of the points outside `ptsB`.** -/
lemma FD_vanish (U : Config N (SequenceAverages.N0 S)) (q : (WalkBridge.toScales S hM hR).Idx)
    (μ : Site (SequenceAverages.N0 S) → Mat) {y : Bp S} (hy : y ∉ ptsB hM hR q) (b : Bool) (κ : Fin 4) :
    nrmB S (Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q (Dd b U κ μ)) y = 0 := by
  refine le_antisymm (nrmB_le_of le_rfl fun x hx => ?_) (nrmB_nonneg _ _)
  have h0 : Blocks.dinf x x ≤ 1 := by rw [dinf_self'' S x]; omega
  rw [Ffac_zero hM hR hme heM U q _ (hW_zero_of_not_ptsB hM hR q hy hx h0), norm_zero]
/-- **The block bound of `F𝒟` on `ptsB`**, with the constant `√N Cuw1 a_{j(y)}`, given the data of `cube_fine_ops_U`. -/
theorem FDfac_bound [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
    {q : (WalkBridge.toScales S hM hR).Idx} (hq : (WalkBridge.toDomains S hM hR).InD q)
    (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) {α₁ η δ : ℝ}
    (H : ScalarHyp (cubeT hM hR hq hme heM) (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B) α₁
      (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))) η
      (cubeD (S := S) hM hR hq hme heM) δ)
    (hGp : Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) =
      SFCov.AdL0 (cubeT hM hR hq hme heM) u *
        Gp' (cubeT hM hR hq hme heM).toDomSeq (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))
          (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)))
          (cubeD (S := S) hM hR hq hme heM) * SFCov.AdL0 (cubeT hM hR hq hme heM) (fun x => (u x)⁻¹))
    (hbond : ∀ μ z, z ∈ nearD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) →
      U μ z = (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u μ z)
    {C1 C2 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    (μ : Site (SequenceAverages.N0 S) → Mat) {y : Bp S} (hy : y ∈ ptsB hM hR q) (b : Bool) (κ : Fin 4) :
    nrmB S (Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q (Dd b U κ μ)) y ≤
      Real.sqrt N * Cuw1 (cubeT hM hR hq hme heM) S N δ α₁ C1 ((S.toDomSeq).sc y.1) *
        ∑ z ∈ ptsB hM hR q, Real.exp (-(7 / 8 * δ * S.dF y.1 z.1)) * nrmB S μ z := by
  classical
  have hcn := CoreLean.WalkLocal.consts_nonneg (N := N) H
  have hδ := H.hδ0
  have hyQ : y.1 ∈ ptsQ hM hR (q := q) := (mem_ptsB hM hR).1 hy
  set ν : Site (SequenceAverages.N0 S) → ℝ := fun z => if hz : z ∈ detB S.toDomSeq then nrmB S μ ⟨z, hz⟩ else 0
    with hνdef
  have hν0 : ∀ z, 0 ≤ ν z := fun z => by simp only [hνdef]; split_ifs; exacts [nrmB_nonneg _ _, le_rfl]
  have hν : ∀ z ∈ ptsQ hM hR (q := q), ∀ x', bc S.toDomSeq x' = z → hs (μ x') ≤ ν z := by
    intro z hz x' hx'
    have hzD : z ∈ detB S.toDomSeq := (Finset.mem_filter.1 hz).1
    simp only [hνdef, dif_pos hzD]
    have := mem_blk_bc S x'
    rw [hx'] at this
    exact (hs_le_opNorm (Nat.pos_of_ne_zero (NeZero.ne N)) _).trans (norm_le_nrmB μ ⟨z, hzD⟩ this)
  set Ssum := ∑ z ∈ ptsB hM hR q, Real.exp (-(7 / 8 * δ * S.dF y.1 z.1)) * nrmB S μ z
  have hsum0 : 0 ≤ Ssum := Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _)
  have hconv : ∀ K : ℝ, ∑ z ∈ ptsQ hM hR (q := q), K * (Real.exp (-(7 / 8 * δ * S.dF y.1 z)) * ν z) = K * Ssum := by
    intro K
    rw [sum_ptsQ_eq, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [hνdef, dif_pos z.2]
  have hT : (cubeT hM hR hq hme heM).L = S.L := rfl
  have hsN := Real.sqrt_nonneg N
  have hW1 : 0 ≤ Cuw1 (cubeT hM hR hq hme heM) S N δ α₁ C1 ((S.toDomSeq).sc y.1) := by
    have := hcn.1; have := hcn.2
    have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
    unfold Cuw1; positivity
  have hsite : ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1,
      bc S.toDomSeq x = y.1 ∧ (S.toDomSeq).sc y.1 ≤ (q.1 : ℕ) + 1 := fun x hx => by
    have hbx : bc S.toDomSeq x = y.1 := bc_of_mem_blk S.toDomSeq y.2 hx
    refine ⟨hbx, ?_⟩
    have hn := near_of_ptsQ hM hR hq hM3 hyQ hbx
    have hs := sM_pos (S := S) q.1
    have h1 := sc_le_of_near hM hR hq (x := x) (by linarith)
    rw [← hbx, sc_bc]; exact h1
  refine nrmB_le_of (mul_nonneg (mul_nonneg hsN hW1) hsum0) fun x hx => ?_
  have hU := units_i_S hM hR hq hme heM hM3 U B u hu H hGp hbond hC10 hC1 hC20 hC2 hyQ (hsite x hx).1 μ ν hν0 hν κ
  rw [Ffac_eq_FU hM hR hme heM U hq]
  have h1 : hs (FU hM hR hq hme heM U (Dd b U κ μ) x) ≤ ∑ z ∈ ptsQ hM hR (q := q),
      Cu1 (cubeT hM hR hq hme heM) N δ α₁ (mh1 hM hR (q := q) C1) ((S.toDomSeq).sc y.1) *
        (Real.exp (-(7 / 8 * δ * S.dF y.1 z)) * ν z) := by
    cases b
    · rw [Dd_false]; exact hU.2.2.2.1
    · rw [Dd_true]; exact hU.2.2.1
  rw [hconv] at h1
  have hCu := Cu1_le hM hR (cubeT hM hR hq hme heM) hT q δ α₁ C1 hδ.le hcn.1 (hsite x hx).2
  exact (CoreLean.opNorm_le_sqrt_mul_hs _).trans ((mul_le_mul_of_nonneg_left
    (h1.trans (mul_le_mul_of_nonneg_right hCu hsum0)) hsN).trans (le_of_eq (by ring)))

end WalkLocal
end CoreLean

end
