/-
The factors `E' = h_□G'_□K'(h_□)` of the transposed walk terms `G'^T_ω` (BALABAN_CORE.tex, `thm:walks`(iv)), with constants
uniform in the cube: the block bound in the sup norms and the Hölder bound of `ζE'w` at the points of `ptsB`, both of
the size `M^{-1}` (`m₁a_y ≤ K₁`, `m₂a_y² ≤ K₂`).

* `Epfac_apply`: `E'_□μ = h_□G'_□(K'(h_□)μ)` with the operator of the given sequence;
* `Ep_vanish`: `E'_□μ` vanishes on the blocks of the points outside `ptsB`;
* `QV_mul`, `QS_mul`: `QV·a_j`, `QS·a_j` do not depend on `j`;
* `bSE`, `EpFac_bound`: `[E'_□μ]_y ≤ b_{SE}Σ_{z ∈ ptsB} e^{-(7/8)δd(y, z)}[μ]_z`.
-/
import CoreLean.WalkUnitsHS8
import CoreLean.WalkHolderT
import CoreLean.WalksGT

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SFLocal LocalLaplacian InteriorSchauder
  SmallFieldDecay SmallFieldCoercivity SequenceOperators CompressedInverse SFBounds WalkBridge PartitionUnity WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- `QV·a_j` does not depend on `j`. -/
lemma QV_mul (T : SeqDom) (N : ℕ) (δ β Zβ Zi : ℝ) (j : ℕ) :
    QV T N δ β Zβ Zi j * (T.L : ℝ) ^ j = (Zβ + Zi) * (2 * (Real.sqrt N * (C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) *
      T.L * Real.exp (8 * T.L * δ))) + (Real.sqrt N * (Ksfb (4 * N * (T.L : ℝ) ^ 4) β * CTh T δ (Csc T N)) +
        2 * T.L * (Real.sqrt N * (C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * T.L * Real.exp (8 * T.L * δ))))) := by
  have hL0 : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
  have ha : (0 : ℝ) < (T.L : ℝ) ^ j := by positivity
  unfold QV
  field_simp

/-- `QS·a_j` does not depend on `j`. -/
lemma QS_mul (T : SeqDom) (N : ℕ) (δ : ℝ) (j : ℕ) :
    QS T N δ j * (T.L : ℝ) ^ j = C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * T.L * Real.exp (8 * T.L * δ) := by
  have hL0 : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
  have ha : (0 : ℝ) < (T.L : ℝ) ^ j := by positivity
  unfold QS
  field_simp

/-- The constant of the uniform block bound of `E'`. -/
def bSE (T S : SeqDom) (N : ℕ) (δ C1 C2p : ℝ) : ℝ :=
  Real.sqrt N * (C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * T.L * Real.exp (8 * T.L * δ) *
    (Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3) * (16 * T.L * Csc T N *
      ((4 * N + 9) * (T.L : ℝ) ^ 4 * ((776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM) +
        8 * (T.L : ℝ) ^ 6 * ((1000 * C2p + 6000000 * max C1 3 ^ 2) * S.L ^ 4 / (S.L : ℝ) ^ S.mM))))

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
  (heM : e + 1 ≤ S.mM)

/-- **`E'_□μ = h_□G'_□(K'(h_□)μ)`.** -/
lemma Epfac_apply (U : Config N (SequenceAverages.N0 S)) (q : (WalkBridge.toScales S hM hR).Idx)
    (μ : Site (SequenceAverages.N0 S) → Mat) (x : Site (SequenceAverages.N0 S)) :
    Epfac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q μ x =
      hmul (hW S hM hR q) (GC hM hR hme heM U q (fun z => commE S.toDomSeq U (Wf S U) (hW S hM hR q) z μ)) x := by
  simp only [Epfac, Kp, ContinuousLinearMap.coe_mul, Function.comp_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.coe_sub', Pi.sub_apply, hC_apply, DeltaC_apply]
  rfl

set_option maxHeartbeats 1600000 in
/-- **`E'_□μ` vanishes on the blocks of the points outside `ptsB`.** -/
lemma Ep_vanish (U : Config N (SequenceAverages.N0 S)) (q : (WalkBridge.toScales S hM hR).Idx)
    (μ : Site (SequenceAverages.N0 S) → Mat) {y : Bp S} (hy : y ∉ ptsB hM hR q) :
    nrmB S (Epfac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q μ) y = 0 := by
  refine le_antisymm (nrmB_le_of le_rfl fun x hx => ?_) (nrmB_nonneg _ _)
  have h0 : Blocks.dinf x x ≤ 1 := by rw [dinf_self'' S x]; omega
  rw [Epfac_apply, norm_le_zero_iff]
  simp [hmul, hW_zero_of_not_ptsB hM hR q hy hx h0]


set_option maxHeartbeats 25600000 in
/-- **The block bound of `E'_□` on `ptsB`**, uniform in the cube. -/
theorem EpFac_bound [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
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
    (hDl : piD (N := N) (n := SequenceAverages.N0 (cubeT hM hR hq hme heM)) (cubeD (S := S) hM hR hq hme heM) *
        DeltaS (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) =
      piD (N := N) (n := SequenceAverages.N0 (cubeT hM hR hq hme heM)) (cubeD (S := S) hM hR hq hme heM) *
        DeltaS (cubeT hM hR hq hme heM).toDomSeq
          ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)
          (Wf (cubeT hM hR hq hme heM)
            ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)))
    (hDg : DeltaS (cubeT hM hR hq hme heM).toDomSeq
          ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)
          (Wf (cubeT hM hR hq hme heM)
            ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)) *
        SFCov.AdL0 (cubeT hM hR hq hme heM) u =
      SFCov.AdL0 (cubeT hM hR hq hme heM) u *
        DeltaS (cubeT hM hR hq hme heM).toDomSeq
          (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))
          (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))))
    (hbond : ∀ μ z, z ∈ nearD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) →
      U μ z = (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u μ z)
    {C1 C2 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    (μ : Site (SequenceAverages.N0 S) → Mat) {y : Bp S} (hy : y ∈ ptsB hM hR q) :
    nrmB S (Epfac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q μ) y ≤
      bSE (cubeT hM hR hq hme heM) S N δ C1 C2 *
        ∑ z ∈ ptsB hM hR q, Real.exp (-(7 / 8 * δ * S.dF y.1 z.1)) * nrmB S μ z := by
  classical
  set T := cubeT hM hR hq hme heM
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
  have hconvδ : ∀ K : ℝ, 0 ≤ K →
      ∑ z ∈ ptsQ hM hR (q := q), K * (Real.exp (-(δ * S.dF y.1 z)) * ν z) ≤ K * Ssum := by
    intro K hK
    rw [← hconv K]
    refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (hν0 z)) hK
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have := S.dF_nonneg y.1 z
    nlinarith
  -- the uniform constant
  have hsy := ptsQ_scale hM hR hq hM3 hyQ
  set m1 := mh1 hM hR (q := q) C1
  set m2 := mh2 hM hR (q := q) C1 C2
  set K1 := (776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM
  set K2 := (1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 4 / (S.L : ℝ) ^ S.mM
  have hm1 : m1 * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 ≤ K1 := mh1_le hM hR q C1 hsy.2
  have hm2 : m2 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) ≤ K2 := mh2_le hM hR q C1 C2 hC20 hsy.2
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have hcn' := CoreLean.SFBounds.consts_nonneg T hδ.le hCs (by positivity : (0 : ℝ) ≤ 4 * N * (T.L : ℝ) ^ 4) H.hα0
  have hC2' := hcn'.1
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set a := (S.L : ℝ) ^ (S.toDomSeq).sc y.1 with ha
  have h2 : (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) = a ^ 2 := by rw [ha, ← pow_mul]; ring_nf
  have h3 : (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y.1) = a ^ 3 := by rw [ha, ← pow_mul]; ring_nf
  rw [h2] at hm2
  have hTL : (T.L : ℝ) = (S.L : ℝ) := rfl
  have hQS := QS_mul T N δ ((S.toDomSeq).sc y.1)
  simp only [hTL] at hQS
  have hKS : QS T N δ ((S.toDomSeq).sc y.1) * (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3) * (16 * S.L * Csc T N *
        ((4 * N + 9) * m1 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) +
          8 * m2 * (S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y.1))) ≤
      bSE T S N δ C1 C2 / Real.sqrt N := by
    have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
    rw [h2, h3]
    have e : QS T N δ ((S.toDomSeq).sc y.1) * (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3) * (16 * S.L * Csc T N *
        ((4 * N + 9) * m1 * (S.L : ℝ) ^ 4 * a ^ 2 + 8 * m2 * (S.L : ℝ) ^ 6 * a ^ 3)) =
        (QS T N δ ((S.toDomSeq).sc y.1) * (S.L : ℝ) ^ (S.toDomSeq).sc y.1) * (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3) *
          (16 * S.L * Csc T N * ((4 * N + 9) * (S.L : ℝ) ^ 4 * (m1 * a) + 8 * (S.L : ℝ) ^ 6 * (m2 * a ^ 2))) := by
      rw [ha]; ring
    rw [e, hQS]
    unfold bSE
    simp only [hTL]
    rw [mul_div_cancel_left₀ _ hsN.ne']
    have hpre : (0 : ℝ) ≤ SFBounds.C2 T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) * S.L * Real.exp (8 * S.L * δ) *
        (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3) * (16 * S.L * Csc T N) := by positivity
    have hin : (4 * N + 9) * (S.L : ℝ) ^ 4 * (m1 * a) + 8 * (S.L : ℝ) ^ 6 * (m2 * a ^ 2) ≤
        (4 * N + 9) * (S.L : ℝ) ^ 4 * K1 + 8 * (S.L : ℝ) ^ 6 * K2 := by
      have hc1 : (0 : ℝ) ≤ (4 * N + 9) * (S.L : ℝ) ^ 4 := by positivity
      have hc2 : (0 : ℝ) ≤ 8 * (S.L : ℝ) ^ 6 := by positivity
      exact add_le_add (mul_le_mul_of_nonneg_left hm1 hc1) (mul_le_mul_of_nonneg_left hm2 hc2)
    calc SFBounds.C2 T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) * S.L * Real.exp (8 * S.L * δ) *
          (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3) *
          (16 * S.L * Csc T N * ((4 * N + 9) * (S.L : ℝ) ^ 4 * (m1 * a) + 8 * (S.L : ℝ) ^ 6 * (m2 * a ^ 2)))
        = (SFBounds.C2 T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) * S.L * Real.exp (8 * S.L * δ) *
          (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3) * (16 * S.L * Csc T N)) *
          ((4 * N + 9) * (S.L : ℝ) ^ 4 * (m1 * a) + 8 * (S.L : ℝ) ^ 6 * (m2 * a ^ 2)) := by ring
      _ ≤ (SFBounds.C2 T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) * S.L * Real.exp (8 * S.L * δ) *
          (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3) * (16 * S.L * Csc T N)) *
          ((4 * N + 9) * (S.L : ℝ) ^ 4 * K1 + 8 * (S.L : ℝ) ^ 6 * K2) := mul_le_mul_of_nonneg_left hin hpre
      _ = _ := by ring
  have hKS0 : 0 ≤ QS T N δ ((S.toDomSeq).sc y.1) * (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3) * (16 * S.L * Csc T N *
        ((4 * N + 9) * m1 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) +
          8 * m2 * (S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y.1))) := by
    have hQ := QS_nonneg T N δ ((S.toDomSeq).sc y.1)
    have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hW_first hM hR hC10 hC1 q y.1 0).1
    have hm20 : 0 ≤ m2 := (abs_nonneg _).trans (hW_second hM hR hC10 hC1 hC20 hC2 q y.1 0)
    positivity
  have hsN := Real.sqrt_nonneg N
  refine nrmB_le_of (mul_nonneg (by unfold bSE; positivity) hsum0) fun x hx => ?_
  rw [Epfac_apply, GC_apply hM hR hme heM U hq]
  have hx0 : (dinf x y.1 : ℝ) < 2 * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 := by
    have := dinf_lt_of_blk S hx
    have : (0 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y.1 := by positivity
    linarith
  have hU := units_i_Ep_S hM hR hq hme heM hM3 U B u hu H hGp hDl hDg hbond hC10 hC1 hC20 hC2 hyQ hx0 μ ν hν0 hν
  refine (opNorm_le_sqrt_mul_hs _).trans ?_
  have h1 := hU.trans (hconvδ _ hKS0)
  have hsNp : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  calc Real.sqrt N * hs _ ≤ Real.sqrt N * ((bSE T S N δ C1 C2 / Real.sqrt N) * Ssum) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hKS hsum0)) hsN
    _ = bSE T S N δ C1 C2 * Ssum := by field_simp

end WalkLocal
end CoreLean

end
