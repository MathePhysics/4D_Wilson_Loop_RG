/-
The Hölder bound of the factor `F𝒟` with constants uniform in the cube (BALABAN_CORE.tex, `lem:walk-units`(ii) for `ζF𝒟λ`;
the transposed walk terms of length `0`, `G'^T_{(□₀)}𝒟'λ = F_{□₀}𝒟'λ`).

* `bHFD`, `HFDfac_bound`: for `y ∈ ptsB`, `‖ζF_□𝒟w‖^{(j(y))}_β ≤ b_{HFD}(j(y))Σ_{z ∈ ptsB} e^{-(7/8)δd(y, z)}[w]_z`, from
  `units_ii_FD_S` with `QV·a_j = (Z_β' + Z_∞)Q_c`, `m₁a_y ≤ K₁`, and `Cu1_two_le`.
-/
module

public import CoreLean.WalkHolderTE2

@[expose] public section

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

/-- The constant of the uniform Hölder bound of `ζF𝒟w` at the scale `j`. -/
def bHFD (T S : SeqDom) (N : ℕ) (δ α₁ β C1 Zβ Zi : ℝ) (j : ℕ) : ℝ :=
  ((Zβ + Zi * ((776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM) + Zi) * Qc T N δ β *
      (Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3) *
      (16 * T.L * Csc T N * (2 * (T.L : ℝ) ^ 4 + 2 * (T.L : ℝ) ^ 6 * ((776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM))) +
    12 * T.L * α₁ * (Zi * (Real.sqrt N *
      (((2 * T.L * Real.exp (7 / 8 * δ * (T.L + 4)) * Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ +
          8 * Real.exp (7 / 8 * δ * (T.L + 2)) * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) * (T.L : ℝ) ^ 2 +
        2 * Real.exp (7 / 8 * δ * (T.L + 2)) * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L : ℝ) ^ 4 *
          ((776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM)) * Real.exp (7 / 8 * δ * (8 * T.L + 2)))))) *
    (T.L : ℝ) ^ j

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
  (heM : e + 1 ≤ S.mM)

/-- **The Hölder bound of `ζF_□𝒟w` on `ptsB`**, uniform in the cube. -/
theorem HFDfac_bound [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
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
    (b : Bool) (κ : Fin 4) (w : Site (SequenceAverages.N0 S) → Mat) {y : Bp S} (hy : y ∈ ptsB hM hR q)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hζs : ∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y.1 ≤ (dinf x y.1 : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y.1 →
      |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y.1) ^ β) :
    Transports.holderNorm S.L ((S.toDomSeq).sc y.1) U β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
          Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q (Dd b U κ w) x) ≤
      bHFD (cubeT hM hR hq hme heM) S N δ α₁ β C1 Zβ Zi ((S.toDomSeq).sc y.1) *
        ∑ z ∈ ptsB hM hR q, Real.exp (-(7 / 8 * δ * S.dF y.1 z.1)) * nrmB S w z := by
  classical
  set T := cubeT hM hR hq hme heM
  have hδ := H.hδ0
  have hα0 := H.hα0
  have hyQ : y.1 ∈ ptsQ hM hR (q := q) := (mem_ptsB hM hR).1 hy
  set ν : Site (SequenceAverages.N0 S) → ℝ := fun z => if hz : z ∈ detB S.toDomSeq then nrmB S w ⟨z, hz⟩ else 0
    with hνdef
  have hν0 : ∀ z, 0 ≤ ν z := fun z => by simp only [hνdef]; split_ifs; exacts [nrmB_nonneg _ _, le_rfl]
  have hν : ∀ z ∈ ptsQ hM hR (q := q), ∀ x', bc S.toDomSeq x' = z → hs (w x') ≤ ν z := by
    intro z hz x' hx'
    have hzD : z ∈ detB S.toDomSeq := (Finset.mem_filter.1 hz).1
    simp only [hνdef, dif_pos hzD]
    have := mem_blk_bc S x'
    rw [hx'] at this
    exact (hs_le_opNorm (Nat.pos_of_ne_zero (NeZero.ne N)) _).trans (norm_le_nrmB w ⟨z, hzD⟩ this)
  set Ssum := ∑ z ∈ ptsB hM hR q, Real.exp (-(7 / 8 * δ * S.dF y.1 z.1)) * nrmB S w z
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
    nlinarith only [this, hδ]
  rw [Ffac_eq_FU hM hR hme heM U hq]
  have h := units_ii_FD_S hM hR hq hme heM hM3 U B u hu H hGp hbond hC10 hC1 hC20 hC2 b κ hyQ hβ0 hβ1 ζ hZβ hZi
    hζs hζb hζm w ν hν0 hν
  refine h.trans ?_
  -- the uniform constants
  have hsy := ptsQ_scale hM hR hq hM3 hyQ
  set m1 := mh1 hM hR (q := q) C1
  set K1 := (776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM
  have hm1 : m1 * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 ≤ K1 := mh1_le hM hR q C1 hsy.2
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hW_first hM hR hC10 hC1 q y.1 0).1
  have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  have hK1 : 0 ≤ K1 := by positivity
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have hcn' := CoreLean.SFBounds.consts_nonneg T hδ.le hCs (by positivity : (0 : ℝ) ≤ 4 * N * (T.L : ℝ) ^ 4) hα0
  have hC2' := hcn'.1
  have hc1 : 0 ≤ (T.toContSeq).c1 (1 / 2) δ := by unfold Summation.ContSeq.c1; positivity
  have hKs : 0 ≤ Ksfb (4 * N * (T.L : ℝ) ^ 4) β := by
    unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; positivity
  have hCTh : 0 ≤ CTh T δ (Csc T N) := by unfold CTh CF; positivity
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hsN := Real.sqrt_nonneg N
  have hTL : (T.L : ℝ) = (S.L : ℝ) := rfl
  set a := (S.L : ℝ) ^ (S.toDomSeq).sc y.1 with ha
  have hapos : 0 < a := pow_pos (by exact_mod_cast S.Lpos) _
  have h2 : (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) = a ^ 2 := by rw [ha, ← pow_mul]; ring_nf
  have h3 : (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y.1) = a ^ 3 := by rw [ha, ← pow_mul]; ring_nf
  have hQV := QV_mul T N δ β (Zβ + Zi * m1 * a) Zi ((S.toDomSeq).sc y.1)
  simp only [hTL] at hQV
  have hQc0 : 0 ≤ Qc T N δ β := by unfold Qc; positivity
  have hC := Cu1_two_le T N (δ := δ) hα0 hm10 ((S.toDomSeq).sc y.1) hm1
  simp only [hTL] at hC
  -- the Hölder part
  have hKH : QV T N δ β (Zβ + Zi * m1 * a) Zi ((S.toDomSeq).sc y.1) * (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3) *
      (16 * S.L * Csc T N * (2 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) +
        2 * m1 * (S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y.1))) ≤
      (Zβ + Zi * K1 + Zi) * Qc T N δ β * (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3) *
        (16 * S.L * Csc T N * (2 * (S.L : ℝ) ^ 4 + 2 * (S.L : ℝ) ^ 6 * K1)) * a := by
    rw [h2, h3]
    have e : QV T N δ β (Zβ + Zi * m1 * a) Zi ((S.toDomSeq).sc y.1) * (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3) *
        (16 * S.L * Csc T N * (2 * (S.L : ℝ) ^ 4 * a ^ 2 + 2 * m1 * (S.L : ℝ) ^ 6 * a ^ 3)) =
        (QV T N δ β (Zβ + Zi * m1 * a) Zi ((S.toDomSeq).sc y.1) * a) *
          (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3 * (16 * S.L * Csc T N)) *
          (2 * (S.L : ℝ) ^ 4 + 2 * (S.L : ℝ) ^ 6 * (m1 * a)) * a := by ring
    rw [e, hQV]
    have hQc' : (Zβ + Zi * m1 * a + Zi) * (2 * (Real.sqrt N * (SFBounds.C2 T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) *
        S.L * Real.exp (8 * S.L * δ))) + (Real.sqrt N * (Ksfb (4 * N * (S.L : ℝ) ^ 4) β * CTh T δ (Csc T N)) +
          2 * S.L * (Real.sqrt N * (SFBounds.C2 T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) * S.L *
            Real.exp (8 * S.L * δ))))) = (Zβ + Zi * m1 * a + Zi) * Qc T N δ β := by
      unfold Qc; simp only [hTL]
    rw [hQc']
    have hZ : Zβ + Zi * m1 * a + Zi ≤ Zβ + Zi * K1 + Zi := by
      have := mul_le_mul_of_nonneg_left hm1 hZi
      linarith only [this]
    have hP : 2 * (S.L : ℝ) ^ 4 + 2 * (S.L : ℝ) ^ 6 * (m1 * a) ≤ 2 * (S.L : ℝ) ^ 4 + 2 * (S.L : ℝ) ^ 6 * K1 := by
      have : (0 : ℝ) ≤ 2 * (S.L : ℝ) ^ 6 := by positivity
      have k := mul_le_mul_of_nonneg_left hm1 this
      linarith only [k]
    have hZ0 : 0 ≤ Zβ + Zi * m1 * a + Zi := by positivity
    calc (Zβ + Zi * m1 * a + Zi) * Qc T N δ β * (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3 * (16 * S.L * Csc T N)) *
          (2 * (S.L : ℝ) ^ 4 + 2 * (S.L : ℝ) ^ 6 * (m1 * a)) * a
        ≤ (Zβ + Zi * K1 + Zi) * Qc T N δ β * (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3 * (16 * S.L * Csc T N)) *
          (2 * (S.L : ℝ) ^ 4 + 2 * (S.L : ℝ) ^ 6 * K1) * a := by
          gcongr
      _ = _ := by ring
  have hKH0 : 0 ≤ QV T N δ β (Zβ + Zi * m1 * a) Zi ((S.toDomSeq).sc y.1) *
      (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3) *
      (16 * S.L * Csc T N * (2 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) +
        2 * m1 * (S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y.1))) := by
    have := QV_nonneg T N (δ := δ) hβ0 hβ1 (by positivity : 0 ≤ Zβ + Zi * m1 * a) hZi ((S.toDomSeq).sc y.1)
    positivity
  have hA := hconvδ _ hKH0
  rw [hconv]
  unfold bHFD
  simp only [hTL]
  have hE0 : (0 : ℝ) ≤ Real.exp (7 / 8 * δ * (8 * S.L + 2)) := (Real.exp_pos _).le
  have h12 : (0 : ℝ) ≤ 12 * S.L * α₁ * Zi * Real.sqrt N := by positivity
  calc _ ≤ (Zβ + Zi * K1 + Zi) * Qc T N δ β * (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3) *
          (16 * S.L * Csc T N * (2 * (S.L : ℝ) ^ 4 + 2 * (S.L : ℝ) ^ 6 * K1)) * a * Ssum +
        12 * S.L * α₁ * Zi * Real.sqrt N * (((((2 * S.L * Real.exp (7 / 8 * δ * (S.L + 4)) *
            Cg T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) α₁ +
            8 * Real.exp (7 / 8 * δ * (S.L + 2)) * Cv T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4)) * (S.L : ℝ) ^ 2 +
          2 * Real.exp (7 / 8 * δ * (S.L + 2)) * Cv T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) * (S.L : ℝ) ^ 4 * K1) * a) *
            Real.exp (7 / 8 * δ * (8 * S.L + 2))) * Ssum) := by
        have hCa := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hE0) hsum0
        calc _ = _ + 12 * S.L * α₁ * Zi * Real.sqrt N * ((Cu1 T N δ α₁ m1 ((S.toDomSeq).sc y.1 + 2) *
                Real.exp (7 / 8 * δ * (8 * S.L + 2))) * Ssum) := by ring
          _ ≤ _ := add_le_add (hA.trans (mul_le_mul_of_nonneg_right hKH hsum0))
              (mul_le_mul_of_nonneg_left hCa h12)
    _ = _ := by ring

end WalkLocal
end CoreLean

end
