/-
The Hölder bound of the factor `E'` of the transposed walk terms (BALABAN_CORE.tex, `lem:walk-units`(ii) for `ζE'u` with
constants uniform in the cube, of the size `M^{-1}`).

* `bHE`, `HEpfac_bound`: for `y ∈ ptsB`, `‖ζE'_□w‖^{(j(y))}_β ≤ b_{HE}Σ_{z ∈ ptsB} e^{-(7/8)δd(y, z)}[w]_z`, from
  `units_ii_Ep_S` with `QV·a_j = (Z_β' + Z_∞)Q_c` (`QV_mul`), `QS·a_j = C₂Le^{8Lδ}` (`QS_mul`), `m₁a_y ≤ K₁`, `m₂a_y² ≤ K₂`.
-/
module

public import CoreLean.WalkTransT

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

/-- The constant `Q_c` of `QV_mul`. -/
def Qc (T : SeqDom) (N : ℕ) (δ β : ℝ) : ℝ :=
  2 * (Real.sqrt N * (SFBounds.C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * T.L * Real.exp (8 * T.L * δ))) +
    (Real.sqrt N * (Ksfb (4 * N * (T.L : ℝ) ^ 4) β * CTh T δ (Csc T N)) +
      2 * T.L * (Real.sqrt N * (SFBounds.C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * T.L * Real.exp (8 * T.L * δ))))

/-- The factor `e^{δ(L+2)}L³·16LC_*·((4N+9)L⁴K₁ + 8L⁶K₂)` of the uniform bounds of `E'`. -/
def PE (T S : SeqDom) (N : ℕ) (δ C1 C2p : ℝ) : ℝ :=
  Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3 * (16 * T.L * Csc T N *
    ((4 * N + 9) * (T.L : ℝ) ^ 4 * ((776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM) +
      8 * (T.L : ℝ) ^ 6 * ((1000 * C2p + 6000000 * max C1 3 ^ 2) * S.L ^ 4 / (S.L : ℝ) ^ S.mM)))

/-- The constant of the uniform Hölder bound of `ζE'w`. -/
def bHE (T S : SeqDom) (N : ℕ) (δ α₁ β C1 C2p Zβ Zi : ℝ) : ℝ :=
  (Zβ + Zi * ((776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM) + Zi) * Qc T N δ β * PE T S N δ C1 C2p +
    12 * T.L * α₁ * (Zi * (Real.sqrt N * (SFBounds.C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * T.L *
      Real.exp (8 * T.L * δ) * PE T S N δ C1 C2p)))

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
  (heM : e + 1 ≤ S.mM)

/-- **The Hölder bound of `ζE'_□w` on `ptsB`**, uniform in the cube. -/
theorem HEpfac_bound [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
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
    (w : Site (SequenceAverages.N0 S) → Mat) {y : Bp S} (hy : y ∈ ptsB hM hR q)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hζs : ∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y.1 ≤ (dinf x y.1 : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y.1 →
      |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y.1) ^ β) :
    Transports.holderNorm S.L ((S.toDomSeq).sc y.1) U β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
          Epfac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q w x) ≤
      bHE (cubeT hM hR hq hme heM) S N δ α₁ β C1 C2 Zβ Zi *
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
  have hfun : (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
      Epfac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q w x) =
      (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • hmul (hW S hM hR q) (Gp' T.toDomSeq U (Wf T U)
        (cubeD (S := S) hM hR hq hme heM) (fun x => commE S.toDomSeq U (Wf S U) (hW S hM hR q) x w)) x) := by
    funext _ x
    rw [Epfac_apply, GC_apply hM hR hme heM U hq]
    try rfl
  rw [hfun]
  have h := units_ii_Ep_S hM hR hq hme heM hM3 U B u hu H hGp hDl hDg hbond hC10 hC1 hC20 hC2 hyQ hβ0 hβ1 ζ hZβ hZi
    hζs hζb hζm w ν hν0 hν
  refine h.trans ?_
  -- the uniform constants
  have hsy := ptsQ_scale hM hR hq hM3 hyQ
  set m1 := mh1 hM hR (q := q) C1
  set m2 := mh2 hM hR (q := q) C1 C2
  set K1 := (776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM
  set K2 := (1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 4 / (S.L : ℝ) ^ S.mM
  have hm1 : m1 * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 ≤ K1 := mh1_le hM hR q C1 hsy.2
  have hm2 : m2 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) ≤ K2 := mh2_le hM hR q C1 C2 hC20 hsy.2
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hW_first hM hR hC10 hC1 q y.1 0).1
  have hm20 : 0 ≤ m2 := (abs_nonneg _).trans (hW_second hM hR hC10 hC1 hC20 hC2 q y.1 0)
  have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  have hK1 : 0 ≤ K1 := by positivity
  have hK2 : 0 ≤ K2 := by positivity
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
  rw [h2] at hm2
  have hQV := QV_mul T N δ β (Zβ + Zi * m1 * a) Zi ((S.toDomSeq).sc y.1)
  have hQS := QS_mul T N δ ((S.toDomSeq).sc y.1)
  simp only [hTL] at hQV hQS
  have hQc0 : 0 ≤ Qc T N δ β := by unfold Qc; positivity
  have hPin : (4 * N + 9) * (S.L : ℝ) ^ 4 * (m1 * a) + 8 * (S.L : ℝ) ^ 6 * (m2 * a ^ 2) ≤
      (4 * N + 9) * (S.L : ℝ) ^ 4 * K1 + 8 * (S.L : ℝ) ^ 6 * K2 := by
    have hc1' : (0 : ℝ) ≤ (4 * N + 9) * (S.L : ℝ) ^ 4 := by positivity
    have hc2' : (0 : ℝ) ≤ 8 * (S.L : ℝ) ^ 6 := by positivity
    exact add_le_add (mul_le_mul_of_nonneg_left hm1 hc1') (mul_le_mul_of_nonneg_left hm2 hc2')
  have hPE : PE T S N δ C1 C2 = Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3 * (16 * S.L * Csc T N *
      ((4 * N + 9) * (S.L : ℝ) ^ 4 * K1 + 8 * (S.L : ℝ) ^ 6 * K2)) := by unfold PE; simp only [hTL]; try rfl
  have hE0 : (0 : ℝ) ≤ Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3 * (16 * S.L * Csc T N) := by positivity
  -- the Hölder part
  have hKH : QV T N δ β (Zβ + Zi * m1 * a) Zi ((S.toDomSeq).sc y.1) * (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3) *
      (16 * S.L * Csc T N * ((4 * N + 9) * m1 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) +
        8 * m2 * (S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y.1))) ≤
      (Zβ + Zi * K1 + Zi) * Qc T N δ β * PE T S N δ C1 C2 := by
    rw [h2, h3, hPE]
    have e : QV T N δ β (Zβ + Zi * m1 * a) Zi ((S.toDomSeq).sc y.1) * (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3) *
        (16 * S.L * Csc T N * ((4 * N + 9) * m1 * (S.L : ℝ) ^ 4 * a ^ 2 + 8 * m2 * (S.L : ℝ) ^ 6 * a ^ 3)) =
        (QV T N δ β (Zβ + Zi * m1 * a) Zi ((S.toDomSeq).sc y.1) * a) *
          (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3 * (16 * S.L * Csc T N)) *
          ((4 * N + 9) * (S.L : ℝ) ^ 4 * (m1 * a) + 8 * (S.L : ℝ) ^ 6 * (m2 * a ^ 2)) := by ring
    rw [e, hQV]
    have hZ : Zβ + Zi * m1 * a + Zi ≤ Zβ + Zi * K1 + Zi := by
      have := mul_le_mul_of_nonneg_left hm1 hZi
      linarith only [this]
    have hQc' : (Zβ + Zi * m1 * a + Zi) * (2 * (Real.sqrt N * (SFBounds.C2 T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) *
        S.L * Real.exp (8 * S.L * δ))) + (Real.sqrt N * (Ksfb (4 * N * (S.L : ℝ) ^ 4) β * CTh T δ (Csc T N)) +
          2 * S.L * (Real.sqrt N * (SFBounds.C2 T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) * S.L *
            Real.exp (8 * S.L * δ))))) = (Zβ + Zi * m1 * a + Zi) * Qc T N δ β := by
      unfold Qc; simp only [hTL]
    rw [hQc']
    have hZ0 : 0 ≤ Zβ + Zi * m1 * a + Zi := by positivity
    calc (Zβ + Zi * m1 * a + Zi) * Qc T N δ β * (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3 * (16 * S.L * Csc T N)) *
          ((4 * N + 9) * (S.L : ℝ) ^ 4 * (m1 * a) + 8 * (S.L : ℝ) ^ 6 * (m2 * a ^ 2))
        ≤ (Zβ + Zi * K1 + Zi) * Qc T N δ β * (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3 * (16 * S.L * Csc T N)) *
          ((4 * N + 9) * (S.L : ℝ) ^ 4 * K1 + 8 * (S.L : ℝ) ^ 6 * K2) := by
          gcongr
      _ = _ := by ring
  -- the sup part
  have hKS : QS T N δ ((S.toDomSeq).sc y.1) * (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3) * (16 * S.L * Csc T N *
        ((4 * N + 9) * m1 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) +
          8 * m2 * (S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y.1))) ≤
      SFBounds.C2 T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) * S.L * Real.exp (8 * S.L * δ) * PE T S N δ C1 C2 := by
    rw [h2, h3, hPE]
    have e : QS T N δ ((S.toDomSeq).sc y.1) * (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3) *
        (16 * S.L * Csc T N * ((4 * N + 9) * m1 * (S.L : ℝ) ^ 4 * a ^ 2 + 8 * m2 * (S.L : ℝ) ^ 6 * a ^ 3)) =
        (QS T N δ ((S.toDomSeq).sc y.1) * a) * (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3 * (16 * S.L * Csc T N)) *
          ((4 * N + 9) * (S.L : ℝ) ^ 4 * (m1 * a) + 8 * (S.L : ℝ) ^ 6 * (m2 * a ^ 2)) := by ring
    rw [e, hQS]
    have hpre : 0 ≤ SFBounds.C2 T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) * S.L * Real.exp (8 * S.L * δ) *
        (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3 * (16 * S.L * Csc T N)) := by positivity
    calc SFBounds.C2 T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) * S.L * Real.exp (8 * S.L * δ) *
          (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3 * (16 * S.L * Csc T N)) *
          ((4 * N + 9) * (S.L : ℝ) ^ 4 * (m1 * a) + 8 * (S.L : ℝ) ^ 6 * (m2 * a ^ 2))
        ≤ SFBounds.C2 T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) * S.L * Real.exp (8 * S.L * δ) *
          (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3 * (16 * S.L * Csc T N)) *
          ((4 * N + 9) * (S.L : ℝ) ^ 4 * K1 + 8 * (S.L : ℝ) ^ 6 * K2) := mul_le_mul_of_nonneg_left hPin hpre
      _ = _ := by ring
  have hKH0 : 0 ≤ QV T N δ β (Zβ + Zi * m1 * a) Zi ((S.toDomSeq).sc y.1) *
      (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3) *
      (16 * S.L * Csc T N * ((4 * N + 9) * m1 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) +
        8 * m2 * (S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y.1))) := by
    have := QV_nonneg T N (δ := δ) hβ0 hβ1 (by positivity : 0 ≤ Zβ + Zi * m1 * a) hZi ((S.toDomSeq).sc y.1)
    positivity
  have hKS0 : 0 ≤ QS T N δ ((S.toDomSeq).sc y.1) * (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3) *
      (16 * S.L * Csc T N * ((4 * N + 9) * m1 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) +
        8 * m2 * (S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y.1))) := by
    have := QS_nonneg T N δ ((S.toDomSeq).sc y.1)
    positivity
  have hA := hconvδ _ hKH0
  have hB := hconvδ _ hKS0
  unfold bHE
  simp only [hTL]
  have h12 : (0 : ℝ) ≤ 12 * S.L * α₁ * Zi * Real.sqrt N := by positivity
  calc _ ≤ QV T N δ β (Zβ + Zi * m1 * a) Zi ((S.toDomSeq).sc y.1) * (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3) *
          (16 * S.L * Csc T N * ((4 * N + 9) * m1 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) +
            8 * m2 * (S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y.1))) * Ssum +
        12 * S.L * α₁ * Zi * Real.sqrt N * (QS T N δ ((S.toDomSeq).sc y.1) *
          (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3) *
          (16 * S.L * Csc T N * ((4 * N + 9) * m1 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) +
            8 * m2 * (S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y.1))) * Ssum) := by
        have := mul_le_mul_of_nonneg_left hB h12
        calc _ = _ + 12 * S.L * α₁ * Zi * Real.sqrt N * (∑ z ∈ ptsQ hM hR (q := q),
                (QS T N δ ((S.toDomSeq).sc y.1) * (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3) *
                  (16 * S.L * Csc T N * ((4 * N + 9) * m1 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) +
                    8 * m2 * (S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y.1)))) *
                (Real.exp (-(δ * S.dF y.1 z)) * ν z)) := by ring
          _ ≤ _ := add_le_add hA this
    _ ≤ (Zβ + Zi * K1 + Zi) * Qc T N δ β * PE T S N δ C1 C2 * Ssum +
        12 * S.L * α₁ * Zi * Real.sqrt N *
          (SFBounds.C2 T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) * S.L * Real.exp (8 * S.L * δ) * PE T S N δ C1 C2 * Ssum) :=
        add_le_add (mul_le_mul_of_nonneg_right hKH hsum0)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKS hsum0) h12)
    _ = _ := by ring

end WalkLocal
end CoreLean

end
