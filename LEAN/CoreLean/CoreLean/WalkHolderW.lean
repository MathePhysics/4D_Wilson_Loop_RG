/-
The constants of `lem:walk-units`(ii) for `ζ𝒟Fλ`, uniform in the cube (BALABAN_CORE.tex, the proof of `thm:walks`(iv) in the
Hölder norms): with `m₁a_y ≤ K₁` and `m₂a_y² ≤ K₂` (`mh1_le`, `mh2_le`), the constants of `units_ii_DF_S` are at most a
number independent of the cube times `a_y`.

* `QDFu`, `QDF_le`: `QDF·a_j³ ≤ QDFu(K₁, K₂)·a_j`;
* `Cu1_two_le`: `C_1(j + 2) ≤ ((2Le^{(7/8)δ(L+4)}C_g + 8e^{(7/8)δ(L+2)}C_v)L² + 2e^{(7/8)δ(L+2)}C_vL⁴K₁)a_j`.
-/
module

public import CoreLean.WalkUnitsHS7
public import CoreLean.WalksGH
public import CoreLean.WalkUnitsW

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

/-- The coefficient of `a_j` in the uniform bound of `QDF·a_j³`. -/
def QDFu (T : SeqDom) (N : ℕ) (δ α₁ β K1 K2 Zβ Zi : ℝ) : ℝ :=
  (Zβ + Zi) * Khb T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β +
    (Zi * Khb T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β +
      (Zi + Zβ) * Real.sqrt N * (C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * T.L * Real.exp (8 * T.L * δ) +
        (Cd T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) + 24 * α₁ * (T.L : ℝ) ^ 2 * C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) *
          (T.L : ℝ) ^ 2 * Real.exp (8 * T.L * δ) +
        6 * α₁ * T.L * (C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * T.L * Real.exp (8 * T.L * δ)))) * K1 +
    (Zi + Zβ) * Real.sqrt N * (C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * T.L * Real.exp (8 * T.L * δ)) * K2

/-- **`QDF·a_j³ ≤ QDFu(K₁, K₂)·a_j`** for `m₁a_j ≤ K₁`, `m₂a_j² ≤ K₂`. -/
lemma QDF_le (T : SeqDom) (N : ℕ) {δ α₁ β m1 m2 K1 K2 Zβ Zi : ℝ} (hα0 : 0 ≤ α₁) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi) (j : ℕ) (hm1 : m1 * (T.L : ℝ) ^ j ≤ K1) (hm2 : m2 * (T.L : ℝ) ^ (2 * j) ≤ K2) :
    QDF T N δ α₁ β m1 m2 Zβ Zi j * (T.L : ℝ) ^ (3 * j) ≤ QDFu T N δ α₁ β K1 K2 Zβ Zi * (T.L : ℝ) ^ j := by
  have hL0 : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have hc1 : 0 ≤ (T.toContSeq).c1 (1 / 2) δ := by unfold Summation.ContSeq.c1; positivity
  have hCd : 0 ≤ Cd T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) := by
    unfold Cd Ksfb CTh CF; have := KH_ge (1 / 2) (by norm_num); have := KD_ge (1 / 2) (by norm_num) (by norm_num)
    positivity
  have hC2 : 0 ≤ C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) := by unfold C2 Ksf CTh CF; positivity
  have hKs : 0 ≤ Ksfb (4 * N * (T.L : ℝ) ^ 4) β := by
    unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; positivity
  have hCTh : 0 ≤ CTh T δ (Csc T N) := by unfold CTh CF; positivity
  have hKhb : 0 ≤ Khb T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β := by unfold Khb; positivity
  set a := (T.L : ℝ) ^ j with ha
  have hapos : 0 < a := by positivity
  have h3 : (T.L : ℝ) ^ (3 * j) = a ^ 3 := by rw [ha, ← pow_mul]; ring_nf
  have h2 : (T.L : ℝ) ^ (2 * j) = a ^ 2 := by rw [ha, ← pow_mul]; ring_nf
  rw [h2] at hm2
  set A1 := Zi * Khb T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β +
      (Zi + Zβ) * Real.sqrt N * (C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * T.L * Real.exp (8 * T.L * δ) +
        (Cd T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) + 24 * α₁ * (T.L : ℝ) ^ 2 * C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) *
          (T.L : ℝ) ^ 2 * Real.exp (8 * T.L * δ) +
        6 * α₁ * T.L * (C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * T.L * Real.exp (8 * T.L * δ))) with hA1
  set A2 := (Zi + Zβ) * Real.sqrt N * (C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * T.L * Real.exp (8 * T.L * δ))
    with hA2
  have hA1p : 0 ≤ A1 := by positivity
  have hA2p : 0 ≤ A2 := by positivity
  have e : QDF T N δ α₁ β m1 m2 Zβ Zi j * a ^ 3 =
      ((Zβ + Zi) * Khb T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β + A1 * (m1 * a) + A2 * (m2 * a ^ 2)) * a := by
    simp only [QDF, hA1, hA2, ← ha]
    field_simp
    ring
  rw [h3, e]
  have hle : (Zβ + Zi) * Khb T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β + A1 * (m1 * a) + A2 * (m2 * a ^ 2) ≤
      QDFu T N δ α₁ β K1 K2 Zβ Zi := by
    unfold QDFu
    rw [← hA1, ← hA2]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm1 hA1p)) (mul_le_mul_of_nonneg_left hm2 hA2p)
  exact mul_le_mul_of_nonneg_right hle hapos.le

/-- **`C_1(j + 2)` is at most a number independent of the cube times `a_j`** for `m₁a_j ≤ K₁`. -/
lemma Cu1_two_le (T : SeqDom) (N : ℕ) {δ α₁ m1 K1 : ℝ} (hα0 : 0 ≤ α₁) (hm10 : 0 ≤ m1) (j : ℕ)
    (hm1 : m1 * (T.L : ℝ) ^ j ≤ K1) :
    Cu1 T N δ α₁ m1 (j + 2) ≤
      ((2 * T.L * Real.exp (7 / 8 * δ * (T.L + 4)) * Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ +
          8 * Real.exp (7 / 8 * δ * (T.L + 2)) * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) * (T.L : ℝ) ^ 2 +
        2 * Real.exp (7 / 8 * δ * (T.L + 2)) * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L : ℝ) ^ 4 * K1) *
        (T.L : ℝ) ^ j := by
  have hL0 : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have hc1 : 0 ≤ (T.toContSeq).c1 (1 / 2) δ := by unfold Summation.ContSeq.c1; positivity
  have hCd : 0 ≤ Cd T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) := by
    unfold Cd Ksfb CTh CF; have := KH_ge (1 / 2) (by norm_num); have := KD_ge (1 / 2) (by norm_num) (by norm_num)
    positivity
  have hC2 : 0 ≤ C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) := by unfold C2 Ksf CTh CF; positivity
  have hCv : 0 ≤ Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) := by unfold Cv; positivity
  set a := (T.L : ℝ) ^ j with ha
  have hapos : 0 < a := by positivity
  have e1 : (T.L : ℝ) ^ (j + 2) = (T.L : ℝ) ^ 2 * a := by rw [ha, pow_add]; ring
  have e2 : (T.L : ℝ) ^ (2 * (j + 2)) = (T.L : ℝ) ^ 4 * a ^ 2 := by
    rw [ha, show 2 * (j + 2) = 4 + 2 * j by ring, pow_add, pow_mul]; ring
  have hB : 0 ≤ 2 * Real.exp (7 / 8 * δ * (T.L + 2)) * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L : ℝ) ^ 4 := by
    positivity
  unfold Cu1
  rw [e1, e2]
  have key : 2 * m1 * Real.exp (7 / 8 * δ * (T.L + 2)) * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) *
      ((T.L : ℝ) ^ 4 * a ^ 2) =
      (2 * Real.exp (7 / 8 * δ * (T.L + 2)) * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L : ℝ) ^ 4) *
        (m1 * a) * a := by ring
  rw [key]
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 hB) hapos.le
  nlinarith


/-- The constant of the uniform Hölder bound of the first factor `𝒟F` at the scale `j`:
`(QDFu·16LC_*L⁶ + 12Lα₁Z_∞√N·C_{1,u}e^{(7/8)δ(8L+2)})a_j`. -/
def bHDF (T S : SeqDom) (N : ℕ) (δ α₁ β C1 C2 Zβ Zi : ℝ) (j : ℕ) : ℝ :=
  (QDFu T N δ α₁ β ((776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM)
      ((1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 4 / (S.L : ℝ) ^ S.mM) Zβ Zi *
      (16 * T.L * Csc T N * (T.L : ℝ) ^ 6) +
    12 * T.L * α₁ * (Zi * (Real.sqrt N *
      (((2 * T.L * Real.exp (7 / 8 * δ * (T.L + 4)) * Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ +
          8 * Real.exp (7 / 8 * δ * (T.L + 2)) * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) * (T.L : ℝ) ^ 2 +
        2 * Real.exp (7 / 8 * δ * (T.L + 2)) * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L : ℝ) ^ 4 *
          ((776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM)) * Real.exp (7 / 8 * δ * (8 * T.L + 2)))))) *
    (T.L : ℝ) ^ j

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
  (heM : e + 1 ≤ S.mM)
/-- **The Hölder bound of the first factor `𝒟F` of the walks, uniform in the cube**: for `y ∈ ptsB`,
`‖ζ𝒟F_□w‖^{(j(y))}_β ≤ b_{H}(j(y))Σ_{z ∈ ptsB} e^{-(7/8)δd(y, z)}[w]_z`. -/
theorem HDFfac_bound [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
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
          Dd b U κ (Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q w) x) ≤
      bHDF (cubeT hM hR hq hme heM) S N δ α₁ β C1 C2 Zβ Zi ((S.toDomSeq).sc y.1) *
        ∑ z ∈ ptsB hM hR q, Real.exp (-(7 / 8 * δ * S.dF y.1 z.1)) * nrmB S w z := by
  classical
  set T := cubeT hM hR hq hme heM
  have hcn := CoreLean.WalkLocal.consts_nonneg (N := N) H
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
    nlinarith
  rw [Ffac_eq_FU hM hR hme heM U hq w]
  have h := units_ii_DF_S hM hR hq hme heM hM3 U B u hu H hGp hbond hC10 hC1 hC20 hC2 b κ hyQ hβ0 hβ1 ζ hZβ hZi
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
  have hm10 : 0 ≤ m1 := by
    have := (hW_first hM hR hC10 hC1 q y.1 0).1; exact (abs_nonneg _).trans this
  have hQ := QDF_le T N (δ := δ) hα0 hβ0 hβ1 hZβ hZi ((S.toDomSeq).sc y.1) hm1 hm2
  have hC := Cu1_two_le T N (δ := δ) hα0 hm10 ((S.toDomSeq).sc y.1) hm1
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have hQDF0 : 0 ≤ QDF T N δ α₁ β m1 m2 Zβ Zi ((S.toDomSeq).sc y.1) := by
    have hcn' := CoreLean.SFBounds.consts_nonneg T hδ.le hCs (by positivity : (0 : ℝ) ≤ 4 * N * (T.L : ℝ) ^ 4) hα0
    have hC2' := hcn'.1
    have hc1 : 0 ≤ (T.toContSeq).c1 (1 / 2) δ := by unfold Summation.ContSeq.c1; positivity
    have hCd : 0 ≤ Cd T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) := by
      unfold Cd Ksfb CTh CF; have := KH_ge (1 / 2) (by norm_num); have := KD_ge (1 / 2) (by norm_num) (by norm_num)
      positivity
    have hKs : 0 ≤ Ksfb (4 * N * (T.L : ℝ) ^ 4) β := by
      unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; positivity
    have hCTh : 0 ≤ CTh T δ (Csc T N) := by unfold CTh CF; positivity
    have hKhb : 0 ≤ Khb T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β := by unfold Khb; positivity
    have hm20 : 0 ≤ m2 := by
      have := hW_second_sh hM hR hC10 hC1 hC20 hC2 q y.1 true 0 true 0; exact (abs_nonneg _).trans this
    have := hcn'.1
    unfold QDF; positivity
  have hCu0 := (Cu1_mono T N (δ := δ) hα0 hm10 (j := (S.toDomSeq).sc y.1 + 2) le_rfl).1
  have hKH0 : 0 ≤ QDF T N δ α₁ β m1 m2 Zβ Zi ((S.toDomSeq).sc y.1) *
      (16 * S.L * Csc T N * (S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y.1)) := by positivity
  have hA := hconvδ _ hKH0
  rw [hconv] at *
  refine le_trans (add_le_add hA le_rfl) ?_
  have hTL : (T.L : ℝ) = (S.L : ℝ) := rfl
  simp only [hTL] at hQ hC
  have hE0 : (0 : ℝ) ≤ Real.exp (7 / 8 * δ * (8 * S.L + 2)) := (Real.exp_pos _).le
  have hsN := Real.sqrt_nonneg N
  have hKH : QDF T N δ α₁ β m1 m2 Zβ Zi ((S.toDomSeq).sc y.1) *
      (16 * S.L * Csc T N * (S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y.1)) ≤
      QDFu T N δ α₁ β K1 K2 Zβ Zi * (16 * S.L * Csc T N * (S.L : ℝ) ^ 6) * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 := by
    have h16 : (0 : ℝ) ≤ 16 * S.L * Csc T N * (S.L : ℝ) ^ 6 := by positivity
    calc QDF T N δ α₁ β m1 m2 Zβ Zi ((S.toDomSeq).sc y.1) *
          (16 * S.L * Csc T N * (S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y.1))
        = (QDF T N δ α₁ β m1 m2 Zβ Zi ((S.toDomSeq).sc y.1) * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y.1)) *
          (16 * S.L * Csc T N * (S.L : ℝ) ^ 6) := by ring
      _ ≤ (QDFu T N δ α₁ β K1 K2 Zβ Zi * (S.L : ℝ) ^ (S.toDomSeq).sc y.1) * (16 * S.L * Csc T N * (S.L : ℝ) ^ 6) :=
          mul_le_mul_of_nonneg_right hQ h16
      _ = _ := by ring
  have hZ := mul_le_mul_of_nonneg_right hC hE0
  unfold bHDF
  simp only [hTL]
  have hfin : 12 * (S.L : ℝ) * α₁ * (Zi * (Real.sqrt N * ((Cu1 T N δ α₁ m1 ((S.toDomSeq).sc y.1 + 2) *
      Real.exp (7 / 8 * δ * (8 * S.L + 2))) * Ssum))) ≤
      12 * S.L * α₁ * (Zi * (Real.sqrt N *
        (((2 * S.L * Real.exp (7 / 8 * δ * (S.L + 4)) * Cg T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) α₁ +
            8 * Real.exp (7 / 8 * δ * (S.L + 2)) * Cv T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4)) * (S.L : ℝ) ^ 2 +
          2 * Real.exp (7 / 8 * δ * (S.L + 2)) * Cv T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) * (S.L : ℝ) ^ 4 * K1) *
            Real.exp (7 / 8 * δ * (8 * S.L + 2))))) * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 * Ssum := by
    have h12 : (0 : ℝ) ≤ 12 * S.L * α₁ := by positivity
    have := mul_le_mul_of_nonneg_right hZ hsum0
    calc _ = 12 * (S.L : ℝ) * α₁ * Zi * Real.sqrt N * ((Cu1 T N δ α₁ m1 ((S.toDomSeq).sc y.1 + 2) *
          Real.exp (7 / 8 * δ * (8 * S.L + 2))) * Ssum) := by ring
      _ ≤ 12 * (S.L : ℝ) * α₁ * Zi * Real.sqrt N *
          ((((2 * S.L * Real.exp (7 / 8 * δ * (S.L + 4)) * Cg T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) α₁ +
            8 * Real.exp (7 / 8 * δ * (S.L + 2)) * Cv T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4)) * (S.L : ℝ) ^ 2 +
          2 * Real.exp (7 / 8 * δ * (S.L + 2)) * Cv T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) * (S.L : ℝ) ^ 4 * K1) *
            (S.L : ℝ) ^ (S.toDomSeq).sc y.1 * Real.exp (7 / 8 * δ * (8 * S.L + 2))) * Ssum) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  calc QDF T N δ α₁ β m1 m2 Zβ Zi ((S.toDomSeq).sc y.1) *
        (16 * S.L * Csc T N * (S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y.1)) * Ssum +
      12 * (S.L : ℝ) * α₁ * (Zi * (Real.sqrt N * ((Cu1 T N δ α₁ m1 ((S.toDomSeq).sc y.1 + 2) *
        Real.exp (7 / 8 * δ * (8 * S.L + 2))) * Ssum)))
      ≤ QDFu T N δ α₁ β K1 K2 Zβ Zi * (16 * S.L * Csc T N * (S.L : ℝ) ^ 6) * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 * Ssum +
        12 * S.L * α₁ * (Zi * (Real.sqrt N *
          (((2 * S.L * Real.exp (7 / 8 * δ * (S.L + 4)) * Cg T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) α₁ +
              8 * Real.exp (7 / 8 * δ * (S.L + 2)) * Cv T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4)) * (S.L : ℝ) ^ 2 +
            2 * Real.exp (7 / 8 * δ * (S.L + 2)) * Cv T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) * (S.L : ℝ) ^ 4 * K1) *
              Real.exp (7 / 8 * δ * (8 * S.L + 2))))) * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 * Ssum :=
        add_le_add (mul_le_mul_of_nonneg_right hKH hsum0) hfin
    _ = _ := by ring

end WalkLocal
end CoreLean

end
