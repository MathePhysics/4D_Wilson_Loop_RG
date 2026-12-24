module

public import CoreLean.ActionReal
public import CoreLean.SFOneLayerFine
public import CoreLean.BlockFormBumpAverage
public import CoreLean.MomentumTorus

@[expose] public section

/-! # The fields of the minimal form on the fine lattice

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:action-coefficient`(iii): "We dilate by the factor `a_j^{−1}` … the
constraint `a_jQ_jX = B` becomes the constraint of Proposition `prop:momentum-space`(iv), the averages being means."

For a sequence `T` and a level `j`, the fine sites are the points `tr(z)` of the torus `T^{(0)}` of `MomentumTorus` with
`n = L^j` and `K = 2L^{m_𝕋 + k − j}` (`SFOneLayerFine.tr`). At `id` the linear average at a bond of the layer `j` is the
mean `Qt` at its initial fine site (`Qseq_oneC_Qt`); on fields `ξT₀` it acts on the scalar `ξ` (`Qt_smul`), and the
scalar mean is the average `Q_k` of `MomentumTorus` (`Qop_tr`). The energy `⟨∂(ξT₀), ∂(ξT₀)⟩` is `a₀²tr T₀²` times the
scalar curvature energy `curlF ξ` (`curvEnergy_smul_mat`), which is `n²` times the energy `energy0` of `MomentumTorus`
(`energy0_tr`).
* `Qseq_oneC_Qt`, `Qt_smul`, `Qop_tr`, `energy0_tr`, `sum_lt_half`, `curvEnergy_smul_mat`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RelativeAverage RetainedGauge PairConcrete
  SequenceOperators LatticePaths SFBounds BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (T : SeqDom)

omit [NeZero N] in
/-- **`Q(id)` at a bond of the layers is the mean at its initial fine site.** -/
lemma Qseq_oneC_Qt (A : Form1 N (SequenceAverages.N0 T)) (c : LBond T) :
    Qseq T (fun _ => True) (fun W => LogM (W : Mat)) RelativeAverage.oneC A c =
      Qt T A c.scale (initialFine T c) c.1.2.2 := by
  have hj : c.scale ≤ T.k := c.property.1
  have hl := initialFine_inLat T c
  have hc := crd_ef T (j := c.scale) hj hl
  rw [ef_initialFine] at hc
  rw [Qseq_apply]
  change MultiscaleAverages.Qcomp (hS T) T.mT T.k (fun _ => True)
    (fun W => LogM (W : Mat)) RelativeAverage.oneC c.scale A c.1.2.2
      (crd T c.scale c.1.2.1) = _
  rw [hc]
  exact qcomp_one_Qt T hj hl _ _

omit [NeZero N] in
/-- The mean of `ξM` is the scalar mean of `ξ` times `M`. -/
lemma Qt_smul (ξ : Fin 4 → Site (SequenceAverages.N0 T) → ℂ) (M : Mat) (j : ℕ) (y : Site (SequenceAverages.N0 T))
    (μ : Fin 4) : Qt T (fun ρ x => ξ ρ x • M) j y μ = QtS (S := T) ξ j y μ • M := by
  unfold Qt QtS
  rw [mul_smul]
  congr 1
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_smul]

/-- **The scalar mean is the average `Q_k` of `MomentumTorus`.** -/
lemma Qop_tr {j : ℕ} (hj : j ≤ T.k) (A : Fin 4 → Site (SequenceAverages.N0 T) → ℂ) (μ : Fin 4)
    (y : TorusFourier.Tor (Kj T j)) :
    MomentumTorus.Qop (rj T j) (Kj T j) (fun ρ z => A ρ (tr (S := T) j z)) μ y =
      QtS (S := T) A j (tr (S := T) j (MomentumTorus.emb (rj T j) (Kj T j) y)) μ := by
  unfold MomentumTorus.Qop QtS
  rw [sum_Blk_tr hj y]
  simp only [tr_add hj, tr_single hj, Finset.mul_sum]
  have hn : 2 * rj T j + 1 = T.L ^ j := n_eq T j
  rw [← hn]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => ?_
  ring

omit [NeZero N] in
/-- **`energy0(A ∘ tr) = n⁻²curlF A`.** -/
lemma energy0_tr {j : ℕ} (hj : j ≤ T.k) (A : Fin 4 → Site (SequenceAverages.N0 T) → ℂ) :
    MomentumTorus.energy0 (rj T j) (Kj T j) (fun μ z => A μ (tr (S := T) j z)) =
      (((2 * rj T j + 1 : ℕ) : ℝ) ^ 2)⁻¹ * curlF (S := T) A := by
  unfold MomentumTorus.energy0 curlF
  have e : ∀ z, 1 / 2 * ∑ μ, ∑ ν, ‖MomentumTorus.d0 (rj T j) (Kj T j) μ (fun z => A ν (tr (S := T) j z)) z -
      MomentumTorus.d0 (rj T j) (Kj T j) ν (fun z => A μ (tr (S := T) j z)) z‖ ^ 2 =
      ((2 * rj T j + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 * ∑ μ, ∑ ν, ‖(A ν (tr (S := T) j z + unit _ μ) - A ν (tr (S := T) j z)) -
        (A μ (tr (S := T) j z + unit _ ν) - A μ (tr (S := T) j z))‖ ^ 2) := fun z => by
    simp only [MomentumTorus.d0, tr_step hj, ← mul_sub, norm_mul, mul_pow, Complex.norm_natCast, Finset.mul_sum]
    ring
  rw [Finset.sum_congr rfl fun z _ => e z, ← Finset.mul_sum,
    sum_tr hj (fun x => 1 / 2 * ∑ μ, ∑ ν, ‖(A ν (x + unit _ μ) - A ν x) - (A μ (x + unit _ ν) - A μ x)‖ ^ 2)]
  have hn4 : (((2 * rj T j + 1 : ℕ) : ℝ) ^ 4)⁻¹ * ((2 * rj T j + 1 : ℕ) : ℝ) ^ 2 =
      (((2 * rj T j + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by field_simp
  rw [← mul_assoc, hn4]

omit [NeZero N] in
/-- `Σ_{μ<ν}f_{μν} = ½Σ_{μ,ν}f_{μν}` for `f` symmetric with `f_{μμ} = 0`. -/
lemma sum_lt_half {R : Type*} [Field R] [CharZero R] (f : Fin 4 → Fin 4 → R) (hs : ∀ μ ν, f μ ν = f ν μ)
    (hd : ∀ μ, f μ μ = 0) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, (if μ < ν then f μ ν else 0) = 1 / 2 * ∑ μ : Fin 4, ∑ ν : Fin 4, f μ ν := by
  simp only [Fin.sum_univ_four, hd]
  rw [hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2]
  simp (config := { decide := true })
  ring

omit [NeZero N] in
/-- **`⟨∂(ξM), ∂(ξM)⟩ = a²tr M² Σ_x ½Σ_{μ,ν}((∂ξ)_{μν}(x))²`** for real `ξ`. -/
lemma curvEnergy_smul_mat {n : ℕ} [NeZero n] (a : ℂ) (ha : a ≠ 0) (ξ : Fin 4 → Site n → ℝ) (M : Mat) :
    curvEnergy a (fun μ x => (ξ μ x : ℂ) • M) =
      a ^ 2 * ntr (M * M) * ((∑ x : Site n, 1 / 2 * ∑ μ, ∑ ν,
        ((ξ ν (x + unit n μ) - ξ ν x) - (ξ μ (x + unit n ν) - ξ μ x)) ^ 2 : ℝ) : ℂ) := by
  unfold curvEnergy
  push_cast
  refine (Finset.sum_congr rfl fun x _ => ?_).trans (Finset.mul_sum _ _ _).symm
  have hD : ∀ μ ν, D1 a oneC (fun μ x => (ξ μ x : ℂ) • M) μ ν x =
      (a⁻¹ * (((ξ ν (x + unit n μ) : ℂ) - ξ ν x) - ((ξ μ (x + unit n ν) : ℂ) - ξ μ x))) • M := fun μ ν => by
    rw [D1_oneC]
    simp only [← sub_smul, smul_smul]
    congr 1
    ring
  have hterm : ∀ μ ν, a ^ 4 * ntr (D1 a oneC (fun μ x => (ξ μ x : ℂ) • M) μ ν x ^ 2) =
      a ^ 2 * ntr (M * M) * ((((ξ ν (x + unit n μ) : ℂ) - ξ ν x) - ((ξ μ (x + unit n ν) : ℂ) - ξ μ x)) ^ 2) :=
    fun μ ν => by
      rw [hD, smul_pow, ntr, ntr, Matrix.trace_smul, smul_eq_mul, sq M]
      field_simp
  simp only [hterm]
  have h := sum_lt_half (R := ℂ) (fun μ ν => a ^ 2 * ntr (M * M) *
      ((((ξ ν (x + unit n μ) : ℂ) - ξ ν x) - ((ξ μ (x + unit n ν) : ℂ) - ξ μ x)) ^ 2))
    (fun μ ν => by ring) (fun μ => by ring)
  rw [h, Finset.mul_sum, Finset.mul_sum]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  ring

end RetainedSmallField
end CoreLean

end
