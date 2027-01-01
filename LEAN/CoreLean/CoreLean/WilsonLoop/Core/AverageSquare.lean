module

public import CoreLean.NC5a
import CoreLean.SFGaugeTransfer
public import CoreLean.WilsonLoop.Core.BlockBoxes
public import CoreLean.WilsonLoop.Core.ConeAveragesCongr
public import CoreLean.WilsonLoop.Core.LevelAverageComposite
public import CoreLean.WilsonLoop.Core.WeightedPairingStar
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.Mean
public import CoreLean.WilsonLoop.Lattice.Form1SupNorm
public import CoreLean.WilsonLoop.Lattice.SpacingHomogeneity
public import CoreLean.WilsonLoop.Lattice.TraceRepresentative

/-!
# The square of a one-step average

Let `Q₁ = Q(V)` be the linear part of the relative average of one step, from the lattice `T^{(j)}`
to `T^{(j+1)}`, and `Q₁ᵀ` its transpose for the pairings of the two lattices. The Supplement
(`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`, `lem:average-square`) shows that `Q₁ᵀQ₁` is
close to a mean: in a gauge in which `V = e^{iA}` with `‖A‖ ≤ δ` on the boxes of the bonds of
`T^{(j+1)}` whose averages read a bond `b` of `T^{(j)}`,

`‖((Q₁ᵀQ₁ - 1)Y)(b)‖ ≤ sup_{b'} ‖Y(b') - Y(b)‖ + C δ sup_{b'} ‖Y(b')‖`,

the suprema over the bonds within the distance `2L` of `b`, in units of the lattice `T^{(j)}`.

## Main definitions

* `CoreLean.MultiscaleAverages.HasChartOnReadingBoxes` records the chart bound on every
  box whose coarse average reads a given fine bond.
* `CoreLean.MultiscaleAverages.stepTranspose` uses the target to source spacing ratio.

* `CoreLean.MultiscaleAverages.QstepT`: `Q(V)ᵀ`, with `⟨Q(V)ᵀZ, B⟩ = ⟨Z, Q(V)B⟩` for the pairings at
  every pair of spacings `a`, `La` (`pairForm1_QstepT`).

## Main statements

* `CoreLean.MultiscaleAverages.QstepT_one_apply`: at the trivial configuration,
  `(Q(1)ᵀZ)_μ(s) = L⁻¹ Σ_{t < L} Z_μ(y_t)`, with `y_t` the block of `s - t e_μ`.
* `CoreLean.MultiscaleAverages.norm_QstepT_one_Qstep_one_sub_le`: the oscillation term.
* `CoreLean.MultiscaleAverages.exists_norm_QstepT_Qstep_sub_le`: **`lem:average-square`**.

## Implementation notes

* **The proof** compares `Q(V)` with `Q(1)`, where the Supplement compares it with the straight
  average `Q_st(V)`. Upstream's Lipschitz bound (`relative_average_vii_box_uniform`, Core
  `prop:relative-average`(vii)) gives `‖(Q(V) - Q(1))B‖ ≤ C δ sup ‖B‖` at once, and `Q(1)ᵀQ(1)` is a
  mean without transports. So the differences of `A` play no role: only `‖A‖ ≤ δ` is assumed, with
  `δ = α a_{-1}/a_j` in the setting of the Supplement, and neither `V` nor `A` need be real.
* **The directions.** The oscillation is over the bonds in the direction `μ` of `b`. The second
  supremum is over the bonds in all directions, since the average of a configuration with curvature
  reads the transverse bonds of its box; the Supplement writes the direction `μ` there too.

## References

* Supplement, `lem:average-square`.
* Core, `prop:relative-average`(v), (vii), `eq:straight-average`, `eq:pairing`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Matrix
open Finset

noncomputable section

namespace CoreLean

open RelativeAverage BlockPaths LatticePaths AxialReference ConcretePairing AverageHolo Blocks
  RegularAverages

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Norms and traces -/

/-- A form carried by one bond is at most its value there. -/
theorem norm_single1_apply_le {n : ℕ} (μ : Fin 4) (s : Site n) (X : Mat) (ν : Fin 4)
    (z : Site n) : ‖single1 μ s X ν z‖ ≤ ‖X‖ := by
  by_cases h : ν = μ <;> by_cases h' : z = s <;> simp [single1, h, h']

/-- The pairing with a form carried by one bond is the trace at this bond. -/
theorem pairForm1_single1 {n : ℕ} [NeZero n] (a : ℂ) (μ : Fin 4) (s : Site n) (X : Mat)
    (B : Form1 N n) : pairForm1 a (single1 μ s X) B = a ^ 4 * ntr (X * B μ s) := by
  rw [pairForm1_apply, pair1_single1]

/-! ### The perturbation of the average at one bond -/

namespace RelativeAverage

/-- **The linear part of the average near the trivial configuration** (Core,
`prop:relative-average`(vii)): if `V = e^{iA}` with `‖A‖ ≤ δ` on the box of a bond, then
`‖Q(V)B - Q(1)B‖ ≤ C δ sup ‖B‖` there, the supremum over the bonds of the box. -/
theorem exists_norm_Qlin_sub_Qlin_one_le (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {n : ℕ} [NeZero n], 4 * h + 4 ≤ n →
      ∀ (V : Config N n) (A B : Form1 N n) (y : Site n) (κ : Fin 4) {δ M : ℝ}, 0 ≤ δ → δ ≤ c →
      0 ≤ M →
      (∀ ν z, BoxBond y h κ ν z → V ν z = expU (Complex.I • A ν z) ∧ ‖A ν z‖ ≤ δ) →
      (∀ ν z, BoxBond y h κ ν z → ‖B ν z‖ ≤ M) →
      ‖Qlin V y κ h B - Qlin oneC y κ h B‖ ≤ C * δ * M := by
  classical
  obtain ⟨c, C, hc, hC, hlip⟩ := relative_average_vii_box_uniform (N := N) h
  refine ⟨c, C, hc, hC, fun {n} _ hn V A B y κ {δ M} hδ hδc hM hV hB ↦ ?_⟩
  have hU : (oneC : Config N n).IsGaugeField := fun μ x ↦ by simp [oneC]
  have hR : ∀ {F : Form1 N n} {K : ℝ}, 0 ≤ K → (∀ ν z, BoxBond y h κ ν z → ‖F ν z‖ ≤ K) →
      ‖restrictF F (InBoxB y h κ)‖ ≤ K := fun {F K} hK hF ↦
    (pi_norm_le_iff_of_nonneg hK).2 fun ν ↦ (pi_norm_le_iff_of_nonneg hK).2 fun z ↦ by
      by_cases hz : BoxBond y h κ ν z
      · rw [restrictF_box_apply F hz]
        exact hF ν z hz
      · have h0 : restrictF F (InBoxB y h κ) ν z = 0 := ite_eq_right hz
        rwa [h0, norm_zero]
  have h₁ := hlip κ oneC hU hn y δ δ hδ hδ hδc hδc
    (fun μ' ν' z _ ↦ by simp [plaq, hol_oneC, hs, hs2, ntr, hδ]) A 0
    (fun ν z hz ↦ (hV ν z hz).2) (fun _ _ _ ↦ by simpa using hδ) B
  have hV' : Qlin V y κ h B = Qlin (moveC oneC A) y κ h B :=
    Qlin_congr (by omega) (fun ν z hz ↦ by simp [moveC, oneC, (hV ν z hz).1]) fun _ _ _ ↦ rfl
  rw [moveC_zero, ← smul_sub, norm_smul, Complex.norm_natCast, sub_zero] at h₁
  rw [hV']
  refine (le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast Nat.succ_pos (2 * h))).trans
    (h₁.trans ?_)
  gcongr
  · exact hR hδ fun ν z hz ↦ (hV ν z hz).2
  · exact hR hM hB

end RelativeAverage

/-! ### The transpose of the average of one step -/

namespace MultiscaleAverages

section

variable {n n' : ℕ} [NeZero n] [NeZero n'] (r : ℂ) (T : Form1 N n →ₗ[ℂ] Form1 N n')

/-- Transpose of a map between two lattices, with target to source spacing ratio `r`
(Supplement, `lem:average-square`, `lem:form-lift`). -/
def stepTranspose : Form1 N n' →ₗ[ℂ] Form1 N n :=
  transpose (pairForm1 ((1 : ℝ) : ℂ)) (pairForm1 r) (pairForm1_nondegenerate one_pos) T

/-- The common spacing cancels from the transpose (Supplement, `lem:average-square`). -/
theorem pairForm1_stepTranspose (a : ℂ) (Z : Form1 N n') (B : Form1 N n) :
    pairForm1 a (stepTranspose r T Z) B = pairForm1 (a * r) Z (T B) := by
  have e := transpose_spec _ (pairForm1 r) (pairForm1_nondegenerate one_pos) T Z B
  rw [pairForm1_mul_spacing, LinearMap.smul_apply, LinearMap.smul_apply, ← e, ← stepTranspose,
    ← LinearMap.smul_apply, ← LinearMap.smul_apply, ← pairForm1_mul_spacing, Complex.ofReal_one,
    mul_one]

/-- Single-bond test for the transpose (Supplement, proof of `lem:average-square`). -/
theorem ntr_mul_stepTranspose (Z : Form1 N n') (X : Mat) (μ : Fin 4) (s : Site n) :
    ntr (X * stepTranspose r T Z μ s) = r ^ 4 *
      ∑ κ, ∑ y, ntr (T (single1 μ s X) κ y * Z κ y) := by
  have e := pairForm1_stepTranspose r T 1 Z (single1 μ s X)
  rw [pairForm1_symm, pairForm1_single1, one_pow, one_mul, one_mul, pairForm1_symm] at e
  rw [e, pairForm1_apply', mul_sum]
  simp only [wpair_apply, mul_sum]

/-- The transpose reads only rows nonzero on a one-bond test
(Supplement, proof of `lem:average-square`). -/
theorem stepTranspose_apply_congr_right {μ : Fin 4} {s : Site n} {Z Z' : Form1 N n'}
    (he : ∀ κ y, (∃ X, T (single1 μ s X) κ y ≠ 0) → Z κ y = Z' κ y) :
    stepTranspose r T Z μ s = stepTranspose r T Z' μ s := by
  refine sub_eq_zero.1 (ntr_star_mul_self_eq_zero_iff.1 ?_)
  rw [mul_sub, ntr_sub, sub_eq_zero, ntr_mul_stepTranspose, ntr_mul_stepTranspose]
  apply congrArg (r ^ 4 * ·)
  refine sum_congr rfl fun κ _ ↦ sum_congr rfl fun y _ ↦ ?_
  by_cases h : ∃ X, T (single1 μ s X) κ y ≠ 0
  · rw [he κ y h]
  · push Not at h
    rw [h, zero_mul, zero_mul]

/-- Covariance on retained bonds passes to the transpose against restricted data
(Supplement, `lem:average-square`, `prop:scalar-defect`). -/
theorem stepTranspose_restrictOn_gauge (T' : Form1 N n →ₗ[ℂ] Form1 N n')
    (u : Site n → GLN) (v : Site n' → GLN) (D : Site n' → Prop)
    (hT : ∀ B κ y, (κ, y) ∈ Form1.bondsIn D →
      T' (AdF1 u B) κ y = Ad (v y) (T B κ y))
    {Z Z' : Form1 N n'}
    (hZ : ∀ κ y, (κ, y) ∈ Form1.bondsIn D → Z' κ y = Ad (v y) (Z κ y)) :
    stepTranspose r T' (Form1.restrictOn D Z') =
      AdF1 u (stepTranspose r T (Form1.restrictOn D Z)) := by
  refine sub_eq_zero.mp ((pairForm1_nondegenerate (N := N) (n := n) one_pos).1 _ ?_)
  intro X
  obtain ⟨B, rfl⟩ : ∃ B, AdF1 u B = X := by
    refine ⟨AdF1 u⁻¹ X, funext fun μ ↦ funext fun z ↦ ?_⟩
    simp only [AdF1, Pi.inv_apply, ← Ad_mul, mul_inv_cancel, Ad_one]
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, SFBounds.pairForm1_AdF1,
    pairForm1_stepTranspose, pairForm1_stepTranspose, pairForm1_apply', pairForm1_apply']
  simp only [wpair_apply]
  refine sum_congr rfl fun κ _ ↦ sum_congr rfl fun y _ ↦ ?_
  by_cases hy : (κ, y) ∈ Form1.bondsIn D
  · rw [Form1.restrictOn_apply_of_mem _ hy, Form1.restrictOn_apply_of_mem _ hy,
      hT B κ y hy, hZ κ y hy, ntr_Ad_mul, Ad_inv_Ad]
  · rw [Form1.restrictOn_apply_of_notMem _ hy, Form1.restrictOn_apply_of_notMem _ hy,
      zero_mul, zero_mul]

/-- Gauge covariance for the transpose at any spacing ratio (Supplement,
`lem:average-square`). -/
theorem stepTranspose_gauge (T' : Form1 N n →ₗ[ℂ] Form1 N n')
    (u : Site n → GLN) (v : Site n' → GLN)
    (hT : ∀ B, T' (AdF1 u B) = AdF1 v (T B)) (Z : Form1 N n') :
    stepTranspose r T' (AdF1 v Z) = AdF1 u (stepTranspose r T Z) := by
  simpa only [Form1.restrictOn_top, one_apply_eq_self] using
    stepTranspose_restrictOn_gauge r T T' u v ⊤
      (fun B κ y _ ↦ congrFun (congrFun (hT B) κ) y)
      (Z := Z) (Z' := AdF1 v Z) (fun _ _ _ ↦ rfl)

end

/-- Sum a line kernel against a single-bond test. For each backward shift just one block
contributes (Supplement, proofs of `lem:average-square` and `lem:form-lift`). -/
theorem stepTranspose_apply_of_lines {h m k j : ℕ} (hj : j < k)
    (T : Form1 N (nn h m k j) →ₗ[ℂ] Form1 N (nn h m k (j + 1)))
    (Z : Form1 N (nn h m k (j + 1))) (μ : Fin 4) (s : Site (nn h m k j))
    (F : Site (nn h m k j) → ℕ → Mat)
    (hdir : ∀ X κ, κ ≠ μ → ∀ y, T (single1 μ s X) κ y = 0)
    (hline : ∀ X y, ((2 * h + 1 : ℕ) : ℂ) ^ 4 * ntr (T (single1 μ s X) μ y * Z μ y) =
      ((2 * h + 1 : ℕ) : ℂ)⁻¹ * ∑ x : Pts h, ∑ t ∈ range (2 * h + 1),
        if ofs (up h m k j y) (offP h x) + t • unit _ μ = s then
          ntr (X * F (ofs (up h m k j y) (offP h x)) t) else 0) :
    stepTranspose ((2 * h + 1 : ℕ) : ℂ) T Z μ s =
      ((2 * h + 1 : ℕ) : ℂ)⁻¹ • ∑ t ∈ range (2 * h + 1), F (s - t • unit _ μ) t := by
  refine sub_eq_zero.1 (ntr_star_mul_self_eq_zero_iff.1 ?_)
  rw [mul_sub, ntr_sub, sub_eq_zero]
  generalize star (_ : Mat) = X
  rw [ntr_mul_stepTranspose, sum_eq_single_of_mem μ (mem_univ μ)]
  · let f (z : Site (nn h m k j)) := ∑ t ∈ range (2 * h + 1),
      if z + t • unit _ μ = s then ntr (X * F z t) else 0
    rw [mul_sum]
    simp only [hline, ← mul_sum]
    rw [← Fintype.sum_prod_type' fun (y : Site (nn h m k (j + 1))) (x : Pts h) ↦
      f (ofs (up h m k j y) (offP h x)), (RetainedUnit.blockDec_bijective h m k j hj).sum_comp f]
    unfold f
    rw [sum_comm]
    simp only [← eq_sub_iff_add_eq, sum_ite_eq', mem_univ, ite_true, mul_smul_comm, ntr_smul,
      mul_sum, ntr_sum]
  · intro κ _ hκ
    simp [hdir X κ hκ, ntr]

variable (h m k j : ℕ)

/-- **`Q(V)ᵀ`**, the transpose of the linear part of the average of one step for the pairings of the
lattices `T^{(j)}` and `T^{(j+1)}`, here with the weights `1` and `L⁴`; only their ratio matters
(`pairForm1_QstepT`). -/
def QstepT (V : Config N (nn h m k j)) :
    Form1 N (nn h m k (j + 1)) →ₗ[ℂ] Form1 N (nn h m k j) :=
  stepTranspose ((2 * h + 1 : ℕ) : ℂ) (Qstep h m k j V)

variable {h m k j}

/-- **`⟨Q(V)ᵀZ, B⟩ = ⟨Z, Q(V)B⟩`** for the pairings at the spacings `a` and `La`. -/
theorem pairForm1_QstepT (V : Config N (nn h m k j)) (a : ℂ) (Z : Form1 N (nn h m k (j + 1)))
    (B : Form1 N (nn h m k j)) :
    pairForm1 a (QstepT h m k j V Z) B =
      pairForm1 (a * (2 * h + 1 : ℕ)) Z (Qstep h m k j V B) :=
  pairForm1_stepTranspose _ _ a Z B

/-- The value of `Q(V)ᵀZ` at a bond, tested with a matrix. -/
theorem ntr_mul_QstepT (V : Config N (nn h m k j)) (Z : Form1 N (nn h m k (j + 1))) (X : Mat)
    (μ : Fin 4) (s : Site (nn h m k j)) :
    ntr (X * QstepT h m k j V Z μ s) = ((2 * h + 1 : ℕ) : ℂ) ^ 4 *
      ∑ κ, ∑ y, ntr (Qstep h m k j V (single1 μ s X) κ y * Z κ y) :=
  ntr_mul_stepTranspose _ _ Z X μ s

/-! ### The trivial configuration -/

/-- `(Q(1)B)_μ(y)` as a mean over the lines of the block, along the direction first. -/
theorem Qstep_one_apply_sum (B : Form1 N (nn h m k j)) (μ : Fin 4)
    (y : Site (nn h m k (j + 1))) :
    Qstep h m k j 1 B μ y = (((2 * h + 1) ^ 5 : ℕ) : ℂ)⁻¹ • ∑ p ∈ univ ×ˢ range (2 * h + 1),
      B μ (ofs (up h m k j y) (offP h p.1) + p.2 • unit _ μ) := by
  rw [Qstep_one_apply, WilsonLoop.blockLineAverage_apply, sum_product, ← Complex.coe_smul]
  push_cast
  rfl

/-- **`Q(1)` preserves the forms with values in a complex subspace**, being a mean of values
(`Qstep_one_apply_sum`); for instance in `𝔤^c` (`GaugeGroup.lieCSubmodule`). -/
theorem Qstep_one_apply_mem {p : Submodule ℂ Mat} {B : Form1 N (nn h m k j)}
    (hB : ∀ κ z, B κ z ∈ p) (μ : Fin 4) (y : Site (nn h m k (j + 1))) :
    Qstep h m k j 1 B μ y ∈ p := by
  rw [Qstep_one_apply_sum]
  exact p.smul_mem _ (p.sum_mem fun _ _ ↦ hB μ _)

/-- **`Q(1)ᵀ`**: `(Q(1)ᵀZ)_μ(s) = L⁻¹ Σ_{t < L} Z_μ(y_t)`, with `y_t` the block of `s - t e_μ`: a
bond lies on the lines of `L` points, one for each `t` (Supplement, the proof of
`lem:average-square`). -/
theorem QstepT_one_apply (hj : j < k) (Z : Form1 N (nn h m k (j + 1))) (μ : Fin 4)
    (s : Site (nn h m k j)) :
    QstepT h m k j 1 Z μ s = ((2 * h + 1 : ℕ) : ℂ)⁻¹ • ∑ t ∈ range (2 * h + 1),
      Z μ (blockIndex hj (s - t • unit _ μ)) := by
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine stepTranspose_apply_of_lines hj (Qstep h m k j 1) Z μ s
    (fun z _ ↦ Z μ (blockIndex hj z)) ?_ ?_
  · intro X κ hκ y
    rw [Qstep_one_apply_sum]
    simp [single1, hκ]
  intro X y
  rw [Qstep_one_apply_sum, sum_product, smul_mul_assoc, ntr_smul, Nat.cast_pow, sum_mul,
    ntr_sum, ← mul_assoc, show ((2 * h + 1 : ℕ) : ℂ) ^ 4 * (((2 * h + 1 : ℕ) : ℂ) ^ 5)⁻¹ =
      ((2 * h + 1 : ℕ) : ℂ)⁻¹ by field_simp]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_mul, ntr_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [single1, Pi.single_eq_same, Pi.single_apply, blockIndex_ofs]
  split_ifs
  · rfl
  · simp [ntr]

/-- **The oscillation term** (Supplement, the proof of `lem:average-square`): `Q(1)ᵀQ(1)Y` at a bond
is a mean of the values of `Y` at the bonds of the same direction within the distance `2L`. -/
theorem norm_QstepT_one_Qstep_one_sub_le (hj : j < k) (Y : Form1 N (nn h m k j)) (μ : Fin 4)
    (s : Site (nn h m k j)) {K : ℝ}
    (hK : ∀ z, dinf z s ≤ 2 * (2 * h + 1) → ‖Y μ z - Y μ s‖ ≤ K) :
    ‖QstepT h m k j 1 (Qstep h m k j 1 Y) μ s - Y μ s‖ ≤ K := by
  rw [QstepT_one_apply hj]
  refine norm_inv_smul_sum_sub_le (Nat.succ_pos _) (card_range _) fun t ht ↦ ?_
  rw [Qstep_one_apply_sum]
  refine norm_inv_smul_sum_sub_le (by positivity)
    (by simp [Pts, pow_succ]) fun p hp ↦ hK _ ?_
  exact (dinf_le_of_inBoxB (line_mem_box hj _ μ p.1 (mem_range.1 (mem_product.1 hp).2))
    (mem_box_blockIndex_sub hj μ s (mem_range.1 ht))).trans (by omega)

/-- `Q(1)` does not increase the supremum norm. -/
theorem norm_Qstep_one_apply_le {B : Form1 N (nn h m k j)} {M : ℝ} (hB : ∀ ν z, ‖B ν z‖ ≤ M)
    (μ : Fin 4) (y : Site (nn h m k (j + 1))) : ‖Qstep h m k j 1 B μ y‖ ≤ M := by
  rw [Qstep_one_apply_sum]
  exact norm_inv_smul_sum_le (by positivity) (by simp [Pts, pow_succ]) fun p _ ↦ hB _ _

/-! ### The perturbation of the transpose -/

/-- The average at a bond does not see a form which vanishes on the box of the bond. -/
theorem Qstep_apply_eq_zero (hj : j < k) (V : Config N (nn h m k j)) {B : Form1 N (nn h m k j)}
    {κ : Fin 4} {y : Site (nn h m k (j + 1))}
    (hB : ∀ ν z, BoxBond (up h m k j y) h κ ν z → B ν z = 0) : Qstep h m k j V B κ y = 0 := by
  rw [Qstep_apply, Qlin_congr (four_mul_add_two_le_nn h m k j hj) (V' := V) (B' := 0)
    (fun _ _ _ ↦ rfl) hB, map_zero]

/-- **The transpose of a small operator is small** (the duality of the proof of the Supplement,
`lem:average-square`): if `Q(V) - Q(1)` is at most `ε` at the bonds `c` whose boxes contain the bond
`(s, μ)`, and `‖Z(c)‖ ≤ M` there, then `Q(V)ᵀZ - Q(1)ᵀZ` is at most `8 N L⁴ ε M` at `(s, μ)`. -/
theorem norm_QstepT_sub_QstepT_one_le (hj : j < k) {V : Config N (nn h m k j)} {μ : Fin 4}
    {s : Site (nn h m k j)} {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hV : ∀ κ y, BoxBond (up h m k j y) h κ μ s → ∀ X : Mat,
      ‖Qstep h m k j V (single1 μ s X) κ y - Qstep h m k j 1 (single1 μ s X) κ y‖ ≤ ε * ‖X‖)
    {Z : Form1 N (nn h m k (j + 1))}
    (hZ : ∀ κ y, BoxBond (up h m k j y) h κ μ s → ‖Z κ y‖ ≤ M) :
    ‖QstepT h m k j V Z μ s - QstepT h m k j 1 Z μ s‖ ≤
      N * ((2 * h + 1 : ℕ) ^ 4 * (8 * (ε * M))) := by
  classical
  refine norm_le_of_forall_norm_ntr_mul_le fun X ↦ ?_
  have hterm (κ : Fin 4) (y : Site (nn h m k (j + 1))) :
      ‖ntr ((Qstep h m k j V (single1 μ s X) κ y - Qstep h m k j 1 (single1 μ s X) κ y) * Z κ y)‖ ≤
        if y ∈ readers hj s κ then ε * ‖X‖ * M else 0 := by
    by_cases hb : BoxBond (up h m k j y) h κ μ s
    · rw [ite_eq_left (mem_readers_of_boxBond hj hb)]
      exact (RetainedNear.norm_ntr_mul_op _ _).trans
        (mul_le_mul (hV κ y hb X) (hZ κ y hb) (norm_nonneg _) (by positivity))
    · have h0 : ∀ ν z, BoxBond (up h m k j y) h κ ν z → single1 μ s X ν z = 0 := fun ν z hz ↦
        (single1_apply ..).trans (ite_eq_right fun ⟨hν, hs⟩ ↦ hb (hν ▸ hs ▸ hz))
      rw [Qstep_apply_eq_zero hj V h0, Qstep_apply_eq_zero hj 1 h0, sub_self, zero_mul, ntr,
        Matrix.trace_zero, mul_zero, norm_zero]
      split_ifs <;> positivity
  rw [mul_sub, ntr_sub, ntr_mul_QstepT, ntr_mul_QstepT, ← mul_sub, norm_mul, norm_pow,
    Complex.norm_natCast, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [← sum_sub_distrib, ← ntr_sub, ← sub_mul]
  calc _ ≤ ∑ κ, ∑ y, if y ∈ readers hj s κ then ε * ‖X‖ * M else 0 :=
        norm_sum_le_of_le _ fun κ _ ↦ norm_sum_le_of_le _ fun y _ ↦ hterm κ y
    _ ≤ ∑ _κ : Fin 4, 2 * (ε * ‖X‖ * M) := by
        refine sum_le_sum fun κ _ ↦ ?_
        rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_two) (by positivity)
    _ = 8 * (ε * M) * ‖X‖ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-! ### The square of the average -/

/-- The chart of Supplement `lem:average-square` at a fine bond. On the box of every
coarse bond reading it, `V = exp(iA)` with `‖A‖ ≤ δ`. -/
def HasChartOnReadingBoxes (V : Config N (nn h m k j)) (A : Form1 N (nn h m k j))
    (μ : Fin 4) (s : Site (nn h m k j)) (δ : ℝ) : Prop :=
  ∀ κ y, BoxBond (up h m k j y) h κ μ s →
    ∀ ν z, BoxBond (up h m k j y) h κ ν z → V ν z = expU (Complex.I • A ν z) ∧ ‖A ν z‖ ≤ δ

/-- **The square of a one-step average** (Supplement, `lem:average-square`). There are numbers
`c > 0` and `C`, which depend on `N` and `L = 2h + 1` only, with the following property. Let
`b = (s, μ)` be a bond of `T^{(j)}`, and let `V = e^{iA}` with `‖A‖ ≤ δ ≤ c` on the boxes of the
bonds `(y, κ)` of `T^{(j+1)}` whose averages read `b`, i.e. whose boxes contain `s` and `s + e_μ`
(`BoxBond`; these boxes lie within the distance `2L` of `b`, `RelativeAverage.dinf_le_of_inBoxB`).
If `‖Y(b') - Y(b)‖ ≤ K` for the bonds `b'` in the direction `μ` within the distance `2L`, and
`‖Y(b')‖ ≤ M` for all the bonds `b'` within it, then `‖((Q(V)ᵀQ(V) - 1)Y)(b)‖ ≤ K + C δ M`.
In the Supplement `j` is the finest scale of run B, `A` is `a_{-1}` times its form, and
`δ = α a_{-1}/a_j`. -/
theorem exists_norm_QstepT_Qstep_sub_le (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j < k → 4 * h + 4 ≤ nn h m k j →
      ∀ (V : Config N (nn h m k j)) (A Y : Form1 N (nn h m k j)) (μ : Fin 4)
        (s : Site (nn h m k j)) {δ K M : ℝ}, 0 ≤ δ → δ ≤ c → 0 ≤ M →
      HasChartOnReadingBoxes V A μ s δ →
      (∀ z, dinf z s ≤ 2 * (2 * h + 1) → ‖Y μ z - Y μ s‖ ≤ K) →
      (∀ ν z, dinf z s ≤ 2 * (2 * h + 1) → ‖Y ν z‖ ≤ M) →
      ‖QstepT h m k j V (Qstep h m k j V Y) μ s - Y μ s‖ ≤ K + C * δ * M := by
  classical
  obtain ⟨c, C, hc, hC, hpert⟩ := exists_norm_Qlin_sub_Qlin_one_le N h
  refine ⟨c, C + 8 * N * (2 * h + 1 : ℕ) ^ 4 * C * (1 + C * c), hc, by positivity, ?_⟩
  intro m k j hj hn V A Y μ s δ K M hδ hδc hM hV hK hY
  -- the boxes of the bonds which read `(s, μ)` lie within the distance `2L`
  have hbox {κ : Fin 4} {y : Site (nn h m k (j + 1))}
      (hs : Bm (up h m k j y) h s ∨ Bp (up h m k j y) h κ s) {ν : Fin 4} {z : Site (nn h m k j)}
      (hz : BoxBond (up h m k j y) h κ ν z) : dinf z s ≤ 2 * (2 * h + 1) :=
    (dinf_le_of_inBoxB hz.1 hs).trans (by omega)
  have hE {κ : Fin 4} {y : Site (nn h m k (j + 1))}
      (hs : BoxBond (up h m k j y) h κ μ s) {B : Form1 N (nn h m k j)} {M' : ℝ}
      (hM' : 0 ≤ M') (hB : ∀ ν z, dinf z s ≤ 2 * (2 * h + 1) → ‖B ν z‖ ≤ M') :
      ‖Qstep h m k j V B κ y - Qstep h m k j 1 B κ y‖ ≤ C * δ * M' :=
    hpert hn V A B _ κ hδ hδc hM' (fun ν z hz ↦ hV κ y hs ν z hz)
      fun ν z hz ↦ hB ν z (hbox hs.1 hz)
  -- `Q(V)Y` at the bonds which read `(s, μ)`
  have hQ (κ : Fin 4) (y : Site (nn h m k (j + 1))) (hb : BoxBond (up h m k j y) h κ μ s) :
      ‖Qstep h m k j V Y κ y‖ ≤ (1 + C * c) * M := by
    have h₁ : ‖Qstep h m k j 1 Y κ y‖ ≤ M := by
      rw [Qstep_apply, Qlin_congr (by omega) (V' := 1)
        (B' := fun ν z ↦ if dinf z s ≤ 2 * (2 * h + 1) then Y ν z else 0) (fun _ _ _ ↦ rfl)
        fun ν z hz ↦ (ite_eq_left (hbox hb.1 hz)).symm]
      refine norm_Qstep_one_apply_le (fun ν z ↦ ?_) κ y
      split_ifs with hz
      · exact hY ν z hz
      · simpa using hM
    calc ‖Qstep h m k j V Y κ y‖ ≤ ‖Qstep h m k j 1 Y κ y‖ +
          ‖Qstep h m k j V Y κ y - Qstep h m k j 1 Y κ y‖ := norm_le_norm_add_norm_sub' _ _
      _ ≤ M + C * c * M := add_le_add h₁ ((hE hb hM hY).trans (by gcongr))
      _ = (1 + C * c) * M := by ring
  have h₁ := norm_QstepT_one_Qstep_one_sub_le hj Y μ s hK
  have h₂ : ‖QstepT h m k j 1 (Qstep h m k j V Y - Qstep h m k j 1 Y) μ s‖ ≤ C * δ * M := by
    rw [QstepT_one_apply hj]
    refine norm_inv_smul_sum_le (Nat.succ_pos _) (card_range _) fun t ht ↦ ?_
    exact hE (boxBond_blockIndex_sub hj μ s (mem_range.1 ht)) hM hY
  have h₃ := norm_QstepT_sub_QstepT_one_le hj (V := V) (μ := μ) (s := s) (ε := C * δ)
    (by positivity) (by positivity) (fun κ y hb X ↦ hE hb (norm_nonneg X) fun ν z _ ↦
      norm_single1_apply_le μ s X ν z) hQ
  have e : QstepT h m k j V (Qstep h m k j V Y) μ s - Y μ s =
      (QstepT h m k j 1 (Qstep h m k j 1 Y) μ s - Y μ s) +
        QstepT h m k j 1 (Qstep h m k j V Y - Qstep h m k j 1 Y) μ s +
        (QstepT h m k j V (Qstep h m k j V Y) μ s - QstepT h m k j 1 (Qstep h m k j V Y) μ s) := by
    rw [map_sub, Pi.sub_apply, Pi.sub_apply]
    abel
  rw [e]
  refine (norm_add₃_le.trans (add_le_add (add_le_add h₁ h₂) h₃)).trans_eq ?_
  ring

end MultiscaleAverages

end CoreLean
