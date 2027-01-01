module

public import CoreLean.WilsonLoop.Core.GradientProductTensor
public import CoreLean.WilsonLoop.Core.TensorDivergenceNear
public import CoreLean.WilsonLoop.Core.TwoRunNeighbouringFields
import CoreLean.WilsonLoop.Core.MovedAverageCurvature
import CoreLean.WilsonLoop.Core.TwoLatticeLiftTranspose
import CoreLean.WilsonLoop.Core.TwoRunCubeLipschitz
import CoreLean.WilsonLoop.Core.TwoRunGradientDataB
import CoreLean.WilsonLoop.Core.TwoRunResponseSamples

/-!
# The local products in the gradients of two runs

In Supplement `prop:two-run-gradients`, the coefficients have size `r` while the curvatures
have size `α + r`. We keep them separate when applying `lem:two-lattice-products`.

## Main definitions

* `TwoRunStep.firstProductDefect`, `TwoRunStep.productDefect`: the lifted products of run B minus
  those of run A, for the first products alone and for all local products.
* `TwoRunStep.localProductDefect`: the same for one of the two coefficient families, at given
  coefficient forms and curvatures.  `TwoRunStep.firstProductDefect_eq_localProductDefect` and
  `TwoRunStep.productDefect_eq_firstProductDefect_sub` express the two defects through it.

## Main statements

* `TwoRunStep.exists_isTensorFormNear_productDefect`: `eq:tensor-form` in one gauge for both the
  first product defect and the difference of the local products.

## References

* Supplement `prop:two-run-gradients`, `eq:gradient-products`, `eq:tensor-form`,
  `eq:neighbouring-fields`, `lem:two-lattice-products`.
-/

public section
noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkBridge WalkLocal
  WalkFamilies PairConcrete LatticePaths BlockHolonomies RelativeAverage RegularAverages Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace ParameterFamilies

variable {T : SeqDom} {m n : ℕ} {κ : ℝ}

/-- The local part `q - h` of the value entry in Supplement `prop:two-run-gradients`. -/
def gradientProducts (E : ParameterFamilies T hG m n κ) (Yc : Set (Tor (ellT T.L T.mT)))
    (σ : Finset (Tor (ellT T.L T.mT))) (s : Tor (ellT T.L T.mT) → ℂ) (Φ : Quad T N)
    (A' : Form1 N (SequenceAverages.N0 T)) : Form1 N (SequenceAverages.N0 T) :=
  bondProduct (gradientCoeff (aC T) Φ.U (E.unshift Yc σ s Φ A'))
      (curv (aC T) hG (E.movedConfig Yc σ s Φ A')) -
    bondProduct (hessCommCoeff Φ.U A') (curv (aC T) hG Φ.U)

end ParameterFamilies

namespace TwoRunStep

/-- `𝓛ᵀq^B - q^A`, the first products alone in Supplement `eq:gradient-products`. -/
def firstProductDefect (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
    (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ)
    (A' : Form1 N (SequenceAverages.N0 T.shift.fine)) : Form1 N (SequenceAverages.N0 T.A) :=
  firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
      (bondProduct (gradientCoeff (aC T.shift.fine) T.quadB.U (T.famB.unshift Yc σ s T.quadB A'))
        (curv (aC T.shift.fine) hG (T.famB.movedConfig Yc σ s T.quadB A'))) -
    bondProduct (gradientCoeff (aC T.A) T.quadA.U
        (T.famA.unshift Yc σ s T.quadA (T.shiftedArgument Yc σ s A')))
      (curv (aC T.A) hG (T.famA.movedConfig Yc σ s T.quadA (T.shiftedArgument Yc σ s A')))

/-- The difference of the local products, `g` in Supplement `prop:two-run-gradients`. -/
def productDefect (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
    (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ)
    (A' : Form1 N (SequenceAverages.N0 T.shift.fine)) : Form1 N (SequenceAverages.N0 T.A) :=
  firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
      (T.famB.gradientProducts Yc σ s T.quadB A') -
    T.famA.gradientProducts Yc σ s T.quadA (T.shiftedArgument Yc σ s A')

/-- One of the two local products in the gradients of Supplement `prop:two-run-gradients`, the
lifted product of run B minus that of run A: the coefficients are those of `B` and `A`
(`localProductCoeff`), and the curvatures those of `e^{iaX}U^B` and `e^{ia₀W}Ũ`. -/
def localProductDefect (T : TwoRunStep hG ν) (first : Bool)
    (A W : Form1 N (SequenceAverages.N0 T.A)) (B X : Form1 N (SequenceAverages.N0 T.shift.fine)) :
    Form1 N (SequenceAverages.N0 T.A) :=
  firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
      (bondProduct (localProductCoeff first (a0 T.shift.fine) T.quadB.U B)
        (curv (aC T.shift.fine) hG (expMul (aC T.shift.fine) X T.quadB.U))) -
    bondProduct (localProductCoeff first (a0 T.A) T.quadA.U A)
      (curv (aC T.A) hG (expMul (aC T.A) W T.quadA.U))

section Spec

variable (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
  (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ)
  (A' : Form1 N (SequenceAverages.N0 T.shift.fine))

/-- The lift in the local products is the transposed torus lift (Supplement `lem:form-lift`(iv)). -/
theorem localProductDefect_eq (first : Bool) (A W : Form1 N (SequenceAverages.N0 T.A))
    (B X : Form1 N (SequenceAverages.N0 T.shift.fine)) :
    T.localProductDefect first A W B X =
      T.shift.torusLiftT T.quadB.U
          (bondProduct (localProductCoeff first (a0 T.shift.fine) T.quadB.U B)
            (curv (aC T.shift.fine) hG (expMul (aC T.shift.fine) X T.quadB.U))) -
        bondProduct (localProductCoeff first (a0 T.A) T.quadA.U A)
          (curv (aC T.A) hG (expMul (aC T.A) W T.quadA.U)) :=
  congrArg (· - _) (T.shift.firstFormLiftT_eq _ _)

/-- The first products are the local products with the coefficients and the curvatures of the
argument `𝖣A'` of each run. -/
theorem firstProductDefect_eq_localProductDefect :
    T.firstProductDefect Yc σ s A' =
      T.localProductDefect true (T.famA.unshift Yc σ s T.quadA (T.shiftedArgument Yc σ s A'))
        (T.famA.unshift Yc σ s T.quadA (T.shiftedArgument Yc σ s A'))
        (T.famB.unshift Yc σ s T.quadB A') (T.famB.unshift Yc σ s T.quadB A') := by
  rw [firstProductDefect, localProductDefect]
  rfl

/-- The local products are the first products minus the commutator part, whose curvatures are those
of `U^B` and `Ũ` (Supplement `prop:two-run-gradients`). -/
theorem productDefect_eq_firstProductDefect_sub :
    T.productDefect Yc σ s A' = T.firstProductDefect Yc σ s A' -
      T.localProductDefect false (T.shiftedArgument Yc σ s A') 0 A' 0 := by
  have h : T.localProductDefect false (T.shiftedArgument Yc σ s A') 0 A' 0 =
      firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
          (bondProduct (hessCommCoeff T.quadB.U A') (curv (aC T.shift.fine) hG T.quadB.U)) -
        bondProduct (hessCommCoeff T.quadA.U (T.shiftedArgument Yc σ s A'))
          (curv (aC T.A) hG T.quadA.U) :=
    congrArg₂ (fun V V' ↦ firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
        (bondProduct (hessCommCoeff T.quadB.U A') (curv (aC T.shift.fine) hG V)) -
      bondProduct (hessCommCoeff T.quadA.U (T.shiftedArgument Yc σ s A')) (curv (aC T.A) hG V'))
      (expMul_zero_left _ _) (expMul_zero_left _ _)
  rw [h, firstProductDefect, sub_sub_sub_comm]
  exact congrArg (· - _) (map_sub _ _ _)

end Spec

open DirectAction RetainedSmallField LatticeKappa

/-! ### The data near a site, in a flat gauge -/

section Near

variable {T : TwoRunStep hG ν} {x₀ : Site (SequenceAverages.N0 T.A)}
  {u : Site (SequenceAverages.N0 T.shift.fine) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

variable (T) in
/-- The site of run A at a site of the first level of run B. -/
private abbrev toRunA (y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1)) :
    Site (SequenceAverages.N0 T.A) :=
  y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0)

variable (T x₀) in
/-- The sites of run A within `7a_n/4` of `x₀`, as sites of the first level of run B. -/
private def coarseBall : Set (Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1)) :=
  {y | dist (T.A.ef (T.toRunA y)) (T.A.ef x₀) ≤ 7 / 4 * T.spacing}

/-- The coefficients read run A two coarse steps away. -/
private theorem dist_ef_le_of_dinf_le {y} (hy : y ∈ coarseBall T x₀)
    {x : Site (SequenceAverages.N0 T.A)} (hx : dinf x (T.toRunA y) ≤ 2) :
    dist (T.A.ef x) (T.A.ef x₀) ≤ 2 * T.spacing := by
  refine (dist_triangle _ (T.A.ef (T.toRunA y)) _).trans ?_
  rw [dist_ef_eq]
  have h : (dinf x (T.toRunA y) : ℝ) ≤ 2 := by exact_mod_cast hx
  have hy' : dist (T.A.ef (T.toRunA y)) (T.A.ef x₀) ≤ 7 / 4 * T.spacing := hy
  linarith only [mul_le_mul_of_nonneg_right h (a0_pos T.A).le, T.thirteen_mul_a0_le_spacing,
    T.spacing_pos, hy']

private theorem mul_a0_fine : ((2 * hS T.A + 1 : ℕ) : ℝ) * a0 T.shift.fine = a0 T.A := by
  rw [← L_eq T.A, T.shift.a0_eq_mul_a0_fine]

private theorem dist_fine_ef_le {y} {z : Site (SequenceAverages.N0 T.shift.fine)}
    (hz : dinf z (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) ≤ 8 * (2 * hS T.A + 1)) :
    dist (T.shift.fine.ef z) (T.A.ef (T.toRunA y)) ≤ 8 * a0 T.A := by
  refine (T.shift.dist_fine_ef_ef_cast z y).trans_le ?_
  rw [← mul_a0_fine, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz) (a0_pos T.shift.fine).le

/-- The transposed lift at a site near `x₀` reads the ball of the flat gauge. -/
private theorem dist_fine_ef_le_three {y} (hy : y ∈ coarseBall T x₀)
    {z : Site (SequenceAverages.N0 T.shift.fine)}
    (hz : dinf z (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) ≤ 8 * (2 * hS T.A + 1)) :
    dist (T.shift.fine.ef z) (T.A.ef x₀) ≤ 3 * T.spacing := by
  refine (dist_triangle _ (T.A.ef (T.toRunA y)) _).trans ?_
  linarith only [T.thirteen_mul_a0_le_spacing, T.spacing_pos, dist_fine_ef_le hz,
    dist_ef_le_of_dinf_le hy (x := T.toRunA y) (by simp)]

/-- The plaquettes of `U^B` are small on the window of the transposed lift. -/
private theorem hs_plaq_sub_one_le_of_mem_liftWindow {Yc : Set (Tor (ellT T.A.L T.A.mT))}
    {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}
    (hpar : T.IsParameter Yc σ s) (hx₀ : ∃ p ∈ T.zB Yc σ, dist (T.A.ef x₀) p ≤ T.spacing)
    (μ κ : Fin 4) {z : Site (SequenceAverages.N0 T.shift.fine)}
    (hz : z ∈ liftWindow (h := hS T.A) (m := T.A.mT) (k := T.A.k) (coarseBall T x₀)) :
    hs ((plaq T.quadB.U μ κ z : Mat) - 1) ≤ T.α * (a0 T.shift.fine / T.spacing) ^ 2 := by
  obtain ⟨p, hp, hd⟩ := hx₀
  obtain ⟨y, hy, hz⟩ := hz
  have hm {w} (hw : dinf w z ≤ 2) : T.shift.fine.ef w ∈ T.Y := by
    refine hpar.fine_mem_of_dist_zB hp ((dist_triangle _ (T.shift.fine.ef z) _).trans ?_)
    have hw' : (dinf w z : ℝ) ≤ 2 := by exact_mod_cast hw
    refine (add_le_add ((dist_ef_eq (S := T.shift.fine) w z).trans_le
      (mul_le_mul_of_nonneg_right hw' (a0_pos T.shift.fine).le))
      ((dist_triangle _ _ _).trans
        (add_le_add (dist_fine_ef_le_three hy (hz.trans (by omega))) hd))).trans ?_
    linarith only [T.a0_fine_le_spacing, T.spacing_pos]
  exact T.curvature μ κ z ⟨hm (by simp), hm ((dinf_add_unit ..).trans (by decide)),
    hm ((dinf_add_unit ..).trans (by decide)), hm (dinf_add_succ (dinf_add_unit ..))⟩

variable {δ η M d : ℝ} {A : Form1 N (SequenceAverages.N0 T.A)}
  {B : Form1 N (SequenceAverages.N0 T.shift.fine)} {x : Site (SequenceAverages.N0 T.A)}

private theorem IsFlatGauge.isGField (hf : T.IsFlatGauge x₀ (3 * T.spacing) δ u) :
    IsGField G (T.quadB.U.gauge u) := fun _ _ ↦
  G.carrier.mul_mem (G.carrier.mul_mem (hf.mem _) (T.gauge _ _)) (G.carrier.inv_mem (hf.mem _))

/-- The links of `U^B` in the flat gauge, in the unit `a₀/a_n` of run A. -/
private theorem IsFlatGauge.norm_gauge_sub_one_le (hf : T.IsFlatGauge x₀ (3 * T.spacing) δ u)
    (hδ : δ ≤ 1) {z : Site (SequenceAverages.N0 T.shift.fine)}
    (hz : dist (T.shift.fine.ef z) (T.A.ef x₀) ≤ 3 * T.spacing) (κ : Fin 4) :
    ‖(T.quadB.U.gauge u κ z : Mat) - 1‖ ≤ a0 T.A / T.spacing / ((2 * hS T.A + 1 : ℕ) : ℝ) := by
  have ha := a0_pos T.shift.fine
  have ht := T.spacing_pos
  refine (hf.fine κ z hz).trans ((mul_le_of_le_one_left (by positivity) hδ).trans_eq ?_)
  rw [← mul_a0_fine]
  field_simp

/-- **The data of run A** of the local products in the flat gauge. -/
private theorem HasNearFields.coarse_data (H : T.HasNearFields u A B x M d)
    (hf : T.IsFlatGauge x₀ (3 * T.spacing) δ u) (hδ : δ ≤ 1) (hη : a0 T.A / T.spacing ≤ η)
    (hx : dist (T.A.ef x) (T.A.ef x₀) ≤ 3 * T.spacing) (κ : Fin 4) :
    T.quadA.U.gauge (u ∘ T.fineBase) κ x ∈ G.carrier ∧
      ‖(T.quadA.U.gauge (u ∘ T.fineBase) κ x : Mat) - 1‖ ≤ η ∧
      AdF1 (u ∘ T.fineBase) A κ x ∈ G.lie ∧ ‖AdF1 (u ∘ T.fineBase) A κ x‖ ≤ M / T.spacing := by
  obtain ⟨hu, he⟩ := hf.coarse κ x hx
  refine ⟨hu, he.trans ((mul_le_of_le_one_left (div_pos (a0_pos _) T.spacing_pos).le hδ).trans hη),
    G.Ad_mem_lie (hf.mem _) (H.memA κ), ?_⟩
  exact (SupportCont.opNorm_Ad_unitary (G.unitary _ (hf.mem (T.fineBase x))) _).trans_le
    ((le_div_iff₀' T.spacing_pos).2 (H.norm_formA_le κ))

/-- **The data of run B** of the local products in the flat gauge. -/
private theorem HasNearFields.fine_data (H : T.HasNearFields u A B x M d)
    (hf : T.IsFlatGauge x₀ (3 * T.spacing) δ u) (hδ : δ ≤ 1)
    {z : Site (SequenceAverages.N0 T.shift.fine)}
    (hz : dist (T.shift.fine.ef z) (T.A.ef x₀) ≤ 3 * T.spacing)
    (hzx : dist (T.shift.fine.ef z) (T.A.ef x) ≤ 10 * a0 T.A) (κ : Fin 4) :
    ‖(T.quadB.U.gauge u κ z : Mat) - 1‖ ≤ a0 T.A / T.spacing / ((2 * hS T.A + 1 : ℕ) : ℝ) ∧
      AdF1 u B κ z ∈ G.lie ∧ ‖AdF1 u B κ z‖ ≤ M / T.spacing :=
  ⟨hf.norm_gauge_sub_one_le hδ hz κ, G.Ad_mem_lie (hf.mem z) (H.memB κ z hzx),
    (SupportCont.opNorm_Ad_unitary (G.unitary _ (hf.mem z)) (B κ z)).trans_le
      ((le_div_iff₀' T.spacing_pos).2 (H.norm_formB_le κ z hzx))⟩

/-- **The fields of the two runs are close** in the flat gauge (Supplement
`eq:neighbouring-fields`), on the sites which the local products read. -/
private theorem HasNearFields.norm_sub_le (H : T.HasNearFields u A B x M (M * η)) {y}
    (hx : dinf x (T.toRunA y) ≤ 2) {z : Site (SequenceAverages.N0 T.shift.fine)}
    (hz : dinf z (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) ≤ 8 * (2 * hS T.A + 1)) (κ : Fin 4) :
    ‖AdF1 u B κ z - AdF1 (u ∘ T.fineBase) A κ x‖ ≤ M / T.spacing * η := by
  rw [norm_sub_rev, div_mul_eq_mul_div, le_div_iff₀' T.spacing_pos]
  apply H.dist_le
  refine (dist_triangle _ (T.A.ef (T.toRunA y)) _).trans ?_
  rw [dist_comm (T.A.ef (T.toRunA y)), dist_ef_eq]
  have h : (dinf x (T.toRunA y) : ℝ) ≤ 2 := by exact_mod_cast hx
  linarith only [dist_fine_ef_le hz, mul_le_mul_of_nonneg_right h (a0_pos T.A).le]

/-- **The curvature of run B** is at most `5 √N ρ a_n⁻²` in the flat gauge, where the plaquettes of
`U^B` and the form `X` are small. -/
private theorem IsFlatGauge.curv_fine_data (hf : T.IsFlatGauge x₀ (3 * T.spacing) δ u) {ρ : ℝ}
    (hρ : ρ ≤ 1) {S : Set (Site (SequenceAverages.N0 T.shift.fine))}
    (hP : ∀ μ κ z, z ∈ S →
      hs ((plaq T.quadB.U μ κ z : Mat) - 1) ≤ ρ * (a0 T.shift.fine / T.spacing) ^ 2)
    {X : Form1 N (SequenceAverages.N0 T.shift.fine)} (hX : ∀ κ z, X κ z ∈ G.lie)
    (hgrad : ∀ κ l z, T.spacing * ‖X κ z‖ +
      T.spacing ^ 2 * ‖Dfw (aC T.shift.fine) T.quadB.U l (X κ) z‖ ≤ ρ)
    {μ κ : Fin 4} {z : Site (SequenceAverages.N0 T.shift.fine)} (hz : PlaqIn S μ κ z) :
    AdF2 u (curv (aC T.shift.fine) hG (expMul (aC T.shift.fine) X T.quadB.U)) μ κ z ∈ G.lie ∧
      ‖AdF2 u (curv (aC T.shift.fine) hG (expMul (aC T.shift.fine) X T.quadB.U)) μ κ z‖ ≤
        5 * Real.sqrt N * ρ / T.spacing ^ 2 := by
  have hb := a0_pos T.shift.fine
  have ht := T.spacing_pos
  have hVX : IsGField G (expMul (aC T.shift.fine) X T.quadB.U) :=
    fun i w ↦ G.carrier.mul_mem ((hX i w).2 _) (T.gauge i w)
  refine ⟨G.Ad_mem_lie (hf.mem z) (curv_mem_lie hG (a0 T.shift.fine) hVX μ κ z), ?_⟩
  refine (SupportCont.opNorm_Ad_unitary (G.unitary _ (hf.mem z)) _).trans_le
    ((norm_curv_le_hs (aC T.shift.fine) hG hVX.gauge μ κ z).trans ?_)
  have hx := plaqBoundHS_expMul T.gauge hX hb ht hρ hP (fun κ l z _ ↦ hgrad κ l z) μ κ z hz
  rw [aC, Complex.norm_real, Real.norm_of_nonneg hb.le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx
    (Real.sqrt_nonneg N)) (sq_nonneg _)).trans_eq ?_
  field_simp

/-- The curvature of run A has values in `𝔤` in the flat gauge, where the moved field has. -/
private theorem IsFlatGauge.curv_coarse_mem_lie (hf : T.IsFlatGauge x₀ (3 * T.spacing) δ u)
    {W : Form1 N (SequenceAverages.N0 T.A)}
    (hW : ∀ x, dist (T.A.ef x) (T.A.ef x₀) ≤ 2 * T.spacing → ∀ κ, W κ x ∈ G.lie)
    {y w} (hy : y ∈ coarseBall T x₀) (hw : dinf w y ≤ 1) (μ κ : Fin 4) :
    AdF2 (u ∘ T.fineBase) (curv (aC T.A) hG (expMul (aC T.A) W T.quadA.U)) μ κ (T.toRunA w) ∈
      G.lie := by
  have hw' := (dinf_cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) w y).trans_le hw
  have h := curv_gauge_apply (aC T.A) hG (expMul (aC T.A) W T.quadA.U) (u ∘ T.fineBase) μ κ
    (x := T.toRunA w) (hf.mem _)
  refine (congrArg (· ∈ G.lie) h).mp ?_
  rw [← expMul_gauge']
  refine curv_mem_lie_of_plaqBond hG (a0 T.A) fun l x hx ↦ ?_
  have hd := dist_ef_le_of_dinf_le hy (x := x) (by
    rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      first | exact hw'.trans (by decide) | exact dinf_add_succ hw')
  exact G.unitary _ (G.carrier.mul_mem
    ((G.Ad_mem_lie (hf.mem (T.fineBase x)) (hW x hd l)).2 (a0 T.A))
    (hf.coarse l x (by linarith [T.spacing_pos])).1)

/-- The comparison of a `2`-form of run A with the average of one of run B does not depend on the
gauge (Supplement `eq:two-form-average`). -/
private theorem norm_AdF2_sub_Q2step_gauge (hu : ∀ z, u z ∈ G.carrier)
    (F : Form2 N (SequenceAverages.N0 T.A)) (R : Form2 N (SequenceAverages.N0 T.shift.fine))
    (μ κ : Fin 4) (w : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1)) :
    ‖AdF2 (u ∘ T.fineBase) F μ κ (T.toRunA w) -
        Q2step (hS T.A) T.A.mT (T.A.k + 1) 0 (T.quadB.U.gauge u) (AdF2 u R) μ κ w‖ =
      ‖F μ κ (T.toRunA w) - Q2step (hS T.A) T.A.mT (T.A.k + 1) 0 T.quadB.U R μ κ w‖ := by
  have h := Q2step_gauge_apply (h := hS T.A) (m := T.A.mT) (k := T.A.k + 1) (j := 0)
    T.quadB.U u R μ κ w
  have hA : AdF2 (u ∘ T.fineBase) F μ κ (T.toRunA w) =
      Ad (u (up (hS T.A) T.A.mT (T.A.k + 1) 0 w)) (F μ κ (T.toRunA w)) :=
    congrArg (fun z ↦ Ad (u z) (F μ κ (T.toRunA w))) (T.fineBase_cast w)
  exact (congrArg norm ((congrArg₂ (· - ·) hA h).trans (Ad_sub _ _ _).symm)).trans
    (SupportCont.opNorm_Ad_unitary (G.unitary _ (hu _)) _)

/-- **The local products in the gauge**: where the transposed lift is covariant, `Ad_v` of the
difference is that of the gauged data, with the transposed lift of one step. -/
private theorem Ad_localProductDefect (first : Bool) {W : Form1 N (SequenceAverages.N0 T.A)}
    {X : Form1 N (SequenceAverages.N0 T.shift.fine)} (μ : Fin 4)
    (y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1))
    (hcov : ∀ g : Form1 N (SequenceAverages.N0 T.shift.fine),
      T.shift.torusLiftT (T.quadB.U.gauge u) (AdF1 u g) μ (T.toRunA y) =
        AdF1 (u ∘ T.fineBase) (T.shift.torusLiftT T.quadB.U g) μ (T.toRunA y)) :
    Ad ((u ∘ T.fineBase) (T.toRunA y)) (T.localProductDefect first A W B X μ (T.toRunA y)) =
      straightLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k + 1) (j := 0) (T.quadB.U.gauge u)
          (Nat.succ_pos T.A.k) ⊤
          (bondProduct (localProductCoeff first (a0 T.shift.fine) (T.quadB.U.gauge u) (AdF1 u B))
            (AdF2 u (curv (aC T.shift.fine) hG (expMul (aC T.shift.fine) X T.quadB.U)))) μ y -
        bondProduct (localProductCoeff first (a0 T.A) (T.quadA.U.gauge (u ∘ T.fineBase))
            (AdF1 (u ∘ T.fineBase) A))
          (AdF2 (u ∘ T.fineBase) (curv (aC T.A) hG (expMul (aC T.A) W T.quadA.U))) μ
          (T.toRunA y) := by
  rw [T.localProductDefect_eq, Pi.sub_apply, Pi.sub_apply, Ad_sub]
  refine congrArg₂ (· - ·) ((hcov _).symm.trans ?_) (congrFun (congrFun
    (bondProduct_localProductCoeff_gauge first (a0 T.A) T.quadA.U A _ (u ∘ T.fineBase)) μ) _).symm
  rw [← bondProduct_localProductCoeff_gauge]
  exact T.shift.torusLiftT_apply_cast _ _ μ y

/-- **The tensor form from the unscaled bounds**: the powers of `a_n` in `IsTensorFormNear` from the
numbers of `lem:two-lattice-products` at the coefficients of size `M/a_n` and the curvatures of size
`D ρ a_n⁻²`. -/
private theorem IsFlatGauge.isTensorFormNear_of_rescaled
    (hf : T.IsFlatGauge x₀ (3 * T.spacing) δ u) (hδ : δ ≤ 1) (hη : a0 T.A / T.spacing ≤ η)
    {D ρ K P : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D) (hρ : 0 ≤ ρ) (hK : 0 ≤ K)
    (hP : 13 ^ 4 * (2 * (ν.L : ℝ) + 1) ≤ P) (hKP : 28 + K ≤ P)
    {g p : Form1 N (SequenceAverages.N0 T.A)} {Y : Form2 N (SequenceAverages.N0 T.A)}
    (hY : ∀ i μ x, Y i μ x ∈ G.lie ∧ ‖Y i μ x‖ ≤
      24 * (13 ^ 4 * (2 * (ν.L : ℝ) + 1) * (6 * (M / T.spacing) * (D * ρ / T.spacing ^ 2)) *
        a0 T.A))
    (hp : ∀ μ, ∀ y ∈ coarseBall T x₀,
      Ad ((u ∘ T.fineBase) (T.toRunA y)) (g μ (T.toRunA y)) =
        Ds1 (aC T.A) 1 (fun i ↦ Y i μ) (T.toRunA y) + p μ (T.toRunA y) ∧
      p μ (T.toRunA y) ∈ G.lie ∧ ‖p μ (T.toRunA y)‖ ≤
        24 * (6 * (M / T.spacing) * (D * ρ / T.spacing ^ 2)) *
          (2 * (10 * η) + (K + 8) * (a0 T.A / T.spacing))) :
    T.IsTensorFormNear g (u ∘ T.fineBase) Y p x₀ (7 / 4 * T.spacing) 1
      (24 * P * (6 * D) * M * ρ) η := by
  have ht := T.spacing_pos
  have ha := a0_pos T.A
  have hq := (div_pos ha ht).le
  have hball (x) (hx : dist (T.A.ef x) (T.A.ef x₀) ≤ 7 / 4 * T.spacing) :
      ∃ y ∈ coarseBall T x₀, T.toRunA y = x := by
    obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) x
    exact ⟨y, hx, rfl⟩
  refine ⟨fun _ ↦ hf.mem _, fun κ x hx ↦ ?_, fun i μ x ↦ G.lie_subset_lieC (hY i μ x).1,
    fun i μ x ↦ ?_, fun μ x hx ↦ ?_, fun μ x hx ↦ ?_, fun μ x hx ↦ ?_⟩
  · obtain ⟨hm, hn⟩ := hf.coarse κ x (by linarith)
    exact ⟨hm, hn.trans (mul_le_mul_of_nonneg_right hδ hq)⟩
  · refine (mul_le_mul_of_nonneg_left (hY i μ x).2 (pow_nonneg ht.le 3)).trans ?_
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hP (show 0 ≤ M * D * ρ by positivity)]
  · obtain ⟨y, hy, rfl⟩ := hball x hx
    exact G.lie_subset_lieC (hp μ y hy).2.1
  · obtain ⟨y, hy, rfl⟩ := hball x hx
    have he : 2 * (10 * η) + (K + 8) * (a0 T.A / T.spacing) ≤ P * η := by
      linarith only [mul_le_mul_of_nonneg_left hη (show 0 ≤ K + 8 by positivity),
        mul_le_mul_of_nonneg_right hKP (hq.trans hη)]
    refine (mul_le_mul_of_nonneg_left ((hp μ y hy).2.2.trans
      (mul_le_mul_of_nonneg_left he (by positivity))) (pow_nonneg ht.le 3)).trans_eq ?_
    field_simp
  · obtain ⟨y, hy, rfl⟩ := hball x hx
    exact (hp μ y hy).1

end Near

/-- One of the local products in Supplement `prop:two-run-gradients`. The two fields in
the coefficient have size `M` and discrepancy `M η` in the flat gauge. The curvature data
are controlled separately by `ρ`. The background case takes `X = 0`. -/
private theorem exists_isTensorFormNear_localProductDefect (hG : G.LieInput) (ν : TwoRunNumbers)
    (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν)
      {Yc : Set (Tor (ellT T.A.L T.A.mT))} {σ : Finset (Tor (ellT T.A.L T.A.mT))}
      {s : Tor (ellT T.A.L T.A.mT) → ℂ}, T.IsParameter Yc σ s →
      ∀ x₀, (∃ p ∈ T.zB Yc σ, dist (T.A.ef x₀) p ≤ T.spacing) →
      ∀ {δ ρ M η : ℝ} {u}, T.IsFlatGauge x₀ (3 * T.spacing) δ u → δ ≤ c →
      T.α ≤ ρ → ρ ≤ c → 0 ≤ M → M ≤ 1 → a0 T.A / T.spacing ≤ η →
      ∀ (first : Bool) (A W : Form1 N (SequenceAverages.N0 T.A))
        (B X : Form1 N (SequenceAverages.N0 T.shift.fine)),
      (∀ x, dist (T.A.ef x) (T.A.ef x₀) ≤ 2 * T.spacing →
        T.HasNearFields u A B x M (M * η) ∧ ∀ κ, W κ x ∈ G.lie) →
      W = firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
        (aC T.shift.fine) X →
      (∀ κ z, X κ z ∈ G.lie) →
      (∀ κ l z, T.spacing * ‖X κ z‖ +
        T.spacing ^ 2 * ‖Dfw (aC T.shift.fine) T.quadB.U l (X κ) z‖ ≤ ρ) →
      ∃ Y p, T.IsTensorFormNear (T.localProductDefect first A W B X)
        (u ∘ T.fineBase) Y p x₀ (7 / 4 * T.spacing) 1 (C * M * ρ) η := by
  rcases isEmpty_or_nonempty (TwoRunStep hG ν) with h | ⟨⟨T₀⟩⟩
  · exact ⟨1, one_pos, 0, le_rfl, fun T ↦ (h.false T).elim⟩
  have hh₀ : 1 ≤ (ν.L - 1) / 2 := by have := T₀.twelve_le_L; rw [T₀.L_eq] at this; omega
  obtain ⟨c₁, J, hc₁, hJ, HF⟩ :=
    exists_sq_mul_norm_curv_firstMovedField_sub_Q2step_le hG hGc _ hh₀
  obtain ⟨c₂, K, hc₂, hK, HT⟩ :=
    exists_isNearTranspose_straightLiftT_of_plaqBoundHS ((ν.L - 1) / 2) G hGc
  obtain ⟨c₃, hc₃, HG⟩ := exists_torusLiftT_gauge_of_isFlatGauge hG ν
  let D := 5 * Real.sqrt N + J
  have hD : 0 ≤ D := by unfold D; positivity
  let P := max (13 ^ 4 * (2 * (ν.L : ℝ) + 1)) (28 + K)
  have hP : 0 ≤ P := le_trans (by positivity) (le_max_right _ _)
  refine ⟨min (min c₁ c₂) (min c₃ 1), by positivity, 24 * P * (6 * D), by positivity, ?_⟩
  intro T Yc σ s hpar x₀ hx₀ δ ρ M η u hf hδ hαρ hc hM hM₁ hη first A W B X H hW hX hgrad
  have ht := T.spacing_pos
  have ha := a0_pos T.A
  have hb := a0_pos T.shift.fine
  have hρ := T.α_nonneg.trans hαρ
  have hq := (div_pos ha ht).le
  have h13 := T.thirteen_mul_a0_le_spacing
  obtain ⟨⟨hr₁, hr₂⟩, -, hr⟩ := by simpa only [le_min_iff] using hc
  obtain ⟨-, hg, hδ₁⟩ := by simpa only [le_min_iff] using hδ
  have hh : 1 ≤ hS T.A := by simpa only [hS, T.L_eq] using hh₀
  have hab := mul_a0_fine (T := T)
  rw [← show hS T.A = (ν.L - 1) / 2 by rw [hS, T.L_eq]] at HF HT
  let S := coarseBall T x₀
  have hplaq (μ κ z) (hz : z ∈ liftWindow (h := hS T.A) (m := T.A.mT) (k := T.A.k) S) :
      hs ((plaq T.quadB.U μ κ z : Mat) - 1) ≤ ρ * (a0 T.shift.fine / T.spacing) ^ 2 :=
    (hs_plaq_sub_one_le_of_mem_liftWindow hpar hx₀ μ κ hz).trans
      (mul_le_mul_of_nonneg_right hαρ (sq_nonneg _))
  have htrans := HT (m := T.A.mT) (j := 0) (k := T.A.k + 1) (Nat.succ_pos _)
    (four_mul_add_four_le_nn hh T.A.one_le_mT (Nat.succ_pos _)) _ S hq
    (fun y hy κ z hz _ ↦ ⟨hf.isGField κ z, hf.norm_gauge_sub_one_le hδ₁
      (dist_fine_ef_le_three hy ((mem_siteBox.1 hz).trans (by omega))) κ⟩)
    (fun y hy μ κ z hz ↦ by
      refine (hs_plaq_gauge_sub_one (hf.mem z) T.quadB.U μ κ).trans_le ?_
      exact (hplaq μ κ z ⟨y, hy, mem_siteBox.1 hz.1⟩).trans ((mul_le_of_le_one_right hρ
        (pow_le_one₀ (by positivity) ((div_le_one ht).2 T.a0_fine_le_spacing))).trans hr₂))
    (G.lieSubmodule hG) (Or.inl rfl)
  have haM : a0 T.A * (M / T.spacing) ≤ η := by
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right (mul_le_of_le_one_right ha.le hM₁) ht.le).trans hη
  have hbM : a0 T.shift.fine * (M / T.spacing) ≤ η := by
    refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans haM
    rw [← hab]
    exact le_mul_of_one_le_left hb.le (by exact_mod_cast Nat.le_add_left 1 (2 * hS T.A))
  -- The curvatures are compared before the gauge is changed.
  have hcurv {y} (hy : y ∈ S) (μ κ) {w} (hw : dinf w y ≤ 1) :
      ‖AdF2 (u ∘ T.fineBase) (curv (aC T.A) hG (expMul (aC T.A) W T.quadA.U)) μ κ
            (T.toRunA w) - Q2step (hS T.A) T.A.mT (T.A.k + 1) 0 (T.quadB.U.gauge u)
          (AdF2 u (curv (aC T.shift.fine) hG (expMul (aC T.shift.fine) X T.quadB.U))) μ κ w‖ ≤
        10 * η * (D * ρ / T.spacing ^ 2) := by
    have hu := (dinf_up_le (h := hS T.A) (m := T.A.mT) (Nat.succ_pos T.A.k) w y).trans
      (mul_le_of_le_one_right (by omega) hw)
    have h := HF (m := T.A.mT) (k := T.A.k) (by have := T.A.one_le_mT; omega)
      T.quadB.U T.gauge X hX hb (hab.trans_le T.a0_le_spacing) hρ hr₁ w μ κ
      (fun i j z hz ↦ hplaq i j z ⟨y, hy,
        (dinf_triangle _ _ _).trans ((add_le_add hz hu).trans (by omega))⟩)
      (fun i j z _ ↦ hgrad i j z)
    rw [hab] at h
    refine (norm_AdF2_sub_Q2step_gauge hf.mem _ _ μ κ w).trans_le ?_
    rw [hW, ← mul_div_assoc, le_div_iff₀' (by positivity)]
    refine h.trans ?_
    have hJ' : J ≤ D := le_add_of_nonneg_left (by positivity)
    have hη' : a0 T.A / T.spacing ≤ 10 * η := by linarith only [hq, hη]
    rw [mul_comm (10 * η), sq, ← mul_assoc J, mul_assoc (J * ρ)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hJ' hρ)
      ((mul_le_of_le_one_left hq hr).trans hη') (by positivity) (by positivity)
  obtain ⟨Y, p, hY, he⟩ := exists_bondProduct_sub_tensor hG hh
    (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) first S ha hb (by positivity)
    (D := D * ρ / T.spacing ^ 2) (by positivity) hq hη haM hbM
    (T.quadA.U.gauge (u ∘ T.fineBase)) (T.quadB.U.gauge u) (AdF1 (u ∘ T.fineBase) A) (AdF1 u B)
    (AdF2 (u ∘ T.fineBase) (curv (aC T.A) hG (expMul (aC T.A) W T.quadA.U)))
    (AdF2 u (curv (aC T.shift.fine) hG (expMul (aC T.shift.fine) X T.quadB.U))) hf.isGField
    (fun y hy κ x hx ↦ have hd := dist_ef_le_of_dinf_le hy hx
      (H x hd).1.coarse_data hf hδ₁ hη (by linarith only [ht, hd]) κ)
    (fun y hy κ z hz ↦ (H _ (dist_ef_le_of_dinf_le hy (by simp))).1.fine_data hf hδ₁
      (dist_fine_ef_le_three hy hz) ((dist_fine_ef_le hz).trans (by linarith only [ha])) κ)
    (fun y hy κ x z hx hz ↦ (H x (dist_ef_le_of_dinf_le hy hx)).1.norm_sub_le hx hz κ)
    (fun μ κ z hz ↦ (hf.curv_fine_data hr hplaq hX hgrad hz).imp_right fun h ↦ h.trans (by
      gcongr
      exact le_add_of_nonneg_right hJ))
    (fun y hy μ κ w hw ↦
      ⟨hf.curv_coarse_mem_lie (fun x hx ↦ (H x hx).2) hy hw μ κ, hcurv hy μ κ hw⟩) htrans
  rw [← L_eq T.A, T.L_eq] at hY
  refine ⟨Y, p, hf.isTensorFormNear_of_rescaled hδ₁ hη hM hD hρ hK (le_max_left _ _)
    (le_max_right _ _) hY fun μ y hy ↦ ⟨?_, (he μ y hy).2⟩⟩
  exact (Ad_localProductDefect first μ y fun g ↦ HG T x₀ hf hg (T.toRunA y)
    (by linarith only [dist_ef_le_of_dinf_le hy (x := T.toRunA y) (by simp), h13, ht]) g μ).trans
    (he μ y hy).1

variable (hG) in
/-- The local products of Supplement `prop:two-run-gradients` satisfy `eq:tensor-form` on
balls near `Z^B(σ)`. The first product alone has the smaller value error. Linearising numbers
and operator closeness are assumed here (expected from `def:two-run-step` and
`lem:two-run-parameter-operators`). -/
theorem exists_isTensorFormNear_productDefect (hGc : IsClosed G.mats)
    (hν : ν.IsLinearising hG) {D : ℝ} (hD : 0 ≤ D) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      T.HasCloseOperators Yc σ s (D * T.ε) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lie) →
        T.normB A' ≤ c →
      ∀ x₀, (∃ p ∈ T.zB Yc σ, dist (T.A.ef x₀) p ≤ T.spacing) →
      ∃ v, (∃ Υ q, T.IsTensorFormNear (T.firstProductDefect Yc σ s A') v Υ q x₀
          (7 / 4 * T.spacing) 1 (C * T.normB A' * (T.α + T.normB A')) (a0 T.A / T.spacing)) ∧
        ∃ Υ q, T.IsTensorFormNear (T.productDefect Yc σ s A') v Υ q x₀
          (7 / 4 * T.spacing) 1 (C * T.normB A' * (T.α + T.normB A'))
          (a0 T.A / T.spacing + T.ε * T.normB A') := by
  obtain ⟨c₁, hc₁, F, hF, H₁⟩ := exists_isFlatGauge hG ν hGc
  obtain ⟨c₂, hc₂, M, hM, H₂⟩ := exists_hasNearFields hG hGc hν hD
  obtain ⟨c₃, hc₃, C, hC, H₃⟩ := exists_isTensorFormNear_localProductDefect hG ν hGc
  obtain ⟨c₄, hc₄, H₄⟩ := exists_unshiftB_mem_lie_and_normB_le hG ν hν
  obtain ⟨c₅, hc₅, H₅⟩ := exists_linearise_unshift_shiftedArgument hG hGc hν
  have hc₆ := averageThreshold_pos G hGc ν.L
  let c := min (min (min c₁ c₂) (min c₄ c₅)) (averageThreshold G hGc ν.L)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨min c (min (min c₂ c₃ / (F + 1)) (min (c₃ / 4) (1 / (M + 1)))),
    by positivity, 4 * C * M, by positivity, ?_⟩
  intro T hα Yc σ s hs him hclose A' hA' hr x₀ hx
  have ha := T.α_nonneg
  have ht := T.spacing_pos
  have hr₀ := T.normB_nonneg A'
  obtain ⟨⟨⟨ha₁, ha₂⟩, ha₄, -⟩, ha₆⟩ := by simpa only [c, le_min_iff] using (le_min_iff.mp hα).1
  obtain ⟨hFα, ha₃, -⟩ := by simpa only [le_min_iff] using (le_min_iff.mp hα).2
  obtain ⟨⟨⟨-, hr₂⟩, hr₄, hr₅⟩, -⟩ := by simpa only [c, le_min_iff] using (le_min_iff.mp hr).1
  obtain ⟨-, hr₃, hMr⟩ := by simpa only [le_min_iff] using (le_min_iff.mp hr).2
  rw [le_div_iff₀' (by positivity)] at hFα hMr
  obtain ⟨hf₂, hf₃⟩ := le_min_iff.mp (show F * T.α ≤ min c₂ c₃ by linarith)
  obtain ⟨u, hf⟩ := H₁ T ha₁ Yc σ s hs x₀ (hx.imp fun _ h ↦ ⟨h.1, by linarith [h.2]⟩)
  have H := H₂ T ha₂ Yc σ s hs him hclose A' hA' hr₂ x₀ hx hf hf₂
  obtain ⟨hX, hXr⟩ := H₄ T ha₄ Yc σ s hs him A' hA' hr₄
  have hw := (H₅ T (T.hasSmallPlaquettes_of_α_le ha₆) Yc σ s hs A'
    (fun μ x ↦ G.lie_subset_lieC (hA' μ x)) ((T.landauValueNorm_le_normB _).trans hr₅)).2
  let ρ := 2 * (T.α + T.normB A')
  have hρ : T.α ≤ ρ := by unfold ρ; linarith
  have hρ₀ := ha.trans hρ
  have Hprod {η : ℝ} := H₃ T hs x₀ hx (η := η) hf hf₃ hρ (by unfold ρ; linarith)
    (mul_nonneg hM hr₀) (by linarith)
  obtain ⟨Y, p, hq⟩ := Hprod le_rfl true _ _ _ _
    (fun x hx ↦ ⟨(H x hx).1, (H x hx).1.memA⟩) hw hX
    (fun i j z ↦ (T.sample_le_normB _ i j z z).trans (by unfold ρ; linarith))
  have hle := le_add_of_nonneg_right (a := a0 T.A / T.spacing) (mul_nonneg T.ε_pos.le hr₀)
  obtain ⟨Y', p', hh⟩ := Hprod hle false _ 0 _ 0
    (fun x hx ↦ ⟨(H x hx).2, fun _ ↦ G.zero_mem_lie⟩)
    (firstMovedField_zero _ _).symm (fun _ _ ↦ G.zero_mem_lie) (by
      intros
      simpa [Dfw, Ad] using hρ₀)
  obtain ⟨h, h'⟩ := hq.sub hh (by positivity) (div_nonneg (a0_pos _).le ht.le) hle
  rw [show 2 * (C * (M * T.normB A') * ρ) =
      4 * C * M * T.normB A' * (T.α + T.normB A') by unfold ρ; ring] at h h'
  exact ⟨_, ⟨Y, p, h⟩, Y - Y', p - p', T.productDefect_eq_firstProductDefect_sub Yc σ s A' ▸ h'⟩

end TwoRunStep
end CoreLean.WilsonLoop
