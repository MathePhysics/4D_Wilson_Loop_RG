module

public import CoreLean.CentralBond
public import CoreLean.CurrentRemainder
public import CoreLean.HolderNorm
public import CoreLean.WilsonLoop.Core.AverageCurvature
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.CauchyConvex
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.SchwarzLipschitz
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.UnitsConj
public import CoreLean.WilsonLoop.Lattice.PathIncrement
public import CoreLean.WilsonLoop.Lattice.PlaqIn

/-!
# The curvature increment of a moved gauge field

## Main statements

* `MovedCurvature.exists_norm_defect_sub_le` controls the four-exponential product at two points.
* `exists_moved_curvature_split` splits the curvature into real Lie algebra valued forms
  and estimates them and the moved plaquettes.
* `MovedCurvature.Bounds.norm_transport_regularIncrement_sub_le_of_ladderIn` gives the
  transported estimate when both transverse strips lie in the set.

## Implementation notes

The regular matrix `defect` vanishes on each of the first two axes. Schwarz in the other
three variables supplies the extra power of the spacing in its Lipschitz estimate.
For the pointwise bounds the gradient is read on squares in the set. For the path bound
we specify the two components of the gradient read along the path. These are available
from the square bounds if both transverse translates of the path lie in the set.

## References

Supplement `lem:moved-curvature`, `eq:moved-curvature`. Core `lem:product-plaquette`,
`eq:product-exponents`, `def:current`.
-/

@[expose] public section

open Matrix NormedSpace Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open LatticePaths Transports

variable {N n : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Quad" => Mat × Mat × Mat × Mat

/-- The projection of the imaginary part takes values in the real Lie algebra even for
nonunitary matrices (Supplement, `lem:moved-curvature`). -/
theorem piIm_mem_lie (hG : G.LieInput) (Z : Mat) : piIm hG Z ∈ G.lie := by
  apply proj_mem_lie
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
  have e : star (1 / (2 * Complex.I) : ℂ) = -(1 / (2 * Complex.I)) := by
    simp only [one_div, star_inv₀, star_mul', Complex.star_def, Complex.conj_I, map_ofNat]
    field_simp
  rw [e, neg_smul, ← smul_neg, neg_sub]

namespace MovedCurvature

/-- The positive pair at `z = (u,u',w,w')` in Supplement `lem:moved-curvature`. -/
def left (z : Quad) : Mat :=
  exp (Complex.I • z.1) * exp (Complex.I • (z.2.1 + z.2.2.1))

/-- The negative pair at `z = (u,u',w,w')` in boundary order (Supplement
`lem:moved-curvature`). -/
def right (z : Quad) : Mat :=
  exp (Complex.I • -(z.1 + z.2.2.2)) * exp (Complex.I • -z.2.1)

/-- The regular matrix `f(u,u',w,w')` of Supplement `lem:moved-curvature`. -/
def defect (z : Quad) : Mat := left z * right z - 1

private theorem differentiable_defect :
    Differentiable ℂ (defect (N := N)) := by
  have he : Differentiable ℂ (exp : Mat → Mat) := fun x ↦ (exp_analytic x).differentiableAt
  unfold defect left right
  refine Differentiable.sub (Differentiable.mul (Differentiable.mul
    (he.comp ?_) (he.comp ?_)) (Differentiable.mul (he.comp ?_) (he.comp ?_))) ?_ <;>
    fun_prop

@[simp] theorem defect_fst_axis (u : Mat) : defect (u, 0, 0, 0) = 0 := by
  simp only [defect, left, right, add_zero, smul_zero, exp_zero, mul_one, neg_zero, smul_neg]
  rw [BakerCampbellHausdorff.exp_mul_exp_neg ℂ, sub_self]

@[simp] theorem defect_snd_axis (v : Mat) : defect (0, v, 0, 0) = 0 := by
  simp only [defect, left, right, add_zero, smul_zero, exp_zero, one_mul, neg_zero, smul_neg]
  rw [BakerCampbellHausdorff.exp_mul_exp_neg ℂ, sub_self]

/-- Schwarz and Cauchy on the product of balls in Supplement `lem:moved-curvature`.
The other three arguments remain bounded by `m` even after changing the first one. -/
private theorem axis_bound {f : Quad → Mat} {B m : ℝ} (hB : 0 < B)
    (hf : Differentiable ℂ f) (hb : ∀ z, ‖z‖ ≤ 3 → ‖f z‖ ≤ B)
    (hzero : ∀ x, f (x, 0, 0, 0) = 0)
    {x x' : Mat} {y : Mat × Mat × Mat} (hx : ‖x‖ ≤ 2) (hx' : ‖x'‖ ≤ 2)
    (hy : ‖y‖ ≤ m) (hm : m ≤ 2) :
    ‖f (x, y) - f (x', y)‖ ≤ B * m * ‖x - x'‖ := by
  have h := Complex.norm_sub_le_of_eq_zero_snd (R := 2) (r := 1) (s := 3)
    (a := 0) (b := 0) one_pos hf.differentiableOn (B := B)
    (fun z hz ↦ hb z (by
      rw [Prod.norm_def]
      simpa [max_le_iff, show (2 : ℝ) + 1 = 3 by norm_num] using
        And.intro (mem_ball.mp hz.1).le (mem_ball.mp hz.2).le))
    (fun x _ ↦ hzero x) (x := x') (x' := x) (y := y)
    (by simpa using hx') (by simpa using hx)
    (by simpa using (hy.trans hm).trans_lt (by norm_num : (2 : ℝ) < 3))
  rw [sub_zero] at h
  have : 0 ≤ m := (norm_nonneg _).trans hy
  refine h.trans ?_
  gcongr
  linarith

private theorem norm_quad_le_iff {z : Quad} {m : ℝ} :
    ‖z‖ ≤ m ↔ ‖z.1‖ ≤ m ∧ ‖z.2.1‖ ≤ m ∧ ‖z.2.2.1‖ ≤ m ∧ ‖z.2.2.2‖ ≤ m := by
  simp only [Prod.norm_def, max_le_iff]

/-- The two-point inequality of Supplement `lem:moved-curvature`. The product norm makes
the maximum exactly the largest of the eight input norms. -/
theorem exists_norm_defect_sub_le :
    ∃ C > (0 : ℝ), ∀ z z' : Quad, ‖z‖ ≤ 2 → ‖z'‖ ≤ 2 →
      ‖defect z - defect z'‖ ≤ C * (‖z.2.2.1 - z'.2.2.1‖ + ‖z.2.2.2 - z'.2.2.2‖ +
        max ‖z‖ ‖z'‖ * (‖z.1 - z'.1‖ + ‖z.2.1 - z'.2.1‖)) := by
  have hd := differentiable_defect (N := N)
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Quad) 3).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  let B := max K 1
  have hB : 0 < B := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hb (z : Quad) (hz : ‖z‖ ≤ 3) := (hK z (by simpa using hz)).trans (le_max_left K 1)
  have hL {z t : Quad} (hz : ‖z‖ ≤ 2) (ht : ‖t‖ ≤ 2) :
      ‖defect z - defect t‖ ≤ B * ‖z - t‖ := by
    rw [← div_one B]
    refine (convex_closedBall (0 : Quad) 2).norm_image_sub_le_of_forall_ball_subset one_pos
      hd.differentiableOn (D := closedBall 0 3)
      (fun z hz ↦ hb z (by simpa using hz)) ?_ (by simpa using ht) (by simpa using hz)
    intro w hw
    exact (ball_subset_ball' (by rw [mem_closedBall] at hw; linarith)).trans ball_subset_closedBall
  refine ⟨B, hB, ?_⟩
  rintro ⟨u, v, w, t⟩ ⟨u', v', w', t'⟩ hz hz'
  let m := max ‖(u, v, w, t)‖ ‖(u', v', w', t')‖
  have hm : m ≤ 2 := max_le hz hz'
  have h : ‖(u, v, w, t)‖ ≤ m ∧ ‖(u', v', w', t')‖ ≤ m :=
    ⟨le_max_left _ _, le_max_right _ _⟩
  rw [norm_quad_le_iff, norm_quad_le_iff] at h
  obtain ⟨⟨hu, hv, hw, ht⟩, hu', hv', hw', ht'⟩ := h
  have h₁ := axis_bound hB hd hb defect_fst_axis (hu.trans hm) (hu'.trans hm)
    (y := (v, w, t)) (max_le hv (max_le hw ht)) hm
  have h₂ := axis_bound (f := fun z : Quad ↦ defect (z.2.1, z.1, z.2.2)) hB
    (hd.comp (f := fun z : Quad ↦ (z.2.1, z.1, z.2.2)) (by fun_prop))
    (fun z hz ↦ hb _ (by
      rw [norm_quad_le_iff] at hz ⊢
      exact ⟨hz.2.1, hz.1, hz.2.2⟩)) (fun v ↦ defect_snd_axis v)
    (hv.trans hm) (hv'.trans hm) (y := (u', w, t))
    (max_le hu' (max_le hw ht)) hm
  have hmid : ‖(u', v', w', t)‖ ≤ 2 :=
    ((norm_quad_le_iff (z := (u', v', w', t))).mpr ⟨hu', hv', hw', ht⟩).trans hm
  have h₃ := hL (z := (u', v', w, t)) (t := (u', v', w', t))
    (((norm_quad_le_iff (z := (u', v', w, t))).mpr ⟨hu', hv', hw, ht⟩).trans hm) hmid
  have h₄ := hL hmid hz'
  simp only [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, norm_nonneg,
    sup_of_le_left, sup_of_le_right] at h₃ h₄
  refine (norm_sub_le_norm_sub_add_norm_sub _ (defect (u', v, w, t)) _).trans ?_
  refine (add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub _ (defect (u', v', w, t)) _).trans
    (add_le_add h₂ ((norm_sub_le_norm_sub_add_norm_sub _ (defect (u', v', w', t)) _).trans
      (add_le_add h₃ h₄))))).trans_eq ?_
  dsimp [m]
  ring

variable [NeZero n]

/-- The coordinates `(u,u',w,w')` of Supplement `lem:moved-curvature`. -/
def inputs (a : ℝ) (V : Config N n) (H : Form1 N n) (μ ν : Fin 4) (x : Site n) :
    Quad :=
  (a • H μ x, a • H ν x, a ^ 2 • gradU a V H (μ, ν) x, a ^ 2 • gradU a V H (ν, μ) x)

/-- The terms containing the original plaquette defect in Supplement `lem:moved-curvature`. -/
def errorTerm (z : Quad) (P : Mat) :=
  (left z - 1) * (P - 1) * right z + (P - 1) * (right z - 1)

/-- The scaled projection used for both parts of Supplement `eq:moved-curvature`. -/
def project (a : ℝ) (hG : G.LieInput) : Mat →ₗ[ℝ] Mat :=
  (a ^ 2)⁻¹ • piIm hG

variable {a r ρ t : ℝ} {S : Set (Site n)} {V : Config N n} {H : Form1 N n}
  {μ ν : Fin 4} {x y : Site n}

private theorem project_mem (a : ℝ) (hG : G.LieInput) (X : Mat) :
    project a hG X ∈ G.lie := by
  simpa only [project, LinearMap.smul_apply, Complex.coe_smul] using
    G.smul_mem_lie (piIm_mem_lie hG X) ((a ^ 2)⁻¹)

private theorem project_bound [NeZero N] (ha : 0 < a) (hr : 0 < r)
    (hG : G.LieInput) {X : Mat} (hX : ‖X‖ ≤ t * (a / r) ^ 2) :
    r ^ 2 * ‖project a hG X‖ ≤ Real.sqrt N * t := by
  rw [project, LinearMap.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ r ^ 2 * ((a ^ 2)⁻¹ * (Real.sqrt N * (t * (a / r) ^ 2))) := by
      gcongr
      exact (norm_piIm_le hG _).trans (mul_le_mul_of_nonneg_left hX (by positivity))
    _ = Real.sqrt N * t := by field_simp

/-- Core `eq:product-exponents` followed by the splitting of Supplement `lem:moved-curvature`. -/
private theorem plaq_sub_eq (ha : 0 < a) (V : Config N n) (H : Form1 N n)
    (μ ν : Fin 4) (x : Site n) :
    (plaq (expMul a H V) μ ν x : Mat) - (plaq V μ ν x : Mat) =
      defect (inputs a V H μ ν x) + errorTerm (inputs a V H μ ν x) (plaq V μ ν x) := by
  have he := (plaq_expMul_smul a H V μ ν x 1).1
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  simp only [one_smul, productExponent_two _ ha', productExponent_three _ ha'] at he
  rw [he]
  simp only [defect, errorTerm, inputs, gradU, left, right, mul_smul,
    smul_neg, smul_add, Complex.coe_smul, sq, neg_add, sub_eq_add_neg]
  noncomm_ring

/-- Core `def:current` only needs unitarity on the four edges here. -/
private theorem curv_eq_project (a : ℝ) (hG : G.LieInput)
    (hV : ∀ i z, z ∈ S → z + unit n i ∈ S → V i z ∈ G.carrier)
    (hx : PlaqIn S μ ν x) :
    curv a hG V μ ν x = project a hG ((plaq V μ ν x : Mat) - 1) := by
  have hp : plaq V μ ν x ∈ G.carrier := by
    rw [plaq_eq]
    exact G.carrier.mul_mem (G.carrier.mul_mem
      (G.carrier.mul_mem (hV _ _ hx.1 hx.2.1) (hV _ _ hx.2.1 hx.2.2.2))
      (G.carrier.inv_mem (hV _ _ hx.swap.2.1 hx.swap.2.2.2)))
      (G.carrier.inv_mem (hV _ _ hx.1 hx.2.2.1))
  rw [curv, project, LinearMap.smul_apply, piIm_sub_one hG (G.unitary _ hp),
    ← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_pow]

private theorem scaled_norm {X : Mat} (ha : 0 < a) (hr : 0 < r)
    (h : r * ‖X‖ ≤ ρ) : ‖a • X‖ ≤ ρ * (a / r) := by
  rw [norm_smul, Real.norm_of_nonneg ha.le]
  calc
    _ = (r * ‖X‖) * (a / r) := by field_simp
    _ ≤ ρ * (a / r) := mul_le_mul_of_nonneg_right h (by positivity)

private theorem pair_bound [NeZero N] {X Y : Mat} (hx : X ∈ G.lie) (hy : Y ∈ G.lie)
    (hX : ‖X‖ ≤ t) (hY : ‖Y‖ ≤ t) :
    ‖exp (Complex.I • X) * exp (Complex.I • Y)‖ ≤ 1 ∧
    ‖exp (Complex.I • X) * exp (Complex.I • Y) - 1‖ ≤ 2 * t := by
  have hu {Z : Mat} (hz : Z ∈ G.lie) : ‖exp (Complex.I • Z)‖ = 1 := by
    simpa using CentralBond.norm_exp_isX Z hz.1 1
  have hd {Z : Mat} (hz : Z ∈ G.lie) : ‖exp (Complex.I • Z) - 1‖ ≤ ‖Z‖ := by
    simpa using CentralBond.norm_exp_sub_exp_le Z 0 hz.1 (IsSelfAdjoint.zero _)
  constructor
  · exact (norm_mul_le _ _).trans_eq (by rw [hu hx, hu hy, one_mul])
  · rw [two_mul]
    exact (norm_mul_sub_one_le_of_norm_le_one (hu hx).le).trans
      (add_le_add ((hd hx).trans hX) ((hd hy).trans hY))

/-- Supplement `lem:moved-curvature`, small term before projection. The field supremum
at the two far edges bounds the transported exponents directly, giving `2ρa/r` per pair. -/
private theorem error_bound [NeZero N] (ha : 0 < a) (hr : 0 < r)
    (hV : ∀ i z, z ∈ S → z + unit n i ∈ S → V i z ∈ G.carrier)
    (hH : ∀ i z, z ∈ S → z + unit n i ∈ S → H i z ∈ G.lie ∧ r * ‖H i z‖ ≤ ρ)
    (hx : PlaqIn S μ ν x) {P : Mat} (hP : hs (P - 1) ≤ t * (a / r) ^ 2) :
    ‖errorTerm (inputs a V H μ ν x) P‖ ≤
      4 * Real.sqrt N * t * ρ * (a / r) * (a / r) ^ 2 := by
  have base {i j} (hp : PlaqIn S i j x) :
      a • H i x ∈ G.lie ∧ ‖a • H i x‖ ≤ ρ * (a / r) := by
    obtain ⟨hl, hb⟩ := hH _ _ hp.1 hp.2.1
    exact ⟨by simpa only [Complex.coe_smul] using G.smul_mem_lie hl a, scaled_norm ha hr hb⟩
  have side {i j} (hp : PlaqIn S i j x) :
      a • H j x + a ^ 2 • gradU a V H (i, j) x ∈ G.lie ∧
      ‖a • H j x + a ^ 2 • gradU a V H (i, j) x‖ ≤ ρ * (a / r) := by
    have e := congrArg (a • ·) (productExponent_two a (by exact_mod_cast ha.ne') H V i j x)
    rw [Complex.coe_smul, smul_add, smul_smul, ← sq] at e
    rw [gradU, ← e]
    obtain ⟨hl, hb⟩ := hH _ _ hp.2.1 hp.2.2.2
    have hv := hV i x hp.1 hp.2.1
    refine ⟨?_, scaled_norm ha hr (by rwa [G.opNorm_Ad hv])⟩
    simpa only [Complex.coe_smul] using G.smul_mem_lie (GaugeGroup.Ad_mem_lie hv hl) a
  have h₁ := (pair_bound (base hx).1 (side hx).1 (base hx).2 (side hx).2).2
  have h₂ := pair_bound (G.neg_mem_lie (side hx.swap).1) (G.neg_mem_lie (base hx.swap).1)
    (t := ρ * (a / r)) (by rw [norm_neg]; exact (side hx.swap).2)
    (by rw [norm_neg]; exact (base hx.swap).2)
  have h := (opNorm_le_sqrt_mul_hs _).trans (mul_le_mul_of_nonneg_left hP (Real.sqrt_nonneg _))
  let z := inputs a V H μ ν x
  have hl : ‖left z - 1‖ ≤ 2 * (ρ * (a / r)) := h₁
  have hr' : ‖right z - 1‖ ≤ 2 * (ρ * (a / r)) := h₂.2
  have hq : ‖right z‖ ≤ 1 := h₂.1
  unfold errorTerm
  refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  refine le_trans (b := 2 * (ρ * (a / r)) * (Real.sqrt N * (t * (a / r) ^ 2)) * 1 +
    Real.sqrt N * (t * (a / r) ^ 2) * (2 * (ρ * (a / r)))) ?_ (by ring_nf; exact le_rfl)
  have ht := (norm_nonneg _).trans h
  have hm := (norm_nonneg _).trans hl
  exact add_le_add (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul hl h (norm_nonneg _) hm)) hq (norm_nonneg _) (mul_nonneg hm ht))
    (mul_le_mul h hr' (norm_nonneg _) ht)

/-- The four coordinate bounds at relative spacing `t` in Supplement `eq:moved-curvature`. -/
def Sized (t ρ : ℝ) (z : Quad) : Prop :=
  ‖z.1‖ ≤ ρ * t ∧ ‖z.2.1‖ ≤ ρ * t ∧ ‖z.2.2.1‖ ≤ ρ * t ^ 2 ∧ ‖z.2.2.2‖ ≤ ρ * t ^ 2

private theorem Sized.norm_le {z : Quad} (hz : Sized t ρ z) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hρ : ρ ≤ 1) : ‖z‖ ≤ t := by
  have h₁ := mul_le_of_le_one_left ht.1 hρ
  have h₂ := (mul_le_of_le_one_left (sq_nonneg t) hρ).trans (sq_le ht.1 ht.2)
  rw [norm_quad_le_iff]
  exact ⟨hz.1.trans h₁, hz.2.1.trans h₁, hz.2.2.1.trans h₂, hz.2.2.2.trans h₂⟩

/-- The two-point inequality with inputs of orders `t` and `t²`, for both the pointwise
and the transported bounds in Supplement `eq:moved-curvature`. -/
theorem exists_scaled_bound :
    ∃ B > (0 : ℝ), ∀ {t ρ : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → ∀ {z z' : Quad},
      ‖z‖ ≤ t → ‖z'‖ ≤ t → Sized t ρ (z - z') →
      ‖defect z - defect z'‖ ≤ B * ρ * t ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_norm_defect_sub_le (N := N)
  refine ⟨4 * C, by positivity, fun {t ρ} ht {z z'} hz hz' hd ↦ ?_⟩
  have ht₂ := ht.2.trans (by norm_num : (1 : ℝ) ≤ 2)
  refine (h z z' (hz.trans ht₂) (hz'.trans ht₂)).trans ?_
  refine le_trans (b := C * (ρ * t ^ 2 + ρ * t ^ 2 + t * (ρ * t + ρ * t))) ?_
    (by ring_nf; exact le_rfl)
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hd.2.2.1 hd.2.2.2)
    (mul_le_mul (max_le hz hz') (add_le_add hd.1 hd.2.1) (by positivity) ht.1)) hC.le

omit [NeZero n] in
private theorem sized_inputs (ha : 0 < a) (hr : 0 < r)
    (hH : ∀ i z, z ∈ S → z + unit n i ∈ S → r * ‖H i z‖ ≤ ρ)
    (hD : ∀ i j z, PlaqIn S i j z → r ^ 2 * ‖gradU a V H (i, j) z‖ ≤ ρ)
    (hx : PlaqIn S μ ν x) : Sized (a / r) ρ (inputs a V H μ ν x) := by
  refine ⟨scaled_norm ha hr (hH _ _ hx.1 hx.2.1),
    scaled_norm ha hr (hH _ _ hx.1 hx.2.2.1), ?_, ?_⟩ <;>
    rw [div_pow] <;> exact scaled_norm (by positivity) (by positivity)
      (hD _ _ _ (by first | exact hx | exact hx.swap))

/-! ### Transport of the regular term -/

private def act (g : Matˣ) (z : Quad) : Quad :=
  (Ad g z.1, Ad g z.2.1, Ad g z.2.2.1, Ad g z.2.2.2)

private theorem norm_act {g : Matˣ} (hg : g ∈ G.carrier) (z : Quad) :
    ‖act g z‖ = ‖z‖ := by
  simp only [act, Prod.norm_def, G.opNorm_Ad hg]

/-- Equivariance of the regular contribution in Supplement `lem:moved-curvature`. -/
private theorem project_defect_act (a : ℝ) (hG : G.LieInput) {g : Matˣ}
    (hg : g ∈ G.carrier) (z : Quad) :
    Ad g (project a hG (defect z)) = project a hG (defect (act g z)) := by
  have he (X : Mat) : Ad g (exp X) = exp (Ad g X) := (Matrix.exp_units_conj g X).symm
  have ho : Ad g 1 = 1 := by simpa using Ad_smul_one g 1
  rw [project, LinearMap.smul_apply, ← Complex.coe_smul, Ad_smul, ← piIm_Ad hG hg,
    Complex.coe_smul, LinearMap.smul_apply]
  simp only [defect, left, right, act, Ad_sub, ho, Ad_mul_mul, he, Ad_smul, Ad_neg, Ad_add]

/-- In the path argument of Supplement `lem:moved-curvature`, read the difference at the
positive representative of the bond, also when traversing it backwards. -/
private theorem along_path (ha : 0 < a) (hr : 0 < r)
    {γ : List (Bond n)} (hγ : IsShortest x y γ)
    (hV : ∀ b ∈ γ, V b.posCoord.1 b.posCoord.2 ∈ G.carrier)
    (hD : ∀ b ∈ γ, r ^ 2 * ‖gradU a V H (b.dir, μ) b.posCoord.2‖ ≤ ρ) :
    r * ‖Ad (V.hol γ) (H μ y) - H μ x‖ ≤ ρ * (a * Blocks.d1 x y / r) := by
  have hf {i z} (hp : r ^ 2 * ‖gradU a V H (i, μ) z‖ ≤ ρ) :
      ‖Ad (V i z) (H μ (z + unit n i)) - H μ z‖ ≤ a * (ρ / r ^ 2) := by
    rw [productExponent_two a (by exact_mod_cast ha.ne'), add_sub_cancel_left,
      Complex.coe_smul, norm_smul, Real.norm_of_nonneg ha.le]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀' (by positivity)).2 hp) ha.le
  have ht := norm_transport_sub_le_of_forall_bond hγ hV (f := H μ)
    (δ := a * (ρ / r ^ 2)) fun b hb ↦ hf (hD b hb)
  exact (mul_le_mul_of_nonneg_left ht hr.le).trans_eq (by field_simp)

/-- Apply the two different powers of the spacing to the transported differences in
Supplement `eq:moved-curvature`. -/
private theorem sized_transport (ha : 0 < a) (hr : 0 < r) (hρ : 0 ≤ ρ)
    {γ : List (Bond n)} (hγ : IsShortest x y γ)
    (hV : ∀ b ∈ γ, V b.posCoord.1 b.posCoord.2 ∈ G.carrier)
    (hD : ∀ b ∈ γ, ∀ i ∈ ({μ, ν} : Set (Fin 4)),
      r ^ 2 * ‖gradU a V H (b.dir, i) b.posCoord.2‖ ≤ ρ)
    {β : ℝ} (hβ : β ≤ 1) (hd : a * Blocks.d1 x y ≤ r)
    (hΔ : ∀ i ∈ ({(μ, ν), (ν, μ)} : Set (Fin 4 × Fin 4)),
      r ^ 2 * ‖Ad (V.hol γ) (gradU a V H i y) - gradU a V H i x‖ ≤
        ρ * (a * Blocks.d1 x y / r) ^ β) :
    Sized (a / r) (ρ * (a * Blocks.d1 x y / r) ^ β)
      (act (V.hol γ) (inputs a V H μ ν y) - inputs a V H μ ν x) := by
  have hq := Real.self_le_rpow_of_le_one (by positivity)
    ((div_le_one hr).2 hd) hβ
  have hμ := along_path ha hr hγ hV (μ := μ) fun b hb ↦ hD b hb μ (by simp)
  have hν := along_path ha hr hγ hV (μ := ν) fun b hb ↦ hD b hb ν (by simp)
  have e (s : ℝ) (Z : Mat) : Ad (V.hol γ) (s • Z) = s • Ad (V.hol γ) Z := by
    rw [← Complex.coe_smul, Ad_smul, Complex.coe_smul]
  simp only [Sized, act, inputs, Prod.mk_sub_mk, e, ← smul_sub, div_pow]
  have h := mul_le_mul_of_nonneg_left hq hρ
  exact ⟨scaled_norm ha hr (hμ.trans h), scaled_norm ha hr (hν.trans h),
    scaled_norm (by positivity) (by positivity) (hΔ (μ, ν) (by simp)),
    scaled_norm (by positivity) (by positivity) (hΔ (ν, μ) (by simp))⟩

/-- Recombine the two bounds before projection for the last assertion of
Supplement `lem:moved-curvature`. -/
private theorem moved_hs_bound [NeZero N] {P W X Y : Mat} {B C s u v : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : 0 ≤ u) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hB : 0 ≤ B) (hs₀ : 0 ≤ s) (hC : B + s + 1 ≤ C)
    (he : W - P = X + Y) (hp : hs (P - 1) ≤ u * t ^ 2)
    (hx : ‖X‖ ≤ B * v * t ^ 2) (hy : ‖Y‖ ≤ s * u * v * t * t ^ 2) :
    hs (W - 1) ≤ C * (u + v) * t ^ 2 := by
  have hv₀ := hv.1
  have h₁ := mul_le_of_le_one_right (mul_nonneg hs₀ hu) hv.2
  have h₂ := (mul_le_of_le_one_right (by positivity : 0 ≤ s * u * v) ht.2).trans h₁
  have h₃ := hy.trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))
  rw [← sub_add_sub_cancel W P 1, he]
  refine (hs_add_le _ _).trans (add_le_add
    ((hs_le_opNorm (NeZero.pos N) _).trans ((norm_add_le _ _).trans (add_le_add hx h₃)))
    hp |>.trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ u + v)) (sq_nonneg t))
  rw [← add_mul, ← add_mul]
  gcongr
  nlinarith [mul_nonneg hB hu, mul_nonneg hs₀ hv₀]

/-! ### The two forms and their estimates -/

/-- The four local hypotheses of Supplement `lem:moved-curvature`. -/
structure Bounds (G : GaugeGroup N) (a r ρ₀ ρ₁ : ℝ) (S : Set (Site n))
    (V : Config N n) (H : Form1 N n) : Prop where
  gauge : ∀ i z, z ∈ S → z + unit n i ∈ S → V i z ∈ G.carrier
  field : ∀ i z, z ∈ S → z + unit n i ∈ S → H i z ∈ G.lie ∧ r * ‖H i z‖ ≤ ρ₁
  gradient : ∀ i j z, PlaqIn S i j z → r ^ 2 * ‖gradU a V H (i, j) z‖ ≤ ρ₁
  plaquette : ∀ i j z, i ≠ j → PlaqIn S i j z →
    hs ((plaq V i j z : Mat) - 1) ≤ ρ₀ * (a / r) ^ 2

/-- The regular two-form of Supplement `eq:moved-curvature`. -/
def regularIncrement (a : ℝ) (hG : G.LieInput) (V : Config N n) (H : Form1 N n) : Form2 N n :=
  fun μ ν x ↦ project a hG (defect (inputs a V H μ ν x))

/-- The small two-form of Supplement `eq:moved-curvature`. -/
def smallIncrement (a : ℝ) (hG : G.LieInput) (V : Config N n) (H : Form1 N n) : Form2 N n :=
  fun μ ν x ↦ project a hG (errorTerm (inputs a V H μ ν x) (plaq V μ ν x))

/-- A common constant for Supplement `eq:moved-curvature`, depending only on dimension. -/
def incrementConstant (N : ℕ) : ℝ :=
  let B := (exists_scaled_bound (N := N)).choose
  let s := Real.sqrt N
  max (s * B) (max (s * (4 * s)) (B + 4 * s + 1))

theorem incrementConstant_pos (N : ℕ) : 0 < incrementConstant N := by
  have hB := (exists_scaled_bound (N := N)).choose_spec.1
  exact lt_of_lt_of_le (lt_of_lt_of_le (by positivity) (le_max_right _ _)) (le_max_right _ _)

variable (hG : G.LieInput)

omit [NeZero n] in
theorem regularIncrement_mem_lie : regularIncrement a hG V H μ ν x ∈ G.lie := by
  exact project_mem _ _ _

omit [NeZero n] in
theorem smallIncrement_mem_lie : smallIncrement a hG V H μ ν x ∈ G.lie := by
  exact project_mem _ _ _

omit [NeZero n] in
theorem smallIncrement_eq_zero (hp : plaq V μ ν x = 1) :
    smallIncrement a hG V H μ ν x = 0 := by
  simp [smallIncrement, hp, errorTerm]

namespace Bounds

variable {ρ₀ ρ₁ : ℝ} (h : Bounds G a r ρ₀ ρ₁ S V H) (ha : 0 < a) (har : a ≤ r)
  (h₀ : ρ₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : ρ₁ ∈ Set.Icc (0 : ℝ) 1)

include h ha

/-- The curvature identity in Supplement `lem:moved-curvature`. -/
theorem curv_sub_eq (hx : PlaqIn S μ ν x) :
    curv a hG (expMul a H V) μ ν x - curv a hG V μ ν x =
      regularIncrement a hG V H μ ν x + smallIncrement a hG V H μ ν x := by
  have hW (i z) (hz : z ∈ S) (hi : z + unit n i ∈ S) : expMul a H V i z ∈ G.carrier :=
    G.carrier.mul_mem ((h.field i z hz hi).1.2 a) (h.gauge i z hz hi)
  rw [curv_eq_project a hG hW hx, curv_eq_project a hG h.gauge hx, ← map_sub,
    sub_sub_sub_cancel_right, plaq_sub_eq ha, map_add]
  rfl

include har h₁

omit [NeZero n] in
private theorem norm_defect_le (hx : PlaqIn S μ ν x) :
    ‖defect (inputs a V H μ ν x)‖ ≤
      (exists_scaled_bound (N := N)).choose * ρ₁ * (a / r) ^ 2 := by
  have hr := ha.trans_le har
  have ht : a / r ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hr).2 har⟩
  have size := sized_inputs ha hr (fun i z hz hi ↦ (h.field i z hz hi).2) h.gradient hx
  have hf := (exists_scaled_bound (N := N)).choose_spec.2 (ρ := ρ₁) (z' := 0) ht
    (size.norm_le ht h₁.2) (by rw [norm_zero]; exact ht.1) (by rwa [sub_zero])
  rwa [show defect (0 : Quad) = 0 from defect_fst_axis 0, sub_zero] at hf

variable [NeZero N]

omit [NeZero n] in
/-- The regular supremum bound in Supplement `eq:moved-curvature`. -/
theorem norm_regularIncrement_le (hx : PlaqIn S μ ν x) :
    r ^ 2 * ‖regularIncrement a hG V H μ ν x‖ ≤ incrementConstant N * ρ₁ := by
  refine (project_bound ha (ha.trans_le har) hG (h.norm_defect_le ha har h₁ hx)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) h₁.1

include h₀ in
/-- The small supremum bound in Supplement `eq:moved-curvature` for distinct directions. -/
theorem norm_smallIncrement_le (hne : μ ≠ ν) (hx : PlaqIn S μ ν x) :
    r ^ 2 * ‖smallIncrement a hG V H μ ν x‖ ≤ incrementConstant N * ρ₀ * ρ₁ * (a / r) := by
  have hr := ha.trans_le har
  have herr := error_bound ha hr h.gauge h.field hx (h.plaquette _ _ _ hne hx)
  refine (project_bound ha hr hG herr).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) h₀.1) h₁.1)
    (div_pos ha hr).le

include h₀ in
/-- The moved plaquette estimate of Supplement `lem:moved-curvature`. -/
theorem hs_plaq_expMul_le (hne : μ ≠ ν) (hx : PlaqIn S μ ν x) :
    hs ((plaq (expMul a H V) μ ν x : Mat) - 1) ≤
      incrementConstant N * (ρ₀ + ρ₁) * (a / r) ^ 2 := by
  have hr := ha.trans_le har
  have hp := h.plaquette _ _ _ hne hx
  exact moved_hs_bound (ht := ⟨by positivity, (div_le_one hr).2 har⟩) (hu := h₀.1)
    (hv := h₁) (hB := (exists_scaled_bound (N := N)).choose_spec.1.le)
    (hs₀ := by positivity) (hC := (le_max_right _ _).trans (le_max_right _ _))
    (he := plaq_sub_eq ha V H μ ν x) (hp := hp) (hx := h.norm_defect_le ha har h₁ hx)
    (hy := error_bound ha hr h.gauge h.field hx hp)

variable {γ : List (Bond n)} {β : ℝ}

/-- The transported estimate of Supplement `eq:moved-curvature` with the two gradient
components specified along the path. The translated-path case of the source's path condition
(`S-lem:moved-curvature`, repaired upstream) gives these bounds, as used in
`norm_transport_regularIncrement_sub_le_of_ladderIn`. -/
theorem norm_transport_regularIncrement_sub_le (hx : PlaqIn S μ ν x) (hy : PlaqIn S μ ν y)
    (hγ : IsShortest x y γ) (hS : ∀ b ∈ γ, b.site ∈ S ∧ b.plus ∈ S)
    (hpath : ∀ b ∈ γ, ∀ i ∈ ({μ, ν} : Set (Fin 4)),
      r ^ 2 * ‖gradU a V H (b.dir, i) b.posCoord.2‖ ≤ ρ₁)
    (hβ : β ≤ 1) (hd : a * Blocks.d1 x y ≤ r)
    (hΔ : ∀ i ∈ ({(μ, ν), (ν, μ)} : Set (Fin 4 × Fin 4)),
      r ^ 2 * ‖Ad (V.hol γ) (gradU a V H i y) - gradU a V H i x‖ ≤
        ρ₁ * (a * Blocks.d1 x y / r) ^ β) :
    r ^ 2 * ‖Ad (V.hol γ) (regularIncrement a hG V H μ ν y) - regularIncrement a hG V H μ ν x‖ ≤
      incrementConstant N * ρ₁ * (a * Blocks.d1 x y / r) ^ β := by
  have hr := ha.trans_le har
  have ht : a / r ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hr).2 har⟩
  have bound {z} (hz : PlaqIn S μ ν z) :=
    (sized_inputs ha hr (fun i w hw hi ↦ (h.field i w hw hi).2) h.gradient hz).norm_le ht h₁.2
  have hv : ∀ b ∈ γ, V b.posCoord.1 b.posCoord.2 ∈ G.carrier := by
    rintro ⟨z, i, p⟩ hb
    obtain ⟨h₁, h₂⟩ := hS _ hb
    cases p
    · exact h.gauge i _ h₂ (by simpa [Bond.plus] using h₁)
    · exact h.gauge i _ h₁ h₂
  have hg := hol_mem_of_forall_bond hv
  have hdiff := sized_transport ha hr h₁.1 hγ hv hpath hβ hd hΔ
  have hf := (exists_scaled_bound (N := N)).choose_spec.2 ht
    (by rw [norm_act hg]; exact bound hy) (bound hx) hdiff
  unfold regularIncrement
  rw [project_defect_act a hG hg, ← map_sub]
  refine (project_bound ha hr hG hf).trans ?_
  simp only [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) h₁.1)
    (by positivity)

/-- When both transverse strips lie in `S`, the square bounds supply all the differences
used on the path in Supplement `eq:moved-curvature`. -/
theorem norm_transport_regularIncrement_sub_le_of_ladderIn
    (hx : PlaqIn S μ ν x) (hy : PlaqIn S μ ν y) (hγ : IsShortest x y γ)
    (hL : ∀ i ∈ ({μ, ν} : Set (Fin 4)), LadderIn S (unit n i) γ)
    (hβ : β ≤ 1) (hd : a * Blocks.d1 x y ≤ r)
    (hΔ : ∀ i ∈ ({(μ, ν), (ν, μ)} : Set (Fin 4 × Fin 4)),
      r ^ 2 * ‖Ad (V.hol γ) (gradU a V H i y) - gradU a V H i x‖ ≤
        ρ₁ * (a * Blocks.d1 x y / r) ^ β) :
    r ^ 2 * ‖Ad (V.hol γ) (regularIncrement a hG V H μ ν y) - regularIncrement a hG V H μ ν x‖ ≤
      incrementConstant N * ρ₁ * (a * Blocks.d1 x y / r) ^ β := by
  refine h.norm_transport_regularIncrement_sub_le hG ha har h₁ hx hy hγ ?_ ?_ hβ hd hΔ
  · exact fun b hb ↦ ⟨(hL μ (by simp) b hb).1, (hL μ (by simp) b hb).2.1⟩
  rintro ⟨z, i, p⟩ hb j hj
  apply h.gradient
  obtain ⟨hz, hi, hj', hij⟩ := hL j hj _ hb
  cases p
  · exact ⟨hi, by simpa using hz, hij, by simpa using hj'⟩
  · exact ⟨hz, hi, hj', hij⟩

end Bounds

/-- The small supremum bound in Supplement `eq:moved-curvature` on every plaquette in `S`.
For equal directions the small increment vanishes. -/
theorem Bounds.norm_smallIncrement_le_of_plaqIn {N n : ℕ} [NeZero N] [NeZero n] {G : GaugeGroup N}
    {a r ρ₀ ρ₁ : ℝ} {S : Set (Site n)} {V : Config N n} {H : Form1 N n}
    {μ ν : Fin 4} {x : Site n} (hG : G.LieInput) (h : Bounds G a r ρ₀ ρ₁ S V H)
    (ha : 0 < a) (har : a ≤ r) (h₀ : ρ₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : ρ₁ ∈ Set.Icc (0 : ℝ) 1)
    (hx : PlaqIn S μ ν x) :
    r ^ 2 * ‖smallIncrement a hG V H μ ν x‖ ≤ incrementConstant N * ρ₀ * ρ₁ * (a / r) := by
  have hr := ha.trans_le har
  obtain rfl | hne := eq_or_ne μ ν
  · rw [smallIncrement_eq_zero hG (plaq_self μ x), norm_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (incrementConstant_pos N).le h₀.1) h₁.1)
      (div_pos ha hr).le
  exact h.norm_smallIncrement_le hG ha har h₀ h₁ hne hx

end MovedCurvature

open MovedCurvature

/-- Supplement `eq:moved-curvature`. The two suprema are bounded separately. For a shortest
path in `S` we use the transported gradient bound at its endpoints and the gradient bound along
each bond in the two plaquette directions. The source's path condition (`S-lem:moved-curvature`,
repaired upstream) has two cases. If both positive translates of the path lie in `S`, the square
bounds supply the latter estimate. For a union of grid cubes of side greater than `2a_n` with
faces midway between lattice layers, the source instead shifts part of the path.

The square bounds alone do not suffice for arbitrary `S`. On two parallel squares two steps
apart joined only by the midpoint, take `V = 1` and constant noncommuting Pauli matrices
on one square, zero elsewhere. The local differences vanish but the regular curvature
difference stays bounded away from zero as the spacing tends to zero. -/
theorem exists_moved_curvature_split [NeZero N] (hG : G.LieInput) :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} [NeZero n] {a r ρ₀ ρ₁ : ℝ}, 0 < a → a ≤ r →
      ρ₀ ∈ Set.Icc (0 : ℝ) 1 → ρ₁ ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (S : Set (Site n)) (V : Config N n) (H : Form1 N n),
      (∀ μ x, x ∈ S → x + unit n μ ∈ S → V μ x ∈ G.carrier) →
      (∀ μ x, x ∈ S → x + unit n μ ∈ S → H μ x ∈ G.lie ∧ r * ‖H μ x‖ ≤ ρ₁) →
      (∀ μ ν x, PlaqIn S μ ν x → r ^ 2 * ‖gradU a V H (μ, ν) x‖ ≤ ρ₁) →
      (∀ μ ν x, μ ≠ ν → PlaqIn S μ ν x →
        hs ((plaq V μ ν x : Mat) - 1) ≤ ρ₀ * (a / r) ^ 2) →
      ∃ kr ks : Form2 N n,
        (∀ μ ν x, kr μ ν x ∈ G.lie ∧ ks μ ν x ∈ G.lie) ∧
        (∀ μ ν x, μ ≠ ν → PlaqIn S μ ν x →
          curv a hG (expMul a H V) μ ν x - curv a hG V μ ν x = kr μ ν x + ks μ ν x ∧
          r ^ 2 * ‖kr μ ν x‖ ≤ C * ρ₁ ∧
          r ^ 2 * ‖ks μ ν x‖ ≤ C * ρ₀ * ρ₁ * (a / r) ∧
          (plaq V μ ν x = 1 → ks μ ν x = 0) ∧
          hs ((plaq (expMul a H V) μ ν x : Mat) - 1) ≤ C * (ρ₀ + ρ₁) * (a / r) ^ 2) ∧
        ∀ μ ν x y, PlaqIn S μ ν x → PlaqIn S μ ν y →
          ∀ γ : List (Bond n), IsShortest x y γ →
          (∀ b ∈ γ, b.site ∈ S ∧ b.plus ∈ S) →
          (∀ b ∈ γ, ∀ i ∈ ({μ, ν} : Set (Fin 4)),
            r ^ 2 * ‖gradU a V H (b.dir, i) b.posCoord.2‖ ≤ ρ₁) →
          ∀ β : ℝ, β ≤ 1 → a * Blocks.d1 x y ≤ r →
          (∀ i ∈ ({(μ, ν), (ν, μ)} : Set (Fin 4 × Fin 4)),
            r ^ 2 * ‖Ad (V.hol γ) (gradU a V H i y) - gradU a V H i x‖ ≤
              ρ₁ * (a * Blocks.d1 x y / r) ^ β) →
          r ^ 2 * ‖Ad (V.hol γ) (kr μ ν y) - kr μ ν x‖ ≤
            C * ρ₁ * (a * Blocks.d1 x y / r) ^ β := by
  refine ⟨incrementConstant N, incrementConstant_pos N, ?_⟩
  intro n _ a r ρ₀ ρ₁ ha har h₀ h₁ S V H hV hH hD hP
  have h : Bounds G a r ρ₀ ρ₁ S V H := ⟨hV, hH, hD, hP⟩
  exact ⟨regularIncrement a hG V H, smallIncrement a hG V H,
    fun _ _ _ ↦ ⟨regularIncrement_mem_lie hG, smallIncrement_mem_lie hG⟩,
    fun _ _ _ hne hx ↦ ⟨h.curv_sub_eq hG ha hx, h.norm_regularIncrement_le hG ha har h₁ hx,
      h.norm_smallIncrement_le hG ha har h₀ h₁ hne hx, smallIncrement_eq_zero hG,
      h.hs_plaq_expMul_le ha har h₀ h₁ hne hx⟩,
    fun _ _ _ _ hx hy _ hγ hS hpath _ ↦
      h.norm_transport_regularIncrement_sub_le hG ha har h₁ hx hy hγ hS hpath⟩

end CoreLean.WilsonLoop
