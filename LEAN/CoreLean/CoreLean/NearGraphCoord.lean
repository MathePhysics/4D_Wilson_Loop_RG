module

public import CoreLean.CubeGaugeDef
public import CoreLean.RetainedNearSetting
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # The points of the graph of the near function

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`: "in the units of `a_j`, with `R ≔ Ma_n/a_j`, … the cube
`Q ≔ □^{∼3}` and its concentric cubes `Q₁ = □^{∼2}` and `Q₂ = □`, the graph of the bonds of the layers of `𝐁_j(□₀)`"; with
the choice of the points of the vertices of FINDINGS F589.

The origin is the site `y₀ = y_□ − ½a_j(1, 1, 1, 1)` of `T^{(j)}` (`nOrigin`), the centre of `□` has the coordinates
`q = (½, ½, ½, ½)` (`nq`), and a point `w` of the torus has the coordinates `rep(w − y₀)/a_j` (`ncoord`), with the
representative in `[−ℓ_𝕋/2, ℓ_𝕋/2)`. The point of `w` (`npt`) is its coordinates if `|w − y_□| ⩽ 7Ra_j`, and the point
`p_∞ = q + 8Re₀` otherwise (`npinf`). Every point of the torus is `y₀` plus `a_j` times its coordinates (`coe_ncoord`); for
`|w − y_□| ⩽ 7Ra_j` the coordinates are the distances from `y_□` (`abs_ncoord`); the coordinates of a site of `T^{(j)}` are
integers (`ncoord_int`); and those of `y₀ + a_jy` are `y` for `|y_ν| < ℓ_𝕋/(2a_j)` (`ncoord_shift`).
* `rep_eq_self`, `ngR`, `stepSide_eq_ngR`, `nOrigin`, `nq`, `ncoord`, `npinf`, `npt`, `coe_ncoord`, `abs_ncoord`,
  `ncoord_int`, `shiftPt`, `ncoord_shift`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom StepCubes RetainedNear

/-- A number in `[−p/2, p/2)` is its own representative. -/
lemma rep_eq_self {p : ℝ} [Fact (0 < p)] {x : ℝ} (h1 : -(p / 2) ≤ x) (h2 : x < p / 2) :
    StepCubes.rep p (x : AddCircle p) = x := by
  obtain ⟨m, hm⟩ := rep_coe p x
  have hr := rep_mem p (x : AddCircle p)
  rw [hm] at hr
  have hp : 0 < p := Fact.out
  have hm1 : (m : ℝ) * p < p := by linarith [hr.1]
  have hm2 : -p < (m : ℝ) * p := by linarith [hr.2]
  have h1' : (m : ℝ) < 1 := by nlinarith
  have h2' : -1 < (m : ℝ) := by nlinarith
  have : m = 0 := by
    have a : m < 1 := by exact_mod_cast h1'
    have b : -1 < m := by exact_mod_cast h2'
    omega
  rw [hm, this]; simp

variable (S : SeqDom)

/-- `R = Ma_n/a_j = L^{m_M + n − j}`. -/
def ngR (n j : ℕ) : ℝ := (S.L : ℝ) ^ (S.mM + (n - j))

lemma ngR_ge_one (n j : ℕ) : 1 ≤ ngR S n j := one_le_pow₀ (by exact_mod_cast S.Lpos)

lemma stepSide_eq_ngR {n j : ℕ} (hjn : j ≤ n) : stepSide S n = ngR S n j * sp S.L S.k j := by
  unfold stepSide ngR sp
  rw [show S.mM + (n - j) = S.mM + (n - j) from rfl, pow_add]
  have : (S.L : ℝ) ^ n = (S.L : ℝ) ^ (n - j) * (S.L : ℝ) ^ j := by rw [← pow_add, Nat.sub_add_cancel hjn]
  rw [this]; ring

/-- The origin `y₀ = y_□ − ½a_j(1, 1, 1, 1)`. -/
def nOrigin (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) : Tor (ellT S.L S.mT) :=
  fun ν => cornerPt S n k ν - ((sp S.L S.k j / 2 : ℝ) : AddCircle (ellT S.L S.mT))

/-- The centre `q = (½, ½, ½, ½)`. -/
def nq : P := WithLp.toLp 2 (fun _ => (1 / 2 : ℝ))

@[simp] lemma nq_apply (i : Fin 4) : nq i = 1 / 2 := rfl

/-- The coordinates `rep(w − y₀)/a_j`. -/
def ncoord (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) (w : Tor (ellT S.L S.mT)) : Fin 4 → ℝ :=
  fun ν => StepCubes.rep (ellT S.L S.mT) (w ν - nOrigin S n k j ν) / sp S.L S.k j

/-- The far point `p_∞ = q + 8Re₀`. -/
def npinf (n j : ℕ) : P := WithLp.toLp 2 (fun ν => if ν = 0 then 1 / 2 + 8 * ngR S n j else 1 / 2)

/-- The point of `w`. -/
def npt (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) (w : Tor (ellT S.L S.mT)) : P := by
  classical
  exact if ‖w - cornerPt S n k‖ ≤ 7 * ngR S n j * sp S.L S.k j then WithLp.toLp 2 (ncoord S n k j w)
    else npinf S n j

variable {S}

lemma sp_pos' (j : ℕ) : 0 < sp S.L S.k j := Lattices.sp_pos (k := S.k) S.Lpos j

/-- **Every point is `y₀` plus `a_j` times its coordinates.** -/
lemma coe_ncoord (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) (w : Tor (ellT S.L S.mT)) (ν : Fin 4) :
    w ν = nOrigin S n k j ν + ((sp S.L S.k j * ncoord S n k j w ν : ℝ) : AddCircle (ellT S.L S.mT)) := by
  unfold ncoord
  rw [mul_div_cancel₀ _ (sp_pos' j).ne', coe_rep, add_sub_cancel]

/-- **Near `y_□` the coordinates are the distances from `y_□`.** -/
lemma abs_ncoord {n : ℕ} (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT)
    {w : Tor (ellT S.L S.mT)} (hw : ‖w - cornerPt S n k‖ ≤ 7 * ngR S n j * sp S.L S.k j) (ν : Fin 4) :
    |ncoord S n k j w ν - 1 / 2| * sp S.L S.k j = ‖(w - cornerPt S n k) ν‖ := by
  have ha := sp_pos' (S := S) j
  have hR := ngR_ge_one S n j
  have hℓ0 : (0 : ℝ) < ellT S.L S.mT := Fact.out
  have hℓne : ellT S.L S.mT ≠ 0 := hℓ0.ne'
  have hrm := rep_mem (ellT S.L S.mT) (w ν - nOrigin S n k j ν)
  -- the coordinate of `w − y_□` is the class of `r − a_j/2`
  have hc : (w - cornerPt S n k) ν = ((StepCubes.rep (ellT S.L S.mT) (w ν - nOrigin S n k j ν) -
      sp S.L S.k j / 2 : ℝ) : AddCircle (ellT S.L S.mT)) := by
    have h1 : w ν = nOrigin S n k j ν + (StepCubes.rep (ellT S.L S.mT) (w ν - nOrigin S n k j ν) :
        AddCircle (ellT S.L S.mT)) := by rw [coe_rep, add_sub_cancel]
    rw [Pi.sub_apply, AddCircle.coe_sub]
    conv_lhs => rw [h1]
    unfold nOrigin
    abel
  have hle : ‖(w - cornerPt S n k) ν‖ ≤ 7 * ngR S n j * sp S.L S.k j := (norm_le_pi_norm _ ν).trans hw
  -- the representative is not near `−ℓ/2`
  have hlow : -(ellT S.L S.mT / 2) ≤ StepCubes.rep (ellT S.L S.mT) (w ν - nOrigin S n k j ν) - sp S.L S.k j / 2 := by
    by_contra hcon
    push Not at hcon
    have hx : ((StepCubes.rep (ellT S.L S.mT) (w ν - nOrigin S n k j ν) - sp S.L S.k j / 2 : ℝ) :
        AddCircle (ellT S.L S.mT)) = ((StepCubes.rep (ellT S.L S.mT) (w ν - nOrigin S n k j ν) - sp S.L S.k j / 2 +
          ellT S.L S.mT : ℝ) : AddCircle (ellT S.L S.mT)) := by
      rw [AddCircle.coe_add_period]
    rw [hc, hx, (AddCircle.norm_coe_eq_abs_iff (p := ellT S.L S.mT) hℓne).2 (by
      rw [abs_of_pos hℓ0, abs_le]; constructor <;> nlinarith [hrm.1])] at hle
    rw [abs_of_nonneg (by nlinarith [hrm.1])] at hle
    nlinarith
  rw [hc, (AddCircle.norm_coe_eq_abs_iff (p := ellT S.L S.mT) hℓne).2 (by
    rw [abs_of_pos hℓ0, abs_le]; constructor <;> linarith [hrm.2]), ncoord]
  rw [show StepCubes.rep (ellT S.L S.mT) (w ν - nOrigin S n k j ν) / sp S.L S.k j - 1 / 2 =
      (StepCubes.rep (ellT S.L S.mT) (w ν - nOrigin S n k j ν) - sp S.L S.k j / 2) / sp S.L S.k j by field_simp,
    abs_div, abs_of_pos ha, div_mul_cancel₀ _ ha.ne']

/-- `ℓ_𝕋 = a_j·2L^{m_𝕋 + k − j}`. -/
lemma ell_eq_sp {j : ℕ} (hj : j ≤ S.k) :
    ellT S.L S.mT = sp S.L S.k j * ((2 * S.L ^ (S.mT + S.k - j) : ℕ) : ℝ) := by
  have hL : (S.L : ℝ) ≠ 0 := by exact_mod_cast S.Lpos.ne'
  unfold ellT sp eta
  push_cast
  rw [show S.mT + S.k - j = S.mT + (S.k - j) by omega, pow_add]
  have : (S.L : ℝ) ^ S.k = (S.L : ℝ) ^ (S.k - j) * (S.L : ℝ) ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
  rw [this]; field_simp

/-- The origin is a site of `T^{(j)}`. -/
lemma nOrigin_mem {n : ℕ} (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hjn : j ≤ n) (ν : Fin 4) :
    ∃ m : ℤ, nOrigin S n k j ν = (((m : ℝ) * sp S.L S.k j : ℝ) : AddCircle (ellT S.L S.mT)) := by
  obtain ⟨t, ht⟩ : Odd (S.L ^ (S.mM + (n - j))) := S.L_odd.pow
  refine ⟨(S.L ^ (S.mM + (n - j)) : ℕ) * ((k ν : ℕ) : ℤ) + t, ?_⟩
  unfold nOrigin cornerPt
  rw [stepSide_eq_ngR S hjn, ← AddCircle.coe_sub]
  congr 1
  unfold ngR
  have ht' : ((S.L : ℝ) ^ (S.mM + (n - j))) = 2 * (t : ℝ) + 1 := by exact_mod_cast ht
  push_cast
  rw [ht']; ring

/-- **The coordinates of a site of `T^{(j)}` are integers.** -/
lemma ncoord_int {n : ℕ} (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hjn : j ≤ n) (hj : j ≤ S.k)
    {w : Tor (ellT S.L S.mT)} (hw : w ∈ S.TL j) (ν : Fin 4) : ∃ m : ℤ, ncoord S n k j w ν = m := by
  obtain ⟨r, hr⟩ := hw ν
  obtain ⟨m₀, hm₀⟩ := nOrigin_mem k hjn ν
  have he : w ν - nOrigin S n k j ν = ((((r - m₀ : ℤ) : ℝ) * sp S.L S.k j : ℝ) : AddCircle (ellT S.L S.mT)) := by
    rw [hr, hm₀, ← AddCircle.coe_sub]; push_cast; ring_nf
  obtain ⟨t, ht⟩ := rep_coe (ellT S.L S.mT) ((((r - m₀ : ℤ) : ℝ) * sp S.L S.k j : ℝ))
  refine ⟨(r - m₀) - t * ((2 * S.L ^ (S.mT + S.k - j) : ℕ) : ℤ), ?_⟩
  unfold ncoord
  rw [he, ht, ell_eq_sp hj]
  have ha := (sp_pos' (S := S) j).ne'
  push_cast
  field_simp

/-- The point `y₀ + a_jy` of `T^{(j)}`. -/
def shiftPt (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) (y : Fin 4 → ℤ) : Tor (ellT S.L S.mT) :=
  fun ν => nOrigin S n k j ν + ((sp S.L S.k j * (y ν : ℝ) : ℝ) : AddCircle (ellT S.L S.mT))

lemma shiftPt_mem {n : ℕ} (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hjn : j ≤ n) (y : Fin 4 → ℤ) :
    shiftPt n k j y ∈ S.TL j := fun ν => by
  obtain ⟨m₀, hm₀⟩ := nOrigin_mem k hjn ν
  refine ⟨m₀ + y ν, ?_⟩
  unfold shiftPt
  rw [hm₀, ← AddCircle.coe_add]; push_cast; ring_nf

/-- **The coordinates of `y₀ + a_jy` are `y`**, for `2|y_ν|a_j < ℓ_𝕋`. -/
lemma ncoord_shift (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) {y : Fin 4 → ℤ}
    (hy : ∀ ν, 2 * |(y ν : ℝ)| * sp S.L S.k j < ellT S.L S.mT) (ν : Fin 4) :
    ncoord S n k j (shiftPt n k j y) ν = y ν := by
  have ha := sp_pos' (S := S) j
  have h := hy ν
  unfold ncoord shiftPt
  rw [add_sub_cancel_left, rep_eq_self]
  · field_simp
  · have := neg_abs_le (y ν : ℝ); nlinarith
  · have := le_abs_self (y ν : ℝ); nlinarith

/-- **The distance of `y₀ + a_jy` from `y_□`.** -/
lemma shiftPt_dist {n : ℕ} (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) {y : Fin 4 → ℤ} {r : ℝ}
    (hy : ∀ ν, |(y ν : ℝ) - 1 / 2| ≤ r) : ‖shiftPt n k j y - cornerPt S n k‖ ≤ r * sp S.L S.k j := by
  have ha := sp_pos' (S := S) j
  have hr : 0 ≤ r := (abs_nonneg _).trans (hy 0)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => ?_
  have e : (shiftPt n k j y - cornerPt S n k) ν =
      ((sp S.L S.k j * ((y ν : ℝ) - 1 / 2) : ℝ) : AddCircle (ellT S.L S.mT)) := by
    unfold shiftPt nOrigin
    rw [Pi.sub_apply]
    rw [show sp S.L S.k j * ((y ν : ℝ) - 1 / 2) = sp S.L S.k j * (y ν : ℝ) - sp S.L S.k j / 2 by ring,
      AddCircle.coe_sub]
    abel
  rw [e]
  refine (norm_coe_le _).trans ?_
  rw [abs_mul, abs_of_pos ha, mul_comm]
  exact mul_le_mul_of_nonneg_right (hy ν) ha.le

end RetainedSmallField
end CoreLean

end
