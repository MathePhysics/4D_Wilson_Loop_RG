module

public import CoreLean.WilsonLoop.Core.MeanDivergence
public import CoreLean.WilsonLoop.Core.StraightLiftBounds
public import CoreLean.WilsonLoop.Core.CurlAverageTranspose
public import CoreLean.WilsonLoop.Lattice.ConfigHol
public import CoreLean.WilsonLoop.Core.EnlargeCount
import CoreLean.WilsonLoop.Core.CellCentreDistance
import CoreLean.WilsonLoop.Core.SquareAverageRows
import CoreLean.WilsonLoop.Core.TorusMeanDivergence

/-!
# Local products on two lattices

## Main definitions

`ProductShift` and `localFormProduct` describe the same list of terms on either lattice.
`IsUnitStencil` specifies the lift at the trivial field by its real weights.
`IsNearTranspose` bounds the perturbation of its transpose on the comparison set.

## Main statements

`straightLift_one_apply` and `isUnitStencil_straightLiftWeight` identify the unit stencil
of the torus lift. `exists_isNearTranspose_straightLiftT`, in a later file, is its
perturbation bound.
`norm_Q2step_sub_one_le` bounds the error of dropping transports.
`IsUnitStencil.exists_flow` writes the difference of the unit transpose and the square
average as a bounded divergence; `exists_localFormProduct_tensor` compares the products for
any lift with the stated bounds at and near the identity.

## Implementation notes

Work with extensions by zero for the fine data. Only the bonds of the translated
plaquette boxes need to be close to the identity in the transport estimate. The domain
of comparison is the set of bonds where the coarse product is defined.
The submodule can be either the complexified algebra over the reals or its real form.

## References

Supplement `lem:two-lattice-products`, `eq:local-form-product`, `eq:two-form-average`,
`lem:form-lift` and `eq:tensor-form`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open MultiscaleAverages LatticePaths BlockPaths RegularAverages Blocks

variable {N h m k j : ℕ} {ι : Type*} [Fintype ι]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Coarse" => nn h m k (j + 1)
local notation "Fine" => nn h m k j
local notation "Ln" => (2 * h + 1 : ℕ)
local notation "Lr" => ((2 * h + 1 : ℕ) : ℝ)
local notation "Lc" => ((2 * h + 1 : ℕ) : ℂ)

/-- One triple of Supplement `eq:local-form-product`, with the offset measured
in units of the lattice on which it is evaluated. -/
structure ProductShift where
  μ : Fin 4
  ν : Fin 4
  κ : Fin 4
  ne : ν ≠ κ
  d : Fin 4 → ℤ
  bound : ∀ i, |d i| ≤ 1

/-- Supplement `eq:local-form-product`. A finite family allows repeated triples. -/
def localFormProduct {n : ℕ} (s : ι → ProductShift) (c : ι → Site n → Mat →ₗ[ℝ] Mat)
    (R : Form2 N n) : Form1 N n := fun μ x ↦
  ∑ i with (s i).μ = μ, c i x (R (s i).ν (s i).κ (ofs x (s i).d))

/-- Unit-field weights of a direction-preserving lift (Supplement
`lem:two-lattice-products`, `eq:lift-defect`). Distances are in fine lattice units. -/
structure IsUnitStencil (w : Fin 4 → Site Fine → Site Coarse → ℝ) : Prop where
  mass (μ b) : ∑ y, w μ b y = 1
  variation (μ b) : ∑ y, |w μ b y| ≤ 2 * Lr
  range (μ b y) : w μ b y ≠ 0 → dinf b (up h m k j y) ≤ 3 * Ln

private theorem dinf_up_blockIndex_sub_le (hj : j < k) (μ : Fin 4) (b : Site Fine)
    {t : ℕ} (ht : t < Ln) :
    dinf b (up h m k j (blockIndex hj (b - t • unit _ μ))) ≤ 4 * h + 1 := by
  refine RelativeAverage.dinf_le_of_inBoxB (mem_box_blockIndex_sub hj μ b ht) (.inl ?_)
  simpa only [ofs_zero] using AxialReference.bm_ofs
    (y := up h m k j (blockIndex hj (b - t • unit _ μ)))
    (four_mul_add_two_le_nn h m k j hj) (v := 0) (fun _ ↦ by simp)

/-- The lift which repeats values on each block is a unit stencil
(Supplement `lem:two-lattice-products`). -/
theorem isUnitStencil_blockIndex (hj : j < k) :
    IsUnitStencil (h := h) (m := m) (fun _ b y ↦ if blockIndex hj b = y then 1 else 0) := by
  constructor
  · intros
    simp
  · intros
    simp only [apply_ite abs, abs_one, abs_zero, sum_ite_eq, mem_univ, ↓reduceIte]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) h]
  · intro μ b y hy
    obtain rfl : blockIndex hj b = y := by by_contra hn; simp [hn] at hy
    have hd := dinf_up_blockIndex_sub_le hj μ b (t := 0) (by omega)
    simp only [zero_smul, sub_zero] at hd
    exact hd.trans (by omega)

/-- One component of the unit transpose, including the volume ratio
(Supplement `lem:two-lattice-products`). -/
def unitTranspose (w : Fin 4 → Site Fine → Site Coarse → ℝ) (μ : Fin 4) (f : Site Fine → Mat)
    (y : Site Coarse) : Mat := (Lr ^ 4)⁻¹ • ∑ b, w μ b y • f b

@[simp]
theorem unitTranspose_apply (w : Fin 4 → Site Fine → Site Coarse → ℝ) (μ : Fin 4)
    (f : Site Fine → Mat) (y : Site Coarse) :
    unitTranspose w μ f y = (Lr ^ 4)⁻¹ • ∑ b, w μ b y • f b := rfl

/-- Transpose estimate in Supplement `lem:two-lattice-products` on the bonds of `S`.
The data are extended to the whole fine lattice before taking the supremum. -/
def IsNearTranspose (w : Fin 4 → Site Fine → Site Coarse → ℝ)
    (T : Form1 N Fine → Form1 N Coarse) (V : Submodule ℝ Mat)
    (S : Fin 4 → Set (Site Coarse)) (K r : ℝ) : Prop :=
  ∀ μ y, y ∈ S μ → ∀ (g : Form1 N Fine) (M : ℝ), 0 ≤ M →
    (∀ ν b, g ν b ∈ V) → (∀ ν b, ‖g ν b‖ ≤ M) →
    T g μ y ∈ V ∧ ‖T g μ y - unitTranspose w μ (g μ) y‖ ≤ K * r * M

open scoped Classical in
/-- Weights of the torus lift at the identity (Supplement `lem:form-lift`(iv),
`eq:lift-defect`). The formula represents the lift for `4 * h + 4 ≤ Fine`.
Only crossing bonds receive the second-difference correction. -/
def straightLiftWeight (hj : j < k) (μ : Fin 4) (b : Site Fine) (y : Site Coarse) : ℝ :=
  let δ (z : Site Coarse) : ℝ := if z = y then 1 else 0
  let c := blockIndex hj b
  Lr⁻¹ * (∑ t ∈ range Ln, δ (blockIndex hj (b - t • unit _ μ))) -
    (if CrossesBlock hj μ b then Lr * ((Lr ^ 2 - 1) / (6 * Lr ^ 2)) else 0) *
      ((δ (c + unit _ μ) - δ c) + (δ (c - unit _ μ) - δ c))

/-- The weights of Supplement `lem:two-lattice-products` represent the straight lift
of `lem:form-lift`(iv) on every coarse form. -/
theorem straightLift_one_apply (hj : j < k) (hn : 4 * h + 4 ≤ Fine)
    (X : Form1 N Coarse) (μ : Fin 4) (b : Site Fine) :
    straightLift 1 hj ⊤ X μ b = ∑ y, straightLiftWeight hj μ b y • X μ y := by
  simp only [straightLiftWeight, sub_smul, mul_smul, add_smul, sum_smul, ite_smul,
    zero_smul, one_smul, sum_sub_distrib, ← smul_sum]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte]
  rw [straightLift_apply, Form1.restrictOn_top]
  simp only [one_apply_eq_self]
  congr 1
  · rw [straightStepT_one, QstepT_one_apply hj, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      Complex.coe_smul]
  have hcross (B : Form1 N Coarse) (hb : CrossesBlock hj μ b) :
      straightStepT 1 B μ b = B μ (blockIndex hj b) := by
    have hL : Lc ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [straightStepT_one, QstepT_one_apply hj,
      sum_congr rfl fun t ht ↦ congrArg (B μ)
        (blockIndex_sub_of_crossing hj hn hb (mem_range.mp ht))]
    rw [sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hL]
  by_cases hb : CrossesBlock hj μ b
  · rw [Form1.cutOff_apply_of_mem hb, hcross _ hb]
    simp only [Pi.sub_apply, Qstep_straightStepT_one_apply hj, add_sub_cancel_left,
      faceInv_one μ _ hj hn, hb, ↓reduceIte]
    simp only [← smul_sum, sum_add_distrib, sum_sub_distrib, sum_ite_eq, mem_univ, ↓reduceIte]
    rw [← Complex.coe_smul Lr, ← Complex.coe_smul ((Lr ^ 2 - 1) / (6 * Lr ^ 2))]
    push_cast
    rfl
  · simp [Form1.cutOff_apply_of_notMem hb, hb]

private theorem dinf_le_of_straightLiftWeight_ne_zero (hj : j < k) (μ : Fin 4)
    (b : Site Fine) (y : Site Coarse) (hy : straightLiftWeight hj μ b y ≠ 0) :
    dinf b (up h m k j y) ≤ 3 * Ln := by
  have step (z : Site Coarse) : dinf (up h m k j z) (up h m k j (z + unit _ μ)) ≤ Ln := by
    rw [dinf_comm, ← cPlus_up hj, RelativeAverage.cPlus]
    refine dinf_le_iff.mpr fun ν ↦ ?_
    rw [ofs, Pi.add_apply, add_sub_cancel_left]
    exact (cd_intCast_le _).trans (by simp only [Pi.single_apply]; split <;> omega)
  by_contra hfar
  have ne (t : ℕ) (ht : t ∈ range Ln) : blockIndex hj (b - t • unit _ μ) ≠ y := by
    rintro rfl
    exact hfar ((dinf_up_blockIndex_sub_le hj μ b (mem_range.mp ht)).trans (by omega))
  have h0 := dinf_up_blockIndex_sub_le hj μ b (t := 0) (by omega)
  simp only [zero_smul, sub_zero] at h0
  have hn (he : dinf (up h m k j (blockIndex hj b)) (up h m k j y) ≤ Ln) :=
    hfar ((dinf_triangle _ _ _).trans ((add_le_add h0 he).trans (by omega)))
  have hp : blockIndex hj b + unit _ μ ≠ y := fun e ↦ hn (e ▸ step _)
  have hm : blockIndex hj b - unit _ μ ≠ y := by
    rintro rfl
    apply hn
    rw [dinf_comm]
    have e := step (blockIndex hj b - unit _ μ)
    rwa [sub_add_cancel] at e
  have hc : blockIndex hj b ≠ y := fun e ↦ hn (by rw [e, dinf_self]; omega)
  apply hy
  simp only [straightLiftWeight, hp, hm, hc, ↓reduceIte, sub_self, add_zero, mul_zero,
    sub_zero]
  rw [sum_eq_zero (fun t ht ↦ ite_eq_right (ne t ht)), mul_zero]

variable (h m) in
/-- Mass, total variation and range of the lift in Supplement `lem:two-lattice-products`. -/
theorem isUnitStencil_straightLiftWeight (hj : j < k) :
    IsUnitStencil (h := h) (m := m) (straightLiftWeight hj) := by
  classical
  have hL : 1 ≤ Lr := RetainedUnit.Lr_ge_one h
  have hpos : 0 < Lr := by positivity
  have mass (μ : Fin 4) (b : Site Fine) :
      ∑ y : Site Coarse, Lr⁻¹ * (∑ t ∈ range Ln,
        if blockIndex hj (b - t • unit _ μ) = y then (1 : ℝ) else 0) = 1 := by
    rw [← mul_sum, sum_comm]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_range, nsmul_eq_mul,
      mul_one, inv_mul_cancel₀ hpos.ne']
  constructor
  · intro μ b
    simp only [straightLiftWeight, sum_sub_distrib]
    rw [mass]
    simp only [← mul_sum, sum_add_distrib, sum_sub_distrib,
      sum_ite_eq, mem_univ, ↓reduceIte, sub_self, add_zero, mul_zero, sub_zero]
  · intro μ b
    let q := if CrossesBlock hj μ b then Lr * ((Lr ^ 2 - 1) / (6 * Lr ^ 2)) else 0
    have hq : |q| ≤ Lr / 6 := by
      unfold q
      split
      · have hsq : 0 ≤ Lr ^ 2 - 1 := by nlinarith
        rw [abs_of_nonneg (by positivity)]
        field_simp
        linarith
      · rw [abs_zero]
        positivity
    let δ (x y : Site Coarse) : ℝ := if x = y then 1 else 0
    have hd (x : Site Coarse) : ∑ y, |δ x y| = 1 := by simp [δ, apply_ite abs]
    let c := blockIndex hj b
    unfold straightLiftWeight
    refine (sum_le_sum fun y _ ↦ abs_sub _ _).trans ?_
    rw [sum_add_distrib]
    have hab (y : Site Coarse) : |Lr⁻¹ * (∑ t ∈ range Ln,
        if blockIndex hj (b - t • unit _ μ) = y then (1 : ℝ) else 0)| = _ :=
      abs_of_nonneg (by positivity)
    simp only [hab, mass]
    simp only [abs_mul, ← mul_sum]
    have hδ : ∑ y, |(δ (c + unit _ μ) y - δ c y) + (δ (c - unit _ μ) y - δ c y)| ≤ 4 := by
      refine (sum_le_sum fun y _ ↦ (abs_add_le _ _).trans
        (add_le_add (abs_sub _ _) (abs_sub _ _))).trans ?_
      simp only [sum_add_distrib, hd]
      norm_num
    exact (add_le_add le_rfl (mul_le_mul hq hδ (by positivity) (by positivity))).trans
      (by linarith)
  · exact dinf_le_of_straightLiftWeight_ne_zero hj

variable {C D η r ε : ℝ} {V : Submodule ℝ (Matrix (Fin N) (Fin N) ℂ)}
  {w : Fin 4 → Site (nn h m k j) → Site (nn h m k (j + 1)) → ℝ}

/-- A `2`-form average is compared term by term with the image of another one
(Supplement `eq:two-form-average`). -/
theorem norm_Q2step_sub_map_le (U U' : Config N Fine) (F F' : Form2 N Fine)
    (f : Mat →ₗ[ℝ] Mat) (μ ν : Fin 4) (y : Site Coarse) (hD : 0 ≤ D)
    (hd : ∀ x : Pts h, ∀ a < Ln, ∀ b < Ln, ∀ z,
      z = ofs (up h m k j y) (offP h x) + a • unit Fine μ + b • unit Fine ν →
      ‖Ad (uG U (up h m k j y) h z) (F μ ν z) -
        f (Ad (uG U' (up h m k j y) h z) (F' μ ν z))‖ ≤ D) :
    ‖Q2step h m k j U F μ ν y - f (Q2step h m k j U' F' μ ν y)‖ ≤ D := by
  simp only [Q2step_apply, meanTransport, ← Nat.cast_pow, map_inv_natCast_smul f ℂ ℂ,
    map_sum, ← smul_sub, ← sum_sub_distrib]
  rw [norm_smul, norm_inv, Complex.norm_natCast, Nat.cast_pow,
    inv_mul_le_iff₀ (by positivity)]
  exact norm_card_inv_smul_sum_le hD fun x a ha b hb ↦ hd x a ha b hb _ rfl

/-- The axial paths of `Q2step` have at most `4L` bonds and stay in the plaquette box
(Supplement `eq:two-form-average`). -/
theorem square_path_bounds (hj : j < k) (y : Site Fine) {μ ν : Fin 4}
    (hne : μ ≠ ν) (x : Pts h) {a b : ℕ} (ha : a < Ln) (hb : b < Ln) :
    (stair y (AxialReference.rep y h
      (ofs y (offP h x) + a • unit Fine μ + b • unit Fine ν)) [0, 1, 2, 3] 0).length ≤ 4 * Ln ∧
    ∀ t ∈ stair y (AxialReference.rep y h
      (ofs y (offP h x) + a • unit Fine μ + b • unit Fine ν)) [0, 1, 2, 3] 0,
      t.site ∈ boxR y (loD h) (hiD h μ ν) ∧ t.plus ∈ boxR y (loD h) (hiD h μ ν) := by
  let v := offP h x + Pi.single μ (a : ℤ) + Pi.single ν (b : ℤ)
  have hbox : LatticePaths.InBox (loD h) (hiD h μ ν) v := by
    simpa [v] using sq_inD rfl hne (offP_inM h x) ha hb
      (a := 0) (b := 0) le_rfl zero_le_one le_rfl zero_le_one
  have hn := four_mul_add_two_le_nn h m k j hj
  have hv (i : Fin 4) : -(h : ℤ) ≤ v i ∧ v i ≤ (Fine : ℤ) - 1 - h := by
    have := inD_range hbox i
    omega
  rw [← ofs_sq, AxialReference.rep_ofs y h hv, length_stair]
  constructor
  · have hs := sum_abs_le hbox
    rw [Fin.sum_univ_four] at hs
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  intro t ht
  obtain ⟨p, q, hp, hq, hs, he⟩ := mem_stair y v _ 0 (by decide) t ht
  have inside (w) (hw : Partial 0 v [0, 1, 2, 3] w) :
      LatticePaths.InBox (loD h) (hiD h μ ν) w := by
    intro i
    have hb := (hw i).2 (by fin_cases i <;> simp)
    have hi := hbox i
    simp only [loD, hiD, Pi.zero_apply, sub_zero, LatticePaths.Btw] at hb hi ⊢
    split_ifs at * <;> omega
  exact ⟨⟨p, inside p hp, hs⟩, q, inside q hq, he⟩

/-- The axial paths of `Q2step` have at most `4L` bonds (Supplement `eq:two-form-average`). -/
theorem length_square_path_le (hj : j < k) (y : Site Fine) {μ ν : Fin 4}
    (hne : μ ≠ ν) (x : Pts h) {a b : ℕ} (ha : a < Ln) (hb : b < Ln) :
    (stair y (AxialReference.rep y h
      (ofs y (offP h x) + a • unit Fine μ + b • unit Fine ν)) [0, 1, 2, 3] 0).length ≤ 4 * Ln :=
  (square_path_bounds hj y hne x ha hb).1

/-- Removing the transports costs at most `8r` times the size of the curvature,
where `r = α_f a₀/a_m` (Supplement `lem:two-lattice-products`, `eq:two-form-average`).
The axial paths of `Q2step` stay in the plaquette box and have length at most `4L`. -/
theorem norm_Q2step_sub_one_le (hj : j < k) {U : Config N Fine} (hu : U.IsGaugeField)
    (hr : 0 ≤ r) (F : Form2 N Fine) {μ ν : Fin 4} (hne : μ ≠ ν) (y : Site Coarse)
    (hU : ∀ ρ z, (ρ, z) ∈ Form1.bondsIn
      (fun w ↦ w ∈ boxR (up h m k j y) (loD h) (hiD h μ ν)) →
      ‖(U ρ z : Mat) - 1‖ ≤ r / Lr)
    (hD : 0 ≤ D) (hf : ∀ z, ‖F μ ν z‖ ≤ D) :
    ‖Q2step h m k j U F μ ν y - Q2step h m k j 1 F μ ν y‖ ≤ 8 * r * D := by
  refine norm_Q2step_sub_map_le U 1 F F LinearMap.id μ ν y (by positivity) ?_
  rintro x a ha b hb _ rfl
  let z := ofs (up h m k j y) (offP h x) + a • unit Fine μ + b • unit Fine ν
  let γ := stair (up h m k j y) (AxialReference.rep (up h m k j y) h z) [0, 1, 2, 3] 0
  obtain ⟨hlen, hbox⟩ := square_path_bounds hj (up h m k j y) hne x ha hb
  have len : (4 * Lr)⁻¹ * ((γ.map U.val).length : ℝ) ≤ 1 := by
    rw [List.length_map, inv_mul_le_iff₀ (by positivity), mul_one]
    exact_mod_cast hlen
  have luv : ∀ W ∈ γ.map U.val, IsU W ∧ ‖(W : Mat) - 1‖ ≤ 4 * r * (4 * Lr)⁻¹ := by
    intro W hw
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
    refine ⟨val_isU hu t, ?_⟩
    rw [show 4 * r * (4 * Lr)⁻¹ = r / Lr by field_simp]
    refine Config.norm_val_sub_one_le (S := fun w ↦ w ∈ boxR (up h m k j y) (loD h) (hiD h μ ν))
      (fun ρ z hz hz' ↦ ?_) (hbox t ht)
    rw [norm_inv_sub_one' (hu ρ z)]
    exact ⟨hU ρ z ⟨hz, hz'⟩, hU ρ z ⟨hz, hz'⟩⟩
  have ht := TensorDivergence.norm_Ad_list_prod_sub_le luv (by positivity)
    (by positivity) (le_refl 1) len (F μ ν z) (F μ ν z)
  simp only [sub_self, norm_zero, zero_add, Real.rpow_one] at ht
  simp only [LinearMap.id_apply, uG, Config.hol_one, Ad_one]
  refine ht.trans ((mul_le_of_le_one_right (by positivity) len).trans ?_)
  rw [show (2 : ℝ) * (4 * r) = 8 * r by ring]
  exact mul_le_mul_of_nonneg_left (hf z) (by positivity)

/-- A fine site lies within `h` of the centre of its block. -/
theorem dinf_up_blockIndex_le (hj : j < k) (z : Site Fine) :
    dinf z (up h m k j (blockIndex hj z)) ≤ h := by
  obtain ⟨x, hx⟩ := exists_eq_ofs_blockIndex hj z
  generalize blockIndex hj z = o at hx ⊢
  refine dinf_le_iff.2 fun i ↦ ?_
  rw [hx, ofs, Pi.add_apply, add_sub_cancel_left]
  exact (cd_intCast_le _).trans (by have := offP_inM h x i; omega)

/-- The centres of the blocks are `L` times as far apart as the coarse sites. -/
theorem dinf_up_up (hj : j < k) (y y' : Site Coarse) :
    dinf (up h m k j y) (up h m k j y') = Ln * dinf y y' :=
  dinf_blockCtr (nn_succ h m k j hj).symm y y'

/-- A coarse site within `4L` fine units of a fine site lies within five coarse spacings of
its block (Supplement `lem:two-lattice-products`, the differences). -/
private theorem dinf_blockIndex_le_five (hj : j < k) {z : Site Fine} {y : Site Coarse}
    (hy : dinf z (up h m k j y) ≤ 4 * Ln) : dinf y (blockIndex hj z) ≤ 5 := by
  have e := dinf_triangle (up h m k j y) z (up h m k j (blockIndex hj z))
  rw [dinf_comm _ z, dinf_up_up hj] at e
  have := dinf_up_blockIndex_le hj z
  have : Ln * dinf y (blockIndex hj z) ≤ Ln * 5 := by omega
  exact Nat.le_of_mul_le_mul_left this (by omega)

/-- A coarse site within five coarse spacings of the block of a fine site lies within `6L`
fine units of it. -/
private theorem dinf_up_le_of_dinf_blockIndex_le (hj : j < k) {z : Site Fine}
    {y : Site Coarse} (hy : dinf y (blockIndex hj z) ≤ 5) : dinf z (up h m k j y) ≤ 6 * Ln := by
  have e := dinf_triangle z (up h m k j (blockIndex hj z)) (up h m k j y)
  rw [dinf_up_up hj, dinf_comm (blockIndex hj z)] at e
  have := dinf_up_blockIndex_le hj z
  have := Nat.mul_le_mul_left Ln hy
  omega

/-- The scalar flow from the two equal-mass rows (Supplement `lem:two-lattice-products`,
the two means and the differences). For each fine corner `z`, the row of the lift read at
the bond `z - d` and the row of the square average (`exists_Q2step_one_rows`) both have mass
one and lie within five coarse spacings of the block of `z`, so they differ by the divergence
of a flow of `exists_torus_divergence_of_sum_eq`, bounded by the total variation `2L + 1`.
Only fine corners within six coarse spacings of the edge can contribute. -/
theorem IsUnitStencil.exists_flow (hw : IsUnitStencil w) (hj : j < k) (s : ProductShift) :
    ∃ a : Site Fine → Fin 4 → Site Coarse → ℝ,
      (∀ z ρ y, |a z ρ y| ≤ 2 * Lr + 1) ∧
      (∀ z ρ y, a z ρ y ≠ 0 → dinf z (up h m k j y) ≤ 6 * Ln) ∧
      ∀ (N : ℕ) (X : Site Fine → Matrix (Fin N) (Fin N) ℂ) y,
        unitTranspose w s.μ (fun b ↦ X (ofs b s.d)) y -
            Q2step h m k j 1 (fun _ _ ↦ X) s.ν s.κ (ofs y s.d) =
          (Lr ^ 4)⁻¹ • ∑ ρ, ∑ z, (a z ρ (y - unit Coarse ρ) - a z ρ y) • X z := by
  obtain ⟨q, hq0, hq1, hqr, hqX⟩ := exists_Q2step_one_rows h m k j hj s.ν s.κ s.d s.bound
  -- the lift at the fine bond `z - d` reads coarse sites within `3L + 1` of `z`
  have hp {z : Site Fine} {y : Site Coarse} (hy : w s.μ (ofs z (-s.d)) y ≠ 0) :
      dinf z (up h m k j y) ≤ 4 * Ln := by
    have e := dinf_triangle z (ofs z (-s.d)) (up h m k j y)
    have hz : dinf z (ofs z (-s.d)) ≤ 1 := by
      refine dinf_le_iff.2 fun i ↦ ?_
      rw [cd_sub_comm, ofs, Pi.add_apply, add_sub_cancel_left]
      refine (cd_intCast_le _).trans ?_
      have := abs_le.1 (s.bound i)
      simp only [Pi.neg_apply]
      omega
    have := hw.range s.μ _ y hy
    omega
  have row (z : Site Fine) : ∃ a : Fin 4 → Site Coarse → ℝ,
      (∀ ρ y, |a ρ y| ≤ 2 * Lr + 1) ∧ (∀ ρ y, a ρ y ≠ 0 → dinf z (up h m k j y) ≤ 6 * Ln) ∧
      ∀ y, w s.μ (ofs z (-s.d)) y - q z y = ∑ ρ, (a ρ (y - unit Coarse ρ) - a ρ y) := by
    obtain ⟨a, hab, has, hdiv⟩ := exists_torus_divergence_of_sum_eq (blockIndex hj z) 5
      (w s.μ (ofs z (-s.d))) (q z)
      (fun y hy ↦ dinf_blockIndex_le_five hj (hy.elim hp (hqr z y)))
      (by rw [hw.mass, hq1])
    refine ⟨a, fun ρ y ↦ (hab ρ y).trans ?_,
      fun ρ y hy ↦ dinf_up_le_of_dinf_blockIndex_le hj (has ρ y hy), hdiv⟩
    rw [sum_congr rfl fun y _ ↦ abs_of_nonneg (hq0 z y), hq1]
    linarith [hw.variation s.μ (ofs z (-s.d))]
  choose a ha hn he using row
  refine ⟨a, ha, hn, fun N X y ↦ ?_⟩
  -- reindex the lift by the fine corners `z = b + d`
  have hre : ∑ b, w s.μ b y • X (ofs b s.d) = ∑ z, w s.μ (ofs z (-s.d)) y • X z :=
    Fintype.sum_equiv (Equiv.addRight fun σ ↦ (s.d σ : ZMod Fine)) _ _ fun b ↦ by
      change _ = w s.μ (ofs (ofs b s.d) (-s.d)) y • X (ofs b s.d)
      rw [LatticePaths.ofs_ofs, add_neg_cancel, LatticePaths.ofs_zero]
  rw [unitTranspose_apply, hqX, hre, ← smul_sub, ← sum_sub_distrib]
  simp only [← sub_smul, he, sum_smul]
  rw [sum_comm]

/-- The two means for a single plane after freezing the coefficient at the fine bond
(Supplement `lem:two-lattice-products`). The tensor constant is `(13L)⁴(2L+1)/L⁴`. -/
theorem IsUnitStencil.exists_tensor (hw : IsUnitStencil w) (hj : j < k) (s : ProductShift)
    (hε : 0 < ε) (X : Site Fine → Mat) (hD : 0 ≤ D) (hx : ∀ z, X z ∈ V ∧ ‖X z‖ ≤ D) :
    ∃ Y : Fin 4 → Site Coarse → Mat,
      (∀ ρ z, Y ρ z ∈ V ∧ ‖Y ρ z‖ ≤ 13 ^ 4 * (2 * Lr + 1) * D * ε) ∧
      ∀ y, unitTranspose w s.μ (fun b ↦ X (ofs b s.d)) y -
          Q2step h m k j 1 (fun _ _ ↦ X) s.ν s.κ (ofs y s.d) =
        ∑ ρ, Dbw ε 1 ρ (Y ρ) y := by
  obtain ⟨a, ha, hn, he⟩ := hw.exists_flow hj s
  refine ⟨fun ρ y ↦ ε • (Lr ^ 4)⁻¹ • ∑ z, a z ρ y • X z, ?_, ?_⟩
  · intro ρ y
    refine ⟨V.smul_mem _ (V.smul_mem _ (V.sum_mem fun z _ ↦ V.smul_mem _ (hx z).1)), ?_⟩
    let cells := Cubes.enlargeIter (6 * Ln) {up h m k j y}
    have hcard : (#cells : ℝ) ≤ (13 * Lr) ^ 4 := by
      have hcount : #cells ≤ (13 * Ln) ^ 4 := by
        refine (Cubes.card_enlargeIter_le_two_mul_add_one _ _).trans ?_
        rw [card_singleton, mul_one]
        exact Nat.pow_le_pow_left (by omega) _
      exact_mod_cast hcount
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hε.le, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ ε * ((Lr ^ 4)⁻¹ * ((13 * Lr) ^ 4 * ((2 * Lr + 1) * D))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (norm_sum_le_of_support_subset hcard (by positivity) ?_ ?_) (by positivity)) hε.le
        · intro z _
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (ha z ρ y) (hx z).2 (norm_nonneg _) (by positivity)
        · intro z _ hz
          have hz' : a z ρ y = 0 := by
            by_contra hne
            exact hz (Cubes.mem_enlargeIter.mpr ⟨_, mem_singleton_self _,
              Cubes.near_iff'.mpr (dinf_le_iff.mp (hn z ρ y hne))⟩)
          rw [hz', zero_smul]
      _ = _ := by field_simp
  · intro y
    rw [he N X y, smul_sum]
    refine sum_congr rfl fun ρ _ ↦ ?_
    simp only [Dbw, Config.val_one, Ad_one, ← Complex.ofReal_inv, Complex.coe_smul,
      sub_smul, sum_sub_distrib, ← smul_sub, inv_smul_smul₀ hε.ne']

private theorem Q2step_one_mem (F : Form2 N Fine) (μ ν : Fin 4) (y : Site Coarse)
    (hf : ∀ z, F μ ν z ∈ V) : Q2step h m k j 1 F μ ν y ∈ V := by
  simp only [Q2step_apply, meanTransport, uG, Config.hol_one, Ad_one,
    ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.coe_smul]
  exact V.smul_mem _ (V.smul_mem _ (V.sum_mem fun _ _ ↦ V.sum_mem fun _ _ ↦
    V.sum_mem fun _ _ ↦ hf _))

private theorem norm_sum_le_card_mul {E : Type*} [NormedAddCommGroup E] {f : ι → E}
    (t : Finset ι) (hD : 0 ≤ D) (hf : ∀ i ∈ t, ‖f i‖ ≤ D) :
    ‖∑ i ∈ t, f i‖ ≤ Fintype.card ι * D := by
  exact norm_sum_le_of_support_subset (t := univ) (by simp) hD hf fun i _ hi ↦
    (hi (mem_univ i)).elim

private theorem norm_frozen_sub_le (hj : j < k) {U : Config N Fine} (hu : U.IsGaugeField)
    (hr : 0 ≤ r) (hC : 0 ≤ C) (hD : 0 ≤ D) (hη : 0 ≤ η)
    (R : Form2 N Fine) {μ ν : Fin 4} (hne : μ ≠ ν)
    (y : Site Coarse) (X : Site Fine → Mat) (c : Mat →ₗ[ℝ] Mat) (Z : Mat)
    (hU : ∀ ρ z, (ρ, z) ∈ Form1.bondsIn
      (fun w ↦ w ∈ boxR (up h m k j y) (loD h) (hiD h μ ν)) →
      ‖(U ρ z : Mat) - 1‖ ≤ r / Lr)
    (hR : ∀ z, R μ ν z ∈ V ∧ ‖R μ ν z‖ ≤ D)
    (hc : ∀ W ∈ V, ‖c W‖ ≤ C * ‖W‖)
    (hZ : Z ∈ V ∧ ‖Z - Q2step h m k j U R μ ν y‖ ≤ η * D)
    (he : ∀ z, PlaqIn (boxR (up h m k j y) (loD h) (hiD h μ ν)) μ ν z →
      ‖X z - c (R μ ν z)‖ ≤ η * C * ‖R μ ν z‖) :
    ‖Q2step h m k j 1 (fun _ _ ↦ X) μ ν y - c Z‖ ≤ (2 * η + 8 * r) * (C * D) := by
  have h₁ : ‖Q2step h m k j 1 (fun _ _ ↦ X) μ ν y - c (Q2step h m k j 1 R μ ν y)‖ ≤
      η * C * D := by
    refine norm_Q2step_sub_map_le _ _ _ _ _ _ _ _ (by positivity) ?_
    rintro x a ha b hb z rfl
    simp only [uG, Config.hol_one, Ad_one]
    exact (he _ (plaqIn_translate hne (offP_inM h x) ha hb)).trans
      (mul_le_mul_of_nonneg_left (hR _).2 (by positivity))
  have h₂ := norm_add_le_of_le hZ.2
    (norm_Q2step_sub_one_le hj hu hr R hne y hU hD fun z ↦ (hR z).2)
  rw [sub_add_sub_cancel] at h₂
  have h₃ := (hc _ (V.sub_mem hZ.1 (Q2step_one_mem R μ ν y fun z ↦ (hR z).1))).trans
    (mul_le_mul_of_nonneg_left h₂ hC)
  rw [map_sub, norm_sub_rev] at h₃
  have bound := norm_add_le_of_le h₁ h₃
  rw [sub_add_sub_cancel] at bound
  exact bound.trans_eq (by ring)

/-- Supplement `lem:two-lattice-products` in unscaled norms, for any transpose `T`
preserving the value space with unit stencil `w` and perturbation constant `K`.
Take `C = B_c/a_m`, `D = B_R/a_m²`, `ε = a₀`, `r = α_f a₀/a_m`. The comparison
of coefficients and the field bound are local to the corresponding plaquette boxes.
The bounds on the fine curvature and coefficients are for their extensions by zero.
The two bounds give the common constant `max (13⁴(2L+1)) (K+8)` for nonnegative `K`. -/
theorem exists_localFormProduct_tensor (hj : j < k) (hw : IsUnitStencil w)
    (hε : 0 < ε) (hr : 0 ≤ r) (hC : 0 ≤ C) (hD : 0 ≤ D) (hη : 0 ≤ η)
    (s : ι → ProductShift) (S : Fin 4 → Set (Site Coarse))
    (c : ι → Site Coarse → Mat →ₗ[ℝ] Mat) (d : ι → Site Fine → Mat →ₗ[ℝ] Mat)
    (F : Form2 N Coarse) (R : Form2 N Fine) {U : Config N Fine} (hu : U.IsGaugeField)
    (hU : ∀ i y, y ∈ S (s i).μ → ∀ ρ z, (ρ, z) ∈ Form1.bondsIn
      (fun w ↦ w ∈ boxR (up h m k j (ofs y (s i).d)) (loD h) (hiD h (s i).ν (s i).κ)) →
        ‖(U ρ z : Mat) - 1‖ ≤ r / Lr)
    (hR : ∀ i z, R (s i).ν (s i).κ z ∈ V ∧ ‖R (s i).ν (s i).κ z‖ ≤ D)
    (hF : ∀ i y, y ∈ S (s i).μ → F (s i).ν (s i).κ (ofs y (s i).d) ∈ V ∧
      ‖F (s i).ν (s i).κ (ofs y (s i).d) -
        Q2step h m k j U R (s i).ν (s i).κ (ofs y (s i).d)‖ ≤ η * D)
    (hc : ∀ i y, y ∈ S (s i).μ → ∀ Z ∈ V, c i y Z ∈ V ∧ ‖c i y Z‖ ≤ C * ‖Z‖)
    (hd : ∀ i b, ∀ Z ∈ V, d i b Z ∈ V ∧ ‖d i b Z‖ ≤ C * ‖Z‖)
    (he : ∀ i y, y ∈ S (s i).μ → ∀ z,
      PlaqIn (boxR (up h m k j (ofs y (s i).d)) (loD h) (hiD h (s i).ν (s i).κ))
        (s i).ν (s i).κ z → ∀ Z ∈ V, ‖d i (ofs z (-(s i).d)) Z - c i y Z‖ ≤ η * C * ‖Z‖)
    (T : Form1 N Fine → Form1 N Coarse) (K : ℝ)
    (hT : IsNearTranspose w T V S K r) :
    ∃ (Y : Form2 N Coarse) (p : Form1 N Coarse),
      (∀ ρ μ z, Y ρ μ z ∈ V ∧
        ‖Y ρ μ z‖ ≤ Fintype.card ι * (13 ^ 4 * (2 * Lr + 1) * (C * D) * ε)) ∧
      ∀ μ y, y ∈ S μ →
        T (localFormProduct s d R) μ y - localFormProduct s c F μ y =
          (∑ ρ, Dbw ε 1 ρ (Y ρ μ) y) + p μ y ∧
        p μ y ∈ V ∧ ‖p μ y‖ ≤ Fintype.card ι * (C * D) * (2 * η + (K + 8) * r) := by
  let X (i : ι) (z : Site Fine) := d i (ofs z (-(s i).d)) (R (s i).ν (s i).κ z)
  have hx (i : ι) (z : Site Fine) : X i z ∈ V ∧ ‖X i z‖ ≤ C * D := by
    obtain ⟨hv, hn⟩ := hd i (ofs z (-(s i).d)) _ (hR i z).1
    exact ⟨hv, hn.trans (mul_le_mul_of_nonneg_left (hR i z).2 hC)⟩
  choose Y hY eq using fun i ↦ hw.exists_tensor hj (s i) hε (X i) (mul_nonneg hC hD) (hx i)
  let t (μ : Fin 4) := univ.filter fun i ↦ (s i).μ = μ
  let g := localFormProduct s d R
  let q (i : ι) (y : Site Coarse) :=
    Q2step h m k j 1 (fun _ _ ↦ X i) (s i).ν (s i).κ (ofs y (s i).d)
  let Z : Form2 N Coarse := fun ρ μ y ↦ ∑ i ∈ t μ, Y i ρ y
  refine ⟨Z, fun μ y ↦ (T g μ y - unitTranspose w μ (g μ) y) +
    ((∑ i ∈ t μ, q i y) - localFormProduct s c F μ y), ?_, ?_⟩
  · intro ρ μ z
    exact ⟨V.sum_mem fun i _ ↦ (hY i ρ z).1,
      norm_sum_le_card_mul _ (by positivity) fun i _ ↦ (hY i ρ z).2⟩
  intro μ y hy
  have gs (ν : Fin 4) (b : Site Fine) : g ν b = ∑ i ∈ t ν, X i (ofs b (s i).d) := by
    simp only [g, localFormProduct, X, LatticePaths.ofs_ofs, add_neg_cancel, ofs_zero, t]
  have gv (ν b) : g ν b ∈ V := by
    rw [gs]
    exact V.sum_mem fun i _ ↦ (hx i _).1
  obtain ⟨hv, ht⟩ := hT μ y hy g (Fintype.card ι * (C * D)) (by positivity) gv
    fun ν b ↦ by
      rw [gs]
      exact norm_sum_le_card_mul _ (by positivity) fun i _ ↦ (hx i _).2
  have hs (i) (hi : i ∈ t μ) : (s i).μ = μ := (mem_filter.mp hi).2
  have hym (i) (hi : i ∈ t μ) : y ∈ S (s i).μ := by rwa [hs i hi]
  refine ⟨?_, ?_, ?_⟩
  · have delta : unitTranspose w μ (g μ) y - (∑ i ∈ t μ, q i y) =
        ∑ ρ, Dbw ε 1 ρ (Z ρ μ) y := by
      have hsum := sum_congr (s₁ := t μ) rfl fun i _ ↦ eq i y
      simp only [unitTranspose_apply, sum_sub_distrib] at hsum
      rw [sum_comm (s := t μ) (t := univ) (f := fun i ρ ↦ Dbw ε 1 ρ (Y i ρ) y)] at hsum
      simp only [unitTranspose_apply, gs, smul_sum]
      rw [sum_comm (s := univ) (t := t μ)]
      refine Eq.trans ?_ (hsum.trans ?_)
      · unfold q
        congr 1
        exact sum_congr rfl fun i hi ↦ by rw [hs i hi, smul_sum]
      · simp only [Z, Dbw, Config.val_one, Ad_one, ← sum_sub_distrib, smul_sum]
    simp only [← delta]
    rw [← add_assoc, add_comm (_ - _), sub_add_sub_cancel, sub_add_sub_cancel]
  · refine V.add_mem (V.sub_mem hv (V.smul_mem _ (V.sum_mem fun b _ ↦
      V.smul_mem _ (gv μ b)))) (V.sub_mem ?_ ?_)
    · exact V.sum_mem fun i _ ↦ Q2step_one_mem _ _ _ _ fun z ↦ (hx i z).1
    · exact V.sum_mem fun i hi ↦ (hc i y (hym i hi) _ (hF i y (hym i hi)).1).1
  · simp only [localFormProduct, t, ← sum_sub_distrib]
    refine (norm_add_le_of_le ht (norm_sum_le_card_mul (t μ)
      (D := (2 * η + 8 * r) * (C * D)) (by positivity) ?_)).trans_eq (by ring)
    intro i hi
    have hy' := hym i hi
    exact norm_frozen_sub_le hj hu hr hC hD hη R (s i).ne _ (X i) (c i y) _ (hU i y hy')
      (hR i) (fun W hW ↦ (hc i y hy' W hW).2) (hF i y hy') fun z hz ↦
        he i y hy' z hz _ (hR i z).1

end CoreLean.WilsonLoop
