module

public import CoreLean.WilsonLoop.Core.BondPathFollowing
public import CoreLean.WilsonLoop.Core.CellGaugeDifference
public import CoreLean.WilsonLoop.Core.CellsOn
public import CoreLean.WilsonLoop.Core.FinerGeometry
public import CoreLean.WilsonLoop.Core.FinerSecondOrder
public import CoreLean.WilsonLoop.Core.L1Dist
public import CoreLean.WilsonLoop.Core.SmoothPair
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.AffineOneForm

/-!
# The configuration in the linear gauge of a cell

Core `lem:cell-smooth`, "The linear gauge". Use the centre of the cell as the
origin and translate the positive bonds along shortest paths in the cube.

## Main definitions

`cellGaugeForm` removes the value at the centre by a linear gauge transformation.

## Main statements

`IsSmoothPairRep.norm_cellGaugeForm_le` and `IsSmoothPairRep.norm_grad_cellGaugeForm_le`
control the transformed field and its gradient.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SFBox SequenceOperators

variable {n N : ℕ} [NeZero n] {R : ℕ} {o x : Site n} {ν : Fin 4}

/-- Coordinates on a site box small enough to avoid wrapping in the torus. -/
theorem linChart_siteBox (o : Site n) (hR : 2 * (4 * R + 1) < n) :
    LinChart (siteBox o R : Set (Site n)) o (crdAt o) (↑(4 * R : ℕ) : ℝ) := by
  refine linChart_crdAt hR fun x hx ↦ (d1_le_four_dinf o x).trans ?_
  rw [dinf_comm]
  exact Nat.mul_le_mul_left _ (mem_siteBox.mp hx)

/-- Translate the positive bond of direction `ν` at the centre to any parallel bond
inside the box in `d₁(o,x)` steps. All initial sites stay within this distance of `o`. -/
theorem bondPathIn_siteBox (hR : 2 * (4 * R + 1) < n)
    (hx : (ν, x) ∈ bondsIn (siteBox o R)) :
    BondPathIn (fun y ↦ (ν, y) ∈ bondsIn (siteBox o R) ∧ d1 o y ≤ d1 o x)
      (d1 o x) o x := by
  obtain ⟨p, hp⟩ := castS_surjective o
  let q := p + crdAt o x
  have hq : castS q = x := by
    funext i
    change ((p i + crdAt o x i : ℤ) : ZMod n) = _
    rw [Int.cast_add, show (p i : ZMod n) = o i from congrFun hp i]
    simp [crdAt]
  have hd : ∑ i, (p i - q i).natAbs = d1 o x := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [cd_sub_comm]
    simp [q, crdAt, cd]
  have hc := linChart_siteBox o hR
  obtain ⟨hx₀, hx₁⟩ := mem_bondsIn.mp hx
  have hs := hc.step ν x ⟨hx₀, hx₁⟩
  have hr : 1 ≤ R := by
    have h₁ : (crdAt o x ν).natAbs ≤ R := dinf_le_iff.mp (mem_siteBox.mp hx₀) ν
    have h₂ : (crdAt o (x + unit n ν) ν).natAbs ≤ R := dinf_le_iff.mp (mem_siteBox.mp hx₁) ν
    rw [hs, Pi.add_apply, Pi.single_eq_same] at h₂
    omega
  rw [← hd, ← hp, ← hq] -- work in integer coordinates
  refine bondPathIn_box fun u hu ↦ ?_
  rw [hp, hd]
  have hi (i : Fin 4) : (u i - p i).natAbs ≤ (crdAt o x i).natAbs := by
    have h := hu i
    simp only [Set.mem_uIcc, q, Pi.add_apply] at h
    omega
  have hdist (i : Fin 4) : cd (castS u i - o i) ≤ cd (x i - o i) := by
    rw [show castS u i - o i = ((u i - p i : ℤ) : ZMod n) by
      rw [Int.cast_sub, show (p i : ZMod n) = o i from congrFun hp i]; rfl]
    exact (cd_intCast_le _).trans (hi i)
  constructor
  · refine mem_bondsIn.mpr ⟨mem_siteBox.mpr (dinf_le_iff.mpr fun i ↦
      (hdist i).trans (dinf_le_iff.mp (mem_siteBox.mp hx₀) i)), ?_⟩
    refine mem_siteBox.mpr (dinf_le_iff.mpr fun i ↦ ?_)
    have h := hu i
    simp only [Set.mem_uIcc, q, Pi.add_apply] at h
    have hm : (crdAt o (x + unit n ν) i).natAbs ≤ R :=
      dinf_le_iff.mp (mem_siteBox.mp hx₁) i
    rw [hs, Pi.add_apply] at hm
    have he : ((castS u : Site n) + unit n ν) i - o i =
        ((u i - p i + (Pi.single ν 1 : Fin 4 → ℤ) i : ℤ) : ZMod n) := by
      rw [Pi.add_apply, Int.cast_add, Int.cast_sub, show (p i : ZMod n) = o i from congrFun hp i]
      change (u i : ZMod n) + unit n ν i - o i = _
      rw [show ((Pi.single ν 1 : Fin 4 → ℤ) i : ZMod n) = unit n ν i from
        congrFun (intCast_single (n := n) ν) i]
      abel
    change cd (((castS u : Site n) + unit n ν) i - o i) ≤ R
    rw [he]
    refine (cd_intCast_le _).trans ?_
    have hδ : 0 ≤ (Pi.single ν 1 : Fin 4 → ℤ) i ∧ (Pi.single ν 1 : Fin 4 → ℤ) i ≤ 1 := by
      by_cases e : i = ν <;> simp [e]
    omega
  · refine sum_le_sum fun i _ ↦ ?_
    rw [cd_sub_comm, cd_sub_comm (o i)]
    exact hdist i

variable {S : Scales} {j : ℕ} {x₀ z : Site S.size} {A : Form1 N S.size}

/-- Integrate a bound for forward differences over the parallel bonds between the
centre and a given bond of the box (Core `lem:cell-smooth`, "The affine part"). -/
theorem norm_sub_le_of_grad_siteBox (hR : 2 * (4 * R + 1) < S.size)
    (hz : (ν, z) ∈ bondsIn (siteBox x₀ R)) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ y μ, plaqCorners y μ ν ⊆ siteBox x₀ R → d1 x₀ y ≤ d1 x₀ z →
      S.spacing j ^ 2 * ‖Dfw (S.spacing 0 : ℂ) 1 μ (A ν) y‖ ≤ s) :
    S.spacing j * ‖A ν z - A ν x₀‖ ≤ (d1 x₀ z : ℝ) / S.L ^ j * s := by
  obtain ⟨γ, hγ, he, hl, hm⟩ := (bondPathIn_siteBox hR hz).exists_forall_mem
  have ha := S.spacing_pos 0
  have hj := S.spacing_pos j
  have hb := norm_pend_sub_le
    (W := {y | (ν, y) ∈ bondsIn (siteBox x₀ R) ∧ d1 x₀ y ≤ d1 x₀ z})
    (f := A ν) (ℓ := S.spacing 0 * (s / S.spacing j ^ 2)) (fun μ y hy hy' ↦ by
      obtain ⟨h₀, h₁⟩ := mem_bondsIn.mp hy.1
      obtain ⟨h₂, h₃⟩ := mem_bondsIn.mp hy'.1
      have hh := h y μ (plaqCorners_subset_iff.mpr ⟨h₀, h₂, h₁, h₃⟩) hy.2
      simp only [Dfw, Pi.one_apply, Ad_one, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg ha.le] at hh
      rwa [← le_div_iff₀' (by positivity), inv_mul_le_iff₀ ha] at hh) γ x₀ hγ hm
  rw [he] at hb
  refine (mul_le_mul_of_nonneg_left (hb.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity))) hj.le).trans_eq ?_
  have := S.L_pos
  rw [S.spacing_eq_pow_mul j]
  field_simp

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The exponent at a site is controlled by the distance to the chosen origin
(Core `lem:cell-smooth`, "The linear gauge"). -/
theorem norm_linExp_crdAt_le_of_spacing {C : Fin 4 → Matrix (Fin N) (Fin N) ℂ} {m : ℝ}
    (hC : ∀ i, S.spacing j * ‖C i‖ ≤ m) (o x : Site S.size) :
    ‖linExp (S.spacing 0) C (crdAt o) x‖ ≤ (d1 o x : ℝ) / S.L ^ j * m := by
  have hl : 0 < (S.L : ℝ) ^ j := pow_pos (Nat.cast_pos.2 S.L_pos) _
  have hd : ∑ i, |(crdAt o x i : ℝ)| = (d1 o x : ℝ) := by
    rw [d1, Nat.cast_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← Int.cast_abs, Int.abs_eq_natAbs, cd_sub_comm]
    rfl
  have h := AffineOneForm.norm_eval_le (g := fun _ ↦ (0 : Mat))
    (G := fun i _ ↦ (S.spacing 0 : ℂ) • C i) 0 (fun i ↦ (crdAt o x i : ℝ))
    (a := 0) (b := m / (S.L : ℝ) ^ j) (by simp) fun i ↦ by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le,
        le_div_iff₀' hl, ← mul_assoc, ← S.spacing_eq_pow_mul]
      exact hC i
  rw [AffineOneForm.eval, zero_add, zero_add, hd, ← mul_div_assoc, mul_div_right_comm] at h
  simpa only [linExp, Complex.ofReal_mul, ← Complex.coe_smul, smul_smul, mul_comm] using h

/-- The linear gauge centred at `o` removes the constant part of `A` (Core
`lem:cell-smooth`, "The linear gauge"). -/
def cellGaugeForm (a : ℝ) (o : Site n) (A : Form1 N n) : Form1 N n :=
  gaugedForm a (fun i ↦ A i o) (crdAt o) (fun i x ↦ A i x - A i o)

omit [NeZero n] in
/-- The linear gauge sets the field to zero at its centre (Core `lem:cell-smooth`). -/
@[simp]
theorem cellGaugeForm_self [NeZero N] (a : ℝ) (o : Site n) (A : Form1 N n) (ν : Fin 4) :
    cellGaugeForm a o A ν o = 0 := by
  simp [cellGaugeForm, gaugedForm, linExp, crdAt, upsilon_zero_left]

omit [NeZero n] in
/-- The logarithm of a transformed bond in fine units. -/
theorem smul_gaugedForm_crdAt {a : ℝ} (ha : 0 < a) (o x : Site n)
    (C : Fin 4 → Mat) (A : Form1 N n)
    (ν : Fin 4) :
    (a : ℂ) • gaugedForm a C (crdAt o) (fun i z ↦ A i z - C i) ν x =
      upsilon (linExp a C (crdAt o) x)
        ((a : ℂ) • C ν) ((a : ℂ) • (A ν x - C ν)) := by
  exact smul_inv_smul₀ (show (a : ℂ) ≠ 0 by exact_mod_cast ha.ne') _

/-- The first difference for the full coefficient ball of Core `lem:cell-smooth`. -/
theorem smul_Dfw_gaugedForm_crdAt {a : ℝ} (ha : 0 < a) (hR : 2 * (4 * R + 1) < n)
    {μ : Fin 4} (hx : (μ, x) ∈ bondsIn (siteBox o R))
    (C : Fin 4 → Mat) (A : Form1 N n) (ν : Fin 4) :
    (a : ℂ) ^ 2 • Dfw (a : ℂ) 1 μ (gaugedForm a C (crdAt o) (fun i z ↦ A i z - C i) ν) x =
      upsilonDiff (linExp a C (crdAt o) x)
        ((a : ℂ) • C ν) ((a : ℂ) • (A ν x - C ν))
        ((a : ℂ) • C μ) ((a : ℂ) ^ 2 • Dfw (a : ℂ) 1 μ (A ν) x) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have he : (a : ℂ) ^ 2 * (a : ℂ)⁻¹ = a := by field_simp
  have hstep := linExp_step (a := a) (linChart_siteBox o hR)
    C (κ := μ) (x := x) (mem_bondsIn.mp hx)
  simp only [Dfw, Pi.one_apply, Ad_one, smul_smul, he, upsilonDiff]
  rw [smul_sub, smul_gaugedForm_crdAt ha, smul_gaugedForm_crdAt ha, hstep, ← smul_add]
  congr 3
  abel

/-- Convert the field norm from fine units to scale `j`. -/
theorem Scales.scaled_norm (S : Scales) (j : ℕ) (X : Mat) :
    (S.L : ℝ) ^ j * ‖(S.spacing 0 : ℂ) • X‖ = S.spacing j * ‖X‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos _).le,
    S.spacing_eq_pow_mul j, mul_assoc]

/-- Convert the first-difference norm from fine units to scale `j`. -/
theorem Scales.scaled_norm_sq (S : Scales) (j : ℕ) (X : Mat) :
    ((S.L : ℝ) ^ j) ^ 2 * ‖(S.spacing 0 : ℂ) ^ 2 • X‖ = S.spacing j ^ 2 * ‖X‖ := by
  rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos _).le,
    S.spacing_eq_pow_mul j, mul_pow, mul_assoc]

/-- A box of radius at least two contains all plaquettes based at its centre. -/
theorem plaqCorners_subset_siteBox_self (hr : 2 ≤ R) (o : Site n) (μ ν : Fin 4) :
    plaqCorners o μ ν ⊆ siteBox o R := by
  refine plaqCorners_subset_iff.mpr ⟨self_mem_siteBox _ _, mem_siteBox.mpr ?_,
    mem_siteBox.mpr ?_, mem_siteBox.mpr ?_⟩
  · exact (dinf_add_unit o μ).trans (by omega)
  · exact (dinf_add_unit o ν).trans (by omega)
  · exact (dinf_triangle _ (o + unit _ μ) _).trans
      ((Nat.add_le_add (dinf_add_unit _ ν) (dinf_add_unit o μ)).trans hr)

namespace IsSmoothPairRep

variable [NeZero N] {G : GaugeGroup N} {βd h t β' : ℝ}
  {q : PairOn N (siteBox x₀ R)} {u : Site S.size → G.carrier} {F : SecondEntryForms N S.size}
  (H : IsSmoothPairRep j βd h t β' q u A F)

include H

omit [NeZero N] in
private theorem centre_le (hr : 2 ≤ R) (i : Fin 4) :
    S.spacing j * ‖A i x₀‖ ≤ h * t :=
  H.norm_A_le (i, x₀) (mem_bondsIn.mpr ⟨self_mem_siteBox _ _,
    mem_siteBox.mpr ((dinf_add_unit _ i).trans (by omega))⟩)

omit [NeZero N] in
private theorem exponent_le (hr : 2 ≤ R) (hh : 0 ≤ h) (ht : 0 ≤ t)
    (hs : (4 * R : ℝ) / S.L ^ j * (h * t) ≤ 1 / 512) (hz : z ∈ siteBox x₀ R) :
    ‖linExp (S.spacing 0) (fun i ↦ A i x₀) (crdAt x₀) z‖ ≤ 1 / 512 := by
  have hd := (d1_le_four_dinf x₀ z).trans (Nat.mul_le_mul_left 4
    ((dinf_comm x₀ z).trans_le (mem_siteBox.mp hz)))
  refine (norm_linExp_crdAt_le_of_spacing (H.centre_le hr) x₀ z).trans (le_trans ?_ hs)
  gcongr
  exact_mod_cast hd

omit [NeZero N] in
private theorem residual_le (hr : 2 ≤ R) (hz : (ν, z) ∈ bondsIn (siteBox x₀ R)) :
    S.spacing j * ‖A ν z - A ν x₀‖ ≤ 2 * (h * t) := by
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (S.spacing_pos j).le).trans ?_
  rw [mul_add, two_mul]
  exact add_le_add (H.norm_A_le (ν, z) hz) (H.centre_le hr ν)

/-- The new form exponentiates to the gauge transform on every bond
(Core `lem:cell-smooth`, `lem:linear-gauge`(ii)). -/
theorem expU_cellGaugeForm (hr : 2 ≤ R) (hR : 2 * (4 * R + 1) < S.size)
    (hh : 0 ≤ h) (ht : 0 ≤ t) (he : h * t ≤ 1 / 1024)
    (hs : (4 * R : ℝ) / S.L ^ j * (h * t) ≤ 1 / 512)
    (hz : (ν, z) ∈ bondsIn (siteBox x₀ R)) :
    expU ((Complex.I * (S.spacing 0 : ℂ)) • cellGaugeForm (S.spacing 0) x₀ A ν z) =
      linGauge (S.spacing 0) (fun i ↦ A i x₀) (crdAt x₀) z *
        expU ((Complex.I * (S.spacing 0 : ℂ)) • A ν z) *
        (linGauge (S.spacing 0) (fun i ↦ A i x₀) (crdAt x₀) (z + unit _ ν))⁻¹ := by
  have hm := S.spacing_monotone (Nat.zero_le j)
  have ha := mul_le_mul_of_nonneg_right hm (norm_nonneg (A ν x₀))
  have hb := mul_le_mul_of_nonneg_right hm (norm_nonneg (A ν z - A ν x₀))
  have e := expU_gaugedForm (S.spacing_pos 0) (linChart_siteBox x₀ hR)
    (C := fun i ↦ A i x₀) (b' := fun i x ↦ A i x - A i x₀) (ρ := ν) (x := z)
    (mem_bondsIn.mp hz) ((H.exponent_le hr hh ht hs (mem_bondsIn.mp hz).1).trans (by norm_num))
    (ha.trans ((H.centre_le hr ν).trans (by linarith)))
    (hb.trans ((H.residual_le hr hz).trans (by linarith)))
  rw [add_sub_cancel] at e
  exact e

omit [NeZero N] in
/-- Lie algebra membership in the linear gauge of Core `lem:cell-smooth`. -/
theorem cellGaugeForm_mem (hG : G.LieInput) (hr : 2 ≤ R)
    (hh : 0 ≤ h) (ht : 0 ≤ t) (he : h * t ≤ 1 / 1024)
    (hs : (4 * R : ℝ) / S.L ^ j * (h * t) ≤ 1 / 512)
    (hz : (ν, z) ∈ bondsIn (siteBox x₀ R)) :
    cellGaugeForm (S.spacing 0) x₀ A ν z ∈ G.lieC := by
  have hm := S.spacing_monotone (Nat.zero_le j)
  have ha := mul_le_mul_of_nonneg_right hm (norm_nonneg (A ν x₀))
  have hb := mul_le_mul_of_nonneg_right hm (norm_nonneg (A ν z - A ν x₀))
  have h₀ (i : Fin 4) : A i x₀ ∈ G.lieC := H.A_mem (i, x₀)
    (mem_bondsIn.mpr ⟨self_mem_siteBox _ _, mem_siteBox.mpr
      ((dinf_add_unit _ i).trans (by omega))⟩)
  refine (G.lieCSubmodule hG).smul_mem _ (upsilon_mem hG ?_ ?_ ?_ ?_ ?_ ?_)
  · exact (G.lieCSubmodule hG).sum_mem fun i _ ↦ (G.lieCSubmodule hG).smul_mem _ (h₀ i)
  · exact (G.lieCSubmodule hG).smul_mem _ (h₀ ν)
  · exact (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem
      (H.A_mem (ν, z) hz) (h₀ ν))
  · exact (H.exponent_le hr hh ht hs (mem_bondsIn.mp hz).1).trans (by norm_num)
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le]
    exact ha.trans ((H.centre_le hr ν).trans (by linarith))
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le]
    exact hb.trans ((H.residual_le hr hz).trans (by linarith))

/-- The bound on `aⱼ ‖𝐁‖` in Core `lem:cell-smooth`, with the pointwise distance
`r = d₁(x₀,z) / Lʲ` in place of its upper bound on the cube. -/
theorem norm_cellGaugeForm_le (hr : 2 ≤ R) (hR : 2 * (4 * R + 1) < S.size)
    (hh : h ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) (he : h * t ≤ 1 / 1024)
    (hs : (4 * R : ℝ) / S.L ^ j * (h * t) ≤ 1 / 512)
    (hz : (ν, z) ∈ bondsIn (siteBox x₀ R)) :
    S.spacing j * ‖cellGaugeForm (S.spacing 0) x₀ A ν z‖ ≤
      4128 * ((d1 x₀ z : ℝ) / S.L ^ j) * h ^ 2 * t := by
  have ht₀ := ht.1
  have hl : 1 ≤ (S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast S.L_pos)
  have h₁ := norm_sub_le_of_grad_siteBox (j := j) (A := A) hR hz
    (show 0 ≤ h ^ 2 * t by positivity) (fun y μ hy _ ↦ H.norm_grad_le y μ ν hy)
  rw [← Scales.scaled_norm, cellGaugeForm, smul_gaugedForm_crdAt (S.spacing_pos 0)]
  have h₀ : ((S.L : ℝ) ^ j) ^ 2 * ‖(0 : Mat)‖ ≤ h ^ 2 * t := by
    rw [norm_zero, mul_zero]
    positivity
  exact (norm_upsilonDiff_scaled hl hh ht he (by positivity)
    (norm_linExp_crdAt_le_of_spacing (H.centre_le hr) x₀ z)
    (H.exponent_le hr hh.1 ht.1 hs (mem_bondsIn.mp hz).1)
    ((Scales.scaled_norm _ _ _).trans_le (H.centre_le hr ν))
    ((Scales.scaled_norm _ _ _).trans_le (H.centre_le hr ν))
    ((Scales.scaled_norm _ _ _).trans_le (H.residual_le hr hz))
    ((Scales.scaled_norm _ _ _).trans_le h₁) h₀ h₀ (le_refl _)).1

/-- Both first-difference estimates after removing the constant field, in the units
of (S1) and (S2) of Core `def:smooth-pair`. The comparison with the centre keeps the
two errors `h^(2+β') t r^β'` and `h³ t r` separate. -/
theorem norm_grad_cellGaugeForm_le (hr : 2 ≤ R) (hR : 2 * (4 * R + 1) < S.size)
    (hh : h ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) (he : h * t ≤ 1 / 1024)
    (hs : (4 * R : ℝ) / S.L ^ j * (h * t) ≤ 1 / 512)
    {μ : Fin 4} (hz : plaqCorners z μ ν ⊆ siteBox x₀ R) :
    S.spacing j ^ 2 * ‖Dfw (S.spacing 0 : ℂ) 1 μ (cellGaugeForm (S.spacing 0) x₀ A ν) z‖ ≤
      16416 * h ^ 2 * t ∧
    S.spacing j ^ 2 * ‖Dfw (S.spacing 0 : ℂ) 1 μ (cellGaugeForm (S.spacing 0) x₀ A ν) z -
      Dfw (S.spacing 0 : ℂ) 1 μ (cellGaugeForm (S.spacing 0) x₀ A ν) x₀‖ ≤
      64 * h ^ (2 + β') * t * ((d1 x₀ z : ℝ) / S.L ^ j) ^ β' +
        16809984 * ((d1 x₀ z : ℝ) / S.L ^ j) * h ^ 3 * t := by
  have ht₀ := ht.1
  have hl : 1 ≤ (S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast S.L_pos)
  have ho := plaqCorners_subset_siteBox_self hr x₀ μ ν
  obtain ⟨h₀, hμ, hν, -⟩ := plaqCorners_subset_iff.mp hz
  have hb : (ν, z) ∈ bondsIn (siteBox x₀ R) := mem_bondsIn.mpr ⟨h₀, hν⟩
  have h₁ := norm_sub_le_of_grad_siteBox (j := j) (A := A) hR hb
    (show 0 ≤ h ^ 2 * t by positivity) (fun y i hy _ ↦ H.norm_grad_le y i ν hy)
  have hv := (Scales.scaled_norm_sq _ _ _).trans_le (H.norm_grad_le z μ ν hz)
  have hv₀ := (Scales.scaled_norm_sq _ _ _).trans_le (H.norm_grad_le x₀ μ ν ho)
  have hd := (Scales.scaled_norm_sq _ _ _).trans_le (H.norm_grad_sub_le x₀ z μ ν ho hz)
  rw [smul_sub] at hd
  have key := (norm_upsilonDiff_scaled hl hh ht he (by positivity)
    (norm_linExp_crdAt_le_of_spacing (H.centre_le hr) x₀ z)
    (H.exponent_le hr hh.1 ht.1 hs h₀)
    ((Scales.scaled_norm _ _ _).trans_le (H.centre_le hr ν))
    ((Scales.scaled_norm _ _ _).trans_le (H.centre_le hr μ))
    ((Scales.scaled_norm _ _ _).trans_le (H.residual_le hr hb))
    ((Scales.scaled_norm _ _ _).trans_le h₁) hv hv₀ hd).2
  have ez := smul_Dfw_gaugedForm_crdAt (S.spacing_pos 0) hR
    (mem_bondsIn.mpr (show z ∈ siteBox x₀ R ∧ z + unit _ μ ∈ siteBox x₀ R from ⟨h₀, hμ⟩))
    (fun i ↦ A i x₀) A ν
  have eo := smul_Dfw_gaugedForm_crdAt (S.spacing_pos 0) hR (μ := μ) (x := x₀) (o := x₀)
    (mem_bondsIn.mpr ⟨self_mem_siteBox _ _, mem_siteBox.mpr
      ((dinf_add_unit _ μ).trans (by omega))⟩) (fun i ↦ A i x₀) A ν
  rw [show linExp (S.spacing 0) (fun i ↦ A i x₀) (crdAt x₀) x₀ = 0 by
    simp [linExp, crdAt], sub_self, smul_zero] at eo
  unfold cellGaugeForm
  constructor
  · rw [← Scales.scaled_norm_sq, ez]
    exact key.1
  · rw [← Scales.scaled_norm_sq, smul_sub, ez, eo]
    exact key.2.trans_eq (by ring)

end IsSmoothPairRep

/-- Admissibility of the box of any near domain, Core `lem:cell-smooth`. The integer
ceiling of the linear size gives a subbox of `Q_*`. The factor `8` allows both for
rounding and for the four coordinates in the distance. -/
theorem cellGauge_radius {C : CubeSystem} {m : ℕ} (hj : j ≤ C.k)
    (hL : 49 ≤ C.L) (hm : 2 ≤ m) {ℓr t d : ℝ}
    (hr : 32 * (C.M : ℝ) * C.L ^ (j + m) ≤ ℓr) (hrT : ℓr ≤ C.size)
    (ht : 0 ≤ t) (hmt : (C.M : ℝ) * t ≤ 1 / 4096)
    (hd : 0 ≤ d) (hd' : d ≤ (↑(C.L ^ (m - 1) / 8 : ℕ) : ℝ))
    (hR : R = (⌈d⌉₊ + 2) * (C.pi j hj).side) :
    2 ≤ R ∧ 2 * (4 * R + 1) < C.size ∧
    (4 * R : ℝ) / C.L ^ j ≤ 8 * (d + 2) * C.M ∧
    ((C.L : ℝ) ^ m)⁻¹ * t ≤ 1 / 1024 ∧
    (4 * R : ℝ) / C.L ^ j * (((C.L : ℝ) ^ m)⁻¹ * t) ≤ 1 / 512 := by
  have hM : 1 ≤ C.M := Nat.one_le_pow C.eM C.L C.L_pos
  have hl : 1 ≤ (C.L : ℝ) := by exact_mod_cast C.L_pos
  have hl' : 0 < (C.L : ℝ) ^ j := by positivity
  have hD := Nat.ceil_le.mpr hd'
  have hpow : ⌈d⌉₊ + 2 ≤ C.L ^ m := by
    have h₀ : 1 ≤ C.L ^ (m - 1) := Nat.one_le_pow _ _ C.L_pos
    have h₁ : C.L ^ (m - 1) * 49 ≤ C.L ^ m := by
      rw [← Nat.sub_add_cancel (show 1 ≤ m by omega), pow_succ]
      exact Nat.mul_le_mul_left _ hL
    omega
  have hr₀ : 32 * C.M * C.L ^ (j + m) ≤ C.size := by exact_mod_cast hr.trans hrT
  have hside := Nat.one_le_pow j C.L C.L_pos
  rw [CubeSystem.pi_side] at hR
  have hh : 2 ≤ R := by
    rw [hR]
    exact (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have he : (4 * R : ℝ) / C.L ^ j = 4 * ((⌈d⌉₊ : ℝ) + 2) * C.M := by
    rw [hR]
    push_cast
    field_simp
  refine ⟨hh, ?_, ?_, ?_, ?_⟩
  · have hu : R ≤ C.M * C.L ^ (j + m) := by
      rw [hR, pow_add, ← mul_assoc C.M, mul_comm (⌈d⌉₊ + 2)]
      exact Nat.mul_le_mul_left _ hpow
    rw [mul_assoc] at hr₀
    omega
  · rw [he, mul_assoc 8, mul_assoc 4]
    have := Nat.ceil_lt_add_one hd
    have hm' := mul_le_mul_of_nonneg_right this.le (Nat.cast_nonneg (α := ℝ) C.M)
    linarith [show 0 ≤ (d : ℝ) * C.M by positivity, Nat.cast_nonneg (α := ℝ) C.M]
  · have ht' := le_mul_of_one_le_left ht (show (1 : ℝ) ≤ C.M by exact_mod_cast hM)
    exact (mul_le_of_le_one_left ht
      (inv_le_one_of_one_le₀ (one_le_pow₀ hl))).trans (by linarith)
  · rw [he, show ∀ a b c d : ℝ, 4 * a * b * (c * d) = 4 * (a * c) * (b * d) by
      intros; ring]
    have h₀ : ((⌈d⌉₊ : ℝ) + 2) * ((C.L : ℝ) ^ m)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact_mod_cast hpow
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h₀ (by norm_num : (0 : ℝ) ≤ 4))
      hmt (by positivity) (by positivity)).trans (by norm_num)

end CoreLean.WilsonLoop
