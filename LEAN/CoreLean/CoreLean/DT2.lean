module

public import CoreLean.RetainedPairGeometry
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.WilsonLoop.Core.RetainedSupportUniv
public import CoreLean.P3B8
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `cor:direct-terms`(ii): the change of the scale

`cor:direct-terms`(ii): "Let `m ≥ j`. If `𝓗` satisfies the first three bounds of `eq:direct-field` with `a_m` in the
place of `a_j`, the Hölder norm at scale `m`, and a number `h_m` in the place of `h`, [...] then `eq:direct-field` holds
with `h = (a_j/a_m)h_m` [...]". Proof: "Since `a_j ≤ a_m`, every pair of sites with `|x − x'|₁ ≤ a_j` is one of the pairs
of the Hölder norm at scale `m`, and `(|x − x'|₁/a_j)^{−β_d} = (a_j/a_m)^{β_d}(|x − x'|₁/a_m)^{−β_d}`; so `eq:holder`
gives `‖f‖^{(j)}_{β_d,X} ≤ (a_j/a_m)^{β_d}‖f‖^{(m)}_{β_d,X}` for every form `f`. Hence the three quantities of `𝓗` at
scale `j` are at most `(a_j/a_m)h_m`, `(a_j/a_m)²h_m`, and `(a_j/a_m)^{2+β_d}h_m`".

`holderNormOn_scale` (with `a_j/a_m = L^j/L^m`, `sp_ratio`), `FieldBounds` (the first three bounds of `eq:direct-field`)
and `FieldBounds.scale`. The bounds of `ζ` are in `DT3`.
* `sp_ratio`, `holderNormOn_scale`, `FieldBounds`, `FieldBounds.scale`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

lemma sp_ratio (L k j m : ℕ) (hL : 0 < L) : sp L k j / sp L k m = (L : ℝ) ^ j / (L : ℝ) ^ m := by
  unfold sp eta
  have h : ((L : ℝ) ^ k)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (by exact_mod_cast hL.ne'))
  field_simp

omit [NeZero N] in
/-- **`‖f‖^{(j)} ≤ (a_j/a_m)^β‖f‖^{(m)}`** for `j ≤ m`. -/
theorem holderNormOn_scale {n : ℕ} [NeZero n] {ι : Type*} [Finite ι] {L j m : ℕ} (hL : 0 < L) (hjm : j ≤ m)
    {U : Config N n} {β : ℝ} {f : ι → Site n → Mat} {P : ι → Site n → Site n → Prop} :
    holderNormOn L j U β f P ≤ ((L : ℝ) ^ j / (L : ℝ) ^ m) ^ β * holderNormOn L m U β f P := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hLj : (0 : ℝ) < (L : ℝ) ^ j := pow_pos hLr j
  have hLm : (0 : ℝ) < (L : ℝ) ^ m := pow_pos hLr m
  have hjm' : (L : ℕ) ^ j ≤ L ^ m := Nat.pow_le_pow_right hL hjm
  have hc : 0 ≤ ((L : ℝ) ^ j / (L : ℝ) ^ m) ^ β := Real.rpow_nonneg (by positivity) _
  refine (holderNormOn_le_iff (mul_nonneg hc holderNormOn_nonneg)).2 fun i x x' γ hP hne hd hγ => ?_
  have hd0 : (0 : ℝ) < (Blocks.d1 x x' : ℝ) := by exact_mod_cast Transports.d1_pos hne
  have hterm : ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ m) ^ (-β) * ‖Ad (U.hol γ) (f i x') - f i x‖ ≤
      holderNormOn L m U β f P :=
    (holderNormOn_le_iff holderNormOn_nonneg).1 le_rfl i x x' γ hP hne (hd.trans hjm') hγ
  have hsplit : ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ j) ^ (-β) =
      ((L : ℝ) ^ j / (L : ℝ) ^ m) ^ β * ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ m) ^ (-β) := by
    have e : (Blocks.d1 x x' : ℝ) / (L : ℝ) ^ j =
        ((L : ℝ) ^ j / (L : ℝ) ^ m)⁻¹ * ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ m) := by
      field_simp
    rw [e, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity), Real.rpow_neg (by positivity),
      inv_inv]
  rw [hsplit, mul_assoc]
  exact mul_le_mul_of_nonneg_left hterm hc

variable (S : SeqDom)

/-- **The first three bounds of `eq:direct-field`** at scale `j` with the number `h`. -/
structure FieldBounds (X : Set (Tor (ellT S.L S.mT))) (j : ℕ) (U : Config N (SequenceAverages.N0 S)) (βd h : ℝ)
    (H : Form1 N (SequenceAverages.N0 S)) : Prop where
  sup : sp S.L S.k j * sup1On S X H ≤ h
  grad : sp S.L S.k j ^ 2 * supGradOn S X U H ≤ h
  holder : sp S.L S.k j ^ 2 * holderGradOn S X j U βd H ≤ h

variable {S}

omit [NeZero N] in
/-- **`cor:direct-terms`(ii)**, the field: the bounds at scale `m ≥ j` with `h_m` give those at scale `j` with
`(a_j/a_m)h_m`. -/
theorem FieldBounds.scale {X : Set (Tor (ellT S.L S.mT))} {j m : ℕ} (hjm : j ≤ m) {U : Config N (SequenceAverages.N0 S)}
    {βd hm : ℝ} (hβ : 0 ≤ βd) {H : Form1 N (SequenceAverages.N0 S)} (hH : FieldBounds S X m U βd hm H) :
    FieldBounds S X j U βd (sp S.L S.k j / sp S.L S.k m * hm) H := by
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hsm := Lattices.sp_pos (k := S.k) S.Lpos m
  have hl0 : 0 ≤ sp S.L S.k j / sp S.L S.k m := (div_pos hsj hsm).le
  have hl1 : sp S.L S.k j / sp S.L S.k m ≤ 1 := by
    rw [sp_ratio _ _ _ _ S.Lpos, div_le_one (pow_pos (by exact_mod_cast S.Lpos) _)]
    exact pow_le_pow_right₀ (by exact_mod_cast S.Lpos) hjm
  have hhm : 0 ≤ hm := (mul_nonneg hsm.le (by
    unfold sup1On; exact Real.sSup_nonneg (by rintro t ⟨q, -, rfl⟩; exact norm_nonneg _))).trans hH.sup
  have hsm0 : sp S.L S.k m ≠ 0 := hsm.ne'
  refine ⟨?_, ?_, ?_⟩
  · calc sp S.L S.k j * sup1On S X H = sp S.L S.k j / sp S.L S.k m * (sp S.L S.k m * sup1On S X H) := by
          field_simp
      _ ≤ sp S.L S.k j / sp S.L S.k m * hm := mul_le_mul_of_nonneg_left hH.sup hl0
  · have hl2 : (sp S.L S.k j / sp S.L S.k m) ^ 2 ≤ sp S.L S.k j / sp S.L S.k m := by
      nlinarith only [hl0, hl1]
    calc sp S.L S.k j ^ 2 * supGradOn S X U H =
          (sp S.L S.k j / sp S.L S.k m) ^ 2 * (sp S.L S.k m ^ 2 * supGradOn S X U H) := by field_simp
      _ ≤ (sp S.L S.k j / sp S.L S.k m) ^ 2 * hm := mul_le_mul_of_nonneg_left hH.grad (sq_nonneg _)
      _ ≤ sp S.L S.k j / sp S.L S.k m * hm := mul_le_mul_of_nonneg_right hl2 hhm
  · have hscale := holderNormOn_scale (f := Transports.gradU (aC S) U H)
      (P := fun q x x' => pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ X)
      (U := U) (β := βd) S.Lpos hjm
    rw [← sp_ratio _ S.k _ _ S.Lpos] at hscale
    have hc0 : 0 ≤ (sp S.L S.k j / sp S.L S.k m) ^ βd := Real.rpow_nonneg hl0 _
    have hc1 : (sp S.L S.k j / sp S.L S.k m) ^ βd ≤ 1 := Real.rpow_le_one hl0 hl1 hβ
    have hl2 : (sp S.L S.k j / sp S.L S.k m) ^ 2 ≤ sp S.L S.k j / sp S.L S.k m := by
      nlinarith only [hl0, hl1]
    have hm' : sp S.L S.k m ^ 2 * holderGradOn S X m U βd H ≤ hm := hH.holder
    have hg0 : 0 ≤ holderGradOn S X m U βd H := holderNormOn_nonneg
    calc sp S.L S.k j ^ 2 * holderGradOn S X j U βd H
        ≤ sp S.L S.k j ^ 2 * ((sp S.L S.k j / sp S.L S.k m) ^ βd * holderGradOn S X m U βd H) :=
          mul_le_mul_of_nonneg_left hscale (sq_nonneg _)
      _ ≤ sp S.L S.k j ^ 2 * holderGradOn S X m U βd H :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hg0 hc1) (sq_nonneg _)
      _ = (sp S.L S.k j / sp S.L S.k m) ^ 2 * (sp S.L S.k m ^ 2 * holderGradOn S X m U βd H) := by
          field_simp
      _ ≤ (sp S.L S.k j / sp S.L S.k m) ^ 2 * hm := mul_le_mul_of_nonneg_left hm' (sq_nonneg _)
      _ ≤ sp S.L S.k j / sp S.L S.k m * hm := mul_le_mul_of_nonneg_right hl2 hhm

end RetainedSmallField
end CoreLean

end
