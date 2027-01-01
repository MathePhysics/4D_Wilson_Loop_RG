module

public import CoreLean.HessianBound
public import CoreLean.LatticePaths
import CoreLean.SFLocalityOps
public import CoreLean.WilsonLoop.Lattice.Form1SupNorm
public import CoreLean.WilsonLoop.Lattice.TraceRepresentative

/-!
# The Hessian form of one-forms cut to the bonds of a set

The symmetric bilinear form of Core `eq:hessian-form` is a sum over the plaquettes, and the term of
a plaquette reads the two one-forms on its four bonds only. So cutting both one-forms to the bonds
of a set `P` of sites changes only the terms of the plaquettes with a corner outside `P`. The
change is the pairing of the test form with a one-form which is supported next to these plaquettes
and is bounded as in Core `eq:hessian`. This is the treatment of the plaquettes at the boundary
of the cut in the curvature part of Supplement `prop:form-defect`.

## Main definitions

* `cutHessianSource`: the one-form representing the change of the Hessian form under the cut.

## Main statements

* `hessBil_congr`: the Hessian form reads its entries on the plaquettes which meet the test only.
* `hessTermBil_restrictOn_of_plaqIn`: a plaquette with its corners in `P` does not see the cut.
* `hessBil_restrictOn_sub_eq_sum`: the change is the sum over the cut plaquettes.
* `hessBil_restrictOn_sub_eq_pair1`: the change is the pairing with `cutHessianSource`.
* `norm_cutHessianSource_le`: the bound of Core `eq:hessian` for this source. Only the cut
  plaquettes through the bond enter.

## References

Core `lem:hessian`, `eq:hessian-form`, `eq:hessian`. Supplement `prop:form-defect`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Finset

noncomputable section

namespace CoreLean

open LatticePaths

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ## The cut plaquettes -/

omit [NeZero n] in
/-- The term of a plaquette in Core `eq:hessian-form` reads the two one-forms on its four bonds. -/
theorem hessTermBil_congr_forms (a : ℂ) {A A' F F' : Form1 N n} (U : Config N n) {μ ν : Fin 4}
    {x : Site n} (hA₁ : A μ x = A' μ x) (hA₂ : A ν (x + unit n μ) = A' ν (x + unit n μ))
    (hA₃ : A μ (x + unit n ν) = A' μ (x + unit n ν)) (hA₄ : A ν x = A' ν x)
    (hF₁ : F μ x = F' μ x) (hF₂ : F ν (x + unit n μ) = F' ν (x + unit n μ))
    (hF₃ : F μ (x + unit n ν) = F' μ (x + unit n ν)) (hF₄ : F ν x = F' ν x) :
    hessTermBil a A F U μ ν x = hessTermBil a A' F' U μ ν x := by
  simp only [hessTermBil, D1, Dfw, pexp, hA₁, hA₂, hA₃, hA₄, hF₁, hF₂, hF₃, hF₄]

omit [NeZero n] in
/-- The term of a plaquette in Core `eq:hessian-form` is symmetric in the two one-forms. -/
theorem hessTermBil_comm (a : ℂ) (A F : Form1 N n) (U : Config N n) (μ ν : Fin 4) (x : Site n) :
    hessTermBil a A F U μ ν x = hessTermBil a F A U μ ν x := by
  unfold hessTermBil
  rw [commPBil_comm, add_comm (D1 a U A μ ν x * D1 a U F μ ν x)]

/-- **The Hessian form is local in its test** (Core `eq:hessian-form`, for the cut of Supplement
`prop:form-defect`): both one-forms and the configuration may be changed if, on the four bonds of
each plaquette, either the tests vanish or nothing changes. -/
theorem hessBil_congr (a : ℂ) {A A' F F' : Form1 N n} {U U' : Config N n}
    (H : ∀ μ ν x, μ < ν → (∀ κ z, Contains μ ν x κ z → F κ z = 0 ∧ F' κ z = 0) ∨
      ∀ κ z, Contains μ ν x κ z → A κ z = A' κ z ∧ F κ z = F' κ z ∧ U κ z = U' κ z) :
    hessBil a A F U = hessBil a A' F' U' := by
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
  split_ifs with hlt
  swap
  · rfl
  have c₁ : Contains μ ν x μ x := .inl ⟨rfl, .inl rfl⟩
  have c₂ : Contains μ ν x ν (x + unit n μ) := .inr ⟨rfl, .inl rfl⟩
  have c₃ : Contains μ ν x μ (x + unit n ν) := .inl ⟨rfl, .inr rfl⟩
  have c₄ : Contains μ ν x ν x := .inr ⟨rfl, .inr rfl⟩
  rcases H μ ν x hlt with h | h
  · rw [SFBounds.hessTermBil_zero a A F U (h _ _ c₁).1 (h _ _ c₂).1 (h _ _ c₃).1 (h _ _ c₄).1,
      SFBounds.hessTermBil_zero a A' F' U' (h _ _ c₁).2 (h _ _ c₂).2 (h _ _ c₃).2 (h _ _ c₄).2]
  · rw [hessTermBil_congr_forms a U (h _ _ c₁).1 (h _ _ c₂).1 (h _ _ c₃).1 (h _ _ c₄).1
      (h _ _ c₁).2.1 (h _ _ c₂).2.1 (h _ _ c₃).2.1 (h _ _ c₄).2.1]
    simp only [hessTermBil, D1, Dfw, pexp, plaq_eq, (h _ _ c₁).2.2, (h _ _ c₂).2.2,
      (h _ _ c₃).2.2, (h _ _ c₄).2.2]

/-- The term of a plaquette in Core `eq:hessian-form` is subtractive in its first one-form. -/
theorem hessTermBil_sub_left (a : ℂ) (A A' F : Form1 N n) (U : Config N n) (μ ν : Fin 4)
    (x : Site n) :
    hessTermBil a (A - A') F U μ ν x = hessTermBil a A F U μ ν x - hessTermBil a A' F U μ ν x := by
  rw [eq_sub_iff_add_eq, hessTermBil_comm a (A - A'), hessTermBil_comm a A', ← hessTermBil_add,
    sub_add_cancel, hessTermBil_comm]

variable (a : ℂ) (U : Config N n) (P : Site n → Prop) (A F : Form1 N n)

omit [NeZero n] in
/-- A plaquette with its four corners in `P` does not see the cut to the bonds of `P`. -/
theorem hessTermBil_restrictOn_of_plaqIn {μ ν : Fin 4} {x : Site n}
    (hx : PlaqIn {z | P z} μ ν x) :
    hessTermBil a (Form1.restrictOn P A) (Form1.restrictOn P F) U μ ν x =
      hessTermBil a A F U μ ν x := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := hx
  have h₃' : P (x + unit n ν + unit n μ) := by rw [add_right_comm]; exact h₃
  have e (B : Form1 N n) {κ : Fin 4} {z : Site n} (hz : P z) (hz' : P (z + unit n κ)) :
      Form1.restrictOn P B κ z = B κ z := Form1.restrictOn_apply_of_mem B ⟨hz, hz'⟩
  exact hessTermBil_congr_forms a U (e A h₀ h₁) (e A h₁ h₃) (e A h₂ h₃') (e A h₀ h₂)
    (e F h₀ h₁) (e F h₁ h₃) (e F h₂ h₃') (e F h₀ h₂)

open scoped Classical in
/-- **The change of the Hessian form under a cut** is carried by the plaquettes with a corner
outside `P` (Supplement `prop:form-defect`, the curvature part). On such a plaquette the cut forms
need not vanish, since some of its bonds can lie in `P`, so both terms occur. -/
theorem hessBil_restrictOn_sub_eq_sum :
    hessBil a (Form1.restrictOn P A) (Form1.restrictOn P F) U - hessBil a A F U =
      ∑ x, ∑ μ, ∑ ν, if μ < ν ∧ ¬PlaqIn {z | P z} μ ν x then
        hessTermBil a (Form1.restrictOn P A) (Form1.restrictOn P F) U μ ν x -
          hessTermBil a A F U μ ν x else 0 := by
  simp only [hessBil, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
  by_cases hlt : μ < ν <;> by_cases hx : PlaqIn {z | P z} μ ν x <;>
    simp [hlt, hx, hessTermBil_restrictOn_of_plaqIn]

/-! ## The source of the cut -/

/-- The change of the Hessian form under the cut to the bonds of `P`, as a linear functional of the
test form. -/
def cutHessianL : Module.Dual ℂ (Form1 N n) :=
  hessBilL a (Form1.restrictOn P A) U ∘ₗ (Form1.restrictOn P).toLinearMap - hessBilL a A U

@[simp] theorem cutHessianL_apply :
    cutHessianL a U P A F =
      hessBil a (Form1.restrictOn P A) (Form1.restrictOn P F) U - hessBil a A F U := rfl

/-- **The source of the cut plaquettes** in the curvature part of Supplement `prop:form-defect`:
the one-form which represents the change of the Hessian form under the cut. -/
def cutHessianSource : Form1 N n := pairRep a (cutHessianL a U P A)

variable {a}

/-- The change of the Hessian form under the cut is the pairing of the test form with
`cutHessianSource`, for every test form. -/
theorem hessBil_restrictOn_sub_eq_pair1 (ha : a ≠ 0) :
    hessBil a (Form1.restrictOn P A) (Form1.restrictOn P F) U - hessBil a A F U =
      pair1 a F (cutHessianSource a U P A) :=
  (pair1_pairRep ha (cutHessianL a U P A) F).symm

variable {U P A} {μ : Fin 4} {x : Site n} {m₀ ω : ℝ}

open scoped Classical in
/-- The cut of a one-form carried by one bond keeps it or removes it. -/
theorem Form1.restrictOn_single1 (P : Site n → Prop) (μ : Fin 4) (x : Site n) (Z : Mat) :
    Form1.restrictOn P (single1 μ x Z) =
      single1 μ x (if (μ, x) ∈ Form1.bondsIn P then Z else 0) := by
  funext σ w
  rw [Form1.restrictOn_apply, single1_apply]
  by_cases hw : σ = μ ∧ w = x
  · obtain ⟨rfl, rfl⟩ := hw
    simp [Set.indicator_apply, single1_apply]
  · simp [Set.indicator_apply, single1_apply, hw]

/-- The change of the term of one plaquette, tested on one bond, is at most the bound of one term in
the proof of Core `eq:hessian`. If the bond is kept, the change is the term of the part of `A`
which is cut off. If it is removed, the cut term vanishes. -/
private theorem norm_hessTermBil_restrictOn_single_sub_le [NeZero N] (ha : a ≠ 0) (hn : 1 < n)
    {μ' ν' : Fin 4} {y : Site n} (hlt : μ' < ν') (Z : Mat)
    (hP : ‖(plaq U μ' ν' y : Mat) - 1‖ ≤ ω) (hω : ω ≤ 1 / 2)
    (hAd : ∀ X : Mat, ‖Ad (U μ' y) X‖ ≤ 2 * ‖X‖ ∧ ‖Ad (U ν' y) X‖ ≤ 2 * ‖X‖)
    (hA : ‖A μ' y‖ ≤ m₀ ∧ ‖A ν' (y + unit n μ')‖ ≤ m₀ ∧ ‖A μ' (y + unit n ν')‖ ≤ m₀ ∧
      ‖A ν' y‖ ≤ m₀) :
    ‖hessTermBil a (Form1.restrictOn P A) (Form1.restrictOn P (single1 μ x Z)) U μ' ν' y -
      hessTermBil a A (single1 μ x Z) U μ' ν' y‖ ≤ 42 * ‖a‖ ^ 2 * m₀ * ω * ‖Z‖ := by
  classical
  have hm : 0 ≤ m₀ := (norm_nonneg _).trans hA.1
  have hcut {κ : Fin 4} {z : Site n} (h : ‖A κ z‖ ≤ m₀) :
      ‖(Form1.restrictOn P A - A) κ z‖ ≤ m₀ := by
    by_cases hb : (κ, z) ∈ Form1.bondsIn P
    · simpa [Form1.restrictOn_apply_of_mem A hb] using hm
    · simpa [Form1.restrictOn_apply_of_notMem A hb] using h
  rw [Form1.restrictOn_single1]
  split_ifs with hb
  · rw [← hessTermBil_sub_left]
    exact norm_hessTermBil_single_le a ha hn U _ hlt y μ x Z hP hω hAd
      ⟨hcut hA.1, hcut hA.2.1, hcut hA.2.2.1, hcut hA.2.2.2⟩
  · have h0 : hessTermBil a (Form1.restrictOn P A) (single1 μ x 0) U μ' ν' y = 0 :=
      SFBounds.hessTermBil_zero a _ _ U (by simp [single1_apply]) (by simp [single1_apply])
        (by simp [single1_apply]) (by simp [single1_apply])
    rw [h0, zero_sub, norm_neg]
    exact norm_hessTermBil_single_le a ha hn U A hlt y μ x Z hP hω hAd hA

/-- The change of the Hessian form, tested on one bond, by the sum over the at most six plaquettes
through this bond. Only the cut ones contribute. -/
private theorem norm_cutHessianL_single_le [NeZero N] (ha : a ≠ 0) (hn : 1 < n)
    (hm : 0 ≤ m₀) (hω₀ : 0 ≤ ω) (hω : ω ≤ 1 / 2)
    (hU : ∀ μ' ν' y, μ' < ν' → Contains μ' ν' y μ x → ¬PlaqIn {z | P z} μ' ν' y →
      ‖(plaq U μ' ν' y : Mat) - 1‖ ≤ ω ∧
        ∀ X : Mat, ‖Ad (U μ' y) X‖ ≤ 2 * ‖X‖ ∧ ‖Ad (U ν' y) X‖ ≤ 2 * ‖X‖)
    (hA : ∀ μ' ν' y, μ' < ν' → Contains μ' ν' y μ x → ¬PlaqIn {z | P z} μ' ν' y →
      ‖A μ' y‖ ≤ m₀ ∧ ‖A ν' (y + unit n μ')‖ ≤ m₀ ∧ ‖A μ' (y + unit n ν')‖ ≤ m₀ ∧
        ‖A ν' y‖ ≤ m₀) (Z : Mat) :
    ‖cutHessianL a U P A (single1 μ x Z)‖ ≤ 252 * ‖a‖ ^ 2 * m₀ * ω * ‖Z‖ := by
  classical
  let g (q : Site n × Fin 4 × Fin 4) : ℂ :=
    if q.2.1 < q.2.2 ∧ ¬PlaqIn {z | P z} q.2.1 q.2.2 q.1 then
      hessTermBil a (Form1.restrictOn P A) (Form1.restrictOn P (single1 μ x Z)) U q.2.1 q.2.2 q.1 -
        hessTermBil a A (single1 μ x Z) U q.2.1 q.2.2 q.1 else 0
  have hzero {μ' ν' : Fin 4} {y : Site n} (hc : ¬Contains μ' ν' y μ x) :
      hessTermBil a (Form1.restrictOn P A) (Form1.restrictOn P (single1 μ x Z)) U μ' ν' y -
        hessTermBil a A (single1 μ x Z) U μ' ν' y = 0 := by
    rw [Form1.restrictOn_single1, hessTermBil_single_eq_zero a _ U hc,
      hessTermBil_single_eq_zero a _ U hc, sub_zero]
  have hsum : cutHessianL a U P A (single1 μ x Z) = ∑ q ∈ starPlaq μ x, g q := by
    rw [cutHessianL_apply, hessBil_restrictOn_sub_eq_sum]
    trans ∑ q, g q
    · simp only [g, Fintype.sum_prod_type]
    refine (sum_subset (subset_univ _) fun q _ hq ↦ ?_).symm
    refine ite_eq_right_iff.2 fun h ↦ hzero fun hc ↦ hq (mem_starPlaq h.1 hc)
  have hterm (q : Site n × Fin 4 × Fin 4) : ‖g q‖ ≤ 42 * ‖a‖ ^ 2 * m₀ * ω * ‖Z‖ := by
    have h0 : 0 ≤ 42 * ‖a‖ ^ 2 * m₀ * ω * ‖Z‖ := by positivity
    by_cases h : q.2.1 < q.2.2 ∧ ¬PlaqIn {z | P z} q.2.1 q.2.2 q.1
    · by_cases hc : Contains q.2.1 q.2.2 q.1 μ x
      · obtain ⟨hp, hAd⟩ := hU _ _ _ h.1 hc h.2
        simpa only [g, ite_eq_left h] using
          norm_hessTermBil_restrictOn_single_sub_le ha hn h.1 Z hp hω hAd (hA _ _ _ h.1 hc h.2)
      · simpa only [g, ite_eq_left h, hzero hc, norm_zero] using h0
    · simpa only [g, ite_eq_right h, norm_zero] using h0
  rw [hsum]
  calc _ ≤ ∑ _q ∈ starPlaq μ x, 42 * ‖a‖ ^ 2 * m₀ * ω * ‖Z‖ := norm_sum_le_of_le _ fun q _ ↦ hterm q
    _ = (starPlaq μ x).card * (42 * ‖a‖ ^ 2 * m₀ * ω * ‖Z‖) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 6 * (42 * ‖a‖ ^ 2 * m₀ * ω * ‖Z‖) := by
      gcongr
      exact_mod_cast card_starPlaq_le μ x
    _ = _ := by ring

/-- **Core `eq:hessian` for the cut plaquettes.** If the plaquettes through a bond which have a
corner outside `P` are within `ω ≤ 1/2` of `1`, the transports of their bonds change the norm by a
factor at most `2`, and `A` is at most `m₀` on their bonds, then the source of the cut is at most
`252 N a⁻² ω m₀` at the bond. Nothing is assumed on the other plaquettes. Here `ω` bounds the
operator norm. Since `‖X‖ ≤ √N |X|`, this is the constant `C_Δ = 252 N^(3/2)` of Core `eq:hessian`
for the Hilbert–Schmidt norm. -/
theorem norm_cutHessianSource_le [NeZero N] (ha : a ≠ 0) (hn : 1 < n)
    (hm : 0 ≤ m₀) (hω₀ : 0 ≤ ω) (hω : ω ≤ 1 / 2)
    (hU : ∀ μ' ν' y, μ' < ν' → Contains μ' ν' y μ x → ¬PlaqIn {z | P z} μ' ν' y →
      ‖(plaq U μ' ν' y : Mat) - 1‖ ≤ ω ∧
        ∀ X : Mat, ‖Ad (U μ' y) X‖ ≤ 2 * ‖X‖ ∧ ‖Ad (U ν' y) X‖ ≤ 2 * ‖X‖)
    (hA : ∀ μ' ν' y, μ' < ν' → Contains μ' ν' y μ x → ¬PlaqIn {z | P z} μ' ν' y →
      ‖A μ' y‖ ≤ m₀ ∧ ‖A ν' (y + unit n μ')‖ ≤ m₀ ∧ ‖A μ' (y + unit n ν')‖ ≤ m₀ ∧
        ‖A ν' y‖ ≤ m₀) :
    ‖cutHessianSource a U P A μ x‖ ≤ 252 * N * (‖a‖ ^ 2)⁻¹ * ω * m₀ := by
  have ha₀ : 0 < ‖a‖ := norm_pos_iff.2 ha
  refine (norm_pairRep_le ha (norm_cutHessianL_single_le ha hn hm hω₀ hω hU hA)).trans_eq ?_
  field_simp

/-- The source of the cut vanishes at a bond all of whose plaquettes have their corners in `P`. -/
theorem cutHessianSource_eq_zero [NeZero N] (ha : a ≠ 0) (hn : 1 < n)
    (h : ∀ μ' ν' y, μ' < ν' → Contains μ' ν' y μ x → PlaqIn {z | P z} μ' ν' y) :
    cutHessianSource a U P A μ x = 0 := by
  have hb := norm_cutHessianSource_le (U := U) (P := P) (A := A) (μ := μ) (x := x) ha hn
    le_rfl le_rfl (by norm_num)
    (fun μ' ν' y hlt hc hcut ↦ (hcut (h μ' ν' y hlt hc)).elim)
    (fun μ' ν' y hlt hc hcut ↦ (hcut (h μ' ν' y hlt hc)).elim)
  exact norm_le_zero_iff.1 (hb.trans_eq (by ring))

end CoreLean
