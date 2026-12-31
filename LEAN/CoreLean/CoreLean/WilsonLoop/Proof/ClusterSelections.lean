module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.ExpMulAddSub
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Log.Summable
public import CoreLean.WilsonLoop.Proof.TermFactors
public import Mathlib.Data.Finset.Interval

/-!
# Selections of links and vacuum occurrences — [WL] `lem:group-weight`

## Main definitions

At a fixed carrier and cluster, `some T` denotes the link with set `T`, and
`none` the vacuum occurrence. `clusterSelections` omits the empty selection.

## Main statements

`sum_clusterSelections_le` charges all selections to one `selectionCharge` of `eq:vertex-constants`.

## Implementation notes

The possible link sets form a closed interval of finsets. We allow the vacuum
flag even for one incompatible polymer, when its factor vanishes.

## References

[WL] `eq:link-factor`, `eq:vacuum-occurrences`, `eq:group-product`, `lem:group-weight`.
-/

@[expose] public section

open Finset
open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

section Estimate

variable {β ι X : Type*} (D : Set X) (φ : X → ι → ℂ) (φ₀ : ι → ℂ)

/-- One factor in [WL] `eq:group-product`, with the link supremum over `D`. -/
def selectionFactor (s : ℕ) (Γ : ι) : Option (Finset β) → ℝ≥0∞
  | none => ‖vacuumOccurrenceFactor φ₀ s Γ‖ₑ
  | some T => ⨆ x ∈ D, ‖linkFactor (φ x) φ₀ (T, Γ)‖ₑ

/-- The nonempty selections for carrier `p` among the incompatible polymers `I`
([WL] `lem:group-weight`). -/
def clusterSelections [DecidableEq β] (I : Finset β) (p : β) :
    Finset (Finset (Option (Finset β))) :=
  (insertNone (Icc {p} I)).powerset.erase ∅

/-- The charge `ξ` of [WL] `eq:vertex-constants` for a cluster of size `n`
with coefficient bound `b`. -/
def selectionCharge (n : ℕ) (b : ℝ) : ℝ≥0∞ :=
  let x := 2 * Real.exp (9 * Real.log 2 * n) * b
  ENNReal.ofReal (x * Real.exp x)

private theorem selection_cost_le {s n : ℕ} {b : ℝ} (hs : 1 ≤ s) (hn : s ≤ 9 * n)
    (hb : 0 ≤ b) (hsmall : 9 * (n : ℝ) * b ≤ 1 / 1000) :
    (s - 1 : ℕ) * b * Real.exp ((s - 1 : ℕ) * b) +
      (2 : ℝ) ^ (s - 1) * (2 * b * Real.exp (2 * b)) ≤
      2 * Real.exp (9 * Real.log 2 * n) * b := by
  have he {y : ℝ} (hy : y ≤ 9 * n) : Real.exp (y * b) ≤ 4 / 3 := by
    refine (Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right hy hb).trans hsmall)).trans ?_
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have h₁ := he (y := ↑(s - 1 : ℕ)) (by exact_mod_cast (Nat.sub_le s 1).trans hn)
  have h₂ := he (y := 2) (by exact_mod_cast (show 2 ≤ 9 * n by omega))
  have hp : ((s - 1 : ℕ) : ℝ) ≤ 2 ^ (s - 1) := by
    exact_mod_cast (s - 1).lt_two_pow_self.le
  have hpow : (2 : ℝ) ^ s ≤ Real.exp (9 * Real.log 2 * n) := by
    rw [mul_right_comm, ← Nat.cast_ofNat (R := ℝ) (n := 9), ← Nat.cast_mul,
      Real.exp_nat_mul, Real.exp_log (by norm_num)]
    exact pow_le_pow_right₀ (by norm_num) hn
  calc
    _ ≤ 2 ^ (s - 1) * b * (4 / 3) + 2 ^ (s - 1) * (2 * b * (4 / 3)) := by gcongr
    _ = 2 * 2 ^ s * b := by
      conv_rhs => rw [← Nat.sub_add_cancel hs, pow_succ]
      ring
    _ ≤ _ := by gcongr

/-- One charge for a retained cluster at a fixed carrier ([WL] `lem:group-weight`,
"The clusters"). Only this cluster's bounds are needed. -/
theorem sum_clusterSelections_le [DecidableEq β] {I : Finset β} {p : β}
    (hp : p ∈ I) {Γ : ι} {n : ℕ} {b : ℝ} (hn : #I ≤ 9 * n)
    (h₀ : ‖φ₀ Γ‖ ≤ b) (hφ : ∀ x ∈ D, ‖φ x Γ‖ ≤ b)
    (hsmall : 9 * (n : ℝ) * b ≤ 1 / 1000) :
    ∑ t ∈ clusterSelections I p, ∏ i ∈ t, selectionFactor D φ φ₀ #I Γ i ≤
      selectionCharge n b := by
  have hs : 1 ≤ #I := card_pos.mpr ⟨_, hp⟩
  have hb := (norm_nonneg _).trans h₀
  let w (i : Option (Finset β)) : ℝ :=
    i.elim (↑(#I - 1) * b * Real.exp (↑(#I - 1) * b)) fun _ ↦ 2 * b * Real.exp (2 * b)
  refine ENNReal.sum_nonempty_finsetProd_le_mul_exp _ _ w ?_ ?_ ?_
  · rintro (_ | T) <;> simp only [w, Option.elim] <;> positivity
  · rintro (_ | T)
    · apply Complex.enorm_exp_sub_one_le
      rw [norm_mul, ← Nat.cast_one (R := ℂ), ← Nat.cast_sub hs, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left h₀ (by positivity)
    · refine iSup₂_le fun x hx ↦ Complex.enorm_exp_sub_one_le ?_
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hφ x hx) h₀)
  · simp only [sum_insertNone, w, Option.elim, sum_const, nsmul_eq_mul,
      card_Icc_finset (singleton_subset_iff.mpr hp), card_singleton, Nat.cast_pow, Nat.cast_ofNat]
    exact selection_cost_le hs hn hb hsmall

end Estimate

namespace MarkedConstituent

variable {n : ℕ} {g G : CubeGrid n} {Q : Type*} (M : MarkedConstituent g G Q)
  (Γ : Multiset (Finset G.Idx))

/-- The actual links at a cluster and its vacuum flag ([WL] `def:groups-of-step`). -/
def selection : Finset (Option (Finset (Finset G.Idx))) :=
  (M.links.filter (·.2 = Γ)).image (fun l ↦ some l.1) ∪
    if Γ ∈ M.vacuum then {none} else ∅

/-- A selected link at `Γ` corresponds to the pair `(T, Γ)` in `M.links`. -/
@[simp] theorem some_mem_selection (T) : some T ∈ M.selection Γ ↔ (T, Γ) ∈ M.links := by
  by_cases h : Γ ∈ M.vacuum <;> simp [selection, h]

/-- The vacuum flag records membership in `M.vacuum`. -/
@[simp] theorem none_mem_selection : none ∈ M.selection Γ ↔ Γ ∈ M.vacuum := by
  by_cases h : Γ ∈ M.vacuum <;> simp [selection, h]

/-- A cluster is retained exactly when its selection is nonempty ([WL] `lem:group-weight`). -/
theorem selection_nonempty_iff :
    (M.selection Γ).Nonempty ↔ Γ ∈ M.links.image Prod.snd ∪ M.vacuum := by
  simp [Finset.Nonempty, Option.exists, or_comm]

/-- Group the factors carried by a polymer by their cluster ([WL] `eq:group-product`). -/
theorem prod_selection {R : Type*} [CommMonoid R]
    (f : Multiset (Finset G.Idx) → Option (Finset (Finset G.Idx)) → R) :
    (∏ Γ ∈ M.links.image Prod.snd ∪ M.vacuum, ∏ i ∈ M.selection Γ, f Γ i) =
      (∏ l ∈ M.links, f l.2 (some l.1)) * ∏ Γ ∈ M.vacuum, f Γ none := by
  have h (Γ) : (∏ i ∈ M.selection Γ, f Γ i) =
      (∏ l ∈ M.links with l.2 = Γ, f l.2 (some l.1)) *
        if Γ ∈ M.vacuum then f Γ none else 1 := by
    rw [selection, prod_union (by split <;> simp), prod_image]
    · refine congrArg₂ (· * ·) (prod_congr rfl fun l hl ↦ ?_) ?_
      · rw [(mem_filter.mp hl).2]
      · split <;> simp
    intro l hl l' hl' e
    exact Prod.ext (Option.some.inj e) ((mem_filter.mp hl).2.trans (mem_filter.mp hl').2.symm)
  simp_rw [h, prod_mul_distrib]
  rw [prod_fiberwise_of_maps_to (g := Prod.snd) (fun l hl ↦
    mem_union_left _ (mem_image_of_mem _ hl)), ← prod_filter]
  simp

end MarkedConstituent

end CoreLean.WilsonLoop
