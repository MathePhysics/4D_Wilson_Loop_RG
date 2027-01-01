module

public import CoreLean.WilsonLoop.Proof.CrossWrapping

/-!
# Recorded sizes and the two production sums

[WL] `def:dressed-loop`(vii) has one size `S_W = ‖Y_W‖_{(k)} + |c_W|` of a group made at the step
`k`. A form has two: `DressedLoopForm.productionSize`, with the supremum over the restrictions of
the pairs on the torus in the space of the step, and `FullDressedLoopForm.madeSize`, recorded at
the production and at least the supremum over the local pairs of `eq:production-space`. The two
suprema need not be equal. This file compares them before the form is known to lie in a class, so
that the recorded size and the coefficient of `eq:per-insertion` can be chosen first.

## Main statements

* `FullDressedLoopForm.restrict_mem_productionSpace_of_made`: for a group made at the step `k`,
  the pairs of the sets `𝒮_k(U)` on the torus restrict into `𝒟_W`.
* `FullDressedLoopForm.madeSize_bounds_of_max`: the choice of `S_W` as the larger of `‖Y_W‖_{(k)}`
  and `sup_{𝒟_W} ‖Y_W‖`, plus `|c_W|`, is finite, bounds the sizes with both suprema, and gives a
  nonnegative coefficient `b_W`.
* `FullDressedLoopForm.madeSize_bounds_of_productionSup`: the same for
  `S_W = sup_{𝒟_W} ‖Y_W‖ + |c_W|`, if the space of the step restricts into `𝒟_W`.
* `FullDressedLoopForm.tsum_productionWeight_le_madeWeight_le`: one majorant of the recorded sizes
  bounds the sums of `eq:production-clause` and `eq:species-production` with either size.

## Implementation notes

The first statement covers only the part of the space of the step which the class requires
(`CoreTerm.stepNbhdPoints`). The space of the step is data of the form, and that of [WL] is larger:
it also contains the points at which an `𝐑`-operation reads an insertion. For it the size is
recorded with the maximum (`madeSize_bounds_of_max`); `madeSize_bounds_of_productionSup` assumes
that all pairs of the space of the step restrict into `𝒟_W`.

## References

[WL] `def:dressed-loop`, `eq:production-space`, `eq:production-clause`, `eq:species-production`,
`lem:new-insertions`, `cor:production-bound`, `eq:new-per-insertion`.
-/

public section

open Finset
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.FullDressedLoopForm

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k N : ℕ} {Λ : ℝ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  (c : DressedLoopConstants Λ) (F : FullDressedLoopForm t γ (d := d))
  (bs : ℕ → DressedLoopBounds)

/-- **The sets `𝒮_k(U)` restrict into the production domain of a group made at the step `k`**
([WL] `eq:production-space`), if the real configurations of the form at the step `k` contain those
of the term. The real configuration and the outer variables are unchanged. -/
theorem restrict_mem_productionSpace_of_made (W : TermGroup C γ t.label.ord_le)
    (hW : (W.1 : ℕ) + 1 = k) (hreal : t.realPoints ⊆ F.realConf k) :
    ∀ q ∈ t.stepNbhdPoints c.βd c.cF (bs k).stepRadius,
      (q.1.restrict (subset_univ _), q.2) ∈ F.productionSpace c bs W := by
  rintro q ⟨V, hV, hq⟩
  refine ⟨V, ?_, ?_⟩
  · rw [hW]
    exact hreal hV
  · rw [TermGroup.productionNbhd, hW]
    exact PairOn.restrict_mem_stepNbhd hq (subset_univ _)

/-- **A finite recorded size that bounds both suprema, and its coefficient** ([WL]
`def:dressed-loop`(vii), `cor:production-bound`, `eq:new-per-insertion`). Assume that `‖Y_W‖` is at
most `B < ∞` on the production domain `𝒟_W` and on the space of the step (assumed here, expected
from `lem:new-insertions` and the size bound). If the form records
`S_W = max (sup_{𝒟_W} ‖Y_W‖) ‖Y_W‖_{(k)} + |c_W|` and `b_W = x e^{θ(W)} S_W` with `x ≥ 0`, then
`S_W` is finite, is at least the size with either supremum and at most `B + |c_W|`, and `b_W` is
nonnegative and equals `x e^{θ(W)} S_W` in `ℝ≥0∞` too. No class of the form is assumed.

This is the choice for the space of the step of [WL], which is larger than the sets `𝒮_k(U)`: no
inclusion of that space in `𝒟_W` is needed. The size of [WL], `‖Y_W‖_{(k)} + |c_W|`, has the second
supremum only; the first is the one that the strong class requires `S_W` to bound. -/
theorem madeSize_bounds_of_max (W : TermGroup C γ t.label.ord_le) (x : ℝ) (B : ℝ≥0∞)
    (hx : 0 ≤ x) (hB : B ≠ ⊤)
    (hbound : ∀ p ∈ F.productionSpace c bs W, ‖F.insertion W p.1 p.2‖ₑ ≤ B)
    (hstep : F.stepNorm W ≤ B)
    (hmade : F.madeSize W = max (F.productionSup c bs W) (F.stepNorm W) + ‖F.subtracted W‖ₑ)
    (hcoeff : F.perInsertionCoeff W = x * Real.exp (F.θ W) * (F.madeSize W).toReal) :
    F.madeSize W ≠ ⊤ ∧ F.productionSize W ≤ F.madeSize W ∧
    F.productionSup c bs W + ‖F.subtracted W‖ₑ ≤ F.madeSize W ∧
    F.madeSize W ≤ B + ‖F.subtracted W‖ₑ ∧ 0 ≤ F.perInsertionCoeff W ∧
    ENNReal.ofReal (F.perInsertionCoeff W) =
      ENNReal.ofReal (x * Real.exp (F.θ W)) * F.madeSize W := by
  have hle : F.madeSize W ≤ B + ‖F.subtracted W‖ₑ := by
    rw [hmade]
    exact add_le_add (max_le (iSup₂_le hbound) hstep) le_rfl
  have hfin : F.madeSize W ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hB, eNorm_ne_top⟩) hle
  have hx' : 0 ≤ x * Real.exp (F.θ W) := mul_nonneg hx (Real.exp_pos _).le
  refine ⟨hfin, ?_, ?_, hle, ?_, ?_⟩
  · rw [hmade, DressedLoopForm.productionSize_eq]
    exact add_le_add (le_max_right _ _) le_rfl
  · rw [hmade]
    exact add_le_add (le_max_left _ _) le_rfl
  · rw [hcoeff]
    exact mul_nonneg hx' ENNReal.toReal_nonneg
  · rw [hcoeff, ENNReal.ofReal_mul hx', ENNReal.ofReal_toReal hfin]

/-- **The larger supremum is the one over `𝒟_W`** if the pairs of the space of the step restrict
into the production domain `𝒟_W` ([WL] `eq:production-space`). -/
theorem max_productionSup_stepNorm_eq_left {W : TermGroup C γ t.label.ord_le}
    (hinc : ∀ q ∈ F.stepSpace,
      (q.1.restrict (subset_univ _), q.2) ∈ F.productionSpace c bs W) :
    max (F.productionSup c bs W) (F.stepNorm W) = F.productionSup c bs W :=
  max_eq_left (F.stepNorm_le_productionSup bs hinc)

/-- **A finite recorded size and its coefficient** ([WL] `def:dressed-loop`(vii), `S_𝒢` of
`cor:production-bound` and `b_𝒢` of `eq:new-per-insertion`). Assume that `‖Y_W‖ ≤ B < ∞` on the
production domain `𝒟_W` and that the pairs of the space of the step restrict into `𝒟_W`. If the
form records `S_W = sup_{𝒟_W} ‖Y_W‖ + |c_W|` and `b_W = x e^{θ(W)} S_W` with `x ≥ 0`, then `S_W` is
finite, is at least the size read on the space of the step and at most `B + |c_W|`, and `b_W` is
nonnegative and equals `x e^{θ(W)} S_W` in `ℝ≥0∞` too. No class of the form is assumed.

This is the case of `madeSize_bounds_of_max` in which the space of the step restricts into `𝒟_W`, as
it does if it consists of the sets `𝒮_k(U)` only (`restrict_mem_productionSpace_of_made`). The space
of the step of [WL] is larger, and there this `S_W` can be smaller than `S_𝒢`; for it use
`madeSize_bounds_of_max`. -/
theorem madeSize_bounds_of_productionSup (W : TermGroup C γ t.label.ord_le) (x : ℝ) (B : ℝ≥0∞)
    (hx : 0 ≤ x) (hB : B ≠ ⊤)
    (hbound : ∀ p ∈ F.productionSpace c bs W, ‖F.insertion W p.1 p.2‖ₑ ≤ B)
    (hinc : ∀ q ∈ F.stepSpace,
      (q.1.restrict (subset_univ _), q.2) ∈ F.productionSpace c bs W)
    (hmade : F.madeSize W = F.productionSup c bs W + ‖F.subtracted W‖ₑ)
    (hcoeff : F.perInsertionCoeff W = x * Real.exp (F.θ W) * (F.madeSize W).toReal) :
    F.madeSize W ≠ ⊤ ∧ F.productionSize W ≤ F.madeSize W ∧
    F.madeSize W ≤ B + ‖F.subtracted W‖ₑ ∧ 0 ≤ F.perInsertionCoeff W ∧
    ENNReal.ofReal (F.perInsertionCoeff W) =
      ENNReal.ofReal (x * Real.exp (F.θ W)) * F.madeSize W := by
  have hmax := F.max_productionSup_stepNorm_eq_left c bs hinc
  have hstep : F.stepNorm W ≤ B := (F.stepNorm_le_productionSup bs hinc).trans (iSup₂_le hbound)
  obtain ⟨hfin, hsize, -, hrest⟩ := F.madeSize_bounds_of_max c bs W x B hx hB hbound hstep
    (by rw [hmax, hmade]) hcoeff
  exact ⟨hfin, hsize, hrest⟩

/-- A weighted sum over a set is monotone in the sizes of its members. -/
private theorem tsum_indicator_mul_le {ι : Type*} {P : Set ι} {s s' : ι → ℝ≥0∞}
    (w a : ι → ℝ≥0∞) (h : ∀ i ∈ P, s i ≤ s' i) :
    ∑' i, P.indicator (fun i ↦ w i * (a i * s i)) i ≤
      ∑' i, P.indicator (fun i ↦ w i * (a i * s' i)) i :=
  tsum_le_tsum fun _ ↦ Set.indicator_le_indicator' fun hi ↦ by gcongr; exact h _ hi

/-- **One majorant of the recorded sizes bounds both production sums** ([WL]
`eq:production-clause`, `eq:species-production`). Let `P` be a set of groups on which the size read
on the space of the step is at most the recorded size `S_W`, and `S_W` at most `S W`. Then the
weighted sum over `P` with the first size is at most the sum with `S_W`, and this at most the sum
with `S W`. The factor `w` is arbitrary: `1`, or the further factor `e^{7νσ(W)/16}` of
`cor:production-bound`. -/
theorem tsum_productionWeight_le_madeWeight_le (S : TermGroup C γ t.label.ord_le → ℝ≥0∞)
    (P : Set (TermGroup C γ t.label.ord_le)) (w : TermGroup C γ t.label.ord_le → ℝ≥0∞)
    (hS : ∀ V ∈ P, F.productionSize V ≤ F.madeSize V ∧ F.madeSize V ≤ S V) :
    (∑' V, P.indicator (fun V ↦ w V * F.productionWeight c V) V) ≤
      (∑' V, P.indicator (fun V ↦ w V * F.productionMadeWeight c V) V) ∧
    (∑' V, P.indicator (fun V ↦ w V * F.productionMadeWeight c V) V) ≤
      (∑' V, P.indicator (fun V ↦ w V *
        (ENNReal.ofReal (Real.exp (F.θ V + V.sizeWeight c.ν Λ) * #V.2.domain) * S V)) V) := by
  simp only [productionMadeWeight_eq]
  exact ⟨tsum_indicator_mul_le w _ fun V hV ↦ (hS V hV).1,
    tsum_indicator_mul_le w _ fun V hV ↦ (hS V hV).2⟩

end CoreLean.WilsonLoop.FullDressedLoopForm
