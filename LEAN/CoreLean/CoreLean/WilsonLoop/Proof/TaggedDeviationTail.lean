module

public import CoreLean.WilsonLoop.Proof.DressedLoopTail
public import CoreLean.WilsonLoop.Proof.FullyDressed
public import CoreLean.WilsonLoop.Proof.NewGroupTail
public import CoreLean.WilsonLoop.Proof.TaggedStepProduction
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.Indicator

/-!
# Deviation tails on the tagged groups of the output form

## Main statements

* `DressedLoopForm.summable_and_tsum_tailCoeff_le_of_enhanced` proves the summability and
  real tail bound of [WL] `eq:new-tail` for a selected family of groups made at a traversal.
* `FullDressedLoopForm.tsum_productionMadeWeight_stepGroups_le_of_witness` and
  `FullDressedLoopForm.summable_and_tsum_tailCoeff_le_of_stepGroups_of_witness` give the
  production and tail estimates with one suitable witness per selected tag.
* `FullDressedLoopForm.tsum_productionMadeWeight_stepGroups_le` bounds the enhanced sum
  with the recorded size at a traversal or cube.
* `FullDressedLoopForm.summable_and_tsum_tailCoeff_le_of_stepGroups` applies this to the
  ordinary deviation groups outside an exceptional set, using the size recorded at production.

## Implementation notes

The size assigned to a tag need only dominate the number of cubes. The production factor
stays in `ℝ≥0∞` throughout the comparison. At threshold zero this gives summability on the
whole selected family, before adding any carried contribution.

## References

[WL] `def:dressed-loop`, `eq:tail-weights`, `eq:per-insertion`, `eq:tail-clause`,
`eq:production-space`, `cor:production-bound`, `prop:new-deviation`, `thm:inductive-step`.
-/

@[expose] public section

open Finset
open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k N : ℕ} {Λ : ℝ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {c : DressedLoopConstants Λ} {p : κ × ℕ}

/-- [WL] `prop:new-deviation`, "The tails". At a traversal of the step where a tagged group
was made, its reach is bounded by the cube count divided by `C_box`, plus two. Connectivity
is assumed here (expected from `lem:group-covering`(iv)). -/
theorem TermGroup.stepReachIndex_le_of_isMadeAt {hk : k ≤ C.k} {W : TermGroup C γ hk}
    (hp : W.IsMadeAt (.inl p)) (hconn : Cubes.IsTouchConn W.2.domain) :
    W.stepReachIndex (C.L ^ k) p ≤ #W.2.domain / boxConstant + 2 := by
  obtain ⟨hj, hmem⟩ := (W.isMadeAt_inl_iff p).mp hp
  have hside : (C.groupGrid hk W.1).side = C.M * C.L ^ k := by
    rw [CubeSystem.pi_side, hj]
  refine InsertionGroup.stepReachIndex_self_le_div_add_two hside hconn ?_
  rw [W.traversals_eq_traversalsAt, termGroupScale, hj]
  exact hmem

/-- [WL] `prop:new-deviation`, `eq:tail-weights`. For any nonnegative assigned size `σ`
with `r ≤ σ + 2`, the spare exponential of `cor:production-bound` pays for the tail at `r`. -/
theorem DressedLoopConstants.one_le_tailSum_mul_exp (c : DressedLoopConstants Λ)
    (hΛ : 1 ≤ Λ) (hν : Real.exp c.ν ≤ 2) {σ : ℝ} (hσ : 0 ≤ σ) {r : ℕ}
    (hr : (r : ℝ) ≤ σ + 2) :
    1 ≤ 2 * tailSum c.tailRate r * Real.exp (7 / 16 * c.ν * σ) := by
  have hη := c.tailRate_pos (zero_lt_one.trans_le hΛ)
  have hrate := tailRate_mul_le_add_mul_size hη.le (c.tailRate_le hΛ) hσ hr
  have ht := (exp_neg_mul_le_tailWeight c.tailRate r).trans (tailWeight_le_tailSum hη r)
  calc
    1 ≤ Real.exp (c.ν + -(c.tailRate * r) + 7 / 16 * c.ν * σ) :=
      Real.one_le_exp_iff.mpr (by linarith)
    _ ≤ _ := by
      rw [Real.exp_add, Real.exp_add]
      gcongr

namespace DressedLoopForm

variable {F : DressedLoopForm t γ (d := d)}

/-- [WL] `eq:new-tail` term by term. The connected domain and cube count bound are assumed
here (expected from `lem:group-covering`), as is the upper bound on the coefficient in
`eq:per-insertion` (expected from `prop:new-deviation`). The size factor `S` can be infinite. -/
theorem ofReal_tailCoeff_le_of_isMadeAt {W : TermGroup C γ t.label.ord_le} {S : ℝ≥0∞}
    {x : ℝ} (hΛ : 1 ≤ Λ) (hν : Real.exp c.ν ≤ 2) (hx : 0 ≤ x)
    (hp : W.IsMadeAt (.inl p)) (hconn : Cubes.IsTouchConn W.2.domain)
    (hsize : (#W.2.domain : ℝ) ≤ W.2.size)
    (hcoeff : ENNReal.ofReal (F.perInsertionCoeff W) ≤ ENNReal.ofReal (x * Real.exp (F.θ W)) * S)
    {r : ℕ} (hr : r ≤ W.stepReachIndex (C.L ^ k) p) :
    ENNReal.ofReal (F.tailCoeff c W) ≤
      ENNReal.ofReal (2 * x * (C.L : ℝ) ^ (2 * k) * tailSum c.tailRate r) *
        (ENNReal.ofReal (Real.exp (7 / 16 * c.ν * W.2.size)) *
          (ENNReal.ofReal (Real.exp (F.θ W + W.sizeWeight c.ν Λ) * #W.2.domain) * S)) := by
  have hreach : (r : ℝ) ≤ #W.2.domain + 2 := by
    exact_mod_cast (hr.trans (TermGroup.stepReachIndex_le_of_isMadeAt hp hconn)).trans
      (Nat.add_le_add_right (Nat.div_le_self _ _) 2)
  have hpay := c.one_le_tailSum_mul_exp hΛ hν W.2.size_nonneg (hreach.trans (by gcongr))
  have ht := tailSum_nonneg c.tailRate r
  calc
    _ ≤ ENNReal.ofReal (x * (C.L : ℝ) ^ (2 * k)) *
          (ENNReal.ofReal (Real.exp (F.θ W + W.sizeWeight c.ν Λ) * #W.2.domain) * S) := by
      rw [tailCoeff, termGroupScale, ((W.isMadeAt_inl_iff p).mp hp).1, Nat.cast_pow,
        ← pow_mul, mul_comm k, ENNReal.ofReal_mul (Real.exp_pos _).le,
        ENNReal.ofReal_mul' (pow_nonneg (Nat.cast_nonneg _) _),
        ENNReal.ofReal_mul' (Nat.cast_nonneg _)]
      refine (mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' hcoeff le_rfl) le_rfl)).trans_eq ?_
      rw [Real.exp_add]
      simp only [ENNReal.ofReal_mul', Real.exp_nonneg, Nat.cast_nonneg, pow_nonneg]
      ring
    _ ≤ _ := by
      conv_rhs => rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      convert le_mul_of_one_le_right (by positivity : 0 ≤ x * (C.L : ℝ) ^ (2 * k)) hpay using 1
      ring

/-- [WL] `eq:new-tail` and summability for a selected family of tagged groups made at `p`.
Assume `1 ≤ Λ`, `exp ν ≤ 2` and nonnegative `x` and `b`.
On the same family, assume the geometry of `lem:group-covering`, the coefficient bounds
expected from `prop:new-deviation` and the enhanced sum with budget `2 b` expected from
`cor:production-bound`. Both bounds use the same size factor `S`.
Take `x = C_g / (c_an ᾱ_k)` and `b = C_{S'} ρ_k` in `eq:tail-clause`. -/
theorem summable_and_tsum_tailCoeff_le_of_enhanced (c : DressedLoopConstants Λ)
    (F : DressedLoopForm t γ (d := d)) (S : TermGroup C γ t.label.ord_le → ℝ≥0∞)
    (p : κ × ℕ) (P : Set (TermGroup C γ t.label.ord_le))
    (x b : ℝ) (hΛ : 1 ≤ Λ) (hν : Real.exp c.ν ≤ 2) (hx : 0 ≤ x) (hb : 0 ≤ b)
    (hP : ∀ W ∈ P, W.IsMadeAt (.inl p) ∧ Cubes.IsTouchConn W.2.domain ∧
      (#W.2.domain : ℝ) ≤ W.2.size ∧ 0 ≤ F.perInsertionCoeff W ∧
      ENNReal.ofReal (F.perInsertionCoeff W) ≤
        ENNReal.ofReal (x * Real.exp (F.θ W)) * S W)
    (hprod : (∑' W, P.indicator (fun W ↦ ENNReal.ofReal (Real.exp (7 / 16 * c.ν * W.2.size)) *
      (ENNReal.ofReal (Real.exp (F.θ W + W.sizeWeight c.ν Λ) * #W.2.domain) * S W)) W) ≤
        ENNReal.ofReal (2 * b)) :
    Summable (P.indicator (F.tailCoeff c)) ∧
    ∀ r : ℕ, (∑' W, {W | W ∈ P ∧ r ≤ W.stepReachIndex (C.L ^ k) p}.indicator
      (F.tailCoeff c) W) ≤ 4 * x * b * (C.L : ℝ) ^ (2 * k) * tailSum c.tailRate r := by
  have hsum (r : ℕ) :
      ∑' W, ENNReal.ofReal ({W | W ∈ P ∧ r ≤ W.stepReachIndex (C.L ^ k) p}.indicator
        (F.tailCoeff c) W) ≤ ENNReal.ofReal (4 * x * b * (C.L : ℝ) ^ (2 * k) *
          tailSum c.tailRate r) := by
    let a := 2 * x * (C.L : ℝ) ^ (2 * k) * tailSum c.tailRate r
    have ha : 0 ≤ a := by
      have := tailSum_nonneg c.tailRate r
      unfold a
      positivity
    refine le_trans ?_ ((mul_le_mul' (le_refl (ENNReal.ofReal a)) hprod).trans_eq ?_)
    · rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun W ↦ ?_
      by_cases hW : W ∈ {W | W ∈ P ∧ r ≤ W.stepReachIndex (C.L ^ k) p}
      · rw [Set.indicator_of_mem hW, Set.indicator_of_mem (show W ∈ P from hW.1)]
        obtain ⟨hp, hconn, hsize, -, hc⟩ := hP W hW.1
        exact ofReal_tailCoeff_le_of_isMadeAt hΛ hν hx hp hconn hsize hc hW.2
      · rw [Set.indicator_of_notMem hW, ENNReal.ofReal_zero]
        exact zero_le
    · rw [← ENNReal.ofReal_mul ha]
      congr 1
      unfold a
      ring
  have hnonneg (W) (hW : W ∈ P) : 0 ≤ F.tailCoeff c W :=
    tailCoeff_nonneg (hP W hW).2.2.2.1
  constructor
  · apply ENNReal.summable_of_tsum_ofReal_ne_top (Set.indicator_nonneg hnonneg)
    simpa only [Nat.zero_le, and_true, Set.ofPred_mem_eq] using
      ((hsum 0).trans_lt ENNReal.ofReal_lt_top).ne
  · intro r
    have := tailSum_nonneg c.tailRate r
    refine ENNReal.tsum_le_of_tsum_ofReal_le ?_ (by positivity) (hsum r)
    exact Set.indicator_nonneg fun W hW ↦ hnonneg W hW.1

end DressedLoopForm

namespace FullDressedLoopForm

variable {u : CoreTerm C G (k + 1)} {F : DressedLoopForm t γ (d := d)}
  {H : FullDressedLoopForm u γ (d := d)} {Z : Finset (Finset (C.pi (k + 1) u.label.ord_le).Idx)}
  {m : ℕ} [NeZero m] {h : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {q : ℕ}
  {pack : StepGroup u.label.ord_le F Z → TermGroup C γ u.label.ord_le}
  {tag : StepGroup u.label.ord_le F Z → ℕ}

/-- [WL] `cor:production-bound` with the extra exponential for `r ≤ 7/16` at a cube or
traversal of the step loops. The cube estimate and coverage by ordinary step groups are
assumed here (expected from `thm:size-bound` and `def:groups-of-step`). For each tag in `P`,
one preimage `A` made at `p` must satisfy both the upper bound on `θ` and the estimate on
the recorded size (`eq:production-space`) with its own majorant `B A`. The size estimate
is assumed here (expected from `cor:production-bound`). -/
theorem tsum_productionMadeWeight_stepGroups_le_of_witness [Finite κ]
    {p : (κ × ℕ) ⊕ (C.pi (k + 1) u.label.ord_le).Idx} {P : Set (TermGroup C γ u.label.ord_le)}
    {B : StepGroup u.label.ord_le F Z → ℝ} {R r : ℝ}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m h ℓ Λ q) (hr : r ≤ 7 / 16)
    (hpack : ∀ A, pack A = ⟨Fin.last k, A.toInsertionGroup.toTaggedGroup (tag A) C.M⟩)
    (hcov : ∀ W ∈ P, ∃ A, A.IsMadeAt p ∧ pack A = W ∧
      H.θ W ≤ c.ν * W.2.size / 16 ∧
      H.madeSize W ≤ ENNReal.ofReal (3 * Real.exp (c.ν * W.2.size) * B A))
    (hB : StepGroup.SizeBound c.ν (extentRate c.ν Λ) R B) :
    ∑' W, P.indicator
      (fun W ↦ ENNReal.ofReal (Real.exp (r * c.ν * W.2.size)) * H.productionMadeWeight c W) W ≤
        ENNReal.ofReal (6 * Real.exp (2 * c.ν) / c.ν * R) := by
  simp_rw [H.productionMadeWeight_eq c]
  exact DressedLoopForm.tsum_taggedProduction_le_of_witness H.toDressedLoopForm H.madeSize
    hγ hr hpack hcov hB

/-- [WL] `prop:new-deviation`, `eq:new-tail`. The real tail coefficients on `P` are summable
and obey the tail bound at every threshold. Assume `1 ≤ Λ`, `exp ν ≤ 2`, nonnegative `x`
and `b`, step loops, a dressed input and connected input polymers for `lem:group-covering`(iv).
As in the production sum, assume the cube estimate and one ordinary step group satisfying
both bounds per tag (`thm:size-bound`, `def:groups-of-step`, `cor:production-bound`).
The budget comparison is assumed here (expected from `cor:production-bound`), as are the
coefficient bounds on `P` with the same recorded size (expected from `prop:new-deviation`). -/
theorem summable_and_tsum_tailCoeff_le_of_stepGroups_of_witness [Fintype κ]
    {π : ∀ i, UnitaryRep G (d i)}
    {d₀ : DressedLoopBounds} {a : ℂ} {hG : G.LieInput} {B : StepGroup u.label.ord_le F Z → ℝ}
    {R x b : ℝ} {P : Set (TermGroup C γ u.label.ord_le)}
    (hΛ : 1 ≤ Λ) (hν : Real.exp c.ν ≤ 2) (hx : 0 ≤ x) (hb : 0 ≤ b)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m h ℓ Λ q) (hF : F.IsDressed π c d₀ a hG)
    (hZ : ∀ X ∈ Z, Cubes.IsConn X)
    (hpack : ∀ A, pack A = ⟨Fin.last k, A.toInsertionGroup.toTaggedGroup (tag A) C.M⟩)
    (hcov : ∀ W ∈ P, ∃ A, A.IsMadeAt (.inl p) ∧ pack A = W ∧
      H.θ W ≤ c.ν * W.2.size / 16 ∧
      H.madeSize W ≤ ENNReal.ofReal (3 * Real.exp (c.ν * W.2.size) * B A))
    (hB : StepGroup.SizeBound c.ν (extentRate c.ν Λ) R B)
    (hR : 6 * Real.exp (2 * c.ν) / c.ν * R ≤ 2 * b)
    (hcoeff : ∀ W ∈ P, 0 ≤ H.perInsertionCoeff W ∧
      ENNReal.ofReal (H.perInsertionCoeff W) ≤
        ENNReal.ofReal (x * Real.exp (H.θ W)) * H.madeSize W) :
    Summable (P.indicator (H.tailCoeff c)) ∧
    ∀ r : ℕ, (∑' W, {W | W ∈ P ∧ r ≤ W.stepReachIndex (C.L ^ (k + 1)) p}.indicator
      (H.tailCoeff c) W) ≤ 4 * x * b * (C.L : ℝ) ^ (2 * (k + 1)) * tailSum c.tailRate r := by
  refine DressedLoopForm.summable_and_tsum_tailCoeff_le_of_enhanced c H.toDressedLoopForm
    H.madeSize p P x b hΛ hν hx hb ?_ ?_
  · intro W hW
    obtain ⟨A, hA, rfl, -⟩ := hcov W hW
    obtain ⟨hconn, hsize⟩ := A.isTouchConn_domain_and_card_le_toTaggedGroup hγ hF hZ (hpack A)
    refine ⟨?_, hconn, hsize, hcoeff _ hW⟩
    rw [hpack A]
    exact ⟨rfl, hA.2⟩
  · simp_rw [← H.productionMadeWeight_eq c]
    exact (tsum_productionMadeWeight_stepGroups_le_of_witness hγ le_rfl hpack hcov hB).trans
      (ENNReal.ofReal_le_ofReal hR)

/-- For [WL] `cor:production-bound`, estimates on every preimage made at `p` apply in
particular to the witness supplied by coverage. -/
private theorem exists_production_witness_of_forall [Finite κ]
    {p : (κ × ℕ) ⊕ (C.pi (k + 1) u.label.ord_le).Idx} {P : Set (TermGroup C γ u.label.ord_le)}
    {B : StepGroup u.label.ord_le F Z → ℝ}
    (hpack : ∀ A, pack A = ⟨Fin.last k, A.toInsertionGroup.toTaggedGroup (tag A) C.M⟩)
    (hcov : ∀ W ∈ P, ∃ A, A.IsMadeAt p ∧ pack A = W)
    (hθ : ∀ A, A.IsMadeAt p → pack A ∈ P →
      H.θ (pack A) ≤ c.ν * A.toInsertionGroup.size C.M / 16)
    (hS : ∀ A, A.IsMadeAt p → pack A ∈ P →
      H.madeSize (pack A) ≤
        ENNReal.ofReal (3 * Real.exp (c.ν * A.toInsertionGroup.size C.M) * B A)) :
    ∀ W ∈ P, ∃ A, A.IsMadeAt p ∧ pack A = W ∧
      H.θ W ≤ c.ν * W.2.size / 16 ∧
      H.madeSize W ≤ ENNReal.ofReal (3 * Real.exp (c.ν * W.2.size) * B A) := by
  intro W hW
  obtain ⟨A, hA, rfl⟩ := hcov W hW
  refine ⟨A, hA, rfl, ?_⟩
  have hbounds := And.intro (hθ A hA hW) (hS A hA hW)
  rw [hpack A] at hbounds ⊢
  exact hbounds

/-- [WL] `cor:production-bound` for a selected family of ordinary tags, using the size
recorded at production (`eq:production-space`). Assumed here are the coverage of the
family (`def:groups-of-step`), the cube estimate (`thm:size-bound`) and the bounds on the
exponents and recorded sizes (`cor:production-bound`) for groups made at `p` whose tags
belong to the family. -/
theorem tsum_productionMadeWeight_stepGroups_le [Finite κ]
    {p : (κ × ℕ) ⊕ (C.pi (k + 1) u.label.ord_le).Idx} {P : Set (TermGroup C γ u.label.ord_le)}
    {B : StepGroup u.label.ord_le F Z → ℝ} {R r : ℝ}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m h ℓ Λ q) (hr : r ≤ 7 / 16)
    (hpack : ∀ A, pack A = ⟨Fin.last k, A.toInsertionGroup.toTaggedGroup (tag A) C.M⟩)
    (hcov : ∀ W ∈ P, ∃ A, A.IsMadeAt p ∧ pack A = W)
    (hB : StepGroup.SizeBound c.ν (extentRate c.ν Λ) R B)
    (hθ : ∀ A, A.IsMadeAt p → pack A ∈ P →
      H.θ (pack A) ≤ c.ν * A.toInsertionGroup.size C.M / 16)
    (hS : ∀ A, A.IsMadeAt p → pack A ∈ P →
      H.madeSize (pack A) ≤
        ENNReal.ofReal (3 * Real.exp (c.ν * A.toInsertionGroup.size C.M) * B A)) :
    ∑' W, P.indicator
      (fun W ↦ ENNReal.ofReal (Real.exp (r * c.ν * W.2.size)) * H.productionMadeWeight c W) W ≤
        ENNReal.ofReal (6 * Real.exp (2 * c.ν) / c.ν * R) :=
  tsum_productionMadeWeight_stepGroups_le_of_witness hγ hr hpack
    (exists_production_witness_of_forall hpack hcov hθ hS) hB

/-- [WL] `eq:new-tail` for the ordinary groups of the proposed form, with `S` read at
production (`eq:production-space`). Take `P` to be the made deviation groups at `p`
outside the operation groups. Assume `1 ≤ Λ`, `exp ν ≤ 2`, nonnegative `x` and `b`,
`IsStepLoops`, a dressed input form (`hF`) and connected input polymers (`hZ`).
We assume coverage by tagged ordinary groups (`def:groups-of-step`), the cube estimate
(`thm:size-bound`) and the budget comparison (`cor:production-bound`). The bounds on the
interaction exponents and recorded sizes (`cor:production-bound`) are assumed only for
groups made at `p` with tags in `P`, and the coefficient bounds (`prop:new-deviation`) only
on `P`. No dressed-loop clause on the output is required. -/
theorem summable_and_tsum_tailCoeff_le_of_stepGroups [Fintype κ] {π : ∀ i, UnitaryRep G (d i)}
    {d₀ : DressedLoopBounds} {a : ℂ} {hG : G.LieInput} {B : StepGroup u.label.ord_le F Z → ℝ}
    {R x b : ℝ} {P : Set (TermGroup C γ u.label.ord_le)}
    (hΛ : 1 ≤ Λ) (hν : Real.exp c.ν ≤ 2) (hx : 0 ≤ x) (hb : 0 ≤ b)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m h ℓ Λ q) (hF : F.IsDressed π c d₀ a hG)
    (hZ : ∀ X ∈ Z, Cubes.IsConn X)
    (hpack : ∀ A, pack A = ⟨Fin.last k, A.toInsertionGroup.toTaggedGroup (tag A) C.M⟩)
    (hcov : ∀ W ∈ P, ∃ A, A.IsMadeAt (.inl p) ∧ pack A = W)
    (hB : StepGroup.SizeBound c.ν (extentRate c.ν Λ) R B)
    (hR : 6 * Real.exp (2 * c.ν) / c.ν * R ≤ 2 * b)
    (hθ : ∀ A, A.IsMadeAt (.inl p) → pack A ∈ P →
      H.θ (pack A) ≤ c.ν * A.toInsertionGroup.size C.M / 16)
    (hS : ∀ A, A.IsMadeAt (.inl p) → pack A ∈ P →
      H.madeSize (pack A) ≤
        ENNReal.ofReal (3 * Real.exp (c.ν * A.toInsertionGroup.size C.M) * B A))
    (hcoeff : ∀ W ∈ P, 0 ≤ H.perInsertionCoeff W ∧
      ENNReal.ofReal (H.perInsertionCoeff W) ≤
        ENNReal.ofReal (x * Real.exp (H.θ W)) * H.madeSize W) :
    Summable (P.indicator (H.tailCoeff c)) ∧
    ∀ r : ℕ, (∑' W, {W | W ∈ P ∧ r ≤ W.stepReachIndex (C.L ^ (k + 1)) p}.indicator
      (H.tailCoeff c) W) ≤ 4 * x * b * (C.L : ℝ) ^ (2 * (k + 1)) * tailSum c.tailRate r :=
  summable_and_tsum_tailCoeff_le_of_stepGroups_of_witness hΛ hν hx hb hγ hF hZ hpack
    (exists_production_witness_of_forall hpack hcov hθ hS) hB hR hcoeff

end FullDressedLoopForm

end CoreLean.WilsonLoop
