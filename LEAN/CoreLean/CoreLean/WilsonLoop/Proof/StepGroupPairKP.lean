module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.PairNorm
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.Indicator
public import CoreLean.WilsonLoop.Proof.StepGroupKP
public import CoreLean.WilsonLoop.Proof.StepGroupSize

/-!
# Production and Kotecký–Preiss for pairs of step groups

## Main definition and statements

* `HasRootedSumBound` bounds the summable weights of groups at a cube or traversal.
* `tsum_weightedSize_le_of_vertexTotals` bounds the production sum at a cube or traversal
  for any sizes dominated by the group products after flat subtraction.
* `kp_gas_of_weightedSize_le_of_add_le` gives the gas condition, with one rate for the charge and
  one for an extra weight, and summable rooted majorants.
* `kp_gas_pair_of_vertexTotals_of_add_le` applies both estimates to the norm of a pair of
  activities.
* `kp_gas_of_weightedSize_le` and `kp_gas_pair_of_vertexTotals` are the cases without extra weight.

## Implementation notes

Both activities are indexed by groups on the first torus. The second activity records
the value of the partner. [WL] sums only over what embeds in the second torus, while every group
occurs here: set both activities to zero on a group without a partner. Setting only the second
one to zero leaves a pair norm `(1 + ρ) |z|`, which is not bounded uniformly in `ρ`.

The estimate concerns groups, before summation over clusters. The condition of Kotecký and Preiss
reads the gas only through its incompatibility, so it is a statement about the majorant. Contacts
are counted at the common cube of incompatible groups, as in `kp_gas`.

## References

[WL] `cor:production-bound`, `lem:root-bound`, `eq:kp-condition`, `prop:torus-consistency`(iii),
`eq:root-bound-pair`.
-/

public section

open Finset
open scoped ENNReal NNReal

namespace CoreLean.WilsonLoop.StepGroup

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {k : ℕ}
  {hk : k + 1 ≤ C.k} {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk).Idx)}

/-- The group bound in [WL] `lem:root-bound` at rate `ν`. At each traversal or cube, the
weights `h A * exp (ν σ(A))` are summable with sum at most `E` over any subset of the groups
made there, together with any single old members. In the applications `h` vanishes on those
members. The rate is independent of the two rates in `eq:kp-condition`. -/
@[expose] def HasRootedSumBound [Finite κ] (ν : ℝ) (h : StepGroup hk F P → ℝ) (E : ℝ) : Prop :=
  ∀ q (𝒮 : Set (StepGroup hk F P)), (∀ A ∈ 𝒮, A.IsSingleMember ∨ A.IsMadeAt q) →
    Summable (fun A : 𝒮 ↦ h A * Real.exp (ν * A.1.toInsertionGroup.size C.M)) ∧
    ∑' A : 𝒮, h A * Real.exp (ν * A.1.toInsertionGroup.size C.M) ≤ E

/-- The comparison in [WL] `lem:root-bound` at one cube or traversal. The size weight alone
is covered by the production weight, since the domain has at least one cube. Vanishing on
single members and domination at the root are assumed here (expected from `sec:assembly`
and `cor:production-bound` for the flat activities). -/
theorem tsum_indicator_mul_exp_le_tsum_weightedSize [Finite κ] {ν νe : ℝ} (hνe : 0 ≤ νe)
    {h : StepGroup hk F P → ℝ} {S : StepGroup hk F P → ℝ≥0∞}
    (q : (κ × ℕ) ⊕ (C.pi (k + 1) hk).Idx) (𝒮 : Set (StepGroup hk F P))
    (h𝒮 : ∀ A ∈ 𝒮, A.IsSingleMember ∨ A.IsMadeAt q)
    (hsingle : ∀ A, A.IsSingleMember → h A = 0)
    (hhS : ∀ A, A.IsMadeAt q → ENNReal.ofReal (h A) ≤ S A) :
    ∑' A, 𝒮.indicator
      (fun A ↦ ENNReal.ofReal (h A * Real.exp (ν * A.toInsertionGroup.size C.M))) A ≤
      ∑' A : StepGroup hk F P, {A | A.IsMadeAt q}.indicator
        (fun A ↦ A.weightedSize 0 ν νe (S A)) A :=
  tsum_indicator_mul_exp_le_tsum_weightedSize_of_le le_rfl hνe q 𝒮 h𝒮 hsingle hhS

variable [Fintype κ] {Λ : ℝ} {π : ∀ i, UnitaryRep G (d i)}
  {c : DressedLoopConstants Λ} {b : DressedLoopBounds}
  {a : ℂ} {hG : G.LieInput} {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size}
  {ℓ : κ → Loop m} {r : ℕ}
  (hF : F.IsDressed π c b a hG) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
  (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ r) {τ : ℝ} (hΛ : 2 ≤ Λ) (hτ : τ ≤ c.ν / C.M)

include hF hP hγ hΛ hτ in
/-- [WL] `cor:production-bound`, `eq:size-bound` with the extra size exponent up to
`7/16`. For pairs, the rooted totals and their smallness are assumed here (expected from
`prop:rooted-sums` and `thm:size-bound`), as are the fibre estimate (expected from
`lem:group-weight`) and the size comparison after subtraction (expected from
`cor:production-bound` in the proof of `prop:torus-consistency`(iii)). -/
theorem tsum_weightedSize_le_of_vertexTotals
    {act : TermConstituent γ t.label.ord_le hk → ℝ≥0∞} {w} {Eα Eβ Eo : ℝ}
    (hR : VertexTotals hk F P c act w (Eα + Eβ) Eo) (hα : 0 ≤ Eα) (hβ : 0 ≤ Eβ)
    (hE : Eα + Eβ + Eo ≤ c.ν / 2) {p : StepGroup hk F P → ℝ≥0∞}
    (hp : ∀ A : StepGroup hk F P,
      ∑' g : {g : StepGroup hk F P // g.vertexSet = A.vertexSet}, p g ≤ ∏ v ∈ A.vertexSet, act v)
    {S : StepGroup hk F P → ℝ≥0∞}
    (hS : ∀ A Δ, A.IsMadeAt (.inr Δ) → S A ≤
      ENNReal.ofReal (3 * Real.exp (c.ν * A.toInsertionGroup.size C.M)) * A.groupProduct τ (p A))
    {s : ℝ} (hs : s ≤ 7 / 16) (q : (κ × ℕ) ⊕ (C.pi (k + 1) hk).Idx)
    {θ : StepGroup hk F P → ℝ}
    (hθ : ∀ A, A.IsMadeAt q → θ A ≤ c.ν * A.toInsertionGroup.size C.M / 16) :
    ∑' A : StepGroup hk F P, {A | A.IsMadeAt q}.indicator
      (fun A ↦ A.weightedSize (θ A) ((1 + s) * c.ν) (extentRate c.ν Λ) (S A)) A ≤
      ENNReal.ofReal (6 * Real.exp (2 * c.ν) / c.ν * sizeBoundTotal c.ν Eα Eβ Eo) := by
  obtain ⟨B, -, hprod, hsize⟩ :=
    exists_sizeBound_of_vertexTotals hF hP hγ hΛ hτ hR hα hβ hE hp
  obtain ⟨u, -, hu⟩ := exists_cubes_of_isMadeAt (F := F) (P := P) hγ q
  refine tsum_production_le hγ hsize c.ν_pos.le hs q hθ fun A hA ↦ ?_
  obtain ⟨Δ, -, hΔ⟩ := hu A hA
  rw [ENNReal.ofReal_mul (by positivity), hprod A Δ hΔ]
  exact hS A Δ hΔ

include hF in
/-- [WL] `lem:root-bound`, `eq:kp-condition` for a nonnegative majorant, with two rates:
the charge is `x σ` and the majorant carries the extra weight `exp (y σ)`, for `x + y ≤ ν`.
The rooted sums keep the full weight `exp (ν σ)`. The comparison with the sizes and their
rooted bound are assumed here (expected from `cor:production-bound`), as are vanishing on single
members (expected from `sec:assembly`) and smallness of the bound (expected from
`eq:amplitude-bound` and `cor:production-bound`). The rooted set may omit groups at the root and
include arbitrary single members. -/
theorem kp_gas_of_weightedSize_le_of_add_le (z : StepGroup hk F P → ℂ) {h : StepGroup hk F P → ℝ}
    {S : StepGroup hk F P → ℝ≥0∞} {E x y : ℝ} (hh : ∀ A, 0 ≤ h A)
    (hsingle : ∀ A, A.IsSingleMember → h A = 0) (hhS : ∀ A, ENNReal.ofReal (h A) ≤ S A)
    (hE0 : 0 ≤ E) (hxy : x + y ≤ c.ν) (hE : E ≤ x)
    (hS : ∀ q, ∑' A : StepGroup hk F P, {A | A.IsMadeAt q}.indicator
      (fun A ↦ A.weightedSize 0 c.ν (extentRate c.ν Λ) (S A)) A ≤ ENNReal.ofReal E) :
    (gas z).KP (fun A ↦ h A * Real.exp (y * A.toInsertionGroup.size C.M))
        (fun A ↦ x * A.toInsertionGroup.size C.M) ∧
      HasRootedSumBound c.ν h E := by
  refine ⟨kp_gas_of_tsum_weightedSize_le hF z c.extentRate_pos.le hh hsingle (fun A _ _ ↦ hhS A)
    hE0 hxy hE fun Δ ↦ hS (.inr Δ), fun q 𝒮 h𝒮 ↦ ?_⟩
  have hbound := (tsum_indicator_mul_exp_le_tsum_weightedSize c.extentRate_pos.le q 𝒮 h𝒮 hsingle
    (fun A _ ↦ hhS A)).trans (hS q)
  rw [← _root_.tsum_subtype] at hbound
  have hnn (A : 𝒮) : 0 ≤ h A * Real.exp (c.ν * A.1.toInsertionGroup.size C.M) :=
    mul_nonneg (hh A) (Real.exp_pos _).le
  exact ⟨ENNReal.summable_of_tsum_ofReal_ne_top hnn (hbound.trans_lt ENNReal.ofReal_lt_top).ne,
    ENNReal.tsum_le_of_tsum_ofReal_le hnn hE0 hbound⟩

include hF in
/-- [WL] `lem:root-bound`, `eq:kp-condition` for a nonnegative majorant at charge `ν σ`.
The comparison with the sizes and their rooted bound are assumed here (expected from
`cor:production-bound`), as are vanishing on single members (expected from `sec:assembly`)
and smallness of the bound (expected from `eq:amplitude-bound`). The rooted set may omit
groups at the root and include arbitrary single members. -/
theorem kp_gas_of_weightedSize_le (z : StepGroup hk F P → ℂ) {h : StepGroup hk F P → ℝ}
    {S : StepGroup hk F P → ℝ≥0∞} {E : ℝ} (hh : ∀ A, 0 ≤ h A)
    (hsingle : ∀ A, A.IsSingleMember → h A = 0) (hhS : ∀ A, ENNReal.ofReal (h A) ≤ S A)
    (hE0 : 0 ≤ E) (hE : E ≤ c.ν)
    (hS : ∀ q, ∑' A : StepGroup hk F P, {A | A.IsMadeAt q}.indicator
      (fun A ↦ A.weightedSize 0 c.ν (extentRate c.ν Λ) (S A)) A ≤ ENNReal.ofReal E) :
    (gas z).KP h (fun A ↦ c.ν * A.toInsertionGroup.size C.M) ∧
      HasRootedSumBound c.ν h E := by
  simpa using kp_gas_of_weightedSize_le_of_add_le hF z (y := 0) hh hsingle hhS hE0
    (add_zero c.ν).le hE hS

include hF hP hγ hΛ hτ in
/-- The group estimates for [WL] `eq:root-bound-pair` in `prop:torus-consistency`(iii), with two
rates: the pair norm carries the extra weight `exp (y σ)` and the charge is `x σ`, for
`x + y ≤ ν`; [WL] takes both equal to `a° = (ν / 32) σ`. The rooted sums keep the weight
`exp (ν σ)`.

The rooted totals and the fibre bound are assumed here (expected from `prop:rooted-sums` and
`lem:group-weight` for pairs). Vanishing on single members is assumed here (expected from
`sec:assembly`), as are the comparison of the pair norm with the product (expected from
`eq:group-sup` and `lem:pair-norm`) and the smallness of the production bound (expected from
`eq:amplitude-bound` and `cor:production-bound`). This smallness contains the one for the count in
`thm:size-bound`. The condition depends on `z` and `z'` only through their pair norm, which
dominates both norms. -/
theorem kp_gas_pair_of_vertexTotals_of_add_le (ρ : ℝ≥0) (z z' : StepGroup hk F P → ℂ)
    (hsingle : ∀ A, A.IsSingleMember → z A = 0 ∧ z' A = 0)
    {act : TermConstituent γ t.label.ord_le hk → ℝ≥0∞} {w} {Eα Eβ Eo x y : ℝ}
    (hR : VertexTotals hk F P c act w (Eα + Eβ) Eo) (hα : 0 ≤ Eα) (hβ : 0 ≤ Eβ)
    {p : StepGroup hk F P → ℝ≥0∞}
    (hp : ∀ A : StepGroup hk F P,
      ∑' g : {g : StepGroup hk F P // g.vertexSet = A.vertexSet}, p g ≤ ∏ v ∈ A.vertexSet, act v)
    (hz : ∀ A Δ, A.IsMadeAt (.inr Δ) → ENNReal.ofReal (pairNorm ℂ ρ (z A, z' A)) ≤
      ENNReal.ofReal (3 * Real.exp (c.ν * A.toInsertionGroup.size C.M)) * A.groupProduct τ (p A))
    (hy : 0 ≤ y) (hxy : x + y ≤ c.ν)
    (hsmall : 6 * Real.exp (2 * c.ν) / c.ν * sizeBoundTotal c.ν Eα Eβ Eo ≤ x) :
    (gas z).KP (fun A ↦ pairNorm ℂ ρ (z A, z' A) * Real.exp (y * A.toInsertionGroup.size C.M))
        (fun A ↦ x * A.toInsertionGroup.size C.M) ∧
      HasRootedSumBound c.ν (fun A ↦ pairNorm ℂ ρ (z A, z' A))
        (6 * Real.exp (2 * c.ν) / c.ν * sizeBoundTotal c.ν Eα Eβ Eo) := by
  have hν := c.ν_pos
  have hO := hR.dependent.nonneg ((C.pi (k + 1) hk).cubeOf 0)
  have hE := add_le_half_of_sizeBoundTotal_le hν c.ν_le_one hα hβ hO (by linarith)
  refine kp_gas_of_weightedSize_le_of_add_le hF z
    (S := fun A ↦ ENNReal.ofReal (pairNorm ℂ ρ (z A, z' A)))
    (fun A ↦ apply_nonneg _ _) ?_ (fun _ ↦ le_rfl) ?_ hxy hsmall ?_
  · intro A hA
    obtain ⟨hz₀, hz'₀⟩ := hsingle A hA
    simp [hz₀, hz'₀]
  · unfold sizeBoundTotal
    positivity
  · intro q
    have hθ (A : StepGroup hk F P) (_ : A.IsMadeAt q) :
        0 ≤ c.ν * A.toInsertionGroup.size C.M / 16 :=
      div_nonneg (mul_nonneg c.ν_pos.le (zero_le_one.trans (A.toInsertionGroup.one_le_size C.M)))
        (by norm_num)
    simpa only [add_zero, one_mul] using
      tsum_weightedSize_le_of_vertexTotals hF hP hγ hΛ hτ hR hα hβ hE hp hz
        (s := 0) (by norm_num) q (θ := fun _ ↦ 0) hθ

include hF hP hγ hΛ hτ in
/-- The case of `kp_gas_pair_of_vertexTotals_of_add_le` with the whole rate in the charge `ν σ` and
no extra weight, under the same assumptions. -/
theorem kp_gas_pair_of_vertexTotals (ρ : ℝ≥0) (z z' : StepGroup hk F P → ℂ)
    (hsingle : ∀ A, A.IsSingleMember → z A = 0 ∧ z' A = 0)
    {act : TermConstituent γ t.label.ord_le hk → ℝ≥0∞} {w} {Eα Eβ Eo : ℝ}
    (hR : VertexTotals hk F P c act w (Eα + Eβ) Eo) (hα : 0 ≤ Eα) (hβ : 0 ≤ Eβ)
    {p : StepGroup hk F P → ℝ≥0∞}
    (hp : ∀ A : StepGroup hk F P,
      ∑' g : {g : StepGroup hk F P // g.vertexSet = A.vertexSet}, p g ≤ ∏ v ∈ A.vertexSet, act v)
    (hz : ∀ A Δ, A.IsMadeAt (.inr Δ) → ENNReal.ofReal (pairNorm ℂ ρ (z A, z' A)) ≤
      ENNReal.ofReal (3 * Real.exp (c.ν * A.toInsertionGroup.size C.M)) * A.groupProduct τ (p A))
    (hsmall : 6 * Real.exp (2 * c.ν) / c.ν * sizeBoundTotal c.ν Eα Eβ Eo ≤ c.ν) :
    (gas z).KP (fun A ↦ pairNorm ℂ ρ (z A, z' A)) (fun A ↦ c.ν * A.toInsertionGroup.size C.M) ∧
      HasRootedSumBound c.ν (fun A ↦ pairNorm ℂ ρ (z A, z' A))
        (6 * Real.exp (2 * c.ν) / c.ν * sizeBoundTotal c.ν Eα Eβ Eo) := by
  simpa using kp_gas_pair_of_vertexTotals_of_add_le hF hP hγ hΛ hτ ρ z z' hsingle hR hα hβ hp hz
    le_rfl (add_zero c.ν).le hsmall

end CoreLean.WilsonLoop.StepGroup
