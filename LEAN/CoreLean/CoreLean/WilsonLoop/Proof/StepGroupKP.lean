module

public import CoreLean.WilsonLoop.Cluster.RootedKP
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.Indicator
public import CoreLean.WilsonLoop.Proof.ProductionBound
public import CoreLean.WilsonLoop.Proof.StepGroupGas

/-!
# The Kotecký–Preiss condition for the groups of a step

## Main statements

* `StepGroup.kp_gas` deduces the condition from a bound at each cube.
* `StepGroup.tsum_indicator_mul_exp_le_tsum_weightedSize_of_le` compares the size weight at a
  free rate with the production weight, at a cube or a traversal.
* `StepGroup.tsum_norm_activity_mul_exp_le_of_sizeBound` gives the cube estimate with
  the doubled exponent from the product bound for the groups made at the step.
* `StepGroup.kp_gas_of_tsum_weightedSize_le` has two rates, for the charge and for an extra weight.
* `StepGroup.kp_gas_weight_of_sizeBound` takes both equal to `a° = (ν / 32) σ` as in [WL], and
  `StepGroup.kp_gas_of_sizeBound` is its case of the norm of the activity.

## Implementation notes

Incompatible groups share a cube by `StepGroup.not_disjoint_domain_of_incompatible`. Thus
the domain itself covers all contacts. The factor `81 M` for touching cubes in [WL] can be
replaced by one. The product estimate omits groups consisting of a single old member, so
we require their activities to vanish when passing from that estimate to the gas.

## References

[WL] `lem:group-covering`(v), `thm:size-bound`, `cor:production-bound`, `lem:root-bound`,
`eq:root-bound`, `eq:kp-condition`, `sec:assembly`.
-/

public section

open Finset
open scoped ENNReal

namespace CoreLean.WilsonLoop.StepGroup

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk' : k + 1 ≤ C.k} {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k}
  {d : κ → ℕ} {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk').Idx)}
  {Λ : ℝ} {π : ∀ i, UnitaryRep G (d i)} {c : DressedLoopConstants Λ}
  {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}

/-- **Kotecký–Preiss for the groups of the step** ([WL] `eq:kp-condition`). The cube
bound `hE` is assumed here (expected from `cor:production-bound` for the reference gas).
By `lem:group-covering`(v) in its common-cube form, `E ≤ ρ` suffices. -/
theorem kp_gas [Fintype κ] (hF : F.IsDressed π c b a hG) (act : StepGroup hk' F P → ℂ)
    {w : StepGroup hk' F P → ℝ} {ρ E : ℝ} (hw : ∀ A, 0 ≤ w A) (hE0 : 0 ≤ E)
    (hE : ∀ Δ, ∑' A : StepGroup hk' F P, {A | Δ ∈ A.toInsertionGroup.domain}.indicator
      (fun A ↦ ENNReal.ofReal (w A * Real.exp (ρ * A.toInsertionGroup.size C.M))) A ≤
        ENNReal.ofReal E) (hρ : E ≤ ρ) :
    (gas act).KP w (fun A ↦ ρ * A.toInsertionGroup.size C.M) := by
  simp only [← _root_.tsum_subtype] at hE
  refine (gas act).kp_of_roots (fun A ↦ A.toInsertionGroup.domain) (fun Δ ↦ {Δ})
    (E := E) (n := 1) hw (by simp) ?_ ?_ ?_ ?_
  · intro A B hBA
    obtain ⟨Δ, hB, hA⟩ := not_disjoint_iff.mp
      (not_disjoint_domain_of_incompatible hF ((gas_incompatible act).mp hBA))
    exact ⟨Δ, hA, Δ, mem_singleton_self _, hB⟩
  · intro Δ
    refine ENNReal.summable_of_tsum_ofReal_ne_top ?_ ((hE Δ).trans_lt ENNReal.ofReal_lt_top).ne
    exact fun A ↦ mul_nonneg (hw A) (Real.exp_pos _).le
  · intro Δ
    refine ENNReal.tsum_le_of_tsum_ofReal_le ?_ hE0 (hE Δ)
    exact fun A ↦ mul_nonneg (hw A) (Real.exp_pos _).le
  · intro A
    rw [one_mul, mul_comm]
    exact mul_le_mul hρ (A.toInsertionGroup.card_domain_le_size C.M)
      (Nat.cast_nonneg _) (hE0.trans hρ)

/-- The comparison in [WL] `lem:root-bound` at one cube or traversal, with a free rate `ρ ≤ ν`.
The size weight alone is covered by the production weight, since the domain has at least one
cube. Vanishing on single members and domination at the root are assumed here (expected from
`sec:assembly` and `cor:production-bound`). -/
theorem tsum_indicator_mul_exp_le_tsum_weightedSize_of_le [Finite κ] {ρ ν νe : ℝ} (hρ : ρ ≤ ν)
    (hνe : 0 ≤ νe) {w : StepGroup hk' F P → ℝ} {S : StepGroup hk' F P → ℝ≥0∞}
    (q : (κ × ℕ) ⊕ (C.pi (k + 1) hk').Idx) (𝒮 : Set (StepGroup hk' F P))
    (h𝒮 : ∀ A ∈ 𝒮, A.IsSingleMember ∨ A.IsMadeAt q)
    (hsingle : ∀ A, A.IsSingleMember → w A = 0)
    (hwS : ∀ A, A.IsMadeAt q → ENNReal.ofReal (w A) ≤ S A) :
    ∑' A, 𝒮.indicator
      (fun A ↦ ENNReal.ofReal (w A * Real.exp (ρ * A.toInsertionGroup.size C.M))) A ≤
      ∑' A : StepGroup hk' F P, {A | A.IsMadeAt q}.indicator
        (fun A ↦ A.weightedSize 0 ν νe (S A)) A := by
  refine tsum_le_tsum (Set.indicator_le fun A hA ↦ ?_)
  rcases h𝒮 A hA with hs | hm
  · simp [hsingle A hs]
  rw [Set.indicator_of_mem (s := {A : StepGroup hk' F P | A.IsMadeAt q}) hm,
    weightedSize, zero_add, mul_comm (w A), ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (hwS A hm)
  have hσ := zero_le_one.trans (A.toInsertionGroup.one_le_size C.M)
  have hcard : (1 : ℝ) ≤ #A.toInsertionGroup.domain := by
    exact_mod_cast A.toInsertionGroup.domain_nonempty.card_pos
  refine le_trans (Real.exp_le_exp.mpr ?_) (le_mul_of_one_le_right (Real.exp_pos _).le hcard)
  exact (mul_le_mul_of_nonneg_right hρ hσ).trans
    (le_add_of_nonneg_right (mul_nonneg hνe (A.toInsertionGroup.extent_nonneg _ _)))

/-- The cube version of the first bound of [WL] `eq:root-bound`, with the right side
of `eq:size-bound-new`. The cube estimate `hB` is assumed here (expected from
`thm:size-bound`). We assume `hact`, the comparison with the product before subtraction
(expected from `eq:group-sup` as in the proof of `cor:production-bound`), and `hsingle`,
vanishing on carried groups (expected from `prop:rooted-sums`(iii) and `sec:assembly`).
The argument works for any rate with `2 ρ ≤ (5 / 2) ν`. -/
theorem tsum_norm_activity_mul_exp_le_of_sizeBound [Finite κ] (act : StepGroup hk' F P → ℂ)
    {ν νe R ρ : ℝ} {B : StepGroup hk' F P → ℝ} (hνe : 0 ≤ νe) (hρ : 2 * ρ ≤ 5 / 2 * ν)
    (hB : SizeBound ν νe R B) (hsingle : ∀ A, A.IsSingleMember → act A = 0)
    (hact : ∀ A Δ, A.IsMadeAt (.inr Δ) → ‖act A‖ ≤ B A) (Δ : (C.pi (k + 1) hk').Idx) :
    ∑' A : StepGroup hk' F P, {A | Δ ∈ A.toInsertionGroup.domain}.indicator
      (fun A ↦ ENNReal.ofReal (‖act A‖ * Real.exp (2 * (ρ * A.toInsertionGroup.size C.M)))) A ≤
        ENNReal.ofReal (Real.exp (2 * ν) / ν * R) := by
  simp only [← mul_assoc (2 : ℝ)]
  exact (tsum_indicator_mul_exp_le_tsum_weightedSize_of_le hρ hνe (.inr Δ) _
    (fun _ ↦ isSingleMember_or_isMadeAt) (fun A hA ↦ by simp [hsingle A hA])
    fun A hA ↦ ENNReal.ofReal_le_ofReal (hact A Δ hA)).trans (hB Δ)

/-- **Kotecký–Preiss with two rates** ([WL] `lem:root-bound`, `eq:kp-condition`). The production
weight at rate `ν` is shared between the charge `x σ` and an extra weight `exp (y σ)` of the
majorant, which the cluster bounds keep; [WL] takes both equal to `a° = (ν / 32) σ`.
The activity `act` enters only through the incompatibility of the groups, and is not compared
with the majorant `w`. Domination by the sizes `S` and their cube bound are assumed here
(expected from `cor:production-bound`), as are vanishing on single members (expected from
`sec:assembly`) and smallness of the bound (expected from `eq:amplitude-bound` and
`cor:production-bound`). -/
theorem kp_gas_of_tsum_weightedSize_le [Fintype κ] (hF : F.IsDressed π c b a hG)
    (act : StepGroup hk' F P → ℂ) {w : StepGroup hk' F P → ℝ} {S : StepGroup hk' F P → ℝ≥0∞}
    {ν νe E x y : ℝ} (hνe : 0 ≤ νe) (hw : ∀ A, 0 ≤ w A)
    (hsingle : ∀ A, A.IsSingleMember → w A = 0)
    (hwS : ∀ A Δ, A.IsMadeAt (.inr Δ) → ENNReal.ofReal (w A) ≤ S A)
    (hE0 : 0 ≤ E) (hxy : x + y ≤ ν) (hE : E ≤ x)
    (hS : ∀ Δ, ∑' A : StepGroup hk' F P, {A | A.IsMadeAt (.inr Δ)}.indicator
      (fun A ↦ A.weightedSize 0 ν νe (S A)) A ≤ ENNReal.ofReal E) :
    (gas act).KP (fun A ↦ w A * Real.exp (y * A.toInsertionGroup.size C.M))
      (fun A ↦ x * A.toInsertionGroup.size C.M) := by
  refine kp_gas hF act (fun A ↦ mul_nonneg (hw A) (Real.exp_pos _).le) hE0 (fun Δ ↦ ?_) hE
  simp only [mul_assoc, ← Real.exp_add, ← add_mul]
  exact (tsum_indicator_mul_exp_le_tsum_weightedSize_of_le ((add_comm y x).trans_le hxy) hνe
    (.inr Δ) _ (fun _ ↦ isSingleMember_or_isMadeAt) hsingle fun A hA ↦ hwS A Δ hA).trans (hS Δ)

/-- **Kotecký–Preiss at the reference charge for a majorant** ([WL] `lem:root-bound`,
`eq:kp-condition`), with the charge and the extra weight of [WL]. The hypotheses are those of
`kp_gas_of_sizeBound`, for a weight `w ≥ 0` in place of the norm of the activity. -/
theorem kp_gas_weight_of_sizeBound [Fintype κ] (hF : F.IsDressed π c b a hG)
    (act : StepGroup hk' F P → ℂ) {ν νe R : ℝ} {B w : StepGroup hk' F P → ℝ}
    (hν : 0 ≤ ν) (hνe : 0 ≤ νe) (hB : SizeBound ν νe R B) (hw : ∀ A, 0 ≤ w A)
    (hsingle : ∀ A, A.IsSingleMember → w A = 0)
    (hwB : ∀ A Δ, A.IsMadeAt (.inr Δ) → w A ≤ B A)
    (hsmall : Real.exp (2 * ν) / ν * R ≤ ν / 32) :
    (gas act).KP (fun A ↦ w A * Real.exp (ν / 32 * A.toInsertionGroup.size C.M))
      (fun A ↦ ν / 32 * A.toInsertionGroup.size C.M) :=
  kp_gas_of_tsum_weightedSize_le hF act (ν := 5 / 2 * ν) hνe hw hsingle
    (fun A Δ hA ↦ ENNReal.ofReal_le_ofReal (hwB A Δ hA)) (by positivity)
    (by linarith only [hν]) le_rfl fun Δ ↦ (hB Δ).trans (ENNReal.ofReal_le_ofReal hsmall)

/-- **Kotecký–Preiss at the reference charge** ([WL] `lem:root-bound`, `eq:kp-condition`).
As in the cube estimate, we assume `hB` (expected from `thm:size-bound`), `hact` (expected
from `eq:group-sup` in the proof of `cor:production-bound`) and `hsingle` (expected from
`prop:rooted-sums`(iii) and `sec:assembly`).
Smallness of the cube total is assumed here (expected from `eq:amplitude-bound` and
`cor:production-bound`). The second factor `exp a°` comes from the KP condition itself. -/
theorem kp_gas_of_sizeBound [Fintype κ] (hF : F.IsDressed π c b a hG)
    (act : StepGroup hk' F P → ℂ) {ν νe R : ℝ} {B : StepGroup hk' F P → ℝ}
    (hν : 0 ≤ ν) (hνe : 0 ≤ νe) (hB : SizeBound ν νe R B)
    (hsingle : ∀ A, A.IsSingleMember → act A = 0)
    (hact : ∀ A Δ, A.IsMadeAt (.inr Δ) → ‖act A‖ ≤ B A)
    (hsmall : Real.exp (2 * ν) / ν * R ≤ ν / 32) :
    (gas act).KP (fun A ↦ ‖act A‖ * Real.exp (ν / 32 * A.toInsertionGroup.size C.M))
      (fun A ↦ ν / 32 * A.toInsertionGroup.size C.M) :=
  kp_gas_weight_of_sizeBound hF act hν hνe hB (fun _ ↦ norm_nonneg _)
    (fun A hA ↦ by simp [hsingle A hA]) hact hsmall

end CoreLean.WilsonLoop.StepGroup
