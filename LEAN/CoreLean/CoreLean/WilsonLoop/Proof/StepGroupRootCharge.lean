module

public import CoreLean.WilsonLoop.Proof.StepGroupKP
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.Indicator

/-!
# The Kotecký–Preiss condition and the rooted sum from one size bound

## Main statements

* `StepGroup.exists_hasSum_of_tsum_cube_le` bounds the sum over the groups made at a cube or a
  traversal by twice a bound at every cube.
* `StepGroup.kp_and_hasSum_of_sizeBound` gives, for one weight `w` and the charge
  `a° = (ν / 32) σ`, the condition `eq:kp-condition` and the first bound of `eq:root-bound`.

## Implementation notes

The weight `w` is any nonnegative function which the product bound dominates. It need not be the
norm of the activity: a common majorant of the activities on two tori is allowed, and the gas
enters the conclusion only through its incompatibility. The two conclusions have the form of the
hypotheses of `TorusGasSequence.rootBounded_of_KP_root` with both charges equal to `a°`.

A group consisting of a single old member need not meet the cubes which cover a traversal. Its
weight is zero, so it may belong to the set of roots.

## References

[WL] `lem:group-covering`, `thm:size-bound`, `eq:size-bound-new`, `cor:production-bound`,
`lem:root-bound`, `eq:root-bound`, `eq:kp-condition`, `prop:torus-consistency`,
`eq:root-bound-pair`.
-/

public section

open Finset

namespace CoreLean.WilsonLoop.StepGroup

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k + 1 ≤ C.k} {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k}
  {d : κ → ℕ} {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk).Idx)}
  {Λ : ℝ}

/-- **From cubes to roots** ([WL] `cor:production-bound`, the factor two for a traversal). Let
`f ≥ 0` vanish on the groups consisting of a single old member, and let its sum over the groups
with a given cube in the domain be at most `E`, for every cube. Then `f` has a sum at most `2 E`
over any set of groups which are made at a fixed cube or traversal `p` or are single old
members. -/
theorem exists_hasSum_of_tsum_cube_le [Finite κ] {m : ℕ} [NeZero m]
    {h : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {r : ℕ}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m h ℓ Λ r) {f : StepGroup hk F P → ℝ} {E : ℝ}
    (hf : ∀ A, 0 ≤ f A) (hsingle : ∀ A, A.IsSingleMember → f A = 0) (hE0 : 0 ≤ E)
    (hE : ∀ Δ, ∑' A : StepGroup hk F P, {A | Δ ∈ A.toInsertionGroup.domain}.indicator
      (fun A ↦ ENNReal.ofReal (f A)) A ≤ ENNReal.ofReal E)
    (p : (κ × ℕ) ⊕ (C.pi (k + 1) hk).Idx) {U : Set (StepGroup hk F P)}
    (hU : ∀ A ∈ U, A.IsSingleMember ∨ A.IsMadeAt p) :
    ∃ z ≤ 2 * E, HasSum (fun A : U ↦ f A) z := by
  -- single old members do not contribute
  have hmade : U.indicator (fun A ↦ ENNReal.ofReal (f A)) ≤
      {A : StepGroup hk F P | A.IsMadeAt p}.indicator fun A ↦ ENNReal.ofReal (f A) := by
    refine Set.indicator_le fun A hA ↦ ?_
    rcases hU A hA with hs | hp
    · simp [hsingle A hs]
    · rw [Set.indicator_of_mem (s := {A : StepGroup hk F P | A.IsMadeAt p}) hp]
  have hsum : ∑' A : U, ENNReal.ofReal (f A) ≤ ENNReal.ofReal (2 * E) := calc
    _ = ∑' A, U.indicator (fun A ↦ ENNReal.ofReal (f A)) A := tsum_subtype U _
    _ ≤ ∑' A, {A | A.IsMadeAt p}.indicator (fun A ↦ ENNReal.ofReal (f A)) A :=
      tsum_le_tsum hmade
    _ ≤ 2 * ENNReal.ofReal E := by
      refine tsum_indicator_isMadeAt_le_two_mul hγ (fun Δ ↦ le_trans (tsum_le_tsum ?_) (hE Δ)) p
      exact Set.indicator_le_indicator_of_subset (fun A hA ↦ hA.2) fun _ ↦ zero_le
    _ = ENNReal.ofReal (2 * E) := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  exact ⟨_, ENNReal.tsum_le_of_tsum_ofReal_le (fun A : U ↦ hf A) (by positivity) hsum,
    (ENNReal.summable_of_tsum_ofReal_ne_top (fun A : U ↦ hf A)
      (hsum.trans_lt ENNReal.ofReal_lt_top).ne).hasSum⟩

variable {π : ∀ i, UnitaryRep G (d i)} {c : DressedLoopConstants Λ}
  {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}

/-- **Kotecký–Preiss and the rooted sum for one weight** ([WL] `lem:root-bound`: `eq:kp-condition`
and the first bound of `eq:root-bound`), with the charge `a° = (ν / 32) σ` and
`2 exp(2ν) / ν · R` in place of `C_{S'} 𝔞_{k+1}`. The rooted sum is over any set of groups which
are made at a fixed cube or traversal `p` or are single old members.

The following are assumed here. The estimate `hB` of the products is expected from
`thm:size-bound`, the comparison `hact` of the weight with the products from
`cor:production-bound`, and the vanishing `hsingle` on single old members from `sec:assembly`.
The smallness `hsmall` of the total is expected from `eq:amplitude-bound` and
`cor:production-bound`; for `ν > 0` it says `R ≤ ν² / (32 exp(2ν))`. The weight is not compared
with the activity `act`, which a user of the cluster expansion must do. -/
theorem kp_and_hasSum_of_sizeBound [Fintype κ] (hF : F.IsDressed π c b a hG)
    {m : ℕ} [NeZero m] {h : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {r : ℕ}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m h ℓ Λ r)
    (act : StepGroup hk F P → ℂ) {ν νe R : ℝ} {B w : StepGroup hk F P → ℝ}
    (hν : 0 ≤ ν) (hνe : 0 ≤ νe) (hR : 0 ≤ R) (hB : SizeBound ν νe R B)
    (hw : ∀ A, 0 ≤ w A) (hsingle : ∀ A, A.IsSingleMember → w A = 0)
    (hact : ∀ A Δ, A.IsMadeAt (.inr Δ) → w A ≤ B A)
    (hsmall : Real.exp (2 * ν) / ν * R ≤ ν / 32) :
    (gas act).KP (fun A ↦ w A * Real.exp (ν / 32 * A.toInsertionGroup.size C.M))
      (fun A ↦ ν / 32 * A.toInsertionGroup.size C.M) ∧
    ∀ p (U : Set (StepGroup hk F P)), (∀ A ∈ U, A.IsSingleMember ∨ A.IsMadeAt p) →
      ∃ z ≤ 2 * (Real.exp (2 * ν) / ν * R), HasSum (fun A : U ↦
        w A * Real.exp (ν / 32 * A.1.toInsertionGroup.size C.M +
          ν / 32 * A.1.toInsertionGroup.size C.M)) z := by
  refine ⟨kp_gas_weight_of_sizeBound hF act hν hνe hB hw hsingle hact hsmall, fun p U hU ↦ ?_⟩
  have hE0 : 0 ≤ Real.exp (2 * ν) / ν * R := by positivity
  -- the cube estimate with the doubled charge
  have hcube (Δ : (C.pi (k + 1) hk).Idx) :=
    (tsum_indicator_mul_exp_le_tsum_weightedSize_of_le (ρ := ν / 32 + ν / 32)
      (by linarith only [hν]) hνe (.inr Δ) {A | Δ ∈ A.toInsertionGroup.domain}
      (fun _ ↦ isSingleMember_or_isMadeAt) hsingle
      fun A hA ↦ ENNReal.ofReal_le_ofReal (hact A Δ hA)).trans (hB Δ)
  simp only [add_mul] at hcube
  exact exists_hasSum_of_tsum_cube_le hγ (fun A ↦ mul_nonneg (hw A) (Real.exp_pos _).le)
    (fun A hA ↦ by simp [hsingle A hA]) hE0 hcube p hU

end CoreLean.WilsonLoop.StepGroup
