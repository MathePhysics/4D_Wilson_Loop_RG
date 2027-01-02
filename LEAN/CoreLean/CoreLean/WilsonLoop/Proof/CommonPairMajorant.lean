module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.PairNorm
public import CoreLean.WilsonLoop.Proof.StepGroupRootCharge

/-!
# One majorant for ordinary and paired activities of the new groups

## Main statements

* `StepGroup.exists_isMadeAt_inr_iff` identifies the groups counted at some cube in
  [WL] `thm:size-bound`.
* `StepGroup.exists_common_pair_majorant` gives a single weight for the ordinary activities
  and all pairs at a root, with the Kotecký–Preiss condition and a rooted sum for this weight.

## Implementation notes

For a fixed cover and traversal, `partners A` can be the image of the compared clusters
whose readings contain `A`, under the map taking a cluster to the activity of the partner
of `A` in that cluster. Different clusters can give different partners. The ordinary
estimate is needed even when the image is empty.

The product bound is charged once per group on the first torus. We extend it by zero on
single old members, which the sum in `thm:size-bound` excludes. This lets the root set
include those members without charging them. The result is a bound on polymers, before
summing the compared clusters in `eq:root-bound-pair`.

## References

[WL] `eq:pair-norm`, `eq:group-product`, `eq:group-sup`, `thm:size-bound`,
`cor:production-bound`, `sec:assembly`, `eq:root-bound`, `eq:kp-condition`,
`lem:locality`, `prop:torus-consistency`(iii), `eq:root-bound-pair`.
-/

public section

open scoped ENNReal NNReal

namespace CoreLean.WilsonLoop.StepGroup

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k + 1 ≤ C.k} {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k}
  {d : κ → ℕ} {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk).Idx)}

/-- A group is counted at some cube in [WL] `eq:size-bound-new` exactly when it does
not consist of a single old member. -/
theorem exists_isMadeAt_inr_iff [Finite κ] (A : StepGroup hk F P) :
    (∃ Δ, A.IsMadeAt (.inr Δ)) ↔ ¬ A.IsSingleMember := by
  constructor
  · rintro ⟨Δ, hΔ⟩
    exact hΔ.1
  · intro hA
    obtain ⟨Δ, hΔ⟩ := A.toInsertionGroup.domain_nonempty
    exact ⟨Δ, (isSingleMember_or_isMadeAt hΔ).resolve_left hA⟩

variable [Fintype κ] {Λ : ℝ} {c : DressedLoopConstants Λ} {π : ∀ i, UnitaryRep G (d i)}
  {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {r : ℕ}

/-- **A common majorant for the new flat activities** ([WL] `prop:torus-consistency`(iii),
the count leading to `eq:root-bound-pair`). For each group the same weight bounds the
ordinary norm and every specified pair norm. In `eq:pair-norm`, the weight `ρ` on the
difference is `exp (ι_{T,k} / (16 M))` at step `k`. Here any `ρ ≥ 0` is allowed.
With charge `a° = (ν / 32) σ`, the weight
times `exp a°` satisfies `eq:kp-condition`. Its sum with the second factor `exp a°` at
any cube or traversal is at most `2 (exp (2ν) / ν) R`, as in the first bound of
`eq:root-bound`.

For the reference gas the following inputs are assumed here.
* The dressed form and loop geometry are expected from `def:dressed-loop` at the preceding
  step and `lem:stopping-index`.
* Nonnegative rates are expected from `def:dressed-loop`. The nonnegative total `R` and
  product bound `B` with cube estimate `hB` are expected from `thm:size-bound` with the
  count for pairs in `prop:torus-consistency`.
* The restriction to new groups on both sides in `hs` is expected from `sec:assembly`
  and preservation of the species under `lem:locality`.
* The two comparisons in `hb` are expected by evaluating `eq:group-sup` and its paired
  version at the reference data, as in `cor:production-bound` and `prop:torus-consistency`.
* The smallness `hsmall` is expected from `cor:production-bound` and `eq:amplitude-bound`. -/
theorem exists_common_pair_majorant (hF : F.IsDressed π c b a hG)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ r)
    (z : StepGroup hk F P → ℂ) (partners : StepGroup hk F P → Set ℂ) (ρ : ℝ≥0)
    {ν νe R : ℝ} {B : StepGroup hk F P → ℝ}
    (hν : 0 ≤ ν) (hνe : 0 ≤ νe) (hR : 0 ≤ R)
    (hBn : ∀ A, 0 ≤ B A) (hB : SizeBound ν νe R B)
    (hs : ∀ A, A.IsSingleMember → z A = 0 ∧ ∀ y ∈ partners A, y = 0)
    (hb : ∀ A Δ, A.IsMadeAt (.inr Δ) →
      ‖z A‖ₑ ≤ ENNReal.ofReal (B A) ∧
        ∀ y ∈ partners A, ENNReal.ofReal (pairNorm ℂ ρ (z A, y)) ≤ ENNReal.ofReal (B A))
    (hsmall : Real.exp (2 * ν) / ν * R ≤ ν / 32) :
    ∃ w : StepGroup hk F P → ℝ, (∀ A, ‖z A‖ ≤ w A) ∧
      (∀ A, ∀ y ∈ partners A, pairNorm ℂ ρ (z A, y) ≤ w A) ∧
      (gas z).KP (fun A ↦ w A * Real.exp (ν / 32 * A.toInsertionGroup.size C.M))
        (fun A ↦ ν / 32 * A.toInsertionGroup.size C.M) ∧
      ∀ p (U : Set (StepGroup hk F P)), (∀ A ∈ U, A.IsSingleMember ∨ A.IsMadeAt p) →
        ∃ v ≤ 2 * (Real.exp (2 * ν) / ν * R), HasSum (fun A : U ↦
          w A * Real.exp (ν / 32 * A.1.toInsertionGroup.size C.M +
            ν / 32 * A.1.toInsertionGroup.size C.M)) v := by
  classical
  let w (A : StepGroup hk F P) := if A.IsSingleMember then 0 else B A
  have hsingle (A : StepGroup hk F P) (hA : A.IsSingleMember) : w A = 0 := ite_eq_left hA
  have hnew (A : StepGroup hk F P) (hA : ¬ A.IsSingleMember) : w A = B A := ite_eq_right hA
  have hpoint (A : StepGroup hk F P) :
      ‖z A‖ ≤ w A ∧ ∀ y ∈ partners A, pairNorm ℂ ρ (z A, y) ≤ w A := by
    by_cases hA : A.IsSingleMember
    · obtain ⟨hz, hy⟩ := hs A hA
      rw [hsingle A hA, hz, norm_zero]
      refine ⟨le_rfl, fun y h ↦ ?_⟩
      simp [hy y h]
    · obtain ⟨Δ, hΔ⟩ := A.exists_isMadeAt_inr_iff.mpr hA
      obtain ⟨hz, hy⟩ := hb A Δ hΔ
      rw [hnew A hA, ← ENNReal.ofReal_le_ofReal_iff (hBn A), ofReal_norm]
      exact ⟨hz, fun y h ↦ (ENNReal.ofReal_le_ofReal_iff (hBn A)).mp (hy y h)⟩
  refine ⟨w, fun A ↦ (hpoint A).1, fun A ↦ (hpoint A).2, ?_⟩
  exact kp_and_hasSum_of_sizeBound hF hγ z hν hνe hR hB
    (fun A ↦ (norm_nonneg _).trans (hpoint A).1) hsingle
    (fun A _ hA ↦ (hnew A hA.1).le) hsmall

end CoreLean.WilsonLoop.StepGroup
