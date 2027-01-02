module

public import CoreLean.WilsonLoop.Proof.CommonPairMajorant
public import CoreLean.WilsonLoop.Proof.StepGroupPairKP
import CoreLean.WilsonLoop.Proof.AmplitudeStopping
import CoreLean.WilsonLoop.Proof.CubeSystem

/-!
# The root bound of the step groups with the amplitude of the step

## Main statements

Three forms of the Kotecký–Preiss condition `eq:kp-condition` of [WL] `lem:root-bound` for the
groups of a step, each with the first bound of `eq:root-bound`. The rooted bound `C_{S'} 𝔞_{k+1}`
and the smallness condition `2592 M C_{S'} 𝔞_{k+1} ≤ ν` are those of the source. The cluster bound
of `eq:root-bound` and the tail `eq:cluster-tail` are not proved here.

* `StepGroup.kp_gas_pair_of_vertexTotals_of_amplitude_le` for pairs of activities, from the totals
  at the vertices;
* `StepGroup.kp_and_hasSum_of_amplitude_le` for one weight, from a size bound;
* `StepGroup.exists_common_pair_majorant_of_amplitude_le` for a common majorant of the ordinary
  activity and its partners.

## Implementation notes

The estimates are proved elsewhere with the smallness of the total as a hypothesis. Here it is
derived from the bound `(3/2) C_{S'} ρ_{k+1}` of `cor:production-bound`, from
`2 ρ_{k+1} ≤ 𝔞_{k+1}` and from the condition on the amplitude.

## References

[WL] `lem:root-bound`, `eq:root-bound`, `eq:kp-condition`, `eq:amplitude`, `eq:amplitude-bound`,
`cor:production-bound`, `thm:size-bound`, `prop:torus-consistency`(iii), `eq:root-bound-pair`.
-/

public section

open scoped ENNReal NNReal

namespace CoreLean.WilsonLoop.StepGroup

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {k : ℕ}
  {hk : k + 1 ≤ C.k} {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk).Idx)}

/-- The arithmetic of [WL] `lem:root-bound` in the normalisation of `kp_and_hasSum_of_sizeBound`:
the bound of `eq:size-bound` by `(3/2) C_{S'} ρ_{k+1}` and `2592 M C_{S'} 𝔞_{k+1} ≤ ν` give the
smallness of the count at a cube and the bound `C_{S'} 𝔞_{k+1}` of the rooted sum. -/
private theorem size_le_of_amplitude_le {ν M R S ρ' 𝔞 : ℝ} (hν : 0 < ν) (hM : 1 ≤ M) (hR : 0 ≤ R)
    (hS : 0 ≤ S) (hprod : 6 * Real.exp (2 * ν) / ν * R ≤ 3 / 2 * S * ρ')
    (hρ' : 0 ≤ ρ') (h𝔞 : 2 * ρ' ≤ 𝔞) (hsmall : 2592 * M * S * 𝔞 ≤ ν) :
    Real.exp (2 * ν) / ν * R ≤ ν / 32 ∧ 2 * (Real.exp (2 * ν) / ν * R) ≤ S * 𝔞 := by
  have hle := le_mul_amplitude_of_le_three_halves_mul hS hρ' hprod h𝔞
  have hx := le_div_of_mul_amplitude_le hM (mul_nonneg hS (by linarith)) hle hsmall
  have hX : 0 ≤ Real.exp (2 * ν) / ν * R := by positivity
  have h6 : 6 * Real.exp (2 * ν) / ν * R = 6 * (Real.exp (2 * ν) / ν * R) := by ring
  constructor <;> linarith

/-- A rooted sum bound may be increased. -/
theorem HasRootedSumBound.mono [Finite κ] {ν E E' : ℝ} {h : StepGroup hk F P → ℝ}
    (hE : HasRootedSumBound ν h E) (hEE' : E ≤ E') : HasRootedSumBound ν h E' :=
  fun q 𝒮 h𝒮 ↦ ⟨(hE q 𝒮 h𝒮).1, (hE q 𝒮 h𝒮).2.trans hEE'⟩

variable [Fintype κ] {Λ : ℝ} {π : ∀ i, UnitaryRep G (d i)}
  {c : DressedLoopConstants Λ} {b : DressedLoopBounds}
  {a : ℂ} {hG : G.LieInput} {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size}
  {ℓ : κ → Loop m} {r : ℕ}

/-- **The group estimates for [WL] `eq:root-bound-pair` with the source's smallness**:
`kp_gas_pair_of_vertexTotals_of_add_le` at both rates `ν / 32`, where the smallness of the total is
derived from `2592 M C_{S'} 𝔞_{k+1} ≤ ν` and the bound `(3/2) C_{S'} ρ_{k+1}` of the right side of
`eq:size-bound`. The rooted sums are at most `C_{S'} 𝔞_{k+1}`, as in `eq:root-bound`. Here `S`, `ρ'`
and `𝔞` stand for `C_{S'}`, `ρ_{k+1}` and `𝔞_{k+1}`.

The numerical hypotheses are assumed here: `hprod` is expected from `cor:production-bound`,
`h𝔞` from `eq:amplitude`, and `hsmall` from `eq:amplitude-bound` for small coupling. Below one
stopping bound, `exists_stoppingCouplingBound_rootBound` proves `hsmall`, and `hprod` at the totals
of `eq:rooted-totals`.
The other hypotheses are those of the cited theorem and are assumed here as there. -/
theorem kp_gas_pair_of_vertexTotals_of_amplitude_le (hF : F.IsDressed π c b a hG)
    (hP : ∀ Z ∈ P, Cubes.IsConn Z) (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ r) {τ : ℝ}
    (hΛ : 2 ≤ Λ) (hτ : τ ≤ c.ν / C.M) (ρ : ℝ≥0) (z z' : StepGroup hk F P → ℂ)
    (hsingle : ∀ A, A.IsSingleMember → z A = 0 ∧ z' A = 0)
    {act : TermConstituent γ t.label.ord_le hk → ℝ≥0∞} {w} {Eα Eβ Eo : ℝ}
    (hR : VertexTotals hk F P c act w (Eα + Eβ) Eo) (hα : 0 ≤ Eα) (hβ : 0 ≤ Eβ)
    {p : StepGroup hk F P → ℝ≥0∞}
    (hp : ∀ A : StepGroup hk F P,
      ∑' g : {g : StepGroup hk F P // g.vertexSet = A.vertexSet}, p g ≤ ∏ v ∈ A.vertexSet, act v)
    (hz : ∀ A Δ, A.IsMadeAt (.inr Δ) → ENNReal.ofReal (pairNorm ℂ ρ (z A, z' A)) ≤
      ENNReal.ofReal (3 * Real.exp (c.ν * A.toInsertionGroup.size C.M)) * A.groupProduct τ (p A))
    {S ρ' 𝔞 : ℝ} (hS : 0 ≤ S)
    (hprod : 6 * Real.exp (2 * c.ν) / c.ν * sizeBoundTotal c.ν Eα Eβ Eo ≤ 3 / 2 * S * ρ')
    (hρ' : 0 ≤ ρ') (h𝔞 : 2 * ρ' ≤ 𝔞) (hsmall : 2592 * C.M * S * 𝔞 ≤ c.ν) :
    (gas z).KP
        (fun A ↦ pairNorm ℂ ρ (z A, z' A) * Real.exp (c.ν / 32 * A.toInsertionGroup.size C.M))
        (fun A ↦ c.ν / 32 * A.toInsertionGroup.size C.M) ∧
      HasRootedSumBound c.ν (fun A ↦ pairNorm ℂ ρ (z A, z' A)) (S * 𝔞) := by
  have hν := c.ν_pos
  have hle := le_mul_amplitude_of_le_three_halves_mul hS hρ' hprod h𝔞
  have hx := le_div_of_mul_amplitude_le (Nat.one_le_cast.2 C.M_pos)
    (mul_nonneg hS (by linarith)) hle hsmall
  obtain ⟨hkp, hroot⟩ := kp_gas_pair_of_vertexTotals_of_add_le hF hP hγ hΛ hτ ρ z z' hsingle hR
    hα hβ hp hz (x := c.ν / 32) (y := c.ν / 32) (by positivity) (by linarith) hx
  exact ⟨hkp, hroot.mono hle⟩

/-- **Kotecký–Preiss and the rooted sum for one weight, with the source's smallness** ([WL]
`lem:root-bound`: `eq:kp-condition` and the first bound of `eq:root-bound`).
This is `kp_and_hasSum_of_sizeBound` with the rooted sum bounded by `C_{S'} 𝔞_{k+1}` and the
smallness of the total `R` derived from `2592 M C_{S'} 𝔞_{k+1} ≤ ν` and the bound
`(3/2) C_{S'} ρ_{k+1}` of `cor:production-bound`. Here `S`, `ρ'` and `𝔞` stand for `C_{S'}`,
`ρ_{k+1}` and `𝔞_{k+1}`.

The numerical hypotheses are assumed here: `hprod` is expected from `cor:production-bound`,
`h𝔞` from `eq:amplitude`, and `hsmall` from `eq:amplitude-bound` for small coupling. Below one
stopping bound, `exists_stoppingCouplingBound_rootBound` proves `hsmall`, and `hprod` at the totals
of `eq:rooted-totals`.
The other hypotheses are those of the cited theorem and are assumed here as there. -/
theorem kp_and_hasSum_of_amplitude_le (hF : F.IsDressed π c b a hG)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ r)
    (act : StepGroup hk F P → ℂ) {ν νe R : ℝ} {B w : StepGroup hk F P → ℝ}
    (hν : 0 < ν) (hνe : 0 ≤ νe) (hR : 0 ≤ R) (hB : SizeBound ν νe R B)
    (hw : ∀ A, 0 ≤ w A) (hsingle : ∀ A, A.IsSingleMember → w A = 0)
    (hact : ∀ A Δ, A.IsMadeAt (.inr Δ) → w A ≤ B A)
    {S ρ' 𝔞 : ℝ} (hS : 0 ≤ S)
    (hprod : 6 * Real.exp (2 * ν) / ν * R ≤ 3 / 2 * S * ρ')
    (hρ' : 0 ≤ ρ') (h𝔞 : 2 * ρ' ≤ 𝔞) (hsmall : 2592 * C.M * S * 𝔞 ≤ ν) :
    (gas act).KP (fun A ↦ w A * Real.exp (ν / 32 * A.toInsertionGroup.size C.M))
      (fun A ↦ ν / 32 * A.toInsertionGroup.size C.M) ∧
    ∀ p (U : Set (StepGroup hk F P)), (∀ A ∈ U, A.IsSingleMember ∨ A.IsMadeAt p) →
      ∃ v ≤ S * 𝔞, HasSum (fun A : U ↦
        w A * Real.exp (ν / 32 * A.1.toInsertionGroup.size C.M +
          ν / 32 * A.1.toInsertionGroup.size C.M)) v := by
  obtain ⟨hx, hle⟩ := size_le_of_amplitude_le hν (Nat.one_le_cast.2 C.M_pos) hR hS hprod hρ' h𝔞
    hsmall
  obtain ⟨hkp, hsum⟩ := kp_and_hasSum_of_sizeBound hF hγ act hν.le hνe hR hB hw hsingle hact hx
  refine ⟨hkp, fun p U hU ↦ ?_⟩
  obtain ⟨v, hv, hs⟩ := hsum p U hU
  exact ⟨v, hv.trans hle, hs⟩

/-- **A common majorant for the new flat activities, with the source's smallness** ([WL]
`prop:torus-consistency`(iii), the count leading to `eq:root-bound-pair`).
This is `exists_common_pair_majorant` with the rooted sum bounded by `C_{S'} 𝔞_{k+1}` and the
smallness of the total `R` derived from `2592 M C_{S'} 𝔞_{k+1} ≤ ν` and the bound
`(3/2) C_{S'} ρ_{k+1}` of `cor:production-bound`. Here `S`, `ρ'` and `𝔞` stand for `C_{S'}`,
`ρ_{k+1}` and `𝔞_{k+1}`.

The numerical hypotheses are assumed here: `hprod` is expected from `cor:production-bound`,
`h𝔞` from `eq:amplitude`, and `hsmall` from `eq:amplitude-bound` for small coupling. Below one
stopping bound, `exists_stoppingCouplingBound_rootBound` proves `hsmall`, and `hprod` at the totals
of `eq:rooted-totals`.
The other hypotheses are those of the cited theorem and are assumed here as there. -/
theorem exists_common_pair_majorant_of_amplitude_le (hF : F.IsDressed π c b a hG)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ r)
    (z : StepGroup hk F P → ℂ) (partners : StepGroup hk F P → Set ℂ) (ρ : ℝ≥0)
    {ν νe R : ℝ} {B : StepGroup hk F P → ℝ}
    (hν : 0 < ν) (hνe : 0 ≤ νe) (hR : 0 ≤ R)
    (hBn : ∀ A, 0 ≤ B A) (hB : SizeBound ν νe R B)
    (hs : ∀ A, A.IsSingleMember → z A = 0 ∧ ∀ y ∈ partners A, y = 0)
    (hb : ∀ A Δ, A.IsMadeAt (.inr Δ) →
      ‖z A‖ₑ ≤ ENNReal.ofReal (B A) ∧
        ∀ y ∈ partners A, ENNReal.ofReal (pairNorm ℂ ρ (z A, y)) ≤ ENNReal.ofReal (B A))
    {S ρ' 𝔞 : ℝ} (hS : 0 ≤ S)
    (hprod : 6 * Real.exp (2 * ν) / ν * R ≤ 3 / 2 * S * ρ')
    (hρ' : 0 ≤ ρ') (h𝔞 : 2 * ρ' ≤ 𝔞) (hsmall : 2592 * C.M * S * 𝔞 ≤ ν) :
    ∃ w : StepGroup hk F P → ℝ, (∀ A, ‖z A‖ ≤ w A) ∧
      (∀ A, ∀ y ∈ partners A, pairNorm ℂ ρ (z A, y) ≤ w A) ∧
      (gas z).KP (fun A ↦ w A * Real.exp (ν / 32 * A.toInsertionGroup.size C.M))
        (fun A ↦ ν / 32 * A.toInsertionGroup.size C.M) ∧
      ∀ p (U : Set (StepGroup hk F P)), (∀ A ∈ U, A.IsSingleMember ∨ A.IsMadeAt p) →
        ∃ v ≤ S * 𝔞, HasSum (fun A : U ↦
          w A * Real.exp (ν / 32 * A.1.toInsertionGroup.size C.M +
            ν / 32 * A.1.toInsertionGroup.size C.M)) v := by
  obtain ⟨hx, hle⟩ := size_le_of_amplitude_le hν (Nat.one_le_cast.2 C.M_pos) hR hS hprod hρ' h𝔞
    hsmall
  obtain ⟨w, hw₁, hw₂, hkp, hsum⟩ := exists_common_pair_majorant hF hγ z partners ρ hν.le hνe hR
    hBn hB hs hb hx
  refine ⟨w, hw₁, hw₂, hkp, fun p U hU ↦ ?_⟩
  obtain ⟨v, hv, hs⟩ := hsum p U hU
  exact ⟨v, hv.trans hle, hs⟩

end CoreLean.WilsonLoop.StepGroup
