module

public import CoreLean.PolarisationDef

@[expose] public section

/-! # `def:polarisation`: the polarisation as a sum over the domains

The function `Φ` is a finite sum, over the points `z` of `T^{(j)}` and the domains `X ∈ 𝐃_j` containing `z`
(`locDomains_finite`), of the terms `nearTerm c E X z` (`polPhi_eq_sum`); if each term is twice continuously
differentiable at `0` (it is holomorphic there, `prop:near-derivatives`(ii)), the polarisation is the sum of their
second derivatives (`polForm_eq_sum`, `iteratedFDeriv_finsetSum_apply`).
* `iteratedFDeriv_finsetSum_apply`, `polDomains`, `polPhi_eq_sum`, `polForm_eq_sum`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- The derivatives of a finite sum of functions differentiable at a point. -/
theorem iteratedFDeriv_finsetSum_apply {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ι → E → F} {u : Finset ι} {i : ℕ} {x : E}
    (h : ∀ k ∈ u, ContDiffAt ℂ i (f k) x) :
    iteratedFDeriv ℂ i (fun y => ∑ k ∈ u, f k y) x = ∑ k ∈ u, iteratedFDeriv ℂ i (f k) x := by
  simp_rw [← iteratedFDerivWithin_univ]
  exact iteratedFDerivWithin_fun_sum_apply uniqueDiffOn_univ (mem_univ x) fun k hk => (h k hk).contDiffWithinAt

/-- The domains of `𝐃_j` containing a point. -/
def polDomains (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) (z : Tor (ellT S.L S.mT)) : Finset (Set (Tor (ellT S.L S.mT))) :=
  (Set.Finite.subset (locDomains_finite S hj)
    (show {X | IsLocDomain S j X ∧ z ∈ X} ⊆ {X | IsLocDomain S j X} from fun _ hX => hX.1)).toFinset

theorem mem_polDomains (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) (z : Tor (ellT S.L S.mT)) (X : Set (Tor (ellT S.L S.mT))) :
    X ∈ polDomains S hj z ↔ IsLocDomain S j X ∧ z ∈ X := by
  simp [polDomains]

variable (S : SeqDom) {hG : G.LieInput} {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k}

/-- **`Φ` as a finite sum** of the terms of `prop:near-derivatives`. -/
theorem polPhi_eq_sum (c : ZoneChart S Q univ j hj) (E : TermFamily (N := N) S) :
    polPhi S c E = fun (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) => ∑ y : Site (nn (hS S) S.mT S.k j),
      ∑ X ∈ polDomains S hj (levelPoint S j y), nearTerm c E X (levelPoint S j y) B := by
  funext B
  rw [polPhi_eq_nearTerm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [polDomains]
  exact finsum_mem_eq_finite_toFinset_sum (fun X => nearTerm c E X (levelPoint S j y) B)
    (s := {X | IsLocDomain S j X ∧ levelPoint S j y ∈ X}) _

/-- **The polarisation as a sum of the second derivatives of the terms.** -/
theorem polForm_eq_sum (c : ZoneChart S Q univ j hj) (E : TermFamily (N := N) S)
    (hcd : ∀ y : Site (nn (hS S) S.mT S.k j), ∀ X ∈ polDomains S hj (levelPoint S j y),
      ContDiffAt ℂ 2 (nearTerm c E X (levelPoint S j y)) 0)
    (B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) :
    polForm S c E B₁ B₂ = ∑ y : Site (nn (hS S) S.mT S.k j), ∑ X ∈ polDomains S hj (levelPoint S j y),
      iteratedFDeriv ℂ 2 (nearTerm c E X (levelPoint S j y)) 0 ![B₁, B₂] := by
  unfold polForm
  rw [polPhi_eq_sum]
  have h1 : ∀ y ∈ (Finset.univ : Finset (Site (nn (hS S) S.mT S.k j))),
      ContDiffAt ℂ 2 (fun B => ∑ X ∈ polDomains S hj (levelPoint S j y), nearTerm c E X (levelPoint S j y) B) 0 :=
    fun y _ => ContDiffAt.sum fun X hX => hcd y X hX
  rw [iteratedFDeriv_finsetSum_apply h1]
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [iteratedFDeriv_finsetSum_apply (hcd y), sum_apply]

end RetainedSmallField
end CoreLean

end
