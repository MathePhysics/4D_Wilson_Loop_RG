module

public import CoreLean.WalkExpansionParameters
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:remainder-local`(i), RL3-2: the operators with parameters at `s = (1, …, 1)`

`def:parameter-operators`, after the definition: "At `s = (1, …, 1)` these are the operators and the function without
parameters"; `prop:parameter-field`(i): at the quadruples on `T^{(0)}` admissible for `𝔔_X` whose configuration is as in
`thm:walks` the families are expansions of `H`, `H₀`, `G̃`.
* `walkParam_of_one`: at `s = 1` on the cells of `σ₀` every walk has the parameter `1`;
* `opParam_of_one`: the operator with parameters at `s = 1` is the sum of the family, hence the operator of which it is
  an expansion (`IsWalkExpansion`). -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Torus" => Tor (ellT S.L S.mT)

/-- **At `s = 1` on the cells of `σ₀` every walk has the parameter `1`.** -/
lemma walkParam_of_one {m n : ℕ} (hmn : m + n ≤ S.mT + S.k) {Yc : Set Torus} {s : Torus → ℂ}
    (hs : ∀ c ∈ paramCubes (S := S) m n Yc, s c = 1) (ω : RWalk hD RW) : walkParam (S := S) m n Yc s ω = 1 := by
  rw [walkParam_eq_prod hmn]
  refine Finset.prod_eq_one fun c hc => ?_
  obtain ⟨hcP, -⟩ := (Set.Finite.mem_toFinset _).1 hc
  exact hs c hcP

/-- **The operator with parameters at `s = 1` is the operator of the expansion.** -/
lemma opParam_of_one {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] [T2Space E₂] {I : Type*} {m n : ℕ} (hmn : m + n ≤ S.mT + S.k) {Yc : Set Torus}
    {s : Torus → ℂ} (hs : ∀ c ∈ paramCubes (S := S) m n Yc, s c = 1) (ω : I → RWalk hD RW)
    (K : I → Quad S N → E₁ →L[ℂ] E₂) (Φ : Quad S N) (Kop : E₁ →L[ℂ] E₂) (hexp : IsWalkExpansion K Φ Kop) (f : E₁) :
    opParam m n Yc ω K s Φ f = Kop f := by
  unfold opParam
  simp only [walkParam_of_one hmn hs, one_smul]
  exact (hexp f).tsum_eq

end WalkFamilies
end CoreLean
