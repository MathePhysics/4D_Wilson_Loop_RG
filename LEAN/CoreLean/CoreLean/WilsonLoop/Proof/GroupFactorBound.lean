module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.ENorm
public import CoreLean.WilsonLoop.Proof.GroupWeight
public import CoreLean.WilsonLoop.Proof.TermFactors

/-!
# The factors of a single group — [WL] `eq:group-product`

The insertion of a group of the step is its numerical factor (`TermConstituent.termFactor`) times
a contraction of the insertions of its untouched members, the tensors of its marked polymers and
the transports between them. This file compares the product of their norms at a configuration with
`StepGroup.factorProduct`, the product of [WL] `eq:group-product` without the transports, in
which the factors are arranged by the vertices of the group and the links and the marked polymers
have suprema over the space of the step.

## Main statements

* `DressedLoopForm.eNorm_prod_occurrences`: the extended norm of the factor of the old occurrences.
* `StepGroup.toLeft_toRight_vertexSet`, `StepGroup.toLeft_toLeft_vertexSet`: the occurrence
  vertices are the old occurrences of the group, and the member vertices its untouched members.
* `StepGroup.prod_vertexActivity_vertexSet`: the product of the activities of the vertices, by
  the three kinds of vertices.
* `StepGroup.eNorm_prod_constituentFactor_le_clusterProduct`: the factors of the links and vacuum
  occurrences, with the weights of the choices of their carriers.
* `StepGroup.eNorm_termFactor_mul_le_factorProduct`: **the product of the norms of the factors of
  a group at a configuration is at most its factor product**.

## Implementation notes

All products are in `ℝ≥0∞`, so that no finiteness of the suprema or of the norms of the tensors is
needed. The weights `1 / #T` and `1 / s(𝒞)` of the choices of the carriers are bounded by one, as
in the count of [WL] `lem:group-weight`. An occurrence vertex keeps the factorial of its
multiplicity, the sequences with the same multiplicities having been summed.

## References

[WL] `eq:link-factor`, `eq:link-expansion`, `eq:vacuum-occurrences`, `eq:old-occurrences`,
`eq:group-product`, `lem:group-weight`.
-/

public section

open Finset
open scoped ENNReal

namespace CoreLean.WilsonLoop

namespace DressedLoopForm

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {k N : ℕ}
  {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ} {F : DressedLoopForm t γ (d := d)}

/-- The extended norm of the factor of the old occurrences ([WL] `eq:old-occurrences`), with the
sequences of the same multiplicities summed: `DressedLoopForm.norm_occurrenceFactor` in `ℝ≥0∞`. -/
theorem eNorm_prod_occurrences (s : Finset (Multiset (TermGroup C γ t.label.ord_le) × ℕ)) :
    ‖∏ o ∈ s, (-F.clusterNumber o.1) ^ o.2 / (o.2.factorial : ℂ)‖ₑ =
      ∏ o ∈ s, ENNReal.ofReal (‖F.clusterNumber o.1‖ ^ o.2 / o.2.factorial) := by
  rw [← ofReal_norm]
  exact (congrArg _ (F.norm_occurrenceFactor s)).trans
    (ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity)

end DressedLoopForm

namespace StepGroup

open TermConstituent

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {k : ℕ}
  {hk : k + 1 ≤ C.k} {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk).Idx)}
  (A : StepGroup hk F P)

/-! ### The vertices by their kinds -/

/-- The vertices of a group are the vertices of its constituents ([WL] `eq:vertex-weights`). -/
theorem mem_vertexSet {v} : v ∈ A.vertexSet ↔ ∃ u ∈ A.constituents, A.vertexOf u = v := by
  classical exact mem_image

/-- The occurrence vertices of a group are its old occurrences ([WL] `eq:vertex-weights`). -/
theorem toLeft_toRight_vertexSet :
    A.vertexSet.toLeft.toRight = A.constituents.toLeft.toRight := by
  ext o
  simp only [mem_toRight, mem_toLeft]
  exact ⟨A.mem_of_inl_mem_vertexSet, fun h ↦ A.mem_vertexSet.2 ⟨_, h, A.vertexOf_inl_inr o⟩⟩

/-- The member vertices of a group are its members which no component touches
([WL] `eq:vertex-weights`). -/
theorem toLeft_toLeft_vertexSet [DecidableEq (TermGroup C γ t.label.ord_le)] :
    A.vertexSet.toLeft.toLeft = A.constituents.toLeft.toLeft \
      A.constituents.toRight.biUnion (fun M ↦ M.touched) := by
  ext W
  simp only [mem_sdiff, mem_biUnion, mem_toLeft, mem_toRight]
  constructor
  · intro h
    refine ⟨A.mem_of_inl_mem_vertexSet h, fun ⟨M, hM, hW⟩ ↦ ?_⟩
    obtain ⟨u, hu, e⟩ := A.mem_vertexSet.1 h
    have hu' : u = .inl (.inl W) := by
      rw [← e, A.vertexOf_eq_self_of_isLeft (by simp [e])]
    rw [hu', A.vertexOf_of_mem_touched hM hW] at e
    exact Sum.inr_ne_inl e
  · exact fun ⟨hW, h⟩ ↦ A.mem_vertexSet.2 ⟨_, hW, A.vertexOf_of_not_mem_touched h⟩

/-- **The product of the activities of the vertices of a group** ([WL] `eq:group-product`): the
norms of its untouched members, the factors of its old occurrences with the sequences of the same
multiplicities summed, and the activities of its marked polymers without their links. -/
theorem prod_vertexActivity_vertexSet [DecidableEq (TermGroup C γ t.label.ord_le)]
    (R : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
      (TermGroup C γ t.label.ord_le) → ℝ≥0∞) :
    ∏ v ∈ A.vertexSet, vertexActivity F R v =
      (∏ W ∈ A.constituents.toLeft.toLeft \
          A.constituents.toRight.biUnion (fun M ↦ M.touched), F.stepNorm W) *
        (∏ o ∈ A.constituents.toLeft.toRight,
          ENNReal.ofReal (‖F.clusterNumber o.1‖ ^ o.2 / o.2.factorial)) *
        ∏ M ∈ A.constituents.toRight, R M.forgetLinks := by
  classical
  rw [prod_sum_eq_prod_toLeft_mul_prod_toRight, prod_sum_eq_prod_toLeft_mul_prod_toRight,
    toLeft_toLeft_vertexSet, toLeft_toRight_vertexSet, toRight_vertexSet,
    prod_image A.forgetLinks_injOn]
  rfl

/-! ### The numerical factors -/

variable {X : Type*} {D : Set X}
  (φ : X → Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ)
  (φ₀ : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ)

/-- **The factors of the links and vacuum occurrences of a group** at a configuration
([WL] `eq:link-factor`, `eq:vacuum-occurrences`), with the weights of the choices of their
carriers, are at most their product in [WL] `eq:group-product`. -/
theorem eNorm_prod_constituentFactor_le_clusterProduct
    (ψ : Multiset (TermGroup C γ t.label.ord_le) → ℂ) {x : X} (hx : x ∈ D) :
    ‖∏ M ∈ A.constituents.toRight, constituentFactor (linkFactor (φ x) φ₀)
      (vacuumOccurrenceFactor φ₀) ψ A.constituents (.inr M)‖ₑ ≤ A.clusterProduct D φ φ₀ := by
  rw [eNorm_prod, clusterProduct]
  refine prod_le_prod fun M _ ↦ ?_
  rw [constituentFactor, eNorm_mul, eNorm_prod, eNorm_prod]
  refine mul_le_mul' (prod_le_prod fun l _ ↦ ?_)
    (prod_le_prod fun Γ _ ↦ eNorm_div_natCast_le _ _)
  exact (eNorm_div_natCast_le _ _).trans
    (le_iSup₂ (f := fun y (_ : y ∈ D) ↦ ‖linkFactor (φ y) φ₀ l‖ₑ) x hx)

/-! ### The product of a group -/

variable (H : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
    (TermGroup C γ t.label.ord_le) → X → ℝ≥0∞)

/-- **The product of the norms of the factors of a group is at most its factor product**
([WL] `eq:group-product`, without the transports). At a configuration `x` of the space `D` of the
step take the numerical factor of the group (the factors of its links, vacuum occurrences and old
occurrences, with the weights of the choices of the carriers), the norms of its untouched members
and the norms `H M x` of the tensors of its marked polymers, including their reference
exponentials. These depend on the polymer, its components, touched members and clusters, but not
on the choice of the links. -/
theorem eNorm_termFactor_mul_le_factorProduct [DecidableEq (TermGroup C γ t.label.ord_le)]
    {x : X} (hx : x ∈ D) :
    ‖termFactor (linkFactor (φ x) φ₀) (vacuumOccurrenceFactor φ₀) F.clusterNumber
        A.constituents‖ₑ *
      ((∏ W ∈ A.constituents.toLeft.toLeft \
          A.constituents.toRight.biUnion (fun M ↦ M.touched), F.stepNorm W) *
        ∏ M ∈ A.constituents.toRight, H M.forgetLinks x) ≤
      A.factorProduct D φ φ₀ H := by
  rw [termFactor_eq_mul, eNorm_mul, DressedLoopForm.eNorm_prod_occurrences, factorProduct,
    prod_vertexActivity_vertexSet]
  have hcluster := A.eNorm_prod_constituentFactor_le_clusterProduct φ φ₀ F.clusterNumber hx
  have hmarked : ∏ M ∈ A.constituents.toRight, H M.forgetLinks x ≤
      ∏ M ∈ A.constituents.toRight, ⨆ y ∈ D, H M.forgetLinks y :=
    prod_le_prod fun M _ ↦ le_iSup₂ (f := fun y (_ : y ∈ D) ↦ H M.forgetLinks y) x hx
  calc
    _ = (∏ W ∈ A.constituents.toLeft.toLeft \
            A.constituents.toRight.biUnion (fun M ↦ M.touched), F.stepNorm W) *
          (∏ o ∈ A.constituents.toLeft.toRight,
            ENNReal.ofReal (‖F.clusterNumber o.1‖ ^ o.2 / o.2.factorial)) *
          (∏ M ∈ A.constituents.toRight, H M.forgetLinks x) *
          ‖∏ M ∈ A.constituents.toRight, constituentFactor (linkFactor (φ x) φ₀)
            (vacuumOccurrenceFactor φ₀) F.clusterNumber A.constituents (.inr M)‖ₑ := by ring
    _ ≤ _ := by gcongr

end StepGroup

end CoreLean.WilsonLoop
