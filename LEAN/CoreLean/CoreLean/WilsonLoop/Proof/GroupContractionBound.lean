module

public import CoreLean.WilsonLoop.Proof.GroupFactorBound
public import CoreLean.WilsonLoop.Proof.InsertionTransport

/-!
# The insertion of a group is bounded by its product — [WL] `eq:group-sup`

The insertion of a group of the step is a number, the product of the factors of its links, vacuum
occurrences and old occurrences, times a contraction of three tensors: the transports between the
factors, the insertions of the untouched members and the tensors of the marked polymers. A
contraction does not increase the product of the norms, so that the norm of the insertion is at
most the product `P(𝒢)` of [WL] `eq:group-product`.

## Main statements

* `eNorm_smul_apply_le_of_contractive`: a multiple of a contractive evaluation of three arguments.
* `PiTensorProduct.eNorm_tprod_le_prod`: the projective norm of an elementary tensor, from bounds
  of its factors in `ℝ≥0∞`.
* `StepGroup.eNorm_contraction_le_groupProduct`: **the bound of the contracted insertion at a
  configuration**.
* `StepGroup.iSup_eNorm_contraction_le_groupProduct`: **the bound `eq:group-sup`** of the supremum
  over the space of the step.
* `StepGroup.eNorm_contraction_tprod_le_groupProduct`: the case of the elementary tensors of the
  insertions of the members and of the marked polymers, each bounded by its own norm.

## Implementation notes

The contraction is an arbitrary map `K` of three arguments with `‖K y u m‖ ≤ ‖y‖ ‖u‖ ‖m‖` for all
tensors. That the cyclic contraction of the group is such a map, and that its value is the
insertion of the group, is not proved here. An unnormalised trace is not contractive.

The transports are those of a given presentation `e^{iB¹} ⋯ e^{iBᵐ} U` of the configuration, along
any disjoint arcs inside the intervals of the group. All products are in `ℝ≥0∞`, and no finiteness
is assumed.

## References

[WL] `eq:projective-norm`, `eq:old-occurrences`, `eq:group-product`, `eq:group-sup`,
`lem:new-insertions`, `cor:production-bound`.
-/

public section

open Finset PiTensorProduct
open scoped Matrix.Norms.L2Operator TensorProduct ENNReal

namespace CoreLean.WilsonLoop

/-! ### Contractive evaluations and elementary tensors -/

/-- **A contraction does not increase the product of the norms** ([WL] `eq:group-sup`), for a
multiple of an evaluation of three arguments, in `ℝ≥0∞`. -/
theorem eNorm_smul_apply_le_of_contractive {𝕜 T E J V : Type*} [SeminormedRing 𝕜]
    [SeminormedAddCommGroup T] [SeminormedAddCommGroup E] [SeminormedAddCommGroup J]
    [SeminormedAddCommGroup V] [Module 𝕜 V] [IsBoundedSMul 𝕜 V] {K : T → E → J → V}
    (hK : ∀ y u m, ‖K y u m‖ ≤ ‖y‖ * ‖u‖ * ‖m‖) (c : 𝕜) (y : T) (u : E) (m : J) :
    ‖c • K y u m‖ₑ ≤ ‖c‖ₑ * (‖y‖ₑ * ‖u‖ₑ * ‖m‖ₑ) := by
  refine eNorm_smul_le.trans (mul_le_mul_right ?_ _)
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hK y u m)

/-- The projective norm of an elementary tensor is at most the product of bounds of its factors
([WL] `eq:projective-norm`), in `ℝ≥0∞`. -/
theorem _root_.PiTensorProduct.eNorm_tprod_le_prod {ι 𝕜 : Type*} [Fintype ι]
    [NontriviallyNormedField 𝕜] {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    [∀ i, NormedSpace 𝕜 (E i)] {f : ∀ i, E i} {b : ι → ℝ≥0∞} (hf : ∀ i, ‖f i‖ₑ ≤ b i) :
    ‖⨂ₜ[𝕜] i, f i‖ₑ ≤ ∏ i, b i := by
  refine le_trans ?_ (prod_le_prod fun i _ ↦ hf i)
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ norm_nonneg _]
  exact ENNReal.ofReal_le_ofReal (projectiveSeminorm_tprod_le f)

namespace StepGroup

open TermConstituent

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] [Fintype κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k + 1 ≤ C.k} {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk).Idx)}
  [DecidableEq (TermGroup C γ t.label.ord_le)]
  {X : Type*} {D : Set X}
  (φ : X → Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ)
  (φ₀ : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ)
  (H : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
    (TermGroup C γ t.label.ord_le) → X → ℝ≥0∞)
  {E J V : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup J]
  [SeminormedAddCommGroup V] [NormedSpace ℂ V]

/-! ### The bound of the contracted insertion -/

/-- **The contracted insertion of a group is at most its product** at a configuration `x` of the
space `D` of the step ([WL] `eq:group-sup`). The insertion is the numerical factor of the group
times a contraction `K` of the transports along disjoint arcs inside its intervals, of a tensor
`u` bounded by the norms of the untouched members, and of a tensor `m` bounded by the norms
`H M x` of the tensors of the marked polymers, including their reference exponentials. The
transports cost `e^{a r n(𝒢)}`, each traversal once. -/
theorem eNorm_contraction_le_groupProduct (A : StepGroup hk F P) {x : X}
    (π : ∀ i, UnitaryRep G (d i)) (hG : G.LieInput)
    (S : Finset (Σ i, CyclicArc (γ i).length)) (U : GField G C.size)
    (Bs : List (Form1 N C.size)) {a r : ℝ}
    {K : (⨂[ℂ] I : S, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) → E → J → V}
    {u : E} {m : J} (hx : x ∈ D) (hK : ∀ y u m, ‖K y u m‖ ≤ ‖y‖ * ‖u‖ * ‖m‖)
    (hu : ‖u‖ₑ ≤ ∏ W ∈ A.constituents.toLeft.toLeft \
      A.constituents.toRight.biUnion (fun M ↦ M.touched), F.stepNorm W)
    (hm : ‖m‖ₑ ≤ ∏ M ∈ A.constituents.toRight, H M.forgetLinks x)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hπ : ∀ i, 2 * (π i).repConst ≤ a)
    (hS : (↑S : Set (Σ i, CyclicArc (γ i).length)).PairwiseDisjoint CyclicArc.places)
    (hSA : S.biUnion CyclicArc.places ⊆ A.toInsertionGroup.places)
    (hBs : ∀ I ∈ S, ∀ b ∈ CyclicArc.elems (γ I.1) I.2, ∀ B ∈ Bs,
      B b.posCoord.1 b.posCoord.2 ∈ G.lieC)
    (hb : ∀ I ∈ S, ∀ b ∈ CyclicArc.elems (γ I.1) I.2,
      (Bs.map fun B ↦ ‖B b.posCoord.1 b.posCoord.2‖).sum ≤ r / C.L ^ (k + 1)) :
    ‖termFactor (linkFactor (φ x) φ₀) (vacuumOccurrenceFactor φ₀) F.clusterNumber
        A.constituents •
      K (⨂ₜ[ℂ] I : S, (π I.1.1).transportC hG U Bs (CyclicArc.elems (γ I.1.1) I.1.2)) u m‖ₑ ≤
      A.groupProduct (a * r) (A.factorProduct D φ φ₀ H) := by
  have htransport : ‖⨂ₜ[ℂ] I : S,
      (π I.1.1).transportC hG U Bs (CyclicArc.elems (γ I.1.1) I.1.2)‖ₑ ≤
        ENNReal.ofReal (Real.exp (a * r * #(A.toInsertionGroup.traversals C.M))) := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (A.toInsertionGroup.norm_tprod_transportC_le hk π hG S U Bs
      a r ha hr hπ hS hSA hBs hb)
  refine (eNorm_smul_apply_le_of_contractive hK _ _ u m).trans ?_
  rw [mul_assoc, mul_left_comm, groupProduct]
  exact mul_le_mul' htransport ((mul_le_mul_right (mul_le_mul' hu hm) _).trans
    (A.eNorm_termFactor_mul_le_factorProduct φ φ₀ H hx))

/-- **The supremum of the contracted insertion of a group over the space of the step is at most
its product** ([WL] `eq:group-sup`). The contraction, the tensors and the presentation of the
configuration may depend on the point of the space. -/
theorem iSup_eNorm_contraction_le_groupProduct (A : StepGroup hk F P)
    (π : ∀ i, UnitaryRep G (d i)) (hG : G.LieInput)
    (S : Finset (Σ i, CyclicArc (γ i).length)) (U : X → GField G C.size)
    (Bs : X → List (Form1 N C.size)) {a r : ℝ}
    {K : X → (⨂[ℂ] I : S, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) → E → J → V}
    {u : X → E} {m : X → J} (hK : ∀ x ∈ D, ∀ y u m, ‖K x y u m‖ ≤ ‖y‖ * ‖u‖ * ‖m‖)
    (hu : ∀ x ∈ D, ‖u x‖ₑ ≤ ∏ W ∈ A.constituents.toLeft.toLeft \
      A.constituents.toRight.biUnion (fun M ↦ M.touched), F.stepNorm W)
    (hm : ∀ x ∈ D, ‖m x‖ₑ ≤ ∏ M ∈ A.constituents.toRight, H M.forgetLinks x)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hπ : ∀ i, 2 * (π i).repConst ≤ a)
    (hS : (↑S : Set (Σ i, CyclicArc (γ i).length)).PairwiseDisjoint CyclicArc.places)
    (hSA : S.biUnion CyclicArc.places ⊆ A.toInsertionGroup.places)
    (hBs : ∀ x ∈ D, ∀ I ∈ S, ∀ b ∈ CyclicArc.elems (γ I.1) I.2, ∀ B ∈ Bs x,
      B b.posCoord.1 b.posCoord.2 ∈ G.lieC)
    (hb : ∀ x ∈ D, ∀ I ∈ S, ∀ b ∈ CyclicArc.elems (γ I.1) I.2,
      ((Bs x).map fun B ↦ ‖B b.posCoord.1 b.posCoord.2‖).sum ≤ r / C.L ^ (k + 1)) :
    ⨆ x ∈ D, ‖termFactor (linkFactor (φ x) φ₀) (vacuumOccurrenceFactor φ₀) F.clusterNumber
        A.constituents •
      K x (⨂ₜ[ℂ] I : S, (π I.1.1).transportC hG (U x) (Bs x)
        (CyclicArc.elems (γ I.1.1) I.1.2)) (u x) (m x)‖ₑ ≤
      A.groupProduct (a * r) (A.factorProduct D φ φ₀ H) :=
  iSup₂_le fun x hx ↦ A.eNorm_contraction_le_groupProduct φ φ₀ H π hG S (U x) (Bs x) hx (hK x hx)
    (hu x hx) (hm x hx) ha hr hπ hS hSA (hBs x hx) (hb x hx)

/-- **The bound of the contracted insertion for elementary tensors** ([WL] `eq:group-sup`,
`eq:projective-norm`): the tensors `u` and `m` of `StepGroup.eNorm_contraction_le_groupProduct`
are the tensor products of the insertions `y W` of the untouched members, bounded by
`‖Y_W‖_{(k)}`, and of the tensors `h M` of the marked polymers, bounded by `H M x`. The tensor
`h M` contains the reference exponential of the polymer. -/
theorem eNorm_contraction_tprod_le_groupProduct (A : StepGroup hk F P) {x : X}
    {E : TermGroup C γ t.label.ord_le → Type*} [∀ W, SeminormedAddCommGroup (E W)]
    [∀ W, NormedSpace ℂ (E W)]
    {J : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
      (TermGroup C γ t.label.ord_le) → Type*} [∀ M, SeminormedAddCommGroup (J M)]
    [∀ M, NormedSpace ℂ (J M)]
    (π : ∀ i, UnitaryRep G (d i)) (hG : G.LieInput)
    (S : Finset (Σ i, CyclicArc (γ i).length)) (U : GField G C.size)
    (Bs : List (Form1 N C.size)) {a r : ℝ}
    {K : (⨂[ℂ] I : S, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) →
      (⨂[ℂ] W : ↥(A.constituents.toLeft.toLeft \
        A.constituents.toRight.biUnion (fun M ↦ M.touched)), E W) →
      (⨂[ℂ] M : A.constituents.toRight, J M) → V}
    {y : ∀ W, E W} {h : ∀ M, J M} (hx : x ∈ D)
    (hK : ∀ y u m, ‖K y u m‖ ≤ ‖y‖ * ‖u‖ * ‖m‖)
    (hy : ∀ W ∈ A.constituents.toLeft.toLeft \
      A.constituents.toRight.biUnion (fun M ↦ M.touched), ‖y W‖ₑ ≤ F.stepNorm W)
    (hh : ∀ M ∈ A.constituents.toRight, ‖h M‖ₑ ≤ H M.forgetLinks x)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hπ : ∀ i, 2 * (π i).repConst ≤ a)
    (hS : (↑S : Set (Σ i, CyclicArc (γ i).length)).PairwiseDisjoint CyclicArc.places)
    (hSA : S.biUnion CyclicArc.places ⊆ A.toInsertionGroup.places)
    (hBs : ∀ I ∈ S, ∀ b ∈ CyclicArc.elems (γ I.1) I.2, ∀ B ∈ Bs,
      B b.posCoord.1 b.posCoord.2 ∈ G.lieC)
    (hb : ∀ I ∈ S, ∀ b ∈ CyclicArc.elems (γ I.1) I.2,
      (Bs.map fun B ↦ ‖B b.posCoord.1 b.posCoord.2‖).sum ≤ r / C.L ^ (k + 1)) :
    ‖termFactor (linkFactor (φ x) φ₀) (vacuumOccurrenceFactor φ₀) F.clusterNumber
        A.constituents •
      K (⨂ₜ[ℂ] I : S, (π I.1.1).transportC hG U Bs (CyclicArc.elems (γ I.1.1) I.1.2))
        (⨂ₜ[ℂ] W, y W) (⨂ₜ[ℂ] M, h M)‖ₑ ≤
      A.groupProduct (a * r) (A.factorProduct D φ φ₀ H) := by
  refine A.eNorm_contraction_le_groupProduct φ φ₀ H π hG S U Bs hx hK ?_ ?_ ha hr hπ hS hSA hBs hb
  · rw [← prod_coe_sort]
    exact eNorm_tprod_le_prod fun W ↦ hy W W.2
  · rw [← prod_coe_sort]
    exact eNorm_tprod_le_prod fun M ↦ hh M M.2

end StepGroup

end CoreLean.WilsonLoop
