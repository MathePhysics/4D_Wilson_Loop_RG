module

public import CoreLean.WilsonLoop.Proof.StepGroupSize

/-!
# One group product for all presentations on covers

## Main statements

* `StepGroup.groupProduct_le_and_clusterProduct_ne_top` compares one presentation with
  the common product and supplies the finiteness needed for the pair insertion estimate.
* `StepGroup.exists_common_groupProduct` counts the common product once on the smaller
  torus. Its real value at a made group bounds every presentation satisfying the local
  vertex and link estimates, even when their evaluation sets differ.

## Implementation notes

The vertex set forgets the choices of links. We compare activities on this set, but
compare link factors on the marked constituents themselves. Each link has its own
supremum, so two links need not realise their bounds at the same argument.
The reference factors and the transport estimate are fixed throughout.

For example, the common domain can consist of all cluster weights bounded by `φb`
on the smaller torus, with `φ` given by evaluation. To test one link it suffices to
extend its cluster value by zero, provided that value satisfies the bound and `φb`
is nonnegative on clusters. This does not require a lift of the full configuration.

The sum in `SizeBound` runs over groups on the smaller torus. The set of presentations
of a group need not be countable.

## References

[WL] `eq:pair-norm`, `eq:vertex-weights`, `eq:group-product`, `eq:group-sup`,
`lem:group-weight`, `prop:rooted-sums`, `thm:size-bound`, `cor:production-bound`,
`prop:torus-consistency`(iii), `eq:root-bound-pair`.
-/

public section

open Finset
open scoped ENNReal

namespace CoreLean.WilsonLoop.StepGroup

open TermConstituent

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k + 1 ≤ C.k} {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k}
  {d : κ → ℕ} {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk).Idx)}
  {X : Type*} {D : Set X}
  {φ : X → Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ}
  {φ₀ : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ}
  {φb : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℝ}

section Comparison

variable (A : StepGroup hk F P) {Y : Type*} {D' : Set Y}
  {ψ : Y → Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ}
  {u act : TermConstituent γ t.label.ord_le hk → ℝ≥0∞}

/-- In [WL] `eq:group-product` only links carried by this group need to be compared.
Their suprema may be taken over unrelated sets, including the empty set. -/
theorem clusterProduct_le
    (hlink : ∀ M ∈ A.constituents.toRight, ∀ l ∈ M.links, ∀ y ∈ D',
      ‖linkFactor (ψ y) φ₀ l‖ₑ ≤ ⨆ x ∈ D, ‖linkFactor (φ x) φ₀ l‖ₑ) :
    A.clusterProduct D' ψ φ₀ ≤ A.clusterProduct D φ φ₀ := by
  unfold clusterProduct
  refine prod_le_prod fun M hM ↦ mul_le_mul' (prod_le_prod fun l hl ↦ ?_) le_rfl
  exact iSup₂_le (hlink M hM l hl)

/-- The cluster estimate of [WL] `lem:group-weight`, assumed here from Core
`lem:fluctuation-kp`(iv), makes the cluster product finite even when the vertex product vanishes. -/
theorem clusterProduct_ne_top (hb : ClusterBounds P D φ φ₀ φb) :
    A.clusterProduct D φ φ₀ ≠ ⊤ := by
  have hsum := tsum_clusterProduct_le (F := F) D φ φ₀ φb A.vertexSet hb
  have hle := (le_tsum _ ⟨A, rfl⟩).trans hsum
  exact ne_top_of_le_ne_top
    (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top) hle

/-- In [WL] `eq:group-product` the vertex activities only need to be compared on the
vertex set of the group. -/
theorem weightProduct_le (hu : ∀ v ∈ A.vertexSet, u v ≤ act v)
    (hcl : A.clusterProduct D' ψ φ₀ ≤ A.clusterProduct D φ φ₀) :
    A.weightProduct D' ψ φ₀ u ≤ A.weightProduct D φ φ₀ act := by
  exact mul_le_mul' (prod_le_prod hu) hcl

variable [Fintype κ]

/-- The transport factor of [WL] `eq:group-product` preserves order at every rate. -/
theorem groupProduct_mono (τ : ℝ) : Monotone (A.groupProduct τ) := by
  intro p q hpq
  exact mul_le_mul' le_rfl hpq

/-- Local comparison for [WL] `eq:group-sup` in `prop:torus-consistency`(iii).
With the common cluster bounds assumed here (expected from Core `lem:fluctuation-kp`(iv)),
the local estimates both compare the products and give the separate finiteness required by
`ofReal_pairNorm_insertion_le_groupProduct` on the disjoint union of the two domains. -/
theorem groupProduct_le_and_clusterProduct_ne_top (τ : ℝ) (hb : ClusterBounds P D φ φ₀ φb)
    (hu : ∀ v ∈ A.vertexSet, u v ≤ act v)
    (hlink : ∀ M ∈ A.constituents.toRight, ∀ l ∈ M.links, ∀ y ∈ D',
      ‖linkFactor (ψ y) φ₀ l‖ₑ ≤ ⨆ x ∈ D, ‖linkFactor (φ x) φ₀ l‖ₑ) :
    A.groupProduct τ (A.weightProduct D' ψ φ₀ u) ≤ A.groupProduct τ (A.weightProduct D φ φ₀ act) ∧
      A.clusterProduct D' ψ φ₀ ≠ ⊤ := by
  have hcl := A.clusterProduct_le hlink
  exact ⟨A.groupProduct_mono τ (A.weightProduct_le hu hcl),
    ne_top_of_le_ne_top (A.clusterProduct_ne_top hb) hcl⟩

end Comparison

variable [Fintype κ] {Λ : ℝ} {c : DressedLoopConstants Λ} {π : ∀ i, UnitaryRep G (d i)}
  {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {r : ℕ}

/-- **A common product for the count in [WL] `prop:torus-consistency`(iii).**
The bound of `thm:size-bound` holds for a single nonnegative real function of groups
on the smaller torus. At each group made at a cube this is exactly `eq:group-product`
for the common data and bounds the product for every locally dominated presentation.

The cluster bounds, charged vertex totals and smallness are assumed here (expected from
Core `lem:fluctuation-kp`(iv), [WL] `prop:rooted-sums` with `eq:vacuum-factor-pair`, and
`cor:production-bound`). The transport restriction is assumed as in `lem:group-weight`.
For actual partners one still needs the vertex estimates of `def:dressed-loop`(vi) and
`prop:marked-size`, and the link comparisons from `lem:locality` and `lem:action-two-tori`. -/
theorem exists_common_groupProduct
    {τ Eα Eβ Eo : ℝ}
    (hF : F.IsDressed π c b a hG) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ r) (hΛ : 2 ≤ Λ) (hτ : τ ≤ c.ν / C.M)
    (hb : ClusterBounds P D φ φ₀ φb)
    (act : TermConstituent γ t.label.ord_le hk → ℝ≥0∞)
    {w : TermConstituent γ t.label.ord_le hk → ℝ}
    (hR : VertexTotals hk F P c (fun v ↦ act v * Sum.elim (fun _ ↦ 1)
      (fun M ↦ ∏ Γ ∈ M.clusters, clusterCharge φb Γ) v) w (Eα + Eβ) Eo)
    (hα : 0 ≤ Eα) (hβ : 0 ≤ Eβ) (hE : Eα + Eβ + Eo ≤ c.ν / 2) :
    ∃ B : StepGroup hk F P → ℝ, (∀ A, 0 ≤ B A) ∧
      SizeBound c.ν (extentRate c.ν Λ) (sizeBoundTotal c.ν Eα Eβ Eo) B ∧
      ∀ (A : StepGroup hk F P) Δ, A.IsMadeAt (.inr Δ) →
        ENNReal.ofReal (B A) = A.groupProduct τ (A.weightProduct D φ φ₀ act) ∧
        ∀ {Y : Type*} (D' : Set Y) (ψ : Y → Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ)
          (u : TermConstituent γ t.label.ord_le hk → ℝ≥0∞),
          (∀ v ∈ A.vertexSet, u v ≤ act v) →
          (∀ M ∈ A.constituents.toRight, ∀ l ∈ M.links, ∀ y ∈ D',
            ‖linkFactor (ψ y) φ₀ l‖ₑ ≤ ⨆ x ∈ D, ‖linkFactor (φ x) φ₀ l‖ₑ) →
          A.groupProduct τ (A.weightProduct D' ψ φ₀ u) ≤ ENNReal.ofReal (B A) := by
  obtain ⟨B, hB, heq, hsize⟩ := exists_sizeBound_of_vertexTotals
    (p := weightProduct D φ φ₀ act) hF hP hγ hΛ hτ hR hα hβ hE
    (fun A ↦ tsum_weightProduct_le_prod hb act A.vertexSet)
  refine ⟨B, hB, hsize, ?_⟩
  intro A Δ hΔ
  refine ⟨heq A Δ hΔ, ?_⟩
  intro Y D' ψ u hu hlink
  rw [heq A Δ hΔ]
  exact (A.groupProduct_le_and_clusterProduct_ne_top τ hb hu hlink).1

end CoreLean.WilsonLoop.StepGroup
