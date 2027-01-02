module

public import CoreLean.WilsonLoop.Proof.InteriorGroups
public import CoreLean.WilsonLoop.Proof.LinkExpansion
public import CoreLean.WilsonLoop.Proof.PreGroupingConvergence

/-!
# The expansion on a term with a new region — [WL] `sec:new-region`, `eq:link-expansion`

Let `P ⊆ Q` be finite families of unions of cubes: `P` the vacuum polymers of a term with a new
large-field region, and `Q` those of the term `ℓ₀` without large-field regions. The soft
interactions of the gas on `P` are expanded around the reference data of the gas on `Q`.

The activities of `P`, extended by zero to `Q`, have the same cluster weights, since the weight of
a cluster is a number times the product of the activities of its members. Hence `Ψ` and `Q` are
unchanged by the extension, and the sums over the terms and over the groups for one family of
polymers apply on `Q`.

## Main definitions

* `Cubes.extendActivity`: the extension by zero of activities on `P` to `Q`.

## Main statements

* `Cubes.clusterWeight_extendActivity`: for `P ⊆ Q` the extension has the same cluster weights.
* `CubeGrid.IsVacuumBounded.hasSum_linkExpansion_of_subset`: `eq:link-expansion` for the gas on
  `P` with the reference data on `Q`.
* `StepGroup.IsInterior.numericalFactor_extendActivity`: the numerical factor of an interior group
  is that of `ℓ₀` (`lem:interior-constituents`(iii)).
* `DressedLoopForm.IsDressed.hasSum_preGrouping_of_subset`,
  `DressedLoopForm.IsDressed.hasSum_regrouping_of_subset`: the sums over the terms and over the
  sets of pairwise compatible groups (`eq:pre-grouping`, `prop:regrouping`).

## Implementation notes

[WL] expands in two steps: `eq:link-expansion` at the reference data of the term with the region,
then `eq:collar-occurrences`, which passes from these to the reference data of `ℓ₀`. Here there is
one expansion, at the reference data of `ℓ₀`. The factor of a link `(T, 𝒞)` is
`exp ((-1) ^ #T * (φ 𝒞 - φ₀ 𝒞)) - 1`, with `φ 𝒞 = 0` if a member of `𝒞` is not in `P`; the links
with `#T = 1` contain the collar occurrences. The sum is the same, over a different set of groups,
and these are the groups of `StepGroup`, without further data at a marked polymer.

The bases and the terms are those of the gas on `Q`. For the term with the region, the word `w` has
to be zero at a base with a marked polymer which does not occur on that term.

The exterior tensors of `sec:new-region`, the tensors of the groups outside the region of
integration, are not represented in `PreGroupingTerm` and `StepGroup`. The sums below are those of
the term with the region without them.

## References

[WL] `sec:new-region`, `eq:collar-occurrences`, `lem:interior-constituents`,
`def:interior-groups`, `eq:link-expansion`, `prop:regrouping`, `prop:collar-groups`(i).
-/

@[expose] public section

open Finset
open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open ClusterIncidence _root_.CoreLean.PolymerGrid

/-! ### The extension of activities by zero -/

namespace Cubes

variable {m : ℕ} {P Q : Finset (Finset (Fin 4 → ZMod m))}

/-- **The extension by zero** of the activities `H` on the polymers `P` to the polymers `Q`
([WL] `sec:new-region`: a cluster which does not occur on a term has the weight `0` there). -/
def extendActivity (Q : Finset (Finset (Fin 4 → ZMod m))) (H : P → ℂ) (X : Q) : ℂ :=
  Function.extend Subtype.val H 0 X.1

theorem extendActivity_of_mem (H : P → ℂ) {X : Q} (hX : X.1 ∈ P) :
    extendActivity Q H X = H ⟨X, hX⟩ :=
  Function.extend_val_apply hX

theorem extendActivity_of_notMem (H : P → ℂ) {X : Q} (hX : X.1 ∉ P) :
    extendActivity Q H X = 0 :=
  Function.extend_val_apply' hX

/-- The extension from a family to itself changes nothing. -/
@[simp]
theorem extendActivity_self (H : P → ℂ) : extendActivity P H = H :=
  funext fun X ↦ extendActivity_of_mem H X.2

/-- **The extension by zero has the same cluster weights** ([WL] `eq:vacuum-cluster-weight`,
`sec:new-region`): both weights vanish if a member of the cluster is not in `P`. -/
theorem clusterWeight_extendActivity [NeZero m] (hPQ : P ⊆ Q) (H : P → ℂ) :
    clusterWeight Q (extendActivity Q H) = clusterWeight P H := by
  funext Γ
  unfold clusterWeight
  congr 2
  funext X
  by_cases h : X ∈ P
  · simp [h, hPQ h, extendActivity_of_mem]
  · simp [h, extendActivity_of_notMem]

end Cubes

/-! ### The link expansion -/

namespace CubeGrid.IsVacuumBounded

variable {n : ℕ} [NeZero n] {g : CubeGrid n} {P Q : Finset (Finset g.Idx)} {κ : ℝ} {H : P → ℂ}

/-- The extension by zero of vacuum-bounded activities is vacuum-bounded at the same rate. -/
theorem extendActivity (h : g.IsVacuumBounded κ H) :
    g.IsVacuumBounded κ (Cubes.extendActivity Q H) := by
  intro X
  by_cases hX : X.1 ∈ P
  · simpa [Cubes.extendActivity_of_mem H hX] using h ⟨X, hX⟩
  · rw [Cubes.extendActivity_of_notMem H hX, norm_zero]
    positivity

/-- **`Π_M e^{-Ψ(M)} Q(𝔐)` is the same for vacuum-bounded activities on `P` and for their extension
by zero to `Q`** ([WL] `sec:new-region`). -/
theorem prod_exp_neg_psi_mul_qm_extendActivity (h : g.IsVacuumBounded κ H) (hPQ : P ⊆ Q)
    (hQ : ∀ Z ∈ Q, Cubes.IsConn Z) (hκ : kappaVac ≤ κ) (𝔐 : Finset (Finset g.Idx)) :
    (∏ M ∈ 𝔐, Complex.exp (-Psi Q (Cubes.extendActivity Q H) M)) *
        Qm Q (Cubes.extendActivity Q H) 𝔐 =
      (∏ M ∈ 𝔐, Complex.exp (-Psi P H M)) * Qm P H 𝔐 := by
  rw [(h.extendActivity (Q := Q)).prod_exp_neg_psi_mul_qm hQ hκ,
    Cubes.clusterWeight_extendActivity hPQ,
    h.prod_exp_neg_psi_mul_qm (fun Z hZ ↦ hQ Z (hPQ hZ)) hκ]

/-- **[WL] `eq:link-expansion` and `eq:collar-occurrences` in one expansion**: let `H` be
vacuum-bounded activities on `P` at the configuration and `H₀` vacuum-bounded activities on
`Q ⊇ P` at the reference data. Then
`Π_M e^{-Ψ(M)} Q(𝔐) = Π_M e^{-Ψ₀(M)} Q₀(𝔐) Σ_𝓛 Π_{λ ∈ 𝓛} u_λ`, where the left side is that of the
gas on `P` and `Ψ₀`, `Q₀` are those of the gas on `Q`. The sum over the finite sets `𝓛` of links
`λ = (T, 𝒞)` converges unconditionally, with `u_λ = exp((-1)^{|T|} (φ(𝒞) - φ₀(𝒞))) - 1` and
`φ(𝒞) = 0` for a cluster with a member outside `P`. -/
theorem hasSum_linkExpansion_of_subset (h : g.IsVacuumBounded κ H) (hPQ : P ⊆ Q)
    (hQ : ∀ Z ∈ Q, Cubes.IsConn Z) (hκ : kappaVac ≤ κ)
    {H₀ : Q → ℂ} {κ₀ : ℝ} (h₀ : g.IsVacuumBounded κ₀ H₀) (hκ₀ : kappaVac ≤ κ₀)
    (𝔐 : Finset (Finset g.Idx)) :
    HasSum (fun 𝓛 : Finset {l // ClusterIncidence.IsLink Cubes.ClusterNotSim 𝔐 l} ↦
        (∏ M ∈ 𝔐, Complex.exp (-Psi Q H₀ M)) * Qm Q H₀ 𝔐 *
          ∏ l ∈ 𝓛, linkFactor (Cubes.clusterWeight P H) (Cubes.clusterWeight Q H₀) l.1)
      ((∏ M ∈ 𝔐, Complex.exp (-Psi P H M)) * Qm P H 𝔐) :=
  h.hasSum_linkExpansion_pair (fun Z hZ ↦ hQ Z (hPQ hZ)) hκ hQ h₀ hκ₀ 𝔐

end CubeGrid.IsVacuumBounded

/-! ### The numerical factors of interior groups -/

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k + 1 ≤ C.k} {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)}

/-- **The numerical factor of an interior group is that of the term without large-field regions**
([WL] `lem:interior-constituents`(iii), `prop:interior-groups`(i), for the expansion at the
reference data `R₀` of that term): the clusters of its links avoid the collar, where the
activities `H` of the term with the region and `H₀` of the term without regions agree (assumed
here; expected from `lem:interior-constituents`(ii)). -/
theorem StepGroup.IsInterior.numericalFactor_extendActivity [Finite κ]
    {A : StepGroup hk F (Cubes.domains (C.pi (k + 1) hk).num)} {Λ : Finset (Site C.size)} {q : ℕ}
    (hA : A.IsInterior Λ q)
    {H : Cubes.polymersMeeting ((C.pi (k + 1) hk).inner Λ) → ℂ}
    {H₀ R₀ : Cubes.domains (C.pi (k + 1) hk).num → ℂ}
    (hH : (C.pi (k + 1) hk).InteriorAgreement Λ (2 * q) H H₀) :
    A.numericalFactor (Cubes.extendActivity _ H) R₀ = A.numericalFactor H₀ R₀ :=
  TermConstituent.numericalFactor_congr (fun _ ↦ hA.disjoint_support)
    (fun Γ hΓ ↦ by
      rw [Cubes.clusterWeight_extendActivity (Cubes.polymersMeeting_subset_domains _),
        hH.clusterWeight_eq hΓ])
    fun _ _ ↦ rfl

/-! ### The sum over the terms -/

namespace DressedLoopForm.IsDressed

variable [Fintype κ] [DecidableEq (TermGroup C γ t.label.ord_le)]
  {P Q : Finset (Finset (C.pi (k + 1) hk).Idx)}
  {Λ : ℝ} {c : DressedLoopConstants Λ} {π : ∀ i, UnitaryRep G (d i)}
  {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {X : Type*} {D : Set X} {V : X → P → ℂ} {V₀ : Q → ℂ}
  {H : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
    (TermGroup C γ t.label.ord_le) → X → ℝ≥0∞}
  {R τ : ℝ} {B : StepGroup hk F Q → ℝ} {x : X}
  (hF : F.IsDressed π c b a hG) (hPQ : P ⊆ Q) (hE : F.oldSum c ≠ ⊤) (hτ : 0 ≤ τ) (hx : x ∈ D)
  (hB : StepGroup.SizeBound c.ν (extentRate c.ν Λ) R B)
  (hmade : ∀ (A : StepGroup hk F Q) Δ, A.IsMadeAt (.inr Δ) →
    A.groupProduct τ (A.factorProduct D (fun y ↦ Cubes.clusterWeight P (V y))
      (Cubes.clusterWeight Q V₀) H) ≤ ENNReal.ofReal (B A))
  {w : PreGroupingTerm γ t.label.ord_le hk → ℂ}
  (hw₀ : ∀ u : {u : PreGroupingTerm γ t.label.ord_le hk //
      u.IsValid F.Incompatible (fun W V ↦ ¬F.Incompatible W V)
        F.IsReferenceCluster (Cubes.IsCluster Q)},
    ¬ (↑u.1.members ⊆ F.groups) → w u.1.base = 0)
  (hw : ∀ u : {u : PreGroupingTerm γ t.label.ord_le hk //
      u.IsValid F.Incompatible (fun W V ↦ ¬F.Incompatible W V)
        F.IsReferenceCluster (Cubes.IsCluster Q)},
    (↑u.1.members ⊆ F.groups) →
    ‖(∏ M ∈ u.1.polymers, Complex.exp (-Psi Q V₀ M)) * w u.1.base‖ₑ ≤
      (∏ W ∈ u.1.toConstituents.toLeft.toLeft \
        u.1.toConstituents.toRight.biUnion (fun M ↦ M.touched), F.stepNorm W) *
      (∏ M ∈ u.1.toConstituents.toRight, H M.forgetLinks x))

include hF hPQ hE hτ hx hB hmade hw₀ hw

/-- **The sum over the terms on a term with a new region** ([WL] `eq:pre-grouping`,
`sec:new-region`): `hasSum_preGrouping_of_sizeBound` for the activities `V` of the gas on `P` and
the reference data `V₀` of the gas on `Q ⊇ P`. The contributions of the bases have the factors
`e^{-Ψ(M)}` and `Q(𝔐)` of the gas on `P`. Those of the valid terms have the numerical factors at
the extension of `V` by zero and the exponentials `e^{-Ψ₀(M)}` of the gas on `Q`.

The bases are those of the gas on `Q`. For the term with the region, `w` has to be zero at a base
with a marked polymer which does not occur on that term. Exterior tensors are not represented.

The bound `hmade` of the products `P(𝒢)` by a majorant with the cube estimate `eq:size-bound-new`
is assumed here (expected from `prop:interior-groups`(iii) and `prop:collar-count`), and so is the
bound `hw` of the word (expected from `lem:word-norm` at a real background). -/
theorem hasSum_preGrouping_of_subset {κ₁ κ₀ : ℝ}
    (hV : (C.pi (k + 1) hk).IsVacuumBounded κ₁ (V x))
    (hV₀ : (C.pi (k + 1) hk).IsVacuumBounded κ₀ V₀)
    (hQ : ∀ Z ∈ Q, Cubes.IsConn Z) (hκ₁ : kappaVac ≤ κ₁) (hκ₀ : kappaVac ≤ κ₀) :
    HasSum (fun q : PreGroupingTerm.Base F.Incompatible (fun W V ↦ ¬F.Incompatible W V)
          F.IsReferenceCluster (Cubes.IsCluster Q) ↦
        F.interaction q.1.members *
          ((∏ M ∈ q.1.polymers, Complex.exp (-Psi P (V x) M)) * Qm P (V x) q.1.polymers) * w q.1)
      (∑' u : {u : PreGroupingTerm γ t.label.ord_le hk //
          u.IsValid F.Incompatible (fun W V ↦ ¬F.Incompatible W V)
            F.IsReferenceCluster (Cubes.IsCluster Q)},
        TermConstituent.numericalFactor F (Cubes.extendActivity Q (V x)) V₀ u.1.toConstituents *
          ((∏ M ∈ u.1.polymers, Complex.exp (-Psi Q V₀ M)) * w u.1.base)) := by
  simpa only [hV.prod_exp_neg_psi_mul_qm_extendActivity hPQ hQ hκ₁] using
    hF.hasSum_preGrouping_of_sizeBound (V := fun y ↦ Cubes.extendActivity Q (V y)) hE hτ hx hB
      (by simpa only [Cubes.clusterWeight_extendActivity hPQ] using hmade) hw₀ hw
      hV.extendActivity hV₀ hQ hκ₁ hκ₀

/-- **The sum over the sets of pairwise compatible groups on a term with a new region**
([WL] `prop:regrouping`, `eq:regrouped`, in `sec:new-region`): `hasSum_regrouping_of_sizeBound` for
the activities of the gas on `P`, extended by zero, and the reference data of the gas on `Q ⊇ P`.
Its sum is that of `hasSum_preGrouping_of_subset`, under the same assumptions `hmade` and `hw`.
The bases are those of the gas on `Q`. For the term with the region, `w` has to be zero at a base
with a marked polymer which does not occur on that term. Exterior tensors are not represented. -/
theorem hasSum_regrouping_of_subset [DecidableEq (TermConstituent γ t.label.ord_le hk)] :
    HasSum (fun 𝔉 : {𝔉 : Finset (Finset (TermConstituent γ t.label.ord_le hk)) //
          TermConstituent.IsGroupFamily F.Incompatible (fun W V ↦ ¬F.Incompatible W V)
            (TermConstituent.IsTerm F.Incompatible F.IsReferenceCluster (Cubes.IsCluster Q)) 𝔉} ↦
        (∏ A ∈ 𝔉.1, TermConstituent.numericalFactor F (Cubes.extendActivity Q (V x)) V₀ A) *
          ((∏ M ∈ (PreGroupingTerm.ofConstituents γ _ hk (𝔉.1.sup id)).polymers,
            Complex.exp (-Psi Q V₀ M)) *
              w (PreGroupingTerm.ofConstituents γ _ hk (𝔉.1.sup id)).base))
      (∑' u : {u : PreGroupingTerm γ t.label.ord_le hk //
          u.IsValid F.Incompatible (fun W V ↦ ¬F.Incompatible W V)
            F.IsReferenceCluster (Cubes.IsCluster Q)},
        TermConstituent.numericalFactor F (Cubes.extendActivity Q (V x)) V₀ u.1.toConstituents *
          ((∏ M ∈ u.1.polymers, Complex.exp (-Psi Q V₀ M)) * w u.1.base)) :=
  hF.hasSum_regrouping_of_sizeBound (V := fun y ↦ Cubes.extendActivity Q (V y)) hE hτ hx hB
    (by simpa only [Cubes.clusterWeight_extendActivity hPQ] using hmade) hw₀ hw

end DressedLoopForm.IsDressed

end CoreLean.WilsonLoop
