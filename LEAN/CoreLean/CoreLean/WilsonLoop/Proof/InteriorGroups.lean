module

public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.IndicatorComparison
public import CoreLean.WilsonLoop.Proof.InteriorConstituents
public import CoreLean.WilsonLoop.Proof.StepGroup
public import CoreLean.WilsonLoop.Proof.TermFactors

/-!
# Interior groups and groups at the collar — [WL] `sec:new-region`

## Main definitions

* `StepGroup.IsInterior` and `StepGroup.IsAtCollar` test the entire domain against the
  `2q` layers about the complement of the integration region (`def:interior-groups`).
* `StepGroup.toFlat` reads the same constituents on the term without large-field regions.

## Main statements

* `TermConstituent.numericalFactor_congr` compares factors for two vacuum gases whose cluster
  weights agree off a set of cubes, using only the marked supports;
  `TermConstituent.termFactor_congr` is the case of the collar.
* `tsum_production_le_of_injective` compares sums of production weights along any injection.
* `StepGroup.toInsertionGroup_toFlat` preserves the geometry, including the intervals,
  size and extent. `StepGroup.IsInterior.numericalFactor_toFlat` compares all scalar factors
  given the interior activity equalities at the configuration and reference data.
* `StepGroup.IsInterior.numericalFactor_smul_eq` transfers the scalar multiple of a common
  contraction when the marked tensors agree off the collar.
* `StepGroup.tsum_interior_le` and `StepGroup.tsum_production_interior_le` compare sums over
  interior groups with the flat majorants of `prop:interior-groups`(iii).

## Implementation notes

The old form is common to the two terms. Their vacuum polymers are the connected unions
meeting `Λ` and all connected unions, respectively. `StepGroup` records links and vacuum
occurrences. The collar occurrences of [WL] `sec:new-region` are not a separate datum: for
reference data of the flat term they are among the links (`Cubes.extendActivity`). Exterior
tensors are not represented. Both force a group to meet the collar. The injection on the
constituents recorded by `StepGroup` works even without the collar test. The comparison of
factors uses that test.

## References

[WL] `lem:interior-constituents`, `def:interior-groups`, `prop:interior-groups`(i), (iii).
-/

@[expose] public section

open Finset
open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open TermConstituent

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k ≤ C.k} {hk' : k + 1 ≤ C.k}

/-- Changing the vacuum gas preserves a term if every admissible cluster remains admissible.
This is the validity step of [WL] `prop:interior-groups`(i). -/
theorem TermConstituent.IsTerm.mono_vacuum
    {Inc : TermGroup C γ hk → TermGroup C γ hk → Prop}
    {Old : Multiset (TermGroup C γ hk) → Prop}
    {V V' : Multiset (Finset (C.pi (k + 1) hk').Idx) → Prop}
    {s : Finset (TermConstituent γ hk hk')} (hs : IsTerm Inc Old V s)
    (h : ∀ Γ, V Γ → V' Γ) : IsTerm Inc Old V' s := by
  refine ⟨hs.toIsValidTerm, ?_, hs.touchingValid⟩
  rintro (a | M) ha
  · cases a <;> exact hs.isValidConstituent _ ha
  · exact ⟨hs.isMarked ha, fun _ hl ↦ h _ (hs.isVac_of_mem_links ha hl),
      fun _ hΓ ↦ h _ (hs.isVac_of_mem_vacuum ha hΓ)⟩

/-- [WL] `prop:interior-groups`(ii)–(iii). With common insertions and subtracted numbers,
one can enlarge the evaluation sets and sum over all selected indices in the target. -/
theorem tsum_production_le_of_injective {α β : Type*} {i : α → β} (hi : Function.Injective i)
    (I : Set α) (s : Set β) {X E : β → Type*} [∀ b, NormedAddCommGroup (E b)]
    (S S₀ : ∀ b, Set (X b)) (Y : ∀ b, X b → E b) (c : β → ℂ) (W : β → ℝ≥0∞) :
    ∑' a, (I ∩ i ⁻¹' s).indicator
      (fun a ↦ W (i a) * ((⨆ p ∈ S (i a), ‖Y (i a) p‖ₑ) + ‖c (i a)‖ₑ)) a ≤
    ∑' b, s.indicator (fun b ↦ W b * ((⨆ p ∈ S₀ b ∪ S b, ‖Y b p‖ₑ) + ‖c b‖ₑ)) b :=
  tsum_indicator_le_tsum_of_injective hi I s _ _ fun _ _ _ ↦
    mul_le_mul' le_rfl (add_le_add (biSup_mono Set.subset_union_right) le_rfl)

variable {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)}

/-- The numerical factors of a set of constituents for two pairs of vacuum activities, on possibly
different families of polymers, agree if the cluster weights of the two pairs agree on the clusters
which avoid `𝒩`, and the supports of the marked polymers avoid `𝒩` ([WL]
`lem:interior-constituents`(iii), `prop:interior-groups`(i)). The carrier multiplicities are
unchanged. -/
theorem TermConstituent.numericalFactor_congr {P Q : Finset (Finset (C.pi (k + 1) hk').Idx)}
    {H R : P → ℂ} {H₀ R₀ : Q → ℂ} {𝒩 : Finset (C.pi (k + 1) hk').Idx}
    {s : Finset (TermConstituent γ t.label.ord_le hk')}
    (hs : ∀ M, .inr M ∈ s → Disjoint M.support 𝒩)
    (hH : ∀ Γ : Multiset (Finset (C.pi (k + 1) hk').Idx), (∀ Z ∈ Γ, Disjoint Z 𝒩) →
      Cubes.clusterWeight P H Γ = Cubes.clusterWeight Q H₀ Γ)
    (hR : ∀ Γ : Multiset (Finset (C.pi (k + 1) hk').Idx), (∀ Z ∈ Γ, Disjoint Z 𝒩) →
      Cubes.clusterWeight P R Γ = Cubes.clusterWeight Q R₀ Γ) :
    numericalFactor F H R s = numericalFactor F H₀ R₀ s := by
  unfold numericalFactor termFactor
  refine prod_congr rfl ?_
  rintro ((W | o) | M) hM <;> simp only [constituentFactor]
  have hd := hs M hM
  apply congrArg₂ (· * ·)
  · refine prod_congr rfl fun l hl ↦ ?_
    have hΓ := fun Z hZ ↦ hd.mono_left ((M.subset_domain_of_mem_links hl (Z := Z) hZ).trans
      subset_union_left)
    rw [linkFactor, linkFactor, hH _ hΓ, hR _ hΓ]
  · refine prod_congr rfl fun Γ hΓ ↦ ?_
    have hc := fun Z (hZ : Z ∈ Γ) ↦ hd.mono_left ((Multiset.le_sup hZ).trans
      ((le_sup (f := Multiset.sup) hΓ).trans subset_union_right))
    rw [vacuumOccurrenceFactor, vacuumOccurrenceFactor, hR _ hc]

/-- The numerical factors agree for any set of constituents whose marked supports
avoid the collar ([WL] `prop:interior-groups`(i)). The carrier multiplicities are unchanged. -/
theorem TermConstituent.termFactor_congr {Λ : Finset (Site C.size)} {w : ℕ}
    {H R : Cubes.polymersMeeting ((C.pi (k + 1) hk').inner Λ) → ℂ}
    {H₀ R₀ : Cubes.domains (C.pi (k + 1) hk').num → ℂ}
    {s : Finset (TermConstituent γ t.label.ord_le hk')}
    (hs : ∀ M, .inr M ∈ s → Disjoint M.support (collarCubes (C.pi (k + 1) hk') Λᶜ w))
    (hH : (C.pi (k + 1) hk').InteriorAgreement Λ w H H₀)
    (hR : (C.pi (k + 1) hk').InteriorAgreement Λ w R R₀) :
    numericalFactor F H₀ R₀ s = numericalFactor F H R s :=
  (numericalFactor_congr hs (fun _ ↦ hH.clusterWeight_eq) fun _ ↦ hR.clusterWeight_eq).symm

namespace StepGroup

variable {P : Finset (Finset (C.pi (k + 1) hk').Idx)}
  {U : Finset (C.pi (k + 1) hk').Idx}

/-- [WL] `prop:interior-groups`(i), the group on `ℓ₀`. Every polymer meeting `U` is a
connected union. Changing the gas leaves the singleton merge class and all its ties intact. -/
def toFlat (A : StepGroup hk' F (Cubes.polymersMeeting U)) :
    StepGroup hk' F (Cubes.domains (C.pi (k + 1) hk').num) where
  constituents := A.constituents
  isGroup := {
    isMergeConnected := A.isGroup.isMergeConnected
    pairwise_admissible := A.isGroup.pairwise_admissible
    valid := fun s hs ↦ (A.isGroup.valid s hs).mono_vacuum fun _ hΓ ↦
      ⟨hΓ.1, fun _ hZ ↦ Cubes.polymersMeeting_subset_domains _ (hΓ.2 _ hZ)⟩
    pairwise := A.isGroup.pairwise }
  mem_groups := A.mem_groups

@[simp]
theorem constituents_toFlat (A : StepGroup hk' F (Cubes.polymersMeeting U)) :
    A.toFlat.constituents = A.constituents := rfl

/-- The comparison of [WL] `prop:interior-groups`(iii) counts no flat group twice,
even when several groups have the same geometry. -/
theorem toFlat_injective :
    Function.Injective (toFlat (hk' := hk') (F := F) (U := U)) := by
  intro A B h
  have he := congrArg StepGroup.constituents h
  exact StepGroup.ext he

variable [Finite κ]

/-- [WL] `prop:interior-groups`(i). The old form and the constituents determine the
domains and maximal intervals, including the piece starts on fully covered loops. -/
@[simp]
theorem toInsertionGroup_toFlat (A : StepGroup hk' F (Cubes.polymersMeeting U)) :
    A.toFlat.toInsertionGroup = A.toInsertionGroup := rfl

/-- An interior group of [WL] `def:interior-groups`. Take `Λ = ℓ.Λ (k + 1)` and
`q = stepRange rm RK C.M`. -/
def IsInterior (A : StepGroup hk' F P) (Λ : Finset (Site C.size)) (q : ℕ) : Prop :=
  Disjoint A.toInsertionGroup.domain (collarCubes (C.pi (k + 1) hk') Λᶜ (2 * q))

/-- The collar test of [WL] `def:interior-groups` for the groups of `StepGroup`. For reference data
of the flat term the collar occurrences are among the links (`Cubes.extendActivity`). The groups of
`sec:new-region` with exterior tensors are outside `StepGroup`. -/
def IsAtCollar (A : StepGroup hk' F P) (Λ : Finset (Site C.size)) (q : ℕ) : Prop :=
  ¬A.IsInterior Λ q

variable {A : StepGroup hk' F P} {Λ : Finset (Site C.size)} {q : ℕ}
  {M : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk')
    (TermGroup C γ t.label.ord_le)}

/-- A cube witnessing that the group is at the collar ([WL] `def:interior-groups`). -/
theorem isAtCollar_iff :
    A.IsAtCollar Λ q ↔
      ∃ c ∈ A.toInsertionGroup.domain, c ∈ collarCubes (C.pi (k + 1) hk') Λᶜ (2 * q) :=
  not_disjoint_iff

/-- Every group is interior on the flat term ([WL] `def:interior-groups`). -/
@[simp]
theorem isInterior_univ (A : StepGroup hk' F P) (q : ℕ) : A.IsInterior univ q := by
  simp [IsInterior]

/-- The domain, including all cubes of the intervals, lies in the integration region
with a margin of `2q` cube sides ([WL] after `def:interior-groups`). -/
theorem IsInterior.siteNbhd_domain_subset (hA : A.IsInterior Λ q) :
    siteNbhd ((C.pi (k + 1) hk').unionSites A.toInsertionGroup.domain)
      (2 * q * (C.pi (k + 1) hk').side) ⊆ Λ :=
  CubeGrid.disjoint_collarCubes_iff.1 hA

/-- The marked polymer and its links and vacuum occurrences avoid the collar together
([WL] after `def:interior-groups`). -/
theorem IsInterior.disjoint_support (hA : A.IsInterior Λ q) (hM : .inr M ∈ A.constituents) :
    Disjoint M.support (collarCubes (C.pi (k + 1) hk') Λᶜ (2 * q)) := by
  apply Disjoint.mono_left _ hA
  exact (Cubes.subset_enlarge _).trans (subset_union_left.trans (A.bodyCubes_subset_domain hM))

/-- The marked polymer itself avoids the collar ([WL] `prop:interior-groups`(i)). -/
theorem IsInterior.disjoint_polymer (hA : A.IsInterior Λ q) (hM : .inr M ∈ A.constituents) :
    Disjoint M.polymer (collarCubes (C.pi (k + 1) hk') Λᶜ (2 * q)) :=
  (hA.disjoint_support hM).mono_left (M.polymer_subset_domain.trans subset_union_left)

/-- Scalar factor of a group without exterior tensors ([WL] `def:groups-of-step`,
`sec:new-region`). There are no separate factors `z_𝒞`: for reference data `R` of the flat term the
collar occurrences are among the links (`Cubes.extendActivity`). The factors `exp(-Ψ⁰)` belong to
the marked tensors. -/
def numericalFactor (A : StepGroup hk' F P) (H R : P → ℂ) : ℂ :=
  TermConstituent.numericalFactor F H R A.constituents

variable {H R : Cubes.polymersMeeting ((C.pi (k + 1) hk').inner Λ) → ℂ}
  {H₀ R₀ : Cubes.domains (C.pi (k + 1) hk').num → ℂ}

/-- If the support of a collar occurrence lies in the domain, the group is at the collar
([WL] after `def:interior-groups`). The criterion also applies to additional occurrences
whose supports are included in the domain. -/
theorem isAtCollar_of_sub_ne_zero
    (hR : (C.pi (k + 1) hk').InteriorAgreement Λ (2 * q) R R₀)
    {Γ : Multiset (Finset (C.pi (k + 1) hk').Idx)}
    (hΓ : Γ.sup ⊆ A.toInsertionGroup.domain)
    (hne : Cubes.clusterWeight _ R Γ - Cubes.clusterWeight _ R₀ Γ ≠ 0) :
    A.IsAtCollar Λ q := by
  obtain ⟨Z, hZ, c, hc, hcoll⟩ := hR.exists_mem_collar_of_sub_ne_zero hne
  exact isAtCollar_iff.2 ⟨c, hΓ (Multiset.le_sup hZ hc), hcoll⟩

/-- [WL] `prop:interior-groups`(i) for the numerical factors. This includes the carrier
multiplicities, as the set of marked polymers is unchanged. -/
theorem IsInterior.numericalFactor_toFlat
    {B : StepGroup hk' F (Cubes.polymersMeeting ((C.pi (k + 1) hk').inner Λ))}
    (hB : B.IsInterior Λ q)
    (hH : (C.pi (k + 1) hk').InteriorAgreement Λ (2 * q) H H₀)
    (hR : (C.pi (k + 1) hk').InteriorAgreement Λ (2 * q) R R₀) :
    B.toFlat.numericalFactor H₀ R₀ = B.numericalFactor H R :=
  termFactor_congr (fun _ ↦ hB.disjoint_support) hH hR

/-- The comparison of [WL] `prop:interior-groups`(i) through a common contraction. Freeze
the transports, untouched insertions and flat normalisations in `word`. The remaining
inputs are the marked tensors, which may have different types for different polymers.
For arbitrary `word`, the tensor comparison follows solely from equality of the marked inputs. -/
theorem IsInterior.numericalFactor_smul_eq
    {B : StepGroup hk' F (Cubes.polymersMeeting ((C.pi (k + 1) hk').inner Λ))}
    (hB : B.IsInterior Λ q)
    (hH : (C.pi (k + 1) hk').InteriorAgreement Λ (2 * q) H H₀)
    (hR : (C.pi (k + 1) hk').InteriorAgreement Λ (2 * q) R R₀)
    {E : B.constituents.toRight → Type*} {V : Type*} [SMul ℂ V]
    (word : (∀ M, E M) → V) {Y Y₀ : ∀ M, E M}
    (hY : ∀ M : B.constituents.toRight,
      Disjoint M.val.polymer (collarCubes (C.pi (k + 1) hk') Λᶜ (2 * q)) → Y M = Y₀ M) :
    B.numericalFactor H R • word Y = B.toFlat.numericalFactor H₀ R₀ • word Y₀ := by
  have h : Y = Y₀ := funext fun M ↦ hY M (hB.disjoint_polymer (mem_toRight.1 M.property))
  rw [hB.numericalFactor_toFlat hH hR, h]

/-- Transfer of a flat majorant to any selection of interior groups
([WL] `prop:interior-groups`(iii)). The selection can test the place, the species and
the constituents of the flat group. The weights can include the extra size exponential
of `eq:size-bound`. No summability assumption is needed. -/
theorem tsum_interior_le (Λ : Finset (Site C.size)) (q : ℕ)
    (s : Set (StepGroup hk' F (Cubes.domains (C.pi (k + 1) hk').num)))
    (f : StepGroup hk' F (Cubes.polymersMeeting U) → ℝ≥0∞)
    (f₀ : StepGroup hk' F (Cubes.domains (C.pi (k + 1) hk').num) → ℝ≥0∞)
    (h : ∀ B, B.IsInterior Λ q → B.toFlat ∈ s → f B ≤ f₀ B.toFlat) :
    ∑' B, {B | B.IsInterior Λ q ∧ B.toFlat ∈ s}.indicator f B ≤
      ∑' B, s.indicator f₀ B :=
  tsum_indicator_le_tsum_of_injective toFlat_injective {B | B.IsInterior Λ q} s f f₀ h

/-- The production sum over the present interior groups is bounded by the flat sum
with suprema over the union of the two spaces ([WL] `prop:interior-groups`(ii)–(iii)).
Here `Y` and `c` are the common insertion after subtraction and the common subtracted
number from (i). Index the spaces and the tensors by the flat group so the domain and
intervals can vary. Take `W` to be the exponential weight and `s`
to select the groups made at a place, optionally restricted to a species. -/
theorem tsum_production_interior_le (Λ : Finset (Site C.size)) (q : ℕ)
    (s : Set (StepGroup hk' F (Cubes.domains (C.pi (k + 1) hk').num)))
    {X E : StepGroup hk' F (Cubes.domains (C.pi (k + 1) hk').num) → Type*}
    [∀ B, NormedAddCommGroup (E B)]
    (S S₀ : ∀ B, Set (X B)) (Y : ∀ B, X B → E B)
    (c : StepGroup hk' F (Cubes.domains (C.pi (k + 1) hk').num) → ℂ)
    (W : StepGroup hk' F (Cubes.domains (C.pi (k + 1) hk').num) → ℝ≥0∞) :
    ∑' B,
      {B : StepGroup hk' F (Cubes.polymersMeeting ((C.pi (k + 1) hk').inner Λ)) |
        B.IsInterior Λ q ∧ B.toFlat ∈ s}.indicator (fun B ↦
        W B.toFlat * #B.toInsertionGroup.domain *
        ((⨆ p ∈ S B.toFlat, ‖Y B.toFlat p‖ₑ) + ‖c B.toFlat‖ₑ)) B ≤
    ∑' B, s.indicator (fun B ↦ W B * #B.toInsertionGroup.domain *
      ((⨆ p ∈ S₀ B ∪ S B, ‖Y B p‖ₑ) + ‖c B‖ₑ)) B :=
  tsum_production_le_of_injective toFlat_injective {B | B.IsInterior Λ q} s S S₀ Y c
    fun B ↦ W B * #B.toInsertionGroup.domain

end StepGroup

end CoreLean.WilsonLoop
