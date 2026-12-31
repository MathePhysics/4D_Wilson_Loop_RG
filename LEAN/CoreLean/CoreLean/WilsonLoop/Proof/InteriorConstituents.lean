module

public import CoreLean.WilsonLoop.Core.ConditionedActivities
public import CoreLean.WilsonLoop.Core.LocalQuadraticSum
public import CoreLean.WilsonLoop.Core.VacuumClusters
public import CoreLean.WilsonLoop.Core.WordExpansionStep
public import CoreLean.WilsonLoop.Proof.DeviationQuantity

/-!
# Interior constituents — [WL] `lem:interior-constituents`

## Main statements

* `CubeGrid.disjoint_collarCubes_iff` converts the collar test into inclusion of a neighbourhood.
* `IsArcFamily.groupTensor_moveTransport_eq_of_interior` and
  `FluctuationGeometry.activity_pairSum_comapBonds_eq_of_interior` reduce (i) and (ii)
  to the moved fields and the individual terms before resummation.
* `CubeGrid.InteriorAgreement.clusterWeight_eq` gives (iii) from (ii), including the convention
  of weight zero for clusters missing on one side.

## Implementation notes

The two terms share the grids. The bonds of the present term embed into the flat bonds.
The analytic inputs are local congruence hypotheses. Identifying the shifted fields and
integrands with those of the term without large-field regions still needs their construction.
The radius of the neighbourhood is in fine units. The set of cubes in [WL] is
`collarCubes G Λᶜ (2 * q)` for the range `q` of the step.

## References

[WL] `sec:new-region`, `lem:interior-constituents`, `eq:collar-occurrences`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid

variable {n : ℕ} [NeZero n] {g G : CubeGrid n} {Λ : Finset (Site n)} {w : ℕ}

-- The natural home for these two disjointness lemmas is Core/SiteNeighbourhood.

/-- A set of cubes avoids the cubes meeting `S` exactly when its union avoids `S`. -/
theorem CubeGrid.disjoint_meeting_iff {X : Finset G.Idx} {S : Finset (Site n)} :
    Disjoint X (G.meeting S) ↔ Disjoint (G.unionSites X) S := by
  simp only [disjoint_left, mem_unionSites, mem_meeting_iff_exists_cubeOf_eq]
  constructor
  · exact fun h x hx hS ↦ h hx ⟨x, hS, rfl⟩
  · rintro h _ hc ⟨x, hS, rfl⟩
    exact h hc hS

/-- A neighbourhood in a disjointness test can be taken on either side. -/
theorem disjoint_siteNbhd_comm {S T : Finset (Site n)} {r : ℕ} :
    Disjoint S (siteNbhd T r) ↔ Disjoint (siteNbhd S r) T := by
  simp only [disjoint_left, mem_siteNbhd]
  exact ⟨fun h x ⟨y, hy, hxy⟩ hx ↦ h hy ⟨x, hx, by rwa [dinf_comm]⟩,
    fun h x hx ⟨y, hy, hxy⟩ ↦ h ⟨x, hx, by rwa [dinf_comm]⟩ hy⟩

/-- Avoiding the collar is equivalent to having the full neighbourhood inside `Λ`
([WL] `sec:new-region`). This includes the case of zero layers. -/
theorem CubeGrid.disjoint_collarCubes_iff {X : Finset G.Idx} :
    Disjoint X (collarCubes G Λᶜ w) ↔ siteNbhd (G.unionSites X) (w * G.side) ⊆ Λ := by
  rw [collarCubes, disjoint_meeting_iff, disjoint_siteNbhd_comm, disjoint_compl_right_iff]

/-- Every cube off the collar belongs to the region of integration
([WL] `lem:interior-constituents`(ii)). -/
theorem CubeGrid.subset_inner_of_disjoint_collarCubes {X : Finset G.Idx}
    (hX : Disjoint X (collarCubes G Λᶜ w)) : X ⊆ G.inner Λ := by
  have hs := (subset_siteNbhd _ _).trans (disjoint_collarCubes_iff.1 hX)
  rw [← inner_unionSites (g := G) X]
  exact inner_mono hs

section Tensor

open CyclicArc SimpleGraph
open scoped TensorProduct Matrix.Norms.L2Operator

variable {N m : ℕ} [NeZero m] {𝔾 : GaugeGroup N} (hG : 𝔾.LieInput)
  {H : LocalisationField 𝔾 n m g.Idx} (η : ℂ) (U : GField 𝔾 n)
  {κ : Type*} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (π : ∀ c, UnitaryRep 𝔾 (d c))
  {γ : κ → List (Bond n)} {Q : Type*} [DecidableEq Q]
  {ints : Q → Finset (Σ c, CyclicArc (γ c).length)} {𝔅 : Finset Q}
  (bc : Bond n → Finset g.Idx) (dep : Q → Finset (Site n))
  {Δ : Fin 4 → Site n → g.Idx} {Δ' : Fin 4 → Site m → g.Idx}

/-- Field comparison for [WL] `lem:interior-constituents`(i). It suffices to compare the
moved fields on bonds whose parent cube has its `r`-neighbourhood in `Λ`. Only the cover
of the components read by this tensor needs to avoid the collar. -/
theorem IsArcFamily.groupTensor_moveTransport_eq_of_interior (h : IsArcFamily ints 𝔅)
    (hH : H.IsLocal (wallGraph (ZMod g.num)) Δ Δ')
    {B₁ B₂ : Fin 4 → Site m → Matrix (Fin N) (Fin N) ℂ}
    (hB₁ : ‖B₁‖ < H.fieldRadius) (hB₂ : ‖B₂‖ < H.fieldRadius)
    (τ : ∀ c, Matrix (Fin (d c)) (Fin (d c)) ℂ →L[ℂ] ℂ)
    {Y : (g.Idx → ℂ) → ∀ W : 𝔅, ⨂[ℂ] I : ints W, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ}
    {R : ℝ} (hR : 1 < R) (hYa : ∀ W : 𝔅, AnalyticOnNhd ℂ (fun s ↦ Y s W) (Metric.ball 0 R))
    {S : Finset g.Idx} (P : (ParamExp.factorGroups (wallGraph (ZMod g.num)) S
      fun a : familyFactors ints 𝔅 ↦ g.familyFactorCubes γ bc dep a).parts)
    (hP : Disjoint (cover g G ((wallGraph (ZMod g.num)).touchingPart S
      (P.1.biUnion fun a ↦ g.familyFactorCubes γ bc dep a))) (collarCubes G Λᶜ w))
    {r : ℕ} (hr : r ≤ w * G.side)
    (hB : ∀ μ x, siteNbhd (G.sites (parent g G (Δ' μ x))) r ⊆ Λ → B₁ μ x = B₂ μ x) :
    h.groupTensor g bc dep τ (H.moveTransport hG η U B₁ π) Y S P =
      h.groupTensor g bc dep τ (H.moveTransport hG η U B₂ π) Y S P := by
  apply h.groupTensor_moveTransport_congr_right hG g η U π bc dep hH hB₁ hB₂ τ hR hYa P
  intro μ x hx
  apply hB
  refine (siteNbhd_mono ?_ hr).trans (disjoint_collarCubes_iff.1 hP)
  intro y hy
  rw [mem_unionSites, mem_sites.1 hy]
  exact mem_cover.2 ⟨_, hx, rfl⟩

end Tensor

/-- [WL] `lem:interior-constituents`(ii) for a restriction of the flat bond type.
Only bonds inside the polymer need a preimage. Compare individual terms on their parameter
boxes using the bond embedding, for domains and bonds inside the polymer. -/
theorem FluctuationGeometry.activity_pairSum_comapBonds_eq_of_interior
    {T T₀ ι 𝔊 E : Type*} [Fintype T] [DecidableEq T] [Fintype T₀] [DecidableEq T₀]
    [Fintype ι] [Fintype 𝔊] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (K : FluctuationGeometry T₀ ι 𝔊 g.Idx) (e : T ↪ T₀)
    {f : Finset ι → Finset T → (G.Idx → ℂ) → E} {f₀ : Finset ι → Finset T₀ → (G.Idx → ℂ) → E}
    {Z : Finset G.Idx} (hZ : Disjoint Z (collarCubes G Λᶜ w)) {r : ℕ} (hr : r ≤ w * G.side)
    (he : ∀ b ∈ K.bondsIn (refine g G Z), b ∈ Set.range e)
    (hf : ∀ Y, IsActivityPair g G Z Y → AnalyticOnNhd ℂ ((K.comapBonds e).pairSum f Y)
      (ParamExp.unitBox (Z \ activityCentre g G Y) 0))
    (hf₀ : ∀ Y, IsActivityPair g G Z Y → AnalyticOnNhd ℂ (K.pairSum f₀ Y)
      (ParamExp.unitBox (Z \ activityCentre g G Y) 0))
    (heq : siteNbhd (G.unionSites Z) r ⊆ Λ → ∀ 𝒟 B, B ⊆ (K.comapBonds e).outerBonds 𝒟 →
      (∀ y ∈ 𝒟, K.domainCubes y ⊆ refine g G Z) → B ⊆ (K.comapBonds e).bondsIn (refine g G Z) →
      Set.EqOn (f 𝒟 B) (f₀ 𝒟 (B.map e))
        (ParamExp.unitBox (Z \ activityCentre g G ((K.comapBonds e).pairUnion 𝒟 B)) 0)) :
    activity g G ((K.comapBonds e).pairSum f) Z = activity g G (K.pairSum f₀) Z := by
  have hΛ := (siteNbhd_mono Subset.rfl hr).trans (disjoint_collarCubes_iff.1 hZ)
  have hu : ∀ 𝒟 B, K.pairUnion 𝒟 (B.map e) = (K.comapBonds e).pairUnion 𝒟 B := by
    intro 𝒟 B
    ext c
    simp [pairUnion, baseUnion, comapBonds, markedUnion]
  have ho : ∀ 𝒟 B, B.map e ⊆ K.outerBonds 𝒟 ↔ B ⊆ (K.comapBonds e).outerBonds 𝒟 := by
    intro 𝒟 B
    simp [subset_iff, outerBonds, baseUnion, comapBonds, markedUnion]
  refine activity_congr_of_eqOn hf hf₀ fun Y hY s hs ↦ ?_
  simp only [pairSum_def, Finset.sum_apply]
  refine sum_bij (fun p _ ↦ (p.1, p.2.map e)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_pairsOf] at hp ⊢
    exact ⟨(ho _ _).2 hp.1, (hu _ _).trans hp.2⟩
  · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
    simp only [Prod.mk.injEq, map_inj] at h
    exact Prod.ext h.1 h.2
  · rintro ⟨𝒟, B⟩ hp
    obtain ⟨hB, hY'⟩ := mem_pairsOf.1 hp
    dsimp only at hB hY'
    have hb := (IsActivityPair.subset_domains_and_bondsIn (K := K) (hY'.symm ▸ hY)).2
    have hm : (B.preimage e e.injective.injOn).map e = B := by
      apply Finset.coe_injective
      rw [coe_map, coe_preimage]
      exact Set.image_preimage_eq_of_subset fun b h ↦ he b (hb h)
    refine ⟨(𝒟, B.preimage e e.injective.injOn), mem_pairsOf.2 ?_, by rw [hm]⟩
    exact ⟨(ho _ _).1 (by rwa [hm]), by rw [← hu, hm, hY']⟩
  · rintro ⟨𝒟, B⟩ hp
    obtain ⟨hB, hY'⟩ := mem_pairsOf.1 hp
    subst Y
    obtain ⟨h𝒟, hb⟩ := hY.subset_domains_and_bondsIn
    exact heq hΛ 𝒟 B hB (fun _ hy ↦ (mem_filter.1 (h𝒟 hy)).2) hb hs

/-- The same comparison for a common bond type ([WL] `lem:interior-constituents`(ii)). -/
theorem FluctuationGeometry.activity_pairSum_eq_of_interior
    {T ι 𝔊 E : Type*} [Fintype T] [DecidableEq T] [Fintype ι] [Fintype 𝔊]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (K : FluctuationGeometry T ι 𝔊 g.Idx)
    {f f₀ : Finset ι → Finset T → (G.Idx → ℂ) → E} {Z : Finset G.Idx}
    (hZ : Disjoint Z (collarCubes G Λᶜ w)) {r : ℕ} (hr : r ≤ w * G.side)
    (hf : ∀ Y, IsActivityPair g G Z Y → AnalyticOnNhd ℂ (K.pairSum f Y)
      (ParamExp.unitBox (Z \ activityCentre g G Y) 0))
    (hf₀ : ∀ Y, IsActivityPair g G Z Y → AnalyticOnNhd ℂ (K.pairSum f₀ Y)
      (ParamExp.unitBox (Z \ activityCentre g G Y) 0))
    (heq : siteNbhd (G.unionSites Z) r ⊆ Λ → ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 →
      (∀ y ∈ 𝒟, K.domainCubes y ⊆ refine g G Z) → B ⊆ K.bondsIn (refine g G Z) →
      Set.EqOn (f 𝒟 B) (f₀ 𝒟 B)
        (ParamExp.unitBox (Z \ activityCentre g G (K.pairUnion 𝒟 B)) 0)) :
    activity g G (K.pairSum f) Z = activity g G (K.pairSum f₀) Z := by
  refine K.activity_pairSum_comapBonds_eq_of_interior (Function.Embedding.refl T) hZ hr
    (fun b _ ↦ ⟨b, rfl⟩) hf hf₀ ?_
  intro hΛ 𝒟 B hB h𝒟 hb
  rw [Finset.map_refl]
  exact heq hΛ 𝒟 B hB h𝒟 hb

namespace CubeGrid

variable (G Λ w) (H : Cubes.polymersMeeting (G.inner Λ) → ℂ) (H₀ : Cubes.domains G.num → ℂ)

/-- The vacuum-activity equality of [WL] `lem:interior-constituents`(ii) for a given pair
of evaluations. Use it once at the configuration and once at the reference data. -/
def InteriorAgreement : Prop :=
  ∀ Z : Cubes.polymersMeeting (G.inner Λ), Disjoint Z.val (collarCubes G Λᶜ w) →
    H Z = H₀ ⟨Z.val, Cubes.polymersMeeting_subset_domains _ Z.property⟩

variable {G Λ w H H₀} {Γ : Multiset (Finset G.Idx)}

/-- [WL] `lem:interior-constituents`(iii) for arbitrary multisets, with the weights
extended by zero as in `sec:new-region`. -/
theorem InteriorAgreement.clusterWeight_eq (h : G.InteriorAgreement Λ w H H₀)
    (hΓ : ∀ Z ∈ Γ, Disjoint Z (collarCubes G Λᶜ w)) :
    Cubes.clusterWeight _ H Γ = Cubes.clusterWeight _ H₀ Γ := by
  unfold Cubes.clusterWeight
  rw [HardCoreGas.clusterWeight, HardCoreGas.clusterWeight]
  refine congrArg (_ * ·) (congrArg Multiset.prod (Multiset.map_congr rfl ?_))
  intro Z hZ
  by_cases hdom : Z ∈ Cubes.domains G.num
  · have hc := Cubes.mem_domains.1 hdom
    obtain ⟨c, hcZ⟩ := hc.nonempty
    have hp := Cubes.mem_polymersMeeting.2
      ⟨hc, not_disjoint_iff.2 ⟨c, hcZ, subset_inner_of_disjoint_collarCubes (hΓ Z hZ) hcZ⟩⟩
    simpa [hp, hdom] using h ⟨Z, hp⟩ (hΓ Z hZ)
  · have hp : Z ∉ Cubes.polymersMeeting (G.inner Λ) :=
      fun hz ↦ hdom (Cubes.polymersMeeting_subset_domains _ hz)
    simp [hp, hdom]

/-- A collar occurrence in [WL] `eq:collar-occurrences` contains a polymer with a cube
in the collar (`lem:interior-constituents`(iii)). -/
theorem InteriorAgreement.exists_mem_collar_of_sub_ne_zero (h : G.InteriorAgreement Λ w H H₀)
    (hne : Cubes.clusterWeight _ H Γ - Cubes.clusterWeight _ H₀ Γ ≠ 0) :
    ∃ Z ∈ Γ, ∃ c ∈ Z, c ∈ collarCubes G Λᶜ w := by
  by_contra! hΓ
  exact hne (sub_eq_zero.2 (h.clusterWeight_eq fun Z hZ ↦ disjoint_left.2 (hΓ Z hZ)))

end CubeGrid

end CoreLean.WilsonLoop
