module

public import CoreLean.StepActGeom
public import CoreLean.DomainSum
public import CoreLean.ClusterMarked
public import CoreLean.ClusterRestrict
public import CoreLean.LocalisedActionStatement
public import CoreLean.StepActIdent

@[expose] public section

/-! # The domains of the localised action and the sets of cubes of the activities

The activities (`def:fluctuation-activities` of BALABAN_CORE.tex) are formed with finite sets `X` of the indices of the cubes
of `π_j`, and `prop:localised-action` with the unions of the cubes. Here `gset S j X` is the union:
* `cubesIn_gset`, `gset_cubesIn`: the two are inverse to one another;
* `isLocDomain_gset`, `conn_cubesIn`: connected sets of cubes and domains of `𝐃_j`;
* `linearSize_gset`, `ncard_gset`: `d_j(Y)` and `#(Y)`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge RetainedUnit RetainedVariational RetainedSmallField
  Contracted Contracted.Grid

variable (S : SeqDom) {j : ℕ}

/-- The union of the cubes of `X`, at the period `p = sK`. -/
def gsetP (s : ℝ) (K : ℕ) [NeZero K] (p : ℝ) (X : Finset (Fin 4 → ZMod K)) : Set (Tor p) :=
  ⋃ c ∈ X, cell s (fun ν => ((s * ((c ν).val : ℝ) : ℝ) : AddCircle p))

theorem cubesIn_gsetP {s : ℝ} (hs : 0 < s) {K : ℕ} [NeZero K] {p : ℝ} (h : s * K = p) (X : Finset (Fin 4 → ZMod K)) :
    DomainGrid.cubesIn h (gsetP s K p X) = X := by
  subst h
  ext k
  rw [DomainGrid.mem_cubesIn]
  have e : gsetP s K (s * K) X = ⋃ c ∈ (centre s K '' (X : Set (Fin 4 → ZMod K))), cell s c := by
    rw [biUnion_image]; rfl
  constructor
  · intro hk
    rw [e] at hk
    obtain ⟨k', hk', he⟩ := DomainGrid.centre_mem_of_cube_subset hs
      (by rintro _ ⟨c, -, rfl⟩; exact DomainGrid.centre_mem_lat c) hk
    exact DomainGrid.centre_injective hs he ▸ hk'
  · exact fun hk z hz => mem_iUnion₂.2 ⟨k, hk, hz⟩

theorem gsetP_cubesIn {s : ℝ} {K : ℕ} [NeZero K] {p : ℝ} (h : s * K = p) {X : Set (Tor p)}
    (hX : ∃ C ⊆ Lat p s, X = ⋃ c ∈ C, cell s c) : gsetP s K p (DomainGrid.cubesIn h X) = X := by
  subst h
  obtain ⟨C, hC, rfl⟩ := hX
  refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
  · obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 hz
    exact (DomainGrid.mem_cubesIn _ k).1 hk hzk
  · obtain ⟨c, hcC, hzc⟩ := mem_iUnion₂.1 hz
    obtain ⟨k, rfl⟩ := DomainGrid.exists_centre_eq (hC hcC)
    exact mem_iUnion₂.2 ⟨k, (DomainGrid.mem_cubesIn _ k).2 fun w hw => mem_iUnion₂.2 ⟨_, hcC, hw⟩, hzc⟩

theorem gdom_gsetP {s : ℝ} {K : ℕ} [NeZero K] {p : ℝ} (h : s * K = p) {X : Finset (Fin 4 → ZMod K)}
    (hX : ((wallGraph (ZMod K)).induce (X : Set (Fin 4 → ZMod K))).Connected) : DomainGrid.GDom p s (gsetP s K p X) := by
  subst h
  refine ⟨centre s K '' (X : Set (Fin 4 → ZMod K)), by rintro _ ⟨c, -, rfl⟩; exact DomainGrid.centre_mem_lat c, by
    rw [biUnion_image]; rfl, ?_⟩
  have key : ∀ u v : (X : Set (Fin 4 → ZMod K)), ((wallGraph (ZMod K)).induce (X : Set (Fin 4 → ZMod K))).Walk u v →
      Relation.ReflTransGen (fun a b => a ∈ centre s K '' (X : Set (Fin 4 → ZMod K)) ∧ b ∈ centre s K '' (X : Set (Fin 4 → ZMod K)) ∧
        ∃ μ : Fin 4, b = a + Pi.single μ ((s : ℝ) : AddCircle (s * K)) ∨ a = b + Pi.single μ ((s : ℝ) : AddCircle (s * K)))
        (centre s K u.1) (centre s K v.1) := by
    intro u v w
    induction w with
    | nil => exact Relation.ReflTransGen.refl
    | @cons u v _ huv _ ih =>
      refine Relation.ReflTransGen.head ⟨mem_image_of_mem _ u.2, mem_image_of_mem _ v.2, ?_⟩ ih
      obtain ⟨-, ⟨μ, b'⟩, he⟩ := (huv : (wallGraph (ZMod K)).Adj u.1 v.1)
      have he : v.1 = wallNbr (ZMod K) u.1 (μ, b') := he
      refine ⟨μ, ?_⟩
      cases b' with
      | true => exact Or.inl (by rw [he, DomainGrid.centre_wallNbr])
      | false =>
        have hu : u.1 = wallNbr (ZMod K) v.1 (μ, true) := by rw [he]; simp [wallNbr]
        exact Or.inr (by rw [hu, DomainGrid.centre_wallNbr])
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  obtain ⟨w⟩ := hX.preconnected ⟨a, ha⟩ ⟨b, hb⟩
  exact key _ _ w

theorem conn_cubesInP {s : ℝ} (hs : 0 < s) {K : ℕ} [NeZero K] {p : ℝ} (h : s * K = p) {X : Set (Tor p)}
    (hX : DomainGrid.GDom p s X) (hne : X.Nonempty) :
    ((wallGraph (ZMod K)).induce (DomainGrid.cubesIn h X : Set (Fin 4 → ZMod K))).Connected := by
  subst h
  exact DomainGrid.gdom_connected hs hX hne

theorem ncard_gsetP {s : ℝ} (hs : 0 < s) {K : ℕ} [NeZero K] {p : ℝ} (h : s * K = p) (X : Finset (Fin 4 → ZMod K)) :
    {c | c ∈ Lat p s ∧ cell s c ⊆ gsetP s K p X}.ncard = X.card := by
  subst h
  have e : {c | c ∈ Lat (s * K) s ∧ cell s c ⊆ gsetP s K (s * K) X} = centre s K '' (X : Set (Fin 4 → ZMod K)) := by
    ext c
    constructor
    · rintro ⟨hc, hcX⟩
      obtain ⟨k, rfl⟩ := DomainGrid.exists_centre_eq hc
      refine ⟨k, ?_, rfl⟩
      have h1 := (DomainGrid.mem_cubesIn (gsetP s K (s * K) X) k).2 hcX
      rwa [cubesIn_gsetP hs] at h1
    · rintro ⟨k, hk, rfl⟩
      exact ⟨DomainGrid.centre_mem_lat k, fun z hz => mem_iUnion₂.2 ⟨k, hk, hz⟩⟩
  rw [e, ncard_image_of_injective _ fun a b hab => DomainGrid.centre_injective hs hab, ncard_coe_finset]

/-! ### At the grids of a sequence -/

variable {S}

theorem cubesIn_gset (hj : j ≤ S.k) (X : Finset (scaleGrid S j).Idx) : scaleCubesIn S hj (gset S j X) = X :=
  (scaleCubesIn_eq S hj _).trans (cubesIn_gsetP (gridSide_pos S S.mM j) (scale_period S hj) X)

theorem gset_cubesIn (hj : j ≤ S.k) {X : Set (Tor (ellT S.L S.mT))} (hX : IsCubeUnion S (gridSide S (S.L ^ S.mM) j) X) :
    gset S j (scaleCubesIn S hj X) = X := by
  rw [scaleCubesIn_eq S hj]
  exact gsetP_cubesIn (scale_period S hj) hX

theorem isLocDomain_gset (hj : j ≤ S.k) {X : Finset (scaleGrid S j).Idx} (hX : (scaleGrid S j).Conn X) :
    IsLocDomain S j (gset S j X) :=
  gdom_gsetP (scale_period S hj) hX

theorem conn_cubesIn (hj : j ≤ S.k) {X : Set (Tor (ellT S.L S.mT))} (hX : IsLocDomain S j X) (hne : X.Nonempty) :
    (scaleGrid S j).Conn (scaleCubesIn S hj X) := by
  rw [scaleCubesIn_eq S hj]
  exact conn_cubesInP (gridSide_pos S S.mM j) (scale_period S hj) hX hne

theorem linearSize_gset (hj : j ≤ S.k) (X : Finset (scaleGrid S j).Idx) :
    linearSize S j (gset S j X) = (scaleGrid S j).d X ∅ := by
  rw [linearSize_eq_size S hj, ← scaleCubesIn_eq S hj, cubesIn_gset hj]
  exact (d_empty_eq_size _ _ (gridSide_pos S S.mM j) X).symm

theorem ncard_gset (hj : j ≤ S.k) (X : Finset (scaleGrid S j).Idx) :
    (gridCentres S (gridSide S (S.L ^ S.mM) j) (gset S j X)).ncard = X.card :=
  ncard_gsetP (gridSide_pos S S.mM j) (scale_period S hj) X

theorem gset_subset_iff (hj : j ≤ S.k) {X Y : Finset (scaleGrid S j).Idx} : gset S j X ⊆ gset S j Y ↔ X ⊆ Y := by
  refine ⟨fun h c hc => ?_, fun h => biUnion_subset_biUnion_left h⟩
  have h1 : c ∈ scaleCubesIn S hj (gset S j X) := by rwa [cubesIn_gset]
  have h2 : scaleCubesIn S hj (gset S j X) ⊆ scaleCubesIn S hj (gset S j Y) := by
    unfold scaleCubesIn
    exact Finset.monotone_filter_right _ fun k _ hk => fun z hz => h (hk z hz)
  have h3 := h2 h1
  rwa [cubesIn_gset] at h3

end WalkFamilies
end CoreLean

end
