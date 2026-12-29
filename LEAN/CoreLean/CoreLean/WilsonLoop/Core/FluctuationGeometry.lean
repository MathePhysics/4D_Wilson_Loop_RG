module

public import CoreLean.WilsonLoop.Core.FluctuationIntegral
public import CoreLean.WilsonLoop.Core.RegularFields
public import CoreLean.WilsonLoop.Core.StepRegions

/-!
# The cube geometry of the data of a fluctuation integral — `def:fluctuation-activities`(ii),(iii)

The activities of a fluctuation integral (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:fluctuation-activities`) are indexed by unions of cubes of the grid `π_n`: the domains `Y` of
the potentials and the sets `D_G` of the marked factors are unions of cubes, and the sets
`Y₀(𝐃)`, `Z₀(𝐃, P)`, `Z₀^{∼3}`, `Z'₀` and `S₀(Z₀) = S ∩ (Z₀)_b` of the definition are formed from
them and from the cubes which contain the ends of the bonds of `S = 𝖻^*(Λ)`.  The data of
`Core/FluctuationIntegral.lean` give the domains by their bonds only (`DomainGeometry`); this file
supplies their cubes.

## Main definitions

* `CoreLean.WilsonLoop.FluctuationGeometry`: over a type `Q` of cubes, the cubes of the domains,
  their sizes, the cubes of the marked sets `D_G` and the cubes which contain an end of each bond.
  `FluctuationGeometry.toDomainGeometry` is the geometry of the domains of `FluctuationData.IsData`.
* `FluctuationGeometry.IsProper`: the domains, the sets `D_G` and the bonds have cubes.
* `FluctuationGeometry.bondsIn X`: the bonds of `S` with both ends in `X`, `S ∩ X_b`; the set
  `S₀(Z₀)` of `def:fluctuation-activities`(iii) is `K.bondsIn Z₀`.
* `FluctuationGeometry.IsBondBounded`, `.IsDomainSummable`, `.IsCoreGeometry`: at most `8M⁴k`
  bonds in `k` cubes, `eq:domain-sum`, and the two with the nonnegative sizes.
* `FluctuationGeometry.markedUnion`, `.baseUnion`, `.outerBonds`, `.pairUnion`: `D^#(𝔊')`,
  `Y₀(𝐃)`, the bonds of `S` with an end outside `Y₀(𝐃)`, and `Z₀(𝐃, P)`.
* `FluctuationGeometry.pairs`, `.pairsOf`, `.pairSum`: the pairs `(𝐃, P)`, those with
  `Z₀(𝐃, P) = Z₀`, and the sum of a family indexed by the pairs over the pairs of `Z₀`.
* `CoreLean.WilsonLoop.CubeGrid.activityCentre`: `Z'₀`, the smallest union of cubes of
  `π_{n+1}` which contains `Z₀^{∼3}` (`Z₀^{∼3}` itself is `Cubes.enlargeIter 3 Z₀`).
* `FluctuationGeometry.comapMarks`, `FluctuationGeometry.restrictMarks`: the geometry with the
  marks of a sub-family only (`lem:fluctuation-identity`); `FluctuationGeometry.comapDomains`,
  `FluctuationGeometry.restrictDomains`: the same for the domains.
* `FluctuationGeometry.markedCover`: the set `D_G` on the coarser grid `π_{n+1}`, the cubes which
  contain a cube of `D_G`.
* `CoreLean.WilsonLoop.Scales.fluctuationGeometry`: the geometry on a set of bonds of the lattice
  `T^{(j)}` and a grid of cubes of the fine lattice, the cubes of a bond being those of its ends
  (`Scales.endCubes`).

## Main statements

* `Scales.endCubes_fluctuationGeometry_subset_iff`: a bond has both ends in a union `X` of cubes
  (in `CubeGrid.unionSites X`) if and only if its cubes lie in `X`;
  `Scales.mem_bondsIn_fluctuationGeometry`: `K.bondsIn X` is the set of the bonds of `S` in the
  points of `T^{(j)}` in `X` (`CoreLean.WilsonLoop.bondsIn`);
  `Scales.biUnion_endCubes_fluctuationGeometry`: the cubes of the ends of a set of bonds are
  `Scales.endCubes`; `Scales.isProper_fluctuationGeometry`.
* `FluctuationGeometry.markedUnion_subset_pairUnion`: every set `Z₀(𝐃, P)` contains `D^#`.
* `FluctuationGeometry.sum_pairSum`, `.sum_univ_pairSum`: the sets `pairsOf Z₀` are the fibres of
  `(𝐃, P) ↦ Z₀(𝐃, P)`, so a sum over the `Z₀` of the sums over their pairs is a sum over the pairs;
  `FluctuationGeometry.pairUnion_eq_empty_iff`, `.pairsOf_empty_of_markedUnion_eq_empty`: `(∅, ∅)`
  is the only pair of `∅` if `D^# = ∅`, in particular without marked factors (`.pairsOf_empty`).
* The API of the sum over the pairs: `FluctuationGeometry.forall_mem_pairsOf` (the hypotheses on
  the pairs of `Z₀`), `.pairSum_congr`, `.map_pairSum`, `.pairSum_induction`, `.norm_pairSum_le`,
  `.pairSum_le_pairSum`.
* `FluctuationGeometry.IsDomainSummable.sum_filter_subset_le`: `eq:domain-sum` summed over the
  cubes of a union.
* `CubeGrid.activityCentre_union`: `(Z₀ ∪ Z₀')' = Z'₀ ∪ (Z₀')'`.

## Implementation notes

* **Notation.**  The Core's sets `𝐃` of domains are written `𝒟` in the code (a bold letter is not
  an identifier of Lean).
* **The domains.**  The constructor `Scales.fluctuationGeometry` takes the cubes and the sizes of
  the domains, and the cubes of the marked sets, as arguments, and ties the cubes of the bonds to
  the grid; `Scales.stepGeometry` (`Core/StepFluctuationGeometry.lean`) is the geometry of a step,
  with the domains `𝐃_n` and their linear sizes.
* **Two `bondsIn`.**  `FluctuationGeometry.bondsIn`, `mem_bondsIn` and `bondsIn_mono` take a set
  of cubes; inside `namespace FluctuationGeometry` they shadow the site-level
  `CoreLean.WilsonLoop.bondsIn`, `mem_bondsIn` and `bondsIn_mono` of `Core/RegularFields.lean`,
  which take a set of points.  The two agree on a grid (`Scales.mem_bondsIn_fluctuationGeometry`,
  in `namespace Scales`, where the unqualified names are the site-level ones).

## References

* Core, `def:fluctuation-data`, `def:fluctuation-activities`(i)–(iii), `eq:mayer-term`,
  `eq:mayer-resummed`, `def:step-regions`(vi) (the cubes containing an end of a bond).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The cube geometry -/

/-- **The cube geometry of the data of a fluctuation integral** (Core, `def:fluctuation-data`,
`def:fluctuation-activities`(i),(ii)), over a type `Q` of cubes (the Core's: the cubes of `π_n`):

* the cubes of each domain `Y ∈ ι` of the potentials, and its linear size `d_n(Y)`;
* the cubes of the set `D_G` of each marked factor `G ∈ 𝔊`;
* the cubes which contain an end of each bond `b ∈ T` of `S = 𝖻^*(Λ)`.

The geometry of the domains which `FluctuationData.IsData` uses is
`FluctuationGeometry.toDomainGeometry`; the geometry of the Core's grids is
`Scales.fluctuationGeometry`. -/
structure FluctuationGeometry (T ι 𝔊 Q : Type*) where
  /-- The cubes of the domain `Y`. -/
  domainCubes : ι → Finset Q
  /-- The linear size `d_n(Y)` of the domain `Y`. -/
  size : ι → ℝ
  /-- The cubes of the set `D_G` of the marked factor `G`. -/
  markedCubes : 𝔊 → Finset Q
  /-- The cubes which contain an end of the bond `b`. -/
  endCubes : T → Finset Q

namespace FluctuationGeometry

variable {T ι 𝔊 Q : Type*} (K : FluctuationGeometry T ι 𝔊 Q)

/-- **A proper cube geometry** (Core, `def:fluctuation-data`(ii),(iii)): the domains `Y ∈ 𝐃_n` and
the sets `D_G` are nonempty unions of cubes, and every bond has its ends in cubes. -/
structure IsProper : Prop where
  /-- A domain is a nonempty union of cubes. -/
  domainCubes_nonempty : ∀ y, (K.domainCubes y).Nonempty
  /-- A set `D_G` is a nonempty union of cubes. -/
  markedCubes_nonempty : ∀ G, (K.markedCubes G).Nonempty
  /-- The ends of a bond lie in cubes. -/
  endCubes_nonempty : ∀ b, (K.endCubes b).Nonempty

section Bonds

variable [Fintype T] [DecidableEq Q]

/-- **The bonds of `S` in a union `X` of cubes**, `S ∩ X_b`: the bonds with both ends in `X`, that
is, whose cubes lie in `X` (for a grid, `Scales.endCubes_fluctuationGeometry_subset_iff`). -/
def bondsIn (X : Finset Q) : Finset T :=
  {b | K.endCubes b ⊆ X}

variable {K}

@[simp]
theorem mem_bondsIn {X : Finset Q} {b : T} : b ∈ K.bondsIn X ↔ K.endCubes b ⊆ X := by
  simp [bondsIn]

theorem bondsIn_mono {X X' : Finset Q} (h : X ⊆ X') : K.bondsIn X ⊆ K.bondsIn X' :=
  fun _ hb ↦ mem_bondsIn.2 ((mem_bondsIn.1 hb).trans h)

variable (K)

/-- **The geometry of the domains** of the cube geometry (`DomainGeometry`): the bonds of `S` in a
domain are those with both ends in its cubes, and its number of cubes is `#Y`. -/
@[simps]
def toDomainGeometry : DomainGeometry T ι where
  bonds y := K.bondsIn (K.domainCubes y)
  size := K.size
  numCubes y := #(K.domainCubes y)

/-- **A union of `k` cubes carries at most `8M⁴k` bonds** of `S`, `M` the side of the cubes in
lattice units (Core, the proof of `lem:activity-term`: "`dim E₁ ≤ 8M⁴ dim 𝔤 #(Z₀)`, since a cube
of `π_n` has at most `(M + 1)⁴ ≤ 2M⁴` sites and every site is the first end of at most four
bonds"). -/
def IsBondBounded (M : ℝ) : Prop :=
  ∀ X : Finset Q, ((K.bondsIn X).card : ℝ) ≤ 8 * M ^ 4 * X.card

/-- The domains of a geometry with at most `8M⁴k` bonds in `k` cubes carry at most `8M⁴#(Y)`
bonds. -/
theorem IsBondBounded.toDomainGeometry {K : FluctuationGeometry T ι 𝔊 Q} {M : ℝ}
    (h : K.IsBondBounded M) : K.toDomainGeometry.IsBondBounded M :=
  fun y ↦ h (K.domainCubes y)

/-- **`eq:domain-sum`** for the domains of the geometry: the sum of `e^{-κ d_n(Y)}` over the
domains `Y` which contain a given cube is at most `C` (the Core's `c_dom = 2^{6·2¹⁰} + 1` for
`κ ≥ κ₂`, upstream's `PolymerGrid.D7`).  For the domains of a grid it is
`CubeGrid.sum_exp_neg_linSize_le_D7`, from upstream's `CoreLean.domain_sum_torus`; the geometry of
a step has it (`Scales.isDomainSummable_stepGeometry`). -/
def IsDomainSummable [Fintype ι] (κ C : ℝ) : Prop :=
  ∀ q : Q, ∑ y with q ∈ K.domainCubes y, Real.exp (-(κ * K.size y)) ≤ C

omit [Fintype T] in
/-- **`eq:domain-sum` summed over the cubes of a union** (Core, the proof of `lem:activity-sum`):
the sum of `e^{-κ d(Y)}` over the domains `Y ⊆ X` is at most `C #X`, every domain having a cube. -/
theorem IsDomainSummable.sum_filter_subset_le [Fintype ι] {K : FluctuationGeometry T ι 𝔊 Q}
    {κ C : ℝ} (h : K.IsDomainSummable κ C)
    (hne : ∀ y, (K.domainCubes y).Nonempty) (X : Finset Q) :
    ∑ y with K.domainCubes y ⊆ X, Real.exp (-(κ * K.size y)) ≤ C * #X := by
  calc ∑ y with K.domainCubes y ⊆ X, Real.exp (-(κ * K.size y))
      ≤ ∑ y with K.domainCubes y ⊆ X, ∑ _q ∈ K.domainCubes y, Real.exp (-(κ * K.size y)) :=
        sum_le_sum fun y _ ↦ by
          rw [sum_const, nsmul_eq_mul]
          exact le_mul_of_one_le_left (Real.exp_pos _).le
            (by exact_mod_cast (hne y).card_pos)
    _ = ∑ q ∈ X, ∑ y with K.domainCubes y ⊆ X ∧ q ∈ K.domainCubes y,
          Real.exp (-(κ * K.size y)) :=
        sum_comm' fun y q ↦ by
          simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨hy, hq⟩ ↦ ⟨⟨hy, hq⟩, hy hq⟩, fun ⟨⟨hy, hq⟩, _⟩ ↦ ⟨hy, hq⟩⟩
    _ ≤ ∑ q ∈ X, ∑ y with q ∈ K.domainCubes y, Real.exp (-(κ * K.size y)) :=
        sum_le_sum fun q _ ↦ sum_le_sum_of_subset_of_nonneg
          (fun y hy ↦ by simp only [mem_filter] at hy ⊢; exact ⟨hy.1, hy.2.2⟩)
          fun _ _ _ ↦ (Real.exp_pos _).le
    _ ≤ ∑ _q ∈ X, C := sum_le_sum fun q _ ↦ h q
    _ = C * #X := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- **The geometry of the Core's estimates of the activities** (`lem:activity-term`,
`lem:activity-sum`): the sizes of the domains are nonnegative, `k` cubes carry at most `8M⁴k`
bonds, and the sum over the domains through a cube is at most `C` (`eq:domain-sum`).  The
geometry of a step has these properties, for `κ ≥ κ_c` and `C = c_dom`
(`Scales.isCoreGeometry_stepGeometry`, `Core/StepFluctuationGeometry.lean`), and so does every
subfamily of its domains (`IsCoreGeometry.comapDomains`). -/
structure IsCoreGeometry [Fintype ι] (M κ C : ℝ) : Prop where
  /-- The sizes `d_n(Y)` of the domains are nonnegative. -/
  nonnegSize : K.toDomainGeometry.NonnegSize
  /-- At most `8M⁴k` bonds in `k` cubes. -/
  isBondBounded : K.IsBondBounded M
  /-- `eq:domain-sum`. -/
  isDomainSummable : K.IsDomainSummable κ C

/-- The geometry of the Core's estimates gives the hypotheses on the domains of
`lem:data-mean`(i) (`FluctuationData.IsMeanData.isData_shift`). -/
theorem IsCoreGeometry.toDomainGeometry [Fintype ι] {K : FluctuationGeometry T ι 𝔊 Q}
    {M κ C : ℝ} (h : K.IsCoreGeometry M κ C) :
    K.toDomainGeometry.NonnegSize ∧ K.toDomainGeometry.IsBondBounded M :=
  ⟨h.nonnegSize, h.isBondBounded.toDomainGeometry⟩

end Bonds

section Unions

variable [DecidableEq Q]

/-- **`D^#(𝔊')`** (Core, `def:fluctuation-data`(iii)): the union of the sets `D_G`, `G ∈ 𝔊'`. -/
def markedUnion (𝔊' : Finset 𝔊) : Finset Q :=
  𝔊'.biUnion K.markedCubes

/-- **`Y₀(𝐃) = ⋃_{Y ∈ 𝐃} Y ∪ D^#`** (Core, `eq:mayer-term`), for a finite set `𝐃` of domains, with
`D^# = D^#(𝔊)`. -/
def baseUnion [Fintype 𝔊] (𝒟 : Finset ι) : Finset Q :=
  𝒟.biUnion K.domainCubes ∪ K.markedUnion univ

/-- **The bonds of `S` with an end outside `Y₀(𝐃)`** (Core, `def:fluctuation-activities`(ii)): the
sets `P` of the expansion of the restrictions of the field are the subsets of this set. -/
def outerBonds [Fintype T] [Fintype 𝔊] (𝒟 : Finset ι) : Finset T :=
  {b | ¬K.endCubes b ⊆ K.baseUnion 𝒟}

/-- **`Z₀(𝐃, P)`** (Core, `def:fluctuation-activities`(ii)): the union of `Y₀(𝐃)` and of the cubes
which contain an end of a bond of `P`. -/
def pairUnion [Fintype 𝔊] (𝒟 : Finset ι) (P : Finset T) : Finset Q :=
  K.baseUnion 𝒟 ∪ P.biUnion K.endCubes

variable {K}

@[simp]
theorem mem_markedUnion {𝔊' : Finset 𝔊} {c : Q} :
    c ∈ K.markedUnion 𝔊' ↔ ∃ G ∈ 𝔊', c ∈ K.markedCubes G := by
  simp [markedUnion]

@[simp]
theorem markedUnion_empty : K.markedUnion ∅ = ∅ :=
  biUnion_empty

/-- Without marked factors, `D^#(𝔊') = ∅`. -/
@[simp]
theorem markedUnion_of_isEmpty [IsEmpty 𝔊] (𝔊' : Finset 𝔊) : K.markedUnion 𝔊' = ∅ := by
  rw [eq_empty_of_isEmpty 𝔊', markedUnion_empty]

theorem markedCubes_subset_markedUnion {𝔊' : Finset 𝔊} {G : 𝔊} (hG : G ∈ 𝔊') :
    K.markedCubes G ⊆ K.markedUnion 𝔊' :=
  subset_biUnion_of_mem _ hG

/-- **`D^#(𝔊') = ∅` iff `𝔊' = ∅`**, for a proper geometry, whose sets `D_G` are nonempty; for
`𝔊' = univ`, `D^# = ∅` iff there are no marks (`Finset.univ_eq_empty_iff`). -/
theorem IsProper.markedUnion_eq_empty_iff (hK : K.IsProper) {𝔊' : Finset 𝔊} :
    K.markedUnion 𝔊' = ∅ ↔ 𝔊' = ∅ := by
  simp only [← not_nonempty_iff_eq_empty, markedUnion, biUnion_nonempty, hK.markedCubes_nonempty,
    and_true]
  rfl

variable [Fintype 𝔊]

@[simp]
theorem mem_baseUnion {𝒟 : Finset ι} {c : Q} :
    c ∈ K.baseUnion 𝒟 ↔ (∃ y ∈ 𝒟, c ∈ K.domainCubes y) ∨ ∃ G, c ∈ K.markedCubes G := by
  simp [baseUnion]

@[simp]
theorem mem_pairUnion {𝒟 : Finset ι} {P : Finset T} {c : Q} :
    c ∈ K.pairUnion 𝒟 P ↔ c ∈ K.baseUnion 𝒟 ∨ ∃ b ∈ P, c ∈ K.endCubes b := by
  simp only [pairUnion, mem_union, mem_biUnion]

@[simp]
theorem baseUnion_empty : K.baseUnion ∅ = K.markedUnion univ := by
  simp [baseUnion]

theorem baseUnion_mono {𝒟 𝒟' : Finset ι} (h : 𝒟 ⊆ 𝒟') : K.baseUnion 𝒟 ⊆ K.baseUnion 𝒟' :=
  union_subset_union (biUnion_subset_biUnion_of_subset_left _ h) subset_rfl

theorem pairUnion_mono {𝒟 𝒟' : Finset ι} {P P' : Finset T} (h𝒟 : 𝒟 ⊆ 𝒟') (hP : P ⊆ P') :
    K.pairUnion 𝒟 P ⊆ K.pairUnion 𝒟' P' :=
  union_subset_union (baseUnion_mono h𝒟) (biUnion_subset_biUnion_of_subset_left _ hP)

theorem domainCubes_subset_baseUnion {𝒟 : Finset ι} {y : ι} (hy : y ∈ 𝒟) :
    K.domainCubes y ⊆ K.baseUnion 𝒟 :=
  (subset_biUnion_of_mem _ hy).trans subset_union_left

theorem markedUnion_subset_baseUnion (𝒟 : Finset ι) : K.markedUnion univ ⊆ K.baseUnion 𝒟 :=
  subset_union_right

theorem baseUnion_subset_pairUnion (𝒟 : Finset ι) (P : Finset T) :
    K.baseUnion 𝒟 ⊆ K.pairUnion 𝒟 P :=
  subset_union_left

theorem endCubes_subset_pairUnion {𝒟 : Finset ι} {P : Finset T} {b : T} (hb : b ∈ P) :
    K.endCubes b ⊆ K.pairUnion 𝒟 P :=
  (subset_biUnion_of_mem _ hb).trans subset_union_right

/-- If `Z₀(𝐃, P) ⊆ X`, the cubes of every domain of `𝐃` lie in `X`. -/
theorem domainCubes_subset_of_pairUnion_subset {𝒟 : Finset ι} {P : Finset T} {X : Finset Q}
    (h : K.pairUnion 𝒟 P ⊆ X) {y : ι} (hy : y ∈ 𝒟) : K.domainCubes y ⊆ X :=
  ((domainCubes_subset_baseUnion hy).trans (baseUnion_subset_pairUnion 𝒟 P)).trans h

/-- **Every set `Z₀(𝐃, P)` contains `D^#`** (Core, `def:fluctuation-activities`(ii)). -/
theorem markedUnion_subset_pairUnion (𝒟 : Finset ι) (P : Finset T) :
    K.markedUnion univ ⊆ K.pairUnion 𝒟 P :=
  (markedUnion_subset_baseUnion 𝒟).trans (baseUnion_subset_pairUnion 𝒟 P)

/-- **`Z₀(𝐃, P) = ∅`** exactly for `𝐃 = ∅`, `P = ∅` and `D^# = ∅`, in a proper geometry: its domains
and the ends of its bonds have cubes. -/
theorem pairUnion_eq_empty_iff (hK : K.IsProper) {𝒟 : Finset ι} {P : Finset T} :
    K.pairUnion 𝒟 P = ∅ ↔ 𝒟 = ∅ ∧ P = ∅ ∧ K.markedUnion univ = ∅ := by
  rw [pairUnion, baseUnion, union_eq_empty, union_eq_empty]
  refine ⟨fun ⟨⟨h𝒟, hM⟩, hP⟩ ↦ ⟨eq_empty_of_forall_notMem fun y hy ↦ ?_,
    eq_empty_of_forall_notMem fun b hb ↦ ?_, hM⟩, ?_⟩
  · exact (hK.domainCubes_nonempty y).ne_empty (subset_empty.1 (h𝒟 ▸ subset_biUnion_of_mem _ hy))
  · exact (hK.endCubes_nonempty b).ne_empty (subset_empty.1 (hP ▸ subset_biUnion_of_mem _ hb))
  · rintro ⟨rfl, rfl, hM⟩
    simp [hM]

section Fintype

variable [Fintype T]

@[simp]
theorem mem_outerBonds {𝒟 : Finset ι} {b : T} :
    b ∈ K.outerBonds 𝒟 ↔ ¬K.endCubes b ⊆ K.baseUnion 𝒟 := by
  simp [outerBonds]

/-- The bonds with an end outside `Y₀(𝐃)` are the bonds of `S` not in `Y₀(𝐃)`. -/
theorem outerBonds_eq_sdiff_bondsIn [DecidableEq T] (𝒟 : Finset ι) :
    univ \ K.bondsIn (K.baseUnion 𝒟) = K.outerBonds 𝒟 := by
  ext
  simp

/-- The bonds of `S` with both ends in `Y₀(𝐃)` have both ends in `Z₀(𝐃, P)`. -/
theorem bondsIn_baseUnion_subset_bondsIn_pairUnion (𝒟 : Finset ι) (P : Finset T) :
    K.bondsIn (K.baseUnion 𝒟) ⊆ K.bondsIn (K.pairUnion 𝒟 P) :=
  bondsIn_mono (baseUnion_subset_pairUnion 𝒟 P)

/-- The bonds of `P` have both ends in `Z₀(𝐃, P)`. -/
theorem subset_bondsIn_pairUnion (𝒟 : Finset ι) (P : Finset T) :
    P ⊆ K.bondsIn (K.pairUnion 𝒟 P) :=
  fun _ hb ↦ mem_bondsIn.2 (endCubes_subset_pairUnion hb)

/-- If `Z₀(𝐃, P) ⊆ X`, the bonds of `P` have both ends in `X`. -/
theorem subset_bondsIn_of_pairUnion_subset {𝒟 : Finset ι} {P : Finset T} {X : Finset Q}
    (h : K.pairUnion 𝒟 P ⊆ X) : P ⊆ K.bondsIn X :=
  (subset_bondsIn_pairUnion 𝒟 P).trans (bondsIn_mono h)

end Fintype

section Pairs

variable [Fintype T] [DecidableEq T] [Fintype ι]

variable (K) in
/-- **The pairs `(𝐃, P)`** (Core, `def:fluctuation-activities`(ii)): the sets `𝐃` of domains and
`P` of bonds of `S` with an end outside `Y₀(𝐃)`, over which the integrand is expanded
(`eq:mayer-resummed`). -/
def pairs : Finset (Finset ι × Finset T) :=
  {p | p.2 ⊆ K.outerBonds p.1}

@[simp]
theorem mem_pairs {p : Finset ι × Finset T} : p ∈ K.pairs ↔ p.2 ⊆ K.outerBonds p.1 := by
  simp [pairs]

/-- **A sum over the pairs** is the sum over the sets `𝐃` of domains and the sets `P` of bonds with
an end outside `Y₀(𝐃)`. -/
theorem sum_pairs {M : Type*} [AddCommMonoid M] (f : Finset ι → Finset T → M) :
    ∑ p ∈ K.pairs, f p.1 p.2 = ∑ 𝒟, ∑ B ∈ (K.outerBonds 𝒟).powerset, f 𝒟 B :=
  sum_finset_product _ _ _ (by simp)

variable (K) in
/-- **The pairs `(𝐃, P)` of a union `Z₀`** (Core, `def:fluctuation-activities`(ii)): the pairs with
`Z₀(𝐃, P) = Z₀`, the fibre of `Z₀` under `(𝐃, P) ↦ Z₀(𝐃, P)`. -/
def pairsOf (Z₀ : Finset Q) : Finset (Finset ι × Finset T) :=
  {p ∈ K.pairs | K.pairUnion p.1 p.2 = Z₀}

@[simp]
theorem mem_pairsOf {Z₀ : Finset Q} {p : Finset ι × Finset T} :
    p ∈ K.pairsOf Z₀ ↔ p.2 ⊆ K.outerBonds p.1 ∧ K.pairUnion p.1 p.2 = Z₀ := by
  simp [pairsOf]

theorem pairsOf_subset_pairs (Z₀ : Finset Q) : K.pairsOf Z₀ ⊆ K.pairs :=
  filter_subset _ _

/-- A pair `(𝐃, P)` is a pair of its union `Z₀(𝐃, P)`. -/
theorem mk_mem_pairsOf_pairUnion {𝒟 : Finset ι} {B : Finset T} (hB : B ⊆ K.outerBonds 𝒟) :
    (𝒟, B) ∈ K.pairsOf (K.pairUnion 𝒟 B) :=
  mem_pairsOf.2 ⟨hB, rfl⟩

/-- **A property of the pairs of `Z₀`**, stated on the pairs `(𝐃, P)` with `P ⊆ outerBonds 𝐃` and
`Z₀(𝐃, P) = Z₀`: the form in which the hypotheses of the sums over the pairs are given.  The
property is a predicate on the pairs `q`, so that it is found from the left side (for instance
`fun q ↦ AnalyticOnNhd ℂ (f q.1 q.2) U` from the hypothesis of `ParamExp.coeff_sum`). -/
theorem forall_mem_pairsOf {Z₀ : Finset Q} {p : Finset ι × Finset T → Prop} :
    (∀ q ∈ K.pairsOf Z₀, p q) ↔
      ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → K.pairUnion 𝒟 B = Z₀ → p (𝒟, B) := by
  simp only [mem_pairsOf, Prod.forall, and_imp]

/-- **`(∅, ∅)` is the only pair of `∅`** if `D^# = ∅`, for a proper geometry (Core,
`def:fluctuation-activities`(ii): "if `𝔊 = ∅`, the pair `(∅, ∅)` has `Z₀ = ∅`"; the marked
factors may be present, with empty sets `D_G`). -/
theorem pairsOf_empty_of_markedUnion_eq_empty (hK : K.IsProper) (hM : K.markedUnion univ = ∅) :
    K.pairsOf ∅ = {(∅, ∅)} := by
  ext ⟨𝒟, B⟩
  simp only [mem_pairsOf, pairUnion_eq_empty_iff hK, mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨-, h𝒟, hB, -⟩
    exact ⟨h𝒟, hB⟩
  · rintro ⟨rfl, rfl⟩
    simp [hM]

/-- **`(∅, ∅)` is the only pair of `∅`** (Core, `def:fluctuation-activities`(ii): "if `𝔊 = ∅`, the
pair `(∅, ∅)` has `Z₀ = ∅`"), without marked factors and for a proper geometry. -/
theorem pairsOf_empty [IsEmpty 𝔊] (hK : K.IsProper) : K.pairsOf ∅ = {(∅, ∅)} :=
  pairsOf_empty_of_markedUnion_eq_empty hK (markedUnion_of_isEmpty univ)

variable (K) in
/-- **The sum over the pairs of a union** (Core, the proof of `lem:activity-term` and
`lem:activity-sum`(ii),(iii)): `Σ_{Z₀(𝐃, P) = Z₀} f_{𝐃,P}` for a family `f` indexed by the pairs.
The function `𝖥(Z₀; ·)` is the sum of its terms in this way (`FluctuationData.resummedTerm`), so is
`f(Z₀; ·)` where the integrals converge, and the Core forms `𝖧_𝔠(Z)` and `H̃(Z)` of
`lem:activity-sum` from the families `f_{𝐃,P,𝔠}` and `f̃_{𝐃,P}` as `𝖧(Z)` is formed from
`f(Z₀; ·)`. -/
def pairSum {M : Type*} [AddCommMonoid M] (f : Finset ι → Finset T → M) (Z₀ : Finset Q) : M :=
  ∑ p ∈ K.pairsOf Z₀, f p.1 p.2

section PairSum

variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] {f g : Finset ι → Finset T → M}
  {Z₀ : Finset Q}

theorem pairSum_def (f : Finset ι → Finset T → M) (Z₀ : Finset Q) :
    K.pairSum f Z₀ = ∑ p ∈ K.pairsOf Z₀, f p.1 p.2 :=
  rfl

/-- Two families which agree on the pairs of `Z₀` have the same sum over them. -/
theorem pairSum_congr
    (h : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → K.pairUnion 𝒟 B = Z₀ → f 𝒟 B = g 𝒟 B) :
    K.pairSum f Z₀ = K.pairSum g Z₀ :=
  sum_congr rfl (forall_mem_pairsOf.2 h)

/-- The sum over the pairs of `Z₀` vanishes if every term of a pair of `Z₀` does. -/
theorem pairSum_eq_zero
    (h : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → K.pairUnion 𝒟 B = Z₀ → f 𝒟 B = 0) :
    K.pairSum f Z₀ = 0 :=
  sum_eq_zero (forall_mem_pairsOf.2 h)

/-- **A property of the sum over the pairs from one of its terms**: a property which holds for `0`
and is stable under sums (holomorphy, analyticity, measurability, integrability) holds for the sum
over the pairs of `Z₀` if it holds for the term of every pair of `Z₀`. -/
theorem pairSum_induction (p : M → Prop) (hadd : ∀ a b, p a → p b → p (a + b)) (hzero : p 0)
    (h : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → K.pairUnion 𝒟 B = Z₀ → p (f 𝒟 B)) :
    p (K.pairSum f Z₀) :=
  sum_induction _ p hadd hzero (forall_mem_pairsOf.2 h)

@[simp]
theorem pairSum_zero : K.pairSum (fun _ _ ↦ (0 : M)) Z₀ = 0 :=
  sum_const_zero

theorem pairSum_add (f g : Finset ι → Finset T → M) (Z₀ : Finset Q) :
    K.pairSum (fun 𝒟 B ↦ f 𝒟 B + g 𝒟 B) Z₀ = K.pairSum f Z₀ + K.pairSum g Z₀ :=
  sum_add_distrib

/-- **An additive map commutes with the sum over the pairs**: for instance an evaluation
(`pairSum_apply`) or a continuous linear map (such as `J.flip y` for a bilinear `J`).  Maps which
are additive only under hypotheses on the terms (an integral, `condIntegral`, a coefficient of the
parameter expansion) commute with it through `pairSum_def` and their `Finset` form
(`integral_finset_sum`), with the hypotheses on the terms given by `forall_mem_pairsOf`. -/
theorem map_pairSum {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N] (φ : F)
    (f : Finset ι → Finset T → M) (Z₀ : Finset Q) :
    φ (K.pairSum f Z₀) = K.pairSum (fun 𝒟 B ↦ φ (f 𝒟 B)) Z₀ :=
  map_sum φ _ _

@[simp]
theorem pairSum_apply {α : Type*} {M : α → Type*} [∀ a, AddCommMonoid (M a)]
    (f : Finset ι → Finset T → ∀ a, M a) (Z₀ : Finset Q) (s : α) :
    K.pairSum f Z₀ s = K.pairSum (fun 𝒟 B ↦ f 𝒟 B s) Z₀ :=
  Finset.sum_apply _ _ _

/-- **The triangle inequality for the sum over the pairs.** -/
theorem norm_pairSum_le {E : Type*} [SeminormedAddCommGroup E] (f : Finset ι → Finset T → E)
    (Z₀ : Finset Q) : ‖K.pairSum f Z₀‖ ≤ K.pairSum (fun 𝒟 B ↦ ‖f 𝒟 B‖) Z₀ :=
  norm_sum_le _ _

/-- The sum over the pairs of `Z₀` is monotone in the terms of the pairs of `Z₀`. -/
@[gcongr]
theorem pairSum_le_pairSum [PartialOrder M] [IsOrderedAddMonoid M]
    (h : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → K.pairUnion 𝒟 B = Z₀ → f 𝒟 B ≤ g 𝒟 B) :
    K.pairSum f Z₀ ≤ K.pairSum g Z₀ :=
  sum_le_sum (forall_mem_pairsOf.2 h)

/-- **`pairSum` over `∅`** if `D^# = ∅`, for a proper geometry: the term of `(∅, ∅)`. -/
theorem pairSum_empty_of_markedUnion_eq_empty (hK : K.IsProper) (hM : K.markedUnion univ = ∅)
    (f : Finset ι → Finset T → M) : K.pairSum f ∅ = f ∅ ∅ := by
  rw [pairSum_def, pairsOf_empty_of_markedUnion_eq_empty hK hM, sum_singleton]

/-- **`pairSum` over `∅`** without marked factors, for a proper geometry: the term of `(∅, ∅)`. -/
theorem pairSum_empty [IsEmpty 𝔊] (hK : K.IsProper) (f : Finset ι → Finset T → M) :
    K.pairSum f ∅ = f ∅ ∅ :=
  pairSum_empty_of_markedUnion_eq_empty hK (markedUnion_of_isEmpty univ) f

/-- **The sum over the unions `Z₀` of a set `t` of the sums over their pairs** is the sum over the
pairs whose union lies in `t` (Core, the proof of `lem:activity-sum`, "The terms"): the sets
`pairsOf Z₀` are the fibres of `(𝐃, P) ↦ Z₀(𝐃, P)`. -/
theorem sum_pairSum (f : Finset ι → Finset T → M) (t : Finset (Finset Q)) :
    ∑ Z₀ ∈ t, K.pairSum f Z₀ = ∑ p ∈ K.pairs with K.pairUnion p.1 p.2 ∈ t, f p.1 p.2 :=
  sum_fiberwise_eq_sum_filter _ _ _ _

/-- **The sum over all the unions `Z₀` of the sums over their pairs** is the sum over all the pairs
(Core, `eq:mayer-resummed`; the step "the integrand" of the proof of `lem:fluctuation-identity`). -/
theorem sum_univ_pairSum [Fintype Q] (f : Finset ι → Finset T → M) :
    ∑ Z₀, K.pairSum f Z₀ = ∑ p ∈ K.pairs, f p.1 p.2 :=
  sum_fiberwise _ _ _

end PairSum

end Pairs

end Unions

/-! ### Sub-families of the marks -/

section Marks

variable {𝔊' : Type*}

/-- **The geometry with the marks `f G'`, `G' ∈ 𝔊'`** (Core, `lem:fluctuation-identity`: the data
with the marked factors of a subset `𝔊' ⊆ 𝔊` only, here along any map `f : 𝔊' → 𝔊`). -/
@[simps]
def comapMarks (f : 𝔊' → 𝔊) : FluctuationGeometry T ι 𝔊' Q :=
  { K with markedCubes := K.markedCubes ∘ f }

/-- The geometry with the marks of a subset `𝔊'` of the marks only. -/
abbrev restrictMarks (𝔊' : Set 𝔊) : FluctuationGeometry T ι 𝔊' Q :=
  K.comapMarks Subtype.val

variable {K}

/-- `D^#(𝔊'')` of the geometry with the marks `f G'` is `D^#(f 𝔊'')`. -/
@[simp]
theorem markedUnion_comapMarks [DecidableEq Q] [DecidableEq 𝔊] (f : 𝔊' → 𝔊) (s : Finset 𝔊') :
    (K.comapMarks f).markedUnion s = K.markedUnion (s.image f) := by
  ext
  simp

/-- A geometry with fewer marks is proper if the geometry is. -/
theorem IsProper.comapMarks (hK : K.IsProper) (f : 𝔊' → 𝔊) : (K.comapMarks f).IsProper :=
  ⟨hK.domainCubes_nonempty, fun x ↦ hK.markedCubes_nonempty (f x), hK.endCubes_nonempty⟩

end Marks

/-! ### Sub-families of the domains -/

section Domains

variable {ι' : Type*}

/-- **The geometry with the domains `f y'`, `y' ∈ ι'`**, with their cubes and sizes, and the same
marked sets and bonds; for instance the domains of `𝐃_n` which meet `Λ`, which index the
potentials of `def:fluctuation-data`(ii). -/
@[simps]
def comapDomains (f : ι' → ι) : FluctuationGeometry T ι' 𝔊 Q :=
  { K with domainCubes := K.domainCubes ∘ f, size := K.size ∘ f }

/-- The geometry with the domains of a subset `s` of the domains only. -/
abbrev restrictDomains (s : Set ι) : FluctuationGeometry T s 𝔊 Q :=
  K.comapDomains Subtype.val

variable {K}

/-- The bonds in a union of cubes do not depend on the domains. -/
@[simp]
theorem bondsIn_comapDomains [Fintype T] [DecidableEq Q] (f : ι' → ι) (X : Finset Q) :
    (K.comapDomains f).bondsIn X = K.bondsIn X :=
  rfl

/-- A geometry with fewer domains is proper if the geometry is. -/
theorem IsProper.comapDomains (hK : K.IsProper) (f : ι' → ι) : (K.comapDomains f).IsProper :=
  ⟨fun y ↦ hK.domainCubes_nonempty (f y), hK.markedCubes_nonempty, hK.endCubes_nonempty⟩

variable [Fintype T] [DecidableEq Q] [Fintype ι] {M κ C : ℝ}

/-- **A sub-family of the domains of a geometry of the Core's estimates** is one: the sum of
`e^{-κ d(Y)}` over the domains of the sub-family through a cube is a part of the whole sum, the
map `f` being injective. -/
theorem IsCoreGeometry.comapDomains [Fintype ι'] (h : K.IsCoreGeometry M κ C) {f : ι' → ι}
    (hf : Function.Injective f) : (K.comapDomains f).IsCoreGeometry M κ C where
  nonnegSize y := h.nonnegSize (f y)
  isBondBounded := h.isBondBounded
  isDomainSummable q := by
    refine le_trans ?_ (h.isDomainSummable q)
    calc _ = ∑ y ∈ ({y' | q ∈ K.domainCubes (f y')} : Finset ι').map ⟨f, hf⟩,
          Real.exp (-(κ * K.size y)) := (sum_map _ _ _).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun y hy ↦ ?_) fun _ _ _ ↦ (Real.exp_pos _).le
    obtain ⟨y', hy', rfl⟩ := mem_map.1 hy
    simpa using hy'

/-- **The geometry with fewer marks is a geometry of the Core's estimates** if the geometry is:
these do not read the marks. -/
theorem IsCoreGeometry.comapMarks {𝔊' : Type*} (h : K.IsCoreGeometry M κ C) (f : 𝔊' → 𝔊) :
    (K.comapMarks f).IsCoreGeometry M κ C :=
  ⟨h.nonnegSize, h.isBondBounded, h.isDomainSummable⟩

end Domains

end FluctuationGeometry

/-! ### The centre `Z'₀` of the parameters -/

namespace CubeGrid

variable {n : ℕ} [NeZero n] (g G : CubeGrid n)

/-- **`Z'₀`** (Core, `def:fluctuation-activities`(iii)): for a union `Z₀` of cubes of a grid `g`
(the Core's `π_n`), the union of the cubes of the grid `G` (the Core's `π_{n+1}`) which contain a
cube of `Z₀^{∼3}`, the operation `∼` being that of `g`.  When the side of `g` divides that of `G`,
every cube of `g` lies in one cube of `G` (`CubeGrid.parent_cubeOf`), and this is the Core's
`Z'₀`, the smallest union of cubes of `G` which contains `Z₀^{∼3}`
(`activityCentre_subset_iff`, and `CubeGrid.cover_subset_iff_unionSites` for the sites).  The
parameters of the activities are attached to the cubes of `G` outside it, the set
`σ₀ = (Z'₀)ᶜ`. -/
def activityCentre (Z₀ : Finset g.Idx) : Finset G.Idx :=
  cover g G (Cubes.enlargeIter 3 Z₀)

variable {g G}

theorem mem_activityCentre {Z₀ : Finset g.Idx} {c : G.Idx} :
    c ∈ activityCentre g G Z₀ ↔ ∃ c' ∈ Cubes.enlargeIter 3 Z₀, parent g G c' = c :=
  mem_cover

/-- `Z₀^{∼3}` lies in `Z'₀`. -/
theorem enlargeIter_subset_refine_activityCentre (Z₀ : Finset g.Idx) :
    Cubes.enlargeIter 3 Z₀ ⊆ refine g G (activityCentre g G Z₀) :=
  subset_refine_cover _

/-- `Z₀` lies in `Z'₀`. -/
theorem subset_refine_activityCentre (Z₀ : Finset g.Idx) :
    Z₀ ⊆ refine g G (activityCentre g G Z₀) :=
  (Cubes.subset_enlargeIter 3 Z₀).trans (enlargeIter_subset_refine_activityCentre Z₀)

/-- `Z'₀` is the smallest union of cubes of `G` which contains `Z₀^{∼3}`. -/
theorem activityCentre_subset_iff {Z₀ : Finset g.Idx} {X : Finset G.Idx} :
    activityCentre g G Z₀ ⊆ X ↔ Cubes.enlargeIter 3 Z₀ ⊆ refine g G X :=
  cover_subset_iff

theorem activityCentre_mono {Z₀ Z₀' : Finset g.Idx} (h : Z₀ ⊆ Z₀') :
    activityCentre g G Z₀ ⊆ activityCentre g G Z₀' :=
  cover_mono (Cubes.enlargeIter_mono h 3)

/-- **`(Z₀ ∪ Z₀')' = Z'₀ ∪ (Z₀')'`** (Core, the proof of `lem:fluctuation-identity`(iii):
"`Z'₀ = ⋃ᵢ (Zⁱ₀)'`"). -/
theorem activityCentre_union (Z₀ Z₀' : Finset g.Idx) :
    activityCentre g G (Z₀ ∪ Z₀') = activityCentre g G Z₀ ∪ activityCentre g G Z₀' := by
  rw [activityCentre, Cubes.enlargeIter_union, cover_union, activityCentre, activityCentre]

end CubeGrid

/-! ### The marked sets on the coarser grid -/

namespace FluctuationGeometry

variable {T ι 𝔊 : Type*} {n : ℕ} (g G : CubeGrid n) (K : FluctuationGeometry T ι 𝔊 g.Idx)

/-- **The set `D_G` on the coarser grid** (Core, `lem:fluctuation-identity`): the cubes of the
grid `G` (the Core's `π_{n+1}`) which contain a cube of the set `D_G` of cubes of `g` (`π_n`),
when the side of `g` divides that of `G` (`CubeGrid.parent_cubeOf`).  A union of cubes of `G`
contains a cube of `D_G` iff it meets this set, and contains `D_G` iff it contains this set
(`markedCover_subset_iff`); the linked classes of the Core are
`Cubes.linkedClasses (K.markedCover g G)` (`Core/LinkedClasses.lean`). -/
def markedCover (x : 𝔊) : Finset G.Idx :=
  CubeGrid.cover g G (K.markedCubes x)

variable {g G K}

/-- The cubes of `G` in `D_G` on the coarser grid are the parents of the cubes of `D_G`. -/
theorem mem_markedCover {x : 𝔊} {c : G.Idx} :
    c ∈ K.markedCover g G x ↔ ∃ c' ∈ K.markedCubes x, CubeGrid.parent g G c' = c :=
  CubeGrid.mem_cover

/-- A union of cubes of `G` contains `D_G` iff it contains the cubes of `G` which contain a cube of
`D_G`. -/
theorem markedCover_subset_iff [NeZero n] {x : 𝔊} {Z : Finset G.Idx} :
    K.markedCover g G x ⊆ Z ↔ K.markedCubes x ⊆ CubeGrid.refine g G Z :=
  CubeGrid.cover_subset_iff

/-- The marked sets of a proper geometry are nonempty on the coarser grid. -/
theorem IsProper.markedCover_nonempty (hK : K.IsProper) (x : 𝔊) :
    (K.markedCover g G x).Nonempty :=
  (hK.markedCubes_nonempty x).image _

end FluctuationGeometry

/-! ### The geometry of a grid -/

namespace Scales

variable (S : Scales) (j : ℕ) (hj : j ≤ S.k) (g : CubeGrid S.size)
  (B₀ : Finset (Fin 4 × Site (S.cellNum j))) {ι 𝔊 : Type*}

/-- **The cube geometry of a grid** (Core, `def:fluctuation-data`): the bonds are those of a set
`B₀` of positive bonds of `T^{(j)}` (the Core's `S = 𝖻^*(Λ)` at `j = n`), the cubes are those of a
grid `g` of the fine lattice (the Core's `π_n`), and the cubes of a bond are the cubes which
contain an end of it (`Scales.endCubes`).  The domains and the sets `D_G` are given by their
cubes, with the sizes `d_n(Y)` of the domains; `Scales.stepGeometry`
(`Core/StepFluctuationGeometry.lean`) takes the domains `𝐃_n` of the grid. -/
@[simps]
def fluctuationGeometry (domainCubes : ι → Finset g.Idx) (size : ι → ℝ)
    (markedCubes : 𝔊 → Finset g.Idx) : FluctuationGeometry B₀ ι 𝔊 g.Idx where
  domainCubes := domainCubes
  size := size
  markedCubes := markedCubes
  endCubes b := S.endCubes j hj g {b.1}

variable {S j hj g B₀} {domainCubes : ι → Finset g.Idx} {size : ι → ℝ}
  {markedCubes : 𝔊 → Finset g.Idx}

/-- The cubes of a bond are the cubes of its two ends. -/
theorem mem_endCubes_fluctuationGeometry {b : B₀} {c : g.Idx} :
    c ∈ (S.fluctuationGeometry j hj g B₀ domainCubes size markedCubes).endCubes b ↔
      g.cubeOf ((S.cells j hj).centre b.1.2) = c ∨
        g.cubeOf ((S.cells j hj).centre (b.1.2 + unit _ b.1.1)) = c := by
  simp [mem_endCubes]

/-- **A bond has both ends in a union `X` of cubes if and only if its cubes lie in `X`.** -/
theorem endCubes_fluctuationGeometry_subset_iff {b : B₀} {X : Finset g.Idx} :
    (S.fluctuationGeometry j hj g B₀ domainCubes size markedCubes).endCubes b ⊆ X ↔
      (S.cells j hj).centre b.1.2 ∈ g.unionSites X ∧
        (S.cells j hj).centre (b.1.2 + unit _ b.1.1) ∈ g.unionSites X := by
  simp only [subset_iff, mem_endCubes_fluctuationGeometry, CubeGrid.mem_unionSites]
  exact ⟨fun h ↦ ⟨h (Or.inl rfl), h (Or.inr rfl)⟩, fun h c hc ↦ hc.elim (· ▸ h.1) (· ▸ h.2)⟩

/-- **The bonds of `S` in a union `X` of cubes** are the bonds of `S` in the set of the points of
`T^{(j)}` in `X` (`CoreLean.WilsonLoop.bondsIn`, `CubeGrid.pointsIn`). -/
theorem mem_bondsIn_fluctuationGeometry {b : B₀} {X : Finset g.Idx} :
    b ∈ (S.fluctuationGeometry j hj g B₀ domainCubes size markedCubes).bondsIn X ↔
      b.1 ∈ bondsIn (n := S.cellNum j) ((S.cells j hj).pointsIn (g.unionSites X)) := by
  rw [FluctuationGeometry.mem_bondsIn, endCubes_fluctuationGeometry_subset_iff]
  exact (WilsonLoop.mem_bondsIn.trans (and_congr CubeGrid.mem_pointsIn CubeGrid.mem_pointsIn)).symm

/-- `K.bondsIn X` is `B₀ ∩ (points of T^{(j)} in X)_b`, as a set of bonds of `T^{(j)}`. -/
theorem map_bondsIn_fluctuationGeometry (X : Finset g.Idx) :
    ((S.fluctuationGeometry j hj g B₀ domainCubes size markedCubes).bondsIn X).map
        (Function.Embedding.subtype (· ∈ B₀)) =
      B₀ ∩ bondsIn (n := S.cellNum j) ((S.cells j hj).pointsIn (g.unionSites X)) := by
  ext b
  simp only [mem_map, Function.Embedding.coe_subtype, mem_inter]
  constructor
  · rintro ⟨b', hb', rfl⟩
    exact ⟨b'.2, mem_bondsIn_fluctuationGeometry.1 hb'⟩
  · rintro ⟨hb, hb'⟩
    exact ⟨⟨b, hb⟩, mem_bondsIn_fluctuationGeometry.2 hb', rfl⟩

/-- **The cubes of the ends of a set `P` of bonds** are `Scales.endCubes P`. -/
theorem biUnion_endCubes_fluctuationGeometry (P : Finset B₀) :
    P.biUnion (S.fluctuationGeometry j hj g B₀ domainCubes size markedCubes).endCubes =
      S.endCubes j hj g (P.map (Function.Embedding.subtype (· ∈ B₀))) := by
  ext c
  simp only [mem_biUnion, mem_endCubes_fluctuationGeometry, mem_endCubes, mem_map,
    Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨b, hb, h⟩
    exact ⟨b, ⟨b, hb, rfl⟩, h⟩
  · rintro ⟨_, ⟨b, hb, rfl⟩, h⟩
    exact ⟨b, hb, h⟩

/-- **The geometry of a grid is proper** when the domains and the sets `D_G` are nonempty: every
bond has its ends in cubes. -/
theorem isProper_fluctuationGeometry (hY : ∀ y, (domainCubes y).Nonempty)
    (hG : ∀ G, (markedCubes G).Nonempty) :
    (S.fluctuationGeometry j hj g B₀ domainCubes size markedCubes).IsProper :=
  ⟨hY, hG, fun _ ↦ ⟨_, mem_endCubes_fluctuationGeometry.2 (Or.inl rfl)⟩⟩

end Scales

end CoreLean.WilsonLoop
