module

public import CoreLean.WilsonLoop.Core.ConnectedRefinement
public import CoreLean.WilsonLoop.Core.LocDomainGrid

/-!
# The localisation domains `𝐃_j` as sets of sites

The localisation domains of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:localisation`(iv)) at the scale `j ∈ [k]₀` are the connected unions of cubes of the grid
`π_j = π^M_j`; their class is `𝐃_j`.  On the indices of the cubes of a grid they are
`Cubes.domains` (the connected unions, `Cubes.IsConn`); this file describes them as sets of fine
sites, the form in which the pairs of the constructions take their domains (the family `D` of the
sets `𝔈°` of `IsEvaluationPair` and `IsEvaluationFamily`).

## Main definitions

* `CoreLean.WilsonLoop.CubeGrid.domainSites`: the sets of the sites of the connected unions of
  cubes of a grid.
* `CoreLean.WilsonLoop.CubeSystem.domainSites`: the class `𝐃_j` of a system of cubes, the domains
  of the grid `π_j` for `j ≤ k` and no domain for `j > k`.

## Main statements

* `CubeGrid.unionSites_mem_domainSites`, `CubeSystem.unionSites_mem_domainSites`: a union of cubes
  is a domain if and only if it is connected (the relation to `Cubes.domains`:
  `CubeGrid.domainSites_eq_image_domains`).
* `CubeGrid.mem_domainSites_iff_isUnion`, `CubeSystem.mem_domainSites_iff_isUnion`: a set of sites
  is a domain if and only if it is a union of cubes of the grid and its cubes are connected.
* `CubeGrid.univ_mem_domainSites`, `CubeSystem.univ_mem_domainSites`: the torus is a domain
  (`Cubes.isConn_univ`).
* `CubeGrid.domainSites_subset_of_dvd`, `CubeSystem.antitone_domainSites`: a domain of a coarser
  grid is a domain of a finer one (`𝐃_i ⊆ 𝐃_j` as sets of sites for `j ≤ i`), by
  `CubeGrid.IsConn.refine`.
* `CubeGrid.unionSites_cover_mem_domainSites`, `CubeSystem.exists_superset_mem_domainSites`: every
  domain of a finer grid lies in a domain of a coarser one, the union of the cubes of the coarser
  grid which meet it (`CubeGrid.IsConn.cover`).
* `CubeSystem.mem_domainSites_iff_isLocDomain`: the bridge to upstream's domains on the continuum
  torus (`RetainedSmallField.IsLocDomain`): a set of sites is a domain of `𝐃_j` if and only if it
  is nonempty and the closed union of its cells is a domain of upstream's `𝐃_j`.

## Implementation notes

* **The empty set is not a domain.**  `Cubes.IsConn` asks a connected graph, which is nonempty, and
  `Cubes.domains` (over which the sums `∑_{X ∈ 𝐃_j}` of the library run) has no empty union; the
  domains here follow it.  The Core's wording ("a connected union of cubes") and upstream's
  `IsLocDomain` admit the empty union (no cubes, no chains); the Core's sums over `𝐃_j` run over
  the domains which contain a point (`X ∋ z`), where the two agree.
* **Scales above the top.**  The class `𝐃_j` is defined for `j ∈ [k]₀`; `CubeSystem.domainSites j`
  is empty for `j > k`, so that it is a family indexed by `ℕ`, as the sets `𝔈°` take it, and the
  pairs of these sets at a scale `j` lie at `j ≤ k`.
* The name: the docstrings of the sets `𝔈°` call `D` the *admissible domains*; these are the
  localisation domains of `def:localisation`(iv), not the admissible systems of parameters of
  `def:admissible`.

## References

* Core `def:grids`, `def:localisation`(i), (iv), the remark after `def:grids` (nested grids),
  `def:evaluation-pairs`, the sets `𝔈°` before `prop:deep-membership`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The whole torus of cubes is connected**: the indices `(ℤ/mℤ)⁴` form a connected union, the
box of all the indices about `0` (`isConn_valMinAbs_box`). -/
theorem Cubes.isConn_univ {m : ℕ} [NeZero m] : Cubes.IsConn (univ : Finset (Fin 4 → ZMod m)) := by
  have h := isConn_valMinAbs_box (n := m) 0 (A := fun _ ↦ -(m : ℤ)) (B := fun _ ↦ (m : ℤ))
    (fun _ ↦ by simp) (fun _ ↦ by simp)
  convert h using 1
  ext x
  simp only [mem_univ, mem_filter, true_and, Pi.zero_apply, sub_zero, true_iff]
  intro ν
  have := ZMod.natAbs_valMinAbs_le (x ν)
  have h2 : m / 2 ≤ m := Nat.div_le_self _ _
  omega

namespace CubeGrid

variable {n : ℕ} [NeZero n]

/-- **The localisation domains of a grid, as sets of sites** (Core, `def:localisation`(i), (iv)):
the sets of the sites of the connected unions of cubes of the grid (`Cubes.IsConn`). -/
def domainSites (g : CubeGrid n) : Set (Finset (Site n)) :=
  g.unionSites '' {Y | Cubes.IsConn Y}

variable {g G : CubeGrid n} {X : Finset (Site n)} {Y : Finset g.Idx}

theorem mem_domainSites : X ∈ g.domainSites ↔ ∃ Y : Finset g.Idx, Cubes.IsConn Y ∧
    g.unionSites Y = X :=
  Iff.rfl

/-- **A union of cubes is a domain if and only if it is connected.** -/
@[simp]
theorem unionSites_mem_domainSites : g.unionSites Y ∈ g.domainSites ↔ Cubes.IsConn Y :=
  unionSites_injective.mem_set_image

/-- The domains are the images of the connected unions of `Cubes.domains`. -/
theorem domainSites_eq_image_domains [DecidableEq (Site n)] :
    g.domainSites = ((Cubes.domains g.num).image g.unionSites : Set (Finset (Site n))) := by
  ext X
  simp [mem_domainSites]

theorem finite_domainSites : g.domainSites.Finite := by
  classical
  rw [domainSites_eq_image_domains]
  exact Finset.finite_toSet _

theorem IsUnion.of_mem_domainSites (hX : X ∈ g.domainSites) : g.IsUnion X := by
  obtain ⟨Y, -, rfl⟩ := hX
  exact isUnion_unionSites Y

/-- The cubes of a domain form a connected union. -/
theorem isConn_inner_of_mem_domainSites (hX : X ∈ g.domainSites) : Cubes.IsConn (g.inner X) := by
  obtain ⟨Y, hY, rfl⟩ := hX
  rwa [inner_unionSites]

/-- **A set of sites is a domain if and only if it is a union of cubes of the grid whose cubes are
connected.** -/
theorem mem_domainSites_iff_isUnion :
    X ∈ g.domainSites ↔ g.IsUnion X ∧ Cubes.IsConn (g.inner X) :=
  ⟨fun hX ↦ ⟨.of_mem_domainSites hX, isConn_inner_of_mem_domainSites hX⟩,
    fun ⟨hU, hc⟩ ↦ ⟨_, hc, hU.unionSites_inner⟩⟩

/-- **The torus is a domain**: the union of all the cubes of the grid is connected
(`Cubes.isConn_univ`). -/
@[simp]
theorem univ_mem_domainSites : (univ : Finset (Site n)) ∈ g.domainSites :=
  ⟨univ, Cubes.isConn_univ, g.unionSites_univ⟩

/-- A domain is nonempty. -/
theorem nonempty_of_mem_domainSites (hX : X ∈ g.domainSites) : X.Nonempty := by
  obtain ⟨Y, hY, rfl⟩ := hX
  exact unionSites_nonempty.2 hY.nonempty

/-- **A domain of a coarser grid is a domain of a finer grid** (Core, `def:localisation`(i), the
remark after `def:grids`): a connected union of cubes of `G` is a connected union of the cubes of
`g` in it (`CubeGrid.IsConn.refine`). -/
theorem domainSites_subset_of_dvd (h : g.side ∣ G.side) : G.domainSites ⊆ g.domainSites := by
  rintro _ ⟨Y, hY, rfl⟩
  exact ⟨refine g G Y, IsConn.refine h hY, unionSites_refine h Y⟩

/-- **The union of the cubes of a coarser grid which meet a domain is a domain** (Core, the remark
after `def:grids`; `CubeGrid.IsConn.cover`). -/
theorem unionSites_cover_mem_domainSites (h : g.side ∣ G.side) (hY : Cubes.IsConn Y) :
    G.unionSites (cover g G Y) ∈ G.domainSites :=
  unionSites_mem_domainSites.2 (IsConn.cover h hY)

/-- **A domain of a finer grid in a union `Λ` of cubes of a coarser grid lies in a domain of the
coarser grid in `Λ`**: the union of the cubes of the coarser grid which meet it, the smallest union
of cubes of the coarser grid which contains it (`CubeGrid.cover_subset_iff_unionSites`). -/
theorem exists_superset_mem_domainSites_subset (h : g.side ∣ G.side) (hX : X ∈ g.domainSites)
    {Λ : Finset (Site n)} (hΛ : G.IsUnion Λ) (hXΛ : X ⊆ Λ) :
    ∃ X' ∈ G.domainSites, X ⊆ X' ∧ X' ⊆ Λ := by
  obtain ⟨Y, hY, rfl⟩ := hX
  refine ⟨_, unionSites_cover_mem_domainSites h hY, unionSites_subset_cover h Y, ?_⟩
  calc G.unionSites (cover g G Y) ⊆ G.unionSites (G.inner Λ) :=
        unionSites_mono ((cover_subset_iff_unionSites h).2 (hXΛ.trans hΛ.unionSites_inner.ge))
    _ = Λ := hΛ.unionSites_inner

/-- **Every domain of a finer grid lies in a domain of a coarser grid.** -/
theorem exists_superset_mem_domainSites (h : g.side ∣ G.side) (hX : X ∈ g.domainSites) :
    ∃ X' ∈ G.domainSites, X ⊆ X' :=
  let ⟨X', hX', hXX', _⟩ :=
    exists_superset_mem_domainSites_subset h hX (fun _ _ ↦ subset_univ _) (subset_univ X)
  ⟨X', hX', hXX'⟩

end CubeGrid

namespace CubeSystem

variable {C : CubeSystem} {j i : ℕ} {X : Finset (Site C.size)}

variable (C) in
/-- **The class `𝐃_j` of the localisation domains at the scale `j`, as sets of sites** (Core,
`def:localisation`(iv)): the sets of the sites of the connected unions of cubes of the grid
`π_j = π^M_j`, for `j ≤ k`; there is no domain at a scale `j > k`.  This is the family of the
admissible domains at which the Core forms the sets `𝔈_j(X; ρ)` and `𝔈°_j(X; ρ̄)` (the parameter
`D` of `IsEvaluationPair` and `IsEvaluationFamily`). -/
def domainSites (j : ℕ) : Set (Finset (Site C.size)) :=
  ⋃ hj : j ≤ C.k, (C.pi j hj).domainSites

theorem mem_domainSites : X ∈ C.domainSites j ↔ ∃ hj : j ≤ C.k, X ∈ (C.pi j hj).domainSites :=
  Set.mem_iUnion

theorem domainSites_eq_of_le (hj : j ≤ C.k) : C.domainSites j = (C.pi j hj).domainSites :=
  iSup_pos hj

theorem domainSites_eq_empty_of_lt (hj : C.k < j) : C.domainSites j = ∅ :=
  iSup_neg hj.not_ge

theorem le_k_of_mem_domainSites (hX : X ∈ C.domainSites j) : j ≤ C.k :=
  (mem_domainSites.1 hX).1

/-- **A set of sites is a domain of `𝐃_j` if and only if `j ≤ k` and it is a union of cubes of
`π_j` whose cubes are connected.** -/
theorem mem_domainSites_iff_isUnion :
    X ∈ C.domainSites j ↔
      ∃ hj : j ≤ C.k, (C.pi j hj).IsUnion X ∧ Cubes.IsConn ((C.pi j hj).inner X) := by
  simp only [mem_domainSites, CubeGrid.mem_domainSites_iff_isUnion]

variable (C) in
/-- **The torus is a domain of `𝐃_j`** for `j ≤ k` (Core, the proof of `thm:collected-step`: in the
torus settings all the domains of the sequences are the torus). -/
theorem univ_mem_domainSites (hj : j ≤ C.k) : (univ : Finset (Site C.size)) ∈ C.domainSites j :=
  mem_domainSites.2 ⟨hj, CubeGrid.univ_mem_domainSites⟩

/-- **A union of cubes of `π_j` is a domain of `𝐃_j` if and only if it is connected**; with
`Cubes.mem_domains`, the domains of `𝐃_j` are the images of `Cubes.domains` of the grid `π_j`. -/
@[simp]
theorem unionSites_mem_domainSites (hj : j ≤ C.k) {Y : Finset (C.pi j hj).Idx} :
    (C.pi j hj).unionSites Y ∈ C.domainSites j ↔ Cubes.IsConn Y := by
  rw [domainSites_eq_of_le hj, CubeGrid.unionSites_mem_domainSites]

theorem finite_domainSites (j : ℕ) : (C.domainSites j).Finite :=
  Set.finite_iUnion fun _ ↦ CubeGrid.finite_domainSites

theorem nonempty_of_mem_domainSites (hX : X ∈ C.domainSites j) : X.Nonempty :=
  let ⟨_, h⟩ := mem_domainSites.1 hX
  CubeGrid.nonempty_of_mem_domainSites h

variable (C) in
/-- **The domains of a coarser scale are domains of the finer scales**: for `j ≤ i`, a connected
union of cubes of `π_i` is a connected union of cubes of `π_j` (`𝐃_i ⊆ 𝐃_j` as sets of sites). -/
theorem antitone_domainSites : Antitone C.domainSites := fun j i hji X hX ↦ by
  obtain ⟨hi, hX⟩ := mem_domainSites.1 hX
  exact mem_domainSites.2 ⟨hji.trans hi,
    CubeGrid.domainSites_subset_of_dvd (C.pi_side_dvd_pi_of_le hji hi) hX⟩

/-- **A domain of `𝐃_j` in a union `Λ` of cubes of `π_i` lies in a domain of `𝐃_i` in `Λ`**, for
`j ≤ i ≤ k`: the union of the cubes of `π_i` which meet it. -/
theorem exists_superset_mem_domainSites_subset (hX : X ∈ C.domainSites j) (hji : j ≤ i)
    (hi : i ≤ C.k) {Λ : Finset (Site C.size)} (hΛ : (C.pi i hi).IsUnion Λ) (hXΛ : X ⊆ Λ) :
    ∃ X' ∈ C.domainSites i, X ⊆ X' ∧ X' ⊆ Λ := by
  obtain ⟨hj, hX⟩ := mem_domainSites.1 hX
  rw [domainSites_eq_of_le hi]
  exact CubeGrid.exists_superset_mem_domainSites_subset (C.pi_side_dvd_pi_of_le hji hi) hX hΛ hXΛ

/-- **Every domain of `𝐃_j` lies in a domain of `𝐃_i`** for `j ≤ i ≤ k`. -/
theorem exists_superset_mem_domainSites (hX : X ∈ C.domainSites j) (hji : j ≤ i) (hi : i ≤ C.k) :
    ∃ X' ∈ C.domainSites i, X ⊆ X' :=
  let ⟨X', hX', hXX', _⟩ :=
    exists_superset_mem_domainSites_subset hX hji hi (fun _ _ ↦ subset_univ _) (subset_univ X)
  ⟨X', hX', hXX'⟩

/-! ### The bridge to upstream's domains on the torus -/

open RetainedSmallField in
/-- **The domains of `𝐃_j` are upstream's domains** (`RetainedSmallField.IsLocDomain`, on the
continuum torus, for a sequence of domains with the block size `M` of the system): a set of sites
is a domain of `𝐃_j` if and only if it is nonempty and the closed union of its cells is a domain
of upstream's `𝐃_j` (which admits the empty set). -/
theorem mem_domainSites_iff_isLocDomain {R : ℕ} [NeZero R]
    (D : DomainSeq C.toScales C.eM C.eM_le_mT R) (hj : j ≤ C.k) :
    X ∈ C.domainSites j ↔ X.Nonempty ∧ IsLocDomain D.toSeqDom j (C.toTorus X) := by
  rw [DomainSeq.isLocDomain_iff (D := D) hj, domainSites_eq_of_le hj]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    exact ⟨CubeGrid.unionSites_nonempty.2 hY.nonempty, Y, .inr hY, rfl⟩
  · rintro ⟨hne, Y, hY | hY, hXY⟩
    · subst hY
      rw [CubeGrid.unionSites_empty, Scales.toTorus_injective.eq_iff] at hXY
      exact absurd hne (by simp [← hXY])
    · exact ⟨Y, hY, (Scales.toTorus_injective hXY).symm⟩

end CubeSystem

end CoreLean.WilsonLoop
