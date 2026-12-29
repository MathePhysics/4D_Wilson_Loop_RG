module

public import CoreLean.RetainedMinimalSequence
public import CoreLean.WilsonLoop.Core.SequenceSupport
public import CoreLean.WilsonLoop.Core.SeqDomBridge

/-!
# The minimal sequences on the torus — our `minimalSeq` is upstream's

`def:minimal-sequence` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) has two
formalisations in `CoreLean`: ours, `CoreLean.WilsonLoop.minimalSeq`
(`Core/MinimalSequence.lean`), a `CoreLean.WilsonLoop.DomainSeq` whose domains are `Finset`s of
fine sites, and upstream's `CoreLean.RetainedSmallField.minimalSeq`
(`CoreLean/RetainedMinimalSequence.lean`), a `CoreLean.Lattices.SeqDom` whose domains are subsets
of the continuum torus.  This file shows that they are the same sequence: the map
`CoreLean.WilsonLoop.DomainSeq.toSeqDom` (closed unions of fine cells, `Core/SeqDomBridge.lean`)
sends ours to upstream's, so that upstream's results on its minimal sequences hold for ours.

## Main statements

* `CoreLean.WilsonLoop.Scales.toTorus_deep`, `CoreLean.WilsonLoop.Scales.toTorus_deep_add_one`: our
  deep cubes (`CoreLean.WilsonLoop.CubeGrid.deep`) are upstream's sets of grid cubes far from the
  complement.
* `CoreLean.WilsonLoop.toTorus_minimalDomain`: our domains `Ω_m(X)` are upstream's
  (`CoreLean.RetainedSmallField.minimalDomain`).
* `CoreLean.WilsonLoop.toSeqDom_minimalSeq`: **our minimal sequence is upstream's**;
  `CoreLean.WilsonLoop.toSeqDom_minimalSeq_Ω`, `CoreLean.WilsonLoop.toSeqDom_minimalSeq_detSet`:
  their domains and determining sets `𝐁_n(X)`.
* `CoreLean.WilsonLoop.DomainSeq.isCubeUnion_toTorus_iff`: upstream's unions of grid cubes
  (`CoreLean.RetainedSmallField.IsCubeUnion`) are ours;
  `CoreLean.WilsonLoop.DomainSeq.isCubeUnion_gridSide_toTorus_unionSites`, ours are upstream's
  unions of cubes of `π_j`.
* `CoreLean.WilsonLoop.retainedSupportWideCollar_minimalSeq`: upstream's
  `CoreLean.RetainedSmallField.minimal_support_collar` on our minimal sequences: under the first
  condition `M_c ≥ L R₂ M₁` of `eq:layer-condition`, every point within `R₂ M₁ a₁` of `Ω₁(X)` lies
  in `X` (the remark after `def:minimal-sequence`).

## Implementation notes

* **The parameters.**  Upstream's `minimalSeq T m₁ mc X n` reads only `L`, `k`, `m_𝕋` of the
  sequence `T`; the bridge takes for `T` the image `D.toSeqDom` of any of our sequences of the
  same scales.  Upstream's distance `M₁ = L^{m₁}` is a power of `L`, ours (`minimalSeq S eMc M₁`)
  any natural number: the bridge is for `M₁ = L^{m₁}`, and `mc = eMc`, `X ↦ S.toTorus X`.
  No condition on the numbers is needed.
* **Distances.**  Upstream measures the separations with the infimum `CoreLean.Lattices.setDist`
  of the distances of the points of the torus, ours with the `ℓ^∞`-distance of the fine sites
  (`DistGE d A B`: `|x - y|_∞ - 1 ≥ d`).  The two agree because the distance from the complement of
  a closed union of cells is a whole number of fine spacings
  (`Scales.exists_setDist_compl_toTorus_eq`, `Scales.le_setDist_compl_toTorus_iff`,
  `Scales.lt_setDist_compl_toTorus_iff`, in `Core/SeqDomBridge.lean`).
* **Dependent types.**  The points of `D.toSeqDom` and of upstream's `minimalSeq D.toSeqDom …` are
  the points of `Tor (ellT S.L S.mT)` only after unfolding, so an equality of two `SeqDom`s cannot
  be rewritten in a statement about their points.  The fields are transported with `congr`
  (`toSeqDom_minimalSeq_detSet`), or stated directly (`toSeqDom_minimalSeq_Ω`).

## References

* Core, `def:minimal-sequence` and the remark after it, `eq:layer-condition`, `def:support`,
  `def:grids`, `def:lattices`.
-/

@[expose] public section

open Set

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices

namespace Scales

variable {S : Scales}

/-! ### The deep cubes of a grid on the torus -/

/-- **Our deep cubes are upstream's, for the separation "at least `d a₀`"**: the closed union of
the cells of the cubes of the grid of side `L^e` which lie in `X` at the distance `d` from `Xᶜ`
(`CoreLean.WilsonLoop.CubeGrid.deep`) is the union of the closed cubes of side `a_e`, centred at the
points of `T^{(e)}`, which lie in the cells of `X` at the distance at least `d a₀` from their
complement (the form of `Ω₁(X)` in upstream's `CoreLean.RetainedSmallField.minimalFirst`). -/
theorem toTorus_deep {e : ℕ} (he : e ≤ S.mT + S.k) (X : Finset (Site S.size)) (d : ℕ) :
    S.toTorus ((S.grid e he).deep X d) = ⋃ c ∈ {c | c ∈ Lat (ellT S.L S.mT) (sp S.L S.k e) ∧
      cell (sp S.L S.k e) c ⊆ S.toTorus X ∧ ((S.toTorus X)ᶜ.Nonempty →
        d * eta S.L S.k ≤ setDist (S.toTorus X)ᶜ (cell (sp S.L S.k e) c))},
      cell (sp S.L S.k e) c := by
  refine toTorus_unionSites_of_mem_iff he fun i ↦ ?_
  rw [CubeGrid.mem_deepCubes, ← toTorus_sites, toTorus_subset_toTorus_iff]
  exact and_congr_right fun h ↦
    (le_setDist_compl_toTorus_iff h ⟨_, CubeGrid.centre_mem_sites i⟩ d).symm

/-- **Our deep cubes are upstream's, for the separation "greater than `r a₀`"**: as `toTorus_deep`,
with the distance `r + 1` of `DistGE` for the strict separation `r a₀` (the form of `Ω_{n+1}(X)` in
upstream's `CoreLean.RetainedSmallField.minimalNext`). -/
theorem toTorus_deep_add_one {e : ℕ} (he : e ≤ S.mT + S.k) (X : Finset (Site S.size)) (r : ℕ) :
    S.toTorus ((S.grid e he).deep X (r + 1)) = ⋃ c ∈ {c | c ∈ Lat (ellT S.L S.mT) (sp S.L S.k e) ∧
      cell (sp S.L S.k e) c ⊆ S.toTorus X ∧ ((S.toTorus X)ᶜ.Nonempty →
        r * eta S.L S.k < setDist (S.toTorus X)ᶜ (cell (sp S.L S.k e) c))},
      cell (sp S.L S.k e) c := by
  refine toTorus_unionSites_of_mem_iff he fun i ↦ ?_
  rw [CubeGrid.mem_deepCubes, ← toTorus_sites, toTorus_subset_toTorus_iff]
  exact and_congr_right fun h ↦
    (lt_setDist_compl_toTorus_iff h ⟨_, CubeGrid.centre_mem_sites i⟩ r).symm

end Scales

/-! ### Unions of grid cubes -/

namespace DomainSeq

open Scales

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)

/-- Upstream's side `L^a a_j` of the cubes of the grid `π^{L^a}_j`, on the torus of a sequence of
the scales, is `a_{a + j}`. -/
@[simp]
theorem gridSide_toSeqDom_pow (a j : ℕ) :
    RetainedSmallField.gridSide D.toSeqDom (D.toSeqDom.L ^ a) j = sp S.L S.k (a + j) :=
  natCast_pow_mul_sp S.L S.k a j

/-- **Upstream's unions of grid cubes are ours** (Core, `def:grids`): the closed union of the cells
of a set `X` of fine sites is a union of closed cubes of side `a_{e'}` centred at points of
`T^{(e')}` (`CoreLean.RetainedSmallField.IsCubeUnion`) if and only if `X` is a union of cubes of
the grid of side `L^{e'}`. -/
theorem isCubeUnion_toTorus_iff {e' : ℕ} (he' : e' ≤ S.mT + S.k) {X : Finset (Site S.size)} :
    RetainedSmallField.IsCubeUnion D.toSeqDom (sp S.L S.k e') (S.toTorus X) ↔
      (S.grid e' he').IsUnion X := by
  refine ⟨fun ⟨C, hC, hX⟩ x hx x' hx' ↦ ?_, fun hX ↦
    Scales.exists_toTorus_eq_biUnion_cell he' hX⟩
  have hX' : S.toTorus X = ⋃ c ∈ C, cell (sp S.L S.k e') c := hX
  have hmem := emb_mem_toTorus.2 hx
  rw [hX'] at hmem
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hmem
  obtain ⟨i, rfl⟩ := (mem_lat_iff_exists_centre S he').1 (hC hc)
  have hi : (S.grid e' he').cubeOf x = i :=
    CubeGrid.mem_sites.1 ((emb_mem_cell_centre_iff he').1 hxc)
  rw [hi] at hx'
  refine emb_mem_toTorus.1 ?_
  rw [hX']
  exact mem_iUnion₂.2 ⟨_, hc, (emb_mem_cell_centre_iff he').2 hx'⟩

/-- **A union of cubes of a grid is a union of upstream's grid cubes**: the closed union of the
cells of the cubes `F` of the grid of side `L^{e'}` is a union of closed cubes of side `a_{e'}`
centred at points of `T^{(e')}`. -/
theorem isCubeUnion_toTorus_unionSites {e' : ℕ} (he' : e' ≤ S.mT + S.k)
    (F : Finset (S.grid e' he').Idx) :
    RetainedSmallField.IsCubeUnion D.toSeqDom (sp S.L S.k e')
      (S.toTorus ((S.grid e' he').unionSites F)) :=
  (D.isCubeUnion_toTorus_iff he').2 (CubeGrid.isUnion_unionSites F)

/-- **A union of cubes of `π_j` is a union of cubes of upstream's grid `π_j`** of the side
`M a_j`, `M = L^e` the block size of `D.toSeqDom` (`CoreLean.RetainedSmallField.gridSide`): the
form of `isCubeUnion_toTorus_unionSites` in upstream's statements. -/
theorem isCubeUnion_gridSide_toTorus_unionSites {j : ℕ} (hj : e + j ≤ S.mT + S.k)
    (F : Finset (S.grid (e + j) hj).Idx) :
    RetainedSmallField.IsCubeUnion D.toSeqDom
      (RetainedSmallField.gridSide D.toSeqDom (D.toSeqDom.L ^ D.toSeqDom.mM) j)
      (S.toTorus ((S.grid (e + j) hj).unionSites F)) := by
  rw [gridSide_toSeqDom_pow]
  exact D.isCubeUnion_toTorus_unionSites hj F

end DomainSeq

/-! ### The minimal sequences -/

section MinimalSequence

open Scales

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)
  (eMc m₁ : ℕ) (X : Finset (Site S.size))

/-- **Our domains `Ω_m(X)` are upstream's** (Core, `def:minimal-sequence`): for the distance
`M₁ = L^{m₁}`, the closed union of the cells of our `Ω_m(X)` (`CoreLean.WilsonLoop.minimalDomain`)
is upstream's `Ω_m(X)` (`CoreLean.RetainedSmallField.minimalDomain`) of the closed union of the
cells of `X`, on the torus of any sequence `D` of the scales, as long as the grid `π^{M_c}_m` fits
into the torus. -/
theorem toTorus_minimalDomain : ∀ {m : ℕ}, eMc + m ≤ S.mT + S.k →
    S.toTorus (minimalDomain S eMc (S.L ^ m₁) X m) =
      RetainedSmallField.minimalDomain D.toSeqDom m₁ eMc (S.toTorus X) m
  | 0, _ => by rw [minimalDomain_zero, toTorus_univ]; rfl
  | 1, h => by
    rw [minimalDomain_one h, toTorus_deep]
    simp only [RetainedSmallField.minimalDomain, RetainedSmallField.minimalFirst,
      RetainedSmallField.cubesOf, DomainSeq.gridSide_toSeqDom_pow, Nat.cast_pow]
    rfl
  | m + 2, h => by
    rw [minimalDomain_add_two h, toTorus_deep_add_one,
      toTorus_minimalDomain (m := m + 1) (by omega)]
    have e : ((27 * S.L ^ eMc * S.L ^ (m + 1) : ℕ) : ℝ) * eta S.L S.k =
        27 * sp S.L S.k (eMc + (m + 1)) := by
      rw [← natCast_pow_mul_sp, sp_eq_natCast_mul_eta]
      push_cast
      ring
    simp only [RetainedSmallField.minimalDomain, RetainedSmallField.minimalDomainRec,
      RetainedSmallField.minimalNext, RetainedSmallField.cubesOf,
      DomainSeq.gridSide_toSeqDom_pow, e]
    rfl

variable (heMc : eMc ≤ S.mT) (n : ℕ) (hn : n ≤ S.k)

/-- **The domains of our minimal sequence are upstream's** (Core, `def:minimal-sequence`,
`eq:minimal-sequence`): for `M₁ = L^{m₁}`, the domains of our minimal sequence of the order `n` on
the torus are those of upstream's minimal sequence of the closed union of the cells of `X`. -/
theorem toSeqDom_minimalSeq_Ω (j : ℕ) :
    (minimalSeq S eMc (S.L ^ m₁) X heMc n hn).toSeqDom.Ω j =
      (RetainedSmallField.minimalSeq D.toSeqDom m₁ eMc (S.toTorus X) n hn heMc).Ω j := by
  rw [DomainSeq.toSeqDom_Ω, minimalSeq_Ω]
  by_cases h : j ≤ n
  · rw [minimalΩ_of_le h]
    exact (toTorus_minimalDomain D eMc m₁ X (by omega)).trans
      (RetainedSmallField.minimalSeq_Ω (S := D.toSeqDom) (m₁ := m₁) (X := S.toTorus X) hn heMc
        h).symm
  · rw [minimalΩ_of_lt (by omega), toTorus_empty]
    exact (RetainedSmallField.minimalSeq_Ω_of_lt (S := D.toSeqDom) (m₁ := m₁)
      (X := S.toTorus X) hn heMc (Nat.lt_of_not_ge h)).symm

/-- **Our minimal sequence is upstream's** (Core, `def:minimal-sequence`): for the distance
`M₁ = L^{m₁}`, our minimal sequence of the order `n` of `X` (`CoreLean.WilsonLoop.minimalSeq`), as a
sequence of domains on the torus (`CoreLean.WilsonLoop.DomainSeq.toSeqDom`), is upstream's minimal
sequence (`CoreLean.RetainedSmallField.minimalSeq`) of the closed union of the cells of `X`, formed
on the torus of any sequence `D` of the scales (it reads only `L`, `k`, `m_𝕋`); both have the block
size `M_c = L^{eMc}` and the separation `27`. -/
theorem toSeqDom_minimalSeq :
    (minimalSeq S eMc (S.L ^ m₁) X heMc n hn).toSeqDom =
      RetainedSmallField.minimalSeq D.toSeqDom m₁ eMc (S.toTorus X) n hn heMc := by
  unfold DomainSeq.toSeqDom RetainedSmallField.minimalSeq
  congr 1
  funext j
  exact toSeqDom_minimalSeq_Ω D eMc m₁ X heMc n hn j

/-- **The determining set `𝐁_n(X)` of our minimal sequence is upstream's**
(`CoreLean.RetainedSmallField.minimalDetSet`, Core `def:minimal-sequence`). -/
theorem toSeqDom_minimalSeq_detSet :
    (minimalSeq S eMc (S.L ^ m₁) X heMc n hn).toSeqDom.detSet =
      RetainedSmallField.minimalDetSet D.toSeqDom m₁ eMc (S.toTorus X) n hn heMc :=
  congr($(toSeqDom_minimalSeq D eMc m₁ X heMc n hn).detSet)

/-- **`X` has upstream's collar of the width `R₂ M₁ a₁` about the first domain of its minimal
sequences** (Core, the remark after `def:minimal-sequence`, under the first condition
`M_c ≥ L R₂ M₁` of `eq:layer-condition`): upstream's
`CoreLean.RetainedSmallField.minimal_support_collar` on our minimal sequences.  For a union `X` of
cubes of `π^{M_c}_j`, `j ≥ 1`, every point of the torus within the distance `R₂ M₁ a₁` of the
cells of `Ω₁(X)` lies in the cells of `X` (`Ω₁(X)` lies at the distance `M_c a₁ ≥ L R₂ M₁ a₁` from
the complement of `X`).  Our support of the minimal sequences (`def:support`), which needs only
`R₂ M₁ ≤ M_c`, is `CoreLean.WilsonLoop.CubeGrid.IsUnion.minimalSeqSupport`. -/
theorem retainedSupportWideCollar_minimalSeq {j : ℕ} (hj : 1 ≤ j)
    (hjk : eMc + j ≤ S.mT + S.k) (hX : (S.grid (eMc + j) hjk).IsUnion X) {R₂ : ℕ}
    (hMc : S.L * R₂ * S.L ^ m₁ ≤ S.L ^ eMc) :
    RetainedVariational.RetainedSupportWideCollar (minimalSeq S eMc (S.L ^ m₁) X heMc n hn).toSeqDom
      m₁ R₂ (S.toTorus X) := by
  set M := minimalSeq S eMc (S.L ^ m₁) X heMc n hn
  have hX' : RetainedSmallField.IsCubeUnion M.toSeqDom
      (RetainedSmallField.gridSide M.toSeqDom (M.toSeqDom.L ^ eMc) j) (S.toTorus X) := by
    rw [M.gridSide_toSeqDom_pow]
    exact (M.isCubeUnion_toTorus_iff hjk).2 hX
  have h := RetainedSmallField.minimal_support_collar (S := M.toSeqDom) hj hjk hn heMc hX' hMc
  intro x hx y hy
  exact h x hx y (toSeqDom_minimalSeq_Ω M eMc m₁ X heMc n hn 1 ▸ hy)

end MinimalSequence

end WilsonLoop

end CoreLean
