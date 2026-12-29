module

public import CoreLean.WilsonLoop.Core.SupportFieldCast
public import CoreLean.WilsonLoop.Core.TorusChain
public import CoreLean.WilsonLoop.Core.Variational

/-!
# Two readings of the same lattices: `Scales.IsDilation`

The scales of a run of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:lattices`;
`CoreLean.WilsonLoop.Scales`) record the number `k` of steps and the side `2L^{m_𝕋}` of the torus
in the units `a_k = 1`.  The same lattices read in the units of another scale have `(k', m_𝕋')`
with `m_𝕋' + k' = m_𝕋 + k`: the fine lattice `T^{(0)}` and every lattice `T^{(j)}` have the same
number of points per side, and every length is multiplied by `λ = L^{k-k'}`.  This is the change
of units of [WL] (the proof of `lem:infinite-volume`), and the relation between the torus `𝕋_m` of
the step `n + 1` and the torus `𝕋_{m+n-j}` of the step `j + 1` (`Scales.torusChain`).

This file defines the relation and transports along it the objects of the variational problem
which are built from the lattices: the cells, the averages, the data, the sequences of domains,
their layers and the plaquettes of the data.  `Core/SeqDomDilation.lean` is the counterpart for
upstream's sequences `CoreLean.Lattices.SeqDom`, whose torus is a torus of side `2L^{m_𝕋}`.

## Main definitions

* `CoreLean.WilsonLoop.Scales.IsDilation S S'`: the same `L` and `m_𝕋' + k' = m_𝕋 + k`.
* `CoreLean.WilsonLoop.Scales.dilationFactor S S'`: the factor `λ = L^{k-k'}` of the lengths.
* `CoreLean.WilsonLoop.Data.cast h V`: data for `S` as data for `S'`.
* `CoreLean.WilsonLoop.DomainSeq.IsDilation h D D'`: the domains of `D'` are those of `D`,
  transported to the fine lattice of `S'`.

## Main statements

* `Scales.isDilation_torusChain`: the two readings of a torus of the chain, with the factor
  `L^{n-j}` (`Scales.dilationFactor_torusChain`).
* `Scales.IsDilation.size_eq`, `cellNum_eq`: the lattices have the same sizes;
  `IsDilation.spacing_eq`: every spacing is multiplied by `λ`, so that the ratios of spacings are
  the same (`IsDilation.spacing_div_spacing`).
* `Data.ofLayer_cast`, `Data.background_cast`: the data of one layer and the background of the data
  are transported.
* `Scales.IsDilation.centre_cells_cast`, `cubeOf_cells_cast`, `fieldAverage_cast`: the cells and
  the averages `M^j` commute with the transport.
* `Scales.IsDilation.plaqCornerSites_cast`, `DomainSeq.IsDilation.cast_mem_layerBonds_iff`,
  `cast_mem_layerPlaquettes_iff`, `dataPlaqField_cast`, `sc_cast`: the bonds and the plaquettes of
  the layers, the data on the plaquettes and the scale of a site are transported.
* `DomainSeq.IsDilation.Ω_eq_empty_of_lt`: the domains beyond the last scale of either reading are
  empty, so that the conditions of the variational problem at those scales are vacuous.

## Implementation notes

* **A relation.**  The two scales of the application are given (`Scales.torusChain n e m` and
  `Scales.torusChain j e (m + (n - j))`), and their sizes `2L^{m_𝕋 + k}` agree only
  propositionally, so the relation takes both as they are and the objects are transported by the
  casts of `Lattice/ConfigCast.lean` along `size_eq` and `cellNum_eq`, the pattern of
  `Core/UnitFormDataCast.lean`.  The cells of the two readings are grids on lattices of equal
  sizes with equal sides (`CubeGrid.centre_cast`, `CubeGrid.cubeOf_cast`).
* **The scales beyond `k'`.**  A sequence of domains related to one on `S'` has `Ω_j = ∅` for
  `j > k'` (`Ω_eq_empty_of_lt`): its layers, bonds and plaquettes at those scales are empty.

## References

* Core, `def:lattices`, `def:sequence`, `def:regular-data`, `def:regular-fields`.
* [WL], the proof of `lem:infinite-volume` (the change of units).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### Grids on lattices of equal sizes -/

namespace CubeGrid

variable {n n' : ℕ} {g : CubeGrid n} {g' : CubeGrid n'}

/-- **The centres of two grids of the same side on lattices of equal sizes** correspond under the
transport of the sites. -/
theorem centre_cast (e : n = n') (hs : g'.side = g.side) (hnum : g.num = g'.num) (c : g.Idx) :
    g'.centre (Site.cast hnum c) = (g.centre c).cast e := by
  subst e
  obtain ⟨s, m, hodd, hsm⟩ := g
  obtain ⟨s', m', hodd', hsm'⟩ := g'
  obtain rfl : s' = s := hs
  obtain rfl : m = m' := hnum
  rfl

/-- **The cubes of two grids of the same side on lattices of equal sizes** correspond under the
transport of the sites. -/
theorem cubeOf_cast (e : n = n') (hs : g'.side = g.side) (hnum : g.num = g'.num) (x : Site n) :
    g'.cubeOf (x.cast e) = Site.cast hnum (g.cubeOf x) := by
  subst e
  obtain ⟨s, m, hodd, hsm⟩ := g
  obtain ⟨s', m', hodd', hsm'⟩ := g'
  obtain rfl : s' = s := hs
  obtain rfl : m = m' := hnum
  rfl

end CubeGrid

namespace Scales

/-- **`S'` reads the lattices of `S` in other units** (the change of units of [WL], the proof of
`lem:infinite-volume`): the same blocking factor `L` and the same fine lattice,
`m_𝕋' + k' = m_𝕋 + k`.  Every lattice `T^{(j)}` then has the same number of points per side
(`cellNum_eq`), and every length is multiplied by `λ = L^{k-k'}` (`spacing_eq`). -/
structure IsDilation (S S' : Scales) : Prop where
  /-- The same blocking factor. -/
  L_eq : S'.L = S.L
  /-- The same fine lattice, with `2L^{m_𝕋 + k}` points per side. -/
  mT_add_k : S'.mT + S'.k = S.mT + S.k

/-- The factor `λ = L^{k-k'}` by which the lengths of `S'` exceed those of `S`. -/
def dilationFactor (S S' : Scales) : ℝ := (S.L : ℝ) ^ ((S.k : ℤ) - S'.k)

/-- The factor of a dilation is positive. -/
theorem dilationFactor_pos (S S' : Scales) : 0 < S.dilationFactor S' :=
  zpow_pos (by exact_mod_cast S.L_pos) _

namespace IsDilation

variable {S S' S'' : Scales}

/-- Scales read themselves. -/
protected theorem refl (S : Scales) : S.IsDilation S := ⟨rfl, rfl⟩

/-- The relation is symmetric. -/
protected theorem symm (h : S.IsDilation S') : S'.IsDilation S := ⟨h.L_eq.symm, h.mT_add_k.symm⟩

/-- The relation is transitive. -/
protected theorem trans (h : S.IsDilation S') (h' : S'.IsDilation S'') : S.IsDilation S'' :=
  ⟨h'.L_eq.trans h.L_eq, h'.mT_add_k.trans h.mT_add_k⟩

variable (h : S.IsDilation S')
include h

/-- The fine lattices have the same size. -/
theorem size_eq : S.size = S'.size := by
  rw [size, size, h.L_eq, h.mT_add_k]

/-- **The lattices `T^{(j)}` have the same sizes**, for every `j`. -/
theorem cellNum_eq (j : ℕ) : S.cellNum j = S'.cellNum j := by
  rw [cellNum, cellNum, h.L_eq, h.mT_add_k]

/-- The unit lattices `L T^{(j)}` have the same sizes. -/
theorem L_mul_cellNum_eq (j : ℕ) : S.L * S.cellNum j = S'.L * S'.cellNum j := by
  rw [h.L_eq, h.cellNum_eq]

/-- **Every spacing is multiplied by `λ = L^{k-k'}`**: `a'_j = L^{j-k'} = L^{k-k'} a_j`. -/
theorem spacing_eq (j : ℕ) : S'.spacing j = S.dilationFactor S' * S.spacing j := by
  have hL : (S.L : ℝ) ≠ 0 := by exact_mod_cast S.L_pos.ne'
  rw [spacing, spacing, dilationFactor, h.L_eq, ← zpow_add₀ hL]
  congr 1
  ring

/-- **The ratios of the spacings are the same** in the two readings. -/
theorem spacing_div_spacing (i j : ℕ) :
    S'.spacing i / S'.spacing j = S.spacing i / S.spacing j := by
  rw [Scales.spacing_div_spacing, Scales.spacing_div_spacing, h.L_eq]

/-! ### The cells and the averages -/

/-- **The centre of the cell of a point of `T^{(j)}`** in the second reading is the transported
centre. -/
theorem centre_cells_cast {j : ℕ} (hj : j ≤ S.k) (hj' : j ≤ S'.k) (y : Site (S.cellNum j)) :
    (S'.cells j hj').centre (y.cast (h.cellNum_eq j) : Site (S'.cellNum j)) =
      ((S.cells j hj).centre y).cast h.size_eq :=
  CubeGrid.centre_cast (g := S.cells j hj) (g' := S'.cells j hj') h.size_eq
    (by rw [cells_side, cells_side, h.L_eq]) (h.cellNum_eq j) y

/-- The centre of the cell of the neighbour `y + e_μ`, in the form of the layers. -/
theorem centre_cells_cast_add_unit {j : ℕ} (hj : j ≤ S.k) (hj' : j ≤ S'.k)
    (y : Site (S.cellNum j)) (μ : Fin 4) :
    (S'.cells j hj').centre ((y.cast (h.cellNum_eq j) : Site (S'.cellNum j)) + unit _ μ) =
      ((S.cells j hj).centre (y + unit _ μ)).cast h.size_eq := by
  exact (congrArg (S'.cells j hj').centre (Site.cast_add_unit (h.cellNum_eq j) y μ).symm).trans
    (h.centre_cells_cast hj hj' _)

/-- The centre of the cell of the corner `y + e_μ + e_ν`, in the form of the plaquettes. -/
theorem centre_cells_cast_add_unit_add_unit {j : ℕ} (hj : j ≤ S.k) (hj' : j ≤ S'.k)
    (y : Site (S.cellNum j)) (μ ν : Fin 4) :
    (S'.cells j hj').centre
        ((y.cast (h.cellNum_eq j) : Site (S'.cellNum j)) + unit _ μ + unit _ ν) =
      ((S.cells j hj).centre (y + unit _ μ + unit _ ν)).cast h.size_eq := by
  have e : (y.cast (h.cellNum_eq j) : Site (S'.cellNum j)) + unit _ μ + unit _ ν =
      (y + unit _ μ + unit _ ν).cast (h.cellNum_eq j) := by
    rw [Site.cast_add_unit, Site.cast_add_unit]
  exact (congrArg (S'.cells j hj').centre e).trans (h.centre_cells_cast hj hj' _)

/-- **The corners of a plaquette of the data are transported.** -/
theorem plaqCornerSites_cast {j : ℕ} (hj : j ≤ S.k) (hj' : j ≤ S'.k) (y : Site (S.cellNum j))
    (μ ν : Fin 4) :
    DomainSeq.plaqCornerSites j hj' (y.cast (h.cellNum_eq j), μ, ν) =
      (DomainSeq.plaqCornerSites j hj (y, μ, ν)).map (Site.castEquiv h.size_eq).toEmbedding := by
  simp only [DomainSeq.plaqCornerSites, h.centre_cells_cast hj hj',
    h.centre_cells_cast_add_unit hj hj', h.centre_cells_cast_add_unit_add_unit hj hj', map_insert,
    map_singleton, Equiv.coe_toEmbedding, Site.castEquiv_apply]

/-- **The cell of a transported fine site** is the transported cell. -/
theorem cubeOf_cells_cast {j : ℕ} (hj : j ≤ S.k) (hj' : j ≤ S'.k) (x : Site S.size) :
    (S'.cells j hj').cubeOf (x.cast h.size_eq) =
      (Site.cast (h.cellNum_eq j) ((S.cells j hj).cubeOf x : Site (S.cellNum j)) :
        Site (S'.cellNum j)) :=
  CubeGrid.cubeOf_cast (g := S.cells j hj) (g' := S'.cells j hj') h.size_eq
    (by rw [cells_side, cells_side, h.L_eq]) (h.cellNum_eq j) x

omit h in
/-- The average of the order `j` reads the scales only through `L` and the sizes. -/
private theorem averagePow_cast_cast {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) {L L' m m' p p' j : ℕ} [NeZero L] [NeZero L'] [NeZero m] [NeZero m']
    [NeZero p] [NeZero p'] (eL : L' = L) (e : p = p') (em : m = m') (hm : p = fineSize L m j)
    (hm' : p' = fineSize L' m' j) (F : GField G p) :
    averagePow G hr L' j ((F.cast e).cast hm') = (averagePow G hr L j (F.cast hm)).cast em := by
  subst eL e em
  rfl

/-- **The averages `M^j` commute with the transport**: the average of the order `j` of the
transported fine field is the transported average, for `j ≤ k, k'`. -/
theorem fieldAverage_cast {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) {j : ℕ} (hj : j ≤ S.k) (hj' : j ≤ S'.k) (F : GField G S.size) :
    fieldAverage S' hr j hj' (F.cast h.size_eq) =
      (fieldAverage S hr j hj F).cast (h.cellNum_eq j) :=
  averagePow_cast_cast hr h.L_eq h.size_eq (h.cellNum_eq j) _ _ F

omit h in
/-- The block average reads the scales only through `L` and the sizes. -/
private theorem blockAverage_cast_cast {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) {L L' m m' p p' : ℕ} [NeZero L] [NeZero L'] [NeZero m] [NeZero m']
    [NeZero (L * m)] [NeZero (L' * m')] [NeZero p] [NeZero p'] (eL : L' = L) (e : p = p')
    (em : m = m') (hm : p = L * m) (hm' : p' = L' * m') (F : GField G p) (μ : Fin 4)
    (y : Site m) :
    blockAverage G hr L' ((F.cast e).cast hm') μ (y.cast em) =
      blockAverage G hr L (F.cast hm) μ y := by
  subst eL e em
  rfl

end IsDilation

/-- **The two readings of the torus `𝕋_m` of the chain**: the scales of `𝕋_m` for the step `n + 1`
and of `𝕋_{m+n-j}` for the step `j + 1`, `j ≤ n`, read the same lattices
(`Scales.cellNum_torusChain_add_sub`), with the factor `λ = L^{n-j}`
(`dilationFactor_torusChain`).  These are the readings of
`ZeroCouplingSetting.levelMoment_eq_zeroCouplingMoment`. -/
theorem isDilation_torusChain {L : ℕ} {hL : Odd L} {h3 : 3 ≤ L} {n e m j : ℕ} (hj : j ≤ n) :
    (torusChain L hL h3 n e m).IsDilation (torusChain L hL h3 j e (m + (n - j))) where
  L_eq := rfl
  mT_add_k := by
    simp only [torusChain_mT, torusChain_k]
    omega

/-- The factor of the two readings of the torus `𝕋_m` of the chain is `L^{n-j}`. -/
theorem dilationFactor_torusChain {L : ℕ} {hL : Odd L} {h3 : 3 ≤ L} {n e m j : ℕ} (hj : j ≤ n) :
    (torusChain L hL h3 n e m).dilationFactor (torusChain L hL h3 j e (m + (n - j))) =
      (L : ℝ) ^ (n - j) := by
  rw [dilationFactor, torusChain_k, torusChain_k, torusChain_L, ← zpow_natCast]
  congr 1
  omega

end Scales

/-! ### The data -/

namespace Data

variable {G : GaugeGroup N} {S S' : Scales}

/-- **Data for `S` as data for `S'`**, for two readings of the same lattices: the datum of the
layer `j` transported along `cellNum_eq`. -/
def cast (h : S.IsDilation S') (V : Data G S) : Data G S' :=
  fun j ↦ (V j).cast (h.cellNum_eq j)

variable (h : S.IsDilation S')

@[simp]
theorem cast_apply (V : Data G S) (j : ℕ) : V.cast h j = (V j).cast (h.cellNum_eq j) :=
  rfl

/-- The transport of the trivial data is trivial. -/
@[simp]
theorem cast_one : (1 : Data G S).cast h = 1 := by
  funext j
  exact GField.cast_one _

/-- **The data of one layer of a transported field are the transported data.** -/
theorem ofLayer_cast (j : ℕ) (V : GField G (S.cellNum j)) :
    ofLayer (S := S') j (V.cast (h.cellNum_eq j)) = (ofLayer j V).cast h := by
  funext i
  rw [cast_apply]
  rcases eq_or_ne i j with rfl | hi
  · rw [ofLayer_same, ofLayer_same]
  · rw [ofLayer_of_ne _ hi, ofLayer_of_ne _ hi, GField.cast_one]

/-- **The background of the transported data is the transported background.** -/
theorem background_cast (V : Data G S) : (V.cast h).background = V.background.cast h.size_eq := by
  rw [background, background, cast_apply, GField.cast_cast, GField.cast_cast]

end Data

/-! ### The sequences of domains -/

namespace DomainSeq

variable {S S' : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S'.mT} {R R' : ℕ}

/-- A layer whose domain is empty has no bonds. -/
theorem layerBonds_eq_empty_of_Ω_eq_empty (D : DomainSeq S e he R) {j : ℕ} (hj : j ≤ S.k)
    (hΩ : D.Ω j = ∅) : D.layerBonds j hj = ∅ :=
  eq_empty_of_forall_notMem fun b hb ↦ by
    rcases (D.mem_layerBonds.1 hb).1 with h | h <;> simp [hΩ] at h

/-- A layer whose domain is empty has no plaquettes of the data. -/
theorem layerPlaquettes_eq_empty_of_Ω_eq_empty (D : DomainSeq S e he R) {j : ℕ} (hj : j ≤ S.k)
    (hΩ : D.Ω j = ∅) : D.layerPlaquettes j hj = ∅ :=
  eq_empty_of_forall_notMem fun p hp ↦ by
    obtain ⟨x, -, hx⟩ := (D.mem_layerPlaquettes.1 hp).2.1
    simp [hΩ] at hx

/-- **`D'` is the sequence of domains `D` read in the units of `S'`**: its domains are the domains
of `D`, transported to the fine lattice of `S'`.  The block size and the separation of the two
need not agree: the variational problem reads the domains only. -/
structure IsDilation (h : S.IsDilation S') (D : DomainSeq S e he R) (D' : DomainSeq S' e' he' R') :
    Prop where
  /-- The domains are the transported domains. -/
  Ω_eq : ∀ j, D'.Ω j = (D.Ω j).map (Site.castEquiv h.size_eq).toEmbedding

namespace IsDilation

variable {h : S.IsDilation S'} {D : DomainSeq S e he R} {D' : DomainSeq S' e' he' R'}

/-- A sequence of domains reads itself. -/
protected theorem refl (D : DomainSeq S e he R) : D.IsDilation (Scales.IsDilation.refl S) D :=
  ⟨fun j ↦ by simp⟩

/-- The relation is symmetric. -/
protected theorem symm (hD : D.IsDilation h D') : D'.IsDilation h.symm D :=
  ⟨fun j ↦ by rw [hD.Ω_eq, Site.map_castEquiv_symm_map]⟩

/-- The relation is transitive. -/
protected theorem trans {S'' : Scales} {e'' : ℕ} {he'' : e'' ≤ S''.mT} {R'' : ℕ}
    {h' : S'.IsDilation S''} {D'' : DomainSeq S'' e'' he'' R''} (hD : D.IsDilation h D')
    (hD' : D'.IsDilation h' D'') : D.IsDilation (h.trans h') D'' :=
  ⟨fun j ↦ by rw [hD'.Ω_eq, hD.Ω_eq, Site.map_castEquiv_map]⟩

variable (hD : D.IsDilation h D')
include hD

/-- **A fine site lies in `Ω_j` iff its transport lies in `Ω'_j`.** -/
@[simp]
theorem cast_mem_Ω_iff {j : ℕ} {x : Site S.size} : x.cast h.size_eq ∈ D'.Ω j ↔ x ∈ D.Ω j := by
  rw [hD.Ω_eq, Site.cast_mem_map_castEquiv]

/-- **The domains beyond the last scale of the second reading are empty.** -/
theorem Ω_eq_empty_of_lt {j : ℕ} (hj : S'.k < j) : D.Ω j = ∅ := by
  have h' := D'.Ω_eq_empty j hj
  rwa [hD.Ω_eq, map_eq_empty] at h'

/-- A point of `Ω_j` has `j ≤ k'`. -/
theorem le_k_of_mem_Ω {j : ℕ} {x : Site S.size} (hx : x ∈ D.Ω j) : j ≤ S'.k := by
  by_contra hj
  rw [hD.Ω_eq_empty_of_lt (Nat.lt_of_not_ge hj)] at hx
  exact Finset.notMem_empty x hx

/-- **The bonds of the layers are transported**: `(μ, y)` is a bond of the layer `Γ_j` iff its
transport is a bond of `Γ'_j`, for `j ≤ k, k'`. -/
theorem cast_mem_layerBonds_iff {j : ℕ} (hj : j ≤ S.k) (hj' : j ≤ S'.k) {μ : Fin 4}
    {y : Site (S.cellNum j)} :
    (μ, y.cast (h.cellNum_eq j)) ∈ D'.layerBonds j hj' ↔ (μ, y) ∈ D.layerBonds j hj := by
  simp only [mem_layerBonds, h.centre_cells_cast hj hj', h.centre_cells_cast_add_unit hj hj',
    hD.cast_mem_Ω_iff]

/-- **The plaquettes of the data of the layers are transported**, for `j ≤ k, k'`. -/
theorem cast_mem_layerPlaquettes_iff {j : ℕ} (hj : j ≤ S.k) (hj' : j ≤ S'.k)
    {y : Site (S.cellNum j)} {μ ν : Fin 4} :
    (y.cast (h.cellNum_eq j), μ, ν) ∈ D'.layerPlaquettes j hj' ↔
      (y, μ, ν) ∈ D.layerPlaquettes j hj := by
  rw [mem_layerPlaquettes, mem_layerPlaquettes, h.plaqCornerSites_cast hj hj',
    forall_mem_map]
  refine and_congr_right' (and_congr ⟨?_, ?_⟩ (forall₂_congr fun x _ ↦ ?_))
  · rintro ⟨x', hx', hxD⟩
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hx'
    exact ⟨x, hx, hD.cast_mem_Ω_iff.1 hxD⟩
  · rintro ⟨x, hx, hxD⟩
    exact ⟨_, mem_map_of_mem _ hx, hD.cast_mem_Ω_iff.2 hxD⟩
  · exact not_congr hD.cast_mem_Ω_iff

/-- **The data on the plaquettes of the layers are transported** (Core, `def:regular-data`): the
datum `V_j` on the bonds meeting `Ω_j` and the average `M(V_{j-1})` on the others, for
`j ≤ k, k'`. -/
theorem dataPlaqField_cast {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (V : Data G S) {j : ℕ} (hj : j ≤ S.k) (hj' : j ≤ S'.k) :
    dataPlaqField hr D' (V.cast h) j hj' = (dataPlaqField hr D V j hj).cast (h.cellNum_eq j) := by
  cases j with
  | zero => rfl
  | succ i =>
    funext μ y
    obtain ⟨y, rfl⟩ := Site.cast_surjective (h.cellNum_eq (i + 1)) y
    rw [GField.cast_apply_cast]
    simp only [dataPlaqField, h.centre_cells_cast hj hj', h.centre_cells_cast_add_unit hj hj',
      hD.cast_mem_Ω_iff]
    split_ifs
    · exact GField.cast_apply_cast _ _ _ _
    · exact Scales.IsDilation.blockAverage_cast_cast hr h.L_eq (h.cellNum_eq i)
        (h.cellNum_eq (i + 1)) _ _ (V i) μ y

/-- **The scale of a transported fine site is the scale of the site** (upstream's
`CoreLean.Blocks.DomSeq.sc`, the index `j` with `x ∈ Ω_j \ Ω_{j+1}`). -/
theorem sc_cast (x : Site S.size) : D'.toDomSeq.sc (x.cast h.size_eq) = D.toDomSeq.sc x := by
  refine (D'.mem_sdiff_iff_eq_sc.1 ?_).symm
  have hx := D.mem_sdiff_sc x
  rw [mem_sdiff] at hx ⊢
  rwa [hD.cast_mem_Ω_iff, hD.cast_mem_Ω_iff]

end IsDilation

end DomainSeq

end WilsonLoop

end CoreLean
