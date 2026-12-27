module

public import CoreLean.WilsonLoop.Core.MinimalSequence

/-!
# Supports of sequences of domains — `def:support`

This file formalises the supports of the sequences of domains of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:support`) and shows that a set is a
support of its minimal sequences (the remark after `def:minimal-sequence`).

## The definitions of the Core

* `def:support`: a *support* of a sequence of domains with the block size `M₁` is a
  union `W` of cubes of `π^{M₁}_0` which contains every point at an `ℓ^∞`-distance of at most
  `R₂ M₁ a₁` from `Ω₁`.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.Support`: a support of a sequence of domains (`def:support`);
  `CoreLean.WilsonLoop.DomainSeq.Support.univ`: the torus; `Support.mono`, `Support.ofΩOneSubset`:
  a support for larger numbers, and of a sequence with a larger first domain;
  `Support.reblock`: a support of a sequence as one of its reblocking
  (`CoreLean.WilsonLoop.DomainSeq.reblock`), with the same sites.
* `CoreLean.WilsonLoop.minimalSeqSupport`, `CoreLean.WilsonLoop.CubeGrid.IsUnion.minimalSeqSupport`:
  `X` as a support of its minimal sequences (the remark after `def:minimal-sequence`), the second
  for `X` a union of cubes of `π^{M_c}_j`, `j ≥ 1`, as in the Core.

## Main results

* `CoreLean.WilsonLoop.DomainSeq.Support.mem_of_dinf_le_one`: a fine site within the distance
  `1` of `Ω₁` lies in a support; in particular a fine bond with an end in `Ω₁` has both ends in
  every support (the first sentence of the remark after `def:support`).
* `CoreLean.WilsonLoop.DomainSeq.Support.containsLayerBlocks`: a support with `R₂ M₁ ≥ 2`
  contains the blocks of the bonds of the layers it reads (the remark after `def:support`).
* `CoreLean.WilsonLoop.DomainSeq.Support.distGE_compl`: the complement of a support for `R₂`
  lies at the distance `R₂ M₁ a₁` from `Ω₁`, in the sense of `DistGE`.
* `CoreLean.WilsonLoop.distGE_minimalSeq_Ω_one_of_isUnion`: for a union `X` of cubes of
  `π^{M_c}_1`, `Ω₁(X)` lies at the distance `M_c a₁` from `Xᶜ` (the remark after
  `def:minimal-sequence`).

## Implementation notes

* The inner domain `W°` of a support (`def:support`) is not formalised: it enters only the
  analytic statements of `thm:support`.
* The condition of `def:support` on the points of the torus is stated for the fine sites: a closed
  union of cells contains every point at an `ℓ^∞`-distance of at most an integer `D` from a closed
  union of cells `Ω` if and only if it contains every fine site `x` with `|x - y|_∞ ≤ D` for some
  site `y` of `Ω`.  (A point `z` at a distance of at most `D` from the cell of `y` lies in the cell
  of the site obtained by rounding `z - y` towards `0` in each coordinate.)
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

/-! ### Supports (`def:support`) -/

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}

/-- A support of a sequence of domains (Core, `def:support`), for the numbers
`M₁ = L^{eM₁}` and `R₂` of the Core: a union `W` of cubes of `π^{M₁}_0` which contains every
point at an `ℓ^∞`-distance of at most `R₂ M₁ a₁ = R₂ M₁ L a₀` from `Ω₁` (stated for the fine sites,
see the implementation notes).

The Core's condition `M₁ ≥ L²` of `def:support` (and `R₂ ≥ 1`) is not a field: the results which
need the collar to reach the distance `2 a₁` assume `2 ≤ R₂ * L^{eM₁}` where needed
(`CoreLean.WilsonLoop.DomainSeq.Support.containsLayerBlocks`,
`CoreLean.WilsonLoop.DomainSeq.Support.supportCollar`). -/
@[ext]
structure Support (D : DomainSeq S e he R) (eM₁ : ℕ) (heM₁ : eM₁ ≤ S.mT + S.k) (R₂ : ℕ) where
  /-- The fine sites of the support. -/
  sites : Finset (Site S.size)
  /-- The support is a union of cubes of `π^{M₁}_0`. -/
  isUnion : (S.grid eM₁ heM₁).IsUnion sites
  /-- The support contains the sites within `R₂ M₁ a₁` of `Ω₁`. -/
  mem_of_dinf_le : ∀ x y, y ∈ D.Ω 1 → Blocks.dinf x y ≤ R₂ * S.L ^ eM₁ * S.L → x ∈ sites

namespace Support

variable {D : DomainSeq S e he R} {eM₁ : ℕ} {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ}
  (W : D.Support eM₁ heM₁ R₂)

/-- A support contains the fine sites within the distance `1` of `Ω₁`, if `R₂ ≥ 1`. -/
theorem mem_of_dinf_le_one (hR₂ : 0 < R₂) {x y : Site S.size} (hy : y ∈ D.Ω 1)
    (hxy : Blocks.dinf x y ≤ 1) : x ∈ W.sites := by
  refine W.mem_of_dinf_le x y hy (hxy.trans ?_)
  have := S.L_pos
  have : 0 < S.L ^ eM₁ := pow_pos S.L_pos _
  have : 1 ≤ R₂ * S.L ^ eM₁ := Nat.one_le_iff_ne_zero.2 (by positivity)
  nlinarith

variable (D eM₁ heM₁ R₂) in
/-- The torus is a support of every sequence of domains: the problem on the torus of
`thm:minimiser` is the case `W = 𝕋` of the problem on a support (Core, the remark after
`thm:support`). -/
protected def univ : D.Support eM₁ heM₁ R₂ where
  sites := univ
  isUnion := CubeGrid.isUnion_univ
  mem_of_dinf_le _ _ _ _ := mem_univ _

@[simp]
theorem univ_sites : (Support.univ D eM₁ heM₁ R₂).sites = univ :=
  rfl

/-- **Supports for larger numbers**: a support for `M₁' = L^{eM₁'} ≥ M₁` and `R₂' ≥ R₂` is a
support for `M₁` and `R₂`, with the same sites: a union of cubes of `π^{M₁'}_0` is one of
`π^{M₁}_0`, and the collar of the width `R₂' M₁' a₁` contains the one of the width `R₂ M₁ a₁`. -/
def mono {eM₁' : ℕ} {heM₁' : eM₁' ≤ S.mT + S.k} {R₂' : ℕ} (W' : D.Support eM₁' heM₁' R₂')
    (he : eM₁ ≤ eM₁') (hR : R₂ ≤ R₂') : D.Support eM₁ heM₁ R₂ where
  sites := W'.sites
  isUnion := W'.isUnion.of_dvd (Scales.grid_side_dvd _ _ he)
  mem_of_dinf_le x y hy hxy := W'.mem_of_dinf_le x y hy (hxy.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul hR (Nat.pow_le_pow_right S.L_pos he))))

@[simp]
theorem mono_sites {eM₁' : ℕ} {heM₁' : eM₁' ≤ S.mT + S.k} {R₂' : ℕ} (W' : D.Support eM₁' heM₁' R₂')
    (he : eM₁ ≤ eM₁') (hR : R₂ ≤ R₂') : (W'.mono (heM₁ := heM₁) he hR).sites = W'.sites :=
  rfl

/-- **A support of a sequence is a support of every sequence with a smaller first domain**
(`def:support` reads the sequence through `Ω₁` only), with the same sites: the collar of the width
`R₂ M₁ a₁` about the smaller `Ω₁` lies in the one about the larger.  With `mono` it changes the
sequence, where `mono` changes the numbers. -/
def ofΩOneSubset {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ} {D' : DomainSeq S e' he' R'}
    (W' : D'.Support eM₁ heM₁ R₂) (h : D.Ω 1 ⊆ D'.Ω 1) : D.Support eM₁ heM₁ R₂ where
  sites := W'.sites
  isUnion := W'.isUnion
  mem_of_dinf_le x y hy hxy := W'.mem_of_dinf_le x y (h hy) hxy

@[simp]
theorem ofΩOneSubset_sites {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ} {D' : DomainSeq S e' he' R'}
    (W' : D'.Support eM₁ heM₁ R₂) (h : D.Ω 1 ⊆ D'.Ω 1) : (W'.ofΩOneSubset h).sites = W'.sites :=
  rfl

/-- **A support of a sequence is a support of an equal sequence**, with the same sites
(`ofΩOneSubset`): the transport of a support along an equation of sequences which are not
definitionally equal, such as the sequences of two choices of a step with the same region
(`Label.toDomainSeq_step`). -/
def congr {D' : DomainSeq S e he R} (h : D = D') : D'.Support eM₁ heM₁ R₂ :=
  W.ofΩOneSubset (by rw [h])

@[simp]
theorem congr_sites {D' : DomainSeq S e he R} (h : D = D') : (W.congr h).sites = W.sites :=
  rfl

/-- Transports of supports compose. -/
@[simp]
theorem congr_congr {D' D'' : DomainSeq S e he R} (h : D = D') (h' : D' = D'') :
    (W.congr h).congr h' = W.congr (h.trans h') :=
  rfl

/-- The transport along `rfl` is the identity. -/
@[simp]
theorem congr_rfl : W.congr rfl = W :=
  rfl

/-- `Ω₁` lies in a support. -/
theorem Ω_one_subset : D.Ω 1 ⊆ W.sites := fun y hy ↦
  W.mem_of_dinf_le y y hy (by simp)

/-- **A support has the collar of the width `2 a₁` about `Ω₁`** (`DomainSeq.HasCollar`), if
`R₂ M₁ ≥ 2` (the Core has `M₁ ≥ L²`, `def:support`). -/
theorem hasCollar (hM : 2 ≤ R₂ * S.L ^ eM₁) : D.HasCollar W.sites :=
  fun x y hy hxy ↦ W.mem_of_dinf_le x y hy (hxy.trans (Nat.mul_le_mul_right _ hM))

@[deprecated "Use `DomainSeq.Support.hasCollar`." (since := "2026-12-23")]
theorem mem_of_dinf_le_two_mul (hM : 2 ≤ R₂ * S.L ^ eM₁) {x y : Site S.size} (hy : y ∈ D.Ω 1)
    (hxy : Blocks.dinf x y ≤ 2 * S.L) : x ∈ W.sites :=
  W.hasCollar hM x y hy hxy

/-- **A support contains the blocks of the bonds of the layers with both ends in it** (Core, the
remark after `def:support`), for a sequence with `2L ≤ RM` and `R₂ M₁ ≥ 2`: the averages read by
the constraints of `𝔙_W(V)` are determined by the field on `W`. -/
theorem containsLayerBlocks (hRM : 2 * S.L ≤ R * S.L ^ e) (hM : 2 ≤ R₂ * S.L ^ eM₁) :
    D.ContainsLayerBlocks W.sites :=
  (W.hasCollar hM).containsLayerBlocks hRM

/-- **A support contains the blocks of the bonds meeting a domain** (Core, the remark after
`def:support`), for a sequence with `2L ≤ RM` and `R₂ M₁ ≥ 2`: the blocks `B^i(c₋) ∪ B^i(c₊)` of a
bond `c` of `T^{(i)}` with an end in `Ω_j`, `1 ≤ j`, `i ≤ j`
(`DomainSeq.HasCollar.bondCells_subset`). -/
theorem bondCells_subset_sites (hRM : 2 * S.L ≤ R * S.L ^ e) (hM : 2 ≤ R₂ * S.L ^ eM₁) {i j : ℕ}
    (hi : i ≤ S.k) (hj : 1 ≤ j) (hij : i ≤ j) {b : Fin 4 × Site (S.cellNum i)}
    (hb : b ∈ S.bondsMeeting i hi (D.Ω j)) : S.bondCells hi b ⊆ W.sites :=
  (W.hasCollar hM).bondCells_subset hRM hi hj hij hb

/-- **The complement of a support lies at the distance `R₂ M₁ a₁` from `Ω₁`** (`def:support`):
`|x - y|_∞ - 1 ≥ R₂ M₁ L` for `x ∉ W` and `y ∈ Ω₁`, in units of `a₀`. -/
theorem distGE_compl : DistGE (R₂ * S.L ^ eM₁ * S.L) W.sitesᶜ (D.Ω 1) := fun x hx y hy ↦ by
  have h : ¬ Blocks.dinf x y ≤ R₂ * S.L ^ eM₁ * S.L := fun h ↦
    mem_compl.1 hx (W.mem_of_dinf_le x y hy h)
  omega

/-- A support for `M₁ = L^{eM₁}`, `eM₁ ≥ 1`, is a union of cells of `T^{(1)}`. -/
theorem isUnion_grid_one (h : 1 ≤ eM₁) :
    (S.grid 1 (S.one_le_mT.trans le_self_add)).IsUnion W.sites :=
  W.isUnion.of_dvd (Scales.grid_side_dvd _ _ h)

/-- **A support of a sequence is a support of its reblocking**, with the same sites
(`def:support` reads the sequence through `Ω₁` only; the first remark after `thm:minimiser`). -/
def reblock {e' : ℕ} (he' : e' ≤ e) : (D.reblock e' he').Support eM₁ heM₁ R₂ :=
  W.ofΩOneSubset subset_rfl

@[simp]
theorem reblock_sites {e' : ℕ} (he' : e' ≤ e) : (W.reblock he').sites = W.sites :=
  rfl

end Support

end DomainSeq

/-! ### The support of a minimal sequence -/

section MinimalSequenceSupport

variable {S : Scales} {eMc M₁ : ℕ} {X : Finset (Site S.size)} {heMc : eMc ≤ S.mT} {n : ℕ}
  {hn : n ≤ S.k}

/-- **`Ω₁(X)` lies at the distance `M_c a₁` from the complement of `X`** (Core, the remark after
`def:minimal-sequence`), if `X` is a union of cubes of `π^{M_c}_1` and `M₁ ≥ 1` (for `n = 0`,
`Ω₁ = ∅` and the condition on `X` is void): a cube of
`π^{M_c}_1` at a positive distance from `Xᶜ` has all the cubes of the grid which touch it in
`X`. -/
theorem distGE_minimalSeq_Ω_one_of_isUnion
    {hg : eMc + 1 ≤ S.mT + S.k} (hX : 1 ≤ n → (S.grid (eMc + 1) hg).IsUnion X) (hM₁ : 0 < M₁) :
    DistGE (S.L ^ (eMc + 1)) Xᶜ ((minimalSeq S eMc M₁ X heMc n hn).Ω 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | h1
  · simp
  · rw [minimalSeq_Ω_one h1]
    exact CubeGrid.distGE_side_deep (hX h1) hM₁

/-- **`X` is a support of its minimal sequences** (Core, the remark after
`def:minimal-sequence`): for a union `X` of cubes of `π^{M₁}_0` and of `π^{M_c}_1`, `M₁ ≥ 1`
and `R₂ M₁ ≤ M_c` (the Core has `M_c ≥ L R₂ M₁`, `eq:layer-condition`), `X` contains every
point within `R₂ M₁ a₁` of `Ω₁(X)`, which lies at the distance `M_c a₁` from `Xᶜ`. -/
def minimalSeqSupport {eM₁ : ℕ} {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ}
    (hX₀ : (S.grid eM₁ heM₁).IsUnion X) {hg : eMc + 1 ≤ S.mT + S.k}
    (hX : 1 ≤ n → (S.grid (eMc + 1) hg).IsUnion X) (hM₁ : 0 < M₁)
    (hR₂ : R₂ * S.L ^ eM₁ ≤ S.L ^ eMc) :
    (minimalSeq S eMc M₁ X heMc n hn).Support eM₁ heM₁ R₂ where
  sites := X
  isUnion := hX₀
  mem_of_dinf_le x y hy hxy := by
    by_contra hx
    have h := distGE_minimalSeq_Ω_one_of_isUnion hX hM₁ x (mem_compl.2 hx) y hy
    have h2 : R₂ * S.L ^ eM₁ * S.L ≤ S.L ^ (eMc + 1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ hR₂
    have := pow_pos S.L_pos (eMc + 1)
    omega

@[simp]
theorem minimalSeqSupport_sites {eM₁ : ℕ} {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ}
    (hX₀ : (S.grid eM₁ heM₁).IsUnion X) {hg : eMc + 1 ≤ S.mT + S.k}
    (hX : 1 ≤ n → (S.grid (eMc + 1) hg).IsUnion X) (hM₁ : 0 < M₁)
    (hR₂ : R₂ * S.L ^ eM₁ ≤ S.L ^ eMc) :
    (minimalSeqSupport (heMc := heMc) (hn := hn) hX₀ hX hM₁ hR₂).sites = X :=
  rfl

/-- **`X` is a support of its minimal sequences, in the Core's form** (Core, the remark after
`def:minimal-sequence`): for a union `X` of cubes of `π^{M_c}_j`, `j ≥ 1`, `M₁ ≥ 1` for the
distance of the minimal sequence, and the numbers `M₁' = L^{eM₁} ≤ L^{e_c + j}` and `R₂` of the
support with `R₂ M₁' ≤ M_c`, `X` is a support (`def:support`) of its minimal sequences: it is a
union of cubes of `π^{M₁'}_0` and of `π^{M_c}_1`, since `M₁'` and `L M_c` divide `L^j M_c`.  The
Core assumes `M_c ≥ L R₂ M₁` (`eq:layer-condition`, with `M₁' = M₁`) with `R₂ ≥ R₁ ≥ 21L`
(`thm:minimiser`, `thm:propagators`), which gives `M₁ ≤ M_c`; upstream's form of the collar under
it is `CoreLean.WilsonLoop.retainedSupportWideCollar_minimalSeq`. -/
def CubeGrid.IsUnion.minimalSeqSupport {eM₁ : ℕ} {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ j : ℕ}
    {hjk : eMc + j ≤ S.mT + S.k} (hX : (S.grid (eMc + j) hjk).IsUnion X) (hj : 1 ≤ j)
    (he : eM₁ ≤ eMc + j) (hM₁ : 0 < M₁) (hMc : R₂ * S.L ^ eM₁ ≤ S.L ^ eMc) :
    (minimalSeq S eMc M₁ X heMc n hn).Support eM₁ heM₁ R₂ :=
  WilsonLoop.minimalSeqSupport (hX.of_dvd (Scales.grid_side_dvd _ _ he)) (hg := by omega)
    (fun _ ↦ hX.of_dvd (Scales.grid_side_dvd _ _ (by omega))) hM₁ hMc

@[simp]
theorem CubeGrid.IsUnion.minimalSeqSupport_sites {eM₁ : ℕ} {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ j : ℕ}
    {hjk : eMc + j ≤ S.mT + S.k} (hX : (S.grid (eMc + j) hjk).IsUnion X) (hj : 1 ≤ j)
    (he : eM₁ ≤ eMc + j) (hM₁ : 0 < M₁) (hMc : R₂ * S.L ^ eM₁ ≤ S.L ^ eMc) :
    (hX.minimalSeqSupport (heMc := heMc) (hn := hn) (heM₁ := heM₁) hj he hM₁ hMc).sites = X :=
  rfl

end MinimalSequenceSupport

end WilsonLoop

end CoreLean
