module

public import CoreLean.CubicNorms
public import CoreLean.WilsonLoop.Core.EnlargeSites
public import CoreLean.WilsonLoop.Core.LocalisedSequence
public import CoreLean.WilsonLoop.Core.RegularFields

/-!
# The setting of the estimates for the minimisers of localised sequences

The estimates for the minimisers of localised sequences (Core, `Continuum Limit
Drafts/BALABAN_CORE.tex`, `sec:chain-estimates`) compare two sequences of domains near a set `Y'`:
the given sequence `{Ω_i}_{i ≤ n}`, whose layers give the *unit* `a(x)` at a site `x`, and the
sequence `{Ω'_i}` localised to `Y'` (`def:localised-sequence`), whose layers give the *spacing*
`b(x) ≤ a(x)`.  This file defines these data and what the section says about them.  The fields and
the norms are in `Core/ReferenceField.lean`.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.spacingAt`: the spacing `a_{j(x)}` of the layer of a site: the unit
  `a(x)` for the given sequence, the spacing `b(x)` for the localised one.
* `CoreLean.WilsonLoop.DomainSeq.unitCube`: the cube `Q(x) = {z | |z - x|_∞ ≤ 2 a(x)}`.
* `CoreLean.WilsonLoop.LocalisedSetting`: **the setting of the section**, the two sequences, the
  support and the set which carries the fields.
* `CoreLean.WilsonLoop.LocalisedSetting.IsSupport`: the property (a) of the setting, `Y'` is a
  support of the localised sequence.
* `CoreLean.WilsonLoop.LocalisedSetting.plusSites`: the set `Y'^+`.
* `CoreLean.WilsonLoop.LocalisedSetting.withSets`: the setting for other sets.
* `CoreLean.WilsonLoop.DomainSeq.localisedSetting`: the setting of the text, a sequence, its
  localised sequence and `Y'^∼`.

## Main statements

* `LocalisedSetting.Y_subset_X`, `add_unit_mem_X`, `mem_X_of_d1_le`: the sites of `X` near those of
  the support, the second part of the property (c).
* `LocalisedSetting.sc_le`, `LocalisedSetting.spacingAt_le`: `j'(x) ≤ n(x)` and `b(x) ≤ a(x)`.
* `LocalisedSetting.isSupport_iff`: the property (a) in terms of the sites of `Y`;
  `LocalisedSetting.IsSupport.toSupport`: the support of `D'` with the sites `Y`.
* `DomainSeq.unitCube_subset_enlargeSites`: `Q(x) ⊆ Y'^∼` for `x ∈ Y'` ("which is contained in
  `Y'^∼` because `2a(x) < M a_n`").
* `DomainSeq.isSupport_localisedSetting`: a union of cubes is a support in the setting of the text.

## Implementation notes

* In the text `D'` is the sequence localised to `Y'` and `X = Y'^∼` (`DomainSeq.localisedSetting`);
  for a refinement of the given sequence on a set `Y' ⊆ Y^∘` ((G1), (G2) after
  `lem:complex-minimisers`) `D'` is the refinement and `X = Y^{∘∼}`.
* The setting does not ask that the domains of the given sequence above its order `n` are empty.
  This is a hypothesis of `DomainSeq.localisedSetting`, where it gives `Q(x) ⊆ Y'^∼`.
* `Q(x)` is a cube of the torus: `4 a_j < ℓ_𝕋` (`Scales.four_mul_pow_lt_size`), so it does not wrap.

## References

* Core `sec:chain-estimates`, `eq:unit-gauge`, `def:localised-sequence`, `def:minimal-sequence`,
  `def:support`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks LatticePaths

/-! ### The unit and the spacing at a site -/

namespace DomainSeq

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}

/-- **The spacing `a_{j(x)}` of the layer of a sequence of domains which contains the site `x`**
(Core, `sec:chain-estimates`): the *unit* `a(x)` for the given sequence and the *spacing* `b(x)` for
the localised one. -/
def spacingAt (D : DomainSeq S e he R) (x : Site S.size) : ℝ := S.spacing (D.toDomSeq.sc x)

variable (D : DomainSeq S e he R) (D' : DomainSeq S e' he' R')

/-- The spacing of the layer of a site is positive. -/
theorem spacingAt_pos (x : Site S.size) : 0 < D.spacingAt x := S.spacing_pos _

variable {D D'} in
/-- **The spacing is at most the unit**, `b(x) ≤ a(x)` (Core: `j'(x) ≤ n(x)`), for a sequence whose
domains lie in those of the given one, such as the localised sequence (`localisedSeq_Ω_subset`). -/
theorem spacingAt_le_of_Ω_subset (h : ∀ i, D'.Ω i ⊆ D.Ω i) (x : Site S.size) :
    D'.spacingAt x ≤ D.spacingAt x :=
  S.spacing_monotone ((D.toDomSeq.mem_iff x _).1 (h _ (D'.toDomSeq.mem_sc x)))

/-- **The cube `Q(x)`** (Core, `sec:chain-estimates`): the sites `z` with `|z - x|_∞ ≤ 2 a(x)`. -/
def unitCube (x : Site S.size) : Finset (Site S.size) := siteBox x (2 * S.L ^ D.toDomSeq.sc x)

/-- `Q(x)` is the set of the `z` with `|z - x|_∞ ≤ 2 a(x)`. -/
@[simp]
theorem mem_unitCube {x z : Site S.size} :
    z ∈ D.unitCube x ↔ dinf z x ≤ 2 * S.L ^ D.toDomSeq.sc x := by
  simp [unitCube, siteBox]

variable {D} {Y : Finset (Site S.size)} {x : Site S.size}

/-- A site within the distance `a(x)` of `x` and its neighbours lie in `Q(x)`. -/
theorem mem_unitCube_of_dinf_le_succ {z : Site S.size}
    (h : dinf z x ≤ S.L ^ D.toDomSeq.sc x + 1) : z ∈ D.unitCube x := by
  have := pow_pos S.L_pos (D.toDomSeq.sc x)
  rw [mem_unitCube]; omega

/-- `x ∈ Q(x)`. -/
theorem self_mem_unitCube (x : Site S.size) : x ∈ D.unitCube x :=
  mem_unitCube_of_dinf_le_succ (by simp)

/-- `x + e_μ ∈ Q(x)`. -/
theorem add_unit_mem_unitCube (μ : Fin 4) : x + unit S.size μ ∈ D.unitCube x :=
  mem_unitCube_of_dinf_le_succ (by have := dinf_add_unit x μ; omega)

/-- The bond `(x, x + e_μ)` with all its plaquettes lies in `Q(x)`. -/
theorem mem_innerBondsIn_unitCube (μ : Fin 4) : (μ, x) ∈ innerBondsIn (D.unitCube x) := by
  have hL := pow_pos S.L_pos (D.toDomSeq.sc x)
  have h2 : ∀ {y z : Site S.size}, dinf y x ≤ 1 → dinf z y ≤ 1 → z ∈ D.unitCube x :=
    fun {y z} h h' ↦ by
      have := dinf_triangle z y x
      rw [mem_unitCube]; omega
  have h0 : dinf x x ≤ 1 := by simp
  refine mem_innerBondsIn.2 fun ν _ ↦ ⟨plaqCorners_subset_iff.2 ⟨self_mem_unitCube x,
    h2 h0 (dinf_add_unit x ν), h2 h0 (dinf_add_unit x μ),
    h2 (dinf_add_unit x ν) (dinf_add_unit _ μ)⟩, plaqCorners_subset_iff.2
    ⟨h2 h0 (dinf_sub_unit x ν), by rw [sub_add_cancel]; exact self_mem_unitCube x,
      h2 (dinf_sub_unit x ν) (dinf_add_unit _ μ), ?_⟩⟩
  rw [sub_add_cancel]
  exact h2 h0 (dinf_add_unit x μ)

/-- **`Q(x) ⊆ Y'^∼` for the sites `x` of `Y'`** (Core, `sec:chain-estimates`: "which is contained in
`Y'^∼` because `2a(x) < M a_n`"), for the enlargement by one layer of a grid whose side is at least
`2a_n`, and a sequence whose domains above `n` are empty. -/
theorem unitCube_subset_enlargeSites {n : ℕ} (hn : D.Ω (n + 1) = ∅) (g : CubeGrid S.size)
    (hg : 2 * S.L ^ n ≤ g.side) (hx : x ∈ Y) : D.unitCube x ⊆ g.enlargeSites 1 Y := fun z hz ↦ by
  have hsc : D.toDomSeq.sc x ≤ n := not_lt.1 fun h ↦ by
    have := D.mem_toDomSeq_Ω.1 ((D.toDomSeq.mem_iff x (n + 1)).2 h)
    simp [hn] at this
  have h := (g.distGE_enlargeSites_compl 1 Y).symm
  rw [one_mul] at h
  exact h.mem_of_dinf_le (Nat.pos_of_ne_zero fun h0 ↦ by have := g.odd_side; simp [h0] at this) hx
    (((D.mem_unitCube).1 hz).trans ((Nat.mul_le_mul_left 2
      (Nat.pow_le_pow_right S.L_pos hsc)).trans hg))

end DomainSeq

/-! ### The setting -/

/-- **The setting of the estimates for the minimisers of localised sequences** (Core,
`sec:chain-estimates`, the second paragraph; for a refinement, the properties (a)–(d) after the
definition of refinements): the given sequence of domains `D`, the localised sequence `D'`, its
support `Y` (`Y'`) and the set `X` (`Y'^∼`, or `Y^{∘∼}` for a refinement) on whose bonds the fields
are given.  Of the properties which the proofs of the section use, two are its fields:

* (b) the domains of `D'` are contained in those of `D`;
* (c) `X` contains the cubes `Q(x)` of `eq:unit-gauge` for the sites `x` of `Y`, and with them the
  sites `z` with `|z - x|₁ ≤ a(x)` (`mem_X_of_d1_le`).

The other two concern the operators and the paths, not the fields and the norms.  (a), that `Y` is a
support of `D'`, is the predicate `LocalisedSetting.IsSupport`, which has numbers `M₁`, `R₂` of its
own; the block size and the separation are parameters of the type of `D'`.  (d), the paths in
`Y'^+` (`LocalisedSetting.plusSites`), comes from (G1) near a site (`lem:collar-geometry`(iii)).
The statements which need (a) or (d) assume it besides the setting. -/
@[ext]
structure LocalisedSetting {S : Scales} {e e' : ℕ} (he : e ≤ S.mT) (R : ℕ) (he' : e' ≤ S.mT)
    (R' : ℕ) where
  /-- The given sequence of domains `{Ω_i}`. -/
  D : DomainSeq S e he R
  /-- The localised sequence, or a refinement, `{Ω'_i}`. -/
  D' : DomainSeq S e' he' R'
  /-- The support `Y'` of the localised sequence. -/
  Y : Finset (Site S.size)
  /-- The set on whose bonds the fields are given. -/
  X : Finset (Site S.size)
  /-- (b): `Ω'_i ⊆ Ω_i`. -/
  Ω_subset : ∀ i, D'.Ω i ⊆ D.Ω i
  /-- (c): `Q(x) ⊆ X` for the sites `x` of `Y`. -/
  unitCube_subset : ∀ x ∈ Y, D.unitCube x ⊆ X

namespace LocalisedSetting

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  (𝔖 : LocalisedSetting he R he' R') {x : Site S.size}

/-- The support lies in the set which carries the fields. -/
theorem Y_subset_X : 𝔖.Y ⊆ 𝔖.X := fun x hx ↦
  𝔖.unitCube_subset x hx (DomainSeq.self_mem_unitCube x)

/-- The neighbours of the sites of the support lie in the set which carries the fields. -/
theorem add_unit_mem_X (hx : x ∈ 𝔖.Y) (μ : Fin 4) : x + unit S.size μ ∈ 𝔖.X :=
  𝔖.unitCube_subset x hx (DomainSeq.add_unit_mem_unitCube μ)

/-- The second part of (c): the sites `z` with `|z - x|₁ ≤ a(x)` lie in the set which carries the
fields. -/
theorem mem_X_of_d1_le (hx : x ∈ 𝔖.Y) {z : Site S.size}
    (hz : d1 x z ≤ S.L ^ 𝔖.D.toDomSeq.sc x) : z ∈ 𝔖.X :=
  𝔖.unitCube_subset x hx (DomainSeq.mem_unitCube_of_dinf_le_succ
    (((dinf_comm z x).trans_le ((dinf_le_d1 x z).trans hz)).trans (Nat.le_succ _)))

/-- `j'(x) ≤ n(x)`: the layer of a site in the localised sequence is at most that in the given one,
so that the spacing is at most the unit (`DomainSeq.spacingAt_le_of_Ω_subset`). -/
theorem sc_le (x : Site S.size) : 𝔖.D'.toDomSeq.sc x ≤ 𝔖.D.toDomSeq.sc x :=
  (𝔖.D.toDomSeq.mem_iff x _).1 (𝔖.Ω_subset _ (𝔖.D'.toDomSeq.mem_sc x))

/-- **The spacing is at most the unit**, `b(x) ≤ a(x)` (Core, `sec:chain-estimates`). -/
theorem spacingAt_le (x : Site S.size) : 𝔖.D'.spacingAt x ≤ 𝔖.D.spacingAt x :=
  DomainSeq.spacingAt_le_of_Ω_subset 𝔖.Ω_subset x

/-- **The set `Y'^+`** (Core, `sec:chain-estimates` and (G2)): the sites of `X` at an
`ℓ^∞`-distance of at most `a₀` from `Y`. -/
def plusSites : Finset (Site S.size) := 𝔖.X ∩ siteNbhd 𝔖.Y 1

variable {𝔖} in
/-- `Y'^+` consists of the sites of `X` with `dist_∞(y, Y) ≤ 1`. -/
@[simp]
theorem mem_plusSites {y : Site S.size} : y ∈ 𝔖.plusSites ↔ y ∈ 𝔖.X ∧ infDinf y 𝔖.Y ≤ 1 := by
  rw [plusSites, mem_inter, mem_siteNbhd_iff_infDinf_le, Nat.cast_one]

/-- The set `Y'^+` lies in the set which carries the fields. -/
theorem plusSites_subset_X : 𝔖.plusSites ⊆ 𝔖.X := inter_subset_left

/-- The support lies in `Y'^+`. -/
theorem Y_subset_plusSites : 𝔖.Y ⊆ 𝔖.plusSites :=
  subset_inter 𝔖.Y_subset_X (subset_siteNbhd 𝔖.Y 1)

/-! #### The property (a) -/

/-- **The property (a) of the setting** (Core, `sec:chain-estimates`): `Y` is a support of the
localised sequence `D'` (`DomainSeq.Support`, `def:support`), a union of cubes of the grid
`π^{M₁}_0` with `M₁ = L^{eM₁}` which contains the sites within `R₂ M₁ a₁` of `Ω'_1`. -/
def IsSupport (eM₁ : ℕ) (heM₁ : eM₁ ≤ S.mT + S.k) (R₂ : ℕ) : Prop :=
  ∃ W : 𝔖.D'.Support eM₁ heM₁ R₂, W.sites = 𝔖.Y

variable {𝔖} in
/-- **The property (a) in terms of the sites** (Core, `def:support`): `Y` is a union of cubes of the
grid `π^{M₁}_0`, and it contains the sites within `R₂ M₁ a₁` of `Ω'_1`. -/
theorem isSupport_iff {eM₁ : ℕ} {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ} :
    𝔖.IsSupport eM₁ heM₁ R₂ ↔ (S.grid eM₁ heM₁).IsUnion 𝔖.Y ∧
      ∀ x y, y ∈ 𝔖.D'.Ω 1 → dinf x y ≤ R₂ * S.L ^ eM₁ * S.L → x ∈ 𝔖.Y := by
  refine ⟨?_, fun h ↦ ⟨⟨𝔖.Y, h.1, h.2⟩, rfl⟩⟩
  rintro ⟨W, hW⟩
  exact hW ▸ ⟨W.isUnion, W.mem_of_dinf_le⟩

/-- **The support of the localised sequence with the sites `Y`**, for a setting with the property
(a). -/
@[simps]
def IsSupport.toSupport {𝔖 : LocalisedSetting he R he' R'} {eM₁ : ℕ} {heM₁ : eM₁ ≤ S.mT + S.k}
    {R₂ : ℕ} (h : 𝔖.IsSupport eM₁ heM₁ R₂) : 𝔖.D'.Support eM₁ heM₁ R₂ :=
  ⟨𝔖.Y, (isSupport_iff.1 h).1, (isSupport_iff.1 h).2⟩

/-! #### Other sets -/

/-- The setting for the same sequences and other sets, if the second contains the cubes `Q(x)` of
the sites of the first. -/
@[simps]
def withSets (Y X : Finset (Site S.size)) (hQ : ∀ x ∈ Y, 𝔖.D.unitCube x ⊆ X) :
    LocalisedSetting he R he' R' where
  D := 𝔖.D
  D' := 𝔖.D'
  Y := Y
  X := X
  Ω_subset := 𝔖.Ω_subset
  unitCube_subset := hQ

/-- The setting for its own sets. -/
@[simp]
theorem withSets_self : 𝔖.withSets 𝔖.Y 𝔖.X 𝔖.unitCube_subset = 𝔖 := rfl

end LocalisedSetting

/-- **The setting of the text** (Core, `sec:chain-estimates`), for a sequence `{Ω_i}_{i ≤ n}`, one
whose domain of the index `n + 1` is empty (`hD`): the sequence localised to `Y` of the order `n`,
and `X = Y^∼`, the enlargement by one layer of the cubes of a grid.

It is more general than the text in two points.  The grid is any one whose side is at least `2a_n`;
the text takes `π_n`, or the grid of side `(M/L) a_n`.  The set `Y` is any set of sites; in the text
it is a connected union of cubes of the grid, and `Y^∼` lies in the support of the given sequence.
That `Y` is a union of cubes makes it a support of the localised sequence
(`isSupport_localisedSetting`). -/
@[simps]
def DomainSeq.localisedSetting {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    (D : DomainSeq S e he R) (eMc M₁ : ℕ) (Y : Finset (Site S.size)) (heMc : eMc ≤ S.mT)
    (heMc_le : eMc ≤ e) (hR : 27 ≤ R) (n : ℕ) (hn : n ≤ S.k) (hD : D.Ω (n + 1) = ∅)
    (g : CubeGrid S.size) (hg : 2 * S.L ^ n ≤ g.side) : LocalisedSetting he R heMc 27 where
  D := D
  D' := D.localisedSeq eMc M₁ Y heMc heMc_le hR n hn
  Y := Y
  X := g.enlargeSites 1 Y
  Ω_subset := DomainSeq.localisedSeq_Ω_subset
  unitCube_subset _ hx := DomainSeq.unitCube_subset_enlargeSites hD g hg hx

/-- **The setting of the text has the property (a)** (Core, the remark after `def:minimal-sequence`
and `def:localised-sequence`; `localisedSeqSupport`), if `Y` is a union of cubes of the grid
`π^{M₁'}_0`, `M₁' = L^{eM₁}`, and, for `n ≥ 1`, of cubes of side `L M_c`, and if `M₁ > 0` and
`R₂ M₁' ≤ M_c`.  Here `M₁` is the distance of the first domain of the localised sequence from the
complement of `Y`. -/
theorem DomainSeq.isSupport_localisedSetting {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    {D : DomainSeq S e he R} {eMc M₁ : ℕ} {Y : Finset (Site S.size)} {heMc : eMc ≤ S.mT}
    {heMc_le : eMc ≤ e} {hR : 27 ≤ R} {n : ℕ} {hn : n ≤ S.k} {hD : D.Ω (n + 1) = ∅}
    {g : CubeGrid S.size} {hg : 2 * S.L ^ n ≤ g.side} {eM₁ : ℕ} {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ}
    (hY₀ : (S.grid eM₁ heM₁).IsUnion Y) {hg' : eMc + 1 ≤ S.mT + S.k}
    (hY : 1 ≤ n → (S.grid (eMc + 1) hg').IsUnion Y) (hM₁ : 0 < M₁)
    (hR₂ : R₂ * S.L ^ eM₁ ≤ S.L ^ eMc) :
    (D.localisedSetting eMc M₁ Y heMc heMc_le hR n hn hD g hg).IsSupport eM₁ heM₁ R₂ :=
  ⟨DomainSeq.localisedSeqSupport (heMc_le := heMc_le) (hR := hR) hY₀ hY hM₁ hR₂, rfl⟩

end WilsonLoop

end CoreLean

end
