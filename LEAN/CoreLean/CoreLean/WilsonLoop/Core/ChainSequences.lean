module

public import CoreLean.WilsonLoop.Core.CutSequence
public import CoreLean.WilsonLoop.Core.LocalisedSequence
public import CoreLean.WilsonLoop.Core.ReducedRegions
public import CoreLean.WilsonLoop.Core.RLabel
public import CoreLean.WilsonLoop.Core.SequenceSupport

/-!
# The sequences of the chain from the old background to the new one — `lem:chain-sequences`

The chain of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:chain`) compares a term of
the old action at the background of a treated term with its value at the new background, through
minimal configurations of three sequences of domains.  This file defines these sequences
(`def:chain-sequences`) for a label of the order `n`, the data `P` of the operation and a set `𝒳`
of small and old components, and proves `lem:chain-sequences`.

This chain, of Core `sec:chain`, is a chain of configurations on one torus.  It is not the chain
`𝔗_∞` of tori `𝕋_m` of the one-loop window and the small-field step (`Core/ChainTorusSides.lean`,
`Core/ChainRegularLevel.lean` and their neighbours), with which it shares only the word.

## The definitions of the Core

With `h = n - N` and the sets `W_h^{∼q}` of `def:treated-components` (operations of `𝗋_{h+1}`),
`eq:chain-regions` puts `𝒵 = ⋃_{X ∈ 𝒳} X` and `𝒲_q = ⋃_{X ∈ 𝒳} W_h^{∼q}`, `q ∈ {1, 2, 3}`.

* The *old sequence* `{Ω''_i}` is, in the components of `𝒳`, the sequence of `def:reduced-regions`
  and elsewhere that of the label.
* `𝒴` is the closure of `𝕋 \ 𝒲₂`; `Ω_i(𝒴)`, `Ω_i(𝒲₂)`, `i ≤ h`, are the domains of the minimal
  sequences of `𝒴` and `𝒲₂` of the order `h` (`def:minimal-sequence`).
* (i) The *new sequence* is `Ω^n_i = Ω''_i ∪ 𝒵`, `i ≤ n`.
* (ii) The *cut sequence* is `Ω^c_i = Ω''_i ∩ (Ω_i(𝒴) ∪ Ω_i(𝒲₂))` for `i ≤ h` and `Ω''_i` for
  `h < i ≤ n` (`eq:cut-sequence`).
* (iii) Its *outer part* consists of the sets `Ω^c_i ∩ 𝒴`, its *inner part* of the sets
  `Ω^c_i ∩ 𝒲₂`, which is the old sequence localised to `𝒲₂`, of the order `h`.

All of them are continued by empty sets above `n`.

## Main definitions

* `CoreLean.WilsonLoop.Label.chainOldΩ`, `Label.AreSmallOld.chainOldSeq`: the old sequence.
* `CoreLean.WilsonLoop.Label.chainNbhd`, `Label.chainOuterRegion`: `𝒲_q` and `𝒴`.
* `CoreLean.WilsonLoop.Label.chainNewΩ`, `Label.AreSmallOld.chainNewSeq`: the new sequence.
* `CoreLean.WilsonLoop.Label.chainCutΩ`, `Label.AreSmallOld.chainCutSeq`: the cut sequence, an
  instance of the sequences made minimal on two sides of a surface (`DomainSeq.cutSeq`).
* `Label.AreSmallOld.chainOuterSeq`, `Label.AreSmallOld.chainInnerSeq`: its outer and inner parts,
  with the supports `Label.AreSmallOld.chainOuterSupport` (`𝒴`) and
  `Label.AreSmallOld.chainInnerSupport` (`𝒲₂`).

The set `𝒵` is `Label.treatedRegion` (`Core/RLabel.lean`) and the predicate that the components of
`𝒳` are small and old is `Label.AreSmallOld` (`Core/SmallOldComponents.lean`).

## Main statements

* `Label.AreSmallOld.chainOldSeq`: the old sequence is a sequence of domains with the block size
  `M` and the separation `27` (`lem:reduced-regions`(iii) applied to the components in turn);
  `Label.AreSmallOld.Ω_subset_chainOldΩ`: it contains the sequence of the label.
* `lem:chain-sequences`(i): `Label.AreSmallOld.chainNewSeq` and `Label.AreSmallOld.chainCutSeq`
  are sequences of domains with the block sizes `M` and `M_c` and the separation `27`;
  `Label.chainCutΩ_subset_chainOldΩ`, `Label.chainOldΩ_subset_chainNewΩ`: `Ω^c_i ⊂ Ω''_i ⊂ Ω^n_i`.
  `Label.AreSmallOld.rLabel_toDomainSeq_eq_chainNewSeq`: the new sequence is the sequence of the
  label which the operation forms.
* `lem:chain-sequences`(ii): `Label.mem_chainCutΩ_of_distGE` (the points of `Ω''_i` at the
  distance `ρ_h = 2 (27 + L) M_c a_{h-1}` from `∂𝒲₂`, `Scales.minimalDepthBound`),
  `Label.AreSmallOld.mem_chainCutΩ_of_dinf_le`,
  `Label.AreSmallOld.mem_chainCutΩ_of_mem_chainNbhd_one`,
  `Label.AreSmallOld.mem_chainCutΩ_of_notMem_chainNbhd_three` (the particular case, and the
  points within `2 a_h` of `𝒲₁`), `Label.AreSmallOld.mem_chainCutΩ_iff` (there the cut sequence and
  the old one agree), and `Label.AreSmallOld.distGE_of_mem_chainCutΩ_one` (no point of `Ω^c_1`
  within `M_c a_1` of `∂𝒲₂`).
* `lem:chain-sequences`(iii): `Label.AreSmallOld.chainOuterSeq_Ω`,
  `Label.AreSmallOld.chainInnerSeq_Ω` (the domains of the two parts),
  `Label.AreSmallOld.chainOuterSeq_Ω_subset_chainNewSeq_Ω` (`Ω^𝒴_j ⊂ Ω^n_j`), the supports above,
  and `Label.AreSmallOld.notMem_chainCutΩ_one_of_dinf_le` (the sites next to `∂𝒲₂`, among them the
  ends of the bonds and the corners of the plaquettes of neither part, are in the layer `0`),
  with the bonds across `∂𝒲₂` in `Label.AreSmallOld.mem_layerBonds_zero_chainCutSeq`.

## Implementation notes

* **Sets of sites.**  As everywhere in this folder, a union of cubes is described by its set of
  fine sites, and the closure of the complement of such a set by the complement of the set of
  sites (`Core/Sequence.lean`).  So `𝒴 = 𝒲₂ᶜ`, and "a point of `𝒴` at a distance `ρ` from
  `∂𝒲₂`" is `DistGE ρ 𝒲₂ {x}`, "a point of `𝒲₂` at a distance `ρ` from `∂𝒲₂`" is
  `DistGE ρ 𝒲₂ᶜ {x}`.
* **The minimal sequences of the order `h`** enter through their domains `Ω_i(X)`, `i ≤ h`
  (`minimalDomain`); `Ω^c_i` reads them only at `i ≤ h`.
* **The hypotheses.**  The Core forms the chain for the treated components of a term of a fresh
  density, which are small and old (`AreSmallOld`), with the standing assumption `L ≥ 28` of
  `sec:r-operation` and the numbers `M ≥ L² M_c`, `M_c ≥ M₁ > 0`, `M_c ≥ R₂ M₁` of
  `def:minimal-sequence` and `eq:layer-condition` (the proof of `lem:chain-sequences` uses
  `M ≥ L² M₂ ≥ L² M_c`).  The depth `M₁` of the first minimal domain and the exponent `eM₁` of the
  support grid `π^{M₁}_0` are separate parameters, as in `minimalSeqSupport`.  `𝒳` may be empty;
  then `𝒲_q = ∅`, `𝒴 = 𝕋`, and the three sequences are that of the label.
* **The layer `0` next to `∂𝒲₂`.**  The last statement of (iii) is stated for sites: a site within
  `M_c a_1` of a site across `∂𝒲₂` is not in `Ω^c_1`.  The ends of a bond of `T^{(0)}` of neither
  part, and the corners of a plaquette of neither part, are such sites (at the distance `a_0 = 1`).
  The bond form is `mem_layerBonds_zero_chainCutSeq`; the plaquette form, which needs the
  distance of two corners of a plaquette, is left to the members of the chain.
* **Homes.**  `CubeGrid.IsUnion.biUnion` belongs in `Core/SiteSets.lean`, next to
  `CubeGrid.IsUnion.union`; it is here because about a thousand modules import that file.

## References

* Core, `sec:chain`, `eq:chain-regions`, `def:chain-sequences`, `eq:cut-sequence`,
  `lem:chain-sequences`; `def:reduced-regions`, `lem:reduced-regions`, `def:minimal-sequence` and
  the remark after it, `def:localised-sequence`, `def:r-operation` (the new label).
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

/-- A union of a family of unions of cubes is a union of cubes. -/
theorem CubeGrid.IsUnion.biUnion {m : ℕ} [NeZero m] {g : CubeGrid m} {ι : Type*} {s : Finset ι}
    {f : ι → Finset (Site m)} (h : ∀ i ∈ s, g.IsUnion (f i)) : g.IsUnion (s.biUnion f) := by
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_biUnion.1 hx
  exact (h i hi x hxi).trans (subset_biUnion_of_mem f hi)

/-- **`ρ_h + 27 M_c a_h < M R_{h+1} a_{h+1}`** for `M ≥ L² M_c` and `L ≥ 28`, with
`ρ_h = 2 (27 + L) M_c a_{h-1}` (Core, the third fact of the proof of `lem:chain-sequences`:
`M R_{h+1} a_{h+1} ≥ L³ M_c a_h` and `ρ_h ≤ 4 M_c a_h`; upstream's real-valued
`CoreLean.ChainSequencesArith.third_fact`). -/
theorem CubeSystem.minimalDepthBound_add_le (C : CubeSystem) {eMc : ℕ} (hL : 28 ≤ C.L)
    (heMc : eMc + 2 ≤ C.eM) (h : ℕ) :
    C.minimalDepthBound eMc h + (27 * C.L ^ eMc * C.L ^ h + 1) ≤
      C.M * C.R (h + 1) * C.L ^ (h + 1) := by
  have hR : 1 ≤ C.R (h + 1) := Nat.one_le_pow _ _ C.L_pos
  have hM : C.L ^ eMc * C.L ^ 2 ≤ C.M := by
    rw [← pow_add]; exact Nat.pow_le_pow_right C.L_pos heMc
  have hh : C.L ^ (h - 1) ≤ C.L ^ h := Nat.pow_le_pow_right C.L_pos (Nat.sub_le _ _)
  have hb : 1 ≤ C.L ^ eMc * C.L ^ h := Nat.one_le_iff_ne_zero.2 (by positivity)
  set b := C.L ^ eMc * C.L ^ h
  have hrhs : C.L ^ 3 * b ≤ C.M * C.R (h + 1) * C.L ^ (h + 1) := by
    calc C.L ^ 3 * b = C.L ^ eMc * C.L ^ 2 * 1 * C.L ^ (h + 1) := by ring
      _ ≤ C.M * C.R (h + 1) * C.L ^ (h + 1) := by gcongr
  have hL3 : 82 + 2 * C.L ≤ C.L ^ 3 := by
    have : 28 * 28 ≤ C.L ^ 2 := by
      calc 28 * 28 ≤ C.L * C.L := Nat.mul_le_mul hL hL
        _ = C.L ^ 2 := by ring
    nlinarith
  have hρ : C.minimalDepthBound eMc h ≤ 2 * (27 + C.L) * b := by
    simp only [Scales.minimalDepthBound, b, mul_assoc]
    gcongr
  calc C.minimalDepthBound eMc h + (27 * C.L ^ eMc * C.L ^ h + 1)
      ≤ 2 * (27 + C.L) * b + (27 * b + 1) := by simp only [b, mul_assoc] at hρ ⊢; omega
    _ ≤ (82 + 2 * C.L) * b := by nlinarith
    _ ≤ C.L ^ 3 * b := Nat.mul_le_mul_right _ hL3
    _ ≤ _ := hrhs

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams)
  (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx))

/-! ### The sets of the chain -/

/-- **The old sequence `{Ω''_i}`** (Core, the text before `def:chain-sequences`): in the
components of `𝒳` the reduced domains of `def:reduced-regions` (`Label.reducedΩ`), elsewhere the
domains of the label. -/
noncomputable def chainOldΩ (j : ℕ) : Finset (Site C.size) :=
  (ℓ.Ω j \ ℓ.treatedRegion 𝒳) ∪
    𝒳.biUnion fun X ↦ ℓ.reducedΩ P X j ∩ (C.pi n ℓ.ord_le).unionSites X

/-- **The sets `𝒲_q = ⋃_{X ∈ 𝒳} W_h^{∼q}`** (Core, `eq:chain-regions`), with the operations of
`𝗋_{h+1}`. -/
def chainNbhd (q : ℕ) : Finset (Site C.size) :=
  𝒳.biUnion fun X ↦ ℓ.oldNbhd X (P.oldOrder n) q

/-- **The set `𝒴`, the closure of `𝕋 \ 𝒲₂`** (Core, `def:chain-sequences`), as the complement
of the set of sites of `𝒲₂`. -/
def chainOuterRegion : Finset (Site C.size) := (ℓ.chainNbhd P 𝒳 2)ᶜ

/-- **The domains `Ω^n_i = Ω''_i ∪ 𝒵` of the new sequence** (Core, `def:chain-sequences`(i)),
`i ≤ n`, continued by empty sets. -/
noncomputable def chainNewΩ (j : ℕ) : Finset (Site C.size) :=
  if j ≤ n then ℓ.chainOldΩ P 𝒳 j ∪ ℓ.treatedRegion 𝒳 else ∅

/-- **The domains of the cut sequence** (Core, `def:chain-sequences`(ii), `eq:cut-sequence`):
`Ω^c_i = Ω''_i ∩ (Ω_i(𝒴) ∪ Ω_i(𝒲₂))` for `i ≤ h`, with the domains of the minimal sequences of
`𝒴` and `𝒲₂` (block size `M_c = L^{eMc}`, first distance `M₁`), and `Ω''_i` for `i > h`. -/
noncomputable def chainCutΩ (eMc M₁ : ℕ) : ℕ → Finset (Site C.size) :=
  cutΩ C.toScales eMc M₁ (ℓ.chainOldΩ P 𝒳) (ℓ.chainOuterRegion P 𝒳) (ℓ.chainNbhd P 𝒳 2)
    (P.oldOrder n)

variable {ℓ P 𝒳}

theorem mem_chainNbhd {q : ℕ} {x : Site C.size} :
    x ∈ ℓ.chainNbhd P 𝒳 q ↔ ∃ X ∈ 𝒳, x ∈ ℓ.oldNbhd X (P.oldOrder n) q := by
  simp [chainNbhd]

theorem chainNbhd_mono {q q' : ℕ} (h : q ≤ q') : ℓ.chainNbhd P 𝒳 q ⊆ ℓ.chainNbhd P 𝒳 q' :=
  biUnion_subset_biUnion_of_subset_left _ Subset.rfl |>.trans
    (biUnion_mono fun _ _ ↦ oldNbhd_mono h)

@[simp]
theorem compl_chainOuterRegion : (ℓ.chainOuterRegion P 𝒳)ᶜ = ℓ.chainNbhd P 𝒳 2 :=
  compl_compl _

/-- `𝒴` and `𝒲₂` are disjoint. -/
theorem disjoint_chainOuterRegion_chainNbhd :
    Disjoint (ℓ.chainOuterRegion P 𝒳) (ℓ.chainNbhd P 𝒳 2) :=
  disjoint_compl_left

/-! ### The old sequence -/

/-- Outside `𝒵` the old sequence is the sequence of the label. -/
theorem mem_chainOldΩ_of_notMem_treatedRegion {j : ℕ} {x : Site C.size}
    (hx : x ∉ ℓ.treatedRegion 𝒳) : x ∈ ℓ.chainOldΩ P 𝒳 j ↔ x ∈ ℓ.Ω j := by
  simp only [chainOldΩ, mem_union, mem_sdiff, hx, not_false_eq_true, and_true, mem_biUnion,
    mem_inter, or_iff_left_iff_imp, forall_exists_index, and_imp]
  exact fun X hX _ hxX ↦ absurd (unionSites_subset_treatedRegion hX hxX) hx

/-- Up to the old order `h` the old sequence is the sequence of the label. -/
theorem chainOldΩ_of_le_oldOrder {j : ℕ} (hj : j ≤ P.oldOrder n) : ℓ.chainOldΩ P 𝒳 j = ℓ.Ω j := by
  ext x
  by_cases hx : x ∈ ℓ.treatedRegion 𝒳
  · obtain ⟨X, hX, hxX⟩ := mem_treatedRegion.1 hx
    simp only [chainOldΩ, reducedΩ_of_le_oldOrder hj, mem_union, mem_sdiff, hx, not_true_eq_false,
      and_false, false_or, mem_biUnion, mem_inter]
    exact ⟨fun ⟨_, _, h, _⟩ ↦ h, fun h ↦ ⟨X, hX, h, hxX⟩⟩
  · exact mem_chainOldΩ_of_notMem_treatedRegion hx

@[simp]
theorem chainOldΩ_zero : ℓ.chainOldΩ P 𝒳 0 = univ := by
  rw [chainOldΩ_of_le_oldOrder (Nat.zero_le _), ℓ.Ω_zero]

/-- Above the order `n` the old sequence is empty. -/
theorem chainOldΩ_of_gt {j : ℕ} (hj : n < j) : ℓ.chainOldΩ P 𝒳 j = ∅ := by
  ext x
  simp [chainOldΩ, ℓ.Ω_of_lt j hj, reducedΩ_of_gt hj]

namespace AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P 𝒳)
include h𝒳

/-- In a component `X` of `𝒳` the old sequence is the reduced sequence of `X`. -/
theorem mem_chainOldΩ_iff {j : ℕ} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
    {x : Site C.size} (hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X) :
    x ∈ ℓ.chainOldΩ P 𝒳 j ↔ x ∈ ℓ.reducedΩ P X j := by
  have hx := unionSites_subset_treatedRegion (ℓ := ℓ) hX hxX
  simp only [chainOldΩ, mem_union, mem_sdiff, hx, not_true_eq_false, and_false, false_or,
    mem_biUnion, mem_inter]
  refine ⟨fun ⟨Y, hY, h, hxY⟩ ↦ ?_, fun h ↦ ⟨X, hX, h, hxX⟩⟩
  obtain rfl : Y = X := by
    by_contra hne
    exact disjoint_left.1 (disjoint_unionSites_of_mem_largeComponents
      (h𝒳 Y hY).mem_largeComponents (h𝒳 X hX).mem_largeComponents hne) hxY hxX
  exact h

/-- **The old sequence contains the sequence of the label** (Core, the proof of
`lem:chain-sequences`, by `lem:reduced-regions`(iii)). -/
theorem Ω_subset_chainOldΩ (j : ℕ) : ℓ.Ω j ⊆ ℓ.chainOldΩ P 𝒳 j := by
  intro x hx
  by_cases hxZ : x ∈ ℓ.treatedRegion 𝒳
  · obtain ⟨X, hX, hxX⟩ := mem_treatedRegion.1 hxZ
    exact (h𝒳.mem_chainOldΩ_iff hX hxX).2 ((h𝒳 X hX).Ω_subset_reducedΩ j hx)
  · exact (mem_chainOldΩ_of_notMem_treatedRegion hxZ).2 hx

/-- The old sequence decreases. -/
theorem chainOldΩ_succ_subset (j : ℕ) : ℓ.chainOldΩ P 𝒳 (j + 1) ⊆ ℓ.chainOldΩ P 𝒳 j := by
  intro x hx
  by_cases hxZ : x ∈ ℓ.treatedRegion 𝒳
  · obtain ⟨X, hX, hxX⟩ := mem_treatedRegion.1 hxZ
    rw [h𝒳.mem_chainOldΩ_iff hX hxX] at hx ⊢
    exact (h𝒳 X hX).reducedΩ_succ_subset j hx
  · rw [mem_chainOldΩ_of_notMem_treatedRegion hxZ] at hx ⊢
    exact ℓ.Ω_succ_subset j hx

/-- `Ω''_j` is a union of cubes of `π_j`. -/
theorem isUnion_chainOldΩ {j : ℕ} (hjk : j ≤ C.k) : (C.pi j hjk).IsUnion (ℓ.chainOldΩ P 𝒳 j) := by
  rcases le_or_gt j n with hjn | hjn
  · have hXs : ∀ X : Finset (C.pi n ℓ.ord_le).Idx,
        (C.pi j hjk).IsUnion ((C.pi n ℓ.ord_le).unionSites X) := fun X ↦
      (isUnion_unionSites X).of_dvd (C.pi_side_dvd_pi_of_le hjn ℓ.ord_le)
    exact ((ℓ.toDomainSeq.isUnion j hjk).sdiff (hXs _)).union
      (IsUnion.biUnion fun X hX ↦ ((h𝒳 X hX).isUnion_reducedΩ hjk).inter (hXs X))
  · rw [chainOldΩ_of_gt hjn]
    exact isUnion_empty

/-- **The separation of the old sequence**: for `1 ≤ j < k`,
`dist((Ω''_j)ᶜ, Ω''_{j+1}) > 27 M a_j`, with `L ≥ 28` (`lem:reduced-regions`(iii) applied to the
components in turn).  A pair of points in one component, or with one point outside `𝒵`, is
separated by the reduced sequence of a component or by the sequence of the label; a pair in two
components by the distance `M R_n a_n` between them (`IsSmallOld.distGE_Z_sdiff`). -/
theorem distGE_chainOldΩ (hL : 28 ≤ C.L) {j : ℕ} (hj1 : 1 ≤ j) (hjk : j < C.k) :
    DistGE (27 * C.L ^ C.eM * C.L ^ j + 1) (ℓ.chainOldΩ P 𝒳 j)ᶜ (ℓ.chainOldΩ P 𝒳 (j + 1)) := by
  intro x hx y hy
  rw [mem_compl] at hx
  have hjn : j < n := by
    by_contra h
    rw [chainOldΩ_of_gt (by omega)] at hy
    exact notMem_empty y hy
  by_cases hyZ : y ∈ ℓ.treatedRegion 𝒳
  · obtain ⟨X, hX, hyX⟩ := mem_treatedRegion.1 hyZ
    have hy' := (h𝒳.mem_chainOldΩ_iff hX hyX).1 hy
    by_cases hx' : x ∈ ℓ.reducedΩ P X j
    · -- `x` lies outside `X`, in another component `X'` of `𝒳`
      have hxX : x ∉ (C.pi n ℓ.ord_le).unionSites X := fun hxX ↦
        hx ((h𝒳.mem_chainOldΩ_iff hX hxX).2 hx')
      have hxZ : x ∈ ℓ.treatedRegion 𝒳 := by
        by_contra hxZ
        refine hx ((mem_chainOldΩ_of_notMem_treatedRegion hxZ).2 ?_)
        have := mem_inter.2 ⟨hx', mem_compl.2 hxX⟩
        rw [reducedΩ_inter_compl] at this
        exact (mem_inter.1 this).1
      obtain ⟨X', hX', hxX'⟩ := mem_treatedRegion.1 hxZ
      have hD : 27 * C.L ^ C.eM * C.L ^ j + 1 ≤ C.M * C.R n * C.L ^ n :=
        C.mul_M_mul_pow_lt_M_mul_R_mul_pow (C.lt_L_mul_R_of_le_L hL n) hjn
      have := (h𝒳 X hX).distGE_Z_sdiff.symm x
        (mem_sdiff.2 ⟨(h𝒳 X' hX').unionSites_subset_Z hxX', hxX⟩) y hyX
      omega
    · exact (h𝒳 X hX).distGE_reducedΩ hL hj1 hjk x (mem_compl.2 hx') y hy'
  · rw [mem_chainOldΩ_of_notMem_treatedRegion hyZ] at hy
    by_cases hxZ : x ∈ ℓ.treatedRegion 𝒳
    · obtain ⟨X, hX, hxX⟩ := mem_treatedRegion.1 hxZ
      have hyX : y ∉ (C.pi n ℓ.ord_le).unionSites X := fun hyX ↦
        hyZ (unionSites_subset_treatedRegion hX hyX)
      have hy' : y ∈ ℓ.reducedΩ P X (j + 1) := by
        have := mem_inter.2 ⟨hy, mem_compl.2 hyX⟩
        rw [← reducedΩ_inter_compl] at this
        exact (mem_inter.1 this).1
      exact (h𝒳 X hX).distGE_reducedΩ hL hj1 hjk x
        (mem_compl.2 fun h ↦ hx ((h𝒳.mem_chainOldΩ_iff hX hxX).2 h)) y hy'
    · exact ℓ.toDomainSeq.sep j hj1 hjk x
        (mem_compl.2 fun h ↦ hx ((mem_chainOldΩ_of_notMem_treatedRegion hxZ).2 h)) y hy

/-- **The old sequence is a sequence of domains** with the block size `M` and the separation `27`
(Core, the proof of `lem:chain-sequences`, by `lem:reduced-regions`(iii) applied to the components
in turn), under the standing assumption `L ≥ 28` of `sec:r-operation`. -/
noncomputable def chainOldSeq (hL : 28 ≤ C.L) : DomainSeq C.toScales C.eM C.eM_le_mT 27 where
  Ω := ℓ.chainOldΩ P 𝒳
  Ω_zero := chainOldΩ_zero
  Ω_succ_subset := h𝒳.chainOldΩ_succ_subset
  Ω_eq_empty _ hj := chainOldΩ_of_gt (by have := ℓ.ord_le; omega)
  isUnion _ hj := h𝒳.isUnion_chainOldΩ hj
  sep _ hj1 hjk := h𝒳.distGE_chainOldΩ hL hj1 hjk

@[simp]
theorem chainOldSeq_Ω (hL : 28 ≤ C.L) : (h𝒳.chainOldSeq hL).Ω = ℓ.chainOldΩ P 𝒳 := rfl

end AreSmallOld

/-! ### The new sequence -/

/-- Outside `𝒵` the old sequence is that of the label, so that `Ω''_j ∪ 𝒵 = Ω_j ∪ 𝒵`. -/
theorem chainOldΩ_union_treatedRegion (j : ℕ) :
    ℓ.chainOldΩ P 𝒳 j ∪ ℓ.treatedRegion 𝒳 = ℓ.Ω j ∪ ℓ.treatedRegion 𝒳 := by
  ext x
  by_cases hx : x ∈ ℓ.treatedRegion 𝒳
  · simp [hx]
  · simp [hx, mem_chainOldΩ_of_notMem_treatedRegion hx]

/-- **The new sequence is the sequence of the label which the operation forms** (Core,
`def:chain-sequences`(i) and the new label after `lem:r-integrals`): its domains are
`Ω''_j ∪ 𝒵 = Ω_j ∪ 𝒵` for `j ≤ n`. -/
theorem chainNewΩ_eq_rLabel_Ω (ρ : ℓ.RChoice) (hρ : ρ.treated = 𝒳) (hLR : 27 < C.L * C.R n) :
    ℓ.chainNewΩ P 𝒳 = (ℓ.rLabel ρ hLR).Ω := by
  funext j
  unfold chainNewΩ
  split_ifs with hj
  · rw [rLabel_Ω_of_le ρ hLR hj, chainOldΩ_union_treatedRegion, RChoice.region, hρ]
  · exact ((ℓ.rLabel ρ hLR).Ω_of_lt j (by omega)).symm

namespace AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P 𝒳)
include h𝒳

/-- **The new sequence is a sequence of domains** with the block size `M` and the separation `27`
(Core, `lem:chain-sequences`(i)): it is the sequence of the label which an operation treating the
components of `𝒳` forms (`Label.rLabel`), whatever their classes, for `L ≥ 28`. -/
noncomputable def chainNewSeq (hL : 28 ≤ C.L) : DomainSeq C.toScales C.eM C.eM_le_mT 27 :=
  (ℓ.rLabel (RChoice.ofSmallOld P 𝒳 𝒳 ∅ h𝒳 Subset.rfl (empty_subset _))
    (C.lt_L_mul_R_of_le_L hL n)).toDomainSeq.copy (ℓ.chainNewΩ P 𝒳)
    (chainNewΩ_eq_rLabel_Ω (RChoice.ofSmallOld P 𝒳 𝒳 ∅ h𝒳 Subset.rfl (empty_subset _)) rfl
      (C.lt_L_mul_R_of_le_L hL n))

@[simp]
theorem chainNewSeq_Ω (hL : 28 ≤ C.L) : (h𝒳.chainNewSeq hL).Ω = ℓ.chainNewΩ P 𝒳 := rfl

/-- **The sequence of the new label of an operation is the new sequence of the chain** (Core,
`def:chain-sequences`(i); the proof of `prop:history-regular`, "the sequence of the new label is a
sequence of domains ... by `lem:chain-sequences`(i)"). -/
theorem rLabel_toDomainSeq_eq_chainNewSeq (hL : 28 ≤ C.L) (ρ : ℓ.RChoice) (hρ : ρ.treated = 𝒳)
    (hLR : 27 < C.L * C.R n) : (ℓ.rLabel ρ hLR).toDomainSeq = h𝒳.chainNewSeq hL :=
  DomainSeq.ext (by rw [chainNewSeq_Ω]; exact (chainNewΩ_eq_rLabel_Ω ρ hρ hLR).symm)

end AreSmallOld

/-- **`Ω''_j ⊂ Ω^n_j`** (Core, `lem:chain-sequences`(i)). -/
theorem chainOldΩ_subset_chainNewΩ (j : ℕ) : ℓ.chainOldΩ P 𝒳 j ⊆ ℓ.chainNewΩ P 𝒳 j := by
  unfold chainNewΩ
  split_ifs with hj
  · exact subset_union_left
  · rw [chainOldΩ_of_gt (by omega)]

/-! ### The cut sequence -/

variable {eMc M₁ : ℕ}

theorem chainCutΩ_of_le {j : ℕ} (hj : j ≤ P.oldOrder n) :
    ℓ.chainCutΩ P 𝒳 eMc M₁ j = ℓ.chainOldΩ P 𝒳 j ∩
      (minimalDomain C.toScales eMc M₁ (ℓ.chainOuterRegion P 𝒳) j ∪
        minimalDomain C.toScales eMc M₁ (ℓ.chainNbhd P 𝒳 2) j) :=
  cutΩ_of_le hj

theorem chainCutΩ_of_gt {j : ℕ} (hj : P.oldOrder n < j) :
    ℓ.chainCutΩ P 𝒳 eMc M₁ j = ℓ.chainOldΩ P 𝒳 j :=
  cutΩ_of_gt hj

/-- **`Ω^c_j ⊂ Ω''_j`** (Core, `lem:chain-sequences`(i)). -/
theorem chainCutΩ_subset_chainOldΩ (j : ℕ) : ℓ.chainCutΩ P 𝒳 eMc M₁ j ⊆ ℓ.chainOldΩ P 𝒳 j :=
  cutΩ_subset j

/-- **The points of `Ω''_i` far from `∂𝒲₂` lie in the cut sequence** (Core,
`lem:chain-sequences`(ii), by the remark after `def:minimal-sequence`): for `i ≤ h` and
`M₁ ≤ M_c ≤ M`, a point of `Ω''_i` at a distance of at least `ρ_h = 2 (27 + L) M_c a_{h-1}` from
`∂𝒲₂`, on either side, lies in `Ω^c_i`. -/
theorem mem_chainCutΩ_of_distGE (hM₁ : M₁ ≤ C.L ^ eMc) (heMc : eMc ≤ C.eM) {j : ℕ}
    (hj : j ≤ P.oldOrder n) {x : Site C.size} (hx : x ∈ ℓ.chainOldΩ P 𝒳 j)
    (hd : DistGE (C.minimalDepthBound eMc (P.oldOrder n)) (ℓ.chainNbhd P 𝒳 2) {x} ∨
      DistGE (C.minimalDepthBound eMc (P.oldOrder n)) (ℓ.chainNbhd P 𝒳 2)ᶜ {x}) :
    x ∈ ℓ.chainCutΩ P 𝒳 eMc M₁ j := by
  refine mem_cutΩ_of_distGE hM₁ (C.le_of_le_k ((P.oldOrder_le n).trans ℓ.ord_le) heMc) hj hx ?_
  rwa [compl_chainOuterRegion]

namespace AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P 𝒳)
include h𝒳

/-- **`Ω''_{h+1}` does not meet `𝒲₃`, and it is at the distance `M R_{h+1} a_{h+1}` from `𝒲₂`**
(Core, the proof of `lem:chain-sequences`; `Z''_{h+1} = W_h^{∼3}`, `eq:reduced-regions`). -/
theorem distGE_chainNbhd_chainOldΩ :
    DistGE (C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1)) (ℓ.chainNbhd P 𝒳 2)
      (ℓ.chainOldΩ P 𝒳 (P.oldOrder n + 1)) := by
  intro x hx y hy
  obtain ⟨X, hX, hxX⟩ := mem_chainNbhd.1 hx
  have hX' := h𝒳 X hX
  have hn := hX'.oldOrder_lt
  have key := distGE_oldNbhd (ℓ := ℓ) (X := X) hn 2 1
  rw [one_mul] at key
  refine key x hxX y (mem_compl.2 fun hy3 ↦ ?_)
  have hy3X := hX'.oldNbhd_subset_unionSites le_rfl hn (by norm_num) hy3
  rw [h𝒳.mem_chainOldΩ_iff hX hy3X, mem_reducedΩ_iff_of_mem_unionSites (Nat.lt_add_one _) hy3X,
    reducedRegion_of_le_baseOrder (Nat.lt_add_one _) hX'.isActive.oldOrder_lt_baseOrder
      (by omega), Nat.add_sub_cancel] at hy
  exact hy hy3

/-- Above `h` the old sequence lies in `𝒴`. -/
theorem chainOldΩ_subset_chainOuterRegion (hL : 28 ≤ C.L) {j : ℕ} (hj : P.oldOrder n < j) :
    ℓ.chainOldΩ P 𝒳 j ⊆ ℓ.chainOuterRegion P 𝒳 := by
  refine ((h𝒳.chainOldSeq hL).Ω_anti hj).trans fun y hy ↦ mem_compl.2 fun hy' ↦ ?_
  have := h𝒳.distGE_chainNbhd_chainOldΩ.disjoint (by
    have : 0 < C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) := by
      unfold CubeSystem.M CubeSystem.R; positivity
    exact this)
  exact disjoint_left.1 this hy' hy

/-- **`Ω''_{h+1}` lies deep in `𝒴`**: at the distance `ρ_h + 27 M_c a_h + 1` from `∂𝒲₂`, for
`M ≥ L² M_c` and `L ≥ 28` (Core, the proof of `lem:chain-sequences`(i)); the hypothesis of the
cut sequences (`DomainSeq.cutSeq`). -/
theorem distGE_compl_chainOuterRegion (hL : 28 ≤ C.L) (heMc : eMc + 2 ≤ C.eM) :
    DistGE (C.minimalDepthBound eMc (P.oldOrder n) + (27 * C.L ^ eMc * C.L ^ P.oldOrder n + 1))
      (ℓ.chainOuterRegion P 𝒳)ᶜ (ℓ.chainOldΩ P 𝒳 (P.oldOrder n + 1)) := by
  rw [compl_chainOuterRegion]
  exact h𝒳.distGE_chainNbhd_chainOldΩ.mono (C.minimalDepthBound_add_le hL heMc _) Subset.rfl
    Subset.rfl

/-- **The cut sequence is a sequence of domains** with the block size `M_c` and the separation
`27` (Core, `lem:chain-sequences`(i)), for `L ≥ 28`, `M ≥ L² M_c` and `M₁ ≤ M_c`: the old
sequence made minimal on the two sides of `∂𝒲₂` up to the order `h` (`DomainSeq.cutSeq`). -/
noncomputable def chainCutSeq (hL : 28 ≤ C.L) (M₁ : ℕ) (hM₁ : M₁ ≤ C.L ^ eMc)
    (heMc : eMc + 2 ≤ C.eM) : DomainSeq C.toScales eMc (by have := C.eM_le_mT; omega) 27 :=
  (h𝒳.chainOldSeq hL).cutSeq M₁ (ℓ.chainOuterRegion P 𝒳) (ℓ.chainNbhd P 𝒳 2) (P.oldOrder n)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos (by omega))) hM₁ (by omega)
    ((P.oldOrder_le n).trans ℓ.ord_le) (h𝒳.distGE_compl_chainOuterRegion hL heMc)

@[simp]
theorem chainCutSeq_Ω (hL : 28 ≤ C.L) (hM₁ : M₁ ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM) :
    (h𝒳.chainCutSeq hL M₁ hM₁ heMc).Ω = ℓ.chainCutΩ P 𝒳 eMc M₁ :=
  rfl

/-- **The outer part of the cut sequence** (Core, `def:chain-sequences`(iii)): the domains
`Ω^c_i ∩ 𝒴`, `i ≥ 1` (`chainOuterSeq_Ω`), which are those of the old sequence made minimal on `𝒴`
alone; a sequence of domains with the block size `M_c` and the separation `27`. -/
noncomputable def chainOuterSeq (hL : 28 ≤ C.L) (M₁ : ℕ) (hM₁ : M₁ ≤ C.L ^ eMc)
    (heMc : eMc + 2 ≤ C.eM) : DomainSeq C.toScales eMc (by have := C.eM_le_mT; omega) 27 :=
  (h𝒳.chainOldSeq hL).cutSeq M₁ (ℓ.chainOuterRegion P 𝒳) ∅ (P.oldOrder n)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos (by omega))) hM₁ (by omega)
    ((P.oldOrder_le n).trans ℓ.ord_le) (h𝒳.distGE_compl_chainOuterRegion hL heMc)

/-- **The domains of the outer part are `Ω^c_i ∩ 𝒴`** (Core, `def:chain-sequences`(iii)): the
part in `𝒴` of the domains made minimal on both sides is that of the domains made minimal on `𝒴`
alone (`cutΩ_inter_left`), which lie in `𝒴`. -/
theorem chainOuterSeq_Ω (hL : 28 ≤ C.L) (hM₁ : M₁ ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM) {i : ℕ}
    (hi : 1 ≤ i) :
    (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).Ω i = ℓ.chainCutΩ P 𝒳 eMc M₁ i ∩ ℓ.chainOuterRegion P 𝒳 := by
  change cutΩ C.toScales eMc M₁ (ℓ.chainOldΩ P 𝒳) (ℓ.chainOuterRegion P 𝒳) ∅ (P.oldOrder n) i = _
  rw [chainCutΩ, cutΩ_inter_left disjoint_chainOuterRegion_chainNbhd hi, inter_eq_left.2
    (cutΩ_empty_subset (fun _ hj ↦ h𝒳.chainOldΩ_subset_chainOuterRegion hL hj) hi)]

/-- **The domains of the outer part lie in those of the new sequence** (Core, the proof of
`prop:chain-identities`(i): "the domains of the second are contained in those of the first by
`lem:chain-sequences`(i)"): `Ω^c_j ∩ 𝒴 ⊂ Ω^c_j ⊂ Ω''_j ⊂ Ω^n_j` for `j ≥ 1`, and both are the torus
for `j = 0`. -/
theorem chainOuterSeq_Ω_subset_chainNewSeq_Ω (hL : 28 ≤ C.L) (hM₁ : M₁ ≤ C.L ^ eMc)
    (heMc : eMc + 2 ≤ C.eM) (j : ℕ) :
    (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).Ω j ⊆ (h𝒳.chainNewSeq hL).Ω j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [DomainSeq.Ω_zero, subset_refl]
  rw [h𝒳.chainOuterSeq_Ω hL hM₁ heMc hj, chainNewSeq_Ω]
  exact inter_subset_left.trans
    ((chainCutΩ_subset_chainOldΩ j).trans (chainOldΩ_subset_chainNewΩ j))

/-- **The inner part of the cut sequence** (Core, `def:chain-sequences`(iii)): the old sequence
localised to `𝒲₂`, of the order `h` (`def:localised-sequence`), whose domains are `Ω^c_i ∩ 𝒲₂`,
`i ≥ 1` (`chainInnerSeq_Ω`); a sequence of domains with the block size `M_c` and the
separation `27`. -/
noncomputable def chainInnerSeq (hL : 28 ≤ C.L) (M₁ : ℕ) (heMc : eMc ≤ C.eM) :
    DomainSeq C.toScales eMc (heMc.trans C.eM_le_mT) 27 :=
  (h𝒳.chainOldSeq hL).localisedSeq eMc M₁ (ℓ.chainNbhd P 𝒳 2) (heMc.trans C.eM_le_mT) heMc
    le_rfl (P.oldOrder n) ((P.oldOrder_le n).trans ℓ.ord_le)

/-- **The domains of the inner part are `Ω^c_i ∩ 𝒲₂`** (Core, `def:chain-sequences`(iii)): the
part in `𝒲₂` of the cut domains is that of the domains made minimal on `𝒲₂` alone
(`cutΩ_inter_right`), and above `h` the old sequence misses `𝒲₂`. -/
theorem chainInnerSeq_Ω (hL : 28 ≤ C.L) (heMc : eMc ≤ C.eM) {i : ℕ} (hi : 1 ≤ i) :
    (h𝒳.chainInnerSeq hL M₁ heMc).Ω i = ℓ.chainCutΩ P 𝒳 eMc M₁ i ∩ ℓ.chainNbhd P 𝒳 2 := by
  simp only [chainInnerSeq, DomainSeq.localisedSeq_Ω, chainOldSeq_Ω]
  rw [chainCutΩ, cutΩ_inter_right disjoint_chainOuterRegion_chainNbhd hi]
  rcases le_or_gt i (P.oldOrder n) with hih | hih
  · rw [minimalΩ_of_le hih, cutΩ_of_le hih, minimalDomain_empty hi, empty_union, inter_assoc,
      inter_eq_left.2 (minimalDomain_subset hi)]
  · rw [minimalΩ_of_lt hih, cutΩ_of_gt hih, inter_empty, eq_comm,
      ← disjoint_iff_inter_eq_empty]
    exact disjoint_left.2 fun x hx ↦
      by simpa [chainOuterRegion] using h𝒳.chainOldΩ_subset_chainOuterRegion hL hih hx

/-- **`𝒲_q` is a union of cubes of every grid of side at most `M`**: its components are unions of
cubes of `𝗋_{h+1}`, whose side is a multiple of `M`. -/
theorem isUnion_chainNbhd {e : ℕ} (he : e ≤ C.eM) (q : ℕ) :
    (C.grid e (he.trans (C.eM_le_mT.trans (Nat.le_add_right _ _)))).IsUnion
      (ℓ.chainNbhd P 𝒳 q) :=
  IsUnion.biUnion fun X hX ↦
    (isUnion_oldNbhd (h𝒳 X hX).oldOrder_lt q).of_dvd (Scales.grid_side_dvd _ _ (by omega))

/-- **The points of `Ω''_i` near `𝒲₁` lie in the cut sequence** (Core, `lem:chain-sequences`(ii)
and the remark after `def:chain-members`, and the proof of `prop:chain-regular`): for `i ≤ h`, a
point of `Ω''_i` within the distance `2 a_h` of `𝒲₁` is at a distance of at least
`M R_{h+1} a_{h+1} - 2 a_h ≥ ρ_h` from the complement of `𝒲₂`. -/
theorem mem_chainCutΩ_of_dinf_le (hL : 28 ≤ C.L) (hM₁ : M₁ ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM)
    {j : ℕ} (hj : j ≤ P.oldOrder n) {x y : Site C.size} (hx : x ∈ ℓ.chainOldΩ P 𝒳 j)
    (hy : y ∈ ℓ.chainNbhd P 𝒳 1) (hxy : Blocks.dinf x y ≤ 2 * C.L ^ P.oldOrder n) :
    x ∈ ℓ.chainCutΩ P 𝒳 eMc M₁ j := by
  refine mem_chainCutΩ_of_distGE hM₁ (by omega) hj hx (Or.inr ?_)
  obtain ⟨X, hX, hyX⟩ := mem_chainNbhd.1 hy
  have key := distGE_oldNbhd (ℓ := ℓ) (X := X) (h𝒳 X hX).oldOrder_lt 1 1
  rw [one_mul] at key
  intro z hz w hw
  rw [mem_singleton.1 hw]
  have hz' : z ∈ (ℓ.oldNbhd X (P.oldOrder n) (1 + 1))ᶜ :=
    mem_compl.2 fun h ↦ mem_compl.1 hz (mem_chainNbhd.2 ⟨X, hX, h⟩)
  have h1 := key y hyX z hz'
  have h2 := Blocks.dinf_triangle z x y
  have h3 := C.minimalDepthBound_add_le hL heMc (P.oldOrder n)
  have h4 : 2 * C.L ^ P.oldOrder n ≤ 27 * C.L ^ eMc * C.L ^ P.oldOrder n :=
    Nat.mul_le_mul_right _ (by have := pow_pos C.L_pos eMc; omega)
  rw [Blocks.dinf_comm y z] at h1
  omega

/-- **The points of `Ω''_i` in `𝒲₁` lie in the cut sequence** (Core, `lem:chain-sequences`(ii),
particular case): `𝒲₁` is at the distance `M R_{h+1} a_{h+1} ≥ ρ_h` from the complement of
`𝒲₂`. -/
theorem mem_chainCutΩ_of_mem_chainNbhd_one (hL : 28 ≤ C.L) (hM₁ : M₁ ≤ C.L ^ eMc)
    (heMc : eMc + 2 ≤ C.eM) {j : ℕ} (hj : j ≤ P.oldOrder n) {x : Site C.size}
    (hx : x ∈ ℓ.chainOldΩ P 𝒳 j) (hx₁ : x ∈ ℓ.chainNbhd P 𝒳 1) :
    x ∈ ℓ.chainCutΩ P 𝒳 eMc M₁ j :=
  h𝒳.mem_chainCutΩ_of_dinf_le hL hM₁ heMc hj hx hx₁ (by simp)

/-- **The points of `Ω''_i` outside `𝒲₃` lie in the cut sequence** (Core,
`lem:chain-sequences`(ii), particular case): the complement of `𝒲₃` is at the distance
`M R_{h+1} a_{h+1} ≥ ρ_h` from `𝒲₂`. -/
theorem mem_chainCutΩ_of_notMem_chainNbhd_three (hL : 28 ≤ C.L) (hM₁ : M₁ ≤ C.L ^ eMc)
    (heMc : eMc + 2 ≤ C.eM) {j : ℕ} (hj : j ≤ P.oldOrder n) {x : Site C.size}
    (hx : x ∈ ℓ.chainOldΩ P 𝒳 j) (hx₃ : x ∉ ℓ.chainNbhd P 𝒳 3) :
    x ∈ ℓ.chainCutΩ P 𝒳 eMc M₁ j := by
  refine mem_chainCutΩ_of_distGE hM₁ (by omega) hj hx (Or.inl ?_)
  intro y hy z hz
  rw [mem_singleton.1 hz]
  obtain ⟨X, hX, hyX⟩ := mem_chainNbhd.1 hy
  have key := distGE_oldNbhd (ℓ := ℓ) (X := X) (h𝒳 X hX).oldOrder_lt 2 1
  rw [one_mul] at key
  exact ((Nat.le_add_right _ _).trans (C.minimalDepthBound_add_le hL heMc _)).trans
    (key y hyX x (mem_compl.2 fun hx' ↦ hx₃ (mem_chainNbhd.2 ⟨X, hX, hx'⟩)))

/-- **The cut sequence and the old one agree near `𝒲₁` and outside `𝒲₃`** (Core,
`lem:chain-sequences`(ii) and the remark after `def:chain-members`): at a point within the
distance `2 a_h` of `𝒲₁`, or outside `𝒲₃`, `Ω^c_j` and `Ω''_j` agree for every `j`. -/
theorem mem_chainCutΩ_iff (hL : 28 ≤ C.L) (hM₁ : M₁ ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM)
    {x : Site C.size}
    (hx : (∃ y ∈ ℓ.chainNbhd P 𝒳 1, Blocks.dinf x y ≤ 2 * C.L ^ P.oldOrder n) ∨
      x ∉ ℓ.chainNbhd P 𝒳 3) (j : ℕ) :
    x ∈ ℓ.chainCutΩ P 𝒳 eMc M₁ j ↔ x ∈ ℓ.chainOldΩ P 𝒳 j := by
  refine ⟨fun h ↦ chainCutΩ_subset_chainOldΩ j h, fun h ↦ ?_⟩
  rcases le_or_gt j (P.oldOrder n) with hj | hj
  · rcases hx with ⟨y, hy, hxy⟩ | hx
    · exact h𝒳.mem_chainCutΩ_of_dinf_le hL hM₁ heMc hj h hy hxy
    · exact h𝒳.mem_chainCutΩ_of_notMem_chainNbhd_three hL hM₁ heMc hj h hx
  · rwa [chainCutΩ_of_gt hj]

/-- **No point of `Ω^c_1` lies within `M_c a_1` of `∂𝒲₂`** (Core, `lem:chain-sequences`(ii), the
last statement): a point of `Ω^c_1` is at the distance `M_c a_1` from `𝒲₂` or from its
complement, because it lies in `Ω_1(𝒴)` or in `Ω_1(𝒲₂)`. -/
theorem distGE_of_mem_chainCutΩ_one (hM₁ : 0 < M₁) (heMc : eMc + 1 ≤ C.eM) {x : Site C.size}
    (hx : x ∈ ℓ.chainCutΩ P 𝒳 eMc M₁ 1) :
    DistGE (C.L ^ (eMc + 1)) (ℓ.chainNbhd P 𝒳 2) {x} ∨
      DistGE (C.L ^ (eMc + 1)) (ℓ.chainNbhd P 𝒳 2)ᶜ {x} := by
  rcases 𝒳.eq_empty_or_nonempty with rfl | ⟨X, hX⟩
  · exact Or.inl fun y hy ↦ by simp [chainNbhd] at hy
  have hg : eMc + 1 ≤ C.mT + C.k := by have := C.eM_le_mT; omega
  have hU := h𝒳.isUnion_chainNbhd (e := eMc + 1) heMc 2
  rw [chainCutΩ_of_le (h𝒳 X hX).isActive.one_le_oldOrder, mem_inter, mem_union,
    minimalDomain_one hg, minimalDomain_one hg] at hx
  rcases hx.2 with hx | hx
  · have := CubeGrid.distGE_side_deep (hU.compl (g := C.grid (eMc + 1) hg)) hM₁
    rw [compl_compl] at this
    exact Or.inl (this.mono le_rfl Subset.rfl (singleton_subset_iff.2 hx))
  · exact Or.inr ((CubeGrid.distGE_side_deep hU hM₁).mono le_rfl Subset.rfl
      (singleton_subset_iff.2 hx))

/-- **The sites next to `∂𝒲₂` are in the layer `0` of the cut sequence** (Core,
`lem:chain-sequences`(iii), the last statement): a site within `M_c a_1` of a site on the other
side of `∂𝒲₂` is not in `Ω^c_1`. This holds for the ends of a bond of `T^{(0)}` which is a bond of
neither `𝒴` nor `𝒲₂` (`mem_layerBonds_zero_chainCutSeq`), and for the corners of a plaquette which
is a plaquette of neither. -/
theorem notMem_chainCutΩ_one_of_dinf_le (hM₁ : 0 < M₁) (heMc : eMc + 1 ≤ C.eM)
    {x y : Site C.size} (hxy : x ∈ ℓ.chainNbhd P 𝒳 2 ↔ y ∉ ℓ.chainNbhd P 𝒳 2)
    (hd : Blocks.dinf x y ≤ C.L ^ (eMc + 1)) : x ∉ ℓ.chainCutΩ P 𝒳 eMc M₁ 1 := by
  intro hx
  have hpos : 0 < C.L ^ (eMc + 1) := pow_pos C.L_pos _
  by_cases hx₂ : x ∈ ℓ.chainNbhd P 𝒳 2
  · rcases h𝒳.distGE_of_mem_chainCutΩ_one hM₁ heMc hx with h | h
    · exact disjoint_left.1 (h.disjoint hpos) hx₂ (mem_singleton_self x)
    · have := h y (mem_compl.2 (hxy.1 hx₂)) x (mem_singleton_self x)
      rw [Blocks.dinf_comm] at this
      omega
  · rcases h𝒳.distGE_of_mem_chainCutΩ_one hM₁ heMc hx with h | h
    · have := h y (not_not.1 (mt hxy.2 hx₂)) x (mem_singleton_self x)
      rw [Blocks.dinf_comm] at this
      omega
    · exact disjoint_left.1 (h.disjoint hpos) (mem_compl.2 hx₂) (mem_singleton_self x)

/-- **The bonds of `T^{(0)}` across `∂𝒲₂` are bonds of the layer `0` of the cut sequence** (Core,
`lem:chain-sequences`(iii)): a bond of `T^{(0)}` with one end in `𝒲₂` and the other outside, a bond
of neither `𝒴` nor `𝒲₂`, has no end in `Ω^c_1`. -/
theorem mem_layerBonds_zero_chainCutSeq (hL : 28 ≤ C.L) (hM₁ : M₁ ≤ C.L ^ eMc)
    (heMc : eMc + 2 ≤ C.eM) (hM₁pos : 0 < M₁) {b : Fin 4 × Site (C.cellNum 0)}
    (hb : (C.cells 0 (Nat.zero_le _)).centre b.2 ∈ ℓ.chainNbhd P 𝒳 2 ↔
      (C.cells 0 (Nat.zero_le _)).centre (b.2 + unit _ b.1) ∉ ℓ.chainNbhd P 𝒳 2) :
    b ∈ (h𝒳.chainCutSeq hL M₁ hM₁ heMc).layerBonds 0 (Nat.zero_le _) := by
  have hd := (C.cells 0 (Nat.zero_le _)).dinf_centre_add_unit_le b.2 b.1
  have h1 : (C.cells 0 (Nat.zero_le _)).side ≤ C.L ^ (eMc + 1) := by
    rw [Scales.cells_side, pow_zero]
    exact Nat.one_le_pow _ _ C.L_pos
  rw [DomainSeq.mem_layerBonds_zero]
  refine ⟨h𝒳.notMem_chainCutΩ_one_of_dinf_le hM₁pos (by omega) hb (hd.trans h1),
    h𝒳.notMem_chainCutΩ_one_of_dinf_le hM₁pos (by omega)
      ⟨fun hy hx ↦ hb.1 hx hy, fun hx ↦ by_contra fun hy ↦ hx (hb.2 hy)⟩
      (by rw [Blocks.dinf_comm]; exact hd.trans h1)⟩

variable {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ}

/-- **`𝒴` is a support of the outer part** (Core, `lem:chain-sequences`(iii)), for `M₁ ≥ 1`,
`M_1 ≤ M` and `R₂ M₁ ≤ M_c`: `𝒴` is a union of cubes of `π^{M₁}_0`, and the first domain of the
outer part lies in `Ω_1(𝒴)`, at the distance `M_c a_1` from `𝒲₂`.  The Core assumes
`M_c ≥ L (R₂ + 1) M₁` (`eq:layer-condition`), which gives `R₂ M₁ ≤ M_c`. -/
def chainOuterSupport (hL : 28 ≤ C.L) (hM₁ : M₁ ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM)
    (hM₁pos : 0 < M₁) (he₁ : eM₁ ≤ C.eM) (hR₂ : R₂ * C.L ^ eM₁ ≤ C.L ^ eMc) :
    (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).Support eM₁ heM₁ R₂ where
  sites := ℓ.chainOuterRegion P 𝒳
  isUnion := (h𝒳.isUnion_chainNbhd he₁ 2).compl
  mem_of_dinf_le x y hy hxy := by
    rw [h𝒳.chainOuterSeq_Ω hL hM₁ heMc le_rfl, mem_inter] at hy
    by_contra hx
    rw [← mem_compl, compl_chainOuterRegion] at hx
    rcases h𝒳.distGE_of_mem_chainCutΩ_one hM₁pos (by omega) hy.1 with h | h
    · have := h x hx y (mem_singleton_self y)
      have h2 : R₂ * C.L ^ eM₁ * C.L ≤ C.L ^ (eMc + 1) := by
        rw [pow_succ]; exact Nat.mul_le_mul_right _ hR₂
      have := pow_pos C.L_pos (eMc + 1)
      omega
    · exact disjoint_left.1 (h.disjoint (pow_pos C.L_pos _)) hy.2 (mem_singleton_self y)

@[simp]
theorem chainOuterSupport_sites (hL : 28 ≤ C.L) (hM₁ : M₁ ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM)
    (hM₁pos : 0 < M₁) (he₁ : eM₁ ≤ C.eM) (hR₂ : R₂ * C.L ^ eM₁ ≤ C.L ^ eMc) :
    (h𝒳.chainOuterSupport hL hM₁ heMc hM₁pos he₁ hR₂ (heM₁ := heM₁)).sites =
      ℓ.chainOuterRegion P 𝒳 :=
  rfl

/-- **`𝒲₂` is a support of the inner part** (Core, `lem:chain-sequences`(iii)), under the
conditions of `chainOuterSupport`: the inner part is the old sequence localised to `𝒲₂`
(`DomainSeq.localisedSeqSupport`). -/
noncomputable def chainInnerSupport (hL : 28 ≤ C.L) (heMc : eMc + 1 ≤ C.eM) (hM₁pos : 0 < M₁)
    (he₁ : eM₁ ≤ C.eM) (hR₂ : R₂ * C.L ^ eM₁ ≤ C.L ^ eMc) :
    (h𝒳.chainInnerSeq hL M₁ (eMc := eMc) (by omega)).Support eM₁ heM₁ R₂ :=
  DomainSeq.localisedSeqSupport (h𝒳.isUnion_chainNbhd he₁ 2)
    (hg := by have := C.eM_le_mT; omega) (fun _ ↦ h𝒳.isUnion_chainNbhd heMc 2) hM₁pos hR₂

@[simp]
theorem chainInnerSupport_sites (hL : 28 ≤ C.L) (heMc : eMc + 1 ≤ C.eM) (hM₁pos : 0 < M₁)
    (he₁ : eM₁ ≤ C.eM) (hR₂ : R₂ * C.L ^ eM₁ ≤ C.L ^ eMc) :
    (h𝒳.chainInnerSupport hL heMc hM₁pos he₁ hR₂ (M₁ := M₁) (heM₁ := heM₁)).sites =
      ℓ.chainNbhd P 𝒳 2 :=
  rfl

end AreSmallOld

end Label

end WilsonLoop

end CoreLean
