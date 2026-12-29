module

public import CoreLean.WilsonLoop.Core.CutSequence
public import CoreLean.WilsonLoop.Core.LocalisedSequence
public import CoreLean.WilsonLoop.Core.OuterLayerBonds
public import CoreLean.WilsonLoop.Core.SiteGraph

/-!
# The sequence of `lem:join-plaquettes`: a sequence cut to a set, with the minimal sequence frozen

In the proof of `lem:join-plaquettes` the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) compares
the backgrounds of two sequences which agree on a set `𝖸`, through a third sequence which lives in
`𝖸`: with the domains `Ω_i(𝖸)`, `i ≤ i₀`, of the minimal sequence of `𝖸` of the order `i₀`,

`Ω^𝖸_i := Ω_i ∩ Ω_{min{i, i₀}}(𝖸)`.

Below `i₀` it is the sequence localised to `𝖸` (`def:localised-sequence`); above `i₀` the minimal
sequence is frozen at `Ω_{i₀}(𝖸)`, and `Ω^𝖸_i = Ω_i ∩ 𝖸`.  It is a sequence of domains with the
block size `M_c` and the separation `27` when the points of `𝖸` near its complement, the collar
`𝖪`, lie outside `Ω_{i₀+1}`.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.CollarIn`: the Core's hypothesis on the collar of `𝖸`.
* `CoreLean.WilsonLoop.DomainSeq.joinSeq`: the sequence `Ω^𝖸_i = Ω_i ∩ Ω_{min{i, i₀}}(𝖸)`, with the
  block size `M_c = L^{eMc}` and the separation `27`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.joinSeq_Ω_of_le`, `joinSeq_Ω_of_lt`: `Ω^𝖸_i = Ω_i ∩ Ω_i(𝖸)` for
  `i ≤ i₀`, and `Ω^𝖸_i = Ω_i ∩ 𝖸` for `i > i₀`.
* `CoreLean.WilsonLoop.DomainSeq.joinSeq_Ω_subset_of_inter_eq`: the domains lie in those of every
  sequence which agrees with the given one on `𝖸`.
* `CoreLean.WilsonLoop.DomainSeq.joinSeq_Ω_eq_localisedSeq_Ω`: up to `i₀` the sequence is the
  sequence localised to `𝖸` of the order `i₀`.
* `CoreLean.WilsonLoop.DomainSeq.mem_joinSeq_Ω_iff_of_mem_minimalDomain`: at the points of
  `Ω_{i₀}(𝖸)` the domains are those of the given sequence.
* `CoreLean.WilsonLoop.DomainSeq.mem_joinSeq_Ω_iff_of_distGE`: at the points of `𝖸` deep enough in
  `𝖸` (outside the collar), the domains, hence the layers, are those of the given sequence.
* `CoreLean.WilsonLoop.DomainSeq.cutSeq_empty_eq_joinSeq`: the sequence is the cut sequence
  made minimal on `𝖸` alone (`DomainSeq.cutSeq`), under the hypothesis of the latter
  (`CoreLean.WilsonLoop.DomainSeq.joinCollar_of_distGE`).
* `CoreLean.WilsonLoop.DomainSeq.joinCollar_of_forall_notMem`,
  `CoreLean.WilsonLoop.DomainSeq.joinCollar_of_collarIn`: the hypothesis on the collar
  follows from that of the Core (`CoreLean.WilsonLoop.DomainSeq.CollarIn`).

## Implementation notes

* The Core's hypothesis on the collar is that the points of `𝖸` within the distance `D a_{i₀}` of
  `𝖸ᶜ`, `D ≥ 31 M_c + 2`, lie in `Ω_{i₀} \ Ω_{i₀+1}`.  The sequence needs only half of it, and a
  smaller collar: that the points of `𝖸 ∩ Ω_{i₀+1}` lie at a distance greater than
  `t_{i₀} + 27 M_c a_{i₀}` from `𝖸ᶜ`, with the depth `t_{i₀}` of `Ω_{i₀}(𝖸)` (`minimalDepth`;
  for `M₁ ≤ M_c` and `L ≥ 11`, `t_{i₀} ≤ 4 M_c a_{i₀}` by
  `CoreLean.WilsonLoop.minimalDepth_le_four_mul`).  It does not need `𝖸` to be a union of cubes.
  For a block of operations `i₀ = n` and `Ω_{n+1} = ∅`, so `JoinCollar` holds automatically.
  The comparison still uses `CollarIn` to locate the ends of the exceptional bonds.
* The separation above `i₀` and the union property rest on a discrete intermediate value theorem
  (`CoreLean.WilsonLoop.exists_boundary_pair_dinf_le`,
  `CoreLean.WilsonLoop.CubeGrid.IsUnion.inter_of_distGE`): a path from a point of `𝖸` to a point
  outside passes next to `𝖸ᶜ`, through the collar, which `Ω_i` avoids.
* The given sequence has the block size `M = L^e ≥ M_c` and a separation `R` with
  `27 M_c ≤ R M` (the Core: `M ≥ M_c` and `R ≥ 27`).

## References

* Core, `lem:join-plaquettes` and its proof ("The sequence"); `def:minimal-sequence` and the remark
  after it; `def:localised-sequence`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}

section Join

variable (D : DomainSeq S e he R)

/-- The collar hypothesis of `lem:join-plaquettes`: the points of `𝖸` in `Ω_{i₀+1}` lie at a
distance greater than `t_{i₀} + 27 M_c a_{i₀}` from `𝖸ᶜ`, where `t_{i₀}` is the depth of
`Ω_{i₀}(𝖸)` (`minimalDepth`). -/
abbrev JoinCollar (eMc M₁ : ℕ) (Y : Finset (Site S.size)) (i₀ : ℕ) : Prop :=
  DistGE (minimalDepth S eMc M₁ i₀ + 27 * S.L ^ eMc * S.L ^ i₀ + 1) Yᶜ (Y ∩ D.Ω (i₀ + 1))

/-- **The collar condition of `lem:join-plaquettes`**: the sites of `𝖸` within the distance `d`
of `𝖸ᶜ` lie in the layer `Ω_{i₀} \ Ω_{i₀+1}`: the Core's hypothesis on the collar `𝖪` of `𝖸`,
stated on sites rather than points (see `joinCollar_of_collarIn` for the translation). -/
def CollarIn (Y : Finset (Site S.size)) (i₀ d : ℕ) : Prop :=
  ∀ x ∈ Y, x ∈ siteNbhd Yᶜ d → x ∈ D.Ω i₀ \ D.Ω (i₀ + 1)

variable {D} {eMc M₁ : ℕ} {Y : Finset (Site S.size)} {i₀ : ℕ}

/-- The collar condition for a width implies it for every smaller width. -/
theorem CollarIn.mono {d d' : ℕ} (h : D.CollarIn Y i₀ d) (hd : d' ≤ d) : D.CollarIn Y i₀ d' :=
  fun x hx hx' ↦ h x hx (siteNbhd_mono Subset.rfl hd hx')

/-- **The collar hypothesis from that of the Core** (`lem:join-plaquettes`: "the set `𝖪` of the
points of `𝖸` at an `ℓ^∞`-distance of at most `D a_{i₀}` from the complement of `𝖸` lies in
`Ω_{i₀} \ Ω_{i₀+1}`"), of which it uses only `𝖪 ∩ Ω_{i₀+1} = ∅`, for a width
`d ≥ t_{i₀} + 27 M_c a_{i₀} + 1` in the units `a₀` (for `M₁ ≤ M_c` and `L ≥ 11`,
`d ≥ 31 M_c a_{i₀} + 1` suffices, `joinCollar_of_collarIn`). -/
theorem joinCollar_of_forall_notMem {d : ℕ}
    (hd : minimalDepth S eMc M₁ i₀ + 27 * S.L ^ eMc * S.L ^ i₀ + 1 ≤ d)
    (h : ∀ x ∈ Y, x ∈ siteNbhd Yᶜ d → x ∉ D.Ω (i₀ + 1)) : D.JoinCollar eMc M₁ Y i₀ := by
  intro u hu x hx
  obtain ⟨hxY, hxΩ⟩ := mem_inter.1 hx
  by_contra hlt
  exact h x hxY (mem_siteNbhd.2 ⟨u, hu, by rw [dinf_comm]; omega⟩) hxΩ

/-- **The collar hypothesis from that of the Core** (`lem:join-plaquettes`): for `M₁ ≤ M_c` and
`L ≥ 11`, if the sites of `𝖸` within `D_c a_{i₀} + 1` of `𝖸ᶜ`, `D_c ≥ 31 M_c`, lie in
`Ω_{i₀} \ Ω_{i₀+1}` (`CollarIn`), then `JoinCollar` holds: `t_{i₀} + 27 M_c a_{i₀} ≤ 31 M_c a_{i₀}`
(`minimalDepth_le_four_mul`).  The hypothesis is on the sites whose cells lie within `D_c a_{i₀}`
of `𝖸ᶜ`; the Core's, on the points within `D a_{i₀}`, implies it for `D_c = ⌊D⌋ - 1`, so
`D ≥ 31 M_c + 1` suffices, where the Core asks `D ≥ 31 M_c + 2`. -/
theorem joinCollar_of_collarIn (hL : 11 ≤ S.L) (hM₁ : M₁ ≤ S.L ^ eMc) {Dc : ℕ}
    (hDc : 31 * S.L ^ eMc ≤ Dc) (h : D.CollarIn Y i₀ (Dc * S.L ^ i₀ + 1)) :
    D.JoinCollar eMc M₁ Y i₀ := by
  refine joinCollar_of_forall_notMem (d := Dc * S.L ^ i₀ + 1) ?_ fun x hx h' ↦
    (mem_sdiff.1 (h x hx h')).2
  have := minimalDepth_le_four_mul hL hM₁ i₀
  have := Nat.mul_le_mul_right (S.L ^ i₀) hDc
  nlinarith

/-- **The collar hypothesis from that of the cut sequence** (`DomainSeq.cutSeq`): if `Ω_{i₀+1}`
lies at the distance `ρ_{i₀} + 27 M_c a_{i₀} + 1` from `𝖸ᶜ`, `M₁ ≤ M_c`, then `JoinCollar` holds,
the depth `t_{i₀}` being at most `ρ_{i₀}` (`minimalDepth_le_two_mul`). -/
theorem joinCollar_of_distGE (hM₁ : M₁ ≤ S.L ^ eMc)
    (h : DistGE (S.minimalDepthBound eMc i₀ + (27 * S.L ^ eMc * S.L ^ i₀ + 1)) Yᶜ
      (D.Ω (i₀ + 1))) :
    D.JoinCollar eMc M₁ Y i₀ := by
  refine h.mono ?_ Subset.rfl inter_subset_right
  have := minimalDepth_le_two_mul (S := S) (eMc := eMc) hM₁ i₀
  unfold Scales.minimalDepthBound
  omega

/-- The points of `𝖸 ∩ Ω_{i₀+1}` lie in `Ω_{i₀}(𝖸)`: they are deeper in `𝖸` than its depth. -/
theorem JoinCollar.mem_minimalDomain (hK : D.JoinCollar eMc M₁ Y i₀) (heMc : eMc ≤ S.mT)
    {x : Site S.size} (hxY : x ∈ Y) (hx : x ∈ D.Ω (i₀ + 1)) :
    x ∈ minimalDomain S eMc M₁ Y i₀ := by
  have hk : i₀ + 1 ≤ S.k := by
    by_contra h
    rw [D.Ω_eq_empty _ (by omega)] at hx
    exact notMem_empty x hx
  exact mem_minimalDomain_of_distGE (by omega)
    (hK.mono (by omega) Subset.rfl (singleton_subset_iff.2 (mem_inter.2 ⟨hxY, hx⟩)))

/-- The points of `𝖸 ∩ Ω_{i₀+1}` are not next to `𝖸ᶜ`. -/
theorem JoinCollar.distGE_one (hK : D.JoinCollar eMc M₁ Y i₀) {j : ℕ} (hj : i₀ < j) :
    DistGE 1 Yᶜ (Y ∩ D.Ω j) :=
  hK.mono (by omega) Subset.rfl (inter_subset_inter_left (D.Ω_anti hj))

/-- Above `i₀` the frozen domain `Ω_{i₀}(𝖸)` cuts `Ω_j` as `𝖸` does. -/
theorem JoinCollar.Ω_inter_minimalDomain (hK : D.JoinCollar eMc M₁ Y i₀) (heMc : eMc ≤ S.mT)
    (hi₀ : 1 ≤ i₀) {j : ℕ} (hj : i₀ < j) :
    D.Ω j ∩ minimalDomain S eMc M₁ Y i₀ = D.Ω j ∩ Y :=
  Subset.antisymm (inter_subset_inter_left (minimalDomain_subset hi₀)) fun _ hx ↦
    mem_inter.2 ⟨(mem_inter.1 hx).1, hK.mem_minimalDomain heMc (mem_inter.1 hx).2
      (D.Ω_anti hj (mem_inter.1 hx).1)⟩

/-- The separation of the sequence `Ω^𝖸` at `j` (`eq:separation` with the block size `M_c` and
the separation `27`; the Core, the proof of `lem:join-plaquettes`, "The sequence"). -/
theorem JoinCollar.distGE_sep (hK : D.JoinCollar eMc M₁ Y i₀) (heMc : eMc ≤ S.mT)
    (hR : 27 * S.L ^ eMc ≤ R * S.L ^ e) (hi₀ : 1 ≤ i₀) {j : ℕ} (hj : 1 ≤ j) (hjk : j < S.k) :
    DistGE (27 * S.L ^ eMc * S.L ^ j + 1)
      (D.Ω j ∩ minimalDomain S eMc M₁ Y (min j i₀))ᶜ
      (D.Ω (j + 1) ∩ minimalDomain S eMc M₁ Y (min (j + 1) i₀)) := by
  intro w hw x hx
  have hD := D.sep j hj hjk
  have hRL : 27 * S.L ^ eMc * S.L ^ j ≤ R * S.L ^ e * S.L ^ j := Nat.mul_le_mul_right _ hR
  by_cases hwD : w ∈ D.Ω j
  swap
  · have := hD w (mem_compl.2 hwD) x (mem_inter.1 hx).1
    omega
  have hwm : w ∉ minimalDomain S eMc M₁ Y (min j i₀) := fun h ↦
    mem_compl.1 hw (mem_inter.2 ⟨hwD, h⟩)
  rcases lt_trichotomy j i₀ with hji | rfl | hji
  · -- below `i₀`: the separation of the minimal sequence
    rw [min_eq_left hji.le] at hwm
    rw [min_eq_left (by omega : j + 1 ≤ i₀)] at hx
    exact distGE_minimalDomain_succ j w (mem_compl.2 hwm) x (mem_inter.1 hx).2
  · -- at `i₀`: `w` is within the depth `t_{i₀}` of `𝖸ᶜ`, `x` farther than `t_{i₀} + 27 M_c a_{i₀}`
    rw [min_self] at hwm
    rw [min_eq_right (Nat.le_succ j)] at hx
    have hxY := minimalDomain_subset hi₀ (mem_inter.1 hx).2
    obtain ⟨u, hu, huw⟩ := exists_dinf_le_of_notMem_minimalDomain (by omega) hwm
    have hux := hK u hu x (mem_inter.2 ⟨hxY, (mem_inter.1 hx).1⟩)
    have := dinf_triangle u w x
    omega
  · -- above `i₀`: a path from `x ∈ 𝖸` to `w ∉ 𝖸` passes through the collar, outside `Ω_j`
    rw [min_eq_right hji.le] at hwm
    rw [min_eq_right (by omega : i₀ ≤ j + 1)] at hx
    have hxY := minimalDomain_subset hi₀ (mem_inter.1 hx).2
    have hwY : w ∉ Y := fun h ↦ hwm (hK.mem_minimalDomain heMc h (D.Ω_anti hji hwD))
    obtain ⟨z, z', hzY, hz'Y, hzz', hzx, -⟩ := exists_boundary_pair_dinf_le Y hxY hwY
    have hzD : z ∉ D.Ω j := fun h ↦ by
      have := hK.distGE_one hji z' (mem_compl.2 hz'Y) z (mem_inter.2 ⟨hzY, h⟩)
      rw [dinf_comm] at this
      omega
    have := hD z (mem_compl.2 hzD) x (mem_inter.1 hx).1
    omega

/-- The domain `Ω^𝖸_j` is a union of cubes of `π^{M_c}_j` (the Core, the proof of
`lem:join-plaquettes`: for `i > i₀` "a cube of `Ω_i` lies in `𝖸 \ 𝖪` or does not meet `𝖸`"). -/
theorem JoinCollar.isUnion (hK : D.JoinCollar eMc M₁ Y i₀) (heMc : eMc ≤ S.mT)
    (heMc_le : eMc ≤ e) (hi₀ : 1 ≤ i₀) {j : ℕ} (hj : j ≤ S.k) :
    (S.grid (eMc + j) (by omega)).IsUnion (D.Ω j ∩ minimalDomain S eMc M₁ Y (min j i₀)) := by
  have hΩ := (D.isUnion j hj).of_dvd
    (Scales.grid_side_dvd (by omega : eMc + j ≤ S.mT + S.k) (by omega) (by omega))
  rcases le_or_gt j i₀ with h | h
  · rw [min_eq_left h]
    exact hΩ.inter (isUnion_minimalDomain _)
  · rw [min_eq_right h.le, hK.Ω_inter_minimalDomain heMc hi₀ h]
    exact hΩ.inter_of_distGE (hK.distGE_one h)

variable (D eMc M₁ Y i₀)

/-- **The sequence of `lem:join-plaquettes`** (Core, the proof of `lem:join-plaquettes`, "The
sequence"): `Ω^𝖸_i = Ω_i ∩ Ω_{min{i, i₀}}(𝖸)`, with the domains `Ω_i(𝖸)` of the minimal sequence
of `𝖸` (`minimalDomain`, with the block size `M_c = L^{eMc}` and the distance `M₁` of `Ω₁(𝖸)` from
`𝖸ᶜ`).  It is a sequence of domains with the block size `M_c` and the separation `27` for a
sequence with the block size `M = L^e ≥ M_c` and `27 M_c ≤ R M`, when `1 ≤ i₀` and the points of
`𝖸 ∩ Ω_{i₀+1}` lie far from `𝖸ᶜ` (`JoinCollar`).

`JoinCollar` is weaker than the hypothesis of the Core, that the collar `𝖪` (the points of `𝖸`
within `D a_{i₀}` of `𝖸ᶜ`, `D ≥ 31 M_c + 2`) lies in `Ω_{i₀} \ Ω_{i₀+1}`: the sequence uses only
`𝖪 ∩ Ω_{i₀+1} = ∅`, and for a collar of the width `t_{i₀} + 27 M_c a_{i₀}`, at most
`31 M_c a_{i₀}` for `M₁ ≤ M_c` and `L ≥ 11`.
`joinCollar_of_forall_notMem` and `joinCollar_of_collarIn` derive it from the Core's form for
general `i₀`. At the top layer `𝖸 ∩ Ω_{i₀+1}` is empty. -/
def joinSeq (heMc : eMc ≤ S.mT) (heMc_le : eMc ≤ e) (hR : 27 * S.L ^ eMc ≤ R * S.L ^ e)
    (hi₀ : 1 ≤ i₀) (hK : D.JoinCollar eMc M₁ Y i₀) : DomainSeq S eMc heMc 27 where
  Ω i := D.Ω i ∩ minimalDomain S eMc M₁ Y (min i i₀)
  Ω_zero := by simp [D.Ω_zero]
  Ω_succ_subset j :=
    inter_subset_inter (D.Ω_succ_subset j) (minimalDomain_anti (min_le_min_right _ (by omega)))
  Ω_eq_empty j hj := by rw [D.Ω_eq_empty j hj, empty_inter]
  isUnion _ hj := hK.isUnion heMc heMc_le hi₀ hj
  sep _ hj hjk := hK.distGE_sep heMc hR hi₀ hj hjk

variable {D eMc M₁ Y i₀} {heMc : eMc ≤ S.mT} {heMc_le : eMc ≤ e}
  {hR : 27 * S.L ^ eMc ≤ R * S.L ^ e} {hi₀ : 1 ≤ i₀} {hK : D.JoinCollar eMc M₁ Y i₀}

@[simp]
theorem joinSeq_Ω (i : ℕ) :
    (D.joinSeq eMc M₁ Y i₀ heMc heMc_le hR hi₀ hK).Ω i =
      D.Ω i ∩ minimalDomain S eMc M₁ Y (min i i₀) :=
  rfl

/-- Up to `i₀`, `Ω^𝖸_i = Ω_i ∩ Ω_i(𝖸)`. -/
theorem joinSeq_Ω_of_le {i : ℕ} (hi : i ≤ i₀) :
    (D.joinSeq eMc M₁ Y i₀ heMc heMc_le hR hi₀ hK).Ω i = D.Ω i ∩ minimalDomain S eMc M₁ Y i := by
  rw [joinSeq_Ω, min_eq_left hi]

/-- Above `i₀`, `Ω^𝖸_i = Ω_i ∩ 𝖸` (the Core, the proof of `lem:join-plaquettes`). -/
theorem joinSeq_Ω_of_lt {i : ℕ} (hi : i₀ < i) :
    (D.joinSeq eMc M₁ Y i₀ heMc heMc_le hR hi₀ hK).Ω i = D.Ω i ∩ Y := by
  rw [joinSeq_Ω, min_eq_right hi.le, hK.Ω_inter_minimalDomain heMc hi₀ hi]

/-- The domains of `Ω^𝖸` lie in those of the given sequence. -/
theorem joinSeq_Ω_subset (i : ℕ) :
    (D.joinSeq eMc M₁ Y i₀ heMc heMc_le hR hi₀ hK).Ω i ⊆ D.Ω i :=
  inter_subset_left

/-- The domains `Ω^𝖸_i`, `i ≥ 1`, lie in `𝖸`. -/
theorem joinSeq_Ω_subset_of_one_le {i : ℕ} (hi : 1 ≤ i) :
    (D.joinSeq eMc M₁ Y i₀ heMc heMc_le hR hi₀ hK).Ω i ⊆ Y :=
  inter_subset_right.trans (minimalDomain_subset (le_min hi hi₀))

/-- **The domains of `Ω^𝖸` lie in those of every sequence which agrees with the given one on `𝖸`**
(the Core, the proof of `lem:join-plaquettes`: "its domains lie in `𝖸`, where the two given
sequences agree, and are contained in the domains of both"). -/
theorem joinSeq_Ω_subset_of_inter_eq {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ}
    {D' : DomainSeq S e' he' R'} {i : ℕ} (hΩ : D'.Ω i ∩ Y = D.Ω i ∩ Y) :
    (D.joinSeq eMc M₁ Y i₀ heMc heMc_le hR hi₀ hK).Ω i ⊆ D'.Ω i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [D'.Ω_zero]
    exact subset_univ _
  · intro x hx
    have : x ∈ D.Ω i ∩ Y := mem_inter.2 ⟨joinSeq_Ω_subset i hx, joinSeq_Ω_subset_of_one_le hi hx⟩
    exact (mem_inter.1 (hΩ ▸ this)).1

/-- The first domain of `Ω^𝖸` lies in that `Ω₁(𝖸)` of the minimal sequence of `𝖸` of the order
`i₀`. -/
theorem joinSeq_Ω_one_subset_minimalSeq (hi₀k : i₀ ≤ S.k) :
    (D.joinSeq eMc M₁ Y i₀ heMc heMc_le hR hi₀ hK).Ω 1 ⊆
      (minimalSeq S eMc M₁ Y heMc i₀ hi₀k).Ω 1 := by
  rw [joinSeq_Ω_of_le hi₀, minimalSeq_Ω_of_le hi₀]
  exact inter_subset_right

/-- Up to `i₀`, the sequence `Ω^𝖸` is the sequence localised to `𝖸` of the order `i₀`
(`def:localised-sequence`; the Core: "for `i < i₀` it is that of the two sequences which are
intersected, as for the localised sequences"). -/
theorem joinSeq_Ω_eq_localisedSeq_Ω (hR' : 27 ≤ R) (hi₀k : i₀ ≤ S.k) {i : ℕ} (hi : i ≤ i₀) :
    (D.joinSeq eMc M₁ Y i₀ heMc heMc_le hR hi₀ hK).Ω i =
      (D.localisedSeq eMc M₁ Y heMc heMc_le hR' i₀ hi₀k).Ω i := by
  rw [joinSeq_Ω_of_le hi, localisedSeq_Ω_of_le hi]

/-- **At the points of `Ω_{i₀}(𝖸)` the domains of `Ω^𝖸` are those of the given sequence**: these
points lie in every `Ω_i(𝖸)`, `i ≤ i₀`. -/
theorem mem_joinSeq_Ω_iff_of_mem_minimalDomain {x : Site S.size}
    (hx : x ∈ minimalDomain S eMc M₁ Y i₀) (i : ℕ) :
    x ∈ (D.joinSeq eMc M₁ Y i₀ heMc heMc_le hR hi₀ hK).Ω i ↔ x ∈ D.Ω i := by
  rw [joinSeq_Ω, mem_inter, and_iff_left_iff_imp]
  exact fun _ ↦ minimalDomain_anti (min_le_right i i₀) hx

/-- **At the points deep in `𝖸` the domains are those of the given sequence** (the Core, the proof
of `lem:join-plaquettes`: "at the points of `𝖸 \ 𝖪` its layers are those of the given
sequences"): a point at the distance `t_{i₀}` from `𝖸ᶜ` lies in `Ω^𝖸_i` if and only if it lies in
`Ω_i`. -/
theorem mem_joinSeq_Ω_iff_of_distGE (hi₀k : i₀ ≤ S.k) {x : Site S.size}
    (hx : DistGE (minimalDepth S eMc M₁ i₀) Yᶜ {x}) (i : ℕ) :
    x ∈ (D.joinSeq eMc M₁ Y i₀ heMc heMc_le hR hi₀ hK).Ω i ↔ x ∈ D.Ω i :=
  mem_joinSeq_Ω_iff_of_mem_minimalDomain (mem_minimalDomain_of_distGE (by omega) hx) i

end Join

/-- **The sequence of `lem:join-plaquettes` is the cut sequence made minimal on `𝖸` alone**
(`DomainSeq.cutSeq` with `B = ∅`; Core, `eq:hole-sequence`): under the hypothesis of the cut
sequence, for `i₀ ≥ 1`, both are `Ω_i ∩ Ω_{min(i,i₀)}(𝖸)`. -/
theorem cutSeq_empty_eq_joinSeq (D : DomainSeq S e he R) {eMc M₁ : ℕ} {Y : Finset (Site S.size)}
    {i₀ : ℕ} (hR : 27 * S.L ^ eMc ≤ R * S.L ^ e) (hM₁ : M₁ ≤ S.L ^ eMc) (heMc_le : eMc ≤ e)
    (hi₀k : i₀ ≤ S.k)
    (h : DistGE (S.minimalDepthBound eMc i₀ + (27 * S.L ^ eMc * S.L ^ i₀ + 1)) Yᶜ
      (D.Ω (i₀ + 1))) (hi₀ : 1 ≤ i₀) :
    D.cutSeq M₁ Y ∅ i₀ hR hM₁ heMc_le hi₀k h =
      D.joinSeq eMc M₁ Y i₀ (heMc_le.trans he) heMc_le hR hi₀ (joinCollar_of_distGE hM₁ h) :=
  DomainSeq.ext (funext fun i ↦ by rw [cutSeq_empty_Ω, joinSeq_Ω])

end DomainSeq

end WilsonLoop

end CoreLean
