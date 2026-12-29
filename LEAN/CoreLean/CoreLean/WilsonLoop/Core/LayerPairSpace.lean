module

public import CoreLean.WilsonLoop.Core.PairSpace

/-!
# The space of pairs of several scales

A term which is localised near a region of large fields is a function of a background whose
determining set has several layers in the domain of the term, and its radii depend on the layer.
Its pairs are those of the space `𝔘̃^c_j(X; α̃₀, α̃₁)` of Core `def:pair-space-layers`
(`Continuum Limit Drafts/BALABAN_CORE.tex`), defined with respect to a sequence of domains
`Ω₁ ⊃ ⋯ ⊃ Ω_j`: on the layer `X_n` of `X` the conditions of `def:pair-space` hold at the scale
`n`, with the radii `c_{j,n} α_{0,n}`, `c_{j,n} α_{1,n}`, which shrink slightly below the scale `j`.

## Main definitions

* `CoreLean.WilsonLoop.layerFactor β j n`: the factor `c_{j,n} = 1 - β (1 - 2^{-(j-n)})` of
  `eq:layer-factor`.
* `CoreLean.WilsonLoop.layerOf Ω j X n`: the layer `X_n = X ∩ (Ω_n \ Ω_{n+1})` for `n < j`, and
  `X_j = X ∩ Ω_j`.
* `CoreLean.WilsonLoop.CoverBox.IsSizedCube`, `CoverBox.IsClassCube`: the cubes of the covering
  space which are unions of cubes of `π_n` with a side between `10 M a_n` and `20 M a_n`, and the
  cubes of the class of the index `n` (Core, `def:regular-pairs`(i)).
* `CoreLean.WilsonLoop.LayerBounds`: the bounds of the conditions on the layers (plaquettes,
  second entry, gauges on the cubes, form); `LayerBounds.ofRadii β j α̃₀ α̃₁`, those of
  `def:pair-space-layers`.
* `CoreLean.WilsonLoop.HasLayerGauges`: the gauges on the cubes of the classes, the conditions
  (ii) of `def:pair-space-layers` and (E2) of `def:evaluation-pairs`.
* `CoreLean.WilsonLoop.IsLayerPairRep`: the conditions (i)–(iii) of `def:pair-space-layers`, with
  general bounds on the layers, for a pair with a real part `U`, a form `A'` and forms `K`, `ψ`,
  `p` of its second entry; with other bounds they are the explicit conditions of
  `def:evaluation-pairs`.
* `CoreLean.WilsonLoop.layerPairSpace`: the set `𝔘̃^c_j(X; α̃₀, α̃₁)`.

## Main statements

* `CoreLean.WilsonLoop.pairwiseDisjoint_layerOf`, `CoreLean.WilsonLoop.biUnion_layerOf`: for a
  decreasing sequence of domains the layers are disjoint and cover `X ∩ Ω_0`.
* `CoreLean.WilsonLoop.exists_mem_layerOf` locates each site of `X ∩ Ω_i` in a layer `m ≥ i`.
* `CoreLean.WilsonLoop.layerPairSpace_mono`: the spaces increase with the radii.
* `CoreLean.WilsonLoop.IsLayerPairRep.isPairSpaceRep_of_subset`: on a set in `Ω_j` a representative
  of several scales is one of `def:pair-space` at the scale `j`, given the gauges on the boxes.
* `CoreLean.WilsonLoop.PairOn.restrict_mem_layerPairSpace`: restriction to a smaller set.
* `CoreLean.WilsonLoop.PairOn.trivial_mem_layerPairSpace`: the trivial pair lies in the spaces with
  nonnegative radii.

## Implementation notes

* **The cubes of (ii) are cubes of the covering space**, as the boxes of `def:pair-space`(i)
  (`Core/PairSpace.lean`): a cube of `ℤ⁴` which is a union of cubes of the preimage of `π_n`, whose
  image lies in `Ω_n \ Ω_{n+2}` and meets `Ω_n \ Ω_{n+1}` (for `n < j`) or lies in `Ω_j` (for
  `n = j`); the gauge is asked on the part of the cube whose image lies in `X`.  For a cube on
  which the covering map is injective this is the Core's condition on `□ ∩ X`.
* **The sets restricted to a layer** are read by the base site (Core, `def:norms`(i)): the
  plaquettes `p_{μν}(x)` of `X` with `x ∈ X_n`, the bonds `(x, x + e_μ)` of `X` with `x ∈ X_n`, and
  the components of `∇_U A'` and of the forms based at the sites of `X_n` with their cells in `X`.
  The Core says "on the plaquettes of `X_n`" and "on `X_n`"; this reading bounds every plaquette of
  `X` once.
* **The pairs of sites of the Hölder seminorms** on the layer `X_n` are the pairs `(x, x')` of
  sites of `X` whose first site `x` lies in `X_n` (`HolderBoundOn` with `T = X_n`), so that the
  pairs with sites in two layers are counted as well: `def:evaluation-pairs`(E4), whose explicit
  conditions are those of this definition, says so; `def:pair-space-layers`(i) says "the pairs of
  sites restricted to `X_n`".  Asking both sites in `X_n` would give a larger space.
* The forms `K`, `ψ`, `p` are the same for all the layers (the Core: "with … forms `K`, `ψ`, and
  `p` as in `def:local-divergence-form`, which satisfy the following conditions for `n ∈ [j]₀`").
* The sequence of domains is a function `Ω : ℕ → Finset`, with the Core's convention `Ω₀ = 𝕋`
  supplied by the caller (`Label.Ω`); no property of the sequence is needed for the definitions.

## Bridges

`Core/PairSpaceBridge.lean` connects these objects to upstream's: the cubes of the classes are
upstream's lifted cubes (`CoverBox.isClassCube_iff_liftCube`,
`DomainSeq.isClassCube_cube_iff_liftCube`), and for `X = 𝕋` a representative of several scales
has the gauges on the lifted cubes of the classes of the indices `i ≤ j`
(`IsLayerPairRep.hasGaugeOn_of_liftCube`) and, for `Ω_{j+1} = ∅`, satisfies `Transports.RegA`
(`IsLayerPairRep.regA`) and the condition `def:regular-pairs`(v) on its second entry
(`IsLayerPairRep.isOfSizeOn_Ω`).  Upstream's `Blocks.DomSeq.RegWide` (the
wide class) is not asked of these pairs: the Core takes the regularity on the wide class from the
base (`lem:base-setting`, `lem:plaquette-fields`).  Upstream's `Transports.DivSize` asks more than
`def:regular-pairs`(v) (Hölder bounds over all the pairs of the torus); see the module docstring
there.
-/

@[expose] public section

open Finset Matrix Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open LatticePaths

/-! ### The factors and the layers -/

/-- **The factor `c_{j,n} = 1 - β (1 - 2^{-(j-n)})`** of the radii of the layer `n` of a pair of
several scales (Core, `eq:layer-factor`). -/
def layerFactor (β : ℝ) (j m : ℕ) : ℝ := 1 - β * (1 - (2⁻¹ : ℝ) ^ (j - m))

@[simp]
theorem layerFactor_self (β : ℝ) (j : ℕ) : layerFactor β j j = 1 := by
  simp [layerFactor]

/-- `c_{j,n} ≥ 0` for `β ≤ 1`. -/
theorem layerFactor_nonneg {β : ℝ} (hβ : β ≤ 1) (j m : ℕ) : 0 ≤ layerFactor β j m := by
  have h0 : 0 ≤ 1 - (2⁻¹ : ℝ) ^ (j - m) := sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
  have h1 : 1 - (2⁻¹ : ℝ) ^ (j - m) ≤ 1 := sub_le_self _ (by positivity)
  unfold layerFactor
  nlinarith

/-- `c_{j,n} ≤ 1` for `β ≥ 0`. -/
theorem layerFactor_le_one {β : ℝ} (hβ : 0 ≤ β) (j m : ℕ) : layerFactor β j m ≤ 1 := by
  have h0 : 0 ≤ 1 - (2⁻¹ : ℝ) ^ (j - m) := sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
  unfold layerFactor
  nlinarith

/-- **The layer `X_n` of `X`** for the sequence of domains `Ω` and the scale `j` (Core,
`eq:layer-factor`): `X ∩ (Ω_n \ Ω_{n+1})` for `n < j`, and `X ∩ Ω_j` for `n = j`. -/
def layerOf (Ω : ℕ → Finset (Site n)) (j : ℕ) (X : Finset (Site n)) (m : ℕ) : Finset (Site n) :=
  if m < j then X ∩ (Ω m \ Ω (m + 1)) else X ∩ Ω j

/-- The layers of `X` lie in `X` (Core, `def:pair-space-layers`). -/
theorem layerOf_subset (Ω : ℕ → Finset (Site n)) (j : ℕ) (X : Finset (Site n)) (m : ℕ) :
    layerOf Ω j X m ⊆ X := by
  unfold layerOf
  split_ifs <;> exact inter_subset_left

/-- The layers of a smaller set are smaller (Core, `def:pair-space-layers`). -/
theorem layerOf_mono (Ω : ℕ → Finset (Site n)) (j : ℕ) {X Y : Finset (Site n)} (h : Y ⊆ X)
    (m : ℕ) : layerOf Ω j Y m ⊆ layerOf Ω j X m := by
  unfold layerOf
  split_ifs <;> exact inter_subset_inter_right h

/-- The top layer `X_j = X ∩ Ω_j` (Core, `def:pair-space-layers`). -/
@[simp]
theorem layerOf_self (Ω : ℕ → Finset (Site n)) (j : ℕ) (X : Finset (Site n)) :
    layerOf Ω j X j = X ∩ Ω j := by
  simp [layerOf]

/-- The layer `X_n = X ∩ (Ω_n \ Ω_{n+1})` for `n < j` (Core, `def:pair-space-layers`). -/
@[simp]
theorem layerOf_of_lt (Ω : ℕ → Finset (Site n)) {j : ℕ} (X : Finset (Site n)) {m : ℕ}
    (h : m < j) : layerOf Ω j X m = X ∩ (Ω m \ Ω (m + 1)) := by
  simp [layerOf, h]

/-- The layer `X_n` of the index `n ≤ j` lies in `X ∩ Ω_n`. -/
theorem layerOf_subset_inter (Ω : ℕ → Finset (Site n)) {j : ℕ} (X : Finset (Site n)) {m : ℕ}
    (hm : m ≤ j) : layerOf Ω j X m ⊆ X ∩ Ω m := by
  rcases hm.lt_or_eq with hm | rfl
  · rw [layerOf_of_lt Ω X hm]
    exact inter_subset_inter_left sdiff_subset
  · rw [layerOf_self]

/-- **The layers are pairwise disjoint** for a decreasing sequence of domains (Core,
`def:pair-space-layers`). -/
theorem pairwiseDisjoint_layerOf {Ω : ℕ → Finset (Site n)} (hΩ : Antitone Ω) (j : ℕ)
    (X : Finset (Site n)) :
    ((range (j + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint (layerOf Ω j X) := by
  have key : ∀ m m', m < m' → m' ≤ j → Disjoint (layerOf Ω j X m) (layerOf Ω j X m') := by
    intro m m' hmm' hm'
    rw [layerOf_of_lt Ω X (hmm'.trans_le hm')]
    refine disjoint_left.2 fun x hx hx' => (mem_sdiff.1 (mem_inter.1 hx).2).2 ?_
    exact hΩ (Nat.succ_le_of_lt hmm') (mem_inter.1 (layerOf_subset_inter Ω X hm' hx')).2
  intro m hm m' hm' hne
  simp only [coe_range, Set.mem_Iio] at hm hm'
  rcases lt_or_gt_of_ne hne with h | h
  · exact key m m' h (Nat.lt_succ_iff.1 hm')
  · exact (key m' m h (Nat.lt_succ_iff.1 hm)).symm

/-- **A site of `X ∩ Ω_i` lies in a layer `X_m` with `i ≤ m ≤ j`** (Core, `def:pair-space-layers`,
`eq:layer-factor`), for any sequence of domains: `m` is the greatest index with `x ∈ Ω_m`. -/
theorem exists_mem_layerOf {Ω : ℕ → Finset (Site n)} {X : Finset (Site n)} {i j : ℕ} (hij : i ≤ j)
    {x : Site n} (hx : x ∈ X) (hxi : x ∈ Ω i) : ∃ m, i ≤ m ∧ m ≤ j ∧ x ∈ layerOf Ω j X m := by
  set m := Nat.findGreatest (fun l ↦ x ∈ Ω l) j
  have hm : m ≤ j := Nat.findGreatest_le _
  have hxm : x ∈ Ω m := Nat.findGreatest_spec (P := fun l ↦ x ∈ Ω l) hij hxi
  refine ⟨m, Nat.le_findGreatest hij hxi, hm, ?_⟩
  rcases hm.lt_or_eq with h | h
  · rw [layerOf_of_lt _ _ h]
    exact mem_inter.2 ⟨hx, mem_sdiff.2 ⟨hxm,
      Nat.findGreatest_is_greatest (Nat.lt_succ_self m) h⟩⟩
  · rw [h, layerOf_self]
    exact mem_inter.2 ⟨hx, h ▸ hxm⟩

/-- **The layers of the indices `n ≤ j` cover `X ∩ Ω_0`** for a decreasing sequence of domains
(Core, `def:pair-space-layers`; with the Core's `Ω₀ = 𝕋` they cover `X`). -/
theorem biUnion_layerOf {Ω : ℕ → Finset (Site n)} (hΩ : Antitone Ω) (j : ℕ)
    (X : Finset (Site n)) : (range (j + 1)).biUnion (layerOf Ω j X) = X ∩ Ω 0 := by
  ext x
  simp only [mem_biUnion, mem_range]
  constructor
  · rintro ⟨m, hm, hx⟩
    exact inter_subset_inter_left (hΩ (Nat.zero_le m))
      (layerOf_subset_inter Ω X (Nat.lt_succ_iff.1 hm) hx)
  · intro hx
    obtain ⟨hxX, hx0⟩ := mem_inter.1 hx
    obtain ⟨m, -, hm, hxm⟩ := exists_mem_layerOf j.zero_le hxX hx0
    exact ⟨m, Nat.lt_succ_iff.2 hm, hxm⟩

/-! ### The cubes of the classes -/

namespace CoverBox

/-- **A cube of the covering space which is a union of cubes of the preimage of a grid of side
`σ`, with a side between `10 σ` and `20 σ`** (Core, `def:regular-pairs`(i) with `σ = M a_n / a₀`;
`def:pair-space-layers`(ii) for `n = j`). -/
def IsSizedCube (B : CoverBox) (σ : ℕ) : Prop :=
  B.IsCube ∧ B.IsUnionOfCubes σ ∧ 10 * σ ≤ B.side ∧ B.side ≤ 20 * σ

/-- **A cube of the class of the index `m`** of the sequence of domains `Ω`, for the grid of side
`σ = M a_m / a₀` (Core, `def:regular-pairs`(i)), in the covering space: a sized cube whose image
lies in `Ω_m \ Ω_{m+2}` and meets `Ω_m \ Ω_{m+1}`. -/
def IsClassCube [NeZero n] (B : CoverBox) (σ : ℕ) (Ω : ℕ → Finset (Site n)) (m : ℕ) : Prop :=
  B.IsSizedCube σ ∧ (∀ z ∈ B.sites, ofs 0 z ∈ Ω m \ Ω (m + 2)) ∧
    ∃ z ∈ B.sites, ofs 0 z ∈ Ω m \ Ω (m + 1)

end CoverBox

/-! ### The space of pairs of several scales -/

/-- **The bounds of the conditions of a pair on the layers** (Core, `def:pair-space-layers`,
`def:evaluation-pairs`(E1)–(E4)): for every index `n`, the bound `plaq n` of the plaquettes (in the
units `(a₀/a_n)²`), the bound `size n` of the five numbers of the second entry, the radius `box n`
of the gauges on the cubes (in the units `(s_□/a_n) B_r`) and the bound `form n` of the form `A'`
and its differences.  The space of several scales has the bounds `c_{j,n} α_{0,n}`,
`c_{j,n} α_{0,n}`, `α_{0,n}`, `c_{j,n} α_{1,n}` (`LayerBounds.ofRadii`); the explicit conditions
of `def:evaluation-pairs` have others (`Core/ExplicitLayerBounds.lean`). -/
@[ext]
structure LayerBounds where
  /-- The bound of the plaquettes of the layer `n`, in the units `(a₀/a_n)²`. -/
  plaq : ℕ → ℝ
  /-- The bound of the five numbers of the second entry on the layer `n`. -/
  size : ℕ → ℝ
  /-- The radius of the gauges on the cubes of the index `n`, in the units `(s_□/a_n) B_r`. -/
  box : ℕ → ℝ
  /-- The bound of `a_n ‖A'‖_∞` and `a_n² ‖∇_U A'‖_∞` on the layer `n`. -/
  form : ℕ → ℝ

namespace LayerBounds

/-- **The bounds of the space of several scales** (Core, `def:pair-space-layers`): `c_{j,n} α_{0,n}`
for the plaquettes and the second entry, `α_{0,n}` for the gauges on the cubes and `c_{j,n} α_{1,n}`
for the form, with the factors `c_{j,n}` of `eq:layer-factor`. -/
def ofRadii (β : ℝ) (j : ℕ) (α₀ α₁ : ℕ → ℝ) : LayerBounds where
  plaq m := layerFactor β j m * α₀ m
  size m := layerFactor β j m * α₀ m
  box := α₀
  form m := layerFactor β j m * α₁ m

@[simp] theorem ofRadii_plaq (β : ℝ) (j : ℕ) (α₀ α₁ : ℕ → ℝ) (m : ℕ) :
    (ofRadii β j α₀ α₁).plaq m = layerFactor β j m * α₀ m := rfl
@[simp] theorem ofRadii_size (β : ℝ) (j : ℕ) (α₀ α₁ : ℕ → ℝ) (m : ℕ) :
    (ofRadii β j α₀ α₁).size m = layerFactor β j m * α₀ m := rfl
@[simp] theorem ofRadii_box (β : ℝ) (j : ℕ) (α₀ α₁ : ℕ → ℝ) : (ofRadii β j α₀ α₁).box = α₀ := rfl
@[simp] theorem ofRadii_form (β : ℝ) (j : ℕ) (α₀ α₁ : ℕ → ℝ) (m : ℕ) :
    (ofRadii β j α₀ α₁).form m = layerFactor β j m * α₁ m := rfl

/-- **The bounds are smaller up to the index `j`**: each of the four bounds of `b` is at most that
of `b'` at every index `n ≤ j`. -/
def LeUpTo (j : ℕ) (b b' : LayerBounds) : Prop :=
  ∀ m ≤ j, b.plaq m ≤ b'.plaq m ∧ b.size m ≤ b'.size m ∧ b.box m ≤ b'.box m ∧
    b.form m ≤ b'.form m

/-- **The bounds are nonnegative up to the index `j`.** -/
def NonnegUpTo (j : ℕ) (b : LayerBounds) : Prop :=
  ∀ m ≤ j, 0 ≤ b.plaq m ∧ 0 ≤ b.size m ∧ 0 ≤ b.box m ∧ 0 ≤ b.form m

/-- The bounds of the space of several scales grow with the radii, for `β ≤ 1`. -/
theorem leUpTo_ofRadii {β : ℝ} (hβ : β ≤ 1) {j : ℕ} {α₀ α₁ α₀' α₁' : ℕ → ℝ}
    (h₀ : ∀ m ≤ j, α₀ m ≤ α₀' m) (h₁ : ∀ m ≤ j, α₁ m ≤ α₁' m) :
    (ofRadii β j α₀ α₁).LeUpTo j (ofRadii β j α₀' α₁') := fun m hm ↦
  ⟨mul_le_mul_of_nonneg_left (h₀ m hm) (layerFactor_nonneg hβ j m),
    mul_le_mul_of_nonneg_left (h₀ m hm) (layerFactor_nonneg hβ j m), h₀ m hm,
    mul_le_mul_of_nonneg_left (h₁ m hm) (layerFactor_nonneg hβ j m)⟩

/-- The bounds of the space of several scales are nonnegative for nonnegative radii and `β ≤ 1`. -/
theorem nonnegUpTo_ofRadii {β : ℝ} (hβ : β ≤ 1) {j : ℕ} {α₀ α₁ : ℕ → ℝ}
    (h₀ : ∀ m ≤ j, 0 ≤ α₀ m) (h₁ : ∀ m ≤ j, 0 ≤ α₁ m) : (ofRadii β j α₀ α₁).NonnegUpTo j :=
  fun m hm ↦ ⟨mul_nonneg (layerFactor_nonneg hβ j m) (h₀ m hm),
    mul_nonneg (layerFactor_nonneg hβ j m) (h₀ m hm), h₀ m hm,
    mul_nonneg (layerFactor_nonneg hβ j m) (h₁ m hm)⟩

end LayerBounds

/-- **The gauges on the cubes of the classes** (Core `def:pair-space-layers`(ii), the condition
(E2) of `def:evaluation-pairs`), for a configuration `V`, the label `Ω`, the scale `j`, the domain
`X` and the radii `r`: every cube `□` of the class of an index `m < j`, and every cube of side
between `10 M a_j` and `20 M a_j` which is a union of cubes of `π_j` in `Ω_j`, has on `□ ∩ X` a
gauge `V^v = e^{i a₀ A}` with `a_m ‖A‖_∞, a_m² ‖∇_{id} A‖_∞ ≤ (s_□/a_m) B_r r_m`.  These are the
conditions (ii) of `IsLayerPairRep`, which extends it (`IsLayerPairRep.toHasLayerGauges`). -/
structure HasLayerGauges (C : CubeSystem) (G : GaugeGroup N) (Br : ℝ)
    (Ω : ℕ → Finset (Site C.size)) (j : ℕ) (X : Finset (Site C.size)) (r : ℕ → ℝ)
    (V : Config N C.size) : Prop where
  /-- The gauges on the cubes of the classes of the indices `m < j`. -/
  box_class : ∀ m < j, ∀ B : CoverBox, B.IsClassCube (C.L ^ (C.eM + m)) Ω m →
    HasGaugeOn G (C.spacing 0) V {z | z ∈ B.sites ∧ ofs 0 z ∈ X}
      (C.spacing m) (B.side * C.spacing 0 / C.spacing m * Br * r m)
  /-- The gauges on the cubes of the scale `j` in `Ω_j`. -/
  box_top : ∀ B : CoverBox, B.IsSizedCube (C.L ^ (C.eM + j)) → (∀ z ∈ B.sites, ofs 0 z ∈ Ω j) →
    HasGaugeOn G (C.spacing 0) V {z | z ∈ B.sites ∧ ofs 0 z ∈ X}
      (C.spacing j) (B.side * C.spacing 0 / C.spacing j * Br * r j)

/-- **The conditions of a pair on the layers, with the bounds `bd`** (Core, `def:pair-space-layers`
with the bounds `LayerBounds.ofRadii`, and the explicit conditions (E1)–(E4) of
`def:evaluation-pairs` with theirs) for a pair `q = (𝐔, 𝐉)` on the bonds of `X`, for the sequence
of domains `Ω`, the scale `j`, the number `B_r`, the Hölder exponent `β_d`, with the real part `U`,
the `1`-form `A'` and the forms `F = (K, ψ, p)` of the second entry: `𝐔 = e^{i a₀ A'} U` on the
bonds of `X`, `𝐉 = D^*_U K + D_U ψ + p` on the interior bonds of `X`, and for `n ≤ j`:

* (i) `|U(∂p) - 1|, |𝐔(∂p) - 1| ≤ bd.plaq n (a₀/a_n)²` on the plaquettes of the layer `X_n`,
  and the five numbers of `eq:local-divergence-size`, at the spacing `a_n` with the suprema and the
  pairs of sites restricted to `X_n`, are at most `bd.size n`, a pair of sites `(x, x')` of
  `X` being counted in `X_n` when its first site `x` lies in `X_n` (`def:evaluation-pairs`(E4));
* (ii) every cube `□` of the class of the index `n < j`, and every cube of side between `10 M a_j`
  and `20 M a_j` which is a union of cubes of `π_j` in `Ω_j`, has on `□ ∩ X` a gauge
  `U^v = e^{i a₀ A}` with `a_n ‖A‖_∞, a_n² ‖∇_{id} A‖_∞ ≤ (s_□/a_n) B_r bd.box n`;
* (iii) `a_n ‖A'‖_∞ ≤ bd.form n` and `a_n² ‖∇_U A'‖_∞ ≤ bd.form n` on `X_n`, `A'` having its values
  in `𝔤^c`.

The conditions of `def:pair-space-layers` with the radii `α̃₀`, `α̃₁` and the number `β` of the
factors `c_{j,n}` are those with the bounds `LayerBounds.ofRadii β j α̃₀ α̃₁`. -/
structure IsLayerPairRep (C : CubeSystem) (G : GaugeGroup N) (βd Br : ℝ)
    (Ω : ℕ → Finset (Site C.size)) (j : ℕ) {X : Finset (Site C.size)} (bd : LayerBounds)
    (q : PairOn N X) (U : SupportField G X) (A' : Form1 N C.size)
    (F : SecondEntryForms N C.size) : Prop
    extends HasLayerGauges C G Br Ω j X bd.box (U.extend 1).toConfig where
  /-- `𝐔 = e^{i a₀ A'} U` on the bonds of `X`. -/
  eq : ∀ b, q.U b = expU ((I * C.spacing 0) • A' b.1.1 b.1.2) * (U b : GLN)
  /-- `𝐉 = D^*_U K + D_U ψ + p` on the interior bonds of `X`. -/
  forms : F.IsFormOf G (C.spacing 0) (U.extend 1).toConfig X q.J
  /-- `𝐉` has its values in `𝔤^c` at every bond of `X`, also at the bonds which are not
  interior. -/
  J_mem : ∀ b, q.J b ∈ G.lieC
  /-- (i) The plaquettes `p_{μν}(x)`, `μ ≠ ν`, of the real part on the layers, of both
  orientations (the Core's plaquettes `S_p`). -/
  plaq_le : ∀ m ≤ j, ∀ x μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ X → x ∈ layerOf Ω j X m →
    (plaqDev (U.extend 1) (x, μ, ν) : ℝ) ≤ bd.plaq m * (C.spacing 0 / C.spacing m) ^ 2
  /-- (i) The plaquettes `p_{μν}(x)`, `μ ≠ ν`, of the pair on the layers, of both orientations
  (the Core's plaquettes `S_p`, as in `IsPairSpaceConfigRep.plaq_pair_le`). -/
  plaq_pair_le : ∀ m ≤ j, ∀ x μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ X → x ∈ layerOf Ω j X m →
    hs (((plaq q.toConfig μ ν x : GLN) : Mat) - 1) ≤
      bd.plaq m * (C.spacing 0 / C.spacing m) ^ 2
  /-- (i) The five numbers of the forms on the layers. -/
  size : ∀ m ≤ j,
    F.IsOfSizeOn (U.extend 1).toConfig X (layerOf Ω j X m) m βd (bd.size m)
  /-- (iii) `A'` has its values in `𝔤^c` on the bonds of `X`. -/
  form_mem : ∀ b ∈ bondsIn X, A' b.1 b.2 ∈ G.lieC
  /-- (iii) `a_n ‖A'‖_∞ ≤ bd.form n` on `X_n` (`c_{j,n} α_{1,n}` for the space of several
  scales). -/
  form_le : ∀ m ≤ j, ∀ b ∈ bondsIn X, b.2 ∈ layerOf Ω j X m →
    C.spacing m * ‖A' b.1 b.2‖ ≤ bd.form m
  /-- (iii) `a_n² ‖∇_U A'‖_∞ ≤ bd.form n` on `X_n` (`c_{j,n} α_{1,n}` for the space of several
  scales). -/
  grad_le : ∀ m ≤ j, ∀ x ∈ layerOf Ω j X m, ∀ μ ν, plaqCorners x μ ν ⊆ X →
    C.spacing m ^ 2 * ‖Dfw (C.spacing 0 : ℂ) (U.extend 1).toConfig μ (A' ν) x‖ ≤
      bd.form m

/-- **The space of pairs of several scales** `𝔘̃^c_j(X; α̃₀, α̃₁)` (Core, `def:pair-space-layers`):
the pairs on the bonds of `X` with a real part, a form `A'` and forms of the second entry
satisfying the conditions of `IsLayerPairRep`, with the numbers `β_d`, `B_r`, `β` of `P`. -/
def layerPairSpace [NeZero N] {C : CubeSystem} {G : GaugeGroup N} (P : PairSpaceParams N C G)
    (Ω : ℕ → Finset (Site C.size)) (j : ℕ) (X : Finset (Site C.size)) (α₀ α₁ : ℕ → ℝ) :
    Set (PairOn N X) :=
  {q | ∃ U A' F, IsLayerPairRep C G P.βd P.Br Ω j (LayerBounds.ofRadii P.β j α₀ α₁) q U A' F}

section LayerPairSpaceAPI

variable {C : CubeSystem} {G : GaugeGroup N} {βd Br β : ℝ}
  {Ω : ℕ → Finset (Site C.size)}
  {j : ℕ} {X Y : Finset (Site C.size)} {α₀ α₁ α₀' α₁' : ℕ → ℝ} {bd bd' : LayerBounds}
  {q : PairOn N X} {U : SupportField G X} {A' : Form1 N C.size} {F : SecondEntryForms N C.size}

variable [NeZero N] {P : PairSpaceParams N C G} in
theorem mem_layerPairSpace :
    q ∈ layerPairSpace P Ω j X α₀ α₁ ↔
      ∃ U A' F, IsLayerPairRep C G P.βd P.Br Ω j (LayerBounds.ofRadii P.β j α₀ α₁) q U A' F :=
  Iff.rfl

/-- **The conditions weaken as the bounds grow**, for `B_r ≥ 0` (Core, `def:pair-space-layers`). -/
theorem IsLayerPairRep.mono (h : IsLayerPairRep C G βd Br Ω j bd q U A' F) (hBr : 0 ≤ Br)
    (hb : bd.LeUpTo j bd') : IsLayerPairRep C G βd Br Ω j bd' q U A' F where
  eq := h.eq
  forms := h.forms
  J_mem := h.J_mem
  plaq_le m hm x μ ν hμν hp hx :=
    (h.plaq_le m hm x μ ν hμν hp hx).trans <|
      mul_le_mul_of_nonneg_right (hb m hm).1 (sq_nonneg _)
  plaq_pair_le m hm x μ ν hμν hp hx :=
    (h.plaq_pair_le m hm x μ ν hμν hp hx).trans <|
      mul_le_mul_of_nonneg_right (hb m hm).1 (sq_nonneg _)
  size m hm := (h.size m hm).mono_const (hb m hm).2.1
  box_class m hm B hB := (h.box_class m hm B hB).mono_const <|
    mul_le_mul_of_nonneg_left (hb m hm.le).2.2.1 (boxFactor_nonneg C B m hBr)
  box_top B hB hΩ := (h.box_top B hB hΩ).mono_const <|
    mul_le_mul_of_nonneg_left (hb j le_rfl).2.2.1 (boxFactor_nonneg C B j hBr)
  form_mem := h.form_mem
  form_le m hm b hb' hx := (h.form_le m hm b hb' hx).trans (hb m hm).2.2.2
  grad_le m hm x hx μ ν hp := (h.grad_le m hm x hx μ ν hp).trans (hb m hm).2.2.2

variable [NeZero N] {P : PairSpaceParams N C G} in
/-- **The spaces of several scales increase with the radii** (Core, `def:pair-space-layers`). -/
theorem layerPairSpace_mono (h₀ : ∀ m ≤ j, α₀ m ≤ α₀' m) (h₁ : ∀ m ≤ j, α₁ m ≤ α₁' m) :
    layerPairSpace P Ω j X α₀ α₁ ⊆ layerPairSpace P Ω j X α₀' α₁' :=
  fun _ ⟨U, A', F, h⟩ ↦
    ⟨U, A', F, h.mono P.Br_nonneg (LayerBounds.leUpTo_ofRadii P.β_lt_one.le h₀ h₁)⟩

/-- **Restriction** (Core, `def:pair-space-layers`, `lem:restriction`): the restriction to `Y ⊆ X`
of a representative is a representative on `Y`, with the restricted real part and the same forms;
the layers of `Y` lie in those of `X`. -/
theorem IsLayerPairRep.restrict (h : IsLayerPairRep C G βd Br Ω j bd q U A' F)
    (hY : Y ⊆ X) (hj : j ≤ C.k) :
    IsLayerPairRep C G βd Br Ω j bd (q.restrict hY) (SupportField.restrict Y (U.extend 1))
      A' F := by
  have hU : EqOnBondsIn Y ((SupportField.restrict Y (U.extend 1)).extend 1).toConfig
      (U.extend 1).toConfig := fun _ hb ↦ SupportField.toConfig_extend_restrict_of_mem U hb
  have hU' := hU.symm
  have hL := layerOf_mono Ω j hY
  have hsub : ∀ B : CoverBox, {z | z ∈ B.sites ∧ ofs 0 z ∈ Y} ⊆ {z | z ∈ B.sites ∧ ofs 0 z ∈ X} :=
    fun _ _ hz ↦ ⟨hz.1, hY hz.2⟩
  refine
    { eq := fun b ↦ ?_
      forms := (h.forms.restrict hY).congr hU'
      J_mem := fun b ↦ h.J_mem _
      plaq_le := fun m hm x μ ν hμν hp hx ↦ ?_
      plaq_pair_le := fun m hm x μ ν hμν hp hx ↦ ?_
      size := fun m hm ↦ ((h.size m hm).mono hY (hL m)).congr hU' (hm.trans hj)
      box_class := fun m hm B hB ↦ ((h.box_class m hm B hB).mono (hsub B)).congr_of_subset hU'
        fun _ hz ↦ hz.2
      box_top := fun B hB hΩ ↦ ((h.box_top B hB hΩ).mono (hsub B)).congr_of_subset hU'
        fun _ hz ↦ hz.2
      form_mem := fun b hb ↦ h.form_mem b (bondsIn_mono hY hb)
      form_le := fun m hm b hb hx ↦ h.form_le m hm b (bondsIn_mono hY hb) (hL m hx)
      grad_le := fun m hm x hx μ ν hp ↦ ?_ }
  · rw [PairOn.restrict_U, h.eq]
    simp only [SupportField.restrict, SupportField.extend_of_mem 1 U (bondsIn_mono hY b.2)]
  · rw [coe_plaqDev, plaq_congr_of_bondsIn hU hp]
    exact h.plaq_le m hm x μ ν hμν (hp.trans hY) (hL m hx)
  · rw [plaq_congr_of_bondsIn (PairOn.toConfig_restrict hY q) hp]
    exact h.plaq_pair_le m hm x μ ν hμν (hp.trans hY) (hL m hx)
  · obtain ⟨hx', hxμ, -, -⟩ := plaqCorners_subset_iff.1 hp
    rw [Dfw_congr _ hU _ _ hx' hxμ]
    exact h.grad_le m hm x (hL m hx) μ ν (hp.trans hY)

variable [NeZero N] {P : PairSpaceParams N C G} in
/-- **The restriction of a pair of several scales** to `Y ⊆ X` lies in the space on `Y` (Core,
`def:pair-space-layers`, `lem:restriction`). -/
theorem PairOn.restrict_mem_layerPairSpace (hq : q ∈ layerPairSpace P Ω j X α₀ α₁)
    (hY : Y ⊆ X) (hj : j ≤ C.k) : q.restrict hY ∈ layerPairSpace P Ω j Y α₀ α₁ :=
  let ⟨_, A', F, h⟩ := hq
  ⟨_, A', F, h.restrict hY hj⟩

/-- **Coherence with `def:pair-space`** (not stated in the Core; between `def:pair-space-layers`
and `def:pair-space`): on a set in the top domain `Ω_j` the only layer is the set itself, with the
factor `c_{j,j} = 1`, and a representative of several scales satisfies conditions (i)–(iii) of
`def:pair-space` at the scale `j` with the radii
`α_{0,j}`, `α_{1,j}` and `γ₀ = α_{0,j}`, given the gauges on the boxes of `def:pair-space`(i):
those of `def:pair-space-layers`(ii) are asked on the cubes of a side at least `10 M a_j` only. -/
theorem IsLayerPairRep.isPairSpaceRep_of_subset
    (h : IsLayerPairRep C G βd Br Ω j (LayerBounds.ofRadii β j α₀ α₁) q U A' F) (hX : X ⊆ Ω j)
    (hbox : ∀ B : CoverBox, B.IsUnionOfCubes (C.L ^ (C.eM + j)) →
      B.side ≤ 20 * C.L * C.M * C.L ^ j → (∀ z ∈ B.sites, ofs 0 z ∈ X) →
      HasGaugeOn G (C.spacing 0) (U.extend 1).toConfig B.sites (C.spacing j)
        (B.side * C.spacing 0 / C.spacing j * Br * α₀ j)) :
    IsPairSpaceRep C G βd Br j (α₀ j) (α₁ j) (α₀ j) q U A' := by
  have hXΩ : X ∩ Ω j = X := inter_eq_left.2 hX
  have hL : ∀ x ∈ X, x ∈ layerOf Ω j X j := fun x hx ↦ by rwa [layerOf_self, hXΩ]
  have hpX : ∀ x μ ν, plaqCorners x μ ν ⊆ X → x ∈ layerOf Ω j X j := fun x μ ν hp ↦
    hL _ (hp (mem_plaqCorners_self _ _ _))
  refine
    { eq := h.eq
      plaq_le := fun x μ ν hμν hp ↦ by
        simpa using h.plaq_le j le_rfl x μ ν hμν hp (hpX x μ ν hp)
      box := hbox
      form_mem := h.form_mem
      form_le := fun b hb ↦ by
        simpa using h.form_le j le_rfl b hb (hL _ (mem_bondsIn.1 hb).1)
      grad_le := fun x μ ν hp ↦ by
        simpa using h.grad_le j le_rfl x (hL _ (hp (mem_plaqCorners_self _ _ _))) μ ν hp
      plaq_pair_le := fun x μ ν hμν hp ↦ by
        simpa using h.plaq_pair_le j le_rfl x μ ν hμν hp (hpX x μ ν hp)
      J_mem := h.J_mem
      size := ⟨F, h.forms, by simpa [hXΩ] using h.size j le_rfl⟩ }

/-- **The conditions on the layers with the real part `1`** (Core `def:pair-space-layers`, and
`def:evaluation-pairs` over the trivial gauge field): the plaquettes of `1` vanish and its gauges
on the cubes are trivial, so for nonnegative bounds and `B_r ≥ 0` the conditions with the real
part `1` are those of the pair `𝐔 = e^{ia₀A'}`, of its form `A'` and of its forms `F`, with the
transports of the configuration `1`. -/
theorem isLayerPairRep_one (hBr : 0 ≤ Br) (hb : bd.NonnegUpTo j)
    (heq : ∀ b, q.U b = expU ((I * C.spacing 0) • A' b.1.1 b.1.2))
    (hforms : F.IsFormOf G (C.spacing 0) 1 X q.J) (hJ : ∀ b, q.J b ∈ G.lieC)
    (hplaq : ∀ m ≤ j, ∀ x μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ X → x ∈ layerOf Ω j X m →
      hs (((plaq q.toConfig μ ν x : GLN) : Mat) - 1) ≤
        bd.plaq m * (C.spacing 0 / C.spacing m) ^ 2)
    (hsize : ∀ m ≤ j, F.IsOfSizeOn 1 X (layerOf Ω j X m) m βd (bd.size m))
    (hmem : ∀ b ∈ bondsIn X, A' b.1 b.2 ∈ G.lieC)
    (hform : ∀ m ≤ j, ∀ b ∈ bondsIn X, b.2 ∈ layerOf Ω j X m →
      C.spacing m * ‖A' b.1 b.2‖ ≤ bd.form m)
    (hgrad : ∀ m ≤ j, ∀ x ∈ layerOf Ω j X m, ∀ μ ν, plaqCorners x μ ν ⊆ X →
      C.spacing m ^ 2 * ‖Dfw (C.spacing 0 : ℂ) 1 μ (A' ν) x‖ ≤ bd.form m) :
    IsLayerPairRep C G βd Br Ω j bd q 1 A' F := by
  have hc := SupportField.toConfig_extend_one_one (G := G) (D := X)
  have hp : ∀ p : Site C.size × Fin 4 × Fin 4,
      hs (((plaq (1 : Config N C.size) p.2.1 p.2.2 p.1 : GLN) : Mat) - 1) = 0 := fun _ ↦ by
    simp [hs, hs2, ntr]
  refine
    { eq := fun b ↦ by rw [heq b]; simp
      forms := by rw [hc]; exact hforms
      J_mem := hJ
      plaq_le := fun m hm x μ ν _ _ _ ↦ by
        rw [coe_plaqDev, hc, hp (x, μ, ν)]; exact mul_nonneg (hb m hm).1 (sq_nonneg _)
      plaq_pair_le := hplaq
      size := fun m hm ↦ by rw [hc]; exact hsize m hm
      box_class := fun m hm B _ ↦ by
        rw [hc]; exact HasGaugeOn.one (mul_nonneg (boxFactor_nonneg C B m hBr) (hb m hm.le).2.2.1)
      box_top := fun B _ _ ↦ by
        rw [hc]; exact HasGaugeOn.one (mul_nonneg (boxFactor_nonneg C B j hBr) (hb j le_rfl).2.2.1)
      form_mem := hmem
      form_le := hform
      grad_le := fun m hm x hx μ ν hpX ↦ by rw [hc]; exact hgrad m hm x hx μ ν hpX }

/-- The trivial pair with the real part `1`, `A' = 0` and the zero forms satisfies the conditions
on the layers for nonnegative bounds and `B_r ≥ 0` (`isLayerPairRep_one`). -/
theorem isLayerPairRep_trivial (hBr : 0 ≤ Br) (hb : bd.NonnegUpTo j) :
    IsLayerPairRep C G βd Br Ω j bd (PairOn.trivial : PairOn N X) 1 0 0 := by
  have hp : ∀ x μ ν, hs (((plaq (1 : Config N C.size) μ ν x : GLN) : Mat) - 1) = 0 := fun _ _ _ ↦ by
    simp [hs, hs2, ntr]
  refine isLayerPairRep_one hBr hb (fun b ↦ by simp) (SecondEntryForms.isFormOf_zero G _ _ X)
    (fun _ ↦ GaugeGroup.lie_subset_lieC G.zero_mem_lie)
    (fun m hm x μ ν _ _ _ ↦ by
      rw [PairOn.toConfig_trivial, hp]; exact mul_nonneg (hb m hm).1 (sq_nonneg _))
    (fun m hm ↦ SecondEntryForms.IsOfSizeOn.zero _ _ _ _ _ (hb m hm).2.1)
    (fun _ _ ↦ GaugeGroup.lie_subset_lieC G.zero_mem_lie)
    (fun m hm _ _ _ ↦ by simpa using (hb m hm).2.2.2)
    (fun m hm x _ μ ν _ ↦ by simpa [Dfw, Ad] using (hb m hm).2.2.2)

variable [NeZero N] {P : PairSpaceParams N C G} in
/-- **The trivial pair lies in the space of several scales** for nonnegative radii (Core,
`def:pair-space-layers`; `def:other-terms`(ii): the domains of the boundary terms contain it). -/
theorem PairOn.trivial_mem_layerPairSpace (h₀ : ∀ m ≤ j, 0 ≤ α₀ m) (h₁ : ∀ m ≤ j, 0 ≤ α₁ m) :
    (PairOn.trivial : PairOn N X) ∈ layerPairSpace P Ω j X α₀ α₁ :=
  ⟨1, 0, 0, isLayerPairRep_trivial P.Br_nonneg (LayerBounds.nonnegUpTo_ofRadii P.β_lt_one.le h₀ h₁)⟩

end LayerPairSpaceAPI

end WilsonLoop

end CoreLean
