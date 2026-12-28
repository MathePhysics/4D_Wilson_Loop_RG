module

public import CoreLean.WilsonLoop.Core.PairSpace

@[expose] public section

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
* `CoreLean.WilsonLoop.IsLayerPairRep`: the conditions (i)–(iii) of `def:pair-space-layers` for a
  pair with a real part `U`, a form `A'` and forms `K`, `ψ`, `p` of its second entry.
* `CoreLean.WilsonLoop.layerPairSpace`: the set `𝔘̃^c_j(X; α̃₀, α̃₁)`.

## Main statements

* `CoreLean.WilsonLoop.pairwiseDisjoint_layerOf`, `CoreLean.WilsonLoop.biUnion_layerOf`: for a
  decreasing sequence of domains the layers are disjoint and cover `X ∩ Ω_0`.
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
    by_cases hj : x ∈ Ω j
    · exact ⟨j, Nat.lt_succ_self j, by simp [hxX, hj]⟩
    · have hj0 : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; exact hj hx0)
      have hex : ∃ m, x ∉ Ω (m + 1) := ⟨j - 1, by rwa [Nat.sub_add_cancel hj0]⟩
      classical
      set m := Nat.find hex
      have hmj : m < j := by
        by_contra h
        exact Nat.find_min hex (show j - 1 < m by omega) (by rwa [Nat.sub_add_cancel hj0])
      have hxm : x ∈ Ω m := by
        rcases Nat.eq_zero_or_pos m with h0 | hm0
        · rwa [h0]
        · have := Nat.find_min hex (show m - 1 < m by omega)
          rwa [not_not, Nat.sub_add_cancel hm0] at this
      exact ⟨m, by omega, by
        rw [layerOf_of_lt Ω X hmj]
        exact mem_inter.2 ⟨hxX, mem_sdiff.2 ⟨hxm, Nat.find_spec hex⟩⟩⟩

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

/-- **The conditions of `def:pair-space-layers`** for a pair `q = (𝐔, 𝐉)` on the bonds of `X`, for
the sequence of domains `Ω`, the scale `j`, the radii `α̃₀ = (α_{0,n})`, `α̃₁ = (α_{1,n})`, the
numbers `β` (of `c_{j,n}`) and `B_r`, the Hölder exponent `β_d`, with the real part `U`, the
`1`-form `A'` and the forms `F = (K, ψ, p)` of the second entry: `𝐔 = e^{i a₀ A'} U` on the bonds
of `X`, `𝐉 = D^*_U K + D_U ψ + p` on the interior bonds of `X`, and for `n ≤ j`:

* (i) `|U(∂p) - 1|, |𝐔(∂p) - 1| ≤ c_{j,n} α_{0,n} (a₀/a_n)²` on the plaquettes of the layer `X_n`,
  and the five numbers of `eq:local-divergence-size`, at the spacing `a_n` with the suprema and the
  pairs of sites restricted to `X_n`, are at most `c_{j,n} α_{0,n}`, a pair of sites `(x, x')` of
  `X` being counted in `X_n` when its first site `x` lies in `X_n` (`def:evaluation-pairs`(E4));
* (ii) every cube `□` of the class of the index `n < j`, and every cube of side between `10 M a_j`
  and `20 M a_j` which is a union of cubes of `π_j` in `Ω_j`, has on `□ ∩ X` a gauge
  `U^v = e^{i a₀ A}` with `a_n ‖A‖_∞, a_n² ‖∇_{id} A‖_∞ ≤ (s_□/a_n) B_r α_{0,n}`;
* (iii) `a_n ‖A'‖_∞ ≤ c_{j,n} α_{1,n}` and `a_n² ‖∇_U A'‖_∞ ≤ c_{j,n} α_{1,n}` on `X_n`, `A'` having
  its values in `𝔤^c`. -/
structure IsLayerPairRep (C : CubeSystem) (G : GaugeGroup N) (βd Br β : ℝ)
    (Ω : ℕ → Finset (Site C.size)) (j : ℕ) {X : Finset (Site C.size)} (α₀ α₁ : ℕ → ℝ)
    (q : PairOn N X) (U : SupportField G X) (A' : Form1 N C.size)
    (F : SecondEntryForms N C.size) : Prop where
  /-- `𝐔 = e^{i a₀ A'} U` on the bonds of `X`. -/
  eq : ∀ b, q.U b = expU ((I * C.spacing 0) • A' b.1.1 b.1.2) * (U b : GLN)
  /-- `𝐉 = D^*_U K + D_U ψ + p` on the interior bonds of `X`. -/
  forms : F.IsFormOf G (C.spacing 0) (U.extend 1).toConfig X q.J
  /-- `𝐉` has its values in `𝔤^c` at every bond of `X`, also at the bonds which are not
  interior. -/
  J_mem : ∀ b, q.J b ∈ G.lieC
  /-- (i) The plaquettes of the real part on the layers. -/
  plaq_le : ∀ m ≤ j, ∀ p ∈ plaquettesIn X, p.1 ∈ layerOf Ω j X m →
    (plaqDev (U.extend 1) p : ℝ) ≤ layerFactor β j m * α₀ m * (C.spacing 0 / C.spacing m) ^ 2
  /-- (i) The plaquettes of the pair on the layers, in both orientations (as in
  `IsPairSpaceRep.plaq_pair_le`). -/
  plaq_pair_le : ∀ m ≤ j, ∀ x μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ X → x ∈ layerOf Ω j X m →
    hs (((plaq q.toConfig μ ν x : GLN) : Mat) - 1) ≤
      layerFactor β j m * α₀ m * (C.spacing 0 / C.spacing m) ^ 2
  /-- (i) The five numbers of the forms on the layers. -/
  size : ∀ m ≤ j,
    F.IsOfSizeOn (U.extend 1).toConfig X (layerOf Ω j X m) m βd (layerFactor β j m * α₀ m)
  /-- (ii) The gauges on the cubes of the classes of the indices `n < j`. -/
  box_class : ∀ m < j, ∀ B : CoverBox, B.IsClassCube (C.L ^ (C.eM + m)) Ω m →
    HasGaugeOn G (C.spacing 0) (U.extend 1).toConfig {z | z ∈ B.sites ∧ ofs 0 z ∈ X}
      (C.spacing m) (B.side * C.spacing 0 / C.spacing m * Br * α₀ m)
  /-- (ii) The gauges on the cubes of the scale `j` in `Ω_j`. -/
  box_top : ∀ B : CoverBox, B.IsSizedCube (C.L ^ (C.eM + j)) → (∀ z ∈ B.sites, ofs 0 z ∈ Ω j) →
    HasGaugeOn G (C.spacing 0) (U.extend 1).toConfig {z | z ∈ B.sites ∧ ofs 0 z ∈ X}
      (C.spacing j) (B.side * C.spacing 0 / C.spacing j * Br * α₀ j)
  /-- (iii) `A'` has its values in `𝔤^c` on the bonds of `X`. -/
  form_mem : ∀ b ∈ bondsIn X, A' b.1 b.2 ∈ G.lieC
  /-- (iii) `a_n ‖A'‖_∞ ≤ c_{j,n} α_{1,n}` on `X_n`. -/
  form_le : ∀ m ≤ j, ∀ b ∈ bondsIn X, b.2 ∈ layerOf Ω j X m →
    C.spacing m * ‖A' b.1 b.2‖ ≤ layerFactor β j m * α₁ m
  /-- (iii) `a_n² ‖∇_U A'‖_∞ ≤ c_{j,n} α_{1,n}` on `X_n`. -/
  grad_le : ∀ m ≤ j, ∀ x ∈ layerOf Ω j X m, ∀ μ ν, plaqCorners x μ ν ⊆ X →
    C.spacing m ^ 2 * ‖Dfw (C.spacing 0 : ℂ) (U.extend 1).toConfig μ (A' ν) x‖ ≤
      layerFactor β j m * α₁ m

/-- **The space of pairs of several scales** `𝔘̃^c_j(X; α̃₀, α̃₁)` (Core, `def:pair-space-layers`):
the pairs on the bonds of `X` with a real part, a form `A'` and forms of the second entry
satisfying the conditions of `IsLayerPairRep`, with the numbers `β_d`, `B_r`, `β` of `P`. -/
def layerPairSpace [NeZero N] {C : CubeSystem} {G : GaugeGroup N} (P : PairSpaceParams N C G)
    (Ω : ℕ → Finset (Site C.size)) (j : ℕ) (X : Finset (Site C.size)) (α₀ α₁ : ℕ → ℝ) :
    Set (PairOn N X) :=
  {q | ∃ U A' F, IsLayerPairRep C G P.βd P.Br P.β Ω j α₀ α₁ q U A' F}

section LayerPairSpaceAPI

variable {C : CubeSystem} {G : GaugeGroup N} {βd Br β : ℝ}
  {Ω : ℕ → Finset (Site C.size)}
  {j : ℕ} {X Y : Finset (Site C.size)} {α₀ α₁ α₀' α₁' : ℕ → ℝ} {q : PairOn N X}
  {U : SupportField G X} {A' : Form1 N C.size} {F : SecondEntryForms N C.size}

variable [NeZero N] {P : PairSpaceParams N C G} in
theorem mem_layerPairSpace :
    q ∈ layerPairSpace P Ω j X α₀ α₁ ↔
      ∃ U A' F, IsLayerPairRep C G P.βd P.Br P.β Ω j α₀ α₁ q U A' F :=
  Iff.rfl

/-- The conditions weaken as the radii grow, for `β ≤ 1` and `B_r ≥ 0` (Core,
`def:pair-space-layers`). -/
theorem IsLayerPairRep.mono (h : IsLayerPairRep C G βd Br β Ω j α₀ α₁ q U A' F) (hβ : β ≤ 1)
    (hBr : 0 ≤ Br) (h₀ : ∀ m ≤ j, α₀ m ≤ α₀' m) (h₁ : ∀ m ≤ j, α₁ m ≤ α₁' m) :
    IsLayerPairRep C G βd Br β Ω j α₀' α₁' q U A' F where
  eq := h.eq
  forms := h.forms
  J_mem := h.J_mem
  plaq_le m hm p hp hx := (h.plaq_le m hm p hp hx).trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h₀ m hm) (layerFactor_nonneg hβ j m)) (sq_nonneg _)
  plaq_pair_le m hm x μ ν hμν hp hx := (h.plaq_pair_le m hm x μ ν hμν hp hx).trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h₀ m hm) (layerFactor_nonneg hβ j m)) (sq_nonneg _)
  size m hm := (h.size m hm).mono_const <|
    mul_le_mul_of_nonneg_left (h₀ m hm) (layerFactor_nonneg hβ j m)
  box_class m hm B hB := (h.box_class m hm B hB).mono_const <|
    mul_le_mul_of_nonneg_left (h₀ m hm.le) (boxFactor_nonneg C B m hBr)
  box_top B hB hΩ := (h.box_top B hB hΩ).mono_const <|
    mul_le_mul_of_nonneg_left (h₀ j le_rfl) (boxFactor_nonneg C B j hBr)
  form_mem := h.form_mem
  form_le m hm b hb hx := (h.form_le m hm b hb hx).trans <|
    mul_le_mul_of_nonneg_left (h₁ m hm) (layerFactor_nonneg hβ j m)
  grad_le m hm x hx μ ν hp := (h.grad_le m hm x hx μ ν hp).trans <|
    mul_le_mul_of_nonneg_left (h₁ m hm) (layerFactor_nonneg hβ j m)

variable [NeZero N] {P : PairSpaceParams N C G} in
/-- **The spaces of several scales increase with the radii** (Core, `def:pair-space-layers`). -/
theorem layerPairSpace_mono (h₀ : ∀ m ≤ j, α₀ m ≤ α₀' m) (h₁ : ∀ m ≤ j, α₁ m ≤ α₁' m) :
    layerPairSpace P Ω j X α₀ α₁ ⊆ layerPairSpace P Ω j X α₀' α₁' :=
  fun _ ⟨U, A', F, h⟩ ↦ ⟨U, A', F, h.mono P.β_lt_one.le P.Br_nonneg h₀ h₁⟩

/-- **Restriction** (Core, `def:pair-space-layers`, `lem:restriction`): the restriction to `Y ⊆ X`
of a representative is a representative on `Y`, with the restricted real part and the same forms;
the layers of `Y` lie in those of `X`. -/
theorem IsLayerPairRep.restrict (h : IsLayerPairRep C G βd Br β Ω j α₀ α₁ q U A' F)
    (hY : Y ⊆ X) (hj : j ≤ C.k) :
    IsLayerPairRep C G βd Br β Ω j α₀ α₁ (q.restrict hY) (SupportField.restrict Y (U.extend 1))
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
      plaq_le := fun m hm p hp hx ↦ ?_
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
  · rw [SupportField.plaqDev_extend_congr 1 (U.extend 1) _ hp, SupportField.extend_restrict]
    exact h.plaq_le m hm p (plaquettesIn_mono hY hp) (hL m hx)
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
theorem IsLayerPairRep.isPairSpaceRep_of_subset (h : IsLayerPairRep C G βd Br β Ω j α₀ α₁ q U A' F)
    (hX : X ⊆ Ω j)
    (hbox : ∀ B : CoverBox, B.IsUnionOfCubes (C.L ^ (C.eM + j)) →
      B.side ≤ 20 * C.L * C.M * C.L ^ j → (∀ z ∈ B.sites, ofs 0 z ∈ X) →
      HasGaugeOn G (C.spacing 0) (U.extend 1).toConfig B.sites (C.spacing j)
        (B.side * C.spacing 0 / C.spacing j * Br * α₀ j)) :
    IsPairSpaceRep C G βd Br j (α₀ j) (α₁ j) (α₀ j) q U A' := by
  have hXΩ : X ∩ Ω j = X := inter_eq_left.2 hX
  have hL : ∀ x ∈ X, x ∈ layerOf Ω j X j := fun x hx ↦ by rwa [layerOf_self, hXΩ]
  have hpX : ∀ p ∈ plaquettesIn X, p.1 ∈ layerOf Ω j X j := fun p hp ↦
    hL _ ((mem_plaquettesIn.1 hp).2 (mem_plaqCorners_self _ _ _))
  refine
    { eq := h.eq
      plaq_le := fun p hp ↦ by simpa using h.plaq_le j le_rfl p hp (hpX p hp)
      box := hbox
      form_mem := h.form_mem
      form_le := fun b hb ↦ by
        simpa using h.form_le j le_rfl b hb (hL _ (mem_bondsIn.1 hb).1)
      grad_le := fun x μ ν hp ↦ by
        simpa using h.grad_le j le_rfl x (hL _ (hp (mem_plaqCorners_self _ _ _))) μ ν hp
      plaq_pair_le := fun x μ ν hμν hp ↦ by
        simpa using h.plaq_pair_le j le_rfl x μ ν hμν hp (hL _ (hp (mem_plaqCorners_self _ _ _)))
      J_mem := h.J_mem
      size := ⟨F, h.forms, by simpa [hXΩ] using h.size j le_rfl⟩ }

/-- The trivial pair with the real part `1`, `A' = 0` and the zero forms satisfies the conditions
of `def:pair-space-layers` for nonnegative radii, `β ≤ 1` and `B_r ≥ 0`. -/
theorem isLayerPairRep_trivial (hβ : β ≤ 1) (hBr : 0 ≤ Br) (h₀ : ∀ m ≤ j, 0 ≤ α₀ m)
    (h₁ : ∀ m ≤ j, 0 ≤ α₁ m) :
    IsLayerPairRep C G βd Br β Ω j α₀ α₁ (PairOn.trivial : PairOn N X) 1 0 0 := by
  have hc := SupportField.toConfig_extend_one_one (G := G) (D := X)
  have hp : ∀ p : Site C.size × Fin 4 × Fin 4,
      hs (((plaq (1 : Config N C.size) p.2.1 p.2.2 p.1 : GLN) : Mat) - 1) = 0 := fun _ ↦ by
    simp [hs, hs2, ntr]
  have hr : ∀ m ≤ j, 0 ≤ layerFactor β j m * α₀ m * (C.spacing 0 / C.spacing m) ^ 2 :=
    fun m hm ↦ mul_nonneg (mul_nonneg (layerFactor_nonneg hβ j m) (h₀ m hm)) (sq_nonneg _)
  have hJ : (PairOn.trivial : PairOn N X).J = 0 := rfl
  refine
    { eq := fun b ↦ ?_
      forms := by rw [hJ]; exact SecondEntryForms.isFormOf_zero G _ _ X
      J_mem := fun _ ↦ GaugeGroup.lie_subset_lieC G.zero_mem_lie
      plaq_le := fun m hm p _ _ ↦ by rw [coe_plaqDev, hc, hp]; exact hr m hm
      plaq_pair_le := fun m hm x μ ν _ _ _ ↦ by
        rw [PairOn.toConfig_trivial, hp (x, μ, ν)]; exact hr m hm
      size := fun m hm ↦ SecondEntryForms.IsOfSizeOn.zero _ _ _ _ _
        (mul_nonneg (layerFactor_nonneg hβ j m) (h₀ m hm))
      box_class := fun m hm B _ ↦ by
        rw [hc]; exact HasGaugeOn.one (mul_nonneg (boxFactor_nonneg C B m hBr) (h₀ m hm.le))
      box_top := fun B _ _ ↦ by
        rw [hc]; exact HasGaugeOn.one (mul_nonneg (boxFactor_nonneg C B j hBr) (h₀ j le_rfl))
      form_mem := fun _ _ ↦ GaugeGroup.lie_subset_lieC G.zero_mem_lie
      form_le := fun m hm _ _ _ ↦ by
        simpa using mul_nonneg (layerFactor_nonneg hβ j m) (h₁ m hm)
      grad_le := fun m hm x _ μ ν _ ↦ by
        simpa [Dfw, Ad] using mul_nonneg (layerFactor_nonneg hβ j m) (h₁ m hm) }
  ext1
  simp

variable [NeZero N] {P : PairSpaceParams N C G} in
/-- **The trivial pair lies in the space of several scales** for nonnegative radii (Core,
`def:pair-space-layers`; `def:other-terms`(ii): the domains of the boundary terms contain it). -/
theorem PairOn.trivial_mem_layerPairSpace (h₀ : ∀ m ≤ j, 0 ≤ α₀ m) (h₁ : ∀ m ≤ j, 0 ≤ α₁ m) :
    (PairOn.trivial : PairOn N X) ∈ layerPairSpace P Ω j X α₀ α₁ :=
  ⟨1, 0, 0, isLayerPairRep_trivial P.β_lt_one.le P.Br_nonneg h₀ h₁⟩

end LayerPairSpaceAPI

end WilsonLoop

end CoreLean
