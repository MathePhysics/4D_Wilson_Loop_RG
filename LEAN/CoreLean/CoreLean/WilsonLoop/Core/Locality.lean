import CoreLean.AverageLocality
import CoreLean.DivergenceConversion
import CoreLean.LatticePaths
import CoreLean.WilsonLoop.Core.Pairs

/-!
# Locality on a set of sites — configurations which agree on the bonds of a set

The conditions of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) on a pair on a domain `X`
read the configuration on the bonds of `X` only: the plaquettes of `X`, the differences at the
bonds and interior bonds of `X`, and the transports along the shortest paths between nearby sites
of `X` (`def:local-divergence-form`, `def:pair-space`).  This file collects these locality facts.

## Main definitions

* `CoreLean.WilsonLoop.EqOnBondsIn X U U'`: the configurations agree on the bonds of `X`.
* `CoreLean.WilsonLoop.boxHull P`: the smallest rectangular box containing `P`.
* `CoreLean.WilsonLoop.displacement x x'`: the integer vector from `x` to `x'` with the
  coordinates of least absolute value.

## Main statements

* `CoreLean.Transports.IsShortest.mem_of_forall_boxHull`: a shortest path from `x` to `x'` runs in
  every set which contains the image of the box hull of `{0, x' - x}`, when `4|x - x'|₁` is less
  than the period.
* `CoreLean.WilsonLoop.Config.hol_congr`, `plaq_congr_of_bondsIn`, `Ds2_congr`, `D0_congr`,
  `Dfw_congr`: transports, plaquettes and differences read the configuration on the bonds of `X`.
* `CoreLean.WilsonLoop.boxHull_pair`: the box hull of two points is their order interval;
  `CoreLean.LatticePaths.inBox_iff_mem_Icc` relates upstream's boxes to order intervals.
-/

open Finset Matrix

open scoped Pointwise

noncomputable section

namespace CoreLean

variable {N n : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open Blocks Transports LatticePaths

/-! ### Configurations which agree on the bonds of a set -/

/-- **Two configurations agree on the bonds of `X`**: on the positive bonds with both ends in
`X`. -/
def EqOnBondsIn [NeZero n] (X : Finset (Site n)) (U U' : Config N n) : Prop :=
  ∀ b ∈ bondsIn X, U b.1 b.2 = U' b.1 b.2

namespace EqOnBondsIn

variable [NeZero n] {X Y : Finset (Site n)} {U U' U'' : Config N n}

@[refl]
theorem refl (X : Finset (Site n)) (U : Config N n) : EqOnBondsIn X U U := fun _ _ ↦ rfl

@[symm]
theorem symm (h : EqOnBondsIn X U U') : EqOnBondsIn X U' U := fun b hb ↦ (h b hb).symm

theorem trans (h : EqOnBondsIn X U U') (h' : EqOnBondsIn X U' U'') : EqOnBondsIn X U U'' :=
  fun b hb ↦ (h b hb).trans (h' b hb)

/-- Agreement on the bonds of `X` gives agreement on the bonds of every smaller set. -/
theorem mono (h : EqOnBondsIn X U U') (hY : Y ⊆ X) : EqOnBondsIn Y U U' :=
  fun b hb ↦ h b (bondsIn_mono hY hb)

end EqOnBondsIn

/-! ### Boxes and displacements -/

/-- **The smallest rectangular box containing `P`**: the points each of whose coordinates lies
between the same coordinates of two points of `P`.  For two points it is the order interval
`Set.uIcc p q` (`boxHull_pair`); in `ℤ⁴` it is a box `LatticePaths.InBox` (`inBox_iff_mem_Icc`). -/
def boxHull {ι α : Type*} [Preorder α] (P : Set (ι → α)) : Set (ι → α) :=
  {z | ∀ ν, ∃ p ∈ P, ∃ p' ∈ P, p ν ≤ z ν ∧ z ν ≤ p' ν}

section BoxHull

variable {ι α : Type*}

theorem subset_boxHull [Preorder α] (P : Set (ι → α)) : P ⊆ boxHull P :=
  fun z hz _ ↦ ⟨z, hz, z, hz, le_rfl, le_rfl⟩

theorem boxHull_mono [Preorder α] {P Q : Set (ι → α)} (h : P ⊆ Q) : boxHull P ⊆ boxHull Q :=
  fun _ hz ν ↦ let ⟨p, hp, p', hp', h1, h2⟩ := hz ν; ⟨p, h hp, p', h hp', h1, h2⟩

theorem mem_boxHull_iff [Preorder α] {P : Set (ι → α)} {z : ι → α} :
    z ∈ boxHull P ↔ ∀ ν, (∃ p ∈ P, p ν ≤ z ν) ∧ ∃ p ∈ P, z ν ≤ p ν :=
  forall_congr' fun _ ↦
    ⟨fun ⟨p, hp, p', hp', h, h'⟩ ↦ ⟨⟨p, hp, h⟩, p', hp', h'⟩,
      fun ⟨⟨p, hp, h⟩, p', hp', h'⟩ ↦ ⟨p, hp, p', hp', h, h'⟩⟩

/-- The box hull of two points is their order interval `[p ⊓ q, p ⊔ q]`. -/
theorem boxHull_pair [LinearOrder α] (p q : ι → α) : boxHull {p, q} = Set.uIcc p q := by
  ext z
  simp only [mem_boxHull_iff, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
    exists_eq_left, Set.uIcc, Set.mem_Icc, Pi.le_def, Pi.inf_apply, Pi.sup_apply, inf_le_iff,
    le_sup_iff, forall_and]

end BoxHull

/-- The boxes of upstream's `CoreLean.LatticePaths.InBox` are the order intervals of `ℤ⁴`. -/
theorem _root_.CoreLean.LatticePaths.inBox_iff_mem_Icc {lo hi m : Fin 4 → ℤ} :
    LatticePaths.InBox lo hi m ↔ m ∈ Set.Icc lo hi := by
  simp only [LatticePaths.InBox, Set.mem_Icc, Pi.le_def, forall_and]

/-- **The displacement from `x` to `x'`**: the integer vector whose coordinates are the
representatives of `x'_ν - x_ν` of least absolute value (`ZMod.valMinAbs`), so that
`x' = x + δ` (`ofs_displacement`) and `|δ|₁ = |x - x'|₁` (`natAbs_displacement`). -/
def displacement (x x' : Site n) : Fin 4 → ℤ := fun ν ↦ (x' ν - x ν).valMinAbs

@[simp]
theorem ofs_displacement (x x' : Site n) : ofs x (displacement x x') = x' := by
  funext ν
  simp [ofs, displacement, ZMod.coe_valMinAbs]

@[simp]
theorem displacement_self (x : Site n) : displacement x x = 0 := by
  funext ν
  simp [displacement]

variable [NeZero n]

theorem natAbs_displacement (x x' : Site n) (ν : Fin 4) :
    (displacement x x' ν).natAbs = cd (x ν - x' ν) := by
  rw [cd_sub_comm]
  rfl

/-- **A site between `x` and `x'` lies in the interval of their displacement**: if
`|x - p|₁ + |p - x'|₁ = |x - x'|₁` and `4|x - x'|₁ < n`, then the displacement from `x` to `p` lies
between `0` and the displacement from `x` to `x'` in every coordinate. -/
theorem displacement_mem_uIcc {x p x' : Site n} (h : d1 x p + d1 p x' = d1 x x')
    (hn : 4 * d1 x x' < n) : displacement x p ∈ Set.uIcc 0 (displacement x x') := by
  rw [← boxHull_pair, mem_boxHull_iff]
  intro ν
  have hc := coord_between h ν
  have ht := natAbs_displacement x p ν
  have hδ := natAbs_displacement x x' ν
  have hδle : (displacement x x' ν).natAbs ≤ d1 x x' := hδ ▸ cd_le_d1 x x' ν
  have he : p ν - x' ν =
      ((displacement x p ν - displacement x x' ν : ℤ) : ZMod n) := by
    simp only [displacement, Int.cast_sub, ZMod.coe_valMinAbs]
    ring
  have hcd : cd (p ν - x' ν) = (displacement x p ν - displacement x x' ν).natAbs := by
    rw [he]
    exact cd_intCast_eq (by omega)
  rw [hcd, ← ht, ← hδ] at hc
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
    Pi.zero_apply]
  omega

/-- **A shortest path runs in the box of its ends**: if `4|x - x'|₁ < n` and every point of the box
hull of a set `P ∋ 0, x' - x` is mapped into `X`, then every bond of a shortest path from `x` to
`x'` has both ends in `X`. -/
theorem _root_.CoreLean.Transports.IsShortest.mem_of_forall_boxHull {x x' : Site n}
    {γ : List (Bond n)} (hγ : IsShortest x x' γ) (hn : 4 * d1 x x' < n) {P : Set (Fin 4 → ℤ)}
    (h0 : 0 ∈ P) (hδ : displacement x x' ∈ P) {X : Finset (Site n)}
    (hX : ∀ z ∈ boxHull P, ofs x z ∈ X) :
    ∀ b ∈ γ, b.site ∈ X ∧ b.plus ∈ X := by
  have key : ∀ p, d1 x p + d1 p x' = d1 x x' → p ∈ X := fun p hp ↦ by
    rw [← ofs_displacement x p]
    refine hX _ (boxHull_mono (P := {0, displacement x x'}) ?_ ?_)
    · simp [Set.insert_subset_iff, h0, hδ]
    · rw [boxHull_pair]
      exact displacement_mem_uIcc hp hn
  exact fun b hb ↦ ⟨key _ (between_of_shortest hγ b hb).1, key _ (between_of_shortest hγ b hb).2⟩

/-- The value of a configuration on a bond whose ends lie in `X` is read on the bonds of `X`. -/
theorem Config.val_congr {U U' : Config N n} {X : Finset (Site n)}
    (h : EqOnBondsIn X U U') {b : Bond n} (hs : b.site ∈ X)
    (hp : b.plus ∈ X) : U.val b = U'.val b := by
  obtain ⟨x, μ, s⟩ := b
  cases s
  · simp only [Bond.plus, Bool.false_eq_true, ↓reduceIte] at hp
    simp only [Config.val, Bool.false_eq_true, ↓reduceIte]
    rw [h (μ, x - unit n μ) (mem_bondsIn.2 ⟨hp, by simpa using hs⟩)]
  · simp only [Bond.plus, ↓reduceIte] at hp
    simp only [Config.val, ↓reduceIte]
    rw [h (μ, x) (mem_bondsIn.2 ⟨hs, hp⟩)]

/-- The transport along a path in `X` is read on the bonds of `X` (upstream's
`CoreLean.StraightExtension.hol_congr_of`, for the bonds of a path in `X`). -/
theorem Config.hol_congr {U U' : Config N n} {X : Finset (Site n)} (h : EqOnBondsIn X U U')
    {γ : List (Bond n)} (hγ : ∀ b ∈ γ, b.site ∈ X ∧ b.plus ∈ X) : U.hol γ = U'.hol γ :=
  StraightExtension.hol_congr_of γ fun b hb ↦ Config.val_congr h (hγ b hb).1 (hγ b hb).2

/-! ### Plaquettes and differences on a set -/

/-- `D^*_U K` at an interior bond of `X` reads `U` on the bonds of `X` only: the values of `U` on
the bonds `(x - e_ν, x)` of the plaquettes `p_{νμ}(x - e_ν)`. -/
theorem Ds2_congr (a : ℂ) {U U' : Config N n} {X : Finset (Site n)}
    (hU : EqOnBondsIn X U U') (K : Form2 N n) {b : Fin 4 × Site n}
    (hb : b ∈ innerBondsIn X) : Ds2 a U K b.1 b.2 = Ds2 a U' K b.1 b.2 := by
  simp only [Ds2]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  split_ifs with hν
  · obtain ⟨h0, h1, -, -⟩ := plaqCorners_subset_iff.1 (mem_innerBondsIn.1 hb ν hν).2
    simp only [Dbw, Config.val, Bool.false_eq_true, ↓reduceIte]
    rw [hU (ν, b.2 - unit n ν) (mem_bondsIn.2 ⟨h0, h1⟩)]
  · rfl

/-- `D_U ψ` at a bond of `X` reads `U` at that bond only. -/
theorem D0_congr (a : ℂ) {U U' : Config N n} {X : Finset (Site n)}
    (hU : EqOnBondsIn X U U') (ψ : Form0 N n) {b : Fin 4 × Site n}
    (hb : b ∈ bondsIn X) : D0 a U ψ b.1 b.2 = D0 a U' ψ b.1 b.2 := by
  simp only [D0, Dfw, hU b hb]

/-- The holonomy of a plaquette of `X` reads the configuration on the bonds of `X` only. -/
theorem plaq_congr_of_bondsIn {U U' : Config N n} {X : Finset (Site n)} (h : EqOnBondsIn X U U')
    {x : Site n} {μ ν : Fin 4} (hp : plaqCorners x μ ν ⊆ X) : plaq U μ ν x = plaq U' μ ν x := by
  obtain ⟨hx, hxμ, hxν, hxμν⟩ := plaqCorners_subset_iff.1 hp
  have hxνμ : x + unit n ν + unit n μ ∈ X := by rwa [add_right_comm]
  rw [plaq_eq, plaq_eq, h (μ, x) (mem_bondsIn.2 ⟨hx, hxμ⟩),
    h (ν, x + unit n μ) (mem_bondsIn.2 ⟨hxμ, hxμν⟩),
    h (μ, x + unit n ν) (mem_bondsIn.2 ⟨hxν, hxνμ⟩), h (ν, x) (mem_bondsIn.2 ⟨hx, hxν⟩)]

/-- The forward difference `D_{U,μ} f(x)` at a bond of `X` reads `U` at that bond only. -/
theorem Dfw_congr (a : ℂ) {U U' : Config N n} {X : Finset (Site n)} (hU : EqOnBondsIn X U U')
    (μ : Fin 4) (f : Form0 N n) {x : Site n} (hx : x ∈ X) (hxμ : x + unit n μ ∈ X) :
    Dfw a U μ f x = Dfw a U' μ f x := by
  simp only [Dfw, hU (μ, x) (mem_bondsIn.2 ⟨hx, hxμ⟩)]

/-! ### Bonds of the covering space -/

/-- The lift of the bond `(z, z + e_μ)` of the covering space is the bond `(proj z, proj z + e_μ)`
of the torus. -/
theorem ofs_add_single_one (z : Fin 4 → ℤ) (μ : Fin 4) :
    ofs (0 : Site n) (z + Pi.single μ 1) = ofs 0 z + unit n μ := by
  rw [ofs_add_single, one_smul]

/-- A bond of the covering space whose ends project into `X` projects to a bond of `X`. -/
theorem mem_bondsIn_ofs {X : Finset (Site n)} {z : Fin 4 → ℤ} {μ : Fin 4} (hz : ofs 0 z ∈ X)
    (hz' : ofs 0 (z + Pi.single μ 1) ∈ X) : (μ, ofs (0 : Site n) z) ∈ bondsIn X :=
  mem_bondsIn.2 ⟨hz, by rwa [← ofs_add_single_one]⟩

end WilsonLoop

end CoreLean
