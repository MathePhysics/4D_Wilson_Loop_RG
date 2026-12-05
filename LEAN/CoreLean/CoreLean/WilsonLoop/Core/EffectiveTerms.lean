import CoreLean.WilsonLoop.Core.LinearSize
import CoreLean.WilsonLoop.Core.PairFamilies
import CoreLean.WilsonLoop.Core.SiteSets

/-!
# The terms of an effective action: regular terms, `𝐑`-terms, boundary terms and relic terms

An effective action of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:density`,
`eq:density`; [WL] `eq:effective-action`) is a sum of local terms, each a function of pairs on a
localisation domain `X ∈ 𝐃_j` of some scale `j`.  This file defines the kinds of families of
terms as *data*, functions of pairs, and their properties as Prop-valued predicates on the
families:

* a **family of regular terms** at scale `j` (Core, `def:regular-terms`): functions
  `𝐄(X, ·, z)`, `X ∈ 𝐃_j`, `z ∈ T^{(j)} ∩ X`, holomorphic on the spaces `𝔘^c_j(X; α₀, α₁)`, gauge
  invariant, bounded by `E₀ e^{-κ d_j(X)}` and covariant under the translations of the grid; the
  families of the second kind `𝐄^{(j)}_c` have the same properties on the pairs `𝔓_j(X)` of the
  constructions, with holomorphy along the families of the constructions (Core,
  `def:derived-terms`);
* a **family of `𝐑`-terms** at scale `j` (Core, `def:other-terms`(i)): a width `w ∈ {0, 3}` and
  functions `𝐑(X, ·)` on a domain of pairs on `X^{∼w}`, holomorphic along its families, invariant
  under the complex gauge transformations, bounded by `ϱ_j e^{-κ d_j(X)}` ([WL] `eq:r-bound`),
  and covariant under the translations of the grid `𝗋_j`;
* a **family of boundary terms** at scale `j` (Core, `def:other-terms`(ii)): functions
  `𝐁(X, q, F, p, r, h)` of a pair `q` on the support `X^♮`, of the fluctuation fields `F` of the
  label, of the pending variables `p` of its relic regions, of a rotation `r` and of a boundary
  field `h = (h_i)_{i ≤ j}`, defined at the admissible rotations and boundary fields
  (`eq:rotation-bound`, `eq:boundary-field-bound`), holomorphic jointly in `(q, r, h)`, invariant
  under the simultaneous gauge transformations, bounded by `B₀ e^{-κ d_j(X)}`;
* a **relic term** (Core, `def:other-terms`(iii)): a boundary term at the domain of one marked
  cube with every property of a boundary term except the bound, real and bounded above at real
  arguments, with differences bounded by `B₀ 𝒩_X` along the families of the constructions.

The reality of the terms at the real pairs of their domains, on which the positivity of the
densities rests (ledger #80), is the predicate `PairOn.IsRealOn` and its versions for the
families.  The Core calls a rotation `g`; it is `r` here, the letter `π` being the grid `π_j`.

## Main definitions

* `CoreLean.WilsonLoop.CubeGrid.pointsIn`: `T^{(j)} ∩ S`, the points of a lattice in a set.
* `CoreLean.WilsonLoop.FitsHalfTorus`: a set of sites is the projection of a set which lies in a
  cube of a side of less than half the period (Core, `def:regular-terms`(v)).
* `CoreLean.WilsonLoop.PairSets N π`: a set of pairs on every union of cubes of the grid `π`, the
  place of the spaces `𝔘^c_j(X; α₀, α₁)` (Core, `def:pair-space`) and of the sets `𝔓_j(X)` (Core,
  `def:derived-terms`).
* `CoreLean.WilsonLoop.RegularFamily`, with `IsRegular` (Core, `def:regular-terms`),
  `IsRegularAlong` (Core, `def:derived-terms`) and `RegularFamily.sumIn` (Core,
  `eq:regular-sum`).
* `CoreLean.WilsonLoop.RTermFamily`, with `IsRTermFamily` (Core, `def:other-terms`(i)).
* `CoreLean.WilsonLoop.ScaleForms`, `CoreLean.WilsonLoop.BoundaryRadii`,
  `CoreLean.WilsonLoop.BoundaryFamily`, with `IsBoundaryShape`, `IsBoundaryFamily` (Core,
  `def:other-terms`(ii)) and `IsRelicTerm` (Core, `def:other-terms`(iii)).

## Main results

* `CoreLean.WilsonLoop.RegularFamily.IsRegular.isRegularAlong`: a family of regular terms is a
  family of regular terms on the pairs of the constructions, for every family of sets inside its
  spaces and every class of families (Core, the remark after `def:derived-terms`).

## Implementation notes

* **The spaces of pairs are parameters** (ledger #89, tentative).  The properties of the families
  are stated relative to a family `𝔘 : PairSets N π` of sets of pairs.  The Core's spaces
  `𝔘^c_j(X; α₀, α₁)` (`def:pair-space`) use the second entries in local divergence form
  (`def:local-divergence-form`) and the derived configurations `U_{m,Z}(𝐔; U)`
  (`def:derived-minimiser`); the sets `𝔈_j(X; θρ)` of the constructions
  (`def:evaluation-pairs`) use the chains of the `𝐑`-operation.  These are defined in later
  pull requests.  For the families of `def:derived-terms`, which the Core requires at the domains
  which are interior for a label only, the sets `𝔓 X` of the other domains are empty.
* The functions of the families are total functions of the pairs on the relevant set of sites;
  only their values on the domains enter.  The families are given for all unions of cubes of the
  grid; the properties are required at the localisation domains
  (`CoreLean.WilsonLoop.Cubes.domains`), for the boundary terms at a set `𝒟` of domains (those
  which meet `Ω_j` and `Z_j^∼`, given by the label).
* The translations of the grid `π_j` are those by the centres `π.centre u` of its cubes, the
  vectors whose coordinates are multiples of the side (`CubeGrid.mem_range_centre_iff`); the
  translate of a domain `X` is `u +ᵥ X`, and the transport of a pair is `PairOn.translate`
  (`CubeGrid.unionSites_vadd`).
* The rotation `r` of a boundary term is an argument of its own: the term `𝐁(X, q, F, p, r, h)`
  is the Core's `𝐁(X, q, Ad_r F, h)` with the pending variables `p`, and the invariance reads
  `𝐁(X, q^u, F, p, u r, Ad_u h) = 𝐁(X, q, F, p, r, h)`.  The fields of each scale are `1`-forms on
  the fine lattice (`ScaleForms`), a bond `(x, x + a_i e_μ)` of `T^{(i)}` being recorded at its
  first site `x` and its direction `μ`.  The boundary fields of the scales `1 ≤ i ≤ j` are indexed
  by `Fin j` (`h i` is `h_{i+1}`), with the value `0` off the bonds of `𝖲_{i+1}` in `X^♮`, so
  that they form a finite-dimensional space in which the holomorphy is stated.
-/

open Finset

open scoped Matrix.Norms.L2Operator Pointwise

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Points of a lattice in a set, and small sets -/

namespace CubeGrid

/-- The points of the lattice of the cells of the grid `c` in the set `S` of fine sites: the
indices of the cells whose centres lie in `S` (`T^{(j)} ∩ S` for the grid `π^1_j` of the cells of
`T^{(j)}`). -/
def pointsIn (c : CubeGrid n) (S : Finset (Site n)) : Finset c.Idx :=
  univ.filter fun z ↦ c.centre z ∈ S

@[simp]
theorem mem_pointsIn {c : CubeGrid n} {S : Finset (Site n)} {z : c.Idx} :
    z ∈ c.pointsIn S ↔ c.centre z ∈ S := by
  simp [pointsIn]

theorem pointsIn_mono {c : CubeGrid n} {S S' : Finset (Site n)} (h : S ⊆ S') :
    c.pointsIn S ⊆ c.pointsIn S' :=
  fun _ hz ↦ mem_pointsIn.2 (h (mem_pointsIn.1 hz))

end CubeGrid

/-- **The set is the image, under the projection onto the torus, of a set which lies in a cube of
a side of less than half the period** (Core, `def:regular-terms`(v), `def:other-terms`(i)): its
sites lie in a box `x + [0, d]⁴` of the lattice with `2d < n`. -/
def FitsHalfTorus (S : Finset (Site n)) : Prop :=
  ∃ (x : Site n) (d : ℕ), 2 * d < n ∧ ∀ y ∈ S, ∀ μ, ((y - x) μ).val ≤ d

omit [NeZero n] in
theorem FitsHalfTorus.mono {S S' : Finset (Site n)} (h : FitsHalfTorus S') (hS : S ⊆ S') :
    FitsHalfTorus S := by
  obtain ⟨x, d, hd, hS'⟩ := h
  exact ⟨x, d, hd, fun y hy ↦ hS' y (hS hy)⟩

/-! ### Real values at the real pairs of a set -/

namespace PairOn

variable {X : Finset (Site n)}

/-- **The function takes real values at the real pairs of the set `D`** (ledger #80): at the
pairs of `D` with values in `G × 𝔤`.  The Core asserts this of the terms it constructs, case by
case (`thm:step-density`, `thm:collected-step` and the proofs in `sec:small-field`; the relic
terms in `def:other-terms`(iii)), and the positivity of the densities rests on it. -/
def IsRealOn (G : GaugeGroup N) (D : Set (PairOn N X)) (f : PairOn N X → ℂ) : Prop :=
  ∀ q ∈ D, q.IsReal G → (f q).im = 0

theorem IsRealOn.mono {G : GaugeGroup N} {D D' : Set (PairOn N X)} {f : PairOn N X → ℂ}
    (hf : IsRealOn G D f) (h : D' ⊆ D) : IsRealOn G D' f :=
  fun q hq ↦ hf q (h hq)

end PairOn

/-! ### Regular terms -/

variable (N) in
/-- **A family of sets of pairs on the unions of cubes of the grid `π`**: the spaces
`𝔘^c_j(X; α₀, α₁)` of Core `def:pair-space`, or the sets `𝔓_j(X)` of the pairs of the
constructions of Core `def:derived-terms`, `π = π_j`.  The properties of the families of terms
are stated relative to such a family (see the module docstring). -/
abbrev PairSets (π : CubeGrid n) := (X : Finset π.Idx) → Set (PairOn N (π.unionSites X))

variable (N) in
/-- **A family of regular terms at a scale** (Core, `def:regular-terms`): a function
`𝐄(X, ·, z)` of the pairs on the bonds of `X`, for every union `X` of cubes of the grid `π = π_j`
and every point `z` of the lattice of the cells of `c` (the grid `π^1_j` of the cells of
`T^{(j)}`).  The Core requires the family at the domains `X ∈ 𝐃_j` and the points
`z ∈ T^{(j)} ∩ X` (`RegularFamily.IsRegular`). -/
structure RegularFamily (π c : CubeGrid n) where
  /-- The term `𝐄(X, q, z)`. -/
  toFun : (X : Finset π.Idx) → PairOn N (π.unionSites X) → c.Idx → ℂ

namespace RegularFamily

variable {π c : CubeGrid n}

instance : CoeFun (RegularFamily N π c)
    fun _ ↦ (X : Finset π.Idx) → PairOn N (π.unionSites X) → c.Idx → ℂ :=
  ⟨RegularFamily.toFun⟩

variable (E : RegularFamily N π c) (G : GaugeGroup N)

/-- **The covariance of the terms under the translations of the grid on the sets `𝔘`** (Core,
`def:regular-terms`(v), `def:derived-terms`(v)): for a domain `X ∈ 𝐃_j` which is the projection
of a set in a cube of a side of less than half the period, a translation `r` by a vector `π.centre
u` of the grid, a point `z ∈ T^{(j)} ∩ X` and its translate `z'`, and a pair `q ∈ 𝔘 X` with
`r_* q ∈ 𝔘 (rX)`, `𝐄(rX, r_* q, rz) = 𝐄(X, q, z)`. -/
def TranslationCovariant (𝔘 : PairSets N π) : Prop :=
  ∀ X ∈ Cubes.domains π.num, FitsHalfTorus (π.unionSites X) → ∀ (u : π.Idx),
    ∀ z ∈ c.pointsIn (π.unionSites X), ∀ z' : c.Idx, c.centre z' = π.centre u + c.centre z →
      ∀ q ∈ 𝔘 X, q.translate (π.centre u) (π.unionSites_vadd u X) ∈ 𝔘 (u +ᵥ X) →
        E (u +ᵥ X) (q.translate (π.centre u) (π.unionSites_vadd u X)) z' = E X q z

/-- **A family of regular terms with the bound `E₀ e^{-κ d_j(X)}` on the spaces `𝔘`** (Core,
`def:regular-terms`): at every domain `X ∈ 𝐃_j` and every point `z ∈ T^{(j)} ∩ X`, the term is
(i) holomorphic on the set `𝔘 X`, (ii) invariant under the gauge transformations with values in
`G`, (iii) bounded there by `E₀ e^{-κ d_j(X)}`, with the linear size `d_j(X)`, and (v) covariant
under the translations of the grid.  The spaces of the Core are `𝔘 X = 𝔘^c_j(X; α₀, α₁)`.

Partial: Core clauses (iv) (the covariance of the sums under the isometries of the torus at the
minimal configurations, which needs the minimisers) and (vi) (the covariance under the signed
permutations of the coordinates, which needs the transport of `def:grid-maps`(iii)) are not yet
stated (ledger #85). -/
structure IsRegular (𝔘 : PairSets N π) (E₀ κ : ℝ) : Prop where
  /-- (i) Locality and analyticity: holomorphic on `𝔘^c_j(X; α₀, α₁)`. -/
  holomorphicOn : ∀ X ∈ Cubes.domains π.num, ∀ z ∈ c.pointsIn (π.unionSites X),
    PairOn.HolomorphicOn G (𝔘 X) fun q ↦ E X q z
  /-- (ii) Gauge invariance under the gauge transformations with values in `G`. -/
  gauge_invariant : ∀ X ∈ Cubes.domains π.num, ∀ z ∈ c.pointsIn (π.unionSites X), ∀ q ∈ 𝔘 X,
    ∀ w : Site n → GLN, (∀ x, w x ∈ G.carrier) → E X (q.gauge w) z = E X q z
  /-- (iii) The bound `|𝐄(X, q, z)| ≤ E₀ e^{-κ d_j(X)}`. -/
  norm_le : ∀ X ∈ Cubes.domains π.num, ∀ z ∈ c.pointsIn (π.unionSites X), ∀ q ∈ 𝔘 X,
    ‖E X q z‖ ≤ E₀ * Real.exp (-κ * π.linSize X)
  /-- (v) Covariance of the terms under the translations of the grid. -/
  translationCovariant : E.TranslationCovariant 𝔘

/-- **A family of regular terms on the pairs of the constructions** (Core, `def:derived-terms`),
with the sets `𝔓 X = 𝔓_j(X)` and the classes `𝒜 X` of the families of the pairs of
`𝔈°_j(X; ρ̄)`: at every domain and point, the term is (i) holomorphic along the families of
`𝒜 X` in `𝔓 X`, (ii) equal at two pairs of `𝔓 X` which are transforms of each other by a gauge
transformation with values in `G`, (iii) bounded on `𝔓 X` by `E₀ e^{-κ d_j(X)}`, and (v)
covariant under the translations of the grid.

Partial: Core clauses (iv) and (vi) are not yet stated, as for `IsRegular` (ledger #85). -/
structure IsRegularAlong (𝒜 : (X : Finset π.Idx) → Set (PolydiscFamily (PairOn N (π.unionSites X))))
    (𝔓 : PairSets N π) (E₀ κ : ℝ) : Prop where
  /-- (i) Holomorphic along the families of the constructions in `𝔓_j(X)`. -/
  holomorphicAlong : ∀ X ∈ Cubes.domains π.num, ∀ z ∈ c.pointsIn (π.unionSites X),
    PairOn.HolomorphicAlong G (𝒜 X) (𝔓 X) fun q ↦ E X q z
  /-- (ii) Equal values at two pairs of `𝔓_j(X)` related by a gauge transformation with values
  in `G`. -/
  gauge_invariant : ∀ X ∈ Cubes.domains π.num, ∀ z ∈ c.pointsIn (π.unionSites X), ∀ q ∈ 𝔓 X,
    ∀ w : Site n → GLN, (∀ x, w x ∈ G.carrier) → q.gauge w ∈ 𝔓 X → E X (q.gauge w) z = E X q z
  /-- (iii) The bound `|𝐄'(X, q, z)| ≤ E'₀ e^{-κ d_j(X)}` on `𝔓_j(X)`. -/
  norm_le : ∀ X ∈ Cubes.domains π.num, ∀ z ∈ c.pointsIn (π.unionSites X), ∀ q ∈ 𝔓 X,
    ‖E X q z‖ ≤ E₀ * Real.exp (-κ * π.linSize X)
  /-- (v) Covariance of the terms under the translations of the grid. -/
  translationCovariant : E.TranslationCovariant 𝔓

variable {E G}

theorem TranslationCovariant.mono {𝔘 𝔓 : PairSets N π} (hE : E.TranslationCovariant 𝔘)
    (h𝔓 : ∀ X, 𝔓 X ⊆ 𝔘 X) : E.TranslationCovariant 𝔓 :=
  fun X hX hXs u z hz z' hz' q hq hq' ↦ hE X hX hXs u z hz z' hz' q (h𝔓 X hq) (h𝔓 _ hq')

/-- **A family of regular terms is a family of regular terms on the pairs of the constructions**
for every family of sets inside its spaces and every class of families (Core, the remark after
`def:derived-terms`: "a family of regular terms with the constants `(α₀, α₁, E'₀, κ)` is such a
family for every `ρ̄`"). -/
theorem IsRegular.isRegularAlong {𝔘 𝔓 : PairSets N π} {E₀ κ : ℝ} (hE : E.IsRegular G 𝔘 E₀ κ)
    (𝒜 : (X : Finset π.Idx) → Set (PolydiscFamily (PairOn N (π.unionSites X))))
    (h𝔓 : ∀ X, 𝔓 X ⊆ 𝔘 X) : E.IsRegularAlong G 𝒜 𝔓 E₀ κ where
  holomorphicAlong X hX z hz := ((hE.holomorphicOn X hX z hz).mono (h𝔓 X)).holomorphicAlong
  gauge_invariant X hX z hz q hq w hw _ := hE.gauge_invariant X hX z hz q (h𝔓 X hq) w hw
  norm_le X hX z hz q hq := hE.norm_le X hX z hz q (h𝔓 X hq)
  translationCovariant := hE.translationCovariant.mono h𝔓

variable (E G) in
/-- The terms of the family take real values at the real pairs of the sets `𝔘` (ledger #80). -/
def IsRealOnReal (𝔘 : PairSets N π) : Prop := ∀ X z, PairOn.IsRealOn G (𝔘 X) fun q ↦ E X q z

variable (E) in
/-- **The sum of a family of regular terms over the domains in `Λ`** at a configuration `U`
(Core, `eq:regular-sum`): `𝐄(Λ, U, z) = ∑_{X ∈ 𝐃_j, z ∈ X ⊂ Λ} 𝐄(X, (U|_X, J(U)|_X), z)`, with the
current `J(U)` of `U` on the torus at the spacing `a`. -/
def sumIn (a : ℂ) (hG : G.LieInput) (Λ : Finset (Site n)) (U : Config N n) (z : c.Idx) : ℂ :=
  ∑ X ∈ (Cubes.domains π.num).filter fun X ↦ z ∈ c.pointsIn (π.unionSites X) ∧ π.unionSites X ⊆ Λ,
    E X (PairOn.ofCurrent a hG (π.unionSites X) U) z

end RegularFamily

/-! ### `𝐑`-terms -/

variable (N) in
/-- **A family of `𝐑`-terms at a scale** (Core, `def:other-terms`(i)): a width `w`, and for every
union `X` of cubes of the grid `π = π_j` a domain of pairs on the set `X^{∼w}` of the term and a
function `𝐑(X, ·)` of these pairs.  The Core requires `w ∈ {0, 3}` and the properties of
`RTermFamily.IsRTermFamily` at the domains `X ∈ 𝐃_j`. -/
structure RTermFamily (π : CubeGrid n) where
  /-- The width `w`. -/
  width : ℕ
  /-- The domain of the term `𝐑(X, ·)`, a set of pairs on `X^{∼w}`. -/
  domain : (X : Finset π.Idx) → Set (PairOn N (π.unionSites (Cubes.enlargeIter width X)))
  /-- The term `𝐑(X, ·)`. -/
  toFun : (X : Finset π.Idx) → PairOn N (π.unionSites (Cubes.enlargeIter width X)) → ℂ

namespace RTermFamily

variable {π : CubeGrid n} (R : RTermFamily N π) (G : GaugeGroup N)

instance : CoeFun (RTermFamily N π)
    fun R ↦ (X : Finset π.Idx) → PairOn N (π.unionSites (Cubes.enlargeIter R.width X)) → ℂ :=
  ⟨RTermFamily.toFun⟩

/-- The set `X^{∼w}` of the term of the domain `X`, as a set of fine sites. -/
abbrev sites (X : Finset π.Idx) : Finset (Site n) := π.unionSites (Cubes.enlargeIter R.width X)

/-- The set of the term of a translated domain is the translate of the set of the term. -/
theorem sites_vadd (u : π.Idx) (X : Finset π.Idx) :
    R.sites (u +ᵥ X) = π.centre u +ᵥ R.sites X := by
  rw [sites, Cubes.enlargeIter_vadd, π.unionSites_vadd]

/-- **A family of `𝐑`-terms with the bound `ϱ e^{-κ d_j(X)}`, inside the spaces `𝔘`** (Core,
`def:other-terms`(i); [WL] `eq:r-bound`): the width is `0` or `3`, and at every domain
`X ∈ 𝐃_j` the domain of the term lies in the space `𝔘 X = 𝔘^c_j(X^{∼w}; α_{0,j}, α_{1,j})`, is
invariant under the gauge transformations with values in `G` and contains the trivial pair; the
term is holomorphic along the families of its domain, takes the same value at two pairs of its
domain which are transforms of each other by a complex gauge transformation, is bounded there by
`ϱ e^{-κ d_j(X)}`, and is covariant under the translations which preserve the grid `ρ = 𝗋_j`:
if `X^{∼w}` is the projection of a set in a cube of a side of less than half the period, then
`𝐑(rX, r_* q) = 𝐑(X, q)` for every pair `q` on `X^{∼w}` whenever one of the two sides is defined.

Partial: the covariance under the other isometries of the torus which preserve `𝗋_j`, at the
real pairs, with the transport of `def:grid-maps`(iii), is not yet stated (ledger #86). -/
structure IsRTermFamily (𝔘 : (X : Finset π.Idx) → Set (PairOn N (R.sites X))) (ρ : CubeGrid n)
    (ϱ κ : ℝ) : Prop where
  width_eq : R.width = 0 ∨ R.width = 3
  domain_subset : ∀ X ∈ Cubes.domains π.num, R.domain X ⊆ 𝔘 X
  gauge_mem : ∀ X ∈ Cubes.domains π.num, ∀ q ∈ R.domain X, ∀ w : Site n → GLN,
    (∀ x, w x ∈ G.carrier) → q.gauge w ∈ R.domain X
  trivial_mem : ∀ X ∈ Cubes.domains π.num, PairOn.trivial ∈ R.domain X
  holomorphicAlong : ∀ X ∈ Cubes.domains π.num,
    PairOn.HolomorphicAlong G Set.univ (R.domain X) (R X)
  /-- Equal values at two pairs of the domain related by a complex gauge transformation. -/
  gauge_invariant : ∀ X ∈ Cubes.domains π.num, ∀ q ∈ R.domain X, ∀ u : Site n → GLN,
    (∀ x, u x ∈ G.complexified) → q.gauge u ∈ R.domain X → R X (q.gauge u) = R X q
  norm_le : ∀ X ∈ Cubes.domains π.num, ∀ q ∈ R.domain X, ‖R X q‖ ≤ ϱ * Real.exp (-κ * π.linSize X)
  /-- Covariance under the translations which preserve `𝗋_j`, whenever one side is defined. -/
  translate : ∀ X ∈ Cubes.domains π.num, FitsHalfTorus (R.sites X) → ∀ u : π.Idx,
    π.centre u ∈ Set.range ρ.centre → ∀ q : PairOn N (R.sites X),
      (q ∈ R.domain X ∨ q.translate (π.centre u) (R.sites_vadd u X) ∈ R.domain (u +ᵥ X)) →
        q ∈ R.domain X ∧ q.translate (π.centre u) (R.sites_vadd u X) ∈ R.domain (u +ᵥ X) ∧
          R (u +ᵥ X) (q.translate (π.centre u) (R.sites_vadd u X)) = R X q

/-- The terms of the family take real values at the real pairs of their domains (ledger #80). -/
def IsRealOnReal : Prop := ∀ X, PairOn.IsRealOn G (R.domain X) (R X)

end RTermFamily

/-! ### Boundary terms and relic terms -/

variable (N n) in
/-- Fields of all the scales: for every scale `i` a `1`-form with values in `M_N(ℂ)`, the value at
a bond `(x, x + a_i e_μ)` of `T^{(i)}` recorded at `(μ, x)`.  The fluctuation fields of a label
(Core, `def:other-terms`(ii)) are of this kind. -/
abbrev ScaleForms := ℕ → Form1 N n

/-- The rotation `Ad_u` of fields of all the scales by a complex gauge transformation `u` of the
fine sites: `(Ad_u F)_i(b) = Ad_{u(b₋)} F_i(b)` (Core, `def:other-terms`(ii)). -/
def ScaleForms.ad {ι : Type*} (u : Site n → GLN) (F : ι → Form1 N n) : ι → Form1 N n :=
  fun i ↦ AdF1 u (F i)

/-- `‖Ad_W^{±1}‖ ≤ c`: `‖W Z W⁻¹‖ ≤ c ‖Z‖` and `‖W⁻¹ Z W‖ ≤ c ‖Z‖` for all matrices `Z`, in the
operator norm (Core, `eq:rotation-bound`; the norm of `Ad` as in `lem:holonomy-difference`). -/
def AdBound (W : GLN) (c : ℝ) : Prop := ∀ Z : Mat, ‖Ad W Z‖ ≤ c * ‖Z‖ ∧ ‖Ad W⁻¹ Z‖ ≤ c * ‖Z‖

/-- **The numbers of a family of boundary terms** (Core, `def:other-terms`(ii)): its radii of
rotation `θ_i`, its margin `λ` and its radii of the boundary fields `𝔡_i`.  They enter the
properties of a family as parameters (`BoundaryFamily.IsBoundaryShape`). -/
structure BoundaryRadii where
  /-- The radii of rotation `θ_i`, `1 ≤ i ≤ j`. -/
  rotation : ℕ → ℝ
  /-- The margin `λ`. -/
  margin : ℝ
  /-- The radii of the boundary fields `𝔡_i`, `1 ≤ i ≤ j`. -/
  field : ℕ → ℝ

/-- The ranges of the numbers of a family of boundary terms at scale `j` (Core,
`def:other-terms`(ii)): `θ_i, 𝔡_i ∈ (0, 1]` for `1 ≤ i ≤ j`, and `λ ∈ {7/8, 1}`. -/
structure BoundaryRadii.IsValid (ρ : BoundaryRadii) (j : ℕ) : Prop where
  rotation_mem : ∀ i, 1 ≤ i → i ≤ j → ρ.rotation i ∈ Set.Ioc 0 1
  margin_eq : ρ.margin = 7 / 8 ∨ ρ.margin = 1
  field_mem : ∀ i, 1 ≤ i → i ≤ j → ρ.field i ∈ Set.Ioc 0 1

variable (G : GaugeGroup N)

/-- **A rotation for a boundary term at scale `j` with the support `S`** (Core,
`def:other-terms`(ii), `eq:rotation-bound`): a complex gauge transformation `r` of the sites of
`S`, with values in `G^c`, such that `‖Ad_{r(x)}^{±1}‖ ≤ 1 + λ θ_i 2^{-(j-i)}` at every site `x`
of `S` in a layer `Ω_i \ Ω_{i+1}`, `1 ≤ i ≤ j`, of the sequence `Ω` of the label.  Its values off
`S` do not enter. -/
def IsRotation (Ω : ℕ → Finset (Site n)) (ρ : BoundaryRadii) (j : ℕ) (S : Finset (Site n))
    (r : Site n → GLN) : Prop :=
  ∀ x ∈ S, r x ∈ G.complexified ∧ ∀ i, 1 ≤ i → i ≤ j → x ∈ Ω i → x ∉ Ω (i + 1) →
    AdBound (r x) (1 + ρ.margin * ρ.rotation i * 2⁻¹ ^ (j - i))

/-- **A boundary field for a term at scale `j`** (Core, `def:other-terms`(ii),
`eq:boundary-field-bound`): a family `h = (h_{i+1})_{i < j}` of `1`-forms, with values in `𝔤^c`
and `‖h_{i+1}(b)‖ < ½ 𝔡_{i+1} (1 + λ 2^{-(j-i-1)})` on the set `Sb (i + 1)` of bonds (the bonds of
`𝖲_{i+1}` in the support of the term), and `0` elsewhere. -/
def IsBoundaryField (ρ : BoundaryRadii) (j : ℕ) (Sb : ℕ → Set (Fin 4 × Site n))
    (h : Fin j → Form1 N n) : Prop :=
  ∀ (i : Fin j) μ x, ((μ, x) ∈ Sb (i + 1) → h i μ x ∈ G.lieC ∧
      ‖h i μ x‖ < ρ.field (i + 1) * (1 + ρ.margin * 2⁻¹ ^ (j - (i + 1))) / 2) ∧
    ((μ, x) ∉ Sb (i + 1) → h i μ x = 0)

variable (N) in
/-- **A family of boundary terms at the scale `j`** (Core, `def:other-terms`(ii), (iii)), on the
grid `π = π_j`: a width, a range, and for every union `X` of cubes of `π`, a support `X^♮` (a set
of fine sites) and a function `𝐁(X, q, F, p, r, h)` of a pair `q` on `X^♮`, of the fluctuation
fields `F` of the label, of the pending variables `p : P` of its relic regions, of a rotation `r`
and of a boundary field `h = (h_i)_{1 ≤ i ≤ j}`; the Core's `𝐁(X, q, Ad_r F, h)`.  For every `F`
and `p` the term is defined on a set of triples `(q, r, h)`, its domain. -/
structure BoundaryFamily (π : CubeGrid n) (j : ℕ) (P : Type*) where
  /-- The width `w`. -/
  width : ℕ
  /-- The range `k_j`. -/
  range : ℕ
  /-- The support `X^♮` of the term of the domain `X`. -/
  support : Finset π.Idx → Finset (Site n)
  /-- The domain: the triples `(q, r, h)` at which `𝐁(X, ·, F, p, ·, ·)` is defined. -/
  domain : (X : Finset π.Idx) → ScaleForms N n → P →
    Set (PairOn N (support X) × (Site n → GLN) × (Fin j → Form1 N n))
  /-- The term `𝐁(X, q, Ad_r F, h)`, with the pending variables `p`. -/
  toFun : (X : Finset π.Idx) → PairOn N (support X) → ScaleForms N n → P → (Site n → GLN) →
    (Fin j → Form1 N n) → ℂ

namespace BoundaryFamily

variable {G} {π : CubeGrid n} {j : ℕ} {P : Type*} (B : BoundaryFamily N π j P)

instance : CoeFun (BoundaryFamily N π j P)
    fun B ↦ (X : Finset π.Idx) → PairOn N (B.support X) → ScaleForms N n → P →
      (Site n → GLN) → (Fin j → Form1 N n) → ℂ :=
  ⟨BoundaryFamily.toFun⟩

/-- The embedding of the triples `(q, r, h)` into the complex vector space in which the
holomorphy jointly in the pair, the rotation and the boundary field is stated. -/
def tripleEmbedding (X : Finset π.Idx) :
    PairOn N (B.support X) × (Site n → GLN) × (Fin j → Form1 N n) →
      PairOn.Ambient N (B.support X) × (Site n → Mat) × (Fin j → Form1 N n) :=
  fun t ↦ (t.1.toAmbient, fun x ↦ (t.2.1 x : Mat), t.2.2)

variable (G)

/-- **The properties of a family of boundary terms other than the bound** (Core,
`def:other-terms`(ii)), at the domains `X ∈ 𝒟`, inside the spaces `𝔘̃ X = 𝔘̃^c_j(X^♮; α̃₀, α̃₁)`
of `def:pair-space-layers`, with the sequence `Ω` of the label, the numbers `ρ` of the family and
the bonds `Sb X i` of `𝖲_i` in `X^♮`: the width is `0` or `3` and the numbers have their ranges;
the support contains `X^{∼w}`; for all fluctuation fields `F` and pending variables `p` the pairs
of the domain lie in `𝔘̃ X` and its rotations and boundary fields are admissible; the domain is
mapped to itself by the simultaneous gauge transformations with values in `G` of the pair, the
rotation and the boundary field; the term is holomorphic jointly in the pair, the rotation and the
boundary field along the families of its domain with values in `G^c × G^c × 𝔤^c`, invariant
under the simultaneous complex gauge transformations at which both sides are defined, a function
of the rotation on the sites of `X^♮` only, and independent of the fluctuation fields of the
scales above `j`.

Partial: the independence of the fields on the components of `X^♮ ∩ Ω₁^∼` which do not meet
`Ω_j`, the dependence on the boundary fields only near the named bonds, the range bound
`k_j ≤ ⌊R_j/8⌋ + 4` and the formula of the support are not yet stated (ledger #87). -/
structure IsBoundaryShape (𝒟 : Set (Finset π.Idx))
    (𝔘 : (X : Finset π.Idx) → Set (PairOn N (B.support X))) (Ω : ℕ → Finset (Site n))
    (ρ : BoundaryRadii) (Sb : Finset π.Idx → ℕ → Set (Fin 4 × Site n)) : Prop where
  width_eq : B.width = 0 ∨ B.width = 3
  radii_valid : ρ.IsValid j
  enlarge_subset_support : ∀ X ∈ 𝒟, π.unionSites (Cubes.enlargeIter B.width X) ⊆ B.support X
  domain_subset : ∀ X ∈ 𝒟, ∀ F p, ∀ t ∈ B.domain X F p, t.1 ∈ 𝔘 X
  /-- The rotations and boundary fields of the domain are admissible. -/
  domain_admissible : ∀ X ∈ 𝒟, ∀ F p, ∀ t ∈ B.domain X F p,
    IsRotation G Ω ρ j (B.support X) t.2.1 ∧ IsBoundaryField G ρ j (Sb X) t.2.2
  gauge_mem : ∀ X ∈ 𝒟, ∀ F p, ∀ t ∈ B.domain X F p, ∀ u : Site n → GLN,
    (∀ x, u x ∈ G.carrier) → (t.1.gauge u, u * t.2.1, ScaleForms.ad u t.2.2) ∈ B.domain X F p
  holomorphicAlong : ∀ X ∈ 𝒟, ∀ F p,
    HolomorphicAlongFamilies (B.tripleEmbedding X) Set.univ
      (B.domain X F p ∩ {t | t.1.IsComplex G ∧ (∀ x, t.2.1 x ∈ G.complexified) ∧
        ∀ i μ x, t.2.2 i μ x ∈ G.lieC})
      fun t ↦ B X t.1 F p t.2.1 t.2.2
  /-- `𝐁(X, q^u, Ad_{ur} F, Ad_u h) = 𝐁(X, q, Ad_r F, h)` where both sides are defined. -/
  gauge_invariant : ∀ X ∈ 𝒟, ∀ F p, ∀ t ∈ B.domain X F p, ∀ u : Site n → GLN,
    (∀ x, u x ∈ G.complexified) →
    (t.1.gauge u, u * t.2.1, ScaleForms.ad u t.2.2) ∈ B.domain X F p →
    B X (t.1.gauge u) F p (u * t.2.1) (ScaleForms.ad u t.2.2) = B X t.1 F p t.2.1 t.2.2
  /-- The rotation is a gauge transformation of the sites of `X^♮`. -/
  rotation_local : ∀ X ∈ 𝒟, ∀ F p q h, ∀ r r' : Site n → GLN, (∀ x ∈ B.support X, r x = r' x) →
    ((q, r, h) ∈ B.domain X F p ↔ (q, r', h) ∈ B.domain X F p) ∧ B X q F p r h = B X q F p r' h
  /-- The term depends on the fluctuation fields at scales `i ≤ j` only. -/
  scale_local : ∀ X ∈ 𝒟, ∀ F F' : ScaleForms N n, (∀ i ≤ j, F i = F' i) → ∀ p,
    B.domain X F p = B.domain X F' p ∧ ∀ q r h, B X q F p r h = B X q F' p r h

/-- **A family of boundary terms with the bound `B₀ e^{-κ d_j(X)}`** (Core,
`def:other-terms`(ii)): the properties of `IsBoundaryShape` and the bound on the domain.

Partial: the clauses listed in `IsBoundaryShape` are not yet stated (ledger #87). -/
structure IsBoundaryFamily (𝒟 : Set (Finset π.Idx))
    (𝔘 : (X : Finset π.Idx) → Set (PairOn N (B.support X))) (Ω : ℕ → Finset (Site n))
    (ρ : BoundaryRadii) (Sb : Finset π.Idx → ℕ → Set (Fin 4 × Site n)) (B₀ κ : ℝ) : Prop
    extends B.IsBoundaryShape G 𝒟 𝔘 Ω ρ Sb where
  norm_le : ∀ X ∈ 𝒟, ∀ F p, ∀ t ∈ B.domain X F p,
    ‖B X t.1 F p t.2.1 t.2.2‖ ≤ B₀ * Real.exp (-κ * π.linSize X)

/-- The arguments `(q, F, r, h)` of a boundary term are real: the pair has its values in `G` and
`𝔤`, the rotation in `G`, and the fluctuation fields and the boundary field in `𝔤` (Core,
`def:other-terms`(iii)). -/
def IsRealArg {S : Finset (Site n)} (q : PairOn N S) (F : ScaleForms N n) (r : Site n → GLN)
    (h : Fin j → Form1 N n) : Prop :=
  q.IsReal G ∧ (∀ i μ x, F i μ x ∈ G.lie) ∧ (∀ x, r x ∈ G.carrier) ∧ ∀ i μ x, h i μ x ∈ G.lie

/-- **The terms take real values at the real arguments of their domains** (ledger #80; Core,
`def:other-terms`(iii) for the relic terms). -/
def IsRealOnReal : Prop :=
  ∀ X F p, ∀ t ∈ B.domain X F p, IsRealArg G t.1 F t.2.1 t.2.2 → (B X t.1 F p t.2.1 t.2.2).im = 0

/-- **A relic term** of a relic region with the marked cube `□` (Core, `def:other-terms`(iii)):
a family of boundary terms at the scale `m` read at the domain `{□}`, with every property of a
boundary term except the bound, with the margin `7/8`; in the place of the bound, it is real and
bounded above at the real arguments of its domain, and any two of its values along a family of
the class `𝒜` (the families of the pairs of the sets `𝔈_m(□^♮; θρ)` of `def:evaluation-pairs`
which lie in its domain together with their real point, with holomorphic families of rotations
and of boundary fields) differ by at most `B₀ 𝒩_X`.

Partial: the anchor conditions on the rotations and on the pairs of a term which depends on the
pending variables (`eq:anchor-rotation`, `eq:anchor-move`) and the reality of the pending
variables are not yet stated (ledger #88). -/
structure IsRelicTerm (cube : π.Idx) (𝔘 : (X : Finset π.Idx) → Set (PairOn N (B.support X)))
    (Ω : ℕ → Finset (Site n)) (ρ : BoundaryRadii) (Sb : Finset π.Idx → ℕ → Set (Fin 4 × Site n))
    (𝒜 : Set (PolydiscFamily (PairOn N (B.support {cube}) × (Site n → GLN) × (Fin j → Form1 N n))))
    (B₀ 𝒩 : ℝ) : Prop extends B.IsBoundaryShape G {{cube}} 𝔘 Ω ρ Sb where
  margin_eq : ρ.margin = 7 / 8
  /-- Real at the real arguments of the domain. -/
  real : ∀ F p, ∀ t ∈ B.domain {cube} F p, IsRealArg G t.1 F t.2.1 t.2.2 →
    (B {cube} t.1 F p t.2.1 t.2.2).im = 0
  /-- Bounded above at the real arguments of the domain. -/
  bddAbove : ∃ M : ℝ, ∀ F p, ∀ t ∈ B.domain {cube} F p, IsRealArg G t.1 F t.2.1 t.2.2 →
    (B {cube} t.1 F p t.2.1 t.2.2).re ≤ M
  /-- Two values along a family of the constructions differ by at most `B₀ 𝒩_X`. -/
  dist_le : ∀ F p, ∀ φ ∈ 𝒜, φ.IsHolomorphic (B.tripleEmbedding {cube}) →
    Set.MapsTo φ.toFun φ.domain (B.domain {cube} F p) → ∀ s ∈ φ.domain, ∀ s' ∈ φ.domain,
      ‖B {cube} (φ.toFun s).1 F p (φ.toFun s).2.1 (φ.toFun s).2.2 -
        B {cube} (φ.toFun s').1 F p (φ.toFun s').2.1 (φ.toFun s').2.2‖ ≤ B₀ * 𝒩

end BoundaryFamily

end WilsonLoop

end CoreLean
