module

public import CoreLean.WilsonLoop.Core.InteriorReading
public import CoreLean.WilsonLoop.Core.LatticeTransport
public import CoreLean.WilsonLoop.Core.LinearSize
public import CoreLean.WilsonLoop.Core.SiteSets

/-!
# The terms of an effective action: regular terms, `𝐑`-terms, boundary terms and relic terms

An effective action of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:density`,
`eq:density`; [WL] `eq:effective-action`) is a sum of local terms, each a function of pairs on a
localisation domain `X ∈ 𝐃_j` of some scale `j`.  This file defines the kinds of families of
terms as *data*, functions of pairs, and their properties as Prop-valued predicates on the
families:

* a **family of regular terms** at scale `j` (Core, `def:regular-terms`): functions
  `𝐄(X, ·, z)`, `X ∈ 𝐃_j`, `z ∈ T^{(j)} ∩ X`, holomorphic on the spaces `𝔘^c_j(X; α₀, α₁)`, gauge
  invariant, bounded by `E₀ e^{-κ d_j(X)}` and covariant under the translations of the grid and
  the signed permutations of the coordinates; the families of the second kind `𝐄^{(j)}_c` have
  the same properties on the pairs `𝔓_j(X)` of the constructions, with holomorphy along the
  families of the constructions (Core, `def:derived-terms`);
* a **family of `𝐑`-terms** at scale `j` (Core, `def:other-terms`(i)): a width `w ∈ {0, 3}` and
  functions `𝐑(X, ·)` on a domain of pairs on `X^{∼w}`, holomorphic along its families, invariant
  under the gauge transformations with values in `G` at the real pairs, bounded by
  `ϱ_j e^{-κ d_j(X)}` ([WL] `eq:r-bound`),
  and covariant under the translations of the grid `𝗋_j` and, at the real pairs, under the
  isometries of the torus which preserve `𝗋_j`;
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

* `CoreLean.WilsonLoop.PairSets N π`: a set of pairs on every union of cubes of the grid `π`, the
  place of the spaces `𝔘^c_j(X; α₀, α₁)` (Core, `def:pair-space`) and of the sets `𝔓_j(X)` (Core,
  `def:derived-terms`).
* `CoreLean.WilsonLoop.RegularFamily`, with `IsRegular` (Core, `def:regular-terms`),
  `IsRegularAlong` (Core, `def:derived-terms`) and `RegularFamily.sumIn` (Core,
  `eq:regular-sum`); the covariance clauses `RegularFamily.TranslationCovariant` and
  `RegularFamily.PermutationCovariant` ((v), (vi)).
* `CoreLean.WilsonLoop.RTermFamily`, with `IsBounded` (Core, `def:other-terms`(i)), and
  `RTermFamily.SameTermAt` (two families have the same term at a domain, `def:local-density`).
* `CoreLean.WilsonLoop.ScaleForms`, `CoreLean.WilsonLoop.BoundaryRadii`,
  `CoreLean.WilsonLoop.BoundaryFamily`, with `IsBoundaryShape`, `IsBounded` (Core,
  `def:other-terms`(ii)) and `IsRelicTerm` (Core, `def:other-terms`(iii));
  `BoundaryFamily.ReadsOn`, the terms read the pairs on `X^♮ ∩ W` only (Core, `def:label`);
  `CoreLean.WilsonLoop.BoundaryGeometry`, the sets of a label which the boundary terms read
  (supports, the reach of the boundary field, the bound of the range), with
  `PairOn.EqOff`, `BoundaryGeometry.FieldsEqOff` (fields which agree off a set);
  `BoundaryFamily.PendingFree` and `AnchorBound` (`eq:anchor-rotation`);
  `BoundaryFamily.VanishesAt`, a term vanishes identically on its domain (Core, `eq:countable`).
* The vanishing families (`Zero` instances).

## Main results

* `CoreLean.WilsonLoop.RegularFamily.IsRegular.isRegularAlong`: a family of regular terms is a
  family of regular terms on the pairs of the constructions, for every family of sets inside its
  spaces and every class of families (Core, the remark after `def:derived-terms`).
* `CoreLean.WilsonLoop.RegularFamily.isRegular_zero`: the vanishing family is regular.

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
  (`CubeGrid.unionSites_vadd`).  The signed permutations and the isometries which preserve a
  grid are the lifts `π.liftSymm h` of the symmetries `h : LatticeSymm π.num` of the lattice of
  the cubes; the image of a domain `X` is `X.image h.site`, and the transport of a pair is
  `PairOn.transport` (Core, `def:grid-maps`(iii); `Core/LatticeTransport.lean`).
* The rotation `r` of a boundary term is an argument of its own: the term `𝐁(X, q, F, p, r, h)`
  is the Core's `𝐁(X, q, Ad_r F, h)` with the pending variables `p`, and the invariance reads
  `𝐁(X, q^u, F, p, u r, Ad_u h) = 𝐁(X, q, F, p, r, h)`.  The fields of each scale are `1`-forms on
  the fine lattice (`ScaleForms`): those of the scale `i` live on the bonds of `T^{(i-1)}`, a bond
  `(x, x + a_{i-1} e_μ)` being recorded at its first site `x` and its direction `μ`.  The
  boundary fields of the scales `1 ≤ i ≤ j` are indexed by `Fin j` (`h i` is `h_{i+1}`).  The
  Core's boundary field is a function on the bonds of `𝖲_{i+1}` in `X^♮`; here it is a `1`-form
  on all the bonds, constrained only on these bonds
  (`IsBoundaryField`), and the terms depend on it through its values there only
  (`IsBoundaryShape.boundary_local`).  So one boundary field of the background serves all the
  domains of a density, as in the Core (`h_i = 𝐇^{(i-1)}(U)`).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator Pointwise

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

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
/-- **A family of sets of pairs with their gauge fields** on the unions of cubes of the grid `π` (Core, `def:derived-terms`): a pair `q` of the constructions is formed over a gauge
field `U`, its real part; `(q, U) ∈ 𝔒 X` reads `U` at the bonds of `X`. -/
abbrev PairSetsOver (π : CubeGrid n) := (X : Finset π.Idx) → Set (PairOn N (π.unionSites X) × Config N n)

/-- The pairs of a family of sets of pairs with their gauge fields: the sets `𝔓_j(X)`. -/
def overPairs {π : CubeGrid n} (𝔒 : PairSetsOver N π) : PairSets N π := fun X => {q | ∃ U, (q, U) ∈ 𝔒 X}

/-- **The transport of a configuration along a symmetry of the lattice** (Core, `def:grid-maps`(iii)): the value at the image of an oriented bond is the value at the bond, as for the
configuration of a pair (`PairOn.transport`). -/
def LatticeSymm.moveConfig (h : LatticeSymm n) (U : Config N n) : Config N n := fun μ x =>
  if h.sign (h.perm.symm μ) then U (h.preBond (μ, x)).1 (h.preBond (μ, x)).2 else (U (h.preBond (μ, x)).1 (h.preBond (μ, x)).2)⁻¹

/-- **Two pairs agree up to the second entry at the bonds which are not interior** (Core, `def:other-terms`, the sentence after
(iii)): the configurations are equal, and the second entries are equal at the interior bonds of `X`. -/
def PairOn.EqInner {X : Finset (Site n)} (q q' : PairOn N X) : Prop :=
  q.U = q'.U ∧ ∀ b : bondsIn X, b.1 ∈ innerBondsIn X → q.J b = q'.J b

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

@[simp]
theorem coe_mk (f : (X : Finset π.Idx) → PairOn N (π.unionSites X) → c.Idx → ℂ) :
    ⇑(⟨f⟩ : RegularFamily N π c) = f := rfl

/-- Two families of regular terms with the same terms are equal. -/
@[ext]
theorem ext {E E' : RegularFamily N π c} (h : ∀ X q z, E X q z = E' X q z) : E = E' := by
  cases E; cases E'
  congr
  funext X q z
  exact h X q z

/-- The family of vanishing regular terms. -/
instance : Zero (RegularFamily N π c) := ⟨⟨fun _ _ _ ↦ 0⟩⟩

@[simp]
theorem zero_apply (X : Finset π.Idx) (q : PairOn N (π.unionSites X)) (z : c.Idx) :
    (0 : RegularFamily N π c) X q z = 0 := rfl

variable (E : RegularFamily N π c) (G : GaugeGroup N)

/-- The map `x ↦ P x` of a permutation of the coordinates, without signs and shift. -/
abbrev _root_.CoreLean.WilsonLoop.LatticeSymm.coordPerm {n : ℕ} [NeZero n]
    (σ : Equiv.Perm (Fin 4)) : LatticeSymm n := .signedPerm σ fun _ ↦ true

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

/-- **The covariance of the terms under the permutations of the coordinates on the sets
`𝔘`** (Core, `def:regular-terms`(vi), `def:derived-terms`(vi)): for the map `r : x ↦ P x` of a
permutation `P` of the coordinates (`LatticeSymm.coordPerm σ`, which maps the cubes of
the grid onto its cubes, the domain `X` onto `PX`), a domain `X ∈ 𝐃_j`, a point `z ∈ T^{(j)} ∩ X`
and its image `z' = P z`, and a pair `q ∈ 𝔘 X` with values in `G` and `𝔤` whose transport `r_* q`
of `def:grid-maps`(iii) (`PairOn.transport`) lies in `𝔘 (PX)`, `𝐄(PX, r_* q, Pz) = 𝐄(X, q, z)`. -/
def PermutationCovariant (𝔘 : PairSets N π) : Prop :=
  ∀ σ : Equiv.Perm (Fin 4), ∀ X ∈ Cubes.domains π.num,
    ∀ z ∈ c.pointsIn (π.unionSites X), ∀ z' : c.Idx,
      c.centre z' = (LatticeSymm.coordPerm σ).site (c.centre z) →
      ∀ q ∈ 𝔘 X, q.IsReal G →
        q.transport (π.liftSymm (.coordPerm σ)) (π.unionSites_image_site _ X) ∈
          𝔘 (X.image (LatticeSymm.coordPerm σ).site) →
        E (X.image (LatticeSymm.coordPerm σ).site)
          (q.transport (π.liftSymm (.coordPerm σ)) (π.unionSites_image_site _ X)) z' = E X q z

/-- **A function of the pairs which is holomorphic near a set `D`** (Core, the paragraph before `def:pair-families`): on an open subset of
the ambient space which contains `D` the function itself agrees, on the pairs with values in `G^c` and `𝔤^c`, with holomorphic functions of the
coordinates. A function holomorphic on `D` (`PairOn.HolomorphicOn`) is the restriction of such a function; the terms of a density are functions of
all pairs, and their values near `D` are those of the extension. -/
def _root_.CoreLean.WilsonLoop.PairOn.HolomorphicNear (G : GaugeGroup N) {X : Finset (Site n)} (D : Set (PairOn N X)) (f : PairOn N X → ℂ) : Prop :=
  ∃ O, IsOpen O ∧ PairOn.toAmbient '' D ⊆ O ∧ ∀ q : PairOn N X, q.MemComplexified G → q.toAmbient ∈ O →
    ∃ V ∈ nhds q.toAmbient, ∃ H, DifferentiableOn ℂ H V ∧
      ∀ p : PairOn N X, p.MemComplexified G → p.toAmbient ∈ V → p.toAmbient ∈ O → f p = H p.toAmbient

theorem _root_.CoreLean.WilsonLoop.PairOn.HolomorphicNear.holomorphicOn {G : GaugeGroup N} {X : Finset (Site n)} {D : Set (PairOn N X)}
    {f : PairOn N X → ℂ} (hf : PairOn.HolomorphicNear G D f) : PairOn.HolomorphicOn G D f :=
  let ⟨O, hO, hD, h⟩ := hf
  ⟨O, hO, hD, f, fun _ _ ↦ rfl, h⟩

/-- **A family of regular terms with the bound `E₀ e^{-κ d_j(X)}` on the spaces `𝔘`** (Core,
`def:regular-terms`): at every domain `X ∈ 𝐃_j` and every point `z ∈ T^{(j)} ∩ X`, the term is
(i) holomorphic near the set `𝔘 X`, (ii) invariant under the gauge transformations with values in
`G`, (iii) bounded there by `E₀ e^{-κ d_j(X)}`, with the linear size `d_j(X)`, (v) covariant
under the translations of the grid and (vi) under the signed permutations of the coordinates, at
the real pairs.  The spaces of the Core are `𝔘 X = 𝔘^c_j(X; α₀, α₁)`.

Core clause (iv), the covariance of the sums over the torus under its isometries at the minimal
configurations of the sequence with `Ω₁ = ⋯ = Ω_j = 𝕋`, is a property of the family read through
the minimisers of a cube system rather than of its terms one by one; it is the clause
`RegularFamily.SumCovariant` (`Core/RegularSumCovariant.lean`) of `Density.IsDensity`. -/
structure IsRegular (𝔘 : PairSets N π) (E₀ κ : ℝ) : Prop where
  /-- (i) Locality and analyticity: holomorphic near `𝔘^c_j(X; α₀, α₁)`. -/
  holomorphicNear : ∀ X ∈ Cubes.domains π.num, ∀ z ∈ c.pointsIn (π.unionSites X),
    PairOn.HolomorphicNear G (𝔘 X) fun q ↦ E X q z
  /-- (ii) Gauge invariance under the gauge transformations with values in `G`. -/
  gauge_invariant : ∀ X ∈ Cubes.domains π.num, ∀ z ∈ c.pointsIn (π.unionSites X), ∀ q ∈ 𝔘 X,
    ∀ w : Site n → GLN, (∀ x, w x ∈ G.carrier) → E X (q.gauge w) z = E X q z
  /-- (iii) The bound `|𝐄(X, q, z)| ≤ E₀ e^{-κ d_j(X)}`. -/
  norm_le : ∀ X ∈ Cubes.domains π.num, ∀ z ∈ c.pointsIn (π.unionSites X), ∀ q ∈ 𝔘 X,
    ‖E X q z‖ ≤ E₀ * Real.exp (-κ * π.linSize X)
  /-- (v) Covariance of the terms under the translations of the grid. -/
  translationCovariant : E.TranslationCovariant 𝔘
  /-- (vi) Covariance of the terms under the permutations of the coordinates, at the real
  pairs. -/
  permutationCovariant : E.PermutationCovariant G 𝔘

/-- **A family of regular terms on the pairs of the constructions** (Core, `def:derived-terms`), with the sets `𝔒 X` of the pairs of `𝔓_j(X)` with their gauge fields: at every domain
and point, the term (i) is holomorphic along the families of the pairs over one gauge field and depends on the second entry at the interior bonds only, (ii) is equal at two pairs of
`𝔓_j(X)` with values in `G` and `𝔤` which are transforms of each other by a gauge transformation with values in `G`, (iii) is bounded on `𝔓_j(X)` by `E₀ e^{-κ d_j(X)}`, and is covariant
(v) under the translations of the grid and (vi) under the permutations of the coordinates, at the real pairs. In (v) and (vi) the transport of the pair is a pair of the set with the
transport of its gauge field (`FINDINGS.md`, F629). Core clause (iv) is stated separately, as for `IsRegular` (ledger #85). -/
structure IsRegularAlong (𝔒 : PairSetsOver N π) (E₀ κ : ℝ) : Prop where
  /-- (i) Holomorphic along the families of pairs over one gauge field. -/
  holomorphicAlong : ∀ X ∈ Cubes.domains π.num, ∀ z ∈ c.pointsIn (π.unionSites X), ∀ U : Config N n,
    PairOn.HolomorphicAlong G Set.univ {q | (q, U) ∈ 𝔒 X} fun q ↦ E X q z
  /-- (i) The value depends on the second entry at the interior bonds only. -/
  interior_local : ∀ X ∈ Cubes.domains π.num, ∀ z ∈ c.pointsIn (π.unionSites X), ∀ q ∈ overPairs 𝔒 X, ∀ q' ∈ overPairs 𝔒 X, q.EqInner q' → E X q z = E X q' z
  /-- (ii) Equal values at two real pairs of `𝔓_j(X)` related by a gauge transformation with values
  in `G`. At complex pairs the equality holds along the families which are real at real parameters. -/
  gauge_invariant : ∀ X ∈ Cubes.domains π.num, ∀ z ∈ c.pointsIn (π.unionSites X), ∀ q ∈ overPairs 𝔒 X,
    q.IsReal G → ∀ w : Site n → GLN, (∀ x, w x ∈ G.carrier) → q.gauge w ∈ overPairs 𝔒 X → E X (q.gauge w) z = E X q z
  /-- (iii) The bound `|𝐄'(X, q, z)| ≤ E'₀ e^{-κ d_j(X)}` on `𝔓_j(X)`. -/
  norm_le : ∀ X ∈ Cubes.domains π.num, ∀ z ∈ c.pointsIn (π.unionSites X), ∀ q ∈ overPairs 𝔒 X,
    ‖E X q z‖ ≤ E₀ * Real.exp (-κ * π.linSize X)
  /-- (v) Covariance of the terms under the translations of the grid. -/
  translationCovariant : ∀ X ∈ Cubes.domains π.num, FitsHalfTorus (π.unionSites X) → ∀ u : π.Idx, ∀ z ∈ c.pointsIn (π.unionSites X), ∀ z' : c.Idx,
    c.centre z' = π.centre u + c.centre z → ∀ q U, (q, U) ∈ 𝔒 X →
      (q.translate (π.centre u) (π.unionSites_vadd u X), (LatticeSymm.translation (π.centre u)).moveConfig U) ∈ 𝔒 (u +ᵥ X) →
        E (u +ᵥ X) (q.translate (π.centre u) (π.unionSites_vadd u X)) z' = E X q z
  /-- (vi) Covariance of the terms under the permutations of the coordinates, at the real pairs. -/
  permutationCovariant : ∀ σ : Equiv.Perm (Fin 4), ∀ X ∈ Cubes.domains π.num, ∀ z ∈ c.pointsIn (π.unionSites X), ∀ z' : c.Idx,
    c.centre z' = (LatticeSymm.coordPerm σ).site (c.centre z) → ∀ q U, (q, U) ∈ 𝔒 X → q.IsReal G →
      (q.transport (π.liftSymm (.coordPerm σ)) (π.unionSites_image_site _ X), (π.liftSymm (.coordPerm σ)).moveConfig U) ∈ 𝔒 (X.image (LatticeSymm.coordPerm σ).site) →
        E (X.image (LatticeSymm.coordPerm σ).site) (q.transport (π.liftSymm (.coordPerm σ)) (π.unionSites_image_site _ X)) z' = E X q z

variable {E G}

theorem TranslationCovariant.mono {𝔘 𝔓 : PairSets N π} (hE : E.TranslationCovariant 𝔘)
    (h𝔓 : ∀ X, 𝔓 X ⊆ 𝔘 X) : E.TranslationCovariant 𝔓 :=
  fun X hX hXs u z hz z' hz' q hq hq' ↦ hE X hX hXs u z hz z' hz' q (h𝔓 X hq) (h𝔓 _ hq')

theorem PermutationCovariant.mono {𝔘 𝔓 : PairSets N π} (hE : E.PermutationCovariant G 𝔘)
    (h𝔓 : ∀ X, 𝔓 X ⊆ 𝔘 X) : E.PermutationCovariant G 𝔓 :=
  fun σ X hX z hz z' hz' q hq hqr hq' ↦ hE σ X hX z hz z' hz' q (h𝔓 X hq) hqr (h𝔓 _ hq')

/-- The vanishing family is covariant under the translations of the grid. -/
theorem translationCovariant_zero (𝔘 : PairSets N π) :
    (0 : RegularFamily N π c).TranslationCovariant 𝔘 :=
  fun _ _ _ _ _ _ _ _ _ _ _ ↦ rfl

/-- The vanishing family is covariant under the permutations of the coordinates. -/
theorem permutationCovariant_zero (𝔘 : PairSets N π) :
    (0 : RegularFamily N π c).PermutationCovariant G 𝔘 :=
  fun _ _ _ _ _ _ _ _ _ _ _ ↦ rfl

/-- **A family of regular terms reads the second entry at the interior bonds only** (Core, the
remark after `def:regular-terms`), on spaces `𝔘` whose membership depends on the second entry at
the interior bonds only, as that of the spaces `𝔘^c_j(X; α₀, α₁)` of the Core does: by holomorphy,
the bound and Liouville's theorem (`PairOn.HolomorphicOn.interiorLocalOn`). -/
theorem IsRegular.interiorLocalOn (hG : G.LieInput) {𝔘 : PairSets N π} {E₀ κ : ℝ}
    (hE : E.IsRegular G 𝔘 E₀ κ) (h𝔘 : ∀ X ∈ Cubes.domains π.num, PairOn.InteriorSaturated G (𝔘 X))
    {X : Finset π.Idx} (hX : X ∈ Cubes.domains π.num) {z : c.Idx}
    (hz : z ∈ c.pointsIn (π.unionSites X)) : PairOn.InteriorLocalOn G (𝔘 X) fun q ↦ E X q z :=
  (hE.holomorphicNear X hX z hz).holomorphicOn.interiorLocalOn hG (h𝔘 X hX) (hE.norm_le X hX z hz)

/-- **A family of regular terms is a family of regular terms on the pairs of the constructions**
for every family of sets inside its spaces (Core, the remark after
`def:derived-terms`: "a family of regular terms with the constants `(α₀, α₁, E'₀, κ)` is such a
family for every `ρ̄`"), if its terms depend on the second entry at the interior bonds only, on the
pairs of the constructions. -/
theorem IsRegular.isRegularAlong {𝔘 : PairSets N π} {𝔒 : PairSetsOver N π} {E₀ κ : ℝ} (hE : E.IsRegular G 𝔘 E₀ κ) (h𝔒 : ∀ X, overPairs 𝔒 X ⊆ 𝔘 X)
    (hI : ∀ X ∈ Cubes.domains π.num, ∀ z ∈ c.pointsIn (π.unionSites X), ∀ q ∈ overPairs 𝔒 X,
        ∀ q' ∈ overPairs 𝔒 X,
      q.EqInner q' → E X q z = E X q' z) : E.IsRegularAlong G 𝔒 E₀ κ where
  holomorphicAlong X hX z hz U := ((hE.holomorphicNear X hX z hz).holomorphicOn.mono fun q hq => h𝔒 X ⟨U, hq⟩).holomorphicAlong
  interior_local := hI
  gauge_invariant X hX z hz q hq _ w hw _ := hE.gauge_invariant X hX z hz q (h𝔒 X hq) w hw
  norm_le X hX z hz q hq := hE.norm_le X hX z hz q (h𝔒 X hq)
  translationCovariant X hX hs u z hz z' hz' q U hq hq' := hE.translationCovariant X hX hs u z hz z' hz' q (h𝔒 X ⟨U, hq⟩) (h𝔒 _ ⟨_, hq'⟩)
  permutationCovariant σ X hX z hz z' hz' q U hq hr hq' := hE.permutationCovariant σ X hX z hz z' hz' q (h𝔒 X ⟨U, hq⟩) hr (h𝔒 _ ⟨_, hq'⟩)

/-- **A family of regular terms on saturated spaces is a family of regular terms on the pairs of
the constructions** inside them (Core, the remark after `def:derived-terms`), if these pairs take
their values in `G^c` and `𝔤^c`: on spaces whose membership depends on the second entry at the
interior bonds only, as that of the spaces `𝔘^c_j(X; α₀, α₁)` of the Core does, the terms read
the second entry at the interior bonds only (`IsRegular.interiorLocalOn`). -/
theorem IsRegular.isRegularAlong_of_interiorSaturated (hG : G.LieInput) {𝔘 : PairSets N π}
    {𝔒 : PairSetsOver N π} {E₀ κ : ℝ} (hE : E.IsRegular G 𝔘 E₀ κ)
    (h𝔘 : ∀ X ∈ Cubes.domains π.num, PairOn.InteriorSaturated G (𝔘 X))
    (h𝔒 : ∀ X, overPairs 𝔒 X ⊆ 𝔘 X)
    (h𝔒c : ∀ X, ∀ q ∈ overPairs 𝔒 X, q.MemComplexified G) : E.IsRegularAlong G 𝔒 E₀ κ :=
  hE.isRegularAlong h𝔒 fun X hX _ hz q hq q' hq' h ↦
    (hE.interiorLocalOn hG h𝔘 hX hz q (h𝔒 X hq) (h𝔒c X q hq) q' (h𝔒c X q' hq') h).symm

/-- The terms are holomorphic along the families whose pairs have one gauge field. -/
theorem IsRegularAlong.along {𝔒 : PairSetsOver N π} {E₀ κ : ℝ} (hE : E.IsRegularAlong G 𝔒 E₀ κ) {X : Finset π.Idx} (hX : X ∈ Cubes.domains π.num) {z : c.Idx}
    (hz : z ∈ c.pointsIn (π.unionSites X)) :
    PairOn.HolomorphicAlong G {φ | ∃ U, ∀ w ∈ φ.domain, (φ.toFun w, U) ∈ 𝔒 X} (overPairs 𝔒 X) fun q ↦ E X q z := by
  rintro φ ⟨U, hU⟩ hφ hm
  exact hE.holomorphicAlong X hX z hz U φ (Set.mem_univ _) hφ fun w hw => ⟨hU w hw, (hm hw).2⟩

/-- **The vanishing family is a family of regular terms**, with every nonnegative bound, on every
family of sets of pairs. -/
theorem isRegular_zero (𝔘 : PairSets N π) {E₀ : ℝ} (hE₀ : 0 ≤ E₀) (κ : ℝ) :
    (0 : RegularFamily N π c).IsRegular G 𝔘 E₀ κ where
  holomorphicNear _ _ _ _ := ⟨Set.univ, isOpen_univ, Set.subset_univ _, fun _ _ _ ↦
    ⟨Set.univ, Filter.univ_mem, fun _ ↦ 0, differentiableOn_const _, fun _ _ _ _ ↦ rfl⟩⟩
  gauge_invariant _ _ _ _ _ _ _ _ := rfl
  norm_le _ _ _ _ _ _ := by simpa using mul_nonneg hE₀ (Real.exp_pos _).le
  translationCovariant := translationCovariant_zero 𝔘
  permutationCovariant := permutationCovariant_zero 𝔘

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
`RTermFamily.IsBounded` at the domains `X ∈ 𝐃_j`. -/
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

/-- The family of vanishing `𝐑`-terms, of the width `0`, defined on all pairs: the neutral element
of the sum of families.  Its domains need not lie in the spaces of the class; the witness of the
class `IsBounded` is `RTermFamily.vanishing` (`Core/VanishingTerms.lean`). -/
instance : Zero (RTermFamily N π) := ⟨⟨0, fun _ ↦ Set.univ, fun _ _ ↦ 0⟩⟩

@[simp] theorem zero_width : (0 : RTermFamily N π).width = 0 := rfl

@[simp] theorem zero_domain (X : Finset π.Idx) : (0 : RTermFamily N π).domain X = Set.univ := rfl

@[simp]
theorem zero_apply (X : Finset π.Idx)
    (q : PairOn N (π.unionSites (Cubes.enlargeIter (0 : RTermFamily N π).width X))) :
    (0 : RTermFamily N π) X q = 0 := rfl

/-- The set `X^{∼w}` of the term of the domain `X`, as a set of fine sites. -/
abbrev sites (X : Finset π.Idx) : Finset (Site n) := π.unionSites (Cubes.enlargeIter R.width X)

/-- The set of the term of a translated domain is the translate of the set of the term. -/
theorem sites_vadd (u : π.Idx) (X : Finset π.Idx) :
    R.sites (u +ᵥ X) = π.centre u +ᵥ R.sites X := by
  rw [sites, Cubes.enlargeIter_vadd, π.unionSites_vadd]

/-- The set of the term of the image of a domain under a symmetry of the grid is the image of the
set of the term. -/
theorem sites_image (h : LatticeSymm π.num) (X : Finset π.Idx) :
    R.sites (X.image h.site) = (R.sites X).image (π.liftSymm h).site := by
  rw [sites, Cubes.enlargeIter_image_site, π.unionSites_image_site]

/-- **A family of `𝐑`-terms with the bound `ϱ e^{-κ d_j(X)}`, inside the spaces `𝔘`** (Core,
`def:other-terms`(i); [WL] `eq:r-bound`): the width is `0` or `3`, and at every domain
`X ∈ 𝐃_j` the domain of the term lies in the space `𝔘 X = 𝔘^c_j(X^{∼w}; α_{0,j}, α_{1,j})`, is
invariant under the gauge transformations with values in `G` and contains the trivial pair; the
term is holomorphic along the families of its domain, takes the same value at two pairs of its
domain with values in `G` and `𝔤` which are transforms of each other by a gauge transformation
with values in `G`, depends on the second entry at the interior bonds of `X^{∼w}` only, is bounded there by `ϱ e^{-κ d_j(X)}`, and is covariant under the translations which preserve the grid `ρ = 𝗋_j`:
if `X^{∼w}` is the projection of a set in a cube of a side of less than half the period, then
`𝐑(rX, r_* q) = 𝐑(X, q)` for every pair `q` on `X^{∼w}` whenever one of the two sides is defined;
and `𝐑(rX, r_* q) = 𝐑(X, q)` for the coordinate permutations `r` of the torus, and for their
compositions with the translations which preserve `𝗋_j` if `X^{∼w}` is such a projection, with the
transport `r_*` of `def:grid-maps`(iii) (`PairOn.transport`), at the pairs `q` with values in `G`
and `𝔤`, whenever one of the two sides is defined.  (The core states this for the translations of
every `X`; its proof uses the clause (v) of the regular terms, which holds for these `X` only, and
nothing uses the other domains; see `FINDINGS.md`, F636.)  These isometries are the maps
`x ↦ P x + t` with a permutation matrix `P` and a centre `t` of a cube
of `𝗋_j`; they are the lifts `π.liftSymm h` of the symmetries `h` of the lattice of the cubes of
`π_j` whose shift has its centre among the centres of `𝗋_j`. -/
structure IsBounded (𝔘 : (X : Finset π.Idx) → Set (PairOn N (R.sites X))) (ρ : CubeGrid n)
    (ϱ κ : ℝ) : Prop where
  /-- The width is `0` or `3`. -/
  width_eq : R.width = 0 ∨ R.width = 3
  /-- The pairs of the domain with second entries in `𝔤^c` lie in the space `𝔘 X`. (In the core every pair has its second entry in `𝔤^c`; here the
  domain contains with a pair also those which differ from it at the bonds which are not interior, by any matrix, `interior_local`.) -/
  domain_subset : ∀ X ∈ Cubes.domains π.num, ∀ q ∈ R.domain X, (∀ b, q.J b ∈ G.lieC) → q ∈ 𝔘 X
  /-- The domain is invariant under the gauge transformations with values in `G`. -/
  gauge_mem : ∀ X ∈ Cubes.domains π.num, ∀ q ∈ R.domain X, ∀ w : Site n → GLN,
    (∀ x, w x ∈ G.carrier) → q.gauge w ∈ R.domain X
  /-- The domain contains the trivial pair. -/
  trivial_mem : ∀ X ∈ Cubes.domains π.num, PairOn.trivial ∈ R.domain X
  /-- The term is holomorphic along the families of its domain. -/
  holomorphicAlong : ∀ X ∈ Cubes.domains π.num,
    PairOn.HolomorphicAlong G Set.univ (R.domain X) (R X)
  /-- Equal values at two real pairs of the domain related by a gauge transformation with values
  in `G`. -/
  gauge_invariant : ∀ X ∈ Cubes.domains π.num, ∀ q ∈ R.domain X, q.IsReal G → ∀ u : Site n → GLN,
    (∀ x, u x ∈ G.carrier) → R X (q.gauge u) = R X q
  /-- The domain and the value depend on the second entry at the interior bonds of `X^{∼w}` only. -/
  interior_local : ∀ X ∈ Cubes.domains π.num, ∀ q q' : PairOn N (R.sites X), q.EqInner q' →
    (q ∈ R.domain X ↔ q' ∈ R.domain X) ∧ R X q = R X q'
  /-- The bound `|𝐑(X, q)| ≤ ϱ e^{-κ d_j(X)}` on the domain. -/
  norm_le : ∀ X ∈ Cubes.domains π.num, ∀ q ∈ R.domain X, ‖R X q‖ ≤ ϱ * Real.exp (-κ * π.linSize X)
  /-- Covariance under the translations which preserve `𝗋_j`, whenever one side is defined. -/
  translationCovariant : ∀ X ∈ Cubes.domains π.num, FitsHalfTorus (R.sites X) → ∀ u : π.Idx,
    π.centre u ∈ Set.range ρ.centre → ∀ q : PairOn N (R.sites X),
      (q ∈ R.domain X ∨ q.translate (π.centre u) (R.sites_vadd u X) ∈ R.domain (u +ᵥ X)) →
        q ∈ R.domain X ∧ q.translate (π.centre u) (R.sites_vadd u X) ∈ R.domain (u +ᵥ X) ∧
          R (u +ᵥ X) (q.translate (π.centre u) (R.sites_vadd u X)) = R X q
  /-- Covariance under the coordinate permutations of the torus, and under their compositions with
  the translations which preserve `𝗋_j` if `X^{∼w}` fits in half the torus, at the real pairs,
  whenever one side is defined. -/
  isometryCovariant : ∀ X ∈ Cubes.domains π.num, ∀ h : LatticeSymm π.num, (∀ μ, h.sign μ = true) →
    π.centre h.shift ∈ Set.range ρ.centre → (FitsHalfTorus (R.sites X) ∨ h.shift = 0) →
    ∀ q : PairOn N (R.sites X), q.IsReal G →
      (q ∈ R.domain X ∨ q.transport (π.liftSymm h) (R.sites_image h X) ∈
        R.domain (X.image h.site)) →
        q ∈ R.domain X ∧ q.transport (π.liftSymm h) (R.sites_image h X) ∈
          R.domain (X.image h.site) ∧
          R (X.image h.site) (q.transport (π.liftSymm h) (R.sites_image h X)) = R X q

/-- The terms of the family take real values at the real pairs of their domains (ledger #80). -/
def IsRealOnReal : Prop := ∀ X, PairOn.IsRealOn G (R.domain X) (R X)

/-- **The term `𝐑'(X, ·)` is the term `𝐑(X, ·)`**: the same set `X^{∼w}`, the same domain and the
same values (Core, `def:local-density`(L): "is a term of the other, with the same function"). -/
def SameTermAt (R R' : RTermFamily N π) (X : Finset π.Idx) : Prop :=
  ∃ h : R'.sites X = R.sites X, ∀ q : PairOn N (R.sites X),
    (q ∈ R.domain X ↔ q.restrict h.subset ∈ R'.domain X) ∧ R X q = R' X (q.restrict h.subset)

variable {R} {X : Finset π.Idx}

theorem SameTermAt.refl (R : RTermFamily N π) (X : Finset π.Idx) : R.SameTermAt R X :=
  ⟨rfl, fun _ ↦ ⟨Iff.rfl, rfl⟩⟩

theorem SameTermAt.symm {R' : RTermFamily N π} (h : R.SameTermAt R' X) : R'.SameTermAt R X := by
  obtain ⟨hs, h⟩ := h
  refine ⟨hs.symm, fun q ↦ ?_⟩
  have := h (q.restrict hs.symm.subset)
  simp only [PairOn.restrict_restrict] at this
  exact ⟨this.1.symm, this.2.symm⟩

theorem SameTermAt.trans {R' R'' : RTermFamily N π} (h : R.SameTermAt R' X)
    (h' : R'.SameTermAt R'' X) : R.SameTermAt R'' X := by
  obtain ⟨hs, h⟩ := h
  obtain ⟨hs', h'⟩ := h'
  refine ⟨hs'.trans hs, fun q ↦ ?_⟩
  have := h' (q.restrict hs.subset)
  simp only [PairOn.restrict_restrict] at this
  exact ⟨(h q).1.trans this.1, (h q).2.trans this.2⟩

end RTermFamily

/-! ### Boundary terms and relic terms -/

variable (N n) in
/-- Fields of all the scales: for every scale `i` a `1`-form with values in `M_N(ℂ)`; the entry
`i` holds the fields of the scale `i`, which live on the bonds of `T^{(i-1)}`, the value at a bond
`(x, x + a_{i-1} e_μ)` being recorded at `(μ, x)`.  The fluctuation fields of a label and the
boundary fields `h_i` (Core, `def:other-terms`(ii), `def:boundary-field`) are of this kind. -/
abbrev ScaleForms := ℕ → Form1 N n

/-- The rotation `Ad_u` of fields of all the scales by a complex gauge transformation `u` of the
fine sites: `(Ad_u F)_i(b) = Ad_{u(b₋)} F_i(b)` (Core, `def:other-terms`(ii)). -/
def adForms {ι : Type*} (u : Site n → GLN) (F : ι → Form1 N n) : ι → Form1 N n :=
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
  /-- `θ_i ∈ (0, 1]`. -/
  rotation_mem : ∀ i, 1 ≤ i → i ≤ j → ρ.rotation i ∈ Set.Ioc 0 1
  /-- `λ ∈ {7/8, 1}`. -/
  margin_eq : ρ.margin = 7 / 8 ∨ ρ.margin = 1
  /-- `𝔡_i ∈ (0, 1]`. -/
  field_mem : ∀ i, 1 ≤ i → i ≤ j → ρ.field i ∈ Set.Ioc 0 1

variable (G : GaugeGroup N)

/-- **A rotation for a boundary term at scale `j` with the support `S`** (Core,
`def:other-terms`(ii), `eq:rotation-bound`): a complex gauge transformation `r` of the sites of
`S`, with values in `G^c`, such that `‖Ad_{r(x)}^{±1}‖ ≤ 1 + λ θ_i 2^{-(j-i)}` at every site `x`
of `S` in a layer `Ω_i \ Ω_{i+1}`, `1 ≤ i ≤ j`, of the sequence `Ω` of the label, and at the sites of
`S` outside `Ω₁` with `i = 1`: a bond of `𝖻(Ω₁)` can start there, and the outer field is rotated at
the first end of its bond (`FINDINGS.md`, F640).  Its values off `S` do not enter. -/
def IsRotation (Ω : ℕ → Finset (Site n)) (ρ : BoundaryRadii) (j : ℕ) (S : Finset (Site n))
    (r : Site n → GLN) : Prop :=
  ∀ x ∈ S, r x ∈ G.complexified ∧ ∀ i, 1 ≤ i → i ≤ j → (x ∈ Ω i ∨ i = 1) → x ∉ Ω (i + 1) →
    AdBound (r x) (1 + ρ.margin * ρ.rotation i * 2⁻¹ ^ (j - i))

/-- **A boundary field for a term at scale `j`** (Core, `def:other-terms`(ii),
`eq:boundary-field-bound`): a family `h = (h_{i+1})_{i < j}` of `1`-forms, with values in `𝔤^c`
and `‖h_{i+1}(b)‖ < ½ 𝔡_{i+1} (1 + λ 2^{-(j-i-1)})` on the set `Sb (i + 1)` of bonds (the bonds of
`𝖲_{i+1}` in the support of the term).  The Core's boundary field is a function on these bonds
only; its values elsewhere are not constrained, and the terms do not depend on them
(`BoundaryFamily.IsBoundaryShape.boundary_local`). -/
def IsBoundaryField (ρ : BoundaryRadii) (j : ℕ) (Sb : ℕ → Set (Fin 4 × Site n))
    (h : Fin j → Form1 N n) : Prop :=
  ∀ (i : Fin j) μ x, (μ, x) ∈ Sb (i + 1) → h i μ x ∈ G.lieC ∧
    ‖h i μ x‖ < ρ.field (i + 1) * (1 + ρ.margin * 2⁻¹ ^ (j - (i + 1))) / 2

/-- `‖W - 1‖ ≤ c` and `‖W⁻¹ - 1‖ ≤ c` in the operator norm (Core, `eq:anchor-rotation`). -/
def AnchorBound (W : GLN) (c : ℝ) : Prop := ‖(W : Mat) - 1‖ ≤ c ∧ ‖((W⁻¹ : GLN) : Mat) - 1‖ ≤ c

/-- The identity satisfies the anchor bound for every `c ≥ 0`. -/
theorem anchorBound_one {c : ℝ} (hc : 0 ≤ c) : AnchorBound (1 : GLN) c := by
  simp [AnchorBound, hc]

/-- **Two pairs on `X` agree off the bonds of `K`**: they have the same values at the bonds of
`X` which are not bonds of `K` (Core, `def:other-terms`(ii): "independent of the fields on" a set,
the fields on a set being those on its bonds). -/
def PairOn.EqOff (K : Finset (Site n)) {X : Finset (Site n)} (q q' : PairOn N X) : Prop :=
  ∀ b : bondsIn X, (b : Fin 4 × Site n) ∉ bondsIn K → q.U b = q'.U b ∧ q.J b = q'.J b

theorem PairOn.EqOff.refl (K : Finset (Site n)) {X : Finset (Site n)} (q : PairOn N X) :
    q.EqOff K q :=
  fun _ _ ↦ ⟨rfl, rfl⟩

/-- **The sets of a label which the families of boundary terms at the scale `j` read** (Core,
`def:other-terms`(ii)), on the grid `π = π_j`: the support `X^♮` of the term of a domain `X` for a
width `w` and a range `k`; the part of the support at whose bonds of `𝖲_i` a term reads the
boundary field (`X^{∼w}`, `(X^{∼w} ∩ Z_j^{[k]})^{[k]}` and the sets `(X̂^+_{r,j})^{∼1}`); the
bound `⌊R_j/8⌋ + 4` of the range; and the lengths
`L^{i-1}` of the bonds of `T^{(i-1)}`, which carry the fields of the scale `i`.  The sets of a
label are `Label.boundaryGeometry` (`Core/BoundaryGeometry.lean`).

The part at which the boundary field is read is a family of pieces (`fieldReach`): the Core reads
`h_i(b)` at the bonds `b` which lie in one of the pieces, and a bond with its ends in two different
pieces is not read (`BoundaryGeometry.reachBondsIn`). -/
structure BoundaryGeometry (π : CubeGrid n) where
  /-- The support `X^♮` of the term of the domain `X`, for the width `w` and the range `k`. -/
  support : ℕ → ℕ → Finset π.Idx → Finset (Site n)
  /-- The pieces of the support at whose bonds of `𝖲_i` the term reads the boundary field: a bond
  is read if it lies in one of them. -/
  fieldReach : ℕ → ℕ → Finset π.Idx → Finset (Finset (Site n))
  /-- The bound of the range. -/
  maxRange : ℕ
  /-- The length, in fine units, of the bonds which carry the fields of the scale `i`. -/
  bondLength : ℕ → ℕ

namespace BoundaryGeometry

variable {π : CubeGrid n} (geo : BoundaryGeometry π)

/-- The bonds `(μ, x)`, from `x` to `x + L^{i-1} e_μ`, of the fields of the scale `i` with both
ends in `Y`. -/
def fieldBondsIn (Y : Finset (Site n)) (i : ℕ) : Set (Fin 4 × Site n) :=
  {b | b.2 ∈ Y ∧ b.2 + geo.bondLength i • unit n b.1 ∈ Y}

omit [NeZero n] in
theorem fieldBondsIn_mono {Y Y' : Finset (Site n)} (h : Y ⊆ Y') (i : ℕ) :
    geo.fieldBondsIn Y i ⊆ geo.fieldBondsIn Y' i :=
  fun _ hb ↦ ⟨h hb.1, h hb.2⟩

/-- The bonds of the set `S i = 𝖲_i` with both ends in `Y` (for `Y` the support `X^♮` of a
boundary term). -/
def boundaryBondsIn (S : ℕ → Set (Fin 4 × Site n)) (Y : Finset (Site n)) (i : ℕ) :
    Set (Fin 4 × Site n) :=
  S i ∩ geo.fieldBondsIn Y i

omit [NeZero n] in
theorem boundaryBondsIn_mono (S : ℕ → Set (Fin 4 × Site n)) {Y Y' : Finset (Site n)}
    (h : Y ⊆ Y') (i : ℕ) : geo.boundaryBondsIn S Y i ⊆ geo.boundaryBondsIn S Y' i :=
  Set.inter_subset_inter_right _ (geo.fieldBondsIn_mono h i)

/-- The bonds of the set `S i = 𝖲_i` which lie in one of the pieces `geo.fieldReach w k X` of the
reach of the boundary field of the term of the domain `X`, for the width `w` and the range `k`
(Core, `def:other-terms`(ii): the bonds of `𝖲_i` "which lie in `X^{∼w}`, in the set
`(X^{∼w} ∩ Z_j^{[k_j]})^{[k_j]}`, or in" a set `(X̂^+_{r,j})^{∼1}`). -/
def reachBondsIn (S : ℕ → Set (Fin 4 × Site n)) (w k : ℕ) (X : Finset π.Idx) (i : ℕ) :
    Set (Fin 4 × Site n) :=
  ⋃ A ∈ geo.fieldReach w k X, geo.boundaryBondsIn S A i

omit [NeZero n] in
theorem mem_reachBondsIn {S : ℕ → Set (Fin 4 × Site n)} {w k : ℕ} {X : Finset π.Idx} {i : ℕ}
    {b : Fin 4 × Site n} :
    b ∈ geo.reachBondsIn S w k X i ↔ ∃ A ∈ geo.fieldReach w k X, b ∈ geo.boundaryBondsIn S A i := by
  simp [reachBondsIn]

omit [NeZero n] in
/-- If the pieces of the reach lie in `Y`, the bonds read lie in the bonds of `S i` in `Y`. -/
theorem reachBondsIn_subset {S : ℕ → Set (Fin 4 × Site n)} {w k : ℕ} {X : Finset π.Idx}
    {Y : Finset (Site n)} (h : ∀ A ∈ geo.fieldReach w k X, A ⊆ Y) (i : ℕ) :
    geo.reachBondsIn S w k X i ⊆ geo.boundaryBondsIn S Y i :=
  Set.iUnion₂_subset fun A hA ↦ geo.boundaryBondsIn_mono S (h A hA) i

/-- **Two fluctuation fields agree off the bonds of `K`**: at every scale `i` they have the same
values at the bonds of the fields of the scale `i` which are not bonds of `K`. -/
def FieldsEqOff (K : Finset (Site n)) (F F' : ScaleForms N n) : Prop :=
  ∀ i μ x, (μ, x) ∉ geo.fieldBondsIn K i → F i μ x = F' i μ x

omit [NeZero n] in
theorem FieldsEqOff.refl (K : Finset (Site n)) (F : ScaleForms N n) : geo.FieldsEqOff K F F :=
  fun _ _ _ _ ↦ rfl

end BoundaryGeometry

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

/-- The family of vanishing boundary terms: the width and the range `0`, empty supports, and
all the triples in its domains.  It is not in the classes of boundary terms; their witness is
`BoundaryFamily.vanishing` (`Core/VanishingTerms.lean`). -/
instance : Zero (BoundaryFamily N π j P) := ⟨⟨0, 0, fun _ ↦ ∅, fun _ _ _ ↦ Set.univ,
  fun _ _ _ _ _ _ ↦ 0⟩⟩

@[simp] theorem zero_width : (0 : BoundaryFamily N π j P).width = 0 := rfl

@[simp] theorem zero_range : (0 : BoundaryFamily N π j P).range = 0 := rfl

@[simp] theorem zero_support (X : Finset π.Idx) : (0 : BoundaryFamily N π j P).support X = ∅ :=
  rfl

/-- **The term of the domain `X` vanishes identically** (Core, `eq:countable`): it vanishes on its
domain, at every fluctuation field and every value of the pending variables. -/
def VanishesAt (X : Finset π.Idx) : Prop :=
  ∀ F p, ∀ x ∈ B.domain X F p, B X x.1 F p x.2.1 x.2.2 = 0

theorem zero_vanishesAt (X : Finset π.Idx) : (0 : BoundaryFamily N π j P).VanishesAt X :=
  fun _ _ _ _ ↦ rfl

@[simp]
theorem zero_domain (X : Finset π.Idx) (F : ScaleForms N n) (p : P) :
    (0 : BoundaryFamily N π j P).domain X F p = Set.univ := rfl

@[simp]
theorem zero_apply (X : Finset π.Idx) (q : PairOn N ((0 : BoundaryFamily N π j P).support X))
    (F : ScaleForms N n) (p : P) (r : Site n → GLN) (h : Fin j → Form1 N n) :
    (0 : BoundaryFamily N π j P) X q F p r h = 0 := rfl

/-- The embedding of the triples `(q, r, h)` into the complex vector space in which the
holomorphy jointly in the pair, the rotation and the boundary field is stated. -/
def tripleEmbedding (X : Finset π.Idx) :
    PairOn N (B.support X) × (Site n → GLN) × (Fin j → Form1 N n) →
      PairOn.Ambient N (B.support X) × (Site n → Mat) × (Fin j → Form1 N n) :=
  fun t ↦ (t.1.toAmbient, fun x ↦ (t.2.1 x : Mat), t.2.2)

variable (G)

/-- The arguments `(q, F, r, h)` of a boundary term are real: the pair has its values in `G` and
`𝔤`, the rotation in `G`, and the fluctuation fields and the boundary field in `𝔤` (Core,
`def:other-terms`(iii)).  The boundary field is asked to be real at every bond; for a family with
the shape of boundary terms the reality on the bonds of `𝖲_i` suffices
(`IsBoundaryShape.im_eq_zero`). -/
def IsRealArg {S : Finset (Site n)} (q : PairOn N S) (F : ScaleForms N n) (r : Site n → GLN)
    (h : Fin j → Form1 N n) : Prop :=
  q.IsReal G ∧ (∀ i μ x, F i μ x ∈ G.lie) ∧ (∀ x, r x ∈ G.carrier) ∧ ∀ i μ x, h i μ x ∈ G.lie

/-- **The properties of a family of boundary terms other than the bound** (Core,
`def:other-terms`(ii)), at the domains `X ∈ 𝒟`, inside the spaces `𝔘̃ X = 𝔘̃^c_j(X^♮; α̃₀, α̃₁)`
of `def:pair-space-layers`, with the sequence `Ω` of the label, the numbers `ρ` of the family, the
sets `geo` of the label (`BoundaryGeometry`), the sets `S i = 𝖲_i` of bonds of the boundary
fields, and for every domain `X` a set `adm X` of rotations at which the domain of the term is asked to be invariant under
the gauge transformations with values in `G` (all rotations, `Set.univ`, for a term which does not depend on pending variables;
the rotations with `eq:anchor-rotation` at the anchors of the relic regions for a term which does, `def:other-terms`(iii),
`BoundaryFamily.anchoredRotations`):

* the width is `0` or `3`, the range is at most `⌊R_j/8⌋ + 4`, and the numbers have their ranges;
* the support is the support `X^♮` of the label for the width and the range of the family (which
  contains `X^{∼w}` for the sets of a label);
* for all fluctuation fields `F` and pending variables `p` the pairs of the domain lie in `𝔘̃ X`,
  and its rotations and boundary fields are admissible (the boundary fields on the bonds of `𝖲_i`
  in `X^♮`);
* the domain is mapped to itself by the simultaneous gauge transformations `u` with values in `G`
  of the pair, the rotation and the boundary field, for which the new rotation `u r` lies in
  `adm X`;
* the term is holomorphic jointly in the pair, the rotation and the boundary field along the
  families of its domain with values in `G^c × G^c × 𝔤^c`, and invariant at real arguments under the
  simultaneous gauge transformations with values in `G` at which both sides are defined;
* it is a function of the rotation on the sites of `X^♮` only and of the boundary field on the
  bonds of `𝖲_i` in `X^♮` only, and it depends on the boundary field only at the bonds of `𝖲_i`
  in `X^{∼w}`, in `(X^{∼w} ∩ Z_j^{[k_j]})^{[k_j]}` and in the sets `(X̂^+_{r,j})^{∼1}`;
* it is independent of the fluctuation fields of the scales above `j`. -/
structure IsBoundaryShape (𝒟 : Set (Finset π.Idx))
    (𝔘 : (X : Finset π.Idx) → Set (PairOn N (B.support X))) (Ω : ℕ → Finset (Site n))
    (ρ : BoundaryRadii) (geo : BoundaryGeometry π) (S : ℕ → Set (Fin 4 × Site n))
    (adm : Finset π.Idx → Set (Site n → GLN)) : Prop where
  /-- The width is `0` or `3`. -/
  width_eq : B.width = 0 ∨ B.width = 3
  /-- The range is at most `⌊R_j/8⌋ + 4`. -/
  range_le : B.range ≤ geo.maxRange
  /-- The numbers of the family have their ranges. -/
  radii_valid : ρ.IsValid j
  /-- The support is the support `X^♮` of the label, for the width and the range of the
  family. -/
  support_eq : ∀ X ∈ 𝒟, B.support X = geo.support B.width B.range X
  /-- The pairs of the domain with second entries in `𝔤^c` lie in the space `𝔘 X`, as for the `𝐑`-terms. -/
  domain_subset : ∀ X ∈ 𝒟, ∀ F p, ∀ t ∈ B.domain X F p, (∀ b, t.1.J b ∈ G.lieC) → t.1 ∈ 𝔘 X
  /-- The rotations and boundary fields of the domain are admissible. -/
  domain_admissible : ∀ X ∈ 𝒟, ∀ F p, ∀ t ∈ B.domain X F p,
    IsRotation G Ω ρ j (B.support X) t.2.1 ∧
      IsBoundaryField G ρ j (geo.boundaryBondsIn S (B.support X)) t.2.2
  /-- The domain is invariant under the gauge transformations `u` with values in `G` for which
  the rotation `u r` is admissible. -/
  gauge_mem : ∀ X ∈ 𝒟, ∀ F p, ∀ t ∈ B.domain X F p, ∀ u : Site n → GLN,
    (∀ x, u x ∈ G.carrier) → u * t.2.1 ∈ adm X →
      (t.1.gauge u, u * t.2.1, adForms u t.2.2) ∈ B.domain X F p
  /-- Holomorphic jointly in the pair, the rotation and the boundary field. -/
  holomorphicAlong : ∀ X ∈ 𝒟, ∀ F p,
    HolomorphicAlongFamilies (B.tripleEmbedding X) Set.univ
      (B.domain X F p ∩ {t | t.1.MemComplexified G ∧ (∀ x, t.2.1 x ∈ G.complexified) ∧
        ∀ (i : Fin j) μ x, (μ, x) ∈ geo.boundaryBondsIn S (B.support X) (i + 1) →
          t.2.2 i μ x ∈ G.lieC})
      fun t ↦ B X t.1 F p t.2.1 t.2.2
  /-- `𝐁(X, q^u, Ad_{ur} F, Ad_u h) = 𝐁(X, q, Ad_r F, h)` at real arguments, for the gauge
  transformations `u` with values in `G` for which both sides are defined. -/
  gauge_invariant : ∀ X ∈ 𝒟, ∀ F p, ∀ t ∈ B.domain X F p, IsRealArg G t.1 F t.2.1 t.2.2 →
    ∀ u : Site n → GLN, (∀ x, u x ∈ G.carrier) →
    (t.1.gauge u, u * t.2.1, adForms u t.2.2) ∈ B.domain X F p →
    B X (t.1.gauge u) F p (u * t.2.1) (adForms u t.2.2) = B X t.1 F p t.2.1 t.2.2
  /-- The rotation is a gauge transformation of the sites of `X^♮`. -/
  rotation_local : ∀ X ∈ 𝒟, ∀ F p q h, ∀ r r' : Site n → GLN, (∀ x ∈ B.support X, r x = r' x) →
    ((q, r, h) ∈ B.domain X F p ↔ (q, r', h) ∈ B.domain X F p) ∧ B X q F p r h = B X q F p r' h
  /-- The boundary field is a function on the bonds of `𝖲_i` in `X^♮`: the domain and the term
  depend on it through its values there only. -/
  boundary_local : ∀ X ∈ 𝒟, ∀ F p q r, ∀ h h' : Fin j → Form1 N n,
    (∀ (i : Fin j) μ x, (μ, x) ∈ geo.boundaryBondsIn S (B.support X) (i + 1) →
      h i μ x = h' i μ x) →
    ((q, r, h) ∈ B.domain X F p ↔ (q, r, h') ∈ B.domain X F p) ∧ B X q F p r h = B X q F p r h'
  /-- The term depends on the boundary field only at the bonds of `𝖲_i` which lie in one of the
  pieces `BoundaryGeometry.fieldReach` of the support. -/
  boundary_reach : ∀ X ∈ 𝒟, ∀ F p q r, ∀ h h' : Fin j → Form1 N n,
    (q, r, h) ∈ B.domain X F p → (q, r, h') ∈ B.domain X F p →
    (∀ (i : Fin j) μ x, (μ, x) ∈ geo.reachBondsIn S B.width B.range X (i + 1) →
      h i μ x = h' i μ x) →
    B X q F p r h = B X q F p r h'
  /-- The term depends on the fluctuation fields at scales `i ≤ j` only. -/
  scale_local : ∀ X ∈ 𝒟, ∀ F F' : ScaleForms N n, (∀ i ≤ j, F i = F' i) → ∀ p,
    B.domain X F p = B.domain X F' p ∧ ∀ q r h, B X q F p r h = B X q F' p r h

/-- **A family of boundary terms with the bound `B₀ e^{-κ d_j(X)}`** (Core,
`def:other-terms`(ii)): the properties of `IsBoundaryShape` and the bound on the domain. -/
structure IsBounded (𝒟 : Set (Finset π.Idx))
    (𝔘 : (X : Finset π.Idx) → Set (PairOn N (B.support X))) (Ω : ℕ → Finset (Site n))
    (ρ : BoundaryRadii) (geo : BoundaryGeometry π) (S : ℕ → Set (Fin 4 × Site n))
    (adm : Finset π.Idx → Set (Site n → GLN)) (B₀ κ : ℝ) :
    Prop extends B.IsBoundaryShape G 𝒟 𝔘 Ω ρ geo S adm where
  /-- The bound `|𝐁(X, q, Ad_r F, h)| ≤ B₀ e^{-κ d_j(X)}` on the domain. -/
  norm_le : ∀ X ∈ 𝒟, ∀ F p, ∀ t ∈ B.domain X F p,
    ‖B X t.1 F p t.2.1 t.2.2‖ ≤ B₀ * Real.exp (-κ * π.linSize X)

/-- **The terms read the pairs on `X^♮ ∩ W` only** (Core, `def:label`: for a domain `X` of a term
with a label of the support `W`, a pair on `X` is a pair on the bonds of `X ∩ W`): at the domains
of `𝒟`, the domain and the value of a boundary term depend on the pair through its restriction
to the bonds of `X^♮ ∩ W` only, and on the second entry only at the interior bonds of `X^♮ ∩ W`
(`def:other-terms`, the sentence after (iii)). -/
def ReadsOn (𝒟 : Set (Finset π.Idx)) (W : Finset (Site n)) : Prop :=
  ∀ X ∈ 𝒟, ∀ F p r h, ∀ q q' : PairOn N (B.support X),
    (q.restrict inter_subset_left).EqInner (q'.restrict (inter_subset_left (s₂ := W))) →
      ((q, r, h) ∈ B.domain X F p ↔ (q', r, h) ∈ B.domain X F p) ∧ B X q F p r h = B X q' F p r h

/-- **The term of the domain `X` takes real values at the real arguments of its domain**
(ledger #80; Core, `def:other-terms`(iii) for the relic terms). -/
def IsRealAt (X : Finset π.Idx) : Prop :=
  ∀ F p, ∀ t ∈ B.domain X F p, IsRealArg G t.1 F t.2.1 t.2.2 → (B X t.1 F p t.2.1 t.2.2).im = 0

/-- **The terms take real values at the real arguments of their domains** (ledger #80). -/
def IsRealOnReal : Prop := ∀ X, B.IsRealAt G X

variable {G} in
/-- For a family with the shape of a family of boundary terms, the reality at the real arguments
gives the reality at the arguments whose boundary field is real on the bonds of `𝖲_i` in `X^♮`
only, the Core's boundary field being a function on these bonds
(`IsBoundaryShape.boundary_local`). -/
theorem IsBoundaryShape.im_eq_zero {𝒟 : Set (Finset π.Idx)}
    {𝔘 : (X : Finset π.Idx) → Set (PairOn N (B.support X))} {Ω : ℕ → Finset (Site n)}
    {ρ : BoundaryRadii} {geo : BoundaryGeometry π} {S : ℕ → Set (Fin 4 × Site n)}
    {adm : Finset π.Idx → Set (Site n → GLN)} (hB : B.IsBoundaryShape G 𝒟 𝔘 Ω ρ geo S adm)
    (hR : B.IsRealOnReal G) {X : Finset π.Idx}
    (hX : X ∈ 𝒟) {F : ScaleForms N n} {p : P} {q : PairOn N (B.support X)} {r : Site n → GLN}
    {h : Fin j → Form1 N n} (ht : (q, r, h) ∈ B.domain X F p) (hq : q.IsReal G)
    (hF : ∀ i μ x, F i μ x ∈ G.lie) (hr : ∀ x, r x ∈ G.carrier)
    (hh : ∀ (i : Fin j) μ x, (μ, x) ∈ geo.boundaryBondsIn S (B.support X) (i + 1) →
      h i μ x ∈ G.lie) :
    (B X q F p r h).im = 0 := by
  classical
  let h' : Fin j → Form1 N n := fun i μ x ↦
    if (μ, x) ∈ geo.boundaryBondsIn S (B.support X) (i + 1) then h i μ x else 0
  have hloc := hB.boundary_local X hX F p q r h h' fun i μ x hb ↦ by simp [h', hb]
  rw [hloc.2]
  refine hR X F p (q, r, h') (hloc.1.1 ht) ⟨hq, hF, hr, fun i μ x ↦ ?_⟩
  by_cases hb : (μ, x) ∈ geo.boundaryBondsIn S (B.support X) (i + 1)
  · simpa [h', hb] using hh i μ x hb
  · simpa [h', hb] using G.zero_mem_lie

/-- **The term of the domain `X` does not depend on the pending variables**: its domain is the same
at all values of the pending variables, and so are its values (Core,
`def:other-terms`(iii): "a term which depends on pending variables"). The values off the domain, which have no
meaning in the Core, are included, so that every function formed with the term is free of the pending variables. -/
def PendingFree (X : Finset π.Idx) : Prop :=
  ∀ F p p', B.domain X F p = B.domain X F p' ∧ ∀ q r h, B X q F p r h = B X q F p' r h

theorem zero_pendingFree (X : Finset π.Idx) : (0 : BoundaryFamily N π j P).PendingFree X :=
  fun _ _ _ ↦ ⟨rfl, fun _ _ _ ↦ rfl⟩

/-- A family whose domains and terms do not involve the pending variables is pending-free. -/
theorem pendingFree_of_forall {X : Finset π.Idx}
    (h : ∀ F p p', B.domain X F p = B.domain X F p' ∧ ∀ q r h, B X q F p r h = B X q F p' r h) :
    B.PendingFree X :=
  h

/-- **The terms read the rotation through the rotated fluctuation fields and the anchors only** (Core, `def:other-terms`(ii): the term is
`𝐁(X, q, Ad_r F, h)`, a function of the rotated fields; (iii): for a term which depends on pending variables, `Ad_r F` stands, as far as these are
concerned, for an argument which depends on `r` through its values at the anchors of the region): the rotations `r` and `rs` give the same value if
`s` has its values in `G`, keeps the fluctuation fields of the scales `1 ≤ i ≤ j` on `X^♮`, and is `1` at the sites of `anchors X`. The domain itself is
constrained by the bound `eq:rotation-bound` at every site of `X^♮`, so both rotations are asked to lie in it. The set `anchors X` consists of the
anchors of the regions on whose pending variables the term of `X` may depend; it is empty if there is no such region. The clause is stated for `s` with
values in `G`, which is what a step uses: a term of an earlier scale is read at a rotation `u⁻¹r`, and `u⁻¹rs` differs from it by the same `s`. -/
def ReadsRotatedFields (𝒟 : Set (Finset π.Idx)) (anchors : Finset π.Idx → Finset (Site n)) : Prop :=
  ∀ X ∈ 𝒟, ∀ F p q r s h, (∀ x, s x ∈ G.carrier) → (q, r, h) ∈ B.domain X F p → (q, r * s, h) ∈ B.domain X F p →
    (∀ i, 1 ≤ i → i ≤ j → ∀ μ, ∀ x ∈ B.support X, Ad (s x) (F i μ x) = F i μ x) →
      (∀ y ∈ anchors X, s y = 1) → B X q F p (r * s) h = B X q F p r h

/-- **The admissible rotations of a term with anchors** (Core, `def:other-terms`(iii)): every
rotation if the term of the domain `X` does not depend on the pending variables; otherwise the
rotations `r` with `‖r(y)^{±1} - 1‖ ≤ c` at the anchors `y` (`eq:anchor-rotation`, with
`c = λ θ^a_m 2^{-(j-m)}`).  The invariance of the domain of a term which depends on pending
variables under the gauge transformations `u` is asked at the `u` for which `u r` is admissible
("for which `ug` satisfies `eq:anchor-rotation` in particular"). -/
def anchoredRotations (X : Finset π.Idx) (anchors : Finset (Site n)) (c : ℝ) :
    Set (Site n → GLN) :=
  {r | B.PendingFree X ∨ ∀ y ∈ anchors, AnchorBound (r y) c}

theorem anchoredRotations_eq_univ {X : Finset π.Idx} (hB : B.PendingFree X)
    (anchors : Finset (Site n)) (c : ℝ) : B.anchoredRotations X anchors c = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ Or.inl hB

theorem mem_anchoredRotations_iff {X : Finset π.Idx} (hB : ¬ B.PendingFree X)
    {anchors : Finset (Site n)} {c : ℝ} {r : Site n → GLN} :
    r ∈ B.anchoredRotations X anchors c ↔ ∀ y ∈ anchors, AnchorBound (r y) c := by
  simp [anchoredRotations, hB]

/-- **A relic term** of a relic region with the marked cube `□` (Core, `def:other-terms`(iii)):
a family of boundary terms at the scale `m` read at the domain `{□}`, with every property of a
boundary term except the bound, with the margin `7/8`; in the place of the bound, it is real and
bounded above at the real arguments of its domain, and any two of its values along a family of
the class `𝒜` (the families of the pairs of the sets `𝔈_m(□^♮; θρ)` of `def:evaluation-pairs`
which lie in its domain together with their real point, with holomorphic families of rotations
and of boundary fields) differ by at most `B₀ 𝒩_X`.  If it depends on the pending variables of
the region, its rotations satisfy `eq:anchor-rotation`, `‖r(y)^{±1} - 1‖ ≤ λ θ^a_m`, at the
anchors `y` of the region (`anchors`), with `θa = θ^a_m`; the invariance of its domain under the
gauge transformations `u` with values in `G` is then asked at the `u` for which `u r` satisfies
`eq:anchor-rotation` only (`anchoredRotations`).

The anchor condition `eq:anchor-move` is no clause of this structure: the Core requires such a term to be defined at the pairs with
that condition only, and no term is required to be defined on a whole space, so the condition enters where the domain of a term is shown to
contain a pair (`BoundaryRead.IsAnchored.contains`). The rotations of the boundary terms of the later scales which depend on the pending
variables of the region are those of `CoreTerm.boundaryRotations`. -/
structure IsRelicTerm (cube : π.Idx) (𝔘 : (X : Finset π.Idx) → Set (PairOn N (B.support X)))
    (Ω : ℕ → Finset (Site n)) (ρ : BoundaryRadii) (geo : BoundaryGeometry π)
    (S : ℕ → Set (Fin 4 × Site n))
    (𝒜 : Set (PolydiscFamily (PairOn N (B.support {cube}) × (Site n → GLN) × (Fin j → Form1 N n))))
    (B₀ 𝒩 : ℝ) (anchors : Finset (Site n)) (θa : ℝ) : Prop
    extends B.IsBoundaryShape G {{cube}} 𝔘 Ω ρ geo S
      (fun X ↦ B.anchoredRotations X anchors (ρ.margin * θa)) where
  /-- The margin is `7/8`. -/
  margin_eq : ρ.margin = 7 / 8
  /-- Real at the real arguments of the domain. -/
  isRealAt : B.IsRealAt G {cube}
  /-- Bounded above at the real arguments of the domain. -/
  bddAbove : ∃ M : ℝ, ∀ F p, ∀ t ∈ B.domain {cube} F p, IsRealArg G t.1 F t.2.1 t.2.2 →
    (B {cube} t.1 F p t.2.1 t.2.2).re ≤ M
  /-- Two values along a family of the constructions differ by at most `B₀ 𝒩_X`. -/
  dist_le : ∀ F p, ∀ φ ∈ 𝒜, φ.IsHolomorphic (B.tripleEmbedding {cube}) →
    Set.MapsTo φ.toFun φ.domain (B.domain {cube} F p) → ∀ s ∈ φ.domain, ∀ s' ∈ φ.domain,
      ‖B {cube} (φ.toFun s).1 F p (φ.toFun s).2.1 (φ.toFun s).2.2 -
        B {cube} (φ.toFun s').1 F p (φ.toFun s').2.1 (φ.toFun s').2.2‖ ≤ B₀ * 𝒩
  /-- `eq:anchor-rotation`: a term which depends on the pending variables is defined at the
  rotations with `‖r(y)^{±1} - 1‖ ≤ λ θ^a_m` at the anchors only. -/
  anchor_rotation : ¬ B.PendingFree {cube} → ∀ F p, ∀ t ∈ B.domain {cube} F p, ∀ y ∈ anchors,
    AnchorBound (t.2.1 y) (ρ.margin * θa)

/-- **Two values of the term of `X` along a family of the class `𝒜` differ by at most `b`**, for the families of
the domain of the term (the clause `dist_le` of a relic term). -/
def VariesBy (X : Finset π.Idx)
    (𝒜 : Set (PolydiscFamily (PairOn N (B.support X) × (Site n → GLN) × (Fin j → Form1 N n))))
    (b : ℝ) : Prop :=
  ∀ F p, ∀ φ ∈ 𝒜, φ.IsHolomorphic (B.tripleEmbedding X) →
    Set.MapsTo φ.toFun φ.domain (B.domain X F p) → ∀ s ∈ φ.domain, ∀ s' ∈ φ.domain,
      ‖B X (φ.toFun s).1 F p (φ.toFun s).2.1 (φ.toFun s).2.2 -
        B X (φ.toFun s').1 F p (φ.toFun s').2.1 (φ.toFun s').2.2‖ ≤ b

end BoundaryFamily

end WilsonLoop

end CoreLean
