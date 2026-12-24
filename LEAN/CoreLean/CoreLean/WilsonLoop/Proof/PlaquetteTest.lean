module

public import CoreLean.WilsonLoop.Core.LinfDist
public import CoreLean.WilsonLoop.Proof.BlockAverage
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.SoftPartition
public import CoreLean.WilsonLoop.Proof.SoftTestFunction
public import CoreLean.WilsonLoop.Core.TermExpansion

@[expose] public section

/-!
# The plaquette test of the fine field and the soft decomposition of the bare density

The steps of the construction divide the torus into cubes `□`, test the field near each cube,
and multiply the integrand by a decomposition of unity whose terms are labelled by the union
`P` of the cubes whose tests have failed (Core, `def:soft-test`; [WL]
`eq:soft-decomposition`).  This file formalises the plaquette test of the fine field
and the decomposition of the bare measure `ϱ₀ dU` which it produces, and the decomposition of a
measure by an arbitrary family of tests, which is what the steps do in general.

Here "the Core" is `Continuum Limit Drafts/BALABAN_CORE.tex` and [WL] is
`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`.

## The definitions of the Core

* Grids (Core, `def:grids`): the grid `π^M_j` of side `M a_j` is the family of the closed
  cubes `{z | |z - c|_∞ ≤ M a_j / 2}`, `c ∈ (M a_j ℤ / ℓ_𝕋 ℤ)⁴`.  The grids of a step are
  `𝗋_j = π^{M R_j}_j`, `𝗌_j = π^{L M₂ R_j}_j`, `𝗆_j = π^{M₂ R_j}_j` (Core, `def:parameters`(i)),
  all of odd side, since `L` is odd and `M`, `M₂`, `R_j` are powers of `L`.
* Enlargements (Core, `def:localisation`(ii)): `X^∼` is the union of `X` and of the
  cubes of the grid which touch a cube of `X`.  *For a union of cubes of `𝗌_j` the operation is
  that of the finer grid `𝗆_j`* (Core, `def:parameters`(ii)): so `□^∼` for `□ ∈ 𝗌_j`
  is `□` with one layer of cubes of side `M₂ R_j a_j = (side of □) / L` around it.
* The plaquette test (Core, `def:cube-minimiser`(ii), `eq:plaquette-test`): for
  `j = 0` and a gauge field `V₀` on `T^{(0)}`, `f_□(V₀)` is the supremum of `|V₀(∂p) - 1|` over
  the plaquettes `p ⊂ □^∼`.  The norm `|·|` is the Hilbert–Schmidt norm
  `|X| = (tr X^*X)^{1/2}` with the normalised trace (Core, `def:group`; the remark after
  `lem:action`: "the regularity conditions on the plaquettes are stated in this norm");
  it is `CoreLean.hs`.
* The soft test function and the decomposition (Core, `def:soft-test`; [WL]
  `def:soft-test-function`, `eq:soft-decomposition`): `CoreLean.WilsonLoop.softTerm`.

## Where the decomposition by the fine field enters

[WL] describes the plaquette tests of "the fine field in the first step"
(`sec:soft-test-functions`).  In the Core the first step (`def:step-regions`(i) at `n = 0`;
`thm:step-identity`) tests the field of the *next* scale: `𝖯` ranges over the unions of cubes of
`𝗌₁`, with the functions `f_{□'}(V₁)` at scale `1` of the average `V₁ = M(V₀)` and the threshold
`ε₁`, and these functions are read at the local minimiser `U_{1,□'}(V₁)` of the cube, which
`CoreLean` does not yet provide.  The density of the order `0` carries no test function (`χ₀ := 1`,
Core, `def:density`), and the test `f_□(V₀)` at `j = 0` appears in the Core only through
`lem:old-tests`(i) at `n = 0`, which shows that it passes on `Ω₁^∼` where the tests of
the first step pass.  The decomposition of `ϱ₀` by `f_□(V₀)` formalised here is therefore the
decomposition which [WL] `sec:soft-test-functions` describes, with the Core's definitions; it is not
the decomposition of the Core's first step.  The Core's decomposition is the image of a
decomposition of `ϱ₀` by the tests composed with the average
(`CoreLean.WilsonLoop.softPiece_renorm`): for every measurable family `F` of tests of `V₁`,
`Π_P (Tϱ₀) = T (Π_P ϱ₀)` with the tests `F ∘ M` of the fine field.

## Main definitions

* `CoreLean.WilsonLoop.plaquettesIn`: the positive plaquettes of the lattice with their four
  corners in a set of sites.
* `CoreLean.WilsonLoop.plaqDev`: `|V(∂p) - 1|`, in the Hilbert–Schmidt norm; it does not depend
  on the orientation of the plaquette (`CoreLean.WilsonLoop.plaqDev_swap`).
* `CoreLean.WilsonLoop.plaqTest`: the test `f_□(V) = sup_{p ⊂ D_□} |V(∂p) - 1|` of a family of
  sets of sites `D_□`.
* `CoreLean.WilsonLoop.enlargedSites`: the sites of the enlargement of a cube of a grid of odd
  side `s` on the lattice with `s * m` sites per side by `l` layers of cubes of side `s'`, an
  `ℓ^∞`-ball `CoreLean.WilsonLoop.siteBox`.
* `CoreLean.WilsonLoop.gridPlaqTest`: the plaquette test `f_□(V₀)` at `j = 0` for the cubes of a
  grid, with `□^∼` formed with the grid of side `s'`.
* `CoreLean.WilsonLoop.softPiece`: the term `Π_P ϱ = ϱ · χ(D \ P; f, t) χ^c(P; f, t)` of the soft
  decomposition of a measure.
* `CoreLean.WilsonLoop.plaquetteTerm`: the term `P` of the decomposition of `ϱ₀ dU` by the
  plaquette tests.
* `CoreLean.WilsonLoop.softExpansion`, `CoreLean.WilsonLoop.plaquetteExpansion`: the soft
  decomposition of a measure, and that of `ϱ₀ dU`, as expansions into terms
  (`CoreLean.WilsonLoop.TermExpansion`), with the measure `ϱ` (`toMeasure_softExpansion`).

## Main results

* `CoreLean.WilsonLoop.continuous_plaqTest`: the test is a continuous function of the field.
* `CoreLean.WilsonLoop.sum_softPiece`: `ϱ = ∑_{P ⊆ s} Π_P ϱ`, for every measure.
* `CoreLean.WilsonLoop.ae_softPiece`: `Π_P ϱ` lives on the fields at which the tests of the
  cubes outside `P` are below `(1 + κ_s) t` and those of the cubes of `P` above `t`.
* `CoreLean.WilsonLoop.sum_integral_softTerm_smul`,
  `CoreLean.WilsonLoop.sum_withDensityᵥ_softTerm`: the same decomposition for integrals and
  complex measures.
* `CoreLean.WilsonLoop.softPiece_renorm`: the decomposition commutes with `T`.
* `CoreLean.WilsonLoop.sum_plaquetteTerm`, `CoreLean.WilsonLoop.sum_plaquetteTerm_apply_univ`:
  `ϱ₀ dU = ∑_P Π_P ϱ₀`, and the total masses add up to `Z_K`.
* `CoreLean.WilsonLoop.ae_plaquetteTerm`: on the support of `Π_P ϱ₀` every plaquette in `□^∼`
  of a cube `□ ∉ P` has `|V(∂p) - 1| < (1 + κ_s) ε`, and every cube of `P` has a plaquette in
  `□^∼` with `|V(∂p) - 1| > ε`.
* `CoreLean.WilsonLoop.sum_numerator_plaquette`,
  `CoreLean.WilsonLoop.sum_bareComplexMeasure_plaquette`: the decomposition of the numerator
  `Z_K(𝒞)` and of the complex measure `N₀ dU`.
* `CoreLean.WilsonLoop.sum_renorm_plaquetteTerm`,
  `CoreLean.WilsonLoop.sum_renorm_plaquetteTerm_apply_univ`: `T ϱ₀ = ∑_P T Π_P ϱ₀`, and
  `Z_K = ∑_P (T Π_P ϱ₀)(𝕋)`.

## Implementation notes

* Lengths are in units of the fine spacing `a₀`.  A cube of `π^M_0` of side `s = M` (odd) with
  the centre `s c` contains the sites `x` with `|x - s c|_∞ ≤ (s - 1) / 2`, the distance being
  that of the torus (`CoreLean.Blocks.dinf`): no site lies on the boundary of a cube.  This cube
  is `CoreLean.WilsonLoop.CubeGrid.sites`.  The cubes of side `s` are indexed by
  `c ∈ (ℤ / m ℤ)⁴` on the lattice with `n = s m` sites per side, with the centre
  `scaleSite s c`.
* `□^∼` for a cube of side `s` and the finer grid of side `s'` (`s = L s'` in the Core) is the
  set of the sites with `|x - s c|_∞ ≤ (s - 1) / 2 + s'`.  In each coordinate the intervals of
  the finer grid which touch the interval of `□` are the `L` intervals of `□` and one on each
  side, and their union is the arc of the sites within `(s - 1)/2 + s'` of the centre; if these
  intervals cover the circle, every site satisfies the inequality, since `cd ≤ n / 2`.  This
  description of `□^∼` by its sites is used as the definition; it is not derived here from a
  formal notion of touching cubes.
* A plaquette is contained in a union `X` of cubes exactly when its four corners lie in `X`: the
  walls of the cubes pass through no site, so they cut the plaquette into at most four pieces,
  each containing one corner and contained in the cube of that corner.  `plaquettesIn` uses
  this.
* The Core takes the supremum over all plaquettes; `plaquettesIn` lists each plaquette once, as
  the positive plaquette `p_{μν}(x)`, `μ < ν`.  The other orientations and base corners of the
  same square have holonomies conjugate to `V(∂p)` or to its inverse, which have the same
  distance from `1` in the Hilbert–Schmidt norm; nothing here depends on this.
* `plaqTest` is formulated for an arbitrary finite family of sets of sites, indexed by any type
  `ι`, so that it applies to the grids of every step; `gridPlaqTest` is its instance for the
  cubes of a grid.  The supremum over no plaquette is `0`.
* The decomposition `softPiece` is formulated for an arbitrary measure and an arbitrary
  measurable family of tests with values in `[0, ∞]`, and so applies to the tests of the later
  steps as soon as they are defined.  It is the instance, for the weights `χ̄(f_□ / t)`, of the
  soft partition of a measure by any measurable weights in `[0, 1]`
  (`CoreLean.WilsonLoop.ForMathlib.MeasureTheory.SoftPartition`), from which its properties are
  derived.
-/

open MeasureTheory

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section PlaqTest

/-! ### Plaquettes in a set of sites -/

/-- The four corners `x`, `x + e_μ`, `x + e_ν`, `x + e_μ + e_ν` of the plaquette `p_{μν}(x)`. -/
def plaqCorners (x : Site n) (μ ν : Fin 4) : Finset (Site n) :=
  {x, x + unit n μ, x + unit n ν, x + unit n μ + unit n ν}

theorem mem_plaqCorners_self (x : Site n) (μ ν : Fin 4) : x ∈ plaqCorners x μ ν := by
  simp [plaqCorners]

/-- The corners of `p_{μν}(x)` and of `p_{νμ}(x)` agree. -/
theorem plaqCorners_comm (x : Site n) (μ ν : Fin 4) : plaqCorners x μ ν = plaqCorners x ν μ := by
  ext y
  simp only [plaqCorners, Finset.mem_insert, Finset.mem_singleton]
  rw [add_right_comm x (unit n μ) (unit n ν)]
  tauto

variable [NeZero n]

/-- The positive plaquettes `p_{μν}(x)`, `μ < ν`, which are contained in the set of sites `D`,
that is, whose four corners lie in `D` (Core, `eq:plaquette-test`: "the plaquettes of `T^{(0)}`
in `□^∼`").  A plaquette is given by its first corner `x` and its directions `(μ, ν)`. -/
def plaquettesIn (D : Finset (Site n)) : Finset (Site n × Fin 4 × Fin 4) :=
  Finset.univ.filter fun p ↦ p.2.1 < p.2.2 ∧ plaqCorners p.1 p.2.1 p.2.2 ⊆ D

theorem mem_plaquettesIn {D : Finset (Site n)} {p : Site n × Fin 4 × Fin 4} :
    p ∈ plaquettesIn D ↔ p.2.1 < p.2.2 ∧ plaqCorners p.1 p.2.1 p.2.2 ⊆ D := by
  simp [plaquettesIn]

/-- The plaquettes in a set are plaquettes in every larger set. -/
theorem plaquettesIn_mono {D D' : Finset (Site n)} (h : D ⊆ D') :
    plaquettesIn D ⊆ plaquettesIn D' := fun _ hp ↦
  mem_plaquettesIn.2 ⟨(mem_plaquettesIn.1 hp).1, (mem_plaquettesIn.1 hp).2.trans h⟩

/-! ### The plaquette test -/

variable {G : GaugeGroup N}

/-- The distance `|V(∂p) - 1|` of the holonomy of the plaquette `p = p_{μν}(x)` from `1`, in
the Hilbert–Schmidt norm `CoreLean.hs` (Core, `def:group`, `eq:plaquette-test`). -/
def plaqDev (V : GField G n) (p : Site n × Fin 4 × Fin 4) : ℝ≥0 :=
  ⟨hs (((plaq V.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1), Real.sqrt_nonneg _⟩

omit [NeZero n] in
@[simp]
theorem coe_plaqDev (V : GField G n) (p : Site n × Fin 4 × Fin 4) :
    (plaqDev V p : ℝ) = hs (((plaq V.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1) := rfl

omit [NeZero n] in
/-- The plaquettes of the trivial gauge field are `1`: `|1(∂p) - 1| = 0`. -/
@[simp]
theorem plaqDev_one (p : Site n × Fin 4 × Fin 4) : plaqDev (1 : GField G n) p = 0 := by
  ext
  simp [coe_plaqDev, plaq, CoreLean.SupportCont.hs_zero]

/-- `|V(∂p_{νμ}(x)) - 1| = |V(∂p_{μν}(x)) - 1|`: the plaquette of the opposite orientation is the
inverse, and the plaquettes of a gauge field are unitary. -/
theorem plaqDev_swap (V : GField G n) (x : Site n) (μ ν : Fin 4) :
    plaqDev V (x, ν, μ) = plaqDev V (x, μ, ν) := by
  ext
  have h1 : ((1 : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    rw [Units.val_one]
    exact one_mem _
  have h := SupportCont.hs_inv_sub_inv (G.unitary _ (V.hol_mem (plaqPath μ ν x))) h1
  rw [inv_one, Units.val_one] at h
  simp only [coe_plaqDev]
  rw [plaq_swap]
  exact h

/-- If the positive plaquettes of `D` satisfy `|V(∂p) - 1| ≤ c` with `c ≥ 0`, then so do the
plaquettes of `D` of every orientation. -/
theorem plaqDev_le_of_forall_mem_plaquettesIn {D : Finset (Site n)} {V : GField G n} {c : ℝ}
    (hc : 0 ≤ c) (hV : ∀ p ∈ plaquettesIn D, (plaqDev V p : ℝ) ≤ c) {x : Site n} {μ ν : Fin 4}
    (hx : plaqCorners x μ ν ⊆ D) : (plaqDev V (x, μ, ν) : ℝ) ≤ c := by
  rcases lt_trichotomy μ ν with hμν | rfl | hμν
  · exact hV _ (mem_plaquettesIn.2 ⟨hμν, hx⟩)
  · simpa only [coe_plaqDev, LatticePaths.plaq_self, Units.val_one, sub_self,
      CoreLean.SupportCont.hs_zero] using hc
  · rw [plaqDev_swap]
    exact hV _ (mem_plaquettesIn.2 ⟨hμν, by rwa [plaqCorners_comm]⟩)

omit [NeZero n] in
/-- The deviation of a plaquette depends continuously on the field. -/
theorem continuous_plaqDev (p : Site n × Fin 4 × Fin 4) :
    Continuous fun V : GField G n ↦ plaqDev V p := by
  refine Continuous.subtype_mk ?_ _
  have hc : Continuous fun V : GField G n ↦ ((plaq V.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) :=
    Units.continuous_val.comp
      (continuous_subtype_val.comp (GField.continuous_hol (G := G) (plaqPath p.2.1 p.2.2 p.1)))
  have hd : Continuous fun V : GField G n ↦
      ((plaq V.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1 := hc.sub continuous_const
  have hm := (hd.matrix_conjTranspose.matrix_mul hd).matrix_trace
  unfold hs hs2 ntr
  exact Real.continuous_sqrt.comp (Complex.continuous_re.comp (continuous_const.mul hm))

/-- The plaquette test `f_□(V) = sup_{p ⊂ D_□} |V(∂p) - 1|` of a family `D` of sets of sites,
with the supremum over the plaquettes whose corners lie in `D_□`.  For the enlargements
`D_□ = □^∼` of the cubes of a grid this is the test `f_□(V₀)` at `j = 0` of the Core
(`def:cube-minimiser`(ii), `eq:plaquette-test`); see `gridPlaqTest`. -/
def plaqTest {ι : Type*} (D : ι → Finset (Site n)) (V : GField G n) (i : ι) : ℝ≥0∞ :=
  ((plaquettesIn (D i)).sup (plaqDev V) : ℝ≥0)

variable {ι : Type*} {D : ι → Finset (Site n)} {V : GField G n} {i : ι}

theorem plaqTest_ne_top : plaqTest D V i ≠ ∞ := ENNReal.coe_ne_top

/-- Every plaquette in `D_□` is bounded by the test of `□`. -/
theorem plaqDev_le_plaqTest {p : Site n × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn (D i)) :
    (plaqDev V p : ℝ≥0∞) ≤ plaqTest D V i :=
  ENNReal.coe_le_coe.2 (Finset.le_sup hp)

/-- The test of `□` is below a positive number `a` exactly when every plaquette in `D_□` is. -/
theorem plaqTest_lt_iff {a : ℝ≥0∞} (ha : 0 < a) :
    plaqTest D V i < a ↔ ∀ p ∈ plaquettesIn (D i), (plaqDev V p : ℝ≥0∞) < a := by
  rw [plaqTest, ENNReal.coe_finset_sup, Finset.sup_lt_iff ha]

/-- The test of `□` is above `a` exactly when some plaquette in `D_□` is. -/
theorem lt_plaqTest_iff {a : ℝ≥0∞} :
    a < plaqTest D V i ↔ ∃ p ∈ plaquettesIn (D i), a < (plaqDev V p : ℝ≥0∞) := by
  rw [plaqTest, ENNReal.coe_finset_sup, Finset.lt_sup_iff]

variable (D) in
/-- The plaquette test is a continuous function of the field. -/
theorem continuous_plaqTest (i : ι) : Continuous fun V : GField G n ↦ plaqTest D V i := by
  unfold plaqTest
  exact ENNReal.continuous_coe.comp
    (Continuous.finset_sup_apply fun p _ ↦ continuous_plaqDev p)

variable (D) in
/-- The plaquette test is a measurable function of the field. -/
theorem measurable_plaqTest (i : ι) : Measurable fun V : GField G n ↦ plaqTest D V i :=
  (continuous_plaqTest D i).measurable

/-! ### The cubes of a grid -/

/-- The sites of the enlargement `□^{∼l}` of the cube `□` with the index `c` of the grid of
side `s` by `l` layers of cubes of the grid of side `s'` (Core, `def:localisation`(ii) with the
operation of `def:parameters`(ii)): the sites within `(s - 1) / 2 + l s'` of the centre. -/
def enlargedSites (s s' l : ℕ) {m : ℕ} [NeZero (s * m)] (c : Fin 4 → ZMod m) :
    Finset (Site (s * m)) :=
  siteBox (scaleSite s c) ((s - 1) / 2 + l * s')

/-- The plaquette test `f_□(V₀)` at `j = 0` of the Core (`def:cube-minimiser`(ii),
`eq:plaquette-test`) for the cubes `□` of the grid of side `s`: the supremum of `|V₀(∂p) - 1|`
over the plaquettes in `□^∼`, the enlargement by one layer of cubes of the grid of side `s'`.
For the grid `𝗌₀` of the Core, `s = L M₂ R₀` and `s' = M₂ R₀` (`def:parameters`). -/
def gridPlaqTest (s s' : ℕ) {m : ℕ} [NeZero (s * m)] (V : GField G (s * m))
    (c : Fin 4 → ZMod m) : ℝ≥0∞ :=
  plaqTest (enlargedSites s s' 1) V c

end PlaqTest

/-! ### The soft decomposition of a measure -/

section SoftPiece

variable {α ι : Type*} [MeasurableSpace α] [DecidableEq ι] {κ : ℝ} {t : ℝ≥0∞}
  {f : ι → α → ℝ≥0∞} {s P : Finset ι}

omit [DecidableEq ι] in
/-- The weights `χ̄(f_□ / t)` of the soft decomposition are measurable when the tests are. -/
theorem measurable_softChi_div (hf : ∀ i, Measurable (f i)) (i : ι) :
    Measurable fun a ↦ softChi κ (f i a / t) :=
  (measurable_softChi κ).comp ((hf i).div_const t)

/-- The term `P` of the soft decomposition, as a function of the point, is measurable when the
tests are. -/
theorem measurable_softTerm (hf : ∀ i, Measurable (f i)) (s P : Finset ι) :
    Measurable fun a ↦ softTerm κ t (fun i ↦ f i a) s P := by
  simpa only [softTerm_eq_powersetWeight_union] using
    (s ∪ P).measurable_powersetWeight (fun i _ ↦ measurable_softChi_div hf i) P

omit [DecidableEq ι] in
/-- The product of the soft test functions, as a function of the point, is measurable when the
tests are. -/
theorem measurable_softProduct (hf : ∀ i, Measurable (f i)) (s : Finset ι) :
    Measurable fun a ↦ softProduct κ t (fun i ↦ f i a) s :=
  Finset.measurable_prod s fun i _ ↦ measurable_softChi_div hf i

omit [DecidableEq ι] in
/-- The product of the sharp test functions, as a function of the point, is measurable when the
tests are. -/
theorem measurable_sharpProduct (hf : ∀ i, Measurable (f i)) (t : ℝ≥0∞) (s : Finset ι) :
    Measurable fun a ↦ sharpProduct t (fun i ↦ f i a) s :=
  Finset.measurable_prod s fun i _ ↦
    Measurable.ite (measurableSet_lt (hf i) measurable_const) measurable_const measurable_const

omit [DecidableEq ι] in
/-- The product of the complementary sharp test functions, as a function of the point, is
measurable when the tests are. -/
theorem measurable_sharpFailProduct (hf : ∀ i, Measurable (f i)) (t : ℝ≥0∞) (s : Finset ι) :
    Measurable fun a ↦ sharpFailProduct t (fun i ↦ f i a) s :=
  Finset.measurable_prod s fun i _ ↦
    Measurable.ite (measurableSet_le measurable_const (hf i)) measurable_const measurable_const

/-- The term `P` of the sharp decomposition, as a function of the point, is measurable when the
tests are. -/
theorem measurable_sharpTerm (hf : ∀ i, Measurable (f i)) (t : ℝ≥0∞) (s P : Finset ι) :
    Measurable fun a ↦ sharpTerm t (fun i ↦ f i a) s P :=
  (measurable_sharpProduct hf t _).mul (measurable_sharpFailProduct hf t P)

/-- The term `Π_P ϱ` of the soft decomposition of the measure `ϱ` by the tests `f_□`, `□ ∈ s`,
at the threshold `t`: `ϱ` with the density `χ(s \ P; f, t) χ^c(P; f, t)`
(Core, `def:soft-test`, `eq:soft-term`; [WL] `eq:soft-decomposition`).  It is the term `P` of
the soft partition of `ϱ` by the weights `χ̄(f_□ / t)`
(`MeasureTheory.Measure.sum_withDensity_powersetWeight`). -/
def softPiece (ϱ : Measure α) (κ : ℝ) (t : ℝ≥0∞) (f : ι → α → ℝ≥0∞) (s P : Finset ι) :
    Measure α :=
  ϱ.withDensity fun a ↦ ENNReal.ofReal (softTerm κ t (fun i ↦ f i a) s P)

/-- **The soft decomposition of a measure** (Core, `def:soft-test`; [WL]
`lem:soft-decomposition`(i)): `ϱ = ∑_{P ⊆ s} Π_P ϱ`. -/
theorem sum_softPiece (ϱ : Measure α) (hf : ∀ i, Measurable (f i))
    (s : Finset ι) : ∑ P ∈ s.powerset, softPiece ϱ κ t f s P = ϱ := by
  refine Eq.trans (Finset.sum_congr rfl fun P hP ↦ ?_) (ϱ.sum_withDensity_powersetWeight
    (fun i _ ↦ (measurable_softChi_div (κ := κ) (t := t) hf i).aemeasurable) fun _ _ _ ↦
      softChi_mem_Icc _ _)
  simp only [softPiece, softTerm_eq_powersetWeight κ t _ (Finset.mem_powerset.1 hP)]

/-- **The soft decomposition as an expansion into terms**: the terms `Π_P ϱ`, `P ⊆ s`, as terms
whose fields are the points of `α` (`ExpansionTerm.ofWithDensity`), with the integrand
`χ(s \ P; f, t) χ^c(P; f, t)`; its measure is `ϱ` (`toMeasure_softExpansion`). -/
def softExpansion (ϱ : Measure α) [SFinite ϱ] (κ : ℝ) (t : ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    (s : Finset ι) : TermExpansion α where
  Index := s.powerset
  term P := ExpansionTerm.ofWithDensity ϱ (fun a ↦ (softTerm κ t (fun i ↦ f i a) s P).toNNReal)
    (measurable_softTerm hf s P).real_toNNReal

theorem toMeasure_softExpansion (ϱ : Measure α) [SFinite ϱ] (hf : ∀ i, Measurable (f i))
    (s : Finset ι) : (softExpansion ϱ κ t hf s).toMeasure = ϱ := by
  conv_rhs => rw [← sum_softPiece ϱ hf s (κ := κ) (t := t)]
  simp_rw [softExpansion, TermExpansion.toMeasure, ExpansionTerm.toMeasure_ofWithDensity]
  rw [Measure.sum_fintype]
  exact Finset.sum_coe_sort s.powerset fun P ↦ softPiece ϱ κ t f s P

/-- The masses of the terms of the soft decomposition add up to that of the measure. -/
theorem sum_softPiece_apply (ϱ : Measure α) (hf : ∀ i, Measurable (f i)) (s : Finset ι)
    (S : Set α) : ∑ P ∈ s.powerset, softPiece ϱ κ t f s P S = ϱ S := by
  conv_rhs => rw [← sum_softPiece ϱ hf s (κ := κ) (t := t)]
  rw [FunLike.coe_sum, Finset.sum_apply]

/-- A term of the soft decomposition is bounded by the measure. -/
theorem softPiece_le (ϱ : Measure α) (κ : ℝ) (t : ℝ≥0∞) (f : ι → α → ℝ≥0∞) (s P : Finset ι) :
    softPiece ϱ κ t f s P ≤ ϱ := by
  simpa only [softPiece, softTerm_eq_powersetWeight_union] using
    ϱ.withDensity_powersetWeight_le (s := s ∪ P) fun _ _ _ ↦ softChi_mem_Icc _ _

/-- A term of the soft decomposition of a finite measure is a finite measure. -/
instance (ϱ : Measure α) [IsFiniteMeasure ϱ] (κ : ℝ) (t : ℝ≥0∞) (f : ι → α → ℝ≥0∞)
    (s P : Finset ι) : IsFiniteMeasure (softPiece ϱ κ t f s P) :=
  isFiniteMeasure_of_le ϱ (softPiece_le ϱ κ t f s P)

/-- `Π_P ϱ` lives on the points at which the term `P` of the decomposition of unity does not
vanish. -/
theorem ae_softPiece_softTerm_ne_zero (ϱ : Measure α) (hf : ∀ i, Measurable (f i))
    (s P : Finset ι) :
    ∀ᵐ a ∂softPiece ϱ κ t f s P, softTerm κ t (fun i ↦ f i a) s P ≠ 0 := by
  simpa only [softPiece, softTerm_eq_powersetWeight_union] using
    ae_withDensity_powersetWeight_ne_zero ϱ (s := s ∪ P)
      (fun i _ ↦ (measurable_softChi_div hf i).aemeasurable) P

/-- **The support of a term of the soft decomposition** ([WL] `lem:soft-decomposition`(ii)):
`Π_P ϱ` lives on the points at which `f_□ < (1 + κ_s) t` for the cubes `□ ∈ s` outside `P`,
whose tests have passed, and `f_□ > t` for the cubes of `P`, whose tests have failed. -/
theorem ae_softPiece (ϱ : Measure α) (hκ : 0 < κ) (ht0 : t ≠ 0) (htop : t ≠ ∞)
    (hf : ∀ i, Measurable (f i)) (s P : Finset ι) :
    ∀ᵐ a ∂softPiece ϱ κ t f s P,
      (∀ i ∈ s \ P, f i a < (1 + ENNReal.ofReal κ) * t) ∧ ∀ i ∈ P, t < f i a := by
  filter_upwards [ae_softPiece_softTerm_ne_zero ϱ hf s P] with a ha
  exact (softTerm_ne_zero_iff hκ ht0 htop).1 ha

/-- The soft decomposition of an integral: for an integrable function `g`,
`∫ g dϱ = ∑_{P ⊆ s} ∫ χ(s \ P; f, t) χ^c(P; f, t) g dϱ`. -/
theorem sum_integral_softTerm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ϱ : Measure α} (hf : ∀ i, Measurable (f i)) (s : Finset ι) {g : α → E}
    (hg : Integrable g ϱ) :
    ∑ P ∈ s.powerset, ∫ a, softTerm κ t (fun i ↦ f i a) s P • g a ∂ϱ = ∫ a, g a ∂ϱ := by
  refine Eq.trans (Finset.sum_congr rfl fun P hP ↦ ?_) (sum_integral_powersetWeight_smul
    (fun i _ ↦ (measurable_softChi_div (κ := κ) (t := t) hf i).aemeasurable)
      (fun _ _ _ ↦ softChi_mem_Icc _ _) hg)
  simp only [softTerm_eq_powersetWeight κ t _ (Finset.mem_powerset.1 hP)]

/-- The soft decomposition of a complex measure with a density:
`g ϱ = ∑_{P ⊆ s} χ(s \ P; f, t) χ^c(P; f, t) g ϱ`. -/
theorem sum_withDensityᵥ_softTerm {ϱ : Measure α} (hf : ∀ i, Measurable (f i))
    (s : Finset ι) {g : α → ℂ} (hg : Integrable g ϱ) :
    ∑ P ∈ s.powerset, ϱ.withDensityᵥ (fun a ↦ (softTerm κ t (fun i ↦ f i a) s P : ℂ) * g a) =
      ϱ.withDensityᵥ g := by
  refine Eq.trans (Finset.sum_congr rfl fun P hP ↦ ?_) (sum_withDensityᵥ_powersetWeight_smul
    (fun i _ ↦ (measurable_softChi_div (κ := κ) (t := t) hf i).aemeasurable)
      (fun _ _ _ ↦ softChi_mem_Icc _ _) hg)
  simp only [Complex.real_smul, softTerm_eq_powersetWeight κ t _ (Finset.mem_powerset.1 hP)]

end SoftPiece

/-! ### The decomposition and the renormalisation transformation -/

section Renorm

variable (G : GaugeGroup N) [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ)
  [NeZero (L * n)] {ι : Type*} [DecidableEq ι]

/-- `T(ϱ · g ∘ M) = (Tϱ) · g`: a density which is a function of the average passes through the
renormalisation transformation. -/
theorem renorm_withDensity_comp (ϱ : Measure (GField G (L * n))) {g : GField G n → ℝ≥0∞}
    (hg : Measurable g) :
    renorm G hr L (ϱ.withDensity fun U ↦ g (blockAverage G hr L U)) =
      (renorm G hr L ϱ).withDensity g := by
  have hM := measurable_blockAverage G hr L (n := n)
  ext S hS
  rw [renorm_apply G hr L _ hS, withDensity_apply _ (hM hS), withDensity_apply _ hS, renorm,
    setLIntegral_map hS hg hM]

/-- **The decomposition of the image `Tϱ` by tests of the averaged field** is the image of the
decomposition of `ϱ` by the tests composed with the average: `Π_P(Tϱ) = T(Π_P ϱ)` with the
tests `F_□ ∘ M`.  The first step of the Core decomposes `Tϱ₀` by the tests `f_{□'}(V₁)` of the
field `V₁ = M(V₀)` (Core, `def:step-regions`(i) at `n = 0`, `thm:step-identity`). -/
theorem softPiece_renorm (ϱ : Measure (GField G (L * n))) {κ : ℝ} (t : ℝ≥0∞)
    {F : ι → GField G n → ℝ≥0∞} (hF : ∀ i, Measurable (F i)) (s P : Finset ι) :
    softPiece (renorm G hr L ϱ) κ t F s P =
      renorm G hr L (softPiece ϱ κ t (fun i U ↦ F i (blockAverage G hr L U)) s P) :=
  (renorm_withDensity_comp G hr L ϱ (measurable_softTerm hF s P).ennreal_ofReal).symm

/-- `T` is additive on finite sums of measures. -/
theorem renorm_finsetSum {β : Type*} (s : Finset β) (ϱ : β → Measure (GField G (L * n))) :
    renorm G hr L (∑ i ∈ s, ϱ i) = ∑ i ∈ s, renorm G hr L (ϱ i) :=
  Measure.map_finset_sum (measurable_blockAverage G hr L).aemeasurable

/-- `T` is additive on finite sums of complex measures. -/
theorem renormComplex_finsetSum {β : Type*} (s : Finset β)
    (ν : β → ComplexMeasure (GField G (L * n))) :
    renormComplex G hr L (∑ i ∈ s, ν i) = ∑ i ∈ s, renormComplex G hr L (ν i) :=
  map_sum (VectorMeasure.mapGm (blockAverage G hr L)) _ _

end Renorm

/-! ### The decomposition of the bare density by the plaquette tests -/

section Plaquette

variable (G : GaugeGroup N) [CompactSpace G.carrier] (n : ℕ) [NeZero n] (β : ℝ)
  {ι : Type*} [DecidableEq ι] (D : ι → Finset (Site n)) (κ : ℝ) (t : ℝ≥0∞)

/-- The term `Π_P ϱ₀` of the decomposition of the bare measure `ϱ₀ dU` by the plaquette tests
`f_□(V) = sup_{p ⊂ D_□} |V(∂p) - 1|` of the cubes `□ ∈ s` at the threshold `t`: the bare
measure with the density `χ(s \ P; f, t) χ^c(P; f, t)` (Core, `def:soft-test` with the
functions `eq:plaquette-test` at `j = 0`; [WL] `eq:soft-decomposition`). -/
def plaquetteTerm (s P : Finset ι) : Measure (GField G n) :=
  softPiece (bareMeasure G n β) κ t (fun i V ↦ plaqTest D V i) s P

instance (s P : Finset ι) : IsFiniteMeasure (plaquetteTerm G n β D κ t s P) := by
  unfold plaquetteTerm; infer_instance

/-- The decomposition of the bare measure `ϱ₀ dU` by the plaquette tests as an expansion into
the terms `Π_P ϱ₀`, `P ⊆ s` (`CoreLean.WilsonLoop.softExpansion`). -/
def plaquetteExpansion (s : Finset ι) : TermExpansion (GField G n) :=
  softExpansion (bareMeasure G n β) κ t (fun i ↦ measurable_plaqTest D i) s

variable {κ}

/-- **The decomposition of the bare measure**: `ϱ₀ dU = ∑_{P ⊆ s} Π_P ϱ₀`. -/
theorem sum_plaquetteTerm (s : Finset ι) :
    ∑ P ∈ s.powerset, plaquetteTerm G n β D κ t s P = bareMeasure G n β :=
  sum_softPiece _ (fun i ↦ measurable_plaqTest D i) s

/-- The measure of the expansion `plaquetteExpansion` is the bare measure. -/
theorem toMeasure_plaquetteExpansion (s : Finset ι) :
    (plaquetteExpansion G n β D κ t s).toMeasure = bareMeasure G n β :=
  toMeasure_softExpansion _ _ s

/-- The masses of the terms add up to the partition function: `∑_P (Π_P ϱ₀)(𝕋) = Z_K`. -/
theorem sum_plaquetteTerm_apply_univ (s : Finset ι) :
    ∑ P ∈ s.powerset, plaquetteTerm G n β D κ t s P Set.univ =
      ENNReal.ofReal (partitionFunction G n β) := by
  rw [← bareMeasure_apply_univ]
  exact sum_softPiece_apply _ (fun i ↦ measurable_plaqTest D i) s _

/-- **The support of a term** ([WL] `lem:soft-decomposition`(ii) for the plaquette tests): on
the support of `Π_P ϱ₀`, every plaquette `p ⊂ D_□` of a cube `□ ∈ s` outside `P` has
`|V(∂p) - 1| < (1 + κ_s) t`, and every cube `□ ∈ P` has a plaquette `p ⊂ D_□` with
`|V(∂p) - 1| > t`. -/
theorem ae_plaquetteTerm (hκ : 0 < κ) (ht0 : t ≠ 0) (htop : t ≠ ∞) (s P : Finset ι) :
    ∀ᵐ V ∂plaquetteTerm G n β D κ t s P,
      (∀ i ∈ s \ P, ∀ p ∈ plaquettesIn (D i),
        (plaqDev V p : ℝ≥0∞) < (1 + ENNReal.ofReal κ) * t) ∧
      ∀ i ∈ P, ∃ p ∈ plaquettesIn (D i), t < (plaqDev V p : ℝ≥0∞) := by
  have hpos : 0 < (1 + ENNReal.ofReal κ) * t := ENNReal.mul_pos (by simp) ht0
  filter_upwards [ae_softPiece _ hκ ht0 htop (fun i ↦ measurable_plaqTest D i) s P] with V hV
  exact ⟨fun i hi ↦ (plaqTest_lt_iff hpos).1 (hV.1 i hi), fun i hi ↦ lt_plaqTest_iff.1 (hV.2 i hi)⟩

/-- **The support of a term**, with a real threshold `ε > 0`: on the support of `Π_P ϱ₀`,
`|V(∂p) - 1| < (1 + κ_s) ε` for the plaquettes `p ⊂ D_□` of the cubes `□ ∈ s` outside `P`, and
every cube of `P` has a plaquette `p ⊂ D_□` with `|V(∂p) - 1| > ε`. -/
theorem ae_plaquetteTerm_real (hκ : 0 < κ) {ε : ℝ} (hε : 0 < ε) (s P : Finset ι) :
    ∀ᵐ V ∂plaquetteTerm G n β D κ (ENNReal.ofReal ε) s P,
      (∀ i ∈ s \ P, ∀ p ∈ plaquettesIn (D i),
        hs (((plaq V.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1) < (1 + κ) * ε) ∧
      ∀ i ∈ P, ∃ p ∈ plaquettesIn (D i),
        ε < hs (((plaq V.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1) := by
  filter_upwards [ae_plaquetteTerm G n β D (ENNReal.ofReal ε) hκ (by simpa using hε)
    ENNReal.ofReal_ne_top s P] with V hV
  have h1 : (1 + ENNReal.ofReal κ) * ENNReal.ofReal ε = ENNReal.ofReal ((1 + κ) * ε) := by
    rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_add zero_le_one hκ.le,
      ENNReal.ofReal_one]
  refine ⟨fun i hi p hp ↦ ?_, fun i hi ↦ ?_⟩
  · have h := hV.1 i hi p hp
    rw [h1, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h
    exact h
  · obtain ⟨p, hp, h⟩ := hV.2 i hi
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le] at h
    exact ⟨p, hp, h⟩

/-- **The decomposition of the numerator** `Z_K(𝒞) = ∫ f ϱ₀ dU` ([WL] `eq:two-integrals`):
`Z_K(𝒞) = ∑_{P ⊆ s} ∫ χ(s \ P; f_□, t) χ^c(P; f_□, t) f ϱ₀ dU`. -/
theorem sum_numerator_plaquette (s : Finset ι) {f : GField G n → ℂ}
    (hf : Integrable (fun V ↦ (gibbsWeight G β V : ℂ) * f V) (haarField G n)) :
    ∑ P ∈ s.powerset,
        numerator G n β (fun V ↦ (softTerm κ t (fun i ↦ plaqTest D V i) s P : ℂ) * f V) =
      numerator G n β f := by
  have h := sum_integral_softTerm_smul (κ := κ) (t := t) (fun i ↦ measurable_plaqTest D i) s hf
  simp only [Complex.real_smul] at h
  unfold numerator
  rw [← h]
  refine Finset.sum_congr rfl fun P _ ↦ integral_congr_ae (Filter.Eventually.of_forall
    fun V ↦ ?_)
  simp only
  ring

/-- **The decomposition of the complex measure** `N₀ dU = f ϱ₀ dU` ([WL]
`eq:numerator-integral`) by the plaquette tests. -/
theorem sum_bareComplexMeasure_plaquette (s : Finset ι) {f : GField G n → ℂ}
    (hf : Integrable (fun V ↦ (gibbsWeight G β V : ℂ) * f V) (haarField G n)) :
    ∑ P ∈ s.powerset, bareComplexMeasure G n β
        (fun V ↦ (softTerm κ t (fun i ↦ plaqTest D V i) s P : ℂ) * f V) =
      bareComplexMeasure G n β f := by
  have h := sum_withDensityᵥ_softTerm (κ := κ) (t := t) (fun i ↦ measurable_plaqTest D i) s hf
  unfold bareComplexMeasure
  rw [← h]
  refine Finset.sum_congr rfl fun P _ ↦ congrArg _ (funext fun V ↦ ?_)
  ring

end Plaquette

/-! ### The terms after the renormalisation transformation -/

section PlaquetteRenorm

variable (G : GaugeGroup N) [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ)
  [NeZero (L * n)] (β : ℝ) {ι : Type*} [DecidableEq ι] (D : ι → Finset (Site (L * n)))
  {κ : ℝ} (t : ℝ≥0∞)

/-- `T ϱ₀ = ∑_{P ⊆ s} T Π_P ϱ₀`, by the linearity of `T`. -/
theorem sum_renorm_plaquetteTerm (s : Finset ι) :
    ∑ P ∈ s.powerset, renorm G hr L (plaquetteTerm G (L * n) β D κ t s P) =
      renorm G hr L (bareMeasure G (L * n) β) := by
  rw [← renorm_finsetSum, sum_plaquetteTerm G (L * n) β D t s]

/-- `Z_K = ∑_{P ⊆ s} (T Π_P ϱ₀)(𝕋)`: the masses of the images of the terms add up to the
partition function. -/
theorem sum_renorm_plaquetteTerm_apply_univ (s : Finset ι) :
    ∑ P ∈ s.powerset, renorm G hr L (plaquetteTerm G (L * n) β D κ t s P) Set.univ =
      ENNReal.ofReal (partitionFunction G (L * n) β) := by
  simp only [renorm_apply_univ]
  exact sum_plaquetteTerm_apply_univ G (L * n) β D t s

/-- `Z_K(𝒞) = ∑_{P ⊆ s} (T Π_P N₀)(𝕋)`, with `Π_P N₀` the term `P` of the decomposition of
`N₀ dU = f ϱ₀ dU`. -/
theorem sum_renormComplex_plaquette_apply_univ (s : Finset ι)
    {f : GField G (L * n) → ℂ}
    (hf : Integrable (fun V ↦ (gibbsWeight G β V : ℂ) * f V) (haarField G (L * n))) :
    ∑ P ∈ s.powerset, renormComplex G hr L (bareComplexMeasure G (L * n) β
        (fun V ↦ (softTerm κ t (fun i ↦ plaqTest D V i) s P : ℂ) * f V)) Set.univ =
      numerator G (L * n) β f := by
  have h : (∑ P ∈ s.powerset, renormComplex G hr L (bareComplexMeasure G (L * n) β
      (fun V ↦ (softTerm κ t (fun i ↦ plaqTest D V i) s P : ℂ) * f V))) Set.univ =
        numerator G (L * n) β f := by
    rw [← renormComplex_finsetSum, sum_bareComplexMeasure_plaquette G (L * n) β D t s hf,
      renormComplex_apply_univ, bareComplexMeasure_apply_univ G _ β hf]
  rwa [FunLike.coe_sum, Finset.sum_apply] at h

end PlaquetteRenorm

end WilsonLoop

end CoreLean
