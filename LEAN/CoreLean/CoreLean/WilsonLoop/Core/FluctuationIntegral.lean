module

public import CoreLean.WilsonLoop.ForMathlib.Probability.GaussianForm
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs

/-!
# The data of a fluctuation integral and its integral — `def:fluctuation-data`, `eq:data-integral`

The step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:small-field`) integrates the
fluctuation field `A` on the bonds of `S = 𝖻^*(Λ)` against the Gaussian measure `μ_C` of the
covariance `C = C^{(n)}(Λ)` of the unit lattice, with an integrand made of cut-offs of the single
bonds, the exponential of a sum of local potentials, and marked factors.  `def:fluctuation-data`
states what such an integrand consists of, so that the construction and the bounds of the
activities (`def:fluctuation-activities`, `thm:fluctuation-integral`) apply to all the integrals of
this kind which the step needs (expectations of local factors, integrals at complex couplings or
thresholds):

* (i) **the cut-offs**: for every bond `b ∈ S` a Borel function `χ_b` on `𝔤` with values in
  `[0, 1]`, equal to `1` where `‖X‖ < t/2` (the Core: `≤ t/2`, see the implementation notes)
  and to `0` where `‖X‖ ≥ t`;
* (ii) **the potentials**: for every domain `Y ∈ 𝐃_n` which meets `Λ` a function `𝐕(Y; λ, A)` of
  the parameter `λ ∈ 𝓛 ⊆ ℂ^m` (open) and of the field `A` on the bonds of `S` in `Y` with
  `‖A(b)‖ < t`, Borel in `A`, holomorphic in `λ`, with
  `𝐕(Y; λ, A) = ½⟨A, 𝒬(Y; λ, A) A⟩ + 𝐕''(Y; λ, A)`, `‖𝒬(b, b')‖ ≤ ε_V e^{-2κ(d_n(Y) + #Y)}` and
  `|𝐕''| ≤ E₀ ε_V e^{-(4/5) κ d_n(Y)}` (`eq:data-potential-bounds`);
* (iii) **the marked factors**: a finite set `𝔊` and for `G ∈ 𝔊` a set `D_G` and a bounded
  function `𝒳_G(λ, A)` of `λ` and of the field on the bonds of `S` in `D_G`, with values in a
  finite-dimensional complex normed space, Borel in `A` and holomorphic in `λ`, and
  `𝒳 = ⊗_G 𝒳_G`;

and the **fluctuation integral** is

`𝖨(λ) = ∫ ∏_{b ∈ S} χ_b(A) 𝒳(λ, A) exp(Σ_Y 𝐕(Y; λ, A)) dμ_C(A)`  (`eq:data-integral`).

This file defines the data and the integral for the functions `A : T → F` on any finite set `T`
of bonds, with values in any finite-dimensional real inner product space `F` (the Core's case is
`T = 𝖻^*(Λ)` and `F = 𝔤`), against the Gaussian measure `μ_Q` of any quadratic form `Q`
(`ProbabilityTheory.gaussianOfForm`; the Core's is `unitGaussian`), with the potentials indexed by
any finite type of domains, and proves that the integrand vanishes off the thresholds and is
bounded, so that the integral converges.

## Main definitions

* `CoreLean.WilsonLoop.DomainGeometry T ι`: the domains `Y ∈ ι` of the potentials, with the bonds
  of `S` in `Y`, the linear sizes `d_n(Y)` and the numbers of cubes `#Y`;
  `DomainGeometry.NonnegSize`, `DomainGeometry.IsBondBounded`: the linear sizes are nonnegative,
  and a domain `Y` carries at most `8M⁴#(Y)` bonds; both hold for the Core's domains.
* `CoreLean.WilsonLoop.FluctuationData`: the cut-offs, the potentials, and the marked factors with
  their bonds.
* `CoreLean.WilsonLoop.FluctuationData.IsData`: the conditions (i)–(iii) of `def:fluctuation-data`
  with the constants `(κ, E₀, ε_V)`, the threshold `t` and the parameters `𝓛`.
* `FluctuationData.comapMarks`, `FluctuationData.restrictMarks`: the data with the marked
  factors of a sub-family only (`lem:fluctuation-identity`); `IsData.comapMarks`.
* `CoreLean.WilsonLoop.FluctuationData.integrand`, `FluctuationData.integral`: the integrand and
  the fluctuation integral `𝖨(λ)` of `eq:data-integral`.

## Main statements

* `FluctuationData.IsData.integrand_eq_zero_of_le`: the integrand vanishes unless `‖A(b)‖ < t` at
  every bond, "where all the functions are defined".
* `FluctuationData.IsData.of_threshold`: data at a threshold are data at a smaller one, with the
  cut-offs of the smaller one.
* `FluctuationData.IsData.norm_potential_le`: below the threshold a potential is bounded by
  `½ (#bonds)² ε_V e^{-2κ(d_n(Y) + #Y)} t² + E₀ ε_V e^{-(4/5) κ d_n(Y)}`.
* `FluctuationData.IsData.exists_norm_map_marked_le`,
  `FluctuationData.IsData.stronglyMeasurable_map_marked`: the product `m (𝒳_G)_G` of the marked
  factors is bounded below the thresholds, uniformly in `λ ∈ 𝓛`, and strongly measurable.
* `FluctuationData.IsData.exists_norm_integrand_le`: the integrand is bounded, uniformly in
  `λ ∈ 𝓛` (the proof bounds it by a bound of the product of the marked factors times the
  exponential of the bounds of the potentials).
* `FluctuationData.IsData.stronglyMeasurable_integrand`,
  `FluctuationData.IsData.integrable_integrand`, `IsData.integrable_integrand_gaussianOfForm`: it
  is measurable and integrable against every finite measure, in particular against `μ_Q` for `Q`
  positive definite, so that the fluctuation integral converges.

## Implementation notes

* **The norm of `𝔤`.**  The thresholds and the kernels of the potentials are measured in a
  seminorm `ν` of `F`, the norm of `𝔤` of the Core (the operator norm of the matrices), which
  need not be the norm of the inner product space `F` (for `F = 𝔤`, `CoreLean.GaugeGroup.LieSpace`,
  the Hilbert–Schmidt norm).
* **The cut-offs equal `1` where `ν X < t/2`**, and not where `ν X ≤ t/2` as in the Core's
  `def:fluctuation-data`(i).  The class of data is larger, so every statement about data is
  stronger.  The Core's version makes `lem:data-mean`(i) false: for data with a mean,
  `χ_b = 1_{‖X‖ < t}`, and the cut-off `χ_b(X - μ(b))` of the data shifted by `μ` with
  `‖μ(b)‖ = t/3` vanishes at `‖X‖ = 2/3 t`, where the threshold `4/3 t` would ask it to be `1`
  (`FluctuationData.IsMeanData.exists_cutoff_shift_eq_zero`).  The Core's proof of
  `lem:data-mean`(i) reads "equals one where `‖X‖ < 2/3 t`", the strict version, which is what is
  used of the cut-offs downstream (`1 - χ_b ≠ 0` gives `‖A(b)‖ ≥ t/2`).
* **The quadratic parts of the potentials.**  The kernel `𝒬(Y; λ, A)` is given by its entries
  `𝒬(b, b')`, real bilinear maps `𝔤 × 𝔤 → ℂ`, `⟨A, 𝒬 A⟩ = Σ_{b, b'} 𝒬(b, b')(A(b), A(b'))`; the
  bound of an entry is the bound of the bilinear map in the norm `ν`.  The Core's entries are
  complex linear maps `Z = 𝒬(b, b')` of `𝔤^c` paired by the normalised trace, bounded in their
  operator norm; since `|tr X Z X'| ≤ ‖X Z X'‖ ≤ ‖X‖ ‖Z‖ ‖X'‖`, the bilinear map of such an entry
  is bounded by that norm, so Core data are data here with the same constants (the converse costs
  a factor which depends on `N` only).  The kernel need not be symmetric: symmetrising it keeps the
  form `⟨A, 𝒬 A⟩` and the bound.  The
  decomposition `𝐕 = ½⟨A, 𝒬 A⟩ + 𝐕''` is asked to exist at every `λ` and `A` in the domain
  (`IsData.potential_decomposition`): only `𝐕` enters the integral, and `𝐕''` is determined by
  `𝒬`.
* **Total functions.**  The potentials and the marked factors are functions of all the fields `A`
  and of all `λ`; the Core's are defined where `‖A(b)‖ < t` on the bonds they read and `λ ∈ 𝓛`.
  The conditions read them there, except that the potentials and the marked factors are asked to
  be Borel in `A` on the whole space (a function given on the open domain is extended by `0`), and
  the integrand vanishes off the domain.  The integral is defined for every `λ`; it is the Core's
  for `λ ∈ 𝓛`.
* **The product of the marked factors.**  The Core forms `𝒳 = ⊗_G 𝒳_G` in the tensor product of
  the spaces with the projective norm; the integral here takes the factors through any continuous
  multilinear map `m` of the family of spaces into a complex normed space, the Core's case being
  the universal map `PiTensorProduct.tprodL` (the projective seminorm of the tensor product of
  finite-dimensional spaces is a norm, `PiTensorProduct.normedAddCommGroup` in
  `ForMathlib/Analysis/Normed/Module/PiTensorProduct/FiniteDimensional.lean`).  An empty family
  of marked factors gives `𝒳 = m ()`, the Core's `𝒳_∅ = 1` for `m` the constant `1`.
* **The bonds of the marked factors** `D_G ∩ S` are part of the data, as the bonds which the factor
  reads; the Core's `D_G` is a nonempty union of cubes of `π_n` in `Λ`, which a construction of the
  data supplies.
* **The cubes.**  The domains enter here through their bonds, sizes and numbers of cubes only.  The
  activities need their cubes, those of the sets `D_G` and those of the ends of the bonds: they are
  the cube geometry `CoreLean.WilsonLoop.FluctuationGeometry` (`Core/FluctuationGeometry.lean`),
  whose `toDomainGeometry` is a `DomainGeometry` with the bonds of `S` in the cubes of each domain,
  and `FluctuationData.IsMarkedOn` says that the bonds of the marked factors are those of their
  sets `D_G`.

## References

* Core, `def:fluctuation-data`, `eq:data-potential-bounds`, `eq:data-integral`,
  `thm:fluctuation-integral`, `def:fluctuation-activities`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The domains of the potentials of a fluctuation integral** (Core, `def:fluctuation-data`(ii)):
a type `ι` of domains `Y` (the Core's: the domains `Y ∈ 𝐃_n` of the grid `π_n` which meet `Λ`),
with, for each, the bonds of `S` in `Y` on which its potential reads the field, its linear size
`d_n(Y)` (`eq:contracted-size`) and the number `#Y` of its cubes.  The domains given by their
cubes are `FluctuationGeometry.toDomainGeometry`. -/
structure DomainGeometry (T ι : Type*) where
  /-- The bonds of `S` in the domain. -/
  bonds : ι → Finset T
  /-- The linear size `d_n(Y)` of the domain. -/
  size : ι → ℝ
  /-- The number `#Y` of the cubes of the domain. -/
  numCubes : ι → ℕ

namespace DomainGeometry

variable {T ι : Type*} (Y : DomainGeometry T ι)

/-- **The linear sizes of the domains are nonnegative**, as the Core's `d_n(Y)` are. -/
def NonnegSize : Prop :=
  ∀ y, 0 ≤ Y.size y

/-- **A domain carries at most `8M⁴#(Y)` bonds**, `M` the side of the cubes in lattice units
(Core, the proofs of `lem:data-mean`(i), `lem:activity-term` and `lem:activity-sum`): a cube of
`π_n` has at most `(M + 1)⁴ ≤ 2M⁴` sites of the fine lattice, each the first end of at most `4`
bonds. -/
def IsBondBounded (M : ℝ) : Prop :=
  ∀ y, ((Y.bonds y).card : ℝ) ≤ 8 * M ^ 4 * Y.numCubes y

end DomainGeometry

/-- **The data of a fluctuation integral** (Core, `def:fluctuation-data`) on the functions
`A : T → F` on a finite set `T` of bonds with values in `F` (the Core's `S = 𝖻^*(Λ)` and `𝔤`),
with parameters `λ ∈ P` (the Core's `ℂ^m`), domains `ι` of the potentials and marked factors
indexed by `𝔊`, with values in the spaces `E G`:

* (i) the cut-offs `χ_b`, functions on `F`;
* (ii) the potentials `𝐕(Y; λ, A)`;
* (iii) the bonds of `S` in the sets `D_G` and the marked factors `𝒳_G(λ, A)`.

The conditions of the definition are `FluctuationData.IsData`. -/
structure FluctuationData (T F P ι 𝔊 : Type*) (E : 𝔊 → Type*) where
  /-- (i) The cut-off `χ_b` of the bond `b`. -/
  cutoff : T → F → ℝ
  /-- (ii) The potential `𝐕(Y; λ, A)` of the domain `Y`. -/
  potential : ι → P → (T → F) → ℂ
  /-- (iii) The bonds of `S` in the set `D_G` of the marked factor `G`. -/
  markedBonds : 𝔊 → Finset T
  /-- (iii) The marked factor `𝒳_G(λ, A)`. -/
  marked : (G : 𝔊) → P → (T → F) → E G

namespace FluctuationData

variable {T F P ι 𝔊 : Type*} {E : 𝔊 → Type*} [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] (D : FluctuationData T F P ι 𝔊 E)

section IsData

variable [AddCommGroup F] [Module ℝ F] [NormedAddCommGroup P] [NormedSpace ℂ P] [MeasurableSpace F]
  [∀ G, MeasurableSpace (E G)]

/-- **The conditions of `def:fluctuation-data`** on data of a fluctuation integral, with the
geometry `Y` of the domains, the norm `ν` of `F` in which the Core measures the fields, the set
`𝓛` of the parameters, the constants `(κ, E₀, ε_V)` and the threshold `t`:

* (i) the cut-offs are Borel, with values in `[0, 1]`, equal to `1` where `ν X < t/2` (the Core:
  `ν X ≤ t/2`; see the module docstring) and to `0` where `ν X ≥ t`;
* (ii) the potentials are Borel in `A`, read the field on the bonds of their domains only, are
  holomorphic in `λ ∈ 𝓛` at every field below the threshold there, and are
  `½⟨A, 𝒬 A⟩ + 𝐕''` with the bounds of `eq:data-potential-bounds`;
* (iii) the marked factors are Borel in `A`, read the field on their bonds only, are holomorphic
  in `λ ∈ 𝓛` below the threshold and bounded there.

The Core asks the potentials and the marked factors to be Borel on their domains; here they are
asked to be Borel everywhere (see the module docstring).  The openness of `𝓛` and the positivity
of `κ`, `E₀` and `t` (the Core's setting) are left to the statements which use them; `ε_V ≥ 0` is
a clause. -/
structure IsData (Y : DomainGeometry T ι) (ν : Seminorm ℝ F) (𝓛 : Set P) (κ E₀ εV t : ℝ) :
    Prop where
  /-- The constant `ε_V` is nonnegative (the Core's is positive). -/
  εV_nonneg : 0 ≤ εV
  /-- (i) The cut-offs are Borel. -/
  measurable_cutoff : ∀ b, Measurable (D.cutoff b)
  /-- (i) The cut-offs take values in `[0, 1]`. -/
  cutoff_mem_Icc : ∀ b X, D.cutoff b X ∈ Set.Icc 0 1
  /-- (i) A cut-off is `1` where `ν X < t/2`. -/
  cutoff_eq_one : ∀ b X, ν X < t / 2 → D.cutoff b X = 1
  /-- (i) A cut-off is `0` where `ν X ≥ t`. -/
  cutoff_eq_zero : ∀ b X, t ≤ ν X → D.cutoff b X = 0
  /-- (ii) The potentials are Borel in the field. -/
  measurable_potential : ∀ y, ∀ l ∈ 𝓛, Measurable (D.potential y l)
  /-- (ii) The potential of `Y` reads the field on the bonds of `S` in `Y` only. -/
  potential_congr : ∀ y l (A A' : T → F), (∀ b ∈ Y.bonds y, A b = A' b) →
    D.potential y l A = D.potential y l A'
  /-- (ii) The potentials are holomorphic in the parameters, below the threshold. -/
  differentiableOn_potential : ∀ y (A : T → F), (∀ b ∈ Y.bonds y, ν (A b) < t) →
    DifferentiableOn ℂ (fun l ↦ D.potential y l A) 𝓛
  /-- (ii) `𝐕 = ½⟨A, 𝒬 A⟩ + 𝐕''` with the bounds of `eq:data-potential-bounds`, below the
  threshold. -/
  potential_decomposition : ∀ y, ∀ l ∈ 𝓛, ∀ A : T → F, (∀ b ∈ Y.bonds y, ν (A b) < t) →
    ∃ K : T → T → LinearMap.BilinMap ℝ F ℂ,
      (∀ b b' X X', ‖K b b' X X'‖ ≤
        εV * Real.exp (-(2 * κ * (Y.size y + Y.numCubes y))) * ν X * ν X') ∧
      ‖D.potential y l A - (1 / 2 : ℂ) * ∑ b ∈ Y.bonds y, ∑ b' ∈ Y.bonds y, K b b' (A b) (A b')‖ ≤
        E₀ * εV * Real.exp (-(4 / 5 * κ * Y.size y))
  /-- (iii) The marked factors are Borel in the field. -/
  measurable_marked : ∀ G, ∀ l ∈ 𝓛, Measurable (D.marked G l)
  /-- (iii) A marked factor reads the field on its bonds only. -/
  marked_congr : ∀ G l (A A' : T → F), (∀ b ∈ D.markedBonds G, A b = A' b) →
    D.marked G l A = D.marked G l A'
  /-- (iii) The marked factors are holomorphic in the parameters, below the threshold. -/
  differentiableOn_marked : ∀ G (A : T → F), (∀ b ∈ D.markedBonds G, ν (A b) < t) →
    DifferentiableOn ℂ (fun l ↦ D.marked G l A) 𝓛
  /-- (iii) The marked factors are bounded below the threshold. -/
  bounded_marked : ∀ G, ∃ C, ∀ l ∈ 𝓛, ∀ A : T → F, (∀ b ∈ D.markedBonds G, ν (A b) < t) →
    ‖D.marked G l A‖ ≤ C

variable {D} {Y : DomainGeometry T ι} {ν : Seminorm ℝ F} {𝓛 : Set P} {κ E₀ εV t : ℝ}

/-- **The bound of a potential below the threshold**: where `ν(A(b)) < t` on the bonds of `Y`,
`|𝐕(Y; λ, A)| ≤ ½ (#bonds)² ε_V e^{-2κ(d_n(Y) + #Y)} t² + E₀ ε_V e^{-(4/5) κ d_n(Y)}`. -/
theorem IsData.norm_potential_le (hD : D.IsData Y ν 𝓛 κ E₀ εV t) (y : ι) {l : P} (hl : l ∈ 𝓛)
    {A : T → F}
    (hA : ∀ b ∈ Y.bonds y, ν (A b) < t) :
    ‖D.potential y l A‖ ≤ 1 / 2 * ((Y.bonds y).card ^ 2 *
        (εV * Real.exp (-(2 * κ * (Y.size y + Y.numCubes y))) * t * t)) +
      E₀ * εV * Real.exp (-(4 / 5 * κ * Y.size y)) := by
  obtain ⟨K, hK, hV⟩ := hD.potential_decomposition y l hl A hA
  have hν : ∀ X, 0 ≤ ν X := apply_nonneg ν
  have hεV := hD.εV_nonneg
  set c := εV * Real.exp (-(2 * κ * (Y.size y + Y.numCubes y)))
  have hc : 0 ≤ c := by positivity
  have hKb : ∀ b ∈ Y.bonds y, ∀ b' ∈ Y.bonds y, ‖K b b' (A b) (A b')‖ ≤ c * t * t := by
    intro b hb b' hb'
    exact (hK b b' _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hA b hb).le hc)
      (hA b' hb').le (hν _) (mul_nonneg hc ((hν _).trans (hA b hb).le)))
  have hsum : ‖∑ b ∈ Y.bonds y, ∑ b' ∈ Y.bonds y, K b b' (A b) (A b')‖ ≤
      (Y.bonds y).card ^ 2 * (c * t * t) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun b hb ↦ (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun b' hb' ↦ hKb b hb b' hb')).trans_eq ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  calc ‖D.potential y l A‖
      ≤ ‖(1 / 2 : ℂ) * ∑ b ∈ Y.bonds y, ∑ b' ∈ Y.bonds y, K b b' (A b) (A b')‖ +
          ‖D.potential y l A - (1 / 2 : ℂ) *
            ∑ b ∈ Y.bonds y, ∑ b' ∈ Y.bonds y, K b b' (A b) (A b')‖ := norm_le_insert' _ _
    _ ≤ 1 / 2 * ((Y.bonds y).card ^ 2 * (c * t * t)) +
          E₀ * εV * Real.exp (-(4 / 5 * κ * Y.size y)) := by
      gcongr
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      gcongr

/-- **A change of the threshold**: data at the threshold `t'` are data at a threshold `t` whose
fields below `t` are below `t'`, for cut-offs which equal `1` where `ν X < t/2` and vanish where
`ν X ≥ t`; the potentials and the marked factors keep their properties on the smaller set of
fields. -/
theorem IsData.of_threshold {t' : ℝ} (hD : D.IsData Y ν 𝓛 κ E₀ εV t')
    (ht : ∀ X, ν X < t → ν X < t') (h₁ : ∀ b X, ν X < t / 2 → D.cutoff b X = 1)
    (h₀ : ∀ b X, t ≤ ν X → D.cutoff b X = 0) : D.IsData Y ν 𝓛 κ E₀ εV t where
  εV_nonneg := hD.εV_nonneg
  measurable_cutoff := hD.measurable_cutoff
  cutoff_mem_Icc := hD.cutoff_mem_Icc
  cutoff_eq_one := h₁
  cutoff_eq_zero := h₀
  measurable_potential := hD.measurable_potential
  potential_congr := hD.potential_congr
  differentiableOn_potential y A hA :=
    hD.differentiableOn_potential y A fun b hb ↦ ht _ (hA b hb)
  potential_decomposition y l hl A hA :=
    hD.potential_decomposition y l hl A fun b hb ↦ ht _ (hA b hb)
  measurable_marked := hD.measurable_marked
  marked_congr := hD.marked_congr
  differentiableOn_marked G A hA := hD.differentiableOn_marked G A fun b hb ↦ ht _ (hA b hb)
  bounded_marked G := (hD.bounded_marked G).imp fun _ hC l hl A hA ↦
    hC l hl A fun b hb ↦ ht _ (hA b hb)

/-- **The products of the cut-offs** take values in `[0, 1]` (Core, `def:fluctuation-data`(i)). -/
theorem IsData.prod_cutoff_mem_Icc (hD : D.IsData Y ν 𝓛 κ E₀ εV t) (s : Finset T) (A : T → F) :
    ∏ b ∈ s, D.cutoff b (A b) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨prod_nonneg fun b _ ↦ (hD.cutoff_mem_Icc b _).1,
    prod_le_one₀ (fun b _ ↦ (hD.cutoff_mem_Icc b _).1) fun b _ ↦ (hD.cutoff_mem_Icc b _).2⟩

/-- **The products of the complements `1 - χ_b` of the cut-offs** take values in `[0, 1]`. -/
theorem IsData.prod_one_sub_cutoff_mem_Icc (hD : D.IsData Y ν 𝓛 κ E₀ εV t) (s : Finset T)
    (A : T → F) : ∏ b ∈ s, (1 - D.cutoff b (A b)) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨prod_nonneg fun b _ ↦ sub_nonneg.2 (hD.cutoff_mem_Icc b _).2,
    prod_le_one₀ (fun b _ ↦ sub_nonneg.2 (hD.cutoff_mem_Icc b _).2)
      fun b _ ↦ sub_le_self _ (hD.cutoff_mem_Icc b _).1⟩

/-- **The products of the cut-offs have norm at most `1`** as complex numbers. -/
theorem IsData.norm_prod_cutoff_le_one (hD : D.IsData Y ν 𝓛 κ E₀ εV t) (s : Finset T)
    (A : T → F) : ‖((∏ b ∈ s, D.cutoff b (A b) : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hD.prod_cutoff_mem_Icc s A).1]
  exact (hD.prod_cutoff_mem_Icc s A).2

end IsData

/-! ### Sub-families of the marked factors -/

section Marks

variable {𝔊' : Type*}

/-- **The data with the marked factors `𝒳_{f G'}`, `G' ∈ 𝔊'`** (Core, `lem:fluctuation-identity`:
the data with the marked factors of a subset `𝔊' ⊆ 𝔊` only, here along any map `f : 𝔊' → 𝔊`).
The cut-offs and the potentials are those of `D`. -/
@[simps]
def comapMarks (f : 𝔊' → 𝔊) : FluctuationData T F P ι 𝔊' (fun x ↦ E (f x)) where
  cutoff := D.cutoff
  potential := D.potential
  markedBonds x := D.markedBonds (f x)
  marked x := D.marked (f x)

/-- The data with the marked factors of a subset `𝔊'` of the marks only. -/
abbrev restrictMarks (𝔊' : Set 𝔊) : FluctuationData T F P ι 𝔊' (fun x ↦ E x) :=
  D.comapMarks Subtype.val

variable {D} [AddCommGroup F] [Module ℝ F] [NormedAddCommGroup P] [NormedSpace ℂ P]
  [MeasurableSpace F] [∀ G, MeasurableSpace (E G)]

/-- **Data with fewer marked factors are data** (`def:fluctuation-data`): the conditions on the
marked factors are conditions on each of them. -/
theorem IsData.comapMarks {Y : DomainGeometry T ι} {ν : Seminorm ℝ F} {𝓛 : Set P}
    {κ E₀ εV t : ℝ} (hD : D.IsData Y ν 𝓛 κ E₀ εV t) (f : 𝔊' → 𝔊) :
    (D.comapMarks f).IsData Y ν 𝓛 κ E₀ εV t where
  εV_nonneg := hD.εV_nonneg
  measurable_cutoff := hD.measurable_cutoff
  cutoff_mem_Icc := hD.cutoff_mem_Icc
  cutoff_eq_one := hD.cutoff_eq_one
  cutoff_eq_zero := hD.cutoff_eq_zero
  measurable_potential := hD.measurable_potential
  potential_congr := hD.potential_congr
  differentiableOn_potential := hD.differentiableOn_potential
  potential_decomposition := hD.potential_decomposition
  measurable_marked x := hD.measurable_marked (f x)
  marked_congr x := hD.marked_congr (f x)
  differentiableOn_marked x := hD.differentiableOn_marked (f x)
  bounded_marked x := hD.bounded_marked (f x)

end Marks

/-! ### The product of the marked factors -/

section MarkedProduct

variable [AddCommGroup F] [Module ℝ F] [NormedAddCommGroup P] [NormedSpace ℂ P] [MeasurableSpace F]
  [∀ G, MeasurableSpace (E G)] {D} {Y : DomainGeometry T ι} {ν : Seminorm ℝ F} {𝓛 : Set P}
  {κ E₀ εV t : ℝ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  (m : ContinuousMultilinearMap ℂ E E')

/-- **The product `𝒳 = m (𝒳_G)_G` of the marked factors is bounded below the thresholds**,
uniformly in `λ ∈ 𝓛` (Core, `def:fluctuation-data`(iii)): by `‖m‖` times the bounds of the
factors. -/
theorem IsData.exists_norm_map_marked_le [Finite 𝔊] (hD : D.IsData Y ν 𝓛 κ E₀ εV t) :
    ∃ C, ∀ l ∈ 𝓛, ∀ A : T → F, (∀ G, ∀ b ∈ D.markedBonds G, ν (A b) < t) →
      ‖m fun G ↦ D.marked G l A‖ ≤ C := by
  have := Fintype.ofFinite 𝔊
  choose c hc using hD.bounded_marked
  exact ⟨‖m‖ * ∏ G, |c G|, fun l hl A hA ↦ (m.le_opNorm _).trans <| mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun G _ ↦ norm_nonneg _) fun G _ ↦ (hc G l hl A (hA G)).trans (le_abs_self _))
    (norm_nonneg _)⟩

/-- **The product `𝒳 = m (𝒳_G)_G` of the marked factors is strongly measurable** in the field,
for `λ ∈ 𝓛` (Core, `def:fluctuation-data`(iii)). -/
theorem IsData.stronglyMeasurable_map_marked [Finite 𝔊] [∀ G, FiniteDimensional ℂ (E G)]
    [∀ G, BorelSpace (E G)] (hD : D.IsData Y ν 𝓛 κ E₀ εV t) {l : P} (hl : l ∈ 𝓛) :
    StronglyMeasurable fun A : T → F ↦ m fun G ↦ D.marked G l A := by
  have (G : 𝔊) : ProperSpace (E G) := FiniteDimensional.proper_rclike ℂ (E G)
  have hX : Measurable fun A : T → F ↦ fun G ↦ D.marked G l A :=
    Measurable.of_eval fun G ↦ hD.measurable_marked G l hl
  exact m.cont.comp_stronglyMeasurable hX.stronglyMeasurable

end MarkedProduct

/-! ### The integrand and the integral -/

section Integrand

variable [Fintype T] [Fintype ι] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  (m : ContinuousMultilinearMap ℂ E E')

/-- **The integrand of the fluctuation integral** (Core, `eq:data-integral`):
`∏_b χ_b(A(b)) 𝒳(λ, A) exp(Σ_Y 𝐕(Y; λ, A))`, the marked factors combined by the multilinear map
`m` into `𝒳 = m (𝒳_G)_G` (the Core's `⊗_G 𝒳_G` for `m` the tensor product). -/
def integrand (l : P) (A : T → F) : E' :=
  (((∏ b, D.cutoff b (A b) : ℝ) : ℂ) * Complex.exp (∑ y, D.potential y l A)) •
    m fun G ↦ D.marked G l A

theorem integrand_apply (l : P) (A : T → F) :
    D.integrand m l A =
      (((∏ b, D.cutoff b (A b) : ℝ) : ℂ) * Complex.exp (∑ y, D.potential y l A)) •
        m (fun G ↦ D.marked G l A) :=
  rfl

/-- **The fluctuation integral** `𝖨(λ)` of the data (Core, `eq:data-integral`): the integral of
the integrand against the Gaussian measure `μ_Q` of a quadratic form `Q` on the fields (the Core's
`μ_C` with `C = C^{(n)}(Λ)`, `unitGaussian`). -/
def integral [AddCommGroup F] [Module ℝ F] [MeasureSpace F]
    (Q : QuadraticForm ℝ (T → F)) (l : P) : E' :=
  ∫ A, D.integrand m l A ∂gaussianOfForm Q

theorem integral_def [AddCommGroup F] [Module ℝ F] [MeasureSpace F]
    (Q : QuadraticForm ℝ (T → F)) (l : P) :
    D.integral m Q l = ∫ A, D.integrand m l A ∂gaussianOfForm Q :=
  rfl

variable [AddCommGroup F] [Module ℝ F] [NormedAddCommGroup P] [NormedSpace ℂ P] [MeasurableSpace F]
  [∀ G, MeasurableSpace (E G)] {D} {Y : DomainGeometry T ι} {ν : Seminorm ℝ F} {𝓛 : Set P}
  {κ E₀ εV t : ℝ}

/-- **The integrand vanishes off the thresholds** (Core, `eq:data-integral`: "the integrand
vanishes unless `‖A(b)‖ < t` at every bond"): a cut-off vanishes at a bond where `ν(A(b)) ≥ t`. -/
theorem IsData.integrand_eq_zero_of_le (hD : D.IsData Y ν 𝓛 κ E₀ εV t) (l : P) {A : T → F}
    {b : T} (hb : t ≤ ν (A b)) : D.integrand m l A = 0 := by
  rw [integrand_apply, Finset.prod_eq_zero (Finset.mem_univ b) (hD.cutoff_eq_zero b _ hb),
    Complex.ofReal_zero, zero_mul, zero_smul]

/-- **The integrand is bounded**, uniformly in `λ ∈ 𝓛`: below the thresholds by a bound of the
product of the marked factors (`IsData.exists_norm_map_marked_le`) times the exponential of the sum
of the bounds of the potentials (`IsData.norm_potential_le`), and off the thresholds it
vanishes. -/
theorem IsData.exists_norm_integrand_le [Finite 𝔊] (hD : D.IsData Y ν 𝓛 κ E₀ εV t) :
    ∃ C, ∀ l ∈ 𝓛, ∀ A, ‖D.integrand m l A‖ ≤ C := by
  obtain ⟨c, hc⟩ := hD.exists_norm_map_marked_le m
  set M : ι → ℝ := fun y ↦ 1 / 2 * ((Y.bonds y).card ^ 2 *
      (εV * Real.exp (-(2 * κ * (Y.size y + Y.numCubes y))) * t * t)) +
    E₀ * εV * Real.exp (-(4 / 5 * κ * Y.size y))
  refine ⟨Real.exp (∑ y, M y) * max c 0, fun l hl A ↦ ?_⟩
  by_cases hA : ∃ b, t ≤ ν (A b)
  · obtain ⟨b, hb⟩ := hA
    rw [hD.integrand_eq_zero_of_le m l hb, norm_zero]
    positivity
  push Not at hA
  have hexp : ‖Complex.exp (∑ y, D.potential y l A)‖ ≤ Real.exp (∑ y, M y) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun y _ ↦ hD.norm_potential_le y hl fun b _ ↦ hA b)))
  rw [integrand_apply, norm_smul, norm_mul]
  calc ‖(((∏ b, D.cutoff b (A b) : ℝ) : ℂ))‖ * ‖Complex.exp (∑ y, D.potential y l A)‖ *
        ‖m fun G ↦ D.marked G l A‖
      ≤ 1 * Real.exp (∑ y, M y) * max c 0 := by
        gcongr
        exacts [hD.norm_prod_cutoff_le_one _ A,
          (hc l hl A fun G b _ ↦ hA b).trans (le_max_left c 0)]
    _ = _ := by ring

/-- **The integrand is strongly measurable** in the field, for `λ ∈ 𝓛`. -/
theorem IsData.stronglyMeasurable_integrand [Finite 𝔊] [∀ G, FiniteDimensional ℂ (E G)]
    [∀ G, BorelSpace (E G)] (hD : D.IsData Y ν 𝓛 κ E₀ εV t) {l : P} (hl : l ∈ 𝓛) :
    StronglyMeasurable (D.integrand m l) := by
  have hχ : Measurable fun A : T → F ↦ ∏ b, D.cutoff b (A b) :=
    Finset.measurable_prod _ fun b _ ↦ (hD.measurable_cutoff b).comp (measurable_pi_apply b)
  have hV : Measurable fun A : T → F ↦ Complex.exp (∑ y, D.potential y l A) :=
    Complex.measurable_exp.comp (Finset.measurable_sum _ fun y _ ↦ hD.measurable_potential y l hl)
  exact ((Complex.measurable_ofReal.comp hχ).mul hV).stronglyMeasurable.smul
    (hD.stronglyMeasurable_map_marked m hl)

/-- **The integrand is integrable** against every finite measure on the fields, for `λ ∈ 𝓛`; in
particular against the Gaussian measure `μ_Q` of a positive definite form
(`ProbabilityTheory.isProbabilityMeasure_gaussianOfForm`), so that the fluctuation integral
converges. -/
theorem IsData.integrable_integrand [Finite 𝔊] [∀ G, FiniteDimensional ℂ (E G)]
    [∀ G, BorelSpace (E G)] (hD : D.IsData Y ν 𝓛 κ E₀ εV t) {l : P} (hl : l ∈ 𝓛)
    (μ : Measure (T → F)) [IsFiniteMeasure μ] :
    Integrable (D.integrand m l) μ := by
  obtain ⟨C, hC⟩ := hD.exists_norm_integrand_le m
  exact Integrable.of_bound (hD.stronglyMeasurable_integrand m hl).aestronglyMeasurable C
    (Filter.Eventually.of_forall (hC l hl))

end Integrand

section Gaussian

variable [Fintype T] [Fintype ι] [Finite 𝔊] [∀ G, FiniteDimensional ℂ (E G)]
  [∀ G, MeasurableSpace (E G)] [∀ G, BorelSpace (E G)] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℂ E'] (m : ContinuousMultilinearMap ℂ E E') [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup P] [NormedSpace ℂ P] {D} {Y : DomainGeometry T ι} {ν : Seminorm ℝ F}
  {𝓛 : Set P} {κ E₀ εV t : ℝ}

/-- **The integrand is integrable against the Gaussian measure** `μ_Q` of a positive definite
form on the fields (the Core's `μ_{C^{(n)}(Λ)}`), for `λ ∈ 𝓛`: the fluctuation integral
converges. -/
theorem IsData.integrable_integrand_gaussianOfForm (hD : D.IsData Y ν 𝓛 κ E₀ εV t) {l : P}
    (hl : l ∈ 𝓛) {Q : QuadraticForm ℝ (T → F)} (hQ : Q.PosDef) :
    Integrable (D.integrand m l) (gaussianOfForm Q) :=
  have := isProbabilityMeasure_gaussianOfForm hQ
  hD.integrable_integrand m hl _

end Gaussian

end FluctuationData

end CoreLean.WilsonLoop
