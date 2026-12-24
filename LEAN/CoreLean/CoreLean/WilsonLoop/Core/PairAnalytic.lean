module

public import CoreLean.WilsonLoop.Core.PairFamilies
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.HolomorphicAnalytic

@[expose] public section

/-!
# Functions holomorphic on pairs are analytic along holomorphic families

A function on a set of pairs which is holomorphic in one of the two senses of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, the paragraph before `def:pair-families` and
`def:pair-families`; `Core/PairFamilies.lean`), with values in a complex Banach space, is analytic
along the holomorphic families of finitely many complex parameters with values in its domain:
holomorphy in several variables is analyticity
(`DifferentiableOn.analyticOnNhd_of_finiteDimensional`).

This is how the insertions of the words of a dressed loop are used in [WL]
(`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`).  By `def:dressed-loop`(iii) an
insertion is "defined and holomorphic on the space of the step", and a function on the space of
the step is holomorphic if it is holomorphic along the families of the pairs of the sets of Core
`def:evaluation-pairs` (the paragraph of `def:dressed-loop`, l.1298); on a set `𝒮_k(U)` this is
holomorphy in the pair.  The proofs of `lem:word-expansion` and of the bound on the tensors
(l.1621) evaluate the insertions along the families of the parameters `s(Δ)` of the cubes,
`s ↦ (e^{iη𝐇(s, B')}U_{k+1}, its current)`, and, for the tensors, of these and the parameters
`t_Y` of the components, `(s, t) ↦ (e^{iη𝐇(s, tB')}e^{iηa'}U_{k+1}, its current)`, and use that
the result is analytic on a closed polydisc `|s(Δ)| ≤ e^{κ₁}`, `|t_Y| ≤ T_Y`.  The statements here
are on open polydiscs; the closed polydisc of the source is reached through a slightly larger
open one, on which the moved pairs still lie in the space of the step.
The insertions take values in spaces of matrices and of tensors, whence the values in a normed
space.

The families of `def:pair-families` are given on polydiscs of `ℂ^m = ℂ^{Fin m}`; the parameters of
the constructions are indexed by a finite type, such as the cubes of a set.
`PolydiscFamily.ofPolydisc σ c r φ` is the family of a map `φ` on the polydisc `polydisc c r` of
`ℂ^ι`, through a numbering `σ : ι ≃ Fin m` of `ι`; a family on a ball of the sup norm is the case
of equal radii.

## Main definitions

* `CoreLean.WilsonLoop.PolydiscFamily.ofPolydisc σ c r φ`: the family of a map on a polydisc of
  `ℂ^ι`, with the parameters numbered by `σ : ι ≃ Fin m`.

## Main statements

* `CoreLean.WilsonLoop.PolydiscFamily.isHolomorphic_ofPolydisc_iff`,
  `CoreLean.WilsonLoop.PolydiscFamily.mapsTo_ofPolydisc_iff`: the family is holomorphic, or takes
  its values in a set, iff the map is so on the polydisc.
* `CoreLean.WilsonLoop.HolomorphicAlongFamilies.differentiableOn_comp_polydisc`,
  `CoreLean.WilsonLoop.HolomorphicAlongFamilies.differentiableOn_comp_ball`: a function
  holomorphic along the families of a class is holomorphic along a map on a polydisc or a ball of
  `ℂ^ι` whose family is in the class.
* `CoreLean.WilsonLoop.HolomorphicOnSet.analyticOnNhd_comp`,
  `CoreLean.WilsonLoop.HolomorphicAlongFamilies.analyticOnNhd_comp`,
  `CoreLean.WilsonLoop.HolomorphicAlongFamilies.analyticOnNhd_comp_polydisc`,
  `CoreLean.WilsonLoop.HolomorphicAlongFamilies.analyticOnNhd_comp_ball`: the compositions are
  analytic.
* `CoreLean.WilsonLoop.PairOn.HolomorphicOn.analyticOnNhd_comp`,
  `CoreLean.WilsonLoop.PairOn.HolomorphicAlong.analyticOnNhd_comp`, … : the same for the pairs on
  the bonds of a set.

## Implementation notes

* The numbering of the parameters is an explicit argument `σ : ι ≃ Fin m` of `ofPolydisc` and of
  the statements on polydiscs and balls of `ℂ^ι`: a class of admissible families which is not
  invariant under the renumbering of the parameters is then stated with the numbering of its
  choice.  The standard numbering of a finite type is `Fintype.equivFin ι`.
-/

open Set Filter Topology Metric

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-- The preimage of a polydisc under the reindexing of the coordinates by an equivalence is the
polydisc with the reindexed centre and radii. -/
theorem preimage_polydisc {ι ι' : Type*} (σ : ι ≃ ι') (c : ι → ℂ) (r : ι → ℝ) :
    (fun s : ι' → ℂ ↦ s ∘ σ) ⁻¹' polydisc c r = polydisc (c ∘ σ.symm) (r ∘ σ.symm) := by
  have h : polydisc c r = univ.pi fun i ↦ ball ((c ∘ σ.symm) (σ i)) ((r ∘ σ.symm) (σ i)) := by
    simp [polydisc]
  rw [h]
  exact Equiv.piCongrLeft_symm_preimage_univ_pi (α := fun _ ↦ ℂ) σ
    fun i ↦ ball ((c ∘ σ.symm) i) ((r ∘ σ.symm) i)

namespace PolydiscFamily

variable {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type*} {m : ℕ}

/-- **The family of a map on a polydisc of `ℂ^ι`**, with the parameters numbered by
`σ : ι ≃ Fin m`: the map `s ↦ φ (s ∘ σ)` on the polydisc of `ℂ^m` with the centre `c ∘ σ.symm`
and the radii `r ∘ σ.symm` (Core, `def:pair-families`).  For a finite type `ι` the standard
numbering is `Fintype.equivFin ι`, which gives `ofPolydisc (Fintype.equivFin ι) c r φ`. -/
def ofPolydisc (σ : ι ≃ Fin m) (c : ι → ℂ) (r : ι → ℝ) (φ : (ι → ℂ) → P) : PolydiscFamily P where
  dim := m
  centre := c ∘ σ.symm
  radius := r ∘ σ.symm
  toFun s := φ (s ∘ σ)

@[simp] theorem ofPolydisc_toFun (σ : ι ≃ Fin m) (c : ι → ℂ) (r : ι → ℝ) (φ : (ι → ℂ) → P)
    (s : Fin m → ℂ) : (ofPolydisc σ c r φ).toFun s = φ (s ∘ σ) :=
  rfl

/-- The polydisc of the family of a map on `polydisc c r` is the preimage of `polydisc c r`
under the renumbering of the parameters. -/
theorem domain_ofPolydisc (σ : ι ≃ Fin m) (c : ι → ℂ) (r : ι → ℝ) (φ : (ι → ℂ) → P) :
    (ofPolydisc σ c r φ).domain = (fun s ↦ s ∘ σ) ⁻¹' polydisc c r :=
  (preimage_polydisc σ c r).symm

@[simp] theorem map_ofPolydisc {Q : Type*} (g : P → Q) (σ : ι ≃ Fin m) (c : ι → ℂ)
    (r : ι → ℝ) (φ : (ι → ℂ) → P) : (ofPolydisc σ c r φ).map g = ofPolydisc σ c r (g ∘ φ) :=
  rfl

/-- The family of a map on a polydisc is holomorphic iff the map is holomorphic on the
polydisc. -/
theorem isHolomorphic_ofPolydisc_iff {e : P → E} {σ : ι ≃ Fin m} {c : ι → ℂ}
    {r : ι → ℝ} {φ : (ι → ℂ) → P} :
    (ofPolydisc σ c r φ).IsHolomorphic e ↔ DifferentiableOn ℂ (e ∘ φ) (polydisc c r) := by
  have := Fintype.ofEquiv _ σ.symm
  change DifferentiableOn ℂ ((e ∘ φ) ∘ (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ ↦ ℂ) σ).symm)
    (ofPolydisc σ c r φ).domain ↔ _
  rw [domain_ofPolydisc]
  exact (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ ↦ ℂ) σ).symm.comp_right_differentiableOn_iff

/-- The family of a map on a polydisc takes its values in a set iff the map does on the
polydisc. -/
theorem mapsTo_ofPolydisc_iff {D : Set P} {σ : ι ≃ Fin m} {c : ι → ℂ} {r : ι → ℝ}
    {φ : (ι → ℂ) → P} :
    MapsTo (ofPolydisc σ c r φ).toFun (ofPolydisc σ c r φ).domain D ↔
      MapsTo φ (polydisc c r) D := by
  have hσ : Function.Surjective fun s : Fin m → ℂ ↦ s ∘ σ :=
    (Equiv.piCongrLeft (fun _ ↦ ℂ) σ).symm.surjective
  change MapsTo (φ ∘ fun s : Fin m → ℂ ↦ s ∘ σ) (polydisc (c ∘ σ.symm) (r ∘ σ.symm)) D ↔ _
  rw [← preimage_polydisc, ← mapsTo_image_iff, hσ.image_preimage]

end PolydiscFamily

open PolydiscFamily

section General

variable {P E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {e : P → E} {𝒜 : Set (PolydiscFamily P)} {M D : Set P} {f : P → F}
  {ι : Type*} {m : ℕ} {σ : ι ≃ Fin m} {c : ι → ℂ} {φ : (ι → ℂ) → P}

/-- **Holomorphy along families, on a polydisc of `ℂ^ι`** (Core, `def:pair-families`; [WL],
`def:dressed-loop`(iii)): a function holomorphic along the families of a class in `D` is
holomorphic along a map `φ` on a polydisc of `ℂ^ι`, holomorphic through `e` with values in `D`,
whose family `ofPolydisc σ c r φ` is in the class. -/
theorem HolomorphicAlongFamilies.differentiableOn_comp_polydisc
    (hf : HolomorphicAlongFamilies e 𝒜 D f) {r : ι → ℝ} (h𝒜 : ofPolydisc σ c r φ ∈ 𝒜)
    (hφ : DifferentiableOn ℂ (e ∘ φ) (polydisc c r)) (hD : MapsTo φ (polydisc c r) D) :
    DifferentiableOn ℂ (f ∘ φ) (polydisc c r) :=
  isHolomorphic_ofPolydisc_iff.1 <|
    hf _ h𝒜 (isHolomorphic_ofPolydisc_iff.2 hφ) (mapsTo_ofPolydisc_iff.2 hD)

/-- **Holomorphy along families, on a ball of `ℂ^ι`** (Core, `def:pair-families`; [WL],
`def:dressed-loop`(iii)): the case of `HolomorphicAlongFamilies.differentiableOn_comp_polydisc`
with equal radii. -/
theorem HolomorphicAlongFamilies.differentiableOn_comp_ball [Fintype ι]
    (hf : HolomorphicAlongFamilies e 𝒜 D f) {r : ℝ} (h𝒜 : ofPolydisc σ c (fun _ ↦ r) φ ∈ 𝒜)
    (hφ : DifferentiableOn ℂ (e ∘ φ) (ball c r)) (hD : MapsTo φ (ball c r) D) :
    DifferentiableOn ℂ (f ∘ φ) (ball c r) := by
  rcases le_or_gt r 0 with hr | hr
  · simp only [ball_eq_empty.2 hr, differentiableOn_empty]
  rw [← polydisc_const c hr] at hφ hD ⊢
  exact hf.differentiableOn_comp_polydisc h𝒜 hφ hD

variable [CompleteSpace F] [Fintype ι]

/-- **A function holomorphic on a set is analytic along the holomorphic maps into it** from an
open set of a finite-dimensional complex normed space (Core, the paragraph before
`def:pair-families`; [WL], `def:dressed-loop`(iii): on a set `𝒮_k(U)` the insertions are
holomorphic in the pair). -/
theorem HolomorphicOnSet.analyticOnNhd_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (hf : HolomorphicOnSet e M D f) {ψ : V → P} {U : Set V}
    (hU : IsOpen U) (hψ : DifferentiableOn ℂ (e ∘ ψ) U) (hψU : MapsTo ψ U (D ∩ M)) :
    AnalyticOnNhd ℂ (f ∘ ψ) U :=
  (hf.differentiableOn_comp hψ hψU).analyticOnNhd_of_finiteDimensional hU

/-- **A function holomorphic along the families of a class is analytic along them** (Core,
`def:pair-families`; [WL], `def:dressed-loop`(iii) and l.1298): its composition with a
holomorphic family of the class with values in `D` is analytic on the polydisc of the family. -/
theorem HolomorphicAlongFamilies.analyticOnNhd_comp (hf : HolomorphicAlongFamilies e 𝒜 D f)
    {ψ : PolydiscFamily P} (h𝒜 : ψ ∈ 𝒜) (hψ : ψ.IsHolomorphic e)
    (hD : MapsTo ψ.toFun ψ.domain D) : AnalyticOnNhd ℂ (f ∘ ψ.toFun) ψ.domain :=
  (hf ψ h𝒜 hψ hD).analyticOnNhd_of_finiteDimensional ψ.isOpen_domain

/-- **Analyticity along families, on a polydisc of `ℂ^ι`** (the use of the insertions in [WL],
`lem:word-expansion` and l.1621). -/
theorem HolomorphicAlongFamilies.analyticOnNhd_comp_polydisc
    (hf : HolomorphicAlongFamilies e 𝒜 D f) {r : ι → ℝ} (h𝒜 : ofPolydisc σ c r φ ∈ 𝒜)
    (hφ : DifferentiableOn ℂ (e ∘ φ) (polydisc c r)) (hD : MapsTo φ (polydisc c r) D) :
    AnalyticOnNhd ℂ (f ∘ φ) (polydisc c r) :=
  (hf.differentiableOn_comp_polydisc h𝒜 hφ hD).analyticOnNhd_of_finiteDimensional
    (isOpen_polydisc c r)

/-- **Analyticity along families, on a ball of `ℂ^ι`**. -/
theorem HolomorphicAlongFamilies.analyticOnNhd_comp_ball
    (hf : HolomorphicAlongFamilies e 𝒜 D f) {r : ℝ} (h𝒜 : ofPolydisc σ c (fun _ ↦ r) φ ∈ 𝒜)
    (hφ : DifferentiableOn ℂ (e ∘ φ) (ball c r)) (hD : MapsTo φ (ball c r) D) :
    AnalyticOnNhd ℂ (f ∘ φ) (ball c r) :=
  (hf.differentiableOn_comp_ball h𝒜 hφ hD).analyticOnNhd_of_finiteDimensional isOpen_ball

end General

/-! ### Functions of pairs -/

namespace PairOn

variable {N n : ℕ} [NeZero n] {X : Finset (Site n)} {G : GaugeGroup N}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {𝒜 : Set (PolydiscFamily (PairOn N X))} {D : Set (PairOn N X)} {f : PairOn N X → F}
  {ι : Type*} [Fintype ι] {m : ℕ} {σ : ι ≃ Fin m} {c : ι → ℂ} {φ : (ι → ℂ) → PairOn N X}

/-- **A function holomorphic on a set of pairs is analytic along the holomorphic maps into the
set** with values in `(G^c)^𝖻 × (𝔤^c)^𝖻`, from an open set of a finite-dimensional complex normed
space (on a set `𝒮_k(U)` of [WL], where holomorphy along families is holomorphy in the pair). -/
theorem HolomorphicOn.analyticOnNhd_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (hf : HolomorphicOn G D f) {ψ : V → PairOn N X} {U : Set V}
    (hU : IsOpen U) (hψ : DifferentiableOn ℂ (toAmbient ∘ ψ) U)
    (hψU : MapsTo ψ U (D ∩ {q | q.MemComplexified G})) : AnalyticOnNhd ℂ (f ∘ ψ) U :=
  HolomorphicOnSet.analyticOnNhd_comp hf hU hψ hψU

/-- **A function of pairs holomorphic along the families of a class is analytic along them**
([WL] `def:dressed-loop`(iii) and l.1298: the insertions on the space of the step). -/
theorem HolomorphicAlong.analyticOnNhd_comp (hf : HolomorphicAlong G 𝒜 D f)
    {ψ : PolydiscFamily (PairOn N X)} (h𝒜 : ψ ∈ 𝒜) (hψ : ψ.IsHolomorphic toAmbient)
    (hD : MapsTo ψ.toFun ψ.domain (D ∩ {q | q.MemComplexified G})) :
    AnalyticOnNhd ℂ (f ∘ ψ.toFun) ψ.domain :=
  HolomorphicAlongFamilies.analyticOnNhd_comp hf h𝒜 hψ hD

/-- **Analyticity of a function of pairs along a family on a polydisc of `ℂ^ι`** ([WL],
`lem:word-expansion` and l.1621: the insertions along the moved pairs of the parameters of the
cubes). -/
theorem HolomorphicAlong.analyticOnNhd_comp_polydisc (hf : HolomorphicAlong G 𝒜 D f)
    {r : ι → ℝ} (h𝒜 : ofPolydisc σ c r φ ∈ 𝒜)
    (hφ : DifferentiableOn ℂ (toAmbient ∘ φ) (polydisc c r))
    (hD : MapsTo φ (polydisc c r) (D ∩ {q | q.MemComplexified G})) :
    AnalyticOnNhd ℂ (f ∘ φ) (polydisc c r) :=
  HolomorphicAlongFamilies.analyticOnNhd_comp_polydisc hf h𝒜 hφ hD

/-- **Analyticity of a function of pairs along a family on a ball of `ℂ^ι`**. -/
theorem HolomorphicAlong.analyticOnNhd_comp_ball (hf : HolomorphicAlong G 𝒜 D f) {r : ℝ}
    (h𝒜 : ofPolydisc σ c (fun _ ↦ r) φ ∈ 𝒜) (hφ : DifferentiableOn ℂ (toAmbient ∘ φ) (ball c r))
    (hD : MapsTo φ (ball c r) (D ∩ {q | q.MemComplexified G})) :
    AnalyticOnNhd ℂ (f ∘ φ) (ball c r) :=
  HolomorphicAlongFamilies.analyticOnNhd_comp_ball hf h𝒜 hφ hD

end PairOn

end WilsonLoop

end CoreLean
