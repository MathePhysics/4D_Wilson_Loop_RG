module

public import CoreLean.WilsonLoop.Core.ParameterCoefficient
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.ComponentFamiliesMeeting

/-!
# The expansion in localisation parameters over families of active components

`[WL]` Section `sec:localisation-expansion` expands the words of a dressed loop in parameters
`s(Δ)` attached to the cubes `Δ` of a grid, which switch off the propagators across the walls of a
partition.  What the expansion uses of the parameters is a locality property (`[WL]`, property (b)
of the parameters, as used in the remark after `eq:parameter-expansion`): if `s` vanishes outside
a set `𝔖` of cubes, a factor of the word depends only on the parameters of the components of `𝔖`
which meet the set on which the factor depends.  Then the coefficient of `𝔖` vanishes unless every
component of `𝔖` meets that set (is *active*), and the expansion `Φ(1) = Σ_𝔖 Φ_𝔖`
(`eq:parameter-expansion`) becomes a sum over the families of pairwise separated (no cube, no wall
in common) connected active sets of cubes, the components of `𝔖` (`[WL]`, the first part of the
proof of `lem:word-expansion`).

This file states the locality for a function of the parameters indexed by the vertices of any
graph `Γ` (the cubes of a grid with the graph of their walls) and proves the expansion over the
families of active components.

## Main definitions

* `ParamExp.DependsOnTouching Γ D g`: on the unit box of every set `S` at the base point `0`, `g`
  reads only the parameters of the components of `S` which meet `D` (`SimpleGraph.touchingPart`).

## Main statements

* `ParamExp.DependsOnTouching.of_dependsOn`: a function of the parameters of `D` alone is local
  for `D`; `ParamExp.DependsOnTouching.mono`, `ParamExp.DependsOnTouching.mono_graph`: locality
  for `D` and `Γ` gives it for larger sets and graphs.
* `ParamExp.DependsOnTouching.comp_left`: a function of a local factor is local for its set;
  `ParamExp.DependsOnTouching.comp`: a function of finitely many local factors is local for the
  union of their sets; in particular a word, multilinear in its factors.
* `ParamExp.coeff_eq_zero_of_eq_piecewise`: the coefficient of `S` vanishes if `g` reads on its box
  only the parameters of a set which misses a vertex of `S`.
* `ParamExp.DependsOnTouching.coeff_eq_zero`: the coefficient of `S` vanishes unless every
  component of `S` meets `D`.
* `ParamExp.DependsOnTouching.apply_one_eq_sum_coeff`: `g(1) = Σ_S g_S`, the sum over the sets `S`
  all of whose components meet `D`; `ParamExp.DependsOnTouching.apply_one_eq_sum_isComponentFamily`:
  the same sum over the families `𝔜` of connected, pairwise separated sets which meet `D`.

## Implementation notes

* The expansion is taken at the base point `0` (the parameters outside `S` vanish), as in `[WL]`:
  the parameters at `1` give the configuration of integration and at `0` the background.
* The locality is asked on the real unit box of `S` only, the points at which the coefficient
  `ParamExp.coeff S g 0` reads `g`, not at all complex parameters vanishing outside `S`.
* The set `D` on which a factor depends is a set of cubes (vertices of `Γ`), standing in for the
  source's "the interior of the component meets the dependence set" (bonds of an arc, `X^+_W`):
  for the factors of `[WL]` it is the set of cubes whose interiors meet that set.
* The sums carry a binder `[DecidablePred Γ.IsComponentFamily]` instead of using classical
  decidability inside the statement, so that they apply to any decidability instance.

## References

* `[WL]` (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`),
  `sec:localisation-expansion`, property (b) of the parameters, `eq:parameter-expansion` and the
  remark after it, and the proof of `lem:word-expansion`.
* Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:parameter-expansion`,
  `def:localisation`(i).
-/

@[expose] public section

open Function Finset Metric

noncomputable section

namespace CoreLean.ParamExp

variable {ι : Type*} [DecidableEq ι] {Γ Γ' : SimpleGraph ι} {S D D' : Finset ι}

/-- **The coefficient of `S` vanishes if, on its box, `g` reads only the parameters of a set `T`
which misses a vertex of `S`** (Balaban Core, `lem:parameter-expansion`, the last statement): `g`
does not depend on the parameter of that vertex there. -/
theorem coeff_eq_zero_of_eq_piecewise [Fintype ι] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {g : (ι → ℂ) → F} {T : Finset ι} {Δ : ι} (hΔS : Δ ∈ S)
    (hΔT : Δ ∉ T) (hga : AnalyticOnNhd ℂ g (unitBox S 0))
    (hg : ∀ p ∈ unitBox S 0, g p = g (T.piecewise p 0)) : coeff S g 0 = 0 := by
  refine coeff_eq_zero_of_update hΔS hga fun p hp ↦ ?_
  have hupd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) := hg _ (update_ofReal_mem_unitBox hp hΔS ht)
  rw [← Complex.ofReal_one, hupd 1 (by simp), ← Complex.ofReal_zero, hupd 0 (by simp)]
  congr 1
  ext i
  by_cases hi : i ∈ T
  · simp [hi, ne_of_mem_of_not_mem hi hΔT]
  · simp [hi]

variable (Γ) in
/-- **A factor which depends on the parameters of the components touching `D`** (`[WL]`,
`sec:localisation-expansion`, the remark after `eq:parameter-expansion`, which derives it from
property (b) of the parameters for a factor depending on the configuration on the cubes of `D`):
at every point `p` of the unit box of a set `S` of parameters at the base point `0`, that is, for
real parameters in `[0, 1]` which vanish outside `S`, `g` reads only the parameters of the
components of `S` which meet `D`: `g(p) = g(p_T)` with `p_T` the point which is `p` on the union
`T = Γ.touchingPart S D` of these components and `0` elsewhere.

This departs from the source in two ways, both of which make it a weaker hypothesis than what the
source provides: it is asked at the real points of the box only, not at all complex parameters
vanishing outside `S`; and `D` is a set of cubes, standing in for the source's "the interior of
the component meets the set on which the factor depends" (the bonds of an arc, or the dependence
set `X^+_W` of a member), which for the factors of `[WL]` holds with `D` the cubes whose interiors
meet that set.

With the parameters of `D` frozen at `1` such a factor is local about the centre `D` in the sense
of the Balaban Core (`ParamExp.DependsOnTouching.isLocalAbout_piecewise_one`,
`ParameterLocalisation.lean`). -/
def DependsOnTouching {F : Type*} (D : Finset ι) (g : (ι → ℂ) → F) : Prop :=
  ∀ S : Finset ι, ∀ p ∈ unitBox S 0, g p = g ((Γ.touchingPart S D).piecewise p 0)

namespace DependsOnTouching

variable {F : Type*} {g : (ι → ℂ) → F}

/-- A local factor reads only the parameters of any set `T` which contains the components of `S`
touching `D`. -/
theorem apply_eq_piecewise (hg : DependsOnTouching Γ D g) {T : Finset ι}
    (hT : Γ.touchingPart S D ⊆ T) {p : ι → ℂ} (hp : p ∈ unitBox S 0) :
    g p = g (T.piecewise p 0) := by
  calc g p = g ((Γ.touchingPart S D).piecewise p 0) := hg S p hp
    _ = g ((Γ.touchingPart S D).piecewise (T.piecewise p 0) 0) := by
      congr 1
      ext i
      by_cases hi : i ∈ Γ.touchingPart S D
      · simp [hi, hT hi]
      · simp [hi]
    _ = g (T.piecewise p 0) := (hg S _ (piecewise_zero_mem_unitBox T hp)).symm

/-- **A function of the parameters of `D` alone is local for `D`**: the components which do not
meet `D` carry no parameter of `D`. -/
theorem of_dependsOn (hg : DependsOn g ↑D) : DependsOnTouching Γ D g := by
  intro S p hp
  refine hg fun i hi ↦ ?_
  by_cases hiS : i ∈ S
  · simp [SimpleGraph.mem_touchingPart_of_mem hiS hi]
  · by_cases hiT : i ∈ Γ.touchingPart S D
    · simp [hiT]
    · simp [hiT, hp.2 i hiS]

/-- A constant is a local factor for every set, the empty one included. -/
theorem const (D : Finset ι) (c : F) : DependsOnTouching Γ D fun _ ↦ c :=
  fun _ _ _ ↦ rfl

/-- A factor local for `D` is local for every larger set. -/
theorem mono (hg : DependsOnTouching Γ D g) (h : D ⊆ D') : DependsOnTouching Γ D' g :=
  fun _ _ hp ↦ hg.apply_eq_piecewise (SimpleGraph.touchingPart_mono h) hp

/-- **A function of a local factor is local** for the same set. -/
theorem comp_left (hg : DependsOnTouching Γ D g) {F' : Type*} (f : F → F') :
    DependsOnTouching Γ D fun p ↦ f (g p) :=
  fun S p hp ↦ congrArg f (hg S p hp)

/-- A factor local for the components in `Γ` is local for the components in every larger graph,
which are unions of components in `Γ`. -/
theorem mono_graph (hg : DependsOnTouching Γ D g) (h : Γ ≤ Γ') : DependsOnTouching Γ' D g :=
  fun _ _ hp ↦ hg.apply_eq_piecewise (SimpleGraph.touchingPart_mono_graph h) hp

/-- **A function of finitely many local factors is local** for the union of their sets: the word
of `[WL]` `lem:word-expansion`, multilinear in its factors (transports along bonds and insertions
of members), each of which depends on the configuration on its own set of cubes. -/
theorem comp {K : Type*} [Fintype K] {G : K → Type*} {D : K → Finset ι}
    {g : ∀ k, (ι → ℂ) → G k} (hg : ∀ k, DependsOnTouching Γ (D k) (g k)) (Φ : (∀ k, G k) → F) :
    DependsOnTouching Γ (univ.biUnion D) fun p ↦ Φ fun k ↦ g k p := fun S p hp ↦
  congrArg Φ (funext fun k ↦ (hg k).mono (subset_biUnion_of_mem D (mem_univ k)) S p hp)

/-- **The coefficient of a set with a component which no factor reads vanishes** (`[WL]`, the
remark after `eq:parameter-expansion`: "if a component of `Y(𝔖)` is not active, the word does not
depend on its parameters and the term vanishes"). -/
theorem coeff_eq_zero [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (hg : DependsOnTouching Γ D g) (hga : AnalyticOnNhd ℂ g (unitBox S 0))
    (h : ¬Γ.ComponentsMeet S D) : coeff S g 0 = 0 := by
  obtain ⟨C, hC, hCD⟩ := SimpleGraph.exists_disjoint_of_not_componentsMeet h
  obtain ⟨Δ, hΔ⟩ := (Γ.componentsIn S).nonempty_of_mem_parts hC
  exact coeff_eq_zero_of_eq_piecewise ((Γ.componentsIn S).le hC hΔ)
    (disjoint_left.1 (SimpleGraph.disjoint_touchingPart hC hCD) hΔ) hga (hg S)

/-- **The expansion in localisation parameters over the sets of active components** (`[WL]`,
`eq:parameter-expansion` and the remark after it): for a local factor `g` of the parameters
`s ∈ ℂ^ι`, analytic on the open polydisc of a radius `r > 1`, `g(1) = Σ_S g_S`, the sum over the
sets `S` of vertices of `Γ` every component of which meets `D` (is active), `g_S` being the
coefficient of `lem:parameter-expansion` at the base point `0`. -/
theorem apply_one_eq_sum_coeff [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (hg : DependsOnTouching Γ D g) {r : ℝ} (hr : 1 < r)
    (hga : AnalyticOnNhd ℂ g (ball 0 r)) :
    g 1 = ∑ S with Γ.ComponentsMeet S D, coeff S g 0 := by
  have h0 : (0 : ι → ℂ) ∈ ball (0 : ι → ℂ) r := mem_ball_self (by linarith)
  have hexp := expansion_coeff_of_ball univ hr g hga 0 h0
  simp only [piecewise_univ, powerset_univ] at hexp
  rw [hexp, sum_filter]
  refine sum_congr rfl fun S _ ↦ ?_
  split_ifs with h
  · rfl
  · exact hg.coeff_eq_zero (hga.mono (unitBox_subset_ball hr h0)) h

/-- **The expansion in localisation parameters over the families of active components** (`[WL]`,
`eq:parameter-expansion` and the first part of the proof of `lem:word-expansion`): for a local
factor `g` of the parameters `s ∈ ℂ^ι`, analytic on the open polydisc of a radius `r > 1`,
`g(1) = Σ_𝔜 g_{⋃𝔜}`, the sum over the families `𝔜` of connected, pairwise separated sets of
vertices of `Γ` (for cubes: no cube and no wall in common) each of which meets `D` (is active),
`g_{⋃𝔜}` being the coefficient of `lem:parameter-expansion` at the base point `0`. -/
theorem apply_one_eq_sum_isComponentFamily [Fintype ι] [DecidablePred Γ.IsComponentFamily]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (hg : DependsOnTouching Γ D g)
    {r : ℝ} (hr : 1 < r) (hga : AnalyticOnNhd ℂ g (ball 0 r)) :
    g 1 = ∑ 𝔜 ∈ Γ.componentFamiliesMeeting D, coeff (𝔜.sup id) g 0 := by
  rw [hg.apply_one_eq_sum_coeff hr hga, Γ.sum_componentsMeet_eq_sum_componentFamiliesMeeting]

end DependsOnTouching

end CoreLean.ParamExp
