module

public import CoreLean.WilsonLoop.Core.LocalisationExpansion
public import CoreLean.WilsonLoop.Core.LocalisationField
public import CoreLean.WilsonLoop.Core.SiteNeighbourhood
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.HolomorphicAnalytic
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Group.Pi

/-!
# The locality of the field of the localisation expansion — [WL] `sec:localisation-expansion`(b)

The field `𝐇(s, B')` of [WL] `sec:localisation-expansion` (`CoreLean.WilsonLoop.LocalisationField`)
has, besides the holomorphy and the bound which the structure records, a locality property, [WL]
property (b) of the parameters (Core `prop:parameter-field`(iii), (iv)):

> If `s(Δ) = 0` for every `Δ ∉ 𝔖`, then `𝐇(s, B')` vanishes outside the set `Z(𝔖)`, and on a
> component `Y` of `Y(𝔖)` it depends only on the restrictions of `s`, of `B'`, and of the pair to
> `Y`; we write `𝐇_Y(s, B')` for it.

This file states the property as a predicate `LocalisationField.IsLocal Γ Δ Δ'` on the field, for
a graph `Γ` on the cubes (for the cubes of a grid, the graph `CoreLean.wallGraph` of their walls,
whose connected sets are those of Core `def:localisation`(i)), an assignment `Δ μ x` of a cube to
every positive bond `(μ, x)` of the fine lattice of `𝐇` (in [WL] the cube of the initial site `x`),
and an assignment `Δ' μ x` of a cube to every positive bond of the lattice of `B'` (at the step
`k`, the lattice `T^{(k)}`; at the step from order zero `Δ' = Δ`), and derives what the
expansion of the words (`lem:word-expansion`) uses of it: at each positive bond, the value of the
field is a function of the parameters which reads the parameters of the component of its cube only
(`LocalisationField.IsLocal.dependsOnTouching`), in the form `ParamExp.DependsOnTouching` of the
expansion over the families of active components; and in the field `B'` it reads the bonds of
`Y(𝔖)` only (`LocalisationField.IsLocal.toFun_congr_right`), the bonds of `B'` whose cube `Δ'`
lies in `𝔖`.  It also records the analyticity of
the field in the parameters (`LocalisationField.analyticOnNhd_left`), the other hypothesis of that
expansion.

## Main definitions

* `CoreLean.WilsonLoop.LocalisationField.VanishesOutside H Z`: for parameters vanishing outside a
  set `𝔖` of cubes, the field vanishes at the positive bonds outside `Z(𝔖)`.
* `CoreLean.WilsonLoop.LocalisationField.IsLocal H Γ Δ Δ'`: [WL] property (b), with `Z(𝔖)`
  replaced by the bonds `Y(𝔖)` whose cube lies in `𝔖`.
* `CoreLean.WilsonLoop.cubeIndicator Δ' Y B`: the restriction of a field `B` to the bonds whose
  cube `Δ'` lies in a set `Y` of cubes, extended by zero; its norm is the supremum `|B|_Y`
  (`norm_cubeIndicator_le_iff`).
* `LocalisationField.maskBonds` precomposes a localisation field with restriction to a set of
  input bonds, extended by zero.

## Main statements

* `CoreLean.WilsonLoop.LocalisationField.analyticOnNhd`,
  `CoreLean.WilsonLoop.LocalisationField.analyticOnNhd_left`: the field is analytic on its polydisc,
  and in the parameters on the polydisc `‖s‖ < R` at every field `‖B'‖ < ε`.
* `CoreLean.WilsonLoop.LocalisationField.IsLocal.toFun_piecewise_part`: on a component `Y` of `𝔖`,
  the field at `s` is the field `𝐇_Y(s, B')` at the parameters `s` on `Y` and `0` elsewhere.
* `CoreLean.WilsonLoop.LocalisationField.IsLocal.toFun_congr_of_mem_parts`: the field `𝐇_Y` on a
  component `Y` does not depend on the other components: two sets `𝔖`, `𝔖'` having `Y` as a
  common component give the same field on `Y`.
* `CoreLean.WilsonLoop.LocalisationField.IsLocal.toFun_cubeIndicator`: on a component `Y`, the
  field at `B'` is the field at the restriction of `B'` to `Y`.
* `CoreLean.WilsonLoop.LocalisationField.IsLocal.norm_toFun_le_norm_cubeIndicator`: the bound
  `|𝐇_Y(s, B')| ≤ C_𝐇|B'|_Y` of `eq:localised-h-bound`, with `|B'|_Y` the norm of the restriction
  of `B'` to the bonds of `B'` whose cube `Δ'` lies in `Y`;
  `LocalisationField.IsLocal.norm_toFun_le_on`: the same by any `r ≥ 0` bounding `B'` there.
* `CoreLean.WilsonLoop.LocalisationField.IsLocal.toFun_congr_right`: for parameters vanishing
  outside `𝔖`, the field reads `B'` at the bonds of `Y(𝔖)` only.
* `CoreLean.WilsonLoop.LocalisationField.IsLocal.dependsOnTouching`: at the positive bond `(μ, x)`
  the field depends on the parameters of the component touching the cube `Δ μ x` only;
  `CoreLean.WilsonLoop.LocalisationField.IsLocal.dependsOnTouching_bondCubes`: on a grid, at the
  positive bond carrying a bond `b`, on the components touching the cubes of `b`.
* `CoreLean.WilsonLoop.LocalisationField.isLocal_ofCube`: the field `s(Δ_b)B'(b)` of the step from
  order zero is local.
* `CoreLean.WilsonLoop.CubeGrid.cubeOf_posCoord_mem_bondCubes`: on a grid, the cube of a bond in
  the convention of the locality, that of the initial site of its positive bond, is a cube of the
  bond.

## Implementation notes

* **The set `Z(𝔖)`.**  Core (`prop:parameter-field`(iii), the paragraph before it) has the field
  vanish outside `Z(𝔖)`, the union of the cubes `□̃⁴` of the walk cubes `□` with `□̃⁹ ⊆ Y(𝔖)`, a
  set of sites at a distance of more than `5M_w a_n` from the complement of `Y(𝔖)`; at the step
  from order zero [WL] takes for it the bonds whose initial site lies in `Y(𝔖)`.  The walk cubes
  are not formalised, and what the expansion of the words uses is the vanishing outside
  `Y(𝔖) ⊇ Z(𝔖)`, which `IsLocal` asks.  The vanishing outside a smaller set is the separate
  predicate `VanishesOutside Z`, which implies the one of `IsLocal` whenever `Z(𝔖) ⊆ Y(𝔖)`
  (`VanishesOutside.mono`): [WL] (b) for Core's `Z` is `H.IsLocal Γ Δ Δ' ∧ H.VanishesOutside Z`.
* **The bonds of a set of cubes.**  The field is a function of the positive bonds `(μ, x)`, and a
  positive bond lies in a union of cubes when its cube `Δ μ x` does; in [WL] this is the cube of
  the initial site, as in Core, which reads the field and `𝔟` at the bonds `c` by their first end
  `c₋`, and as in [WL] at the step from order zero ("the restriction of `𝐇(s, B')` to the bonds
  with initial site in `Y`").
* **Two lattices.**  The field `𝐇` and the field `B'` live on different lattices at the steps
  `k ≥ 1` (`LocalisationField`), so that their bonds have their cubes through two maps: `Δ` for
  the fine bonds of `𝐇`, and `Δ'` for the bonds of `B'`, those of the lattice `T^{(k)}`, whose
  initial sites are sites of the fine lattice.  The supremum `|B'|_Y` of `eq:localised-h-bound` is
  taken over the bonds of `B'` whose cube `Δ'` lies in `Y`.  At the step from order zero `B'` lives
  on the fine lattice, and `Δ' = Δ`.
* **The components.**  "On a component `Y` it depends only on the restrictions to `Y`" is the
  field `IsLocal.toFun_congr`, Core `prop:parameter-field`(iv) word for word: for one set `𝔖`, two
  pairs `(s, B)`, `(s', B')` with `s`, `s'` vanishing outside `𝔖` and agreeing on a component `Y`
  give the same field on `Y`.  That `𝐇_Y` does not depend on the other components either, so that
  two sets `𝔖`, `𝔖'` having `Y` as a common component give the same field on `Y`, is a consequence
  (`IsLocal.toFun_congr_of_mem_parts`): both fields are the field at the parameters `s` on `Y`
  and `0` elsewhere (`IsLocal.toFun_piecewise_part`).
* **The local bound.**  The structure bounds the field by the supremum `‖B'‖` of `B'` on all the
  bonds; the bound `|𝐇_Y(s, B')| ≤ C_𝐇|B'|_Y` of `eq:localised-h-bound` by its supremum on the
  bonds of `B'` whose cube `Δ'` lies in `Y` follows from the locality, by replacing `B'` with its
  extension by zero from those bonds (`cubeIndicator`, `IsLocal.toFun_cubeIndicator`,
  `IsLocal.norm_toFun_le_norm_cubeIndicator`).
* **The domain.**  The field of the structure is a total function, defined by the source on the
  polydisc only; the locality is asked on the polydisc `H.domain`, where the source states it.
* **The pair.**  The structure is a field at a fixed pair `(U_{k+1}, J(U_{k+1}))`, so the dependence
  on the pair, the third quantity of (b), is not expressed.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), Section `sec:localisation-expansion`, property (b) of
  the parameters, "The step from order zero", `eq:parameter-expansion` and the remark after it.
* Core (`BALABAN_CORE.tex`), `def:localisation`(i), `def:parameter-operators`(iii),
  `prop:parameter-field`(iii), (iv).
-/

@[expose] public section

open Finset Metric

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The cube of the positive bond carrying a bond is a cube of the bond**: the initial site of
`t.posCoord`, the positive bond which carries `t`, is an end of `t`.  So the cube of a bond in the
convention of `LocalisationField.IsLocal` on a grid, the cube of the initial site of its positive
bond, is one of the cubes which meet the bond (`CubeGrid.bondCubes`). -/
theorem CubeGrid.cubeOf_posCoord_mem_bondCubes {n : ℕ} (g : CubeGrid n) (t : Bond n) :
    g.cubeOf t.posCoord.2 ∈ g.bondCubes t := by
  obtain ⟨x, μ, _ | _⟩ := t
  · simp [Bond.plus]
  · simp

/-! ### The restriction of a field to the bonds of a set of cubes -/

section CubeIndicator

variable {m : ℕ} {ι E : Type*} (Δ' : Fin 4 → Site m → ι)

/-- **The restriction of a field to the bonds of a set of cubes**, extended by zero to the other
bonds ([WL] `sec:localisation-expansion`(c): the field `B'` on the bonds of `Y`, whose supremum is
`|B'|_Y`): for an assignment `Δ' μ x` of a cube to every positive bond `(μ, x)`, the field which is
`B μ x` at the bonds whose cube lies in `Y` and `0` at the others, the indicator
(`Set.indicator`) of these bonds at each direction. -/
def cubeIndicator [Zero E] (Y : Set ι) (B : Fin 4 → Site m → E) : Fin 4 → Site m → E :=
  fun μ ↦ {x | Δ' μ x ∈ Y}.indicator (B μ)

variable {Δ'} {Y Y' : Set ι} {μ : Fin 4} {x : Site m}

section Zero

variable [Zero E] {B B' : Fin 4 → Site m → E}

theorem cubeIndicator_apply [Decidable (Δ' μ x ∈ Y)] :
    cubeIndicator Δ' Y B μ x = if Δ' μ x ∈ Y then B μ x else 0 := by
  split_ifs with h
  · exact Set.indicator_of_mem (s := {x | Δ' μ x ∈ Y}) h _
  · exact Set.indicator_of_notMem (s := {x | Δ' μ x ∈ Y}) h _

@[simp]
theorem cubeIndicator_of_mem (h : Δ' μ x ∈ Y) : cubeIndicator Δ' Y B μ x = B μ x :=
  Set.indicator_of_mem (s := {x | Δ' μ x ∈ Y}) h _

@[simp]
theorem cubeIndicator_of_notMem (h : Δ' μ x ∉ Y) : cubeIndicator Δ' Y B μ x = 0 :=
  Set.indicator_of_notMem (s := {x | Δ' μ x ∈ Y}) h _

@[simp]
theorem cubeIndicator_univ : cubeIndicator Δ' Set.univ B = B := by
  funext μ x
  simp

@[simp]
theorem cubeIndicator_empty : cubeIndicator Δ' ∅ B = 0 := by
  funext μ x
  simp

@[simp]
theorem cubeIndicator_zero : cubeIndicator Δ' Y (0 : Fin 4 → Site m → E) = 0 := by
  funext μ x
  by_cases h : Δ' μ x ∈ Y <;> simp [h]

/-- Restricting twice restricts to the intersection. -/
@[simp]
theorem cubeIndicator_cubeIndicator :
    cubeIndicator Δ' Y (cubeIndicator Δ' Y' B) = cubeIndicator Δ' (Y ∩ Y') B := by
  funext μ x
  by_cases h : Δ' μ x ∈ Y <;> by_cases h' : Δ' μ x ∈ Y' <;> simp [h, h']

/-- The restriction to `Y` reads the field at the bonds of `Y` only. -/
theorem cubeIndicator_congr (h : ∀ μ x, Δ' μ x ∈ Y → B μ x = B' μ x) :
    cubeIndicator Δ' Y B = cubeIndicator Δ' Y B' := by
  funext μ x
  by_cases hx : Δ' μ x ∈ Y
  · simp [hx, h μ x hx]
  · simp [hx]

end Zero

section Norm

variable [NeZero m] [SeminormedAddGroup E] {B : Fin 4 → Site m → E}

/-- The restriction to a set of cubes has at most the supremum norm of the field. -/
theorem norm_cubeIndicator_le : ‖cubeIndicator Δ' Y B‖ ≤ ‖B‖ :=
  Pi.norm_mono fun μ ↦ Pi.norm_mono fun x ↦ by
    by_cases h : Δ' μ x ∈ Y <;> simp [h]

/-- **The supremum `|B|_Y`**: a bound `r ≥ 0` of the field at the bonds of `Y` bounds its
restriction to `Y`. -/
theorem norm_cubeIndicator_le_of_forall {r : ℝ} (hr₀ : 0 ≤ r)
    (hr : ∀ μ x, Δ' μ x ∈ Y → ‖B μ x‖ ≤ r) : ‖cubeIndicator Δ' Y B‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg hr₀).2 fun μ ↦ (pi_norm_le_iff_of_nonneg hr₀).2 fun x ↦ by
    by_cases h : Δ' μ x ∈ Y
    · simpa [h] using hr μ x h
    · simpa [h] using hr₀

/-- The restriction to `Y` bounds the field at every bond of `Y`. -/
theorem norm_apply_le_norm_cubeIndicator (h : Δ' μ x ∈ Y) : ‖B μ x‖ ≤ ‖cubeIndicator Δ' Y B‖ := by
  rw [← cubeIndicator_of_mem (B := B) h]
  exact (norm_le_pi_norm (cubeIndicator Δ' Y B μ) x).trans (norm_le_pi_norm _ μ)

/-- **`|B|_Y ≤ r` iff `‖B‖ ≤ r` at the bonds of `Y`**, for `r ≥ 0`. -/
theorem norm_cubeIndicator_le_iff {r : ℝ} (hr₀ : 0 ≤ r) :
    ‖cubeIndicator Δ' Y B‖ ≤ r ↔ ∀ μ x, Δ' μ x ∈ Y → ‖B μ x‖ ≤ r :=
  ⟨fun h _ _ hx ↦ (norm_apply_le_norm_cubeIndicator hx).trans h,
    norm_cubeIndicator_le_of_forall hr₀⟩

end Norm

end CubeIndicator

namespace LocalisationField

variable {N n m : ℕ} [NeZero n] [NeZero m] {G : GaugeGroup N} {ι : Type*} [Fintype ι]
  (H : LocalisationField G n m ι)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### Analyticity -/

/-- **The field is analytic on its polydisc** ([WL] `sec:localisation-expansion`(c): holomorphic
in `s` and `B'`). -/
theorem analyticOnNhd : AnalyticOnNhd ℂ (fun p ↦ H p.1 p.2) H.domain :=
  H.differentiableOn.analyticOnNhd_of_finiteDimensional H.isOpen_domain

/-- At a field `‖B'‖ < ε`, the field is holomorphic in the parameters on the polydisc `‖s‖ < R`
([WL] `sec:localisation-expansion`(c)). -/
theorem differentiableOn_left {B' : Fin 4 → Site m → Mat} (hB' : ‖B'‖ < H.fieldRadius) :
    DifferentiableOn ℂ (H · B') (ball 0 H.paramRadius) :=
  H.differentiableOn.comp (differentiableOn_id.prodMk (differentiableOn_const B'))
    fun _ hs ↦ Set.mk_mem_prod hs (mem_ball_zero_iff.2 hB')

/-- **The field is analytic in the parameters** on the polydisc `‖s‖ < R`, at every field
`‖B'‖ < ε`: the hypothesis of analyticity of the expansion in the parameters
(`ParamExp.DependsOnTouching.apply_one_eq_sum_isComponentFamily`, with `1 < R`). -/
theorem analyticOnNhd_left {B' : Fin 4 → Site m → Mat} (hB' : ‖B'‖ < H.fieldRadius) :
    AnalyticOnNhd ℂ (H · B') (ball 0 H.paramRadius) :=
  (H.differentiableOn_left hB').analyticOnNhd_of_finiteDimensional isOpen_ball

/-- The field is analytic in the parameters at every point of the polydisc ([WL]
`sec:localisation-expansion`(c)). -/
theorem analyticAt_left {s : ι → ℂ} {B' : Fin 4 → Site m → Mat} (hs : ‖s‖ < H.paramRadius)
    (hB' : ‖B'‖ < H.fieldRadius) : AnalyticAt ℂ (H · B') s :=
  H.analyticOnNhd_left hB' s (mem_ball_zero_iff.2 hs)

/-! ### The vanishing outside a set of bonds -/

/-- **The field vanishes outside `Z`** ([WL] `sec:localisation-expansion`(b), Core
`prop:parameter-field`(iii): "`𝐇(s, B')` vanishes outside the set `Z(𝔖)`"): on the polydisc, at
parameters vanishing outside a set `𝔖` of cubes, the field vanishes at the positive bonds outside
`Z(𝔖)`. -/
def VanishesOutside (Z : Finset ι → Set (Fin 4 × Site n)) : Prop :=
  ∀ ⦃S : Finset ι⦄ ⦃s : ι → ℂ⦄ ⦃B' : Fin 4 → Site m → Mat⦄, (s, B') ∈ H.domain →
    (∀ i ∉ S, s i = 0) → ∀ μ x, (μ, x) ∉ Z S → H s B' μ x = 0

variable {H} in
/-- A field vanishing outside `Z` vanishes outside every larger `Z'`. -/
theorem VanishesOutside.mono {Z Z' : Finset ι → Set (Fin 4 × Site n)} (h : H.VanishesOutside Z)
    (hZ : ∀ S, Z S ⊆ Z' S) : H.VanishesOutside Z' :=
  fun _ _ _ hp hs μ x hμx ↦ h hp hs μ x fun h' ↦ hμx (hZ _ h')

/-! ### The polydisc -/

variable {H} in
/-- The polydisc contains, with a point `(s, B)`, every point of smaller norms in both entries. -/
theorem mem_domain_of_norm_le {s s' : ι → ℂ} {B B' : Fin 4 → Site m → Mat}
    (hp : (s, B) ∈ H.domain) (hs : ‖s'‖ ≤ ‖s‖) (hB : ‖B'‖ ≤ ‖B‖) : (s', B') ∈ H.domain := by
  rw [mem_domain] at hp ⊢
  exact ⟨hs.trans_lt hp.1, hB.trans_lt hp.2⟩

variable {H} in
/-- **The unit box lies in the polydisc**: the parameters in `[0, 1]` on a set of cubes and `0`
elsewhere (`ParamExp.unitBox`), the points at which the expansion in the parameters reads its
factors, lie in the polydisc with every field `‖B'‖ < ε`, since `1 < R`. -/
theorem mk_mem_domain_of_mem_unitBox {S : Finset ι} {p : ι → ℂ} (hp : p ∈ ParamExp.unitBox S 0)
    {B' : Fin 4 → Site m → Mat} (hB' : ‖B'‖ < H.fieldRadius) : (p, B') ∈ H.domain :=
  H.mem_domain.2 ⟨mem_ball_zero_iff.1 (ParamExp.unitBox_subset_ball H.one_lt_paramRadius
    (mem_ball_self (zero_lt_one.trans H.one_lt_paramRadius)) hp), hB'⟩

variable {H} [DecidableEq ι] in
/-- **The parameters on a set of cubes lie in the polydisc**: the parameters which are `s` on `T`
and `0` elsewhere lie in the polydisc with `s` (`Finset.norm_piecewise_zero_le`).  For a
component `T = Y` these are the parameters of `𝐇_Y(s, B')` (`IsLocal.toFun_piecewise_part`). -/
theorem piecewise_mem_domain (T : Finset ι) {s : ι → ℂ} {B' : Fin 4 → Site m → Mat}
    (hp : (s, B') ∈ H.domain) : (T.piecewise s 0, B') ∈ H.domain :=
  mem_domain_of_norm_le hp (T.norm_piecewise_zero_le s) le_rfl

/-! ### Restriction of the input to a set of bonds -/

/-- Precompose with restriction of `B'` to `E`, extended by zero ([WL]
`sec:localisation-expansion`, the bonds of `𝖻(Ω_{k+1})`). Both radii are unchanged.
We allow an equal output size and a larger bound, so that at order zero we can use
`T⁽⁰⁾ = T` and the same constant for the field and its differences. -/
def maskBonds (hG : G.LieInput) (E : Set (Fin 4 × Site m)) {l : ℕ} [NeZero l] (e : n = l)
    {CH : ℝ} (hCH : H.normConst ≤ CH) : LocalisationField G l m ι where
  toFun s B μ x := H s (cubeIndicator Prod.mk E B) μ (x.cast e.symm)
  paramRadius := H.paramRadius
  fieldRadius := H.fieldRadius
  normConst := CH
  one_lt_paramRadius := H.one_lt_paramRadius
  fieldRadius_pos := H.fieldRadius_pos
  normConst_nonneg := H.normConst_nonneg.trans hCH
  differentiableOn := by
    subst l
    have hd : DifferentiableOn ℂ (fun p ↦ (p.1, cubeIndicator Prod.mk E p.2)) H.domain := by
      refine differentiableOn_fst.prodMk (differentiableOn_pi.2 fun μ ↦
        differentiableOn_pi.2 fun x ↦ ?_)
      by_cases hx : (μ, x) ∈ E
      · simp only [cubeIndicator_of_mem hx]
        exact differentiableOn_pi.1 (differentiableOn_pi.1 differentiableOn_snd μ) x
      · simp only [cubeIndicator_of_notMem hx]
        exact differentiableOn_const _
    exact H.differentiableOn.comp hd fun _ hp ↦
      mem_domain_of_norm_le hp le_rfl norm_cubeIndicator_le
  mem_lieC s B hs hB hlie μ x := by
    refine H.mem_lieC s _ hs (norm_cubeIndicator_le.trans_lt hB) ?_ μ _
    intro ν y
    by_cases hy : (ν, y) ∈ E
    · rw [cubeIndicator_of_mem hy]
      exact hlie ν y
    · rw [cubeIndicator_of_notMem hy]
      exact (G.lieCSubmodule hG).zero_mem
  norm_le s B hs hB := by
    subst l
    exact (H.norm_le s _ hs (norm_cubeIndicator_le.trans_lt hB)).trans
      (mul_le_mul hCH norm_cubeIndicator_le (norm_nonneg _) (H.normConst_nonneg.trans hCH))
  toFun_zero_left B hB := by
    subst l
    exact H.toFun_zero_left _ (norm_cubeIndicator_le.trans_lt hB)

/-- The masked field reads the zero extension of the input on `E`. -/
@[simp]
theorem maskBonds_apply (hG : G.LieInput) (E : Set (Fin 4 × Site m)) {l : ℕ} [NeZero l]
    (e : n = l) {CH : ℝ} (hCH : H.normConst ≤ CH) (s : ι → ℂ) (B : Fin 4 → Site m → Mat)
    (μ : Fin 4) (x : Site l) :
    H.maskBonds hG E e hCH s B μ x = H s (cubeIndicator Prod.mk E B) μ (x.cast e.symm) :=
  rfl

/-! ### The locality -/

variable [DecidableEq ι]

/-- **The locality of the field of the localisation expansion** ([WL] `sec:localisation-expansion`,
property (b) of the parameters; Core `prop:parameter-field`(iii), (iv)), for a graph `Γ` on the
cubes (for a grid, `CoreLean.wallGraph`: the cubes which share a wall), the cube `Δ μ x` of each
positive bond of the fine lattice of `𝐇` and the cube `Δ' μ x` of each positive bond of the
lattice of `B'` (in [WL], the cube of its initial site; at the step from order zero the lattices
are the same and `Δ' = Δ`).  On the polydisc, for parameters `s` vanishing outside a set `𝔖` of
cubes:
* the field vanishes at the bonds whose cube is not in `𝔖`;
* on a component `Y` of `𝔖` the field depends only on the parameters on `Y` and on `B'` at the
  bonds of `Y` (Core `prop:parameter-field`(iv)): two pairs `(s, B)`, `(s', B')` with `s`, `s'`
  vanishing outside `𝔖`, agreeing on `Y`, and with `B = B'` at the bonds of `B'` whose cube `Δ'`
  lies in `Y`, give the same field at the bonds of `𝐇` whose cube `Δ` lies in `Y`.

This departs from the source in the set outside which the field vanishes: the bonds of `Y(𝔖)`,
which contain those of Core's `Z(𝔖)`.  The vanishing outside `Z(𝔖)` is
`H.VanishesOutside Z`, which implies the first property (`VanishesOutside.mono`); see the
implementation notes of the module.  The dependence on the pair is not expressed, the field being
taken at a fixed pair. -/
structure IsLocal (Γ : SimpleGraph ι) (Δ : Fin 4 → Site n → ι) (Δ' : Fin 4 → Site m → ι) :
    Prop where
  /-- At parameters vanishing outside `𝔖`, the field vanishes at the bonds whose cube is not in
  `𝔖`. -/
  vanishesOutside : H.VanishesOutside fun S ↦ {p | Δ p.1 p.2 ∈ S}
  /-- On a component `Y` of `𝔖`, the field depends only on the parameters on `Y` and on the field
  `B'` at the bonds of `Y` (Core `prop:parameter-field`(iv)). -/
  toFun_congr : ∀ ⦃S Y : Finset ι⦄ ⦃s s' : ι → ℂ⦄ ⦃B B' : Fin 4 → Site m → Mat⦄,
    (s, B) ∈ H.domain → (s', B') ∈ H.domain → (∀ i ∉ S, s i = 0) → (∀ i ∉ S, s' i = 0) →
    Y ∈ (Γ.componentsIn S).parts → (∀ i ∈ Y, s i = s' i) →
    (∀ μ x, Δ' μ x ∈ Y → B μ x = B' μ x) → ∀ μ x, Δ μ x ∈ Y → H s B μ x = H s' B' μ x

namespace IsLocal

variable {H} {Γ : SimpleGraph ι} {Δ : Fin 4 → Site n → ι} {Δ' : Fin 4 → Site m → ι}
  {S : Finset ι} {s : ι → ℂ} {B B' : Fin 4 → Site m → Matrix (Fin N) (Fin N) ℂ}

/-- At parameters vanishing outside `𝔖`, the field vanishes at the bonds whose cube is not in
`𝔖`. -/
theorem toFun_eq_zero (hH : H.IsLocal Γ Δ Δ') (hp : (s, B') ∈ H.domain) (hs : ∀ i ∉ S, s i = 0)
    {μ : Fin 4} {x : Site n} (hx : Δ μ x ∉ S) : H s B' μ x = 0 :=
  hH.vanishesOutside hp hs μ x hx

/-- **The field on a component** ([WL] `sec:localisation-expansion`(b): "we write `𝐇_Y(s, B')` for
it"): for parameters vanishing outside `𝔖` and a component `Y` of `𝔖`, the field at the bonds of
`Y` is the field at the parameters which are `s` on `Y` and `0` elsewhere. -/
theorem toFun_piecewise_part (hH : H.IsLocal Γ Δ Δ') (hp : (s, B') ∈ H.domain)
    (hs : ∀ i ∉ S, s i = 0) {Y : Finset ι} (hY : Y ∈ (Γ.componentsIn S).parts) {μ : Fin 4}
    {x : Site n} (hx : Δ μ x ∈ Y) : H (Y.piecewise s 0) B' μ x = H s B' μ x := by
  have hYS : Y ⊆ S := by simpa using (Γ.componentsIn S).le hY
  exact hH.toFun_congr (piecewise_mem_domain Y hp) hp
    (fun i hi ↦ Y.piecewise_eq_of_notMem _ _ fun h ↦ hi (hYS h)) hs hY
    (fun i hi ↦ Y.piecewise_eq_of_mem _ _ hi) (fun _ _ _ ↦ rfl) μ x hx

/-- **The field on a component does not depend on the other components** ([WL]
`sec:localisation-expansion`(b), Core `prop:parameter-field`(iv)): two pairs `(s, B)`, `(s', B')`
with `s`, `s'` vanishing outside sets `𝔖`, `𝔖'` of which `Y` is a common component, and which agree
on `Y`, give the same field at the bonds of `Y`.  Both are the field at the parameters `s'` on `Y`
and `0` elsewhere (`toFun_piecewise_part`). -/
theorem toFun_congr_of_mem_parts (hH : H.IsLocal Γ Δ Δ') {S' Y : Finset ι} {s' : ι → ℂ}
    (hB : (s, B) ∈ H.domain) (hB' : (s', B') ∈ H.domain) (hs : ∀ i ∉ S, s i = 0)
    (hs' : ∀ i ∉ S', s' i = 0) (hY : Y ∈ (Γ.componentsIn S).parts)
    (hY' : Y ∈ (Γ.componentsIn S').parts) (hss' : ∀ i ∈ Y, s i = s' i)
    (hBB' : ∀ μ x, Δ' μ x ∈ Y → B μ x = B' μ x) {μ : Fin 4} {x : Site n} (hx : Δ μ x ∈ Y) :
    H s B μ x = H s' B' μ x := by
  have hYS : Y ⊆ S := by simpa using (Γ.componentsIn S).le hY
  refine (hH.toFun_congr hB (piecewise_mem_domain Y hB') hs
    (fun i hi ↦ Y.piecewise_eq_of_notMem _ _ fun h ↦ hi (hYS h)) hY
    (fun i hi ↦ (hss' i hi).trans (Y.piecewise_eq_of_mem _ _ hi).symm) hBB' μ x hx).trans ?_
  exact hH.toFun_piecewise_part hB' hs' hY' hx

/-- **The field reads `B'` on `Y(𝔖)` only** ([WL] `sec:localisation-expansion`(b), and the
locality of `Y_G` in the fluctuation field in `lem:word-expansion`): on the polydisc, at
parameters vanishing outside `𝔖`, two fields `B`, `B'` which agree at the bonds whose cube `Δ'` is
in `𝔖` give the same field `𝐇`. -/
theorem toFun_congr_right (hH : H.IsLocal Γ Δ Δ') (hB : (s, B) ∈ H.domain)
    (hB' : (s, B') ∈ H.domain) (hs : ∀ i ∉ S, s i = 0)
    (hBB' : ∀ μ x, Δ' μ x ∈ S → B μ x = B' μ x) : H s B = H s B' := by
  funext μ x
  by_cases hx : Δ μ x ∈ S
  · exact hH.toFun_congr hB hB' hs hs ((Γ.componentsIn S).part_mem.2 hx) (fun _ _ ↦ rfl)
      (fun μ' x' h' ↦ hBB' μ' x' ((Γ.componentsIn S).part_subset _ h')) μ x
      ((Γ.componentsIn S).mem_part hx)
  · rw [hH.toFun_eq_zero hB hs hx, hH.toFun_eq_zero hB' hs hx]

/-- **The field on a component is the field at the restriction of `B'`** ([WL]
`sec:localisation-expansion`(b), (c): `𝐇_Y(s, B')` is the field at the restriction of `B'` to the
bonds of `Y`): on the polydisc, for parameters vanishing outside `𝔖` and a component `Y` of `𝔖`,
the field at `B'` and at its restriction to the bonds of `B'` whose cube `Δ'` lies in `Y`
(`cubeIndicator`) agree at the bonds of `𝐇` whose cube `Δ` lies in `Y`. -/
theorem toFun_cubeIndicator (hH : H.IsLocal Γ Δ Δ') (hp : (s, B') ∈ H.domain)
    (hs : ∀ i ∉ S, s i = 0) {Y : Finset ι} (hY : Y ∈ (Γ.componentsIn S).parts) {μ : Fin 4}
    {x : Site n} (hx : Δ μ x ∈ Y) : H s (cubeIndicator Δ' (Y : Set ι) B') μ x = H s B' μ x :=
  (hH.toFun_congr (mem_domain_of_norm_le hp le_rfl norm_cubeIndicator_le) hp hs hs hY
    (fun _ _ ↦ rfl) (fun _ _ h ↦ cubeIndicator_of_mem (Finset.mem_coe.2 h)) μ x hx)

/-- **The local bound of the field** ([WL] `sec:localisation-expansion`(c), the first bound of
`eq:localised-h-bound`: `|𝐇_Y(s, B')| ≤ C_𝐇|B'|_Y`, with the supremum `|B'|_Y` of `B'` over the
bonds of `Y`, as used in `lem:tensor-size`): on the polydisc, for parameters vanishing outside `𝔖`
and a component `Y` of `𝔖`, at the bonds of `𝐇` whose cube `Δ` lies in `Y`,
`‖𝐇(s, B')‖ ≤ C_𝐇‖B'_Y‖`, with the restriction `B'_Y` of `B'` to the bonds of `B'` whose cube `Δ'`
lies in `Y` (`cubeIndicator`), whose norm is `|B'|_Y`.  It is the global bound
`LocalisationField.norm_le` at the restriction, at which the field on `Y` is the same
(`toFun_cubeIndicator`). -/
theorem norm_toFun_le_norm_cubeIndicator (hH : H.IsLocal Γ Δ Δ') (hp : (s, B') ∈ H.domain)
    (hs : ∀ i ∉ S, s i = 0) {Y : Finset ι} (hY : Y ∈ (Γ.componentsIn S).parts) {μ : Fin 4}
    {x : Site n} (hx : Δ μ x ∈ Y) :
    ‖H s B' μ x‖ ≤ H.normConst * ‖cubeIndicator Δ' (Y : Set ι) B'‖ := by
  rw [← hH.toFun_cubeIndicator hp hs hY hx]
  have hBY := H.mem_domain.1 <|
    mem_domain_of_norm_le hp le_rfl (norm_cubeIndicator_le (Δ' := Δ') (Y := (Y : Set ι)))
  exact (norm_le_pi_norm (H s _ μ) x).trans <| (norm_le_pi_norm (H s _) μ).trans <|
    H.norm_le s _ hBY.1 hBY.2

/-- **The local bound of the field, by a bound of `B'` on `Y`** ([WL]
`sec:localisation-expansion`(c), the first bound of `eq:localised-h-bound`): on the polydisc, for
parameters vanishing outside `𝔖` and a component `Y` of `𝔖`, if `‖B'‖ ≤ r` at the bonds of `B'`
whose cube `Δ'` lies in `Y` then `‖𝐇(s, B')‖ ≤ C_𝐇 r` at the bonds of `𝐇` whose cube `Δ` lies in
`Y` (`norm_toFun_le_norm_cubeIndicator` with `norm_cubeIndicator_le_of_forall`).

The number `r` bounds the supremum `|B'|_Y ≥ 0` of the source, and is taken nonnegative: when `B'`
lives on another lattice than `𝐇`, the component `Y` may contain no bond of `B'`, and the field
then vanishes on `Y`.  When the two lattices and their cubes are the same (`Δ' = Δ`), `0 ≤ r`
follows from the bound of `B'` at the bond `(μ, x)` itself. -/
theorem norm_toFun_le_on (hH : H.IsLocal Γ Δ Δ') (hp : (s, B') ∈ H.domain) (hs : ∀ i ∉ S, s i = 0)
    {Y : Finset ι} (hY : Y ∈ (Γ.componentsIn S).parts) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr : ∀ μ x, Δ' μ x ∈ Y → ‖B' μ x‖ ≤ r) {μ : Fin 4} {x : Site n} (hx : Δ μ x ∈ Y) :
    ‖H s B' μ x‖ ≤ H.normConst * r :=
  (hH.norm_toFun_le_norm_cubeIndicator hp hs hY hx).trans <| mul_le_mul_of_nonneg_left
    (norm_cubeIndicator_le_of_forall hr₀ fun μ x h ↦ hr μ x (Finset.mem_coe.1 h))
    H.normConst_nonneg

/-- **The field at a bond depends on the parameters of the component of its cube only** ([WL]
`sec:localisation-expansion`(b), as used in the remark after `eq:parameter-expansion`): at a field
`‖B'‖ < ε`, the value of `𝐇(s, B')` at the positive bond `(μ, x)` is a function of the parameters
which reads, on the unit box of every set `𝔖`, the parameters of the component of `𝔖` containing
the cube `Δ μ x` only, and none if `Δ μ x ∉ 𝔖`. -/
theorem dependsOnTouching (hH : H.IsLocal Γ Δ Δ') (hB' : ‖B'‖ < H.fieldRadius) (μ : Fin 4)
    (x : Site n) : ParamExp.DependsOnTouching Γ {Δ μ x} fun s ↦ H s B' μ x := by
  intro S p hp
  have hpd : (p, B') ∈ H.domain := mk_mem_domain_of_mem_unitBox hp hB'
  have hps : ∀ i ∉ S, p i = 0 := hp.2
  by_cases hx : Δ μ x ∈ S
  · rw [SimpleGraph.touchingPart_eq_part_of_isClique (by simp) hx (mem_singleton_self _)]
    exact (hH.toFun_piecewise_part hpd hps ((Γ.componentsIn S).part_mem.2 hx)
      ((Γ.componentsIn S).mem_part hx)).symm
  · have hT : ∀ i ∉ S, (Γ.touchingPart S {Δ μ x}).piecewise p 0 i = 0 := fun i hi ↦
      piecewise_eq_of_notMem _ _ _ fun h ↦ hi (SimpleGraph.touchingPart_subset h)
    exact (hH.toFun_eq_zero hpd hps hx).trans
      (hH.toFun_eq_zero (piecewise_mem_domain _ hpd) hT hx).symm

/-- **The field at the positive bond carrying a bond of a grid depends on the parameters of the
components touching the cubes of the bond only** ([WL] `sec:localisation-expansion`(b)): for a
field local for the walls of a grid `g` with the cube of the initial site, at a field
`‖B'‖ < ε`, the value of `𝐇(s, B')` at the positive bond `b.posCoord` which carries the bond `b`
depends on the parameters of the components touching `g.bondCubes b`, the cubes of the two ends
of `b` (`ParamExp.DependsOnTouching.mono` of `dependsOnTouching`). -/
theorem dependsOnTouching_bondCubes {g : CubeGrid n} {H : LocalisationField G n m g.Idx}
    {Δ' : Fin 4 → Site m → g.Idx}
    (hH : H.IsLocal (wallGraph (ZMod g.num)) (fun _ x ↦ g.cubeOf x) Δ')
    (hB' : ‖B'‖ < H.fieldRadius) (b : Bond n) :
    ParamExp.DependsOnTouching (wallGraph (ZMod g.num)) (g.bondCubes b)
      fun s ↦ H s B' b.posCoord.1 b.posCoord.2 :=
  (hH.dependsOnTouching hB' b.posCoord.1 b.posCoord.2).mono
    (singleton_subset_iff.2 (g.cubeOf_posCoord_mem_bondCubes b))

end IsLocal

/-! ### The field of the step from order zero -/

/-- **The field of the step from order zero is local** ([WL] `sec:localisation-expansion`, "The
step from order zero": "(b) holds with `𝐇_Y(s, B')` the restriction of `𝐇(s, B')` to the bonds with
initial site in `Y`"): the field `s(Δ_{μ,x})B'(μ, x)` is local for every graph on the cubes, with
the cube `Δ_{μ,x}` of each positive bond, for the field `𝐇` and for the field `B'` on the same
lattice.  It vanishes outside `Y(𝔖)` and reads at `(μ, x)` the
parameter of `Δ_{μ,x}` and `B'(μ, x)` only. -/
theorem isLocal_ofCube (hG : G.LieInput) (Δ : Fin 4 → Site n → ι) {R ε : ℝ} (hR : 1 < R)
    (hε : 0 < ε) (Γ : SimpleGraph ι) : (ofCube hG Δ hR hε).IsLocal Γ Δ Δ where
  vanishesOutside _ _ _ _ hs μ x hx := by simp [hs _ hx]
  toFun_congr _ Y _ _ _ _ _ _ _ _ _ hss' hBB' μ x hx := by
    rw [ofCube_apply, ofCube_apply, hss' _ hx, hBB' μ x hx]

end LocalisationField

end CoreLean.WilsonLoop
