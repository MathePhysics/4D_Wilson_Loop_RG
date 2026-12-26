module

public import CoreLean.WilsonLoop.Core.LocalisationExpansion

/-!
# The localisation of a function of the parameters about a centre

The Balaban Core localises a function of the fluctuation field with parameters about a set of
cubes, its centre `Y_c` (the paragraph before `eq:parameter-localisation`, after
`prop:parameter-field`).  The parameters `s(Δ)` are those of the cubes `Δ` outside the centre, and
for `s` supported in a set `σ` of them the field lives on `Y(σ) = Y_c ∪ σ`; by the locality
`prop:parameter-field`(iv) its restriction to the centre depends only on the parameters of the
components of `Y(σ)` which meet the centre, whose union is `Y₀(σ)`.  The expansion of
`lem:parameter-expansion` then reduces to a sum over the unions `Y₀ ⊃ Y_c` of cubes every
component of which contains a cube of `Y_c`, with the term of the cubes of `Y₀ \ Y_c`
(`eq:parameter-localisation`).

This file states the locality about a centre `D` for a function of parameters indexed by the
vertices of any graph `Γ` (the cubes of a grid with the graph of their walls) and proves the
expansion.  It is the counterpart, with a centre, of `ParamExp.DependsOnTouching`, whose expansion
(`[WL]`, `eq:parameter-expansion`) is taken over all the parameters.

## Main definitions

* `ParamExp.IsLocalAbout Γ D g`: `g` does not read the parameters of `D`, and on the unit box of
  a set `σ` disjoint from `D` it reads only the parameters of the components of `D ∪ σ` which meet
  `D`.

## Main statements

* `ParamExp.IsLocalAbout.comp`, `ParamExp.IsLocalAbout.comp_left`: a function of finitely many
  functions local about `D` is local about `D`.
* `ParamExp.IsLocalAbout.coeff_eq_zero`: the coefficient of a set `σ` outside `D` vanishes unless
  every component of `D ∪ σ` meets `D`.
* `ParamExp.IsLocalAbout.apply_one_eq_sum_coeff`: `g(1) = Σ_{Y₀} g_{Y₀ \ D}`, the sum over the
  sets `Y₀ ⊇ D` every component of which meets `D`.
* `ParamExp.IsLocalAbout.parameter_localisation`: the same with the bound
  `|g_{Y₀ \ D}| ≤ F e^{-(κ₁ - 1)#(Y₀ \ D)}` of a function bounded by `F` on the polydisc of radius
  `e^{κ₁}`: Core `eq:parameter-localisation`.  For a connected centre the sets `Y₀` are connected
  (`SimpleGraph.ComponentsMeet.connected_induce`).
* `ParamExp.DependsOnTouching.isLocalAbout_piecewise_one`: a function local in the sense of `[WL]`
  (`ParamExp.DependsOnTouching`) is local about its centre once the parameters of the centre are
  set to `1`.

## Implementation notes

* The parameters are indexed by all the vertices, and `g` is blind to those of the centre
  (`DependsOn g (↑D)ᶜ`), in place of the Core's parameters `s ∈ ℂ^{σ₀}` of the cubes outside
  `Y_c`: the two are equivalent, and this keeps one index type for all centres.
* As for `ParamExp.DependsOnTouching`, the locality is asked on the real unit box of `σ` only, the
  points at which the coefficient `ParamExp.coeff σ g 0` reads `g`.
* Upstream's `CoreLean.WalkFamilies.parameter_localisation` (`ParamLocalisationD.lean`) is the
  instance of `eq:parameter-localisation` for the fields of the walk sequences, with the parameters
  `ℂ^{σ₀}` of the cubes outside the centre and the hypotheses of that setting; the statement here
  is the general form, for any function local about a centre of any graph, from which the
  instances follow.
* The terms are holomorphic in a further variable on which `g` depends holomorphically
  (`ParamExp.differentiableOn_coeff`), and they read `g` on the box of `Y₀ \ D` only
  (`ParamExp.coeff_congr_of_eqOn`): with the locality `prop:parameter-field`(iv) of the field this
  gives the Core's "`f_{Y₀}` depends on `𝔟` and on the pair in `Y₀` only".

## References

* Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:parameter-expansion`,
  `prop:parameter-field`(iv), `eq:parameter-localisation`, and its use in `lem:remainder-local`.
-/

@[expose] public section

open Function Finset Metric

noncomputable section

namespace CoreLean.ParamExp

variable {ι : Type*} [DecidableEq ι] {Γ : SimpleGraph ι} {D σ : Finset ι}

variable (Γ) in
/-- **A function of the parameters which is local about a centre `D`** (Balaban Core, the
paragraph before `eq:parameter-localisation`, from the locality `prop:parameter-field`(iv)): `g`
does not read the parameters of the cubes of the centre `D = Y_c`, and at every point `p` of the
unit box of a set `σ` of cubes outside `D` (real parameters in `[0, 1]` which vanish outside `σ`),
`g` reads only the parameters of the components of `Y(σ) = D ∪ σ` which meet `D`: `g(p) = g(p_T)`
with `p_T` the point which is `p` on the union `T = Y₀(σ)` of these components and `0` elsewhere.

The source's parameters are those of the cubes outside the centre; here they are indexed by all
cubes and `g` ignores those of `D`, which is equivalent.  As for `ParamExp.DependsOnTouching`, the
locality is asked at the real points of the box only.  A function `h` local in that sense gives one
local about `D` with the parameters of `D` frozen at `1`
(`ParamExp.DependsOnTouching.isLocalAbout_piecewise_one`). -/
structure IsLocalAbout {F : Type*} (D : Finset ι) (g : (ι → ℂ) → F) : Prop where
  /-- `g` does not read the parameters of the centre. -/
  dependsOn_compl : DependsOn g (↑D)ᶜ
  /-- On the box of a set `σ` outside the centre, `g` reads only the parameters of the components
  of `D ∪ σ` which meet the centre. -/
  apply_eq_piecewise : ∀ σ : Finset ι, Disjoint σ D → ∀ p ∈ unitBox σ 0,
    g p = g ((Γ.touchingPart (D ∪ σ) D).piecewise p 0)

namespace IsLocalAbout

variable {F : Type*} {g : (ι → ℂ) → F}

/-- A constant is local about every centre. -/
theorem const (D : Finset ι) (c : F) : IsLocalAbout Γ D fun _ ↦ c :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

/-- **A function of finitely many functions local about `D` is local about `D`**: the action of a
field on a cube, a function of the restrictions of the field to the cube. -/
theorem comp {K : Type*} {G : K → Type*} {g : ∀ k, (ι → ℂ) → G k}
    (hg : ∀ k, IsLocalAbout Γ D (g k)) (Φ : (∀ k, G k) → F) :
    IsLocalAbout Γ D fun p ↦ Φ fun k ↦ g k p :=
  ⟨fun _ _ h ↦ congrArg Φ (funext fun k ↦ (hg k).dependsOn_compl h),
    fun σ hσ p hp ↦ congrArg Φ (funext fun k ↦ (hg k).apply_eq_piecewise σ hσ p hp)⟩

/-- **A function of a function local about `D` is local about `D`.** -/
theorem comp_left (hg : IsLocalAbout Γ D g) {F' : Type*} (f : F → F') :
    IsLocalAbout Γ D fun p ↦ f (g p) :=
  ⟨fun _ _ h ↦ congrArg f (hg.dependsOn_compl h),
    fun σ hσ p hp ↦ congrArg f (hg.apply_eq_piecewise σ hσ p hp)⟩

end IsLocalAbout

/-- **A function local in the sense of `[WL]` is local about its centre once the parameters of the
centre are set to `1`**: if `h` reads only the parameters of the components touching `D`
(`ParamExp.DependsOnTouching`, `[WL]` `sec:localisation-expansion`), then `p ↦ h(p)` with the
parameters of `D` frozen at `1` is local about `D` (`ParamExp.IsLocalAbout`, Balaban Core before
`eq:parameter-localisation`).  This is how the two localisations meet: the Core's centre `Y_c` has
its parameters fixed at `1` from the start. -/
theorem DependsOnTouching.isLocalAbout_piecewise_one {F : Type*} {h : (ι → ℂ) → F}
    (hh : DependsOnTouching Γ D h) : IsLocalAbout Γ D fun p ↦ h (D.piecewise 1 p) := by
  refine ⟨fun p q hpq ↦ congrArg h <| funext fun i ↦ ?_, fun σ hσ p hp ↦ ?_⟩
  · by_cases hi : i ∈ D
    · simp [hi]
    · simp [hi, hpq i (by simpa using hi)]
  have hq : D.piecewise (1 : ι → ℂ) p ∈ unitBox (D ∪ σ) 0 := by
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · by_cases hiD : i ∈ D
      · exact ⟨1, by simp, by simp [hiD]⟩
      · simpa [hiD] using hp.1 i ((mem_union.1 hi).resolve_left hiD)
    · simp only [mem_union, not_or] at hi
      simp [hi.1, hp.2 i hi.2]
  rw [hh _ _ hq]
  refine congrArg h <| funext fun i ↦ ?_
  by_cases hiD : i ∈ D
  · simp [hiD, SimpleGraph.mem_touchingPart_of_mem (mem_union_left _ hiD) hiD]
  · by_cases hiT : i ∈ Γ.touchingPart (D ∪ σ) D <;> simp [hiD, hiT]

namespace IsLocalAbout

variable {F : Type*} {g : (ι → ℂ) → F}
variable [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **The coefficient of a set which meets the centre vanishes**: `g` does not read the
parameters of the centre (`lem:parameter-expansion`, the last statement). -/
theorem coeff_eq_zero_of_not_disjoint (hg : IsLocalAbout Γ D g)
    (hga : AnalyticOnNhd ℂ g (unitBox σ 0)) (h : ¬Disjoint σ D) : coeff σ g 0 = 0 := by
  obtain ⟨Δ, hΔσ, hΔD⟩ := not_disjoint_iff.1 h
  exact coeff_eq_zero_of_dependsOn hΔσ hga
    (hg.dependsOn_compl.mono (Set.compl_subset_compl.2 (by simpa using hΔD)))

/-- **The coefficient of a set `σ` outside the centre vanishes unless every component of
`D ∪ σ` meets the centre** (Balaban Core, before `eq:parameter-localisation`: "the terms of
`eq:parameter-expansion` vanish unless `Y(σ) = Y₀(σ)`"): a component which misses `D` consists of
cubes of `σ` whose parameters `g` does not read. -/
theorem coeff_eq_zero (hg : IsLocalAbout Γ D g) (hσ : Disjoint σ D)
    (hga : AnalyticOnNhd ℂ g (unitBox σ 0)) (h : ¬Γ.ComponentsMeet (D ∪ σ) D) :
    coeff σ g 0 = 0 := by
  obtain ⟨C, hC, hCD⟩ := SimpleGraph.exists_disjoint_of_not_componentsMeet h
  obtain ⟨Δ, hΔ⟩ := (Γ.componentsIn (D ∪ σ)).nonempty_of_mem_parts hC
  have hΔσ : Δ ∈ σ := (mem_union.1 ((Γ.componentsIn (D ∪ σ)).le hC hΔ)).resolve_left
    (disjoint_left.1 hCD hΔ)
  exact coeff_eq_zero_of_eq_piecewise hΔσ
    (disjoint_left.1 (SimpleGraph.disjoint_touchingPart hC hCD) hΔ) hga
    (hg.apply_eq_piecewise σ hσ)

/-- **The expansion in parameters localised about a centre** (Balaban Core,
`eq:parameter-localisation`): for `g` local about `D` and analytic on the open polydisc of a radius
`r > 1`, `g(1) = Σ_{Y₀} g_{Y₀ \ D}`, the sum over the sets `Y₀ ⊇ D` every component of which meets
`D`, `g_{Y₀ \ D}` being the coefficient of `lem:parameter-expansion` of the cubes of `Y₀ \ D` at
the base point `0`. -/
theorem apply_one_eq_sum_coeff (hg : IsLocalAbout Γ D g) {r : ℝ} (hr : 1 < r)
    (hga : AnalyticOnNhd ℂ g (ball 0 r)) :
    g 1 = ∑ Y with D ⊆ Y ∧ Γ.ComponentsMeet Y D, coeff (Y \ D) g 0 := by
  have h0 : (0 : ι → ℂ) ∈ ball (0 : ι → ℂ) r := mem_ball_self (by linarith)
  rw [show g 1 = g (Dᶜ.piecewise 1 0) from hg.dependsOn_compl fun i hi ↦ by simp_all,
    apply_compl_piecewise_eq_sum_coeff_sdiff D hr hga, ← filter_filter]
  exact (sum_filter_of_ne fun Y hY hne ↦ by_contra fun h ↦ hne <|
    hg.coeff_eq_zero sdiff_disjoint (hga.mono (unitBox_subset_ball hr h0))
      (by rwa [union_sdiff_of_subset (mem_filter.1 hY).2])).symm

/-- **The localisation of a function of the parameters about a centre**, Balaban Core
`eq:parameter-localisation` as the Core states it: for `κ₁ ≥ 1` and `g` local about `D`, analytic
and bounded by `F` on the open polydisc `|s(Δ)| < e^{κ₁}`, `g(1) = Σ_{Y₀} g_{Y₀ \ D}`, the sum
over the sets `Y₀ ⊇ D` every component of which meets `D`, and
`|g_{Y₀ \ D}| ≤ F e^{-(κ₁ - 1)#(Y₀ \ D)}`.  For a connected centre the sets `Y₀` are connected
(`SimpleGraph.ComponentsMeet.connected_induce`). -/
theorem parameter_localisation (hg : IsLocalAbout Γ D g) {κ₁ : ℝ} (hκ : 1 ≤ κ₁)
    (hga : AnalyticOnNhd ℂ g (ball 0 (Real.exp κ₁))) {F : ℝ}
    (hF : ∀ p ∈ ball (0 : ι → ℂ) (Real.exp κ₁), ‖g p‖ ≤ F) :
    g 1 = ∑ Y with D ⊆ Y ∧ Γ.ComponentsMeet Y D, coeff (Y \ D) g 0 ∧
      ∀ Y : Finset ι, ‖coeff (Y \ D) g 0‖ ≤ F * Real.exp (-(κ₁ - 1) * (Y \ D).card) :=
  ⟨hg.apply_one_eq_sum_coeff (Real.one_lt_exp_iff.2 (by linarith)) hga,
    fun Y ↦ norm_coeff_le_of_ball _ hκ hga hF (mem_ball_self (Real.exp_pos κ₁))⟩

end IsLocalAbout

end CoreLean.ParamExp
