module

public import CoreLean.WilsonLoop.Core.FamilyWordExpansion
public import CoreLean.WilsonLoop.Core.LocalisationLocality

/-!
# The expansion of the words at the configurations moved by a local field

[WL] `sec:localisation-expansion` evaluates the words of the step `k` at the configurations
`e^{iη𝐇(s, B')}U_{k+1}`, the background `U_{k+1}` moved by the field `𝐇(s, B')` of the localisation
parameters `s` (`CoreLean.WilsonLoop.LocalisationField`), and expands the word `Φ_𝔅(s)` of a family
`𝔅` in the parameters (`eq:parameter-expansion`, `lem:word-expansion`).  The abstract expansion
(`IsArcFamily.word_one_eq_sum`) asks of the transports along the bonds of the loops that they be
local and analytic functions of the parameters.  This file derives both from the properties of the
field, for every field with the locality (b) of [WL] (`LocalisationField.IsLocal`) and at every
step: the transport along a bond at `e^{iη𝐇(s, B')}U` reads the field at the positive bond carrying
it only (`UnitaryRep.bondTransportC_congr`), which by (b) reads the parameters of the component
containing the cube of that bond only (`LocalisationField.IsLocal.dependsOnTouching`), and it is
analytic where the field is ([WL] (c), `LocalisationField.analyticAt_left`).

So the expansion holds at every step, over [WL]'s range: the active components are those which
*contain* a fine bond of a loop (the cube of the initial site of the positive bond carrying it) or
touch a member (`IsArcFamily.word_moveTransport_one_eq_sum` with `bc b` that cube).  The term of
`𝔜 = ∅` is the word at `U`.  The tensors `Y_G` of the groups read the field `B'` on the components
of their group only (`IsArcFamily.groupTensor_moveTransport_congr_right`), the locality of `Y_G` in
the fluctuation field which `lem:word-expansion` asserts.

## Main definitions

* `CoreLean.WilsonLoop.LocalisationField.moveTransport`: the transports `π_c(e^{iη𝐇(s, B')}U(b))`
  along the bonds `b`, for a family of continuous unitary representations `π_c`.

## Main statements

* `CoreLean.WilsonLoop.UnitaryRep.dependsOnTouching_bondTransportC`: the transports along a bond at
  local moves are local.
* `CoreLean.WilsonLoop.LocalisationField.IsLocal.dependsOnTouching_moveTransport`: at a local field
  the transport along a bond reads the parameters of the component containing the cube of the bond
  only; `CoreLean.WilsonLoop.LocalisationField.analyticOnNhd_moveTransport`: it is analytic on the
  polydisc of the parameters.
* `CoreLean.WilsonLoop.LocalisationField.IsLocal.moveTransport_congr_right`: at parameters
  vanishing outside `𝔖`, the transports read `B'` on the bonds of `Y(𝔖)` only.
* `CoreLean.WilsonLoop.IsArcFamily.word_moveTransport_one_eq_sum`: [WL] `lem:word-expansion`,
  `eq:word-expansion`, at a local field.
* `CoreLean.WilsonLoop.IsArcFamily.prod_ntrL_move_hol_eq_sum`: for the empty family, the product
  of the leading words at the moved gauge field `e^{iη𝐇(1, B')}U`
  (`CoreLean.WilsonLoop.LocalisationField.moveTransport_eq_move`); at a gauge field of which the
  moved field is a gauge transform, for every family with covariant insertions, in
  `Core/StepWordExpansion.lean`.
* `CoreLean.WilsonLoop.IsArcFamily.expansionTerm_moveTransport_empty`,
  `CoreLean.WilsonLoop.IsArcFamily.expansionTerm_moveTransport_empty_eq_prod`: its term of
  `𝔜 = ∅` is the word of the family at `U`, for the empty family the product of the leading words;
  `CoreLean.WilsonLoop.IsArcFamily.paramExp_expansionTerm_moveTransport_empty`,
  `CoreLean.WilsonLoop.IsArcFamily.paramExp_expansionTerm_moveTransport_empty_eq_prod`: the same
  for any graph of the components and any sets of the factors.
* `CoreLean.WilsonLoop.IsArcFamily.groupTensor_moveTransport_congr_right`: the tensor `Y_G` of a
  group reads `B'` on the bonds of the components of `G` only.

## Implementation notes

* **The field.**  Everything is stated for any `LocalisationField` with the locality
  `LocalisationField.IsLocal`, on any grid with the graph of its walls and any assignments `Δ`, `Δ'`
  of a cube to each positive bond of the fine lattice and of the lattice of `B'`: at the step `k`
  the field `B'` lives on the bonds of the lattice `T^{(k)}`, and the loops, the background `U` and
  the field `𝐇` on the fine lattice.  The field of the step from order zero is the instance
  `LocalisationField.ofCube` (`Core/WordExpansionOrderZero.lean`).  For `k ≥ 1` the field is the
  field of Core `lem:step-field` with the operators with parameters, whose existence with (a)–(c)
  is cited (`exists_stepLocalisationField`, `Core/LocalisationNumbers.lean`).
* **The range.**  The cubes `bc b` of the transport along `b` are any sets containing the cube
  `Δ_b` of the positive bond carrying `b`: for `bc b = {Δ_b}` the range of the sum is [WL]'s, the
  components containing a fine bond of a loop or touching a member, and the groups' tensors hold
  the transports along the bonds of their group only; for `bc = CubeGrid.bondCubes` (with `Δ` the
  cube of the initial site) the range is the larger one of the components meeting a cube of a bond.
* **The identification with the configuration of integration.**  The left side is the word at
  `e^{iη𝐇(1, B')}U`.  That this is the word at the configuration of integration is [WL] (a) and
  the gauge invariance of the word, with Core `thm:background-field`(iii) for `k ≥ 1`
  (`IsArcFamily.word_eq_sum_of_move_eq_smul`, `Core/StepWordExpansion.lean`, the identification
  being a hypothesis); at the step from order zero it is `UnitaryRep.transportC_singleton`.
* **The insertions** are given here as functions `Y(s)` of the parameters, local and analytic, as
  in `IsArcFamily.word_one_eq_sum`; their evaluation at the moved pairs of the step
  (`def:dressed-loop`(iii)) is `Core/StepWordExpansion.lean`.  Accordingly the locality of `Y_G`
  in `B'` is stated for the transports, with the insertions fixed.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), Section `sec:localisation-expansion`: the properties
  (a)–(c) of the parameters, "The domain of the factors", "The expansion of a word",
  `eq:parameter-expansion` and the remark after it, "Arcs and groups", `lem:word-expansion`,
  `eq:word-expansion`.
-/

@[expose] public section

open Finset Metric PiTensorProduct SimpleGraph ContinuousMultilinearMap.PartitionSplitting

open scoped TensorProduct Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

variable {N n : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The transports along a bond at local moves -/

namespace UnitaryRep

variable {d : ℕ} (π : UnitaryRep G d) (hG : G.LieInput) {ι : Type*} [DecidableEq ι]
  (Γ : SimpleGraph ι)

/-- **The transport along a bond at local moves is local** ([WL] `sec:localisation-expansion`,
the remark after `eq:parameter-expansion`: a transport "has its value at `U_{k+1}` unless the
interior of a component meets" its bond): if each of the moves `Bʲ(s)`, at the positive bond which
carries `t`, depends only on the parameters of the components touching `D`, so does the transport
along `t` at `e^{iB¹(s)}⋯e^{iBᵐ(s)}V`. -/
theorem dependsOnTouching_bondTransportC (V : GField G n)
    {Bs : List ((ι → ℂ) → Fin 4 → Site n → Mat)} (t : Bond n) {D : Finset ι}
    (hBs : ∀ B ∈ Bs, ParamExp.DependsOnTouching Γ D fun s ↦ B s t.posCoord.1 t.posCoord.2) :
    ParamExp.DependsOnTouching Γ D fun s ↦ π.bondTransportC hG V (Bs.map (· s)) t :=
  fun S p hp ↦ π.bondTransportC_congr hG V t <| by
    simp only [List.map_map]
    exact List.map_congr_left fun B hB ↦ hBs B hB S p hp

end UnitaryRep

/-! ### The transports at the moved configurations -/

namespace LocalisationField

variable [NeZero n] {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι] (H : LocalisationField G n m ι)
  (hG : G.LieInput) (η : ℂ) (U : GField G n) (B' : Fin 4 → Site m → Matrix (Fin N) (Fin N) ℂ)
  {κ : Type*} {d : κ → ℕ} (π : ∀ c, UnitaryRep G (d c))

/-- **The transports at the moved configurations** ([WL] `sec:localisation-expansion`, "The domain
of the factors" and "The expansion of a word": the words are evaluated at the configurations
`e^{iη𝐇(s, B')}U_{k+1}`): on the loop `c`, with the representation `π_c`, the transport
`π_c((e^{iη𝐇(s, B')}U)(b))` along the bond `b` (`UnitaryRep.bondTransportC` at the single move
`η𝐇(s, B')`). -/
noncomputable def moveTransport (s : ι → ℂ) (c : κ) (b : Bond n) :
    Matrix (Fin (d c)) (Fin (d c)) ℂ :=
  (π c).bondTransportC hG U [η • H s B'] b

variable {B'}

/-- **At the parameters `0` the transports are those of `U`** ([WL] (a): `𝐇(0, B') = 0`, so that
`Φ_𝔅(0)` is the word at `U_{k+1}`). -/
theorem moveTransport_zero_left (hB' : ‖B'‖ < H.fieldRadius) (c : κ) (b : Bond n) :
    H.moveTransport hG η U B' π 0 c b = (π c (U.val b) : Matrix (Fin (d c)) (Fin (d c)) ℂ) := by
  have := (π c).transportC_nil_left hG U [b]
  simp only [UnitaryRep.transportC_cons, UnitaryRep.transportC_nil, mul_one,
    GField.hol_eq_prod] at this
  rw [moveTransport, H.toFun_zero_left B' hB', smul_zero, UnitaryRep.bondTransportC_zero_cons]
  simpa using this

/-- **Where the move has values in `𝔤`, the transports are those of the moved gauge field** ([WL]
(a′): at `s = 1` the configuration `e^{iη𝐇(1, B')}U_{k+1}` is a gauge field): if `η𝐇(s, B')` has
values in `𝔤`, the transport along `b` is `π_c((e^{iη𝐇(s, B')}U)(b))`, the representation of the
gauge field `U` moved by `η𝐇(s, B')` (`UnitaryRep.transportC_singleton`). -/
theorem moveTransport_eq_move {s : ι → ℂ} (hmem : ∀ μ x, (η • H s B') μ x ∈ G.lie) (c : κ)
    (b : Bond n) :
    H.moveTransport hG η U B' π s c b =
      (π c ((U.move (η • H s B') hmem).val b) : Matrix (Fin (d c)) (Fin (d c)) ℂ) := by
  have := (π c).transportC_singleton hG U hmem [b]
  simp only [UnitaryRep.transportC_cons, UnitaryRep.transportC_nil, mul_one,
    GField.hol_eq_prod] at this
  rw [moveTransport]
  simpa using this

/-- **The transports are analytic in the parameters** on the polydisc `‖s‖ < R`, at every field
`‖B'‖ < ε` ([WL] (c) and "The domain of the factors": the transports are entire functions of the
configuration, `UnitaryRep.analyticAt_bondTransportC_comp`). -/
theorem analyticAt_moveTransport {s : ι → ℂ} (hs : ‖s‖ < H.paramRadius)
    (hB' : ‖B'‖ < H.fieldRadius) (c : κ) (b : Bond n) :
    AnalyticAt ℂ (fun s ↦ H.moveTransport hG η U B' π s c b) s := by
  have key := (π c).analyticAt_bondTransportC_comp hG U b
    (Bs := [fun s ↦ η • H s B']) (z := s) <| by
      rintro _ (_ | ⟨_, ⟨⟩⟩)
      exact (analyticAt_const (v := η)).smul (H.analyticAt_left hs hB')
  simp only [List.map_cons, List.map_nil] at key
  exact key

/-- The transports are analytic on the polydisc `‖s‖ < R` of the parameters, at every field
`‖B'‖ < ε`. -/
theorem analyticOnNhd_moveTransport (hB' : ‖B'‖ < H.fieldRadius) (c : κ) (b : Bond n) :
    AnalyticOnNhd ℂ (fun s ↦ H.moveTransport hG η U B' π s c b) (ball 0 H.paramRadius) :=
  fun _ hs ↦ H.analyticAt_moveTransport hG η U π (mem_ball_zero_iff.1 hs) hB' c b

variable {H} [DecidableEq ι] {Γ : SimpleGraph ι} {Δ : Fin 4 → Site n → ι}
  {Δ' : Fin 4 → Site m → ι}

/-- **At a local field the transport along a bond is local** ([WL] `sec:localisation-expansion`,
property (b) of the parameters and the remark after `eq:parameter-expansion`): at a field
`‖B'‖ < ε`, the transport along `b` at `e^{iη𝐇(s, B')}U` depends on the parameters of the
component containing the cube `Δ_b` of the positive bond carrying `b` only. -/
theorem IsLocal.dependsOnTouching_moveTransport (hH : H.IsLocal Γ Δ Δ')
    (hB' : ‖B'‖ < H.fieldRadius) (c : κ) (b : Bond n) :
    ParamExp.DependsOnTouching Γ {Δ b.posCoord.1 b.posCoord.2}
      fun s ↦ H.moveTransport hG η U B' π s c b :=
  (π c).dependsOnTouching_bondTransportC hG Γ U (Bs := [fun s ↦ η • H s B']) b <| by
    rintro _ (_ | ⟨_, ⟨⟩⟩)
    exact (hH.dependsOnTouching hB' _ _).comp_left (η • ·)

/-- **At a local field the transports read `B'` on `Y(𝔖)` only** ([WL]
`sec:localisation-expansion`(b)): on the polydisc, at parameters vanishing outside `𝔖`, two fields
`B₁`, `B₂` which agree at the bonds whose cube `Δ'` is in `𝔖` give the same transports
(`LocalisationField.IsLocal.toFun_congr_right`). -/
theorem IsLocal.moveTransport_congr_right (hH : H.IsLocal Γ Δ Δ') {s : ι → ℂ}
    {B₁ B₂ : Fin 4 → Site m → Mat} (hB₁ : (s, B₁) ∈ H.domain) (hB₂ : (s, B₂) ∈ H.domain)
    {S : Finset ι} (hs : ∀ i ∉ S, s i = 0) (hB : ∀ μ x, Δ' μ x ∈ S → B₁ μ x = B₂ μ x) :
    H.moveTransport hG η U B₁ π s = H.moveTransport hG η U B₂ π s := by
  unfold moveTransport
  rw [hH.toFun_congr_right hB₁ hB₂ hs hB]

/-- At a local field, on the unit box of a set `T` of cubes (the parameters in `[0, 1]` on `T` and
`0` elsewhere), the transports read `B'` at the bonds whose cube `Δ'` is in `T` only. -/
theorem IsLocal.eqOn_moveTransport (hH : H.IsLocal Γ Δ Δ') {B₁ B₂ : Fin 4 → Site m → Mat}
    (hB₁ : ‖B₁‖ < H.fieldRadius) (hB₂ : ‖B₂‖ < H.fieldRadius) {T : Finset ι}
    (hB : ∀ μ x, Δ' μ x ∈ T → B₁ μ x = B₂ μ x) :
    Set.EqOn (H.moveTransport hG η U B₁ π) (H.moveTransport hG η U B₂ π) (ParamExp.unitBox T 0) :=
  fun _ hp ↦ hH.moveTransport_congr_right hG η U π (mk_mem_domain_of_mem_unitBox hp hB₁)
    (mk_mem_domain_of_mem_unitBox hp hB₂) hp.2 hB

end LocalisationField

/-! ### The expansion of the word -/

section Expansion

open CyclicArc

variable [NeZero n] {m : ℕ} [NeZero m] (hG : G.LieInput) (g : CubeGrid n)
  {H : LocalisationField G n m g.Idx} (η : ℂ) (U : GField G n)
  {B' : Fin 4 → Site m → Matrix (Fin N) (Fin N) ℂ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {d : κ → ℕ} (π : ∀ c, UnitaryRep G (d c)) {γ : κ → List (Bond n)} {Q : Type*} [DecidableEq Q]
  {ints : Q → Finset (Σ c, CyclicArc (γ c).length)} {𝔅 : Finset Q}
  (bc : Bond n → Finset g.Idx) (dep : Q → Finset (Site n)) {Δ : Fin 4 → Site n → g.Idx}
  {Δ' : Fin 4 → Site m → g.Idx}

/-- **[WL] `lem:word-expansion` at a local field** ([WL] `sec:localisation-expansion`,
`eq:parameter-expansion`, `eq:word-expansion`): for a field `𝐇` with the locality (b) for the
walls of the grid `g`, the cubes `Δ` of the positive bonds of the fine lattice and `Δ'` of those of
the lattice of `B'`, and a field `‖B'‖ < ε`, the word
`Φ_𝔅(1)` of a family `𝔅` of arcs of the loops `γ_c` (any functionals `τ_c`) at the transports
`π_c(e^{iη𝐇(1, B')}U(b))` is `Σ_𝔜 w(𝔅, 𝔜)`, the sum over the finite sets `𝔜` of connected unions
of cubes of `g` which are pairwise separated, the empty set included, and active: each meets the
cubes `bc b` of a fine bond `b` of a loop or touches a member (`CubeGrid.mem_activeFamilies_iff`).
The sets `bc b` are any sets containing the cube `Δ_b` of the positive bond carrying `b`: for
`bc b = {Δ_b}` this is [WL]'s range, the components which contain a fine bond of a loop or touch
a member.  The term `w(𝔅, 𝔜)` is formed from the tensors `Y_G` of the groups of `𝔜`
(`IsArcFamily.expansionTerm`); its term of `𝔜 = ∅` is the word at `U`
(`IsArcFamily.expansionTerm_moveTransport_empty`).

The insertions `Y_W(s)` of the members are local for the cubes meeting their dependence sets and
analytic on a polydisc of a radius `r > 1`, as in `IsArcFamily.word_one_eq_sum`; the locality and
analyticity of the transports are proved (`IsLocal.dependsOnTouching_moveTransport`,
`LocalisationField.analyticOnNhd_moveTransport`). -/
theorem IsArcFamily.word_moveTransport_one_eq_sum
    [DecidablePred (wallGraph (ZMod g.num)).IsComponentFamily] (h : IsArcFamily ints 𝔅)
    (hH : H.IsLocal (wallGraph (ZMod g.num)) Δ Δ') (hB' : ‖B'‖ < H.fieldRadius)
    (hbc : ∀ b, Δ b.posCoord.1 b.posCoord.2 ∈ bc b)
    (τ : ∀ c, Matrix (Fin (d c)) (Fin (d c)) ℂ →L[ℂ] ℂ)
    {Y : (g.Idx → ℂ) → ∀ W : 𝔅, ⨂[ℂ] I : ints W, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ}
    (hY : ∀ W : 𝔅, ParamExp.DependsOnTouching (wallGraph (ZMod g.num)) (g.meeting (dep W))
      fun s ↦ Y s W)
    {r : ℝ} (hr : 1 < r) (hYa : ∀ W : 𝔅, AnalyticOnNhd ℂ (fun s ↦ Y s W) (ball 0 r)) :
    h.word τ (H.moveTransport hG η U B' π 1) (Y 1) =
      ∑ 𝔜 ∈ g.activeFamilies ints 𝔅 bc dep,
        h.expansionTerm g bc dep τ (H.moveTransport hG η U B' π) Y 𝔜 :=
  h.word_one_eq_sum g bc dep τ
    (fun _ _ ↦ (hH.dependsOnTouching_moveTransport hG η U π hB' _ _).mono
      (singleton_subset_iff.2 (hbc _))) hY (lt_min hr H.one_lt_paramRadius)
    (fun _ _ ↦ (H.analyticOnNhd_moveTransport hG η U π hB' _ _).mono
      (ball_subset_ball (min_le_right _ _)))
    (fun W ↦ (hYa W).mono (ball_subset_ball (min_le_left _ _)))

/-- **[WL] `lem:word-expansion` for the empty family at the moved gauge field** ([WL]
`sec:localisation-expansion`, `eq:word-expansion` with `𝔅 = ∅`): for a local field `𝐇`, a field
`‖B'‖ < ε` at which the move `η𝐇(1, B')` has values in `𝔤`, and loops `γ_c` with representations
`π_c`, the product `Π_c ntr π_c((e^{iη𝐇(1, B')}U)(γ_c))` of the leading words at the moved gauge
field is `Σ_𝔜 w(∅, 𝔜)`, the sum over the active families `𝔜` of components (the sets `bc b`
containing the cube `Δ_b` of the positive bond carrying `b`) of the terms formed with the transports
`π_c(e^{iη𝐇(s, B')}U(b))`.  The family has no members: the insertions are the empty function
and the dependence sets `∅`, neither of which enters.  This is
`IsArcFamily.word_moveTransport_one_eq_sum` with the word of the empty family
(`IsArcFamily.word_empty`) and the transports at `s = 1`
(`LocalisationField.moveTransport_eq_move`). -/
theorem IsArcFamily.prod_ntrL_move_hol_eq_sum
    [DecidablePred (wallGraph (ZMod g.num)).IsComponentFamily]
    (h : IsArcFamily ints (∅ : Finset Q)) (hH : H.IsLocal (wallGraph (ZMod g.num)) Δ Δ')
    (hB' : ‖B'‖ < H.fieldRadius) (hmem : ∀ μ x, (η • H 1 B') μ x ∈ G.lie)
    (hbc : ∀ b, Δ b.posCoord.1 b.posCoord.2 ∈ bc b) :
    ∏ c, ntrL (π c ((U.move (η • H 1 B') hmem).hol (γ c)) : Matrix (Fin (d c)) (Fin (d c)) ℂ) =
      ∑ 𝔜 ∈ g.activeFamilies ints ∅ bc (fun _ ↦ ∅),
        h.expansionTerm g bc (fun _ ↦ ∅) (fun _ ↦ ntrL) (H.moveTransport hG η U B' π)
          (fun _ W ↦ isEmptyElim W) 𝔜 := by
  rw [← h.word_moveTransport_one_eq_sum hG g η U π bc _ hH hB' hbc (fun _ ↦ ntrL)
      (fun W ↦ (notMem_empty _ W.2).elim) one_lt_two (fun W ↦ (notMem_empty _ W.2).elim),
    h.word_empty]
  simp only [UnitaryRep.coe_apply_hol]
  refine prod_congr rfl fun c _ ↦ congrArg (fun l ↦ ntrL (List.prod l)) ?_
  exact List.map_congr_left fun b _ ↦ (H.moveTransport_eq_move hG η U π hmem c b).symm

/-- **The term of `𝔜 = ∅` is the word at `U`**, for any graph `Γ` of the components and any sets
`D a` of the factors: over no component every transport has its value at `s = 0`, the transport
of `U` (`LocalisationField.moveTransport_zero_left`).  At the graph of the walls and the cubes of
the factors this is `IsArcFamily.expansionTerm_moveTransport_empty`. -/
theorem IsArcFamily.paramExp_expansionTerm_moveTransport_empty (h : IsArcFamily ints 𝔅)
    (hB' : ‖B'‖ < H.fieldRadius) (Γ : SimpleGraph g.Idx) (D : familyFactors ints 𝔅 → Finset g.Idx)
    (τ : ∀ c, Matrix (Fin (d c)) (Fin (d c)) ℂ →L[ℂ] ℂ)
    (Y : (g.Idx → ℂ) → ∀ W : 𝔅, ⨂[ℂ] I : ints W, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) :
    ParamExp.expansionTerm Γ (ofPiTensorProduct (familyLoopsWord τ 1 (familyFactorPlaces ints 𝔅)
        (familyFactors ints 𝔅))) D
      (fun a s ↦ h.factorTensor (H.moveTransport hG η U B' π s) (Y s) a) ∅ =
      h.word τ (fun c b ↦ (π c (U.val b) : Matrix (Fin (d c)) (Fin (d c)) ℂ)) (Y 0) := by
  rw [h.paramExp_expansionTerm_empty g Γ D]
  exact congrArg (h.word τ · (Y 0))
    (funext fun c ↦ funext (H.moveTransport_zero_left hG η U π hB' c))

/-- **The term of `𝔜 = ∅` is the word of the family at `U`** ([WL] `lem:word-expansion`: "the
term `𝔜 = ∅` is the word of `𝔅` at `U_{k+1}`"). -/
theorem IsArcFamily.expansionTerm_moveTransport_empty (h : IsArcFamily ints 𝔅)
    (hB' : ‖B'‖ < H.fieldRadius) (τ : ∀ c, Matrix (Fin (d c)) (Fin (d c)) ℂ →L[ℂ] ℂ)
    (Y : (g.Idx → ℂ) → ∀ W : 𝔅, ⨂[ℂ] I : ints W, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) :
    h.expansionTerm g bc dep τ (H.moveTransport hG η U B' π) Y ∅ =
      h.word τ (fun c b ↦ (π c (U.val b) : Matrix (Fin (d c)) (Fin (d c)) ℂ)) (Y 0) :=
  h.paramExp_expansionTerm_moveTransport_empty hG g η U π hB' _ _ τ Y

/-- **For the empty family the term of `𝔜 = ∅` is the product of the leading words at `U`**,
for any graph `Γ` of the components and any sets `D a` of the factors:
`Π_c τ_c(π_c(U(γ_c)))` ([WL] `lem:word-expansion`).  At the graph of the walls and the cubes of
the factors this is `IsArcFamily.expansionTerm_moveTransport_empty_eq_prod`. -/
theorem IsArcFamily.paramExp_expansionTerm_moveTransport_empty_eq_prod
    (h : IsArcFamily ints (∅ : Finset Q)) (hB' : ‖B'‖ < H.fieldRadius) (Γ : SimpleGraph g.Idx)
    (D : familyFactors ints ∅ → Finset g.Idx) (τ : ∀ c, Matrix (Fin (d c)) (Fin (d c)) ℂ →L[ℂ] ℂ)
    (Y : (g.Idx → ℂ) → ∀ W : (∅ : Finset Q), ⨂[ℂ] I : ints W,
      Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) :
    ParamExp.expansionTerm Γ (ofPiTensorProduct (familyLoopsWord τ 1 (familyFactorPlaces ints ∅)
        (familyFactors ints ∅))) D
      (fun a s ↦ h.factorTensor (H.moveTransport hG η U B' π s) (Y s) a) ∅ =
      ∏ c, τ c (π c (U.hol (γ c)) : Matrix (Fin (d c)) (Fin (d c)) ℂ) := by
  rw [h.paramExp_expansionTerm_empty_eq_prod g Γ D]
  simp only [UnitaryRep.coe_apply_hol]
  refine prod_congr rfl fun c _ ↦ congrArg (fun l ↦ τ c (List.prod l)) ?_
  exact List.map_congr_left fun b _ ↦ H.moveTransport_zero_left hG η U π hB' c b

/-- **For the empty family the term of `𝔜 = ∅` is the product of the leading words at `U`**
([WL] `lem:word-expansion`: "for `𝔅 = ∅` it is the product of the leading words of the step
`k + 1`"): `w(∅, ∅) = Π_c τ_c(π_c(U(γ_c)))`. -/
theorem IsArcFamily.expansionTerm_moveTransport_empty_eq_prod
    (h : IsArcFamily ints (∅ : Finset Q)) (hB' : ‖B'‖ < H.fieldRadius)
    (τ : ∀ c, Matrix (Fin (d c)) (Fin (d c)) ℂ →L[ℂ] ℂ)
    (Y : (g.Idx → ℂ) → ∀ W : (∅ : Finset Q), ⨂[ℂ] I : ints W,
      Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) :
    h.expansionTerm g bc dep τ (H.moveTransport hG η U B' π) Y ∅ =
      ∏ c, τ c (π c (U.hol (γ c)) : Matrix (Fin (d c)) (Fin (d c)) ℂ) :=
  h.paramExp_expansionTerm_moveTransport_empty_eq_prod hG g η U π hB' _ _ τ Y

/-- **The tensors `Y_G` read the fluctuation field on the components of their group only** ([WL]
`lem:word-expansion`: "each `Y_G` depends on the fluctuation field and on the parameters only on
the components of `G`"): at a local field, for two fields `‖B₁‖, ‖B₂‖ < ε` which agree at the
bonds whose cube `Δ'` lies in the union `T` of the components of `S` touched by a group `P` of
factors (`ParamExp.factorGroups`), the tensors `Y_P` (`IsArcFamily.groupTensor`) formed with the
transports at `e^{iη𝐇(s, B₁)}U` and at `e^{iη𝐇(s, B₂)}U` are the same
(`ParamExp.groupTensor_congr`).  The insertions `Y_W(s)` are the same functions of the parameters
on both sides, analytic on a polydisc of a radius `r > 1`. -/
theorem IsArcFamily.groupTensor_moveTransport_congr_right (h : IsArcFamily ints 𝔅)
    (hH : H.IsLocal (wallGraph (ZMod g.num)) Δ Δ') {B₁ B₂ : Fin 4 → Site m → Mat}
    (hB₁ : ‖B₁‖ < H.fieldRadius) (hB₂ : ‖B₂‖ < H.fieldRadius)
    (τ : ∀ c, Matrix (Fin (d c)) (Fin (d c)) ℂ →L[ℂ] ℂ)
    {Y : (g.Idx → ℂ) → ∀ W : 𝔅, ⨂[ℂ] I : ints W, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ}
    {r : ℝ} (hr : 1 < r) (hYa : ∀ W : 𝔅, AnalyticOnNhd ℂ (fun s ↦ Y s W) (ball 0 r))
    {S : Finset g.Idx} (P : (ParamExp.factorGroups (wallGraph (ZMod g.num)) S
      fun a : familyFactors ints 𝔅 ↦ g.familyFactorCubes γ bc dep a).parts)
    (hB : ∀ μ x, Δ' μ x ∈ (wallGraph (ZMod g.num)).touchingPart S
      (P.1.biUnion fun a ↦ g.familyFactorCubes γ bc dep a) → B₁ μ x = B₂ μ x) :
    h.groupTensor g bc dep τ (H.moveTransport hG η U B₁ π) Y S P =
      h.groupTensor g bc dep τ (H.moveTransport hG η U B₂ π) Y S P := by
  have hbox {T : Finset g.Idx} : ParamExp.unitBox T 0 ⊆ ball 0 (min r H.paramRadius) :=
    ParamExp.unitBox_subset_ball (lt_min hr H.one_lt_paramRadius)
      (mem_ball_self (zero_lt_one.trans (lt_min hr H.one_lt_paramRadius)))
  have ha {B : Fin 4 → Site m → Mat} (hB : ‖B‖ < H.fieldRadius) (a : familyFactors ints 𝔅) :
      AnalyticOnNhd ℂ (fun s ↦ h.factorTensor (H.moveTransport hG η U B π s) (Y s) a)
        (ball 0 (min r H.paramRadius)) :=
    h.analyticOnNhd_factorTensor g
      (fun _ _ ↦ (H.analyticOnNhd_moveTransport hG η U π hB _ _).mono
        (ball_subset_ball (min_le_right _ _)))
      (fun W ↦ (hYa W).mono (ball_subset_ball (min_le_left _ _))) a
  refine ParamExp.groupTensor_congr _ _ (fun a _ ↦ (ha hB₁ a).mono hbox)
    (fun a _ ↦ (ha hB₂ a).mono hbox) fun a _ s hs ↦ ?_
  simp only [hH.eqOn_moveTransport hG η U π hB₁ hB₂ hB hs]

end Expansion

end CoreLean.WilsonLoop
