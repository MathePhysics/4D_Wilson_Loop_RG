module

public import CoreLean.WilsonLoop.Core.WordExpansionStep

@[expose] public section

/-!
# The expansion of the word in the localisation parameters at the step from order zero

[WL] `sec:localisation-expansion`, "The step from order zero": at `k = 0` the field is
`𝐇(s, B')(b) = s(Δ_b)B'(b)`, `Δ_b` the cube of `π_0` which contains the initial site of `b`, and
`η = 1` (`LocalisationField.ofCube`).  At this step the field `B'` lives on the fine lattice, as
the background and the loops do: the field is a `LocalisationField G n n ι`, the case of
the fields of the steps, whose `B'` lives on the lattice `T^{(k)}` of the step.  It has the
locality (b) for every graph of the cubes, with the same cube `Δ' = Δ` for the bonds of `B'` and
of `𝐇` (`LocalisationField.isLocal_ofCube`), so that the expansion of the words at a local field
(`Core/WordExpansionStep.lean`) applies to it, with `B'` on the fine lattice and `Δ' = Δ`.  The
words of the step `0` consist of transports alone: the family is empty, and its word is the
product of the leading words `Π_c ntr π_c(U(γ_c))`, for the loops of an ensemble the observable
`W_𝒞` (`Ensemble.prod_ntrL_toHom_hol_eq_observable`).  So the expansion holds at the step from
order zero with nothing assumed: the product of the leading words at the configuration of
integration `e^{iB'}U_1` is `Σ_𝔜 w(∅, 𝔜)` (`prod_ntrL_move_hol_eq_sum`; for the observable of an
ensemble, `Ensemble.observable_move_eq_sum`), over [WL]'s active families or any larger range,
the term of `𝔜 = ∅` being the product at `U_1`
(`IsArcFamily.expansionTerm_orderZeroTransport_empty`).

## Main definitions

* `CoreLean.WilsonLoop.orderZeroTransport`: the transports `π_c(e^{i𝐇(s, B')}U(b))` of the step
  from order zero, `LocalisationField.moveTransport` at the field `LocalisationField.ofCube`.
* `CoreLean.WilsonLoop.Ensemble.noIntervals`: the intervals of the empty family on the loops of an
  ensemble.

## Main statements

* `CoreLean.WilsonLoop.dependsOnTouching_orderZeroTransport`,
  `CoreLean.WilsonLoop.analyticAt_orderZeroTransport`: the transports of the step from order zero
  read the parameter of the component containing the cube of their bond only, and are entire.
* `CoreLean.WilsonLoop.prod_ntrL_move_hol_eq_sum`: [WL] `lem:word-expansion` and
  `eq:word-expansion` at the step from order zero.
* `CoreLean.WilsonLoop.Ensemble.observable_move_eq_sum`: the same for the observable of an
  ensemble, at the canonical empty family `Ensemble.noIntervals`.
* `CoreLean.WilsonLoop.IsArcFamily.expansionTerm_orderZeroTransport_empty`: its term of `𝔜 = ∅` is
  the product of the leading words at `U_1`, those of the step `1`;
  `CoreLean.WilsonLoop.IsArcFamily.paramExp_expansionTerm_orderZeroTransport_empty`: the same for
  any graph of the components and any sets of the factors.

## Implementation notes

* The loops are any paths `γ_c` with continuous unitary representations `π_c`, irreducible or not
  (for an ensemble, the loops read on the fine lattice and their irreducible representations,
  `π_c.toUnitaryRep`).  The parameters are those of the cubes of any grid `g`
  of the fine lattice (in [WL] `π_0`), with the cube `g.cubeOf x` of the initial site `x` of each
  positive bond `(μ, x)`.
* The field `LocalisationField.ofCube` carries radii `R`, `ε`, which do not enter its values: it is
  entire in `s` and linear in `B'`.  The transports are defined at the radii `2` and `1`, and are
  those at any radii (`orderZeroTransport_eq_moveTransport`), so that every parameter `s` and every
  field `B'` lie in a polydisc of the field.
* The sets of cubes of the transports in the sum are any sets `bc b` containing the cube of the
  initial site of the positive bond carrying `b`: [WL]'s range for `bc b` that cube alone, and
  the larger range of the cubes which meet the bond for `bc = CubeGrid.bondCubes`
  (`CubeGrid.cubeOf_posCoord_mem_bondCubes`).

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), Section `sec:localisation-expansion`: the properties
  (a)–(c) of the parameters, "The step from order zero", `eq:parameter-expansion` and the remark
  after it, `lem:word-expansion`, `eq:word-expansion`.
-/

open Finset Metric PiTensorProduct SimpleGraph ContinuousMultilinearMap.PartitionSplitting

open scoped TensorProduct Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

variable {N n : ℕ} {G : GaugeGroup N}

/-! ### The expansion of the word at the step from order zero -/

section OrderZero

open CyclicArc

variable {m : ℕ} [NeZero m] (hG : G.LieInput) (g : CubeGrid m) (U : GField G m)
  (B' : Fin 4 → Site m → Matrix (Fin N) (Fin N) ℂ) {κ : Type*} {d : κ → ℕ}
  (π : ∀ c, UnitaryRep G (d c))

/-- **The transports of the step from order zero** ([WL] `sec:localisation-expansion`, "The step
from order zero"): on the loop `c`, with the representation `π_c`, the transport
`π_c(e^{i𝐇(s, B')}U(b))` along the fine bond `b`, at the field `𝐇(s, B')(μ, x) = s(Δ_x)B'(μ, x)`
of `LocalisationField.ofCube` with `Δ_x` the cube of the grid `g` which contains `x`, and `η = 1`
(`LocalisationField.moveTransport`).  The radii of the field do not enter
(`orderZeroTransport_eq_moveTransport`). -/
noncomputable def orderZeroTransport (s : g.Idx → ℂ) (c : κ) (b : Bond m) :
    Matrix (Fin (d c)) (Fin (d c)) ℂ :=
  (LocalisationField.ofCube hG (fun _ x ↦ g.cubeOf x) one_lt_two one_pos).moveTransport hG 1 U B'
    π s c b

/-- The transports of the step from order zero are those of the field of order zero at any radii
`1 < R`, `0 < ε`. -/
theorem orderZeroTransport_eq_moveTransport {R ε : ℝ} (hR : 1 < R) (hε : 0 < ε) :
    orderZeroTransport hG g U B' π =
      (LocalisationField.ofCube hG (fun _ x ↦ g.cubeOf x) hR hε).moveTransport hG 1 U B' π :=
  rfl

/-- **The transports of the step from order zero are local** ([WL] "The step from order zero",
property (b)): along each bond they read the parameter of the component containing the cube of
the initial site of the positive bond carrying it only, for every graph `Γ` of the cubes
(`LocalisationField.isLocal_ofCube`).  This cube is a cube of the bond
(`CubeGrid.cubeOf_posCoord_mem_bondCubes`). -/
theorem dependsOnTouching_orderZeroTransport (Γ : SimpleGraph g.Idx) (c : κ) (b : Bond m) :
    ParamExp.DependsOnTouching Γ {g.cubeOf b.posCoord.2}
      fun s ↦ orderZeroTransport hG g U B' π s c b := by
  rw [orderZeroTransport_eq_moveTransport hG g U B' π one_lt_two (by positivity : 0 < ‖B'‖ + 1)]
  exact (LocalisationField.isLocal_ofCube hG _ _ _ Γ).dependsOnTouching_moveTransport hG 1 U π
    (by simp) c b

/-- **The transports of the step from order zero are entire** in the parameters. -/
theorem analyticAt_orderZeroTransport (c : κ) (b : Bond m) (s : g.Idx → ℂ) :
    AnalyticAt ℂ (fun s ↦ orderZeroTransport hG g U B' π s c b) s := by
  have hR : 1 < ‖s‖ + 2 := by linarith [norm_nonneg s]
  rw [orderZeroTransport_eq_moveTransport hG g U B' π hR (by positivity : 0 < ‖B'‖ + 1)]
  exact LocalisationField.analyticAt_moveTransport _ hG 1 U π (by simp) (by simp) c b

/-- At the parameters `1` the field of the step from order zero is `B'`, and the transports of the
step are those of the configuration of integration `e^{iB'}U` ([WL] property (a)). -/
theorem orderZeroTransport_one (hB' : ∀ μ x, B' μ x ∈ G.lie) (c : κ) (b : Bond m) :
    orderZeroTransport hG g U B' π 1 c b =
      (π c ((U.move B' hB').val b) : Matrix (Fin (d c)) (Fin (d c)) ℂ) := by
  have e : (1 : ℂ) • LocalisationField.ofCube hG (fun _ x ↦ g.cubeOf x) one_lt_two one_pos 1 B' =
      B' := by
    rw [LocalisationField.ofCube_one, one_smul]
  rw [orderZeroTransport, LocalisationField.moveTransport_eq_move _ hG 1 U π
    (by rw [e]; exact hB'), U.move_congr e _ hB']

/-- At the parameters `0` the field of the step from order zero vanishes, and the transports of
the step are those of `U` ([WL] property (a)). -/
theorem orderZeroTransport_zero (c : κ) (b : Bond m) :
    orderZeroTransport hG g U B' π 0 c b = (π c (U.val b) : Matrix (Fin (d c)) (Fin (d c)) ℂ) := by
  rw [orderZeroTransport_eq_moveTransport hG g U B' π one_lt_two (by positivity : 0 < ‖B'‖ + 1)]
  exact LocalisationField.moveTransport_zero_left _ hG 1 U π (by simp) c b

variable [Fintype κ] [DecidableEq κ] {γ : κ → List (Bond m)} {Q : Type*} [DecidableEq Q]
  {ints : Q → Finset (Σ c, CyclicArc (γ c).length)}

/-- **[WL] `lem:word-expansion` at the step from order zero** ([WL] `sec:localisation-expansion`,
"The step from order zero", `eq:parameter-expansion` and `eq:word-expansion`): the words of the
step `0` consist of transports alone, and the family is empty.  For loops `γ_c` with
representations `π_c` and a field `B'` with values in `𝔤`, the product
`Π_c ntr π_c((e^{iB'}U)(γ_c))` of the leading words at the configuration of integration
`e^{iB'}U` (for the loops of an ensemble, the observable,
`Ensemble.prod_ntrL_toHom_hol_eq_observable`) is `Σ_𝔜 w(∅, 𝔜)`, the sum over the finite sets `𝔜`
of connected unions of cubes of the grid `g` which are pairwise separated, the empty set
included, and each of which meets the cubes `bc b` of a fine bond `b` of a loop; the term
`w(∅, 𝔜)` is formed from the tensors `Y_G` of the groups of transports `π_c(e^{i𝐇(s, B')}U(b))`
at the field of the step from order zero, `𝐇(s, B')(μ, x) = s(Δ_x)B'(μ, x)`.  The sets `bc b` are
any sets containing the cube of the initial site of the positive bond carrying `b`: for that cube
alone the range is [WL]'s, the components which contain a fine bond of a loop; for
`bc = CubeGrid.bondCubes`, the components which meet a cube of a bond of a loop.  Nothing is
assumed: this is `IsArcFamily.word_moveTransport_one_eq_sum` at the local field
`LocalisationField.ofCube` (`LocalisationField.isLocal_ofCube`), the case of `B'` on the fine
lattice and `Δ' = Δ`.  The family is any empty family `∅ : Finset Q` of groups with intervals
`ints`; it has no insertions and the dependence sets `∅`, which do not enter. -/
theorem prod_ntrL_move_hol_eq_sum [DecidablePred (wallGraph (ZMod g.num)).IsComponentFamily]
    (hB' : ∀ μ x, B' μ x ∈ G.lie)
    (h : IsArcFamily ints (∅ : Finset Q)) (bc : Bond m → Finset g.Idx)
    (hbc : ∀ b, g.cubeOf b.posCoord.2 ∈ bc b) :
    ∏ c, ntrL (π c ((U.move B' hB').hol (γ c)) : Matrix (Fin (d c)) (Fin (d c)) ℂ) =
      ∑ 𝔜 ∈ g.activeFamilies ints ∅ bc (fun _ ↦ ∅),
        h.expansionTerm g bc (fun _ ↦ ∅) (𝒜 := fun c ↦ Matrix (Fin (d c)) (Fin (d c)) ℂ)
          (fun _ ↦ ntrL) (orderZeroTransport hG g U B' π) (fun _ W ↦ isEmptyElim W) 𝔜 := by
  have hε : 0 < ‖B'‖ + 1 := by positivity
  have e : (1 : ℂ) • LocalisationField.ofCube hG (fun _ x ↦ g.cubeOf x) one_lt_two hε 1 B' =
      B' := by
    rw [LocalisationField.ofCube_one, one_smul]
  rw [orderZeroTransport_eq_moveTransport hG g U B' π one_lt_two hε,
    ← U.move_congr e (by rw [e]; exact hB') hB']
  exact h.prod_ntrL_move_hol_eq_sum hG g 1 U π bc
    (LocalisationField.isLocal_ofCube hG _ _ hε _) (by simp) _ hbc

/-- **The term of `𝔜 = ∅` at the step from order zero is the product of the leading words at
`U`** ([WL] `lem:word-expansion`: "the term `𝔜 = ∅` is the word of `𝔅` at `U_{k+1}`; for `𝔅 = ∅`
it is the product of the leading words of the step `k + 1`"): over no component every transport
has its value at `s = 0`, the transport of `U`, and the term is `Π_c ntr π_c(U(γ_c))`, for any
graph `Γ` of the components and any sets `D a` of the factors
(`IsArcFamily.paramExp_expansionTerm_moveTransport_empty_eq_prod`).  At the graph of the walls
and the cubes of the factors this is `IsArcFamily.expansionTerm_orderZeroTransport_empty`. -/
theorem IsArcFamily.paramExp_expansionTerm_orderZeroTransport_empty
    (h : IsArcFamily ints (∅ : Finset Q)) (Γ : SimpleGraph g.Idx)
    (D : familyFactors ints ∅ → Finset g.Idx)
    (Y : (g.Idx → ℂ) → ∀ W : (∅ : Finset Q), ⨂[ℂ] I : ints W,
      Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) :
    ParamExp.expansionTerm Γ (ofPiTensorProduct (familyLoopsWord
        (𝒜 := fun c ↦ Matrix (Fin (d c)) (Fin (d c)) ℂ) (fun _ ↦ ntrL) 1
        (familyFactorPlaces ints ∅) (familyFactors ints ∅))) D
      (fun a s ↦ h.factorTensor (orderZeroTransport hG g U B' π s) (Y s) a) ∅ =
      ∏ c, ntrL (π c (U.hol (γ c)) : Matrix (Fin (d c)) (Fin (d c)) ℂ) := by
  have hε : 0 < ‖B'‖ + 1 := by positivity
  rw [orderZeroTransport_eq_moveTransport hG g U B' π one_lt_two hε]
  exact h.paramExp_expansionTerm_moveTransport_empty_eq_prod hG g 1 U π (by simp) Γ D _ Y

/-- **The term `w(∅, ∅)` at the step from order zero is the product of the leading words at `U`**
([WL] `lem:word-expansion`: "for `𝔅 = ∅` it is the product of the leading words of the step
`k + 1`"): `Π_c ntr π_c(U(γ_c))`, those of the step `1`, for any sets `bc b` of cubes of the
transports. -/
theorem IsArcFamily.expansionTerm_orderZeroTransport_empty (h : IsArcFamily ints (∅ : Finset Q))
    (bc : Bond m → Finset g.Idx) (dep : Q → Finset (Site m))
    (Y : (g.Idx → ℂ) → ∀ W : (∅ : Finset Q), ⨂[ℂ] I : ints W,
      Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) :
    h.expansionTerm g bc dep (𝒜 := fun c ↦ Matrix (Fin (d c)) (Fin (d c)) ℂ)
        (fun _ ↦ ntrL) (orderZeroTransport hG g U B' π) Y ∅ =
      ∏ c, ntrL (π c (U.hol (γ c)) : Matrix (Fin (d c)) (Fin (d c)) ℂ) :=
  IsArcFamily.paramExp_expansionTerm_orderZeroTransport_empty hG g U B' π h _ _ Y

end OrderZero

/-! ### The observable of an ensemble -/

namespace Ensemble

variable {r : ℕ} [NeZero (r * n)] (hG : G.LieInput) (E : Ensemble n G) (g : CubeGrid (r * n))
  (U : GField G (r * n)) (B' : Fin 4 → Site (r * n) → Matrix (Fin N) (Fin N) ℂ)

/-- **No intervals on the loops of an ensemble**: the intervals of the members of a family without
members, the canonical empty family of the steps from order zero. -/
abbrev noIntervals : Empty → Finset (Σ c : Fin E.loops.length,
    CyclicArc (refinePath r E.loops[c].1.bonds).length) :=
  fun _ ↦ ∅

/-- **[WL] `lem:word-expansion` at the step from order zero, for the observable of an ensemble**
([WL] `sec:localisation-expansion`, "The step from order zero", and `eq:ensemble-observable`): the
observable `W_𝒞 = Π_i χ_i` at the configuration of integration `e^{iB'}U`, for a field `B'` with
values in `𝔤`, is `Σ_𝔜 w(∅, 𝔜)`, the sum over the families `𝔜` of connected, pairwise separated
unions of cubes of the grid `g` each of which meets the cubes `bc b` of a fine bond `b` of a loop
(for `bc b` the cube of the initial site of the positive bond carrying `b`, [WL]'s range: the
components which contain a fine bond of a loop), of the terms of the empty family at the
transports `π_c(e^{i𝐇(s, B')}U(b))` of the field `𝐇(s, B')(μ, x) = s(Δ_x)B'(μ, x)` of the step
(`prod_ntrL_move_hol_eq_sum` at the canonical empty family `Ensemble.noIntervals`).  Its term of
`𝔜 = ∅` is the observable at `U` (`IsArcFamily.expansionTerm_orderZeroTransport_empty`,
`Ensemble.prod_ntrL_toHom_hol_eq_observable`). -/
theorem observable_move_eq_sum [DecidablePred (wallGraph (ZMod g.num)).IsComponentFamily]
    (hB' : ∀ μ x, B' μ x ∈ G.lie)
    (bc : Bond (r * n) → Finset g.Idx) (hbc : ∀ b, g.cubeOf b.posCoord.2 ∈ bc b) :
    E.observable r (U.move B' hB') =
      ∑ 𝔜 ∈ g.activeFamilies E.noIntervals ∅ bc (fun _ ↦ ∅),
        (isArcFamily_empty (ints := E.noIntervals)).expansionTerm g bc (fun _ ↦ ∅)
          (𝒜 := fun c ↦ Matrix (Fin E.loops[c].2.dim) (Fin E.loops[c].2.dim) ℂ) (fun _ ↦ ntrL)
          (orderZeroTransport hG g U B' fun c : Fin E.loops.length ↦ E.loops[c].2.toUnitaryRep)
          (fun _ W ↦ isEmptyElim W) 𝔜 := by
  rw [← E.prod_ntrL_toHom_hol_eq_observable]
  exact prod_ntrL_move_hol_eq_sum hG g U B' (fun c : Fin E.loops.length ↦ E.loops[c].2.toUnitaryRep)
    hB' isArcFamily_empty bc hbc

end Ensemble

end CoreLean.WilsonLoop
