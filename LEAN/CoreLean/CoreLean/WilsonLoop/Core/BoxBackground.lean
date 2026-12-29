module

public import CoreLean.WilsonLoop.Core.FreeDataRegion
public import CoreLean.WilsonLoop.Core.FreeMinimiserRegular
public import CoreLean.WilsonLoop.Core.GaugeTreeBound
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.UniqueSection
public import CoreLean.WilsonLoop.ForMathlib.Topology.SemicontinuousIte
public import CoreLean.WilsonLoop.Proof.LatticeSymmetry

/-!
# The background of the box

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:r-operation`)
integrates the field of a small and old component `X` in its box `Λ_X` about the background of
the box (`sec:box`, `def:box-background`): the element `V^r_Λ` of the critical orbit of
`prop:free-data` which equals `1` on a gauge tree `G_r` (`Core/GaugeTree.lean`), one for each of
the `384` isometries `r` of `ℝ⁴` which permute the coordinates and change their signs, and the
configuration `U^r_0 = U_{n,X}(V^r_Λ)`.  This file defines these objects, the test `f_{n,Λ}` of
the box, the closed graph of the box problem with its Borel observables, proves
`prop:box-general`(i) from `prop:free-data`, and prepares `prop:box-background` (in
`Core/BoxBackgroundExtension.lean`).

## The definitions of the Core (`def:box-background`)

* (i) `f_{n,Λ}(V_n)` is the infimum, over the extensions of `V_n` into `Λ_X`, of the supremum of
  `(a_n/a₀)² |U_{n,X}(V_n)(∂p) - 1|` over the plaquettes `p` of `T^{(0)}` in `X \ Ω_n`, `∞` if
  `U_{n,X}` is defined for no extension; `χ_{n,Λ} = χ̄(f_{n,Λ}/(2ε_n))`.
* (ii) `G_r` is the tree of `lem:axial-poincare` for the points of `T^{(n)}` in `Λ_X`, formed in
  the coordinates which `r` carries to the standard ones, and the bond which joins its root `y` to
  `y - a_n e`, `e` the first vector of these coordinates.
* (iii) where the critical orbit of `prop:free-data` exists, `V^r_Λ` is its element which equals
  `1` on `G_r`, and `U^r_0 = U_{n,X}(V^r_Λ)`.

## Main definitions

* `CoreLean.WilsonLoop.CubeTestParams.boxCriticalGraph`: the pairs (outer field, critical small
  extension equal to `1` on `G_r`).
* `CoreLean.WilsonLoop.CubeTestParams.HasBoxBackground`, `CubeTestParams.boxBackground`,
  `CubeTestParams.boxMinimiser`: exactly one critical small extension equals `1` on `G_r`;
  `V^r_Λ` and `U^r_0`.
* `CoreLean.WilsonLoop.CubeTestParams.boxTest`, `CubeTestParams.boxTestFactor`: `f_{n,Λ}` and
  `χ_{n,Λ}`.
* `CoreLean.WilsonLoop.CubeTestParams.IsBoxDefined`, `CubeTestParams.IsBoxMinimiserMeasurable`:
  `U^r_0` is defined; `U^r_0` is a Borel function of the field where it is defined (a hypothesis).
* `CoreLean.WilsonLoop.CubeTestParams.boxGraph`, `CubeTestParams.boxObservable`: the closed graph
  of the pairs (small extension with `1` on `G_r`, configuration) and the largest value of an
  observable at its minimisers.
* `CoreLean.WilsonLoop.CubeTestParams.BoxBackgroundProperty`: the conclusion of
  `prop:box-general`(i).
* `CoreLean.WilsonLoop.MinimiserConstants.IsBoxGeneralConstants`: the numbers `c₁₀`, `C₁₄` of
  `prop:box-general`.

## Main statements

* `CoreLean.WilsonLoop.CubeTestParams.boxBackground_spec`, `boxBackground_eq_of_mem`,
  `boxBackground_mem_extensions`: `V^r_Λ` is the critical small extension equal to `1` on `G_r`
  where there is exactly one; it extends `V_n`.  `CubeTestParams.boxBackground_glue`,
  `hasBoxBackground_glue`: it and its domain read the outer field only.
* `CoreLean.WilsonLoop.CubeTestParams.HasFreeCriticalOrbit.hasBoxBackground`,
  `HasFreeCriticalOrbit.hasBoxBackground_of_eq_box`, `BoxBackgroundProperty.hasBoxBackground`:
  where the critical orbit exists there is exactly one (the remark after `def:box-background`).
* `CoreLean.WilsonLoop.CubeTestParams.measurable_boxBackground_of_isClosed`,
  `measurableSet_hasBoxBackground_of_isClosed`: `V^r_Λ` is a Borel function of the field, with a
  Borel domain, if the critical small fields form a closed set (`criticalSmallSet`,
  `isClosed_boxCriticalGraph`).
* `CoreLean.WilsonLoop.CubeTestParams.boxTest_le`, `boxTest_eq_top`,
  `exists_isFreeDefined_of_boxTestFactor_ne_zero`: the infimum which defines `f_{n,Λ}`.
* `CoreLean.WilsonLoop.CubeTestParams.lowerSemicontinuous_boxTest`, `measurable_boxTest`,
  `measurable_boxTestFactor`: `f_{n,Λ}` is lower semicontinuous, hence Borel, where `U_{n,Z}` is
  continuous up to gauge on the closed set where it is defined
  (`CubeTestParams.IsFreeMinimiserContinuous`).
* `CoreLean.WilsonLoop.CubeTestParams.isClosed_boxGraph`,
  `CubeTestParams.measurable_boxObservable`: the graph is closed and the observables are Borel,
  without any choice of minimiser.
* `CoreLean.WilsonLoop.CubeTestParams.FreeDataProperty.boxBackgroundProperty`: the conclusion of
  `prop:box-general`(i) from that of `prop:free-data`, for a pair of regions whose box has at most
  `ℓ` points of `T^{(n)}` on a side, with the bound `3√N ℓ ε_p` on the bonds of the box.
* `CoreLean.WilsonLoop.box_general`: `prop:box-general`(i), with `c₁₀ = c₉ / (5 B₈)` (the Core's
  `c_box / (5 B₈)`; our `c₉` plays `c_box`) and `C₁₄ = 1500 √N B₈`.
* `CubeTestParams.BoxBackgroundProperty.of_mem_extensions`: the conclusion of
  `prop:box-general`(i) depends only on the outer field, as used in `prop:box-background`(i).

## Implementation notes

* **`V^r_Λ` by characterisation.**  `V^r_Λ` is the critical small extension which equals `1` on
  `G_r`, where there is exactly one (`HasBoxBackground`), and the junk value `V_n` elsewhere.
  Where the critical orbit of `prop:free-data`(i) exists, the element of the orbit equal to `1` on
  `G_r` is unique by the remark after the definition (`HasFreeCriticalOrbit.hasBoxBackground`),
  which is where the Core defines `V^r_Λ`; off the regime of `prop:free-data` the critical set
  need not be one orbit, and the junk value avoids an arbitrary choice.  So `V^r_Λ` is Borel as soon
  as the critical small fields form a closed set (`measurable_boxBackground_of_isClosed`, through
  the closed graph `boxCriticalGraph` over the compact space of fields), with no selection
  theorem.  That closedness holds for the Core's `s` by `lem:data-action`(i)
  (`exists_isFreeDataConstants_isCriticalClosedConstants`).  The quantities which
  the operation integrates are read off the minimisers of the closed graph `boxGraph`
  (`boxObservable`), which are Borel without a choice (`SetRel.measurable_fiberArgminSupOrTop`),
  as for the plaquette tests (`cubeTest`).  The identification of these observables with their
  values at `(V^r_Λ, U^r_0)` uses `prop:free-data`.
* **`f_{n,Λ}`** is the Core's infimum over extensions, the infimum over the fibre of the closed
  relation `GField.extensions` (`SetRel.fiberInf`).  It is lower semicontinuous, hence Borel, as
  soon as the set where `U_{n,Z}` is defined is closed and the plaquette deviations of `U_{n,Z}`
  are continuous on it (`CubeTestParams.IsFreeMinimiserContinuous`, `lowerSemicontinuous_boxTest`).
  This is the continuity of the minimiser in the data, which the Core asserts ("continuous
  functions of the data where they are defined (`thm:minimiser`, `thm:background-field`)"); it is
  proved in `CubeTestParams.isFreeMinimiserContinuous` (`Core/FreeMinimiserContinuity.lean`).
* **The isometries `r`** are symmetries `h` of the lattice `T^{(n)}` (`LatticeSymm`); the Core's
  `r` are `LatticeSymm.signedPerm σ ε`.  `G_r` is the image under `h⁻¹` of the tree and the root
  bond of `h(Λ)` (`LatticeSymm.bondPerm`).
* **The smallness** of the extensions is the parameter `s` (the Core's `c₉ M^{-10}`).
* **The torus.**  The component `X` of `box_general` and `box_background` lies in a box with
  sides shorter than the torus (`Label.IsSmallOld.inShortBox`, our reading of the cube of
  `def:treated-components`(i); ledger #481, tentative), as the region `Z = X` of
  `prop:free-data` must (`CubeSystem.IsFreeDataRegion.inShortBox`, where the note says why).
  The box `Λ_X ⊂ X` then lies in a short box as well, as the remark after `def:box-background`
  asks of `G_r`.

## References

* Core, `sec:box`, `def:box-background`, `prop:box-general`, `prop:box-background`,
  `lem:axial-poincare`, `lem:box-gauges`, `lem:cube-gauge`, `prop:free-data`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The background of the box -/

namespace CubeTestParams

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (P : CubeTestParams C G)
  (𝔱 : TransportRule G C.toScales) (n : ℕ) (hn : n ≤ C.k) (Z Λ : Finset (Site C.size)) (s : ℝ)

/-- **The graph of the critical small extensions equal to `1` on `G_r`** (Core,
`def:box-background`(iii)): the pairs of an outer field `V` and of a critical small extension of it
(`freeCriticalSet`) which equals `1` on the bonds of `G_r` (`gaugeTree h` of the points of
`T^{(n)}` in `Λ`). -/
def boxCriticalGraph (h : LatticeSymm (C.cellNum n)) :
    Set (GField G (C.cellNum n) × GField G (C.cellNum n)) :=
  {p | p.2 ∈ P.freeCriticalSet 𝔱 n hn Z Λ s p.1 ∧
    ∀ b ∈ gaugeTree h ((C.cells n hn).pointsIn Λ), p.2 b.1 b.2 = 1}

/-- **Exactly one critical small extension equals `1` on `G_r`** (Core, `def:box-background`(iii)):
the condition under which `V^r_Λ` is defined.  It holds where the critical orbit of
`prop:free-data` exists, by the remark after the definition
(`HasFreeCriticalOrbit.hasBoxBackground`). -/
def HasBoxBackground (h : LatticeSymm (C.cellNum n)) (V : GField G (C.cellNum n)) : Prop :=
  ∃! W, (V, W) ∈ P.boxCriticalGraph 𝔱 n hn Z Λ s h

open Classical in
/-- **The background of the box `V^r_Λ`** (Core, `def:box-background`(iii)): the critical small
extension which equals `1` on `G_r`, where there is exactly one (`HasBoxBackground`); the junk
value `V_n` elsewhere. -/
def boxBackground (h : LatticeSymm (C.cellNum n)) (V : GField G (C.cellNum n)) :
    GField G (C.cellNum n) :=
  if hV : P.HasBoxBackground 𝔱 n hn Z Λ s h V then hV.exists.choose else V

/-- **The configuration `U^r_0 = U_{n,X}(V^r_Λ)`** (Core, `def:box-background`(iii)). -/
def boxMinimiser (h : LatticeSymm (C.cellNum n)) (V : GField G (C.cellNum n)) : SupportField G Z :=
  P.freeMinimiser 𝔱 n hn Z (P.boxBackground 𝔱 n hn Z Λ s h V)

variable {P 𝔱 n hn Z Λ s} {h : LatticeSymm (C.cellNum n)} {V : GField G (C.cellNum n)}

/-- **`V^r_Λ` is in the critical orbit and equals `1` on `G_r`**, where such an element exists. -/
theorem boxBackground_spec (hV : P.HasBoxBackground 𝔱 n hn Z Λ s h V) :
    P.boxBackground 𝔱 n hn Z Λ s h V ∈ P.freeCriticalSet 𝔱 n hn Z Λ s V ∧
      ∀ b ∈ gaugeTree h ((C.cells n hn).pointsIn Λ),
        P.boxBackground 𝔱 n hn Z Λ s h V b.1 b.2 = 1 := by
  simp only [boxBackground, hV, ↓reduceDIte]
  exact hV.exists.choose_spec

/-- **`V^r_Λ` is the critical small extension equal to `1` on `G_r`**, where there is exactly
one. -/
theorem boxBackground_eq_of_mem (hV : P.HasBoxBackground 𝔱 n hn Z Λ s h V)
    {W : GField G (C.cellNum n)} (hW : (V, W) ∈ P.boxCriticalGraph 𝔱 n hn Z Λ s h) :
    P.boxBackground 𝔱 n hn Z Λ s h V = W :=
  hV.unique (boxBackground_spec hV) hW

/-- Where not exactly one critical small extension equals `1` on `G_r`, `V^r_Λ` is the junk value
`V_n`. -/
theorem boxBackground_of_not_hasBoxBackground (hV : ¬P.HasBoxBackground 𝔱 n hn Z Λ s h V) :
    P.boxBackground 𝔱 n hn Z Λ s h V = V := by
  simp only [boxBackground, hV, ↓reduceDIte]

/-- `V^r_Λ` is an extension of the outer field: it agrees with `V_n` off `𝖻_Λ`. -/
theorem boxBackground_mem_extensions :
    P.boxBackground 𝔱 n hn Z Λ s h V ∈ GField.extensions (C.bondsMeeting n hn Λ) V := by
  by_cases hV : P.HasBoxBackground 𝔱 n hn Z Λ s h V
  · exact (boxBackground_spec hV).1.1.1
  · rw [boxBackground_of_not_hasBoxBackground hV]
    exact GField.self_mem_extensions _ V

/-! ### Dependence on the outer field -/

variable {W : GField G (C.cellNum n)}

/-- **The critical extensions depend only on the outer field** (Core, `prop:free-data`(i)). -/
theorem freeCriticalSet_eq_of_mem_extensions
    (he : W ∈ GField.extensions (C.bondsMeeting n hn Λ) V) :
    P.freeCriticalSet 𝔱 n hn Z Λ s W = P.freeCriticalSet 𝔱 n hn Z Λ s V := by
  rw [freeCriticalSet_eq_inter, freeCriticalSet_eq_inter, GField.extensions_eq_of_mem he]

/-- **Existence of the critical orbit depends only on the outer field** (`prop:free-data`(i)). -/
theorem hasFreeCriticalOrbit_iff_of_mem_extensions
    (he : W ∈ GField.extensions (C.bondsMeeting n hn Λ) V) :
    P.HasFreeCriticalOrbit 𝔱 n hn Z Λ s W ↔ P.HasFreeCriticalOrbit 𝔱 n hn Z Λ s V := by
  unfold HasFreeCriticalOrbit
  rw [freeCriticalSet_eq_of_mem_extensions he]

/-- **Uniqueness on the tree depends only on the outer field** (`def:box-background`(iii)). -/
theorem hasBoxBackground_iff_of_mem_extensions
    (he : W ∈ GField.extensions (C.bondsMeeting n hn Λ) V) :
    P.HasBoxBackground 𝔱 n hn Z Λ s h W ↔ P.HasBoxBackground 𝔱 n hn Z Λ s h V := by
  simp only [HasBoxBackground, boxCriticalGraph, Set.mem_ofPred_eq,
    freeCriticalSet_eq_of_mem_extensions he]

/-- **Where defined, the box background is unchanged by extension** (Core,
`def:box-background`(iii)). Outside the uniqueness set its default value is the input field. -/
theorem boxBackground_eq_of_mem_extensions (hV : P.HasBoxBackground 𝔱 n hn Z Λ s h V)
    (he : W ∈ GField.extensions (C.bondsMeeting n hn Λ) V) :
    P.boxBackground 𝔱 n hn Z Λ s h W = P.boxBackground 𝔱 n hn Z Λ s h V := by
  apply boxBackground_eq_of_mem ((hasBoxBackground_iff_of_mem_extensions he).2 hV)
  refine ⟨?_, (boxBackground_spec hV).2⟩
  rw [freeCriticalSet_eq_of_mem_extensions he]
  exact (boxBackground_spec hV).1

/-- **The configuration of a defined box background is unchanged by extension** (Core,
`def:box-background`(iii)). -/
theorem boxMinimiser_eq_of_mem_extensions (hV : P.HasBoxBackground 𝔱 n hn Z Λ s h V)
    (he : W ∈ GField.extensions (C.bondsMeeting n hn Λ) V) :
    P.boxMinimiser 𝔱 n hn Z Λ s h W = P.boxMinimiser 𝔱 n hn Z Λ s h V := by
  rw [boxMinimiser, boxMinimiser, boxBackground_eq_of_mem_extensions hV he]

/-- **The domain of `V^r_Λ` reads the outer field only** (Core, `def:box-background`(iii)). -/
theorem hasBoxBackground_glue {v : C.bondsMeeting n hn Λ → G.carrier} :
    P.HasBoxBackground 𝔱 n hn Z Λ s h (GField.glue _ v V) ↔ P.HasBoxBackground 𝔱 n hn Z Λ s h V :=
  hasBoxBackground_iff_of_mem_extensions (GField.glue_mem_extensions _ v V)

/-- **`V^r_Λ` is a function of the outer field** (Core, `def:box-background`(iii)), where it is
defined: its critical small extensions are those of every field which agrees with `V` off the
bonds with an end in `Λ`. -/
theorem boxBackground_glue {V : GField G (C.cellNum n)} (hV : P.HasBoxBackground 𝔱 n hn Z Λ s h V)
    (v : C.bondsMeeting n hn Λ → G.carrier) :
    P.boxBackground 𝔱 n hn Z Λ s h (GField.glue _ v V) = P.boxBackground 𝔱 n hn Z Λ s h V :=
  boxBackground_eq_of_mem_extensions hV (GField.glue_mem_extensions _ v V)

/-- **Where the critical orbit exists, exactly one critical small extension equals `1` on `G_r`**
(Core, the remark after `def:box-background`, used in the proof of `prop:box-general`(i)), as soon
as `G_r` is a forest which spans the points of `T^{(n)}` in `Λ` and is rooted outside them: the
orbit has exactly one element equal to `1` on `G_r` (`RootedForest.existsUnique_mem_orbit_eq_one`).
So `V^r_Λ` is defined wherever the Core defines it. -/
theorem HasFreeCriticalOrbit.hasBoxBackground
    (F : RootedForest (↑((C.cells n hn).pointsIn Λ) : Set (C.cells n hn).Idx)
      (gaugeTree h ((C.cells n hn).pointsIn Λ) : Set (Fin 4 × Site (C.cellNum n))))
    (ho : P.HasFreeCriticalOrbit 𝔱 n hn Z Λ s V) : P.HasBoxBackground 𝔱 n hn Z Λ s h V := by
  obtain ⟨W, hW⟩ := ho
  simp only [HasBoxBackground, boxCriticalGraph, Set.mem_ofPred_eq, hW]
  exact F.existsUnique_mem_orbit_eq_one W

/-- **Where the critical orbit exists, exactly one critical small extension equals `1` on `G_r`**,
for `Λ` whose points of `T^{(n)}` form a box shorter than the torus (Core, the remark after
`def:box-background`; `gaugeTreeForestOfEqBox`). -/
theorem HasFreeCriticalOrbit.hasBoxBackground_of_eq_box {x₀ : Site (C.cellNum n)}
    {ℓv : Fin 4 → ℕ} (hℓ : ∀ μ, ℓv μ < C.cellNum n)
    (hbox : (C.cells n hn).pointsIn Λ = Cubes.box x₀ ℓv)
    (ho : P.HasFreeCriticalOrbit 𝔱 n hn Z Λ s V) : P.HasBoxBackground 𝔱 n hn Z Λ s h V :=
  ho.hasBoxBackground (gaugeTreeForestOfEqBox h hℓ hbox)

variable (P 𝔱 n hn Z Λ s h) in
/-- **The graph of the critical small extensions equal to `1` on `G_r` is closed** if the
critical small fields (`criticalSmallSet`: the fields with plaquettes in `Z` at most `s` at which
`V ↦ A_Z(U_{n,Z}(V))` is critical for the variations on `𝖻_Λ`) form a closed set. -/
theorem isClosed_boxCriticalGraph (hcrit : IsClosed (P.criticalSmallSet 𝔱 n hn Z Λ s)) :
    IsClosed (P.boxCriticalGraph 𝔱 n hn Z Λ s h) := by
  have htree : IsClosed {W : GField G (C.cellNum n) |
      ∀ b ∈ gaugeTree h ((C.cells n hn).pointsIn Λ), W b.1 b.2 = 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun b ↦ isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop)
      continuous_const
  have e : P.boxCriticalGraph 𝔱 n hn Z Λ s h =
      {p | p.2 ∈ GField.extensions (C.bondsMeeting n hn Λ) p.1} ∩
        Prod.snd ⁻¹' (P.criticalSmallSet 𝔱 n hn Z Λ s ∩
          {W | ∀ b ∈ gaugeTree h ((C.cells n hn).pointsIn Λ), W b.1 b.2 = 1}) := by
    ext p
    simp only [boxCriticalGraph, freeCriticalSet_eq_inter, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_preimage]
    tauto
  rw [e]
  exact (GField.isClosed_setOf_mem_extensions _).inter
    ((hcrit.inter htree).preimage continuous_snd)

variable (P 𝔱 n hn Z Λ s h) in
/-- **The set where `V^r_Λ` is defined is Borel** if the critical small fields form a closed set
(`measurableSet_setOf_existsUnique_of_isClosed`). -/
theorem measurableSet_hasBoxBackground_of_isClosed
    (hcrit : IsClosed (P.criticalSmallSet 𝔱 n hn Z Λ s)) :
    MeasurableSet {V | P.HasBoxBackground 𝔱 n hn Z Λ s h V} :=
  measurableSet_setOf_existsUnique_of_isClosed (P.isClosed_boxCriticalGraph 𝔱 n hn Z Λ s h hcrit)

variable (P 𝔱 n hn Z Λ s h) in
/-- **`V^r_Λ` is a Borel function of the field** if the critical small fields form a closed set
(`criticalSmallSet`; for the Core's `s` this is
`exists_isFreeDataConstants_isCriticalClosedConstants`): the graph `boxCriticalGraph` is then
closed over the compact space of fields, so that the set where `V^r_Λ` is unique is Borel and
`V^r_Λ` is Borel on it (`measurable_of_existsUnique_of_isClosed`), with no selection theorem. -/
theorem measurable_boxBackground_of_isClosed
    (hcrit : IsClosed (P.criticalSmallSet 𝔱 n hn Z Λ s)) :
    Measurable (P.boxBackground 𝔱 n hn Z Λ s h) :=
  measurable_of_existsUnique_of_isClosed (P.isClosed_boxCriticalGraph 𝔱 n hn Z Λ s h hcrit)
    measurable_id (fun _ hV ↦ boxBackground_spec hV) fun _ hV ↦
      boxBackground_of_not_hasBoxBackground hV

end CubeTestParams

/-! ### The test of the box -/

namespace CubeTestParams

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (P : CubeTestParams C G)
  (𝔱 : TransportRule G C.toScales) (n : ℕ) (hn : n ≤ C.k) (Z Λ : Finset (Site C.size))

/-- **The test of the box `f_{n,Λ}(V_n)`** (Core, `def:box-background`(i)): the infimum, over the
extensions `W` of the outer field into `Λ` at which `U_{n,Z}` is defined, of
`(a_n/a₀)² sup_{p ⊂ T} |U_{n,Z}(W)(∂p) - 1|`; `∞` if `U_{n,Z}` is defined for no extension.  The
Core takes `Z = X` and `T = X \ Ω_n`. -/
def boxTest (T : Finset (Site C.size)) (V : GField G (C.cellNum n)) : ℝ≥0∞ :=
  ⨅ W ∈ GField.extensions (C.bondsMeeting n hn Λ) V, ⨅ (_ : P.IsFreeDefined 𝔱 n hn Z W),
    C.plaqTestValue n T (P.freeMinimiser 𝔱 n hn Z W)

/-- **The test function of the box** `χ_{n,Λ} = χ̄(f_{n,Λ}/(2ε_n))` (Core,
`def:box-background`(i), with the soft cut-off `χ̄` of `def:soft-test`, `softChi κ_s`). -/
def boxTestFactor (κ ε : ℝ) (T : Finset (Site C.size)) (V : GField G (C.cellNum n)) : ℝ :=
  softChi κ (P.boxTest 𝔱 n hn Z Λ T V / ENNReal.ofReal (2 * ε))

variable {P 𝔱 n hn Z Λ} {T : Finset (Site C.size)}

/-- The test of the box is at most its value at every extension at which `U_{n,Z}` is defined. -/
theorem boxTest_le {V W : GField G (C.cellNum n)}
    (hW : W ∈ GField.extensions (C.bondsMeeting n hn Λ) V) (hdef : P.IsFreeDefined 𝔱 n hn Z W) :
    P.boxTest 𝔱 n hn Z Λ T V ≤ C.plaqTestValue n T (P.freeMinimiser 𝔱 n hn Z W) :=
  iInf₂_le_of_le W hW (iInf_le _ hdef)

/-- If `U_{n,Z}` is defined for no extension, the test of the box is `∞`. -/
theorem boxTest_eq_top {V : GField G (C.cellNum n)}
    (h : ∀ W ∈ GField.extensions (C.bondsMeeting n hn Λ) V, ¬P.IsFreeDefined 𝔱 n hn Z W) :
    P.boxTest 𝔱 n hn Z Λ T V = ⊤ :=
  iInf₂_eq_top.2 fun W hW ↦ iInf_eq_top.2 fun hdef ↦ absurd hdef (h W hW)

/-- `χ_{n,Λ}` takes values in `[0, 1]`. -/
theorem boxTestFactor_mem_Icc (κ ε : ℝ) (V : GField G (C.cellNum n)) :
    P.boxTestFactor 𝔱 n hn Z Λ κ ε T V ∈ Set.Icc (0 : ℝ) 1 :=
  softChi_mem_Icc _ _

/-- **Where `χ_{n,Λ}` does not vanish, some extension has a defined `U_{n,Z}`** (the first sentence
of the proof of `prop:box-background`(i)). -/
theorem exists_isFreeDefined_of_boxTestFactor_ne_zero {κ ε : ℝ} {V : GField G (C.cellNum n)}
    (h : P.boxTestFactor 𝔱 n hn Z Λ κ ε T V ≠ 0) :
    ∃ W ∈ GField.extensions (C.bondsMeeting n hn Λ) V, P.IsFreeDefined 𝔱 n hn Z W := by
  by_contra hne
  simp only [not_exists, not_and] at hne
  refine h ?_
  rw [boxTestFactor, boxTest_eq_top hne, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
  exact softChi_top κ

open Classical in
/-- `f_{n,Λ}` is the infimum, over the fibre of the closed relation "is an extension off `𝖻_Λ`",
of the plaquette value of `U_{n,Z}` extended by `∞` where `U_{n,Z}` is not defined. -/
theorem boxTest_eq_fiberInf :
    P.boxTest 𝔱 n hn Z Λ T =
      SetRel.fiberInf {p : GField G (C.cellNum n) × GField G (C.cellNum n) |
          p.2 ∈ GField.extensions (C.bondsMeeting n hn Λ) p.1}
        fun W ↦ if W ∈ {W | P.IsFreeDefined 𝔱 n hn Z W} then
          C.plaqTestValue n T (P.freeMinimiser 𝔱 n hn Z W) else ⊤ := by
  ext V
  simp only [boxTest, SetRel.fiberInf, iInf_eq_if, Set.mem_ofPred_eq]
  rfl

/-- **`f_{n,Λ}` is lower semicontinuous** where `U_{n,Z}` is continuous up to gauge on the closed
set where it is defined (`IsFreeMinimiserContinuous`, the continuity of the minimiser in the data
which the Core asserts for `thm:minimiser`). -/
theorem lowerSemicontinuous_boxTest (h : P.IsFreeMinimiserContinuous 𝔱 n hn Z) :
    LowerSemicontinuous (P.boxTest 𝔱 n hn Z Λ T) := by
  classical
  rw [boxTest_eq_fiberInf]
  exact SetRel.lowerSemicontinuous_fiberInf (GField.isClosed_setOf_mem_extensions _)
    ((ENNReal.continuous_ofReal.comp_continuousOn
      (h.continuousOn_plaqValue T)).lowerSemicontinuousOn.lowerSemicontinuous_ite_top h.isClosed)

/-- **`f_{n,Λ}` is a Borel function of the field**, under the hypotheses of
`lowerSemicontinuous_boxTest`. -/
theorem measurable_boxTest (h : P.IsFreeMinimiserContinuous 𝔱 n hn Z) :
    Measurable (P.boxTest 𝔱 n hn Z Λ T) :=
  (lowerSemicontinuous_boxTest h).measurable

/-- **`χ_{n,Λ}` is a Borel function of the field**, under the hypotheses of
`lowerSemicontinuous_boxTest`. -/
theorem measurable_boxTestFactor {κ : ℝ} (ε : ℝ) (h : P.IsFreeMinimiserContinuous 𝔱 n hn Z) :
    Measurable (P.boxTestFactor 𝔱 n hn Z Λ κ ε T) :=
  (measurable_softChi κ).comp ((measurable_boxTest h).div_const _)

end CubeTestParams

/-! ### The definedness and the measurability of `U^r_0` -/

namespace CubeTestParams

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (P : CubeTestParams C G)
  (𝔱 : TransportRule G C.toScales) (n : ℕ) (hn : n ≤ C.k) (Z Λ : Finset (Site C.size)) (s : ℝ)
  (h : LatticeSymm (C.cellNum n))

/-- **`U^r_0 = U_{n,Z}(V^r_Λ)` is defined** (Core, `def:box-background`(iii)): the background
`V^r_Λ` exists (`HasBoxBackground`) and `U_{n,Z}` is defined at it (`IsFreeDefined`).  The
functions of `U^r_0` in the operation are `0` elsewhere (Core, `def:r-operation`(i)). -/
def IsBoxDefined (V : GField G (C.cellNum n)) : Prop :=
  P.HasBoxBackground 𝔱 n hn Z Λ s h V ∧
    P.IsFreeDefined 𝔱 n hn Z (P.boxBackground 𝔱 n hn Z Λ s h V)

/-- **`U^r_0` is a Borel function of the field `V_n`, on a measurable set where it is defined**
(a hypothesis of the measurability of the functions of `U^r_0`; the Core leaves it implicit).

`U^r_0 = U_{n,Z}(V^r_Λ)` involves the minimiser `U_{n,Z}`, a choice in its gauge orbit, so that it
is not measurable by construction (`V^r_Λ` itself is Borel if the critical small fields form a
closed set, `measurable_boxBackground_of_isClosed`).
`measurable_boxObservable` gives the measurability of the continuous observables of the
minimisers of `boxGraph` without a choice; it does not give this property, because the tests `χ'`
and `χ_{h,1/2}` of `def:box-fluctuation` are neither continuous nor functions of `(V^r_Λ, U^r_0)`
alone: they read `U^r_0` through the averages of all orders and the gauge of
`def:box-fluctuation`(iv).  Nor is the measurability of the set of definition proved here: it
asks for that of `V ↦ U_{n,Z}(V^r_Λ)` on the set where `V^r_Λ` exists. -/
structure IsBoxMinimiserMeasurable : Prop where
  /-- The fields at which `U^r_0` is defined form a measurable set. -/
  measurableSet_isBoxDefined : MeasurableSet {V | P.IsBoxDefined 𝔱 n hn Z Λ s h V}
  /-- `U^r_0` is a Borel function of the field. -/
  measurable_boxMinimiser : Measurable (P.boxMinimiser 𝔱 n hn Z Λ s h)

end CubeTestParams

/-! ### The graph of the box problem and its observables -/

namespace CubeTestParams

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (P : CubeTestParams C G)
  (n : ℕ) (hn : n ≤ C.k) (Z Λ : Finset (Site C.size)) (s : ℝ)

/-- **The graph of the box problem** (Core, `prop:free-data`(i), `def:box-background`(iii)): the
pairs of an outer field `V_n` and of a small extension `W` of it which equals `1` on `G_r`,
together with a field `U` on `Z` in `𝔘_Z(a^v_0) ∩ 𝔙_Z(V_W) ∩ 𝒪_Z` for the data `V_W` of `W`.  The
minimisers of the action of `U` on its fibres are the pairs (minimum of `V ↦ A_Z(U_{n,Z}(V))` on
the small extensions with `1` on `G_r`, minimal configuration for it). -/
def boxGraph (h : LatticeSymm (C.cellNum n)) :
    SetRel (GField G (C.cellNum n)) (GField G (C.cellNum n) × SupportField G Z) :=
  {p | p.2.1 ∈ C.smallExtensions n hn Z Λ s p.1 ∧
    (∀ b ∈ gaugeTree h ((C.cells n hn).pointsIn Λ), p.2.1 b.1 b.2 = 1) ∧
    (cubeData C P.hr n hn p.2.1, p.2.2) ∈ minimiserGraph P.hr (P.freeSeq n hn Z) Z P.hG P.a₀v}

/-- **The graph of the box problem is closed.** -/
theorem isClosed_boxGraph (h : LatticeSymm (C.cellNum n)) : IsClosed (P.boxGraph n hn Z Λ s h) := by
  have hext : IsClosed {p : GField G (C.cellNum n) × (GField G (C.cellNum n) × SupportField G Z) |
      p.2.1 ∈ GField.extensions (C.bondsMeeting n hn Λ) p.1} :=
    (GField.isClosed_setOf_mem_extensions _).preimage
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have htree : IsClosed {p : GField G (C.cellNum n) × (GField G (C.cellNum n) × SupportField G Z) |
      ∀ b ∈ gaugeTree h ((C.cells n hn).pointsIn Λ), p.2.1 b.1 b.2 = 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun b ↦ isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop)
      continuous_const
  have hmin : IsClosed {p : GField G (C.cellNum n) × (GField G (C.cellNum n) × SupportField G Z) |
      (cubeData C P.hr n hn p.2.1, p.2.2) ∈
        minimiserGraph P.hr (P.freeSeq n hn Z) Z P.hG P.a₀v} :=
    (isClosed_preimage_minimiserGraph (d := fun V ↦ cubeData C P.hr n hn V)
      (P.freeSeq_Ω_succ n hn Z)
      (fun _ hi ↦ continuous_cubeData_of_le C P.hr hn hi) P.a₀v).preimage continuous_snd
  exact (hext.inter ((C.isClosed_setOf_plaqSmallOn n hn Z s).preimage
    (continuous_fst.comp continuous_snd))).inter (htree.inter hmin)

variable {β : Type*} [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
  [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β] [DenselyOrdered β]

/-- **An observable of the box problem at its minimisers**: the largest value of `φ` over the
minimisers `(W, U)` of the action `A_Z(U)` on the fibre of `boxGraph` over the outer field, `⊤` on
an empty fibre (`SetRel.fiberArgminSupOrTop`).  Where the minimisers are the pairs
`(V^r_Λ, U)` with `U` minimal for the data of `V^r_Λ` (by `prop:free-data`(i) and the remark after
`def:box-background`), and `φ` is gauge invariant in `U`, it is `φ(V^r_Λ, U^r_0)`. -/
def boxObservable (h : LatticeSymm (C.cellNum n))
    (φ : GField G (C.cellNum n) × SupportField G Z → β) (V : GField G (C.cellNum n)) : β :=
  (P.boxGraph n hn Z Λ s h).fiberArgminSupOrTop (fun y ↦ (y.2.action : EReal)) φ V

/-- **The observables of the box problem are Borel functions of the outer field**, for a
continuous observable, without a choice of minimiser. -/
theorem measurable_boxObservable (h : LatticeSymm (C.cellNum n))
    {φ : GField G (C.cellNum n) × SupportField G Z → β} (hφ : Continuous φ) :
    Measurable (P.boxObservable n hn Z Λ s h φ) :=
  SetRel.measurable_fiberArgminSupOrTop (P.isClosed_boxGraph n hn Z Λ s h)
    (continuous_coe_real_ereal.comp (SupportField.continuous_action.comp continuous_snd))
    (fun _ ↦ EReal.coe_ne_top _) hφ

end CubeTestParams

/-! ### The statement of `prop:box-general` -/

namespace CubeTestParams

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (P : CubeTestParams C G)
  (𝔱 : TransportRule G C.toScales) (n : ℕ) (hn : n ≤ C.k) (Z Λ : Finset (Site C.size)) (s : ℝ)

/-- **The conclusion of `prop:box-general`(i)** (Core) for the outer field `V`, with the bounds
`ε_p` of the plaquettes of `V^r_Λ` in `Z`, `ε_b` of `‖V^r_Λ(b) - 1‖` on the bonds with both ends
in `Λ`, and `α` of the regularity `U^r_0 ∈ 𝔘_Z(α)`: the critical orbit of `prop:free-data` exists,
and for every isometry `r` (a signed permutation of the coordinates of `T^{(n)}`) `V^r_Λ` is its
element which equals `1` on `G_r`, with these bounds, and the configurations `U^r_0` for different
`r` are gauge transforms of each other. -/
structure BoxBackgroundProperty (V : GField G (C.cellNum n)) (εp εb α : ℝ) : Prop where
  /-- The critical orbit exists. -/
  orbit : P.HasFreeCriticalOrbit 𝔱 n hn Z Λ s V
  /-- `V^r_Λ` is an element of the orbit, equal to `1` on `G_r`. -/
  mem_criticalSet : ∀ σ η, P.boxBackground 𝔱 n hn Z Λ s (LatticeSymm.signedPerm σ η) V ∈
    P.freeCriticalSet 𝔱 n hn Z Λ s V
  eq_one : ∀ σ η, ∀ b ∈ gaugeTree (LatticeSymm.signedPerm σ η) ((C.cells n hn).pointsIn Λ),
    P.boxBackground 𝔱 n hn Z Λ s (LatticeSymm.signedPerm σ η) V b.1 b.2 = 1
  /-- `|V^r_Λ(∂p') - 1| ≤ ε_p` for the plaquettes `p'` of `T^{(n)}` in `Z`. -/
  plaqSmallOn : ∀ σ η,
    C.PlaqSmallOn n hn Z εp (P.boxBackground 𝔱 n hn Z Λ s (LatticeSymm.signedPerm σ η) V)
  /-- `‖V^r_Λ(b) - 1‖ ≤ ε_b` on the bonds with both ends in `Λ`. -/
  norm_sub_one_le : ∀ σ η, ∀ b ∈ C.bondsWithin n hn Λ,
    ‖(((P.boxBackground 𝔱 n hn Z Λ s (LatticeSymm.signedPerm σ η) V b.1 b.2 : G.carrier) :
      GLN) : Mat) - 1‖ ≤ εb
  /-- `U^r_0 ∈ 𝔘_Z(α)`. -/
  mem_regularFields : ∀ σ η, P.boxMinimiser 𝔱 n hn Z Λ s (LatticeSymm.signedPerm σ η) V ∈
    regularFields (P.freeSeq n hn Z) Z P.hG α
  /-- The configurations `U^r_0` for different `r` are gauge transforms of each other. -/
  gauge : ∀ σ η σ' η', ∃ u : Site C.size → G.carrier,
    P.boxMinimiser 𝔱 n hn Z Λ s (LatticeSymm.signedPerm σ' η') V =
      (P.boxMinimiser 𝔱 n hn Z Λ s (LatticeSymm.signedPerm σ η) V).gauge u

variable {P 𝔱 n hn Z Λ s} {V : GField G (C.cellNum n)} {εp εb α : ℝ}

/-- **Under the conclusion of `prop:box-general`(i), `V^r_Λ` is defined for every `r`**
(`HasBoxBackground`), for `Λ` whose points of `T^{(n)}` form a box shorter than the torus: the
critical orbit has exactly one element equal to `1` on `G_r`, by the remark after
`def:box-background` (`HasFreeCriticalOrbit.hasBoxBackground_of_eq_box`).

For a pair of regions of `prop:free-data` the hypotheses `hℓ`, `hbox` (the points of `Λ` form a
box shorter than the torus) hold, and `BoxBackgroundProperty.hasBoxBackground_of_isFreeDataRegion`
(`Core/TreatedBoxRegion.lean`) gives the conclusion for every isometry `r`; at the box `Λ_X` of
the 𝐑-operation the pair is one by `Label.IsSmallOld.isFreeDataRegion`. -/
theorem BoxBackgroundProperty.hasBoxBackground
    (H : P.BoxBackgroundProperty 𝔱 n hn Z Λ s V εp εb α) {x₀ : Site (C.cellNum n)}
    {ℓv : Fin 4 → ℕ} (hℓ : ∀ μ, ℓv μ < C.cellNum n)
    (hbox : (C.cells n hn).pointsIn Λ = Cubes.box x₀ ℓv) (σ : Equiv.Perm (Fin 4))
    (η : Fin 4 → Bool) : P.HasBoxBackground 𝔱 n hn Z Λ s (LatticeSymm.signedPerm σ η) V :=
  H.orbit.hasBoxBackground_of_eq_box hℓ hbox

/-- **The conclusion of `prop:box-general`(i) depends only on the outer field** (Core,
the last step of `prop:box-background`(i)). For a box shorter than the torus the orbit
determines the background for every signed permutation, so all bounds transfer unchanged. -/
theorem BoxBackgroundProperty.of_mem_extensions
    (H : P.BoxBackgroundProperty 𝔱 n hn Z Λ s V εp εb α) {x₀ : Site (C.cellNum n)}
    {ℓv : Fin 4 → ℕ} (hℓ : ∀ μ, ℓv μ < C.cellNum n)
    (hbox : (C.cells n hn).pointsIn Λ = Cubes.box x₀ ℓv)
    {W : GField G (C.cellNum n)} (he : W ∈ GField.extensions (C.bondsMeeting n hn Λ) V) :
    P.BoxBackgroundProperty 𝔱 n hn Z Λ s W εp εb α := by
  have bg (σ η) := boxBackground_eq_of_mem_extensions (H.hasBoxBackground hℓ hbox σ η) he
  have cfg (σ η) := boxMinimiser_eq_of_mem_extensions (H.hasBoxBackground hℓ hbox σ η) he
  exact {
    orbit := (hasFreeCriticalOrbit_iff_of_mem_extensions he).2 H.orbit
    mem_criticalSet := fun σ η ↦ by
      rw [bg, freeCriticalSet_eq_of_mem_extensions he]
      exact H.mem_criticalSet σ η
    eq_one := fun σ η ↦ by rw [bg]; exact H.eq_one σ η
    plaqSmallOn := fun σ η ↦ by rw [bg]; exact H.plaqSmallOn σ η
    norm_sub_one_le := fun σ η ↦ by rw [bg]; exact H.norm_sub_one_le σ η
    mem_regularFields := fun σ η ↦ by rw [cfg]; exact H.mem_regularFields σ η
    gauge := fun σ η σ' η' ↦ by rw [cfg, cfg]; exact H.gauge σ η σ' η' }

/-- **`prop:box-general`(i) from `prop:free-data`** (Core, the proof of `prop:box-general`(i)), for
a pair of regions `Z ⊃ Λ` with `Z` a union of cells of the order `n` and the points of `T^{(n)}`
in `Λ` a box shorter than the torus with at most `ℓ` points on a side, at numbers `a^v_0`, `a^v_1`,
`B₃` at which `thm:minimiser` holds on `Z` (`MinimalOrbit`).  Where the conclusion of
`prop:free-data` holds with the bound `ε_p = B₈ M⁶ ε` of the plaquettes of the critical orbit:

* the orbit has exactly one element `V^r_Λ` equal to `1` on `G_r`
  (`HasFreeCriticalOrbit.hasBoxBackground_of_eq_box`), with plaquettes in `Z` at most `ε_p`;
* `‖V^r_Λ(b) - 1‖ ≤ 3√N ℓ ε_p` on the bonds in `Λ`, by `lem:box-gauges`(i) in the coordinates of
  `r` (`GField.norm_sub_one_le_of_eq_one_on_gaugeTree`);
* the data of `U^r_0` are averages of the straight extension of `V^r_Λ`, hence regular with the
  constant `ε_p`, and `U^r_0 ∈ 𝔘_Z(B₃ ε_p)` by `thm:minimiser`(i)
  (`freeMinimiser_mem_regularFields`);
* the `V^r_Λ` for different `r` are gauge transforms of each other, being in one orbit, and so are
  the `U^r_0`, by `lem:problem-covariance` and the uniqueness (`exists_freeMinimiser_smul_eq`). -/
theorem FreeDataProperty.boxBackgroundProperty {Ve : GField G (C.cellNum n)} {ε B₈ B₃ : ℝ}
    (H : P.FreeDataProperty 𝔱 n hn Z Λ V Ve ε s B₈)
    (hO : MinimalOrbit P.hr (P.freeSeq n hn Z) Z P.hG P.a₀v P.a₁v B₃) (hB₃ : 0 ≤ B₃)
    (ha : 0 ≤ P.a₁v) (hε : 0 ≤ B₈ * (C.M : ℝ) ^ 6 * ε) (hZ : (C.cells n hn).IsUnion Z)
    (hΛ : Λ ⊆ Z) {x₀ : Site (C.cellNum n)} {ℓv : Fin 4 → ℕ} {ℓ : ℕ}
    (hℓ : ∀ μ, ℓv μ < C.cellNum n) (hℓ' : ∀ μ, ℓv μ ≤ ℓ)
    (hbox : (C.cells n hn).pointsIn Λ = Cubes.box x₀ ℓv) :
    P.BoxBackgroundProperty 𝔱 n hn Z Λ s V (B₈ * (C.M : ℝ) ^ 6 * ε)
      (3 * Real.sqrt N * ℓ * (B₈ * (C.M : ℝ) ^ 6 * ε)) (B₃ * (B₈ * (C.M : ℝ) ^ 6 * ε)) := by
  have hbg (σ η) : P.HasBoxBackground 𝔱 n hn Z Λ s (LatticeSymm.signedPerm σ η) V :=
    H.orbit.hasBoxBackground_of_eq_box hℓ hbox
  have hcrit (σ η) := (boxBackground_spec (hbg σ η)).1
  have hone (σ η) := (boxBackground_spec (hbg σ η)).2
  have hplaq (σ η) := H.plaqSmallOn _ (hcrit σ η)
  have hdef (σ η) := H.isFreeDefined _ (hcrit σ η).1
  refine ⟨H.orbit, hcrit, hone, hplaq, fun σ η b hb ↦ ?_, fun σ η ↦ ?_, fun σ η σ' η' ↦ ?_⟩
  · refine GField.norm_sub_one_le_of_eq_one_on_gaugeTree _ hℓ hℓ' hε (fun p hp ↦ ?_)
      (hbox ▸ hone σ η) (hbox ▸ Scales.mem_bondsWithin_iff_mem_bondsIn.1 hb)
    exact hplaq σ η p (plaquettesIn_mono (hbox ▸ CubeGrid.pointsIn_mono hΛ) hp)
  · exact freeMinimiser_mem_regularFields hO hB₃ ha (hdef σ η) (hplaq σ η) hε hZ
  · obtain ⟨W, hW⟩ := H.orbit
    obtain ⟨u₁, -, hu₁⟩ := Scales.mem_boxOrbit_iff.1 (hW ▸ hcrit σ η)
    obtain ⟨u₂, -, hu₂⟩ := Scales.mem_boxOrbit_iff.1 (hW ▸ hcrit σ' η')
    have hu : (u₂ * u₁⁻¹) • P.boxBackground 𝔱 n hn Z Λ s (LatticeSymm.signedPerm σ η) V =
        P.boxBackground 𝔱 n hn Z Λ s (LatticeSymm.signedPerm σ' η') V := by
      rw [← hu₁, ← hu₂, smul_smul, inv_mul_cancel_right]
    have hd' := hdef σ' η'
    rw [← hu] at hd'
    obtain ⟨w, hw⟩ := exists_freeMinimiser_smul_eq hO ha _ (hdef σ η) hd'
    exact ⟨w, by rw [boxMinimiser, boxMinimiser, ← hu, hw]⟩

end CubeTestParams

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-- **The numbers `c₁₀ > 0`, `C₁₄` of `prop:box-general`** (Core) at the numbers `K` of
`thm:minimiser`, the block size `M_c = L^{eMc}` of the minimal sequences and the numbers `c₉`, `B₈`
of `prop:free-data`: for every small and old component `X` of a label of the order `n`, every
`ε > 0` with `M^{16} ε ≤ 5 c₁₀` and `M^5 R_n ε ≤ 5 c₁₀`, and every field `V` of `T^{(n)}` whose
plaquettes in `X` are at most `ε`, the critical orbit of `prop:free-data` for the outer field
of `V`, with `Z = X` and `Λ = Λ_X`, exists, and `V^r_Λ`, `U^r_0` satisfy
`|V^r_Λ(∂p') - 1| ≤ B₈ M⁶ ε` in `X`, `‖V^r_Λ(b) - 1‖ ≤ C₁₄ M⁷ ε / 5` on the bonds in `Λ_X`,
`U^r_0 ∈ 𝔘_X(B₃ B₈ M⁶ ε)`, and the `U^r_0` are gauge transforms of each other
(`CubeTestParams.BoxBackgroundProperty`). -/
structure MinimiserConstants.IsBoxGeneralConstants {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L)
    (hr : G.IsLogRadius r) (hG : G.LieInput) (eMc : ℕ) (c₉ B₈ c₁₀ C₁₄ : ℝ) : Prop where
  pos : 0 < c₁₀
  property : ∀ (C : CubeSystem), C.L = L → ∀ (heMc : eMc ≤ C.mT), eMc ≤ C.eM₂ →
    ∀ (𝔱 : TransportRule G C.toScales) (n : ℕ) (ℓ : Label C n) (Q : OperationParams)
      (X : Finset (C.pi n ℓ.ord_le).Idx), ℓ.IsSmallOld Q X →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀ → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀ →
      ∀ V : GField G (C.cellNum n),
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
      (K.cubeTestParams hr hG C eMc heMc).BoxBackgroundProperty 𝔱 n ℓ.ord_le
        ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox Q X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) V
        (B₈ * (C.M : ℝ) ^ 6 * ε) (C₁₄ * (C.M : ℝ) ^ 7 * ε / 5) (K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε)

/-- **`prop:box-general`(i)** (Core, the background of the box at a regular outer field).  Let `K`
be numbers of `thm:minimiser` at which its conclusion holds, `M_c` a block size of the minimal
sequences, and `c₉`, `B₈` numbers of `prop:free-data` for them (`IsFreeDataConstants`).  There
are numbers `c₁₀ > 0` and `C₁₄` of the proposition (`MinimiserConstants.IsBoxGeneralConstants`).

The proof is the Core's: `(X, Λ_X)` is a pair of regions of `prop:free-data`
(`Label.IsSmallOld.isFreeDataRegion`), whose smallness holds for `c₁₀ = c₉ / (5 B₈)` (the Core's
`c_box / (5 B₈)`; our `c₉` plays `c_box`), and `Λ_X`
has at most `100 M` points of `T^{(n)}` on a side
(`CubeSystem.IsFreeDataRegion.exists_pointsIn_eq_box_le`), so that
`CubeTestParams.FreeDataProperty.boxBackgroundProperty` gives the conclusion with
`3√N · 100 M · B₈ M⁶ ε = C₁₄ M⁷ ε / 5` for `C₁₄ = 1500 √N B₈`.

The Core's `c₁₀` depends on `L`, `G` and `a_⋆`, and `C₁₄` on `L` and `G`; the part (i) does not
use `a_⋆`, and of the Core's `c₁₀` (a minimum of four numbers) and `C₁₄` (a maximum of two) it uses
`c₁₀ ≤ c_box / (5 B₈)` and `C₁₄ ≥ 1500 √N B₈` only. The term `c₂ / 3` serves the proof of
`prop:box-background`(i), where we can instead use `K.a₀v_le_regAvgSmallConst`. The parts (ii)
(`⟨δA, J(U^r_0)⟩ = 0`) and (iii) (the Landau gauge `𝔸₀` of
`U^r_0` in the box) are not stated here: they need the current `J`, the linear averages at
`U^r_0`, and the function `ℋ` of `thm:background-field` on a support. -/
theorem box_general {r : ℝ} [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (K : MinimiserConstants G r L)
    (hK : K.IsMinimalOrbit hr hG) (eMc : ℕ) (hMc : K.R₂ * K.M₁ ≤ L ^ eMc) {c₉ B₈ : ℝ}
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) :
    ∃ c₁₀ C₁₄ : ℝ, K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ := by
  have hc₉ := hc.pos
  have hB₈ : 0 < B₈ := zero_lt_one.trans_le hc.one_le
  have h5c : 5 * (c₉ / (5 * B₈)) = c₉ / B₈ := by field_simp
  refine ⟨c₉ / (5 * B₈), 1500 * Real.sqrt N * B₈, div_pos hc₉ (by positivity), ?_⟩
  intro C hL heMc hM₂ 𝔱 n ℓ Q X hX ε hε h16 h5 V hV
  rw [h5c] at h16 h5
  have hR := hX.isFreeDataRegion
  obtain ⟨x₀, ℓv, hℓ, hℓ100, hbox⟩ := hR.exists_pointsIn_eq_box_le
  have H := hc.property C hL heMc hM₂ 𝔱 n ℓ.ord_le hX.one_le _ _ hR V V ε
    (GField.self_mem_extensions _ V) hV
    (by
      calc B₈ * (C.M : ℝ) ^ 16 * ε = B₈ * ((C.M : ℝ) ^ 16 * ε) := by ring
        _ ≤ B₈ * (c₉ / B₈) := mul_le_mul_of_nonneg_left h16 hB₈.le
        _ = c₉ := mul_div_cancel₀ _ hB₈.ne')
    (h5.trans (div_le_self hc₉.le hc.one_le))
  have hO := hK.minimalOrbit_freeSeq (heMc := heMc) hL (hL ▸ hMc) hM₂
    ((C.pi n ℓ.ord_le).isUnion_unionSites X)
  have key := H.boxBackgroundProperty hO K.B₃_nonneg K.a₁v_pos.le (by positivity)
    (hX.isUnion_r.of_dvd (C.cells_side_dvd_r _)) hR.subset hℓ hℓ100 hbox
  convert key using 1
  · push_cast
    ring
  · ring

end WilsonLoop

end CoreLean
