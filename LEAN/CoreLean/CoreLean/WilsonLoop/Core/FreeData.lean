module

public import CoreLean.WilsonLoop.Core.AxialMinimiser
public import CoreLean.WilsonLoop.Core.Minimiser
public import CoreLean.WilsonLoop.Core.SmallOldComponents
public import CoreLean.WilsonLoop.Lattice.FieldVariation

@[expose] public section

/-!
# The minimiser with free data

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:r-operation`)
integrates out the field of a small and old component about the configuration of least action in
which the field of the last scale is prescribed outside a box and free inside it
(`sec:free-data`).  This file defines that configuration, the extensions of an outer field into a
box, and the critical points among them, and states `prop:free-data`.

## The definitions of the Core

Let `1 ≤ n ≤ k` and `Z` a union of cubes of `𝗋_n`.  For a gauge field `V_n` on the bonds of
`T^{(n)}` in `Z`, `U_{n,Z}(V_n)` is the minimal configuration, on the support `Z` and in the axial
gauge, of the minimal sequence of `Z` of the order `n` for the data `M^i(Q^{s*}_n V_n)` on the
layer `i`, as in `def:cube-minimiser`; it is defined when these data are regular with a constant
`ε ≤ a^v_1`.  For a box `Λ ⊂ Z`, `𝖻_Λ` is the set of the positive bonds of `T^{(n)}` with an end
in `Λ` and `𝗀_Λ ⊂ 𝖻_Λ` the set of the bonds `(x - a_n e_0, x)`, `x ∈ Λ`.  An extension of the
outer field to `𝖻_Λ` is *small* if its plaquettes in `Z` are at most `c₉ M^{-10}`.
`prop:free-data`: among the small extensions the critical points of `V ↦ A_Z(U_{n,Z}(V))` form one
orbit of the gauge transformations of the points of `T^{(n)}` in `Λ`, and they are its minima.

## Main definitions

* `CoreLean.WilsonLoop.CubeTestParams.freeSeq`: the minimal sequence of the order `n` of `Z`.
* `CoreLean.WilsonLoop.CubeTestParams.IsFreeDefined`, `CubeTestParams.freeMinimiser`:
  `U_{n,Z}(V_n)` is defined, and `U_{n,Z}(V_n)` (the junk value `1` where it is not).
* `CoreLean.WilsonLoop.CubeTestParams.freeAction`: `V ↦ A_Z(U_{n,Z}(V))`.
* `CoreLean.WilsonLoop.CubeTestParams.IsFreeMinimiserContinuous`: the set where `U_{n,Z}` is
  defined is closed, and the plaquette deviations of `U_{n,Z}` are continuous on it.
* `CoreLean.WilsonLoop.Scales.entryBonds`: `𝗀_Λ`; `𝖻_Λ` is `Scales.bondsMeeting`.
* `CoreLean.WilsonLoop.Scales.outerBonds`: the bonds of `T^{(n)}` in `Z` with no end in `Λ`.
* `CoreLean.WilsonLoop.Scales.PlaqSmallOn`: the plaquettes of `T^{(n)}` in `Z` are at most `s`.
* `CoreLean.WilsonLoop.Scales.boxGauges`, `Scales.boxOrbit`: the gauge transformations of the
  points of `T^{(n)}` in `Λ`, and the orbit of a field under them.
* `CoreLean.WilsonLoop.Scales.smallExtensions`: the small extensions of an outer field into `Λ`.
* `CoreLean.WilsonLoop.CubeTestParams.freeCriticalSet`, `CubeTestParams.freeMinSet`: the small
  extensions which are critical points of `V ↦ A_Z(U_{n,Z}(V))`, and those which are its minima.
* `CoreLean.WilsonLoop.CubeTestParams.criticalSmallSet`: the critical `s`-small fields.
* `CoreLean.WilsonLoop.CubeTestParams.HasFreeCriticalOrbit`: the critical orbit exists.
* `CoreLean.WilsonLoop.CubeSystem.IsFreeDataRegion`: the regions `Z ⊃ Λ` of `prop:free-data`.
* `CoreLean.WilsonLoop.CubeTestParams.FreeDataProperty`: the conclusions (i)–(iii) of
  `prop:free-data` at given numbers.
* `CoreLean.WilsonLoop.MinimiserConstants.IsFreeDataConstants`: the numbers `c₉`, `B₈` of
  `prop:free-data`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsCriticalClosedConstants`: the numbers `c₉` at which the
  critical `s`-small fields form a closed set for `s ≤ c₉ M^{-10}`.

## Main statements

* `CoreLean.WilsonLoop.CubeTestParams.freeMinimiser_spec`, `measurable_freeMinimiser`: where it
  is defined `U_{n,Z}` is minimal and in the axial gauge; it is a Borel function of the field.
* `CoreLean.WilsonLoop.CubeTestParams.isFreeMinimiserContinuous` (sorried): `U_{n,Z}` is
  continuous up to gauge where it is defined, under the conclusion of `thm:minimiser` on `Z`.
* `CoreLean.WilsonLoop.Scales.isClosed_setOf_plaqSmallOn`, `Scales.boxGauges_smul_of_notMem`,
  `Scales.isClosed_smallExtensions`.
* `CoreLean.WilsonLoop.free_data`: `prop:free-data` (sorried): its numbers `c₉`, `B₈` exist.
* `CoreLean.WilsonLoop.exists_isFreeDataConstants_isCriticalClosedConstants` (sorried): they can
  be chosen so that the critical small fields form a closed set (from `lem:data-action`(i)).

## Implementation notes

* **The field `V_n` is a gauge field on all of `T^{(n)}`.**  The data `M^i(Q^{s*}_n V_n)` on the
  layers of the minimal sequence of `Z` read `V_n` on the bonds of `T^{(n)}` which meet `Z` only,
  as for the plaquette tests (`CubeProblem.lean`).  An *extension* of `V_n` is a field which agrees
  with `V_n` off `𝖻_Λ` (`GField.extensions`), and the orbit of the critical extensions is an orbit
  of fields.
* **Critical points** (`GField.IsCriticalOn`) are the fields at which the derivative of
  `t ↦ F(e^{itB}V)` exists and vanishes at `t = 0` for every `B` on `𝖻_Λ` with values in `𝔤`.
  The function `V ↦ A_Z(U_{n,Z}(V))` is read on all the small extensions; that `U_{n,Z}` is defined
  at each of them is a conclusion of the proposition (`FreeDataProperty.isFreeDefined`, from
  `lem:data-action`(i) in the Core's proof).
* **The box does not wrap around the torus.**  `CubeSystem.IsFreeDataRegion` asks that `Z` lie
  in a box with sides shorter than the torus (`CubeSystem.IsFreeDataRegion.inShortBox`); the note
  at that field says why (ledger #481, tentative).
* **The constants.**  The smallness `c₉ M^{-10}` of the extensions is a parameter `s` of the
  definitions; `free_data` chooses `c₉` and `B₈` for every system of numbers `K` of
  `thm:minimiser` and every block size `M_c` of the minimal sequences with `R₂ M₁ ≤ M_c ≤ M₂`
  (the Core fixes both as functions of `L` and `G`).
* **The group.**  `CubeTestParams.measurable_freeMinimiser` does not assume the group connected;
  the sorried statements, and the statements derived from them (`free_data`), keep the Core's
  compact connected group (`sec:group`), as the typeclass `[ConnectedSpace G.carrier]`.

## References

* Core, `sec:free-data`, `prop:free-data`, `def:cube-minimiser`, `def:minimal-sequence`,
  `thm:minimiser`, `thm:support`, `def:axial-gauge`, `lem:data-action`, `lem:cube-gauge`.
-/

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The minimiser with free data -/

namespace CubeTestParams

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (P : CubeTestParams C G)
  (𝔱 : TransportRule G C.toScales) (n : ℕ) (hn : n ≤ C.k) (Z : Finset (Site C.size))

/-- The minimal sequence of the order `n` of a set `Z` of fine sites (Core,
`def:minimal-sequence`), with the block size `M_c = L^{eMc}` and the distance `M₁` of the numbers
`P` of the plaquette tests. -/
abbrev freeSeq : DomainSeq C.toScales P.eMc P.heMc 27 :=
  minimalSeq C.toScales P.eMc P.M₁ Z P.heMc n hn

/-- **`U_{n,Z}(V_n)` is defined** (Core, `sec:free-data`, as in `def:cube-minimiser`(ii)): the
data `M^i(Q^{s*}_n V_n)` on the layers of the minimal sequence of `Z` of the order `n` are regular
on `Z` with the constant `a^v_1`, and a minimal field for them in the axial gauge exists
(`IsAxialMinimiserDefined`). -/
abbrev IsFreeDefined (V : GField G (C.cellNum n)) : Prop :=
  IsAxialMinimiserDefined P.hr (P.freeSeq n hn Z) Z P.hG 𝔱 P.a₀v P.a₁v (cubeData C P.hr n hn V)

/-- **The minimiser with free data `U_{n,Z}(V_n)`** (Core, `sec:free-data`): the minimal
configuration on the support `Z`, in the axial gauge for the rule `𝔱`, of the minimal sequence of
`Z` of the order `n` for the data `M^i(Q^{s*}_n V_n)` (`cubeData`), as in
`def:cube-minimiser`(ii); the junk value `1` where it is not defined (`IsFreeDefined`). -/
def freeMinimiser (V : GField G (C.cellNum n)) : SupportField G Z :=
  axialMinimiser P.hr (P.freeSeq n hn Z) Z P.hG 𝔱 P.a₀v P.a₁v (cubeData C P.hr n hn V)

/-- **The least action as a function of the field**, `V ↦ A_Z(U_{n,Z}(V))` (Core,
`prop:free-data`(i)). -/
def freeAction (V : GField G (C.cellNum n)) : ℝ :=
  (P.freeMinimiser 𝔱 n hn Z V).action

variable {P 𝔱 n hn Z} {V : GField G (C.cellNum n)}

/-- Where it is defined, `U_{n,Z}(V_n)` is minimal and in the axial gauge. -/
theorem freeMinimiser_spec (h : P.IsFreeDefined 𝔱 n hn Z V) :
    IsMinimal P.hr (P.freeSeq n hn Z) Z P.hG P.a₀v (cubeData C P.hr n hn V)
        (P.freeMinimiser 𝔱 n hn Z V) ∧
      (P.freeSeq n hn Z).IsAxialGaugeOn Z 𝔱 P.hr (cubeData C P.hr n hn V)
        (P.freeMinimiser 𝔱 n hn Z V) :=
  axialMinimiser_spec h.1 h.2

/-- Where it is not defined, `U_{n,Z}(V_n)` is the junk value `1`. -/
theorem freeMinimiser_of_not_isFreeDefined (h : ¬P.IsFreeDefined 𝔱 n hn Z V) :
    P.freeMinimiser 𝔱 n hn Z V = 1 :=
  axialMinimiser_of_not h

variable (P 𝔱 n hn Z) in
/-- **`U_{n,Z}` is a Borel function of the field** (implicit in the Core), under the hypotheses of
`measurable_axialMinimiser`: the conclusion `MinimalOrbit` of `thm:minimiser` on `Z`, `Z` a
support of the sequence, and the constraint sets in the domain of the averages. -/
theorem measurable_freeMinimiser (hRM : 2 * C.L ≤ 27 * C.L ^ P.eMc)
    (hWL : (P.freeSeq n hn Z).ContainsLayerBlocks Z) (hW : (P.freeSeq n hn Z).ContainsΩOneBonds Z)
    {B₃ : ℝ} (H : MinimalOrbit P.hr (P.freeSeq n hn Z) Z P.hG P.a₀v P.a₁v B₃) (ha₁ : 0 ≤ P.a₁v)
    (hO : ∀ V, constraintSet P.hr (P.freeSeq n hn Z) Z P.hG P.a₀v V ⊆
      avgDomainOn P.hr (P.freeSeq n hn Z) Z V) :
    Measurable (P.freeMinimiser 𝔱 n hn Z) :=
  (measurable_axialMinimiser hRM hWL hW H ha₁ hO).comp
    (measurable_pi_iff.2 (measurable_cubeData C P.hr n hn))

variable (P 𝔱 n hn Z) in
/-- **`U_{n,Z}` is continuous up to gauge where it is defined** (Core, `thm:minimiser`, the
background being "a continuous function of the data where it is defined", l.14979 in the proof of
`lem:step-term`): the fields at which `U_{n,Z}` is defined form a closed set, and on it the
plaquette deviations `|U_{n,Z}(V)(∂p) - 1|`, which do not depend on the choice of the minimiser in
its gauge orbit, are continuous functions of the field.  This is what the tests of the box need
to be Borel (`lowerSemicontinuous_boxTest`). -/
structure IsFreeMinimiserContinuous : Prop where
  /-- The fields at which `U_{n,Z}` is defined form a closed set. -/
  isClosed : IsClosed {V | P.IsFreeDefined 𝔱 n hn Z V}
  /-- The plaquette deviations of `U_{n,Z}` are continuous where it is defined. -/
  continuousOn_plaqDev : ∀ p, ContinuousOn
    (fun V ↦ plaqDev ((P.freeMinimiser 𝔱 n hn Z V).extend 1) p) {V | P.IsFreeDefined 𝔱 n hn Z V}

variable (P 𝔱 n hn Z) in
/-- **`U_{n,Z}` is continuous up to gauge where it is defined** (Core, `thm:minimiser`, l.14979),
under the hypotheses of `measurable_freeMinimiser`: the conclusion `MinimalOrbit` of
`thm:minimiser` on `Z`, which makes the minimal configuration unique up to gauge where the data
are regular, so that its gauge invariant plaquette deviations are determined by the data and, the
minimisers forming a closed graph over a compact set, depend continuously on them. -/
theorem isFreeMinimiserContinuous [NeZero N] [ConnectedSpace G.carrier]
    (hRM : 2 * C.L ≤ 27 * C.L ^ P.eMc)
    (hWL : (P.freeSeq n hn Z).ContainsLayerBlocks Z) (hW : (P.freeSeq n hn Z).ContainsΩOneBonds Z)
    {B₃ : ℝ} (H : MinimalOrbit P.hr (P.freeSeq n hn Z) Z P.hG P.a₀v P.a₁v B₃) (ha₁ : 0 ≤ P.a₁v)
    (hO : ∀ V, constraintSet P.hr (P.freeSeq n hn Z) Z P.hG P.a₀v V ⊆
      avgDomainOn P.hr (P.freeSeq n hn Z) Z V) :
    P.IsFreeMinimiserContinuous 𝔱 n hn Z := by
  sorry

/-- Where `U_{n,Z}` is defined and continuous up to gauge, its plaquette value
`(a_n/a₀)² sup_{p ⊂ T} |U_{n,Z}(V)(∂p) - 1|` is a continuous function of the field. -/
theorem IsFreeMinimiserContinuous.continuousOn_plaqValue (h : P.IsFreeMinimiserContinuous 𝔱 n hn Z)
    (T : Finset (Site C.size)) :
    ContinuousOn (fun V ↦ C.plaqValue n T (P.freeMinimiser 𝔱 n hn Z V))
      {V | P.IsFreeDefined 𝔱 n hn Z V} :=
  continuousOn_const.mul <| NNReal.continuous_coe.comp_continuousOn <|
    ContinuousOn.finset_sup_apply fun p _ ↦ h.continuousOn_plaqDev p

end CubeTestParams

/-! ### Bonds and plaquettes of a box of `T^{(n)}` -/

namespace Scales

variable (S : Scales) (n : ℕ) (hn : n ≤ S.k)

/-- **The set `𝗀_Λ`** (Core, `prop:free-data`): the positive bonds `(x - a_n e_0, x)` of
`T^{(n)}` with `x ∈ Λ`, the points of `T^{(n)}` being the centres of their cells. -/
def entryBonds (Λ : Finset (Site S.size)) : Finset (Fin 4 × Site (S.cellNum n)) :=
  univ.filter fun b ↦ b.1 = 0 ∧ (S.cells n hn).centre (b.2 + unit _ 0) ∈ Λ

/-- The positive bonds of `T^{(n)}` in `Z` with no end in `Λ`, which carry the outer field of
`prop:free-data`(iii). -/
def outerBonds (Z Λ : Finset (Site S.size)) : Finset (Fin 4 × Site (S.cellNum n)) :=
  S.bondsWithin n hn Z \ S.bondsMeeting n hn Λ

variable {S n hn}

/-- A bond is in `𝗀_Λ` iff it points in the direction `0` and ends at a point of `Λ`. -/
theorem mem_entryBonds {Λ : Finset (Site S.size)} {b : Fin 4 × Site (S.cellNum n)} :
    b ∈ S.entryBonds n hn Λ ↔ b.1 = 0 ∧ (S.cells n hn).centre (b.2 + unit _ 0) ∈ Λ := by
  simp [entryBonds]

/-- `𝗀_Λ ⊂ 𝖻_Λ`. -/
theorem entryBonds_subset_bondsMeeting (Λ : Finset (Site S.size)) :
    S.entryBonds n hn Λ ⊆ S.bondsMeeting n hn Λ := fun b hb ↦ by
  obtain ⟨h0, hΛ⟩ := mem_entryBonds.1 hb
  exact mem_bondsMeeting.2 (Or.inr (h0 ▸ hΛ))

/-- The outer bonds are the bonds in `Z` which are not in `𝖻_Λ`. -/
theorem mem_outerBonds {Z Λ : Finset (Site S.size)} {b : Fin 4 × Site (S.cellNum n)} :
    b ∈ S.outerBonds n hn Z Λ ↔ b ∈ S.bondsWithin n hn Z ∧ b ∉ S.bondsMeeting n hn Λ :=
  Finset.mem_sdiff

/-- The outer bonds are not in `𝖻_Λ`. -/
theorem disjoint_outerBonds_bondsMeeting (Z Λ : Finset (Site S.size)) :
    Disjoint (S.outerBonds n hn Z Λ) (S.bondsMeeting n hn Λ) :=
  Finset.sdiff_disjoint

/-- A bond not in `𝖻_Λ` has no end among the points of `T^{(n)}` in `Λ`. -/
theorem notMem_pointsIn_of_notMem_bondsMeeting {Λ : Finset (Site S.size)}
    {b : Fin 4 × Site (S.cellNum n)} (hb : b ∉ S.bondsMeeting n hn Λ) :
    b.2 ∉ (↑((S.cells n hn).pointsIn Λ) : Set (S.cells n hn).Idx) ∧
      b.2 + unit _ b.1 ∉ (↑((S.cells n hn).pointsIn Λ) : Set (S.cells n hn).Idx) := by
  rw [mem_bondsMeeting, not_or] at hb
  exact ⟨fun h ↦ hb.1 (CubeGrid.mem_pointsIn.1 (Finset.mem_coe.1 h)),
    fun h ↦ hb.2 (CubeGrid.mem_pointsIn.1 (Finset.mem_coe.1 h))⟩

variable (S n hn) {G : GaugeGroup N}

/-- **The plaquettes of `T^{(n)}` in `Z` are at most `s`** (Core, `prop:free-data`):
`|V(∂p') - 1| ≤ s` for the positive plaquettes `p'` of `T^{(n)}` whose corners are points of
`T^{(n)}` in `Z`. -/
def PlaqSmallOn (Z : Finset (Site S.size)) (s : ℝ) (V : GField G (S.cellNum n)) : Prop :=
  ∀ p ∈ plaquettesIn ((S.cells n hn).pointsIn Z), (plaqDev V p : ℝ) ≤ s

/-- The fields whose plaquettes in `Z` are at most `s` form a closed set. -/
theorem isClosed_setOf_plaqSmallOn (Z : Finset (Site S.size)) (s : ℝ) :
    IsClosed {V : GField G (S.cellNum n) | S.PlaqSmallOn n hn Z s V} := by
  simp only [PlaqSmallOn, Set.ofPred_forall]
  exact isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦
    isClosed_le (NNReal.continuous_coe.comp (continuous_plaqDev p)) continuous_const

variable {S n hn}

/-- A bound on the plaquettes in `Z` holds for every larger bound. -/
theorem PlaqSmallOn.mono {Z : Finset (Site S.size)} {s s' : ℝ} {V : GField G (S.cellNum n)}
    (h : S.PlaqSmallOn n hn Z s V) (hs : s ≤ s') : S.PlaqSmallOn n hn Z s' V :=
  fun p hp ↦ (h p hp).trans hs

/-- The corners of a plaquette of `T^{(n)}` are points of `T^{(n)}` in `Z` if and only if, as fine
sites, they lie in `Z`. -/
theorem plaqCorners_subset_pointsIn_iff {Z : Finset (Site S.size)}
    {p : Site (S.cellNum n) × Fin 4 × Fin 4} :
    plaqCorners p.1 p.2.1 p.2.2 ⊆ (S.cells n hn).pointsIn Z ↔
      DomainSeq.plaqCornerSites n hn p ⊆ Z := by
  simp only [DomainSeq.plaqCornerSites, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact plaqCorners_subset_iff.trans (and_congr CubeGrid.mem_pointsIn
    (and_congr CubeGrid.mem_pointsIn (and_congr CubeGrid.mem_pointsIn CubeGrid.mem_pointsIn)))

/-- The plaquettes of `T^{(n)}` in `Z` are those whose corners, as fine sites, lie in `Z`. -/
theorem plaqSmallOn_iff {Z : Finset (Site S.size)} {s : ℝ} {V : GField G (S.cellNum n)} :
    S.PlaqSmallOn n hn Z s V ↔ ∀ p : Site (S.cellNum n) × Fin 4 × Fin 4, p.2.1 < p.2.2 →
      DomainSeq.plaqCornerSites n hn p ⊆ Z → (plaqDev V p : ℝ) ≤ s := by
  refine forall_congr' fun p ↦ ?_
  rw [mem_plaquettesIn, and_imp]
  exact imp_congr_right fun _ ↦ imp_congr plaqCorners_subset_pointsIn_iff Iff.rfl

/-! ### The gauge transformations of the points of a box -/

variable (S n hn G)

/-- **The gauge transformations of the points of `T^{(n)}` in `Λ`** (Core, `prop:free-data`(i)):
the gauge transformations of `T^{(n)}` which are `1` at the points whose cell centre is not in
`Λ`. -/
abbrev boxGauges (Λ : Finset (Site S.size)) : Subgroup (GaugeTransform G.carrier (S.cellNum n)) :=
  GaugeTransform.trivialOff (↑((S.cells n hn).pointsIn Λ) : Set (S.cells n hn).Idx)

/-- **The orbit of a field under the gauge transformations of the points of `Λ`** (Core,
`prop:free-data`(i)). -/
abbrev boxOrbit (Λ : Finset (Site S.size)) (W : GField G (S.cellNum n)) :
    Set (GField G (S.cellNum n)) :=
  MulAction.orbit (S.boxGauges n hn G Λ) W

variable {S n hn G}

/-- A gauge transformation of the points of `Λ` is `1` at the points whose cell centre is not in
`Λ`. -/
theorem mem_boxGauges {Λ : Finset (Site S.size)} {u : GaugeTransform G.carrier (S.cellNum n)} :
    u ∈ S.boxGauges n hn G Λ ↔ ∀ y, (S.cells n hn).centre y ∉ Λ → u y = 1 :=
  GaugeTransform.mem_trivialOff.trans <| forall_congr' fun _ ↦
    imp_congr_left (not_congr (Finset.mem_coe.trans CubeGrid.mem_pointsIn))

/-- A gauge transformation of the points of `Λ` does not change a field off `𝖻_Λ`. -/
theorem boxGauges_smul_of_notMem {Λ : Finset (Site S.size)}
    {u : GaugeTransform G.carrier (S.cellNum n)} (hu : u ∈ S.boxGauges n hn G Λ)
    (V : GField G (S.cellNum n)) {b : Fin 4 × Site (S.cellNum n)}
    (hb : b ∉ S.bondsMeeting n hn Λ) : (u • V) b.1 b.2 = V b.1 b.2 :=
  GaugeTransform.smul_apply_of_mem_trivialOff hu V (notMem_pointsIn_of_notMem_bondsMeeting hb).1
    (notMem_pointsIn_of_notMem_bondsMeeting hb).2

/-- A gauge transformation of the points of `Λ` maps an extension off `𝖻_Λ` to an extension. -/
theorem smul_mem_extensions_of_mem_boxGauges {Λ : Finset (Site S.size)}
    {u : GaugeTransform G.carrier (S.cellNum n)} (hu : u ∈ S.boxGauges n hn G Λ)
    {V W : GField G (S.cellNum n)} (hW : W ∈ GField.extensions (S.bondsMeeting n hn Λ) V) :
    u • W ∈ GField.extensions (S.bondsMeeting n hn Λ) V :=
  GField.smul_mem_extensions_of_mem_trivialOff hu
    (fun _ hb ↦ notMem_pointsIn_of_notMem_bondsMeeting hb) hW

/-- The orbit of `W` consists of the transforms `u • W` by gauge transformations of the points of
`Λ`. -/
theorem mem_boxOrbit_iff {Λ : Finset (Site S.size)} {W W' : GField G (S.cellNum n)} :
    W' ∈ S.boxOrbit n hn G Λ W ↔ ∃ u ∈ S.boxGauges n hn G Λ, u • W = W' := by
  simp only [MulAction.mem_orbit_iff, Subtype.exists, Subgroup.mk_smul, exists_prop]

/-! ### The small extensions -/

variable (S n hn)

/-- **The small extensions** of the outer field `V` into the box `Λ` (Core, `prop:free-data`): the
fields which agree with `V` off `𝖻_Λ` and whose plaquettes in `Z` are at most `s` (the Core's
`c₉ M^{-10}`). -/
def smallExtensions (Z Λ : Finset (Site S.size)) (s : ℝ) (V : GField G (S.cellNum n)) :
    Set (GField G (S.cellNum n)) :=
  {W | W ∈ GField.extensions (S.bondsMeeting n hn Λ) V ∧ S.PlaqSmallOn n hn Z s W}

variable {S n hn}

/-- A small extension agrees with `V` off `𝖻_Λ` and has its plaquettes in `Z` at most `s`. -/
theorem mem_smallExtensions {Z Λ : Finset (Site S.size)} {s : ℝ} {V W : GField G (S.cellNum n)} :
    W ∈ S.smallExtensions n hn Z Λ s V ↔
      W ∈ GField.extensions (S.bondsMeeting n hn Λ) V ∧ S.PlaqSmallOn n hn Z s W :=
  Iff.rfl

/-- The small extensions of a field form a closed set. -/
theorem isClosed_smallExtensions (Z Λ : Finset (Site S.size)) (s : ℝ)
    (V : GField G (S.cellNum n)) : IsClosed (S.smallExtensions n hn Z Λ s V) :=
  (GField.isClosed_extensions _ V).inter (S.isClosed_setOf_plaqSmallOn n hn Z s)

end Scales

/-! ### The critical and the minimal extensions -/

namespace CubeTestParams

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (P : CubeTestParams C G)
  (𝔱 : TransportRule G C.toScales) (n : ℕ) (hn : n ≤ C.k) (Z Λ : Finset (Site C.size)) (s : ℝ)

/-- **The critical small extensions** (Core, `prop:free-data`(i)): the small extensions at which
`V ↦ A_Z(U_{n,Z}(V))` is critical for the variations of the field on `𝖻_Λ`. -/
def freeCriticalSet (V : GField G (C.cellNum n)) : Set (GField G (C.cellNum n)) :=
  {W | W ∈ C.smallExtensions n hn Z Λ s V ∧
    GField.IsCriticalOn (C.bondsMeeting n hn Λ) (P.freeAction 𝔱 n hn Z) W}

/-- **The critical `s`-small fields** (Core, `prop:free-data`(i)): the fields whose plaquettes in
`Z` are at most `s` and at which `V ↦ A_Z(U_{n,Z}(V))` is critical for the variations of the field
on `𝖻_Λ`.  The critical small extensions of an outer field are its extensions in this set
(`freeCriticalSet_eq_inter`).  That it is closed for the Core's `s = c₉ M^{-10}`
(`MinimiserConstants.IsCriticalClosedConstants`) is owed
(`exists_isFreeDataConstants_isCriticalClosedConstants`); it makes the background of the box
Borel (`CubeTestParams.measurable_boxBackground_of_isClosed`). -/
def criticalSmallSet : Set (GField G (C.cellNum n)) :=
  {W | C.PlaqSmallOn n hn Z s W ∧
    GField.IsCriticalOn (C.bondsMeeting n hn Λ) (P.freeAction 𝔱 n hn Z) W}

/-- **The minimal small extensions** (Core, `prop:free-data`(i)): the minima of
`V ↦ A_Z(U_{n,Z}(V))` on the small extensions. -/
def freeMinSet (V : GField G (C.cellNum n)) : Set (GField G (C.cellNum n)) :=
  {W | W ∈ C.smallExtensions n hn Z Λ s V ∧
    IsMinOn (P.freeAction 𝔱 n hn Z) (C.smallExtensions n hn Z Λ s V) W}

/-- **The critical orbit exists** (Core, `prop:free-data`(i), `def:box-background`(iii)): the
critical small extensions form exactly one orbit of the gauge transformations of the points of
`T^{(n)}` in `Λ`. -/
def HasFreeCriticalOrbit (V : GField G (C.cellNum n)) : Prop :=
  ∃ W, P.freeCriticalSet 𝔱 n hn Z Λ s V = C.boxOrbit n hn G Λ W

variable {P 𝔱 n hn Z Λ s}

/-- The critical small extensions are small extensions. -/
theorem freeCriticalSet_subset (V : GField G (C.cellNum n)) :
    P.freeCriticalSet 𝔱 n hn Z Λ s V ⊆ C.smallExtensions n hn Z Λ s V :=
  fun _ hW ↦ hW.1

@[simp]
theorem mem_criticalSmallSet {W : GField G (C.cellNum n)} :
    W ∈ P.criticalSmallSet 𝔱 n hn Z Λ s ↔
      C.PlaqSmallOn n hn Z s W ∧
        GField.IsCriticalOn (C.bondsMeeting n hn Λ) (P.freeAction 𝔱 n hn Z) W :=
  Iff.rfl

/-- The critical small extensions of `V` are the extensions of `V` which are critical `s`-small
fields. -/
theorem freeCriticalSet_eq_inter (V : GField G (C.cellNum n)) :
    P.freeCriticalSet 𝔱 n hn Z Λ s V =
      GField.extensions (C.bondsMeeting n hn Λ) V ∩ P.criticalSmallSet 𝔱 n hn Z Λ s := by
  ext W
  simp only [freeCriticalSet, mem_criticalSmallSet, Scales.smallExtensions, Set.mem_ofPred_eq,
    Set.mem_inter_iff, and_assoc]

end CubeTestParams

/-! ### The regions of `prop:free-data` -/

namespace CubeSystem

/-- **The regions `Z ⊃ Λ` of `prop:free-data`** (Core): `Z` is a product of intervals which is a
union of cubes of `𝗋_n` and is contained in a cube of side `100 M R_n a_n`; `Λ ⊂ Z` is a nonempty
product of intervals which is a union of cubes of `π_n`, contained in a cube of side `100 M a_n`
(here a box of `100 M L^n` fine sites per side) and at the distance `M a_n` from the complement of
`Z`.  Moreover `Z` does not wrap around the torus (`inShortBox`, see there). -/
structure IsFreeDataRegion (C : CubeSystem) (n : ℕ) (hn : n ≤ C.k) (Z Λ : Finset (Site C.size)) :
    Prop where
  isBox : Cubes.IsBox Z
  isUnion : (C.r n hn).IsUnion Z
  inCube : C.InCube n 100 Z
  /-- `Z` lies in a box with sides shorter than the torus: it does not wrap around it.

  The Core's proof uses that the region does not wrap: the gauge step of `prop:free-data`,
  `lem:box-gauges`(i) applied on `Z` (whose tree needs the box shorter than the torus, as in
  `lem:cube-gauge`: `ℓ a_j < ℓ_𝕋`), and `lem:free-hessian`.  Its statements (`prop:free-data`,
  `prop:box-general`, `prop:box-background`) do not say so, and no standing assumption gives it.
  Whether those statements fail without it is open (ledger #481, tentative). -/
  inShortBox : Cubes.InShortBox Z
  isBox_box : Cubes.IsBox Λ
  nonempty : Λ.Nonempty
  isUnion_box : (C.pi n hn).IsUnion Λ
  subset_box : ∃ c, Λ ⊆ Cubes.box c fun _ ↦ 100 * (C.M * C.L ^ n)
  subset : Λ ⊆ Z
  distGE : DistGE (C.M * C.L ^ n) Λ Zᶜ

end CubeSystem

/-! ### The conclusion of `prop:free-data` -/

namespace CubeTestParams

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (P : CubeTestParams C G)
  (𝔱 : TransportRule G C.toScales) (n : ℕ) (hn : n ≤ C.k) (Z Λ : Finset (Site C.size))

/-- **The conclusion of `prop:free-data`** (Core) for the outer field `V`, an extension `V^e` of it
whose plaquettes in `Z` are at most `ε`, the smallness `s` of the extensions (the Core's
`c₉ M^{-10}`) and the number `B₈`. -/
structure FreeDataProperty (V Ve : GField G (C.cellNum n)) (ε s B₈ : ℝ) : Prop where
  /-- `U_{n,Z}` is defined at every small extension (in the Core's proof, `lem:data-action`(i)),
  so that `V ↦ A_Z(U_{n,Z}(V))` is a function on the small extensions. -/
  isFreeDefined : ∀ W ∈ C.smallExtensions n hn Z Λ s V, P.IsFreeDefined 𝔱 n hn Z W
  /-- (i) The critical small extensions form exactly one orbit of the gauge transformations of the
  points of `T^{(n)}` in `Λ`. -/
  orbit : P.HasFreeCriticalOrbit 𝔱 n hn Z Λ s V
  /-- (i) They are the minima of `V ↦ A_Z(U_{n,Z}(V))` on the small extensions. -/
  criticalSet_eq_minSet : P.freeCriticalSet 𝔱 n hn Z Λ s V = P.freeMinSet 𝔱 n hn Z Λ s V
  /-- (ii) The orbit has an element which agrees with `V^e` on `𝗀_Λ`. -/
  exists_eq_on_entryBonds : ∃ W ∈ P.freeCriticalSet 𝔱 n hn Z Λ s V,
    ∀ b ∈ C.entryBonds n hn Λ, W b.1 b.2 = Ve b.1 b.2
  /-- (ii) An element of the orbit which agrees with `V^e` on `𝗀_Λ` is `e^{iB} V^e` with `B` on
  `𝖻_Λ` with values in `𝔤` and `‖B‖_∞ ≤ B₈ M⁶ ε`. -/
  eq_vary : ∀ W ∈ P.freeCriticalSet 𝔱 n hn Z Λ s V,
    (∀ b ∈ C.entryBonds n hn Λ, W b.1 b.2 = Ve b.1 b.2) →
    ∃ B : C.bondsMeeting n hn Λ → G.lie,
      (∀ c, ‖(B c : Mat)‖ ≤ B₈ * (C.M : ℝ) ^ 6 * ε) ∧ W = GField.vary _ B 1 Ve
  /-- (ii) Every element of the orbit has plaquettes in `Z` of at most `B₈ M⁶ ε`. -/
  plaqSmallOn : ∀ W ∈ P.freeCriticalSet 𝔱 n hn Z Λ s V,
    C.PlaqSmallOn n hn Z (B₈ * (C.M : ℝ) ^ 6 * ε) W
  /-- (iii) For `B'` on the bonds of `T^{(n)}` in `Z` with no end in `Λ`, with values in `𝔤^c` and
  `‖B'‖_∞ ≤ ε`, there is `B(B')` on `𝖻_Λ` with values in `𝔤^c`, vanishing on `𝗀_Λ`, holomorphic in
  `B'`, with `‖B(B')‖_∞ ≤ B₈ M⁶ ε`, such that for `B'` with values in `𝔤` the field
  `e^{iB(B')} e^{iB'} V^e` is in the critical orbit of the outer field `e^{iB'} V_n`. -/
  holomorphic : ∃ Bf : (C.outerBonds n hn Z Λ → GaugeGroup.lieCSubmodule P.hG) →
      C.bondsMeeting n hn Λ → GaugeGroup.lieCSubmodule P.hG,
    DifferentiableOn ℂ Bf {B' | ∀ c, ‖(B' c : Mat)‖ ≤ ε} ∧
    (∀ B', (∀ c, ‖(B' c : Mat)‖ ≤ ε) → ∀ c, c.1 ∈ C.entryBonds n hn Λ → Bf B' c = 0) ∧
    (∀ B', (∀ c, ‖(B' c : Mat)‖ ≤ ε) → ∀ c, ‖(Bf B' c : Mat)‖ ≤ B₈ * (C.M : ℝ) ^ 6 * ε) ∧
    ∀ B' : C.outerBonds n hn Z Λ → G.lie, (∀ c, ‖(B' c : Mat)‖ ≤ ε) →
      ∃ B : C.bondsMeeting n hn Λ → G.lie,
        (∀ c, (B c : Mat) = Bf (fun c ↦ ⟨B' c, GaugeGroup.lie_subset_lieC (B' c).2⟩) c) ∧
        GField.vary _ B 1 (GField.vary _ B' 1 Ve) ∈
          P.freeCriticalSet 𝔱 n hn Z Λ s (GField.vary _ B' 1 V)

end CubeTestParams

/-! ### The statement of `prop:free-data` -/

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-- **The numbers `c₉ > 0`, `B₈ ≥ 1` of `prop:free-data`** (Core) at the numbers `K` of
`thm:minimiser` and the block size `M_c = L^{eMc}` of the minimal sequences: for every system of
grids with the scale factor `L` and `M_c ≤ M₂`, every order `1 ≤ n ≤ k`, every pair of regions
`Z ⊃ Λ` as in the proposition (`CubeSystem.IsFreeDataRegion`), and every outer field `V_n` with
an extension `V^e` whose plaquettes in `Z` are at most `ε`, where `B₈ M^{16} ε ≤ c₉` and
`M^5 R_n ε ≤ c₉`, the conclusions (i)–(iii) hold (`CubeTestParams.FreeDataProperty`) for the
extensions which are small with the constant `c₉ M^{-10}`. -/
structure MinimiserConstants.IsFreeDataConstants {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L)
    (hr : G.IsLogRadius r) (hG : G.LieInput) (eMc : ℕ) (c₉ B₈ : ℝ) : Prop where
  pos : 0 < c₉
  one_le : 1 ≤ B₈
  property : ∀ (C : CubeSystem), C.L = L → ∀ (heMc : eMc ≤ C.mT), eMc ≤ C.eM₂ →
    ∀ (𝔱 : TransportRule G C.toScales) (n : ℕ) (hn : n ≤ C.k), 1 ≤ n →
    ∀ (Z Λ : Finset (Site C.size)), C.IsFreeDataRegion n hn Z Λ →
    ∀ (V Ve : GField G (C.cellNum n)) (ε : ℝ),
    Ve ∈ GField.extensions (C.bondsMeeting n hn Λ) V → C.PlaqSmallOn n hn Z ε Ve →
    B₈ * (C.M : ℝ) ^ 16 * ε ≤ c₉ → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c₉ →
    (K.cubeTestParams hr hG C eMc heMc).FreeDataProperty 𝔱 n hn Z Λ V Ve ε
      (c₉ * (C.M : ℝ)⁻¹ ^ 10) B₈

/-- **The critical small fields form a closed set at the smallness `c₉ M^{-10}`** (implicit in
the Core): for every system of grids with the scale factor `L` and `M_c ≤ M₂`, every order
`1 ≤ n ≤ k` and every pair of regions `Z ⊃ Λ` of `prop:free-data` (`CubeSystem.IsFreeDataRegion`),
and every `0 ≤ s ≤ c₉ M^{-10}`, the fields with plaquettes in `Z` at most `s` at which
`V ↦ A_Z(U_{n,Z}(V))` is critical for the variations on `𝖻_Λ` (`CubeTestParams.criticalSmallSet`)
form a closed set.

For large `s` this need not hold: `A_Z(U_{n,Z})` is the junk value `0` where `U_{n,Z}` is not
defined, so that every `s`-small field there is critical.  The numbers `c₉` for which it holds
together with `IsFreeDataConstants` are given by
`exists_isFreeDataConstants_isCriticalClosedConstants`. -/
structure MinimiserConstants.IsCriticalClosedConstants {r : ℝ} {L : ℕ}
    (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput) (eMc : ℕ) (c₉ : ℝ) :
    Prop where
  isClosed : ∀ (C : CubeSystem), C.L = L → ∀ (heMc : eMc ≤ C.mT), eMc ≤ C.eM₂ →
    ∀ (𝔱 : TransportRule G C.toScales) (n : ℕ) (hn : n ≤ C.k), 1 ≤ n →
    ∀ (Z Λ : Finset (Site C.size)), C.IsFreeDataRegion n hn Z Λ →
    ∀ s : ℝ, 0 ≤ s → s ≤ c₉ * (C.M : ℝ)⁻¹ ^ 10 →
    IsClosed ((K.cubeTestParams hr hG C eMc heMc).criticalSmallSet 𝔱 n hn Z Λ s)

/-- **`prop:free-data` with closed critical small fields** (owed; implicit in the Core): there
are numbers `c₉`, `B₈` of `prop:free-data` (`MinimiserConstants.IsFreeDataConstants`) at which the
critical small fields form a closed set (`MinimiserConstants.IsCriticalClosedConstants`).  This
implies `free_data`, and the `c₉` of the later sections is to be taken from it.

The source is `lem:data-action`(i) (with `thm:minimiser` and `thm:background-field`): the data of
an `s`-small field are regular with the constant `s` (the averages of its straight extension, as
for `U^e` in the proof of `prop:free-data`), so that for `c₉` small `U_{n,Z}` is defined near it
and the least action is a holomorphic function `Φ` of the variation of the data; its derivative
is continuous, so that the critical points form a closed subset of the closed set of the `s`-small
fields.  The Core's `c₉` is chosen small enough for its proof of `prop:free-data`, and this asks
only more smallness of it; for large `s` the closedness need not hold
(`MinimiserConstants.IsCriticalClosedConstants`).

This closedness makes the background `V^r_Λ` of the box Borel
(`CubeTestParams.measurable_boxBackground_of_isClosed`, ledger #669); at the box `Λ_X` of a small
and old component, a region with `IsFreeDataRegion`, this is `Label.IsSmallOld.isBoxMeanMeasurable`
(`Core/TreatedBoxRegion.lean`). -/
theorem exists_isFreeDataConstants_isCriticalClosedConstants {r : ℝ} [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ}
    (K : MinimiserConstants G r L) (hK : K.IsMinimalOrbit hr hG) (eMc : ℕ)
    (hMc : K.R₂ * K.M₁ ≤ L ^ eMc) :
    ∃ c₉ B₈ : ℝ,
      K.IsFreeDataConstants hr hG eMc c₉ B₈ ∧ K.IsCriticalClosedConstants hr hG eMc c₉ := by
  sorry

/-- **`prop:free-data`** (Core, the minimiser with free data): for every system of numbers `K` of
`thm:minimiser` at which its conclusion holds, and every block size `M_c = L^{eMc}` of the minimal
sequences with `R₂ M₁ ≤ M_c`, there are numbers `c₉ > 0` and `B₈ ≥ 1` of the proposition
(`MinimiserConstants.IsFreeDataConstants`).

The Core's numbers `c₉`, `B₈` depend on `L` and `G` only; here they may depend on `K` and `M_c`,
which the Core fixes as functions of `L` and `G`.  It follows from the stronger
`exists_isFreeDataConstants_isCriticalClosedConstants`. -/
theorem free_data {r : ℝ} [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (K : MinimiserConstants G r L)
    (hK : K.IsMinimalOrbit hr hG) (eMc : ℕ) (hMc : K.R₂ * K.M₁ ≤ L ^ eMc) :
    ∃ c₉ B₈ : ℝ, K.IsFreeDataConstants hr hG eMc c₉ B₈ :=
  let ⟨c₉, B₈, h, _⟩ :=
    exists_isFreeDataConstants_isCriticalClosedConstants hr hG K hK eMc hMc
  ⟨c₉, B₈, h⟩

end WilsonLoop

end CoreLean
