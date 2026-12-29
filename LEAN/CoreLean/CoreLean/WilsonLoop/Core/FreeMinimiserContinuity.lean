module

public import CoreLean.WilsonLoop.Core.CriticalFieldsClosed
public import CoreLean.WilsonLoop.Core.FreeData
public import CoreLean.WilsonLoop.Core.RegularDataClosed
public import CoreLean.WilsonLoop.ForMathlib.Topology.ClosedGraph

/-!
# The continuity of the minimiser up to gauge, and the minimiser with free data

The minimiser of `thm:minimiser` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) is unique
up to the gauge transformations of `𝒢_𝐁`.  The functions of it which these transformations do not
change, such as the plaquette deviations, are functions of the data, and the Core uses that they
are continuous where the minimiser is defined (the proof of `lem:step-term`).  Here the continuity
serves the Borel measurability of the tests of the box (`lowerSemicontinuous_boxTest`), which the
Core leaves implicit.  This file proves it on a set `W` with the hypotheses
`DomainSeq.MinimiserHyp` of `thm:minimiser`, and applies it to the minimiser with free data
`U_{n,Z}(V_n)` of `sec:free-data`.

The argument is the closed graph theorem for the relation "`U` is critical in
`𝔘_W(a^v_0) ∩ 𝔙_W(V)`".  Under the conclusion of `thm:minimiser`, the minimiser lies in
`𝔘_W(B₃ a^v_1)` and is critical, and the critical fields for `V` form its orbit under `𝒢_𝐁`.  So a
function `φ` invariant under `𝒢_𝐁` is constant on the fibre of the relation over `V`, and it is
continuous in `V` if the relation is closed
(`IsClosed.continuousOn_of_forall_mem_eq`).  The constraints of `𝔙_W(V)` define a closed
set of pairs (`isClosed_preimage_minimiserGraph`); the condition of criticality is on `U` alone, and
the critical fields of `𝔘_W(B₃ a^v_1)` form a closed set (`isClosed_regularCriticalFields`).

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.ContainsΩOneBonds.plaqDev_extend_gauge`: the plaquette deviations
  of the continuation of a field are invariant under `𝒢_𝐁`, on all the plaquettes.
* `CoreLean.WilsonLoop.continuousOn_comp_axialMinimiser`: a continuous function of the field
  invariant under `𝒢_𝐁`, at the minimiser of regular data, is continuous in the data.
* `CoreLean.WilsonLoop.CubeTestParams.isClosed_setOf_isFreeDefined`: the fields `V_n` at which
  `U_{n,Z}` is defined form a closed set.
* `CoreLean.WilsonLoop.CubeTestParams.continuousOn_plaqDev_freeMinimiser`: the plaquette
  deviations of `U_{n,Z}` are continuous where it is defined.
* `CoreLean.WilsonLoop.CubeTestParams.isFreeMinimiserContinuous`: `U_{n,Z}` is continuous up to
  gauge where it is defined, from `isClosed_setOf_isFreeDefined` and the last statement.
* `CoreLean.WilsonLoop.DomainSeq.MinimiserUniquenessHyp.measurable_freeMinimiser`: `U_{n,Z}` is a
  Borel function of the field.

## Implementation notes

* **The closedness of the critical fields** (`regularCriticalFields`) is not a statement of the
  Core.  The Core has the surjectivity from which it follows: for plaquettes at most `c_b` and
  `RM ≥ 4L`, `Q(U)` maps the forms onto the data of the layers (`prop:constraint-chart`(iii), on a
  support by (v)), so that its kernel depends continuously on `U`.  Our theorem is
  `isClosed_regularCriticalFields` (`Core/CriticalFieldsClosed.lean`): on a set with upstream's
  `SupportCollar`, for `RM ≥ 4L` and `ε₀ ≤ criticalMarginConst G L`.
* **The hypotheses of `thm:minimiser`** which this needs are in `DomainSeq.MinimiserHyp`: `RM ≥ 4L`,
  the collar of `W`, and `B₃ a^v_1 ≤ criticalMarginConst G L` for the Core's `B₃ a^v_1 ≤ c_b`.
  Without them we do not know that a limit of critical fields is critical: `Q(U)` need not be onto
  at the limit.
* **The gauge.**  The rule `𝔱` of the axial gauge is arbitrary: its fields need not form a closed
  set, and the functions considered do not see the choice of the point of the orbit.

## References

* Core, `thm:minimiser`, `thm:support`, `def:minimal`(i), `def:support`(iii),
  `prop:constraint-chart`(iii), (v), `sec:free-data`, `def:cube-minimiser`, `lem:step-term`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedVariational

variable {N : ℕ}

/-! ### Functions of the minimiser which do not see the gauge -/

section Minimiser

variable {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  {D : DomainSeq S e he R} {W : Finset (Site S.size)}

/-- **The plaquette deviations of the continuation of a field are invariant under `𝒢_𝐁`** (Core,
`lem:norms`(ii)), for every plaquette `p`, also one which leaves `W`: a transformation of `𝒢_𝐁`
acts on the continuation as on the field, if every bond with an end in `Ω₁` is a bond of `W`
(`DomainSeq.ContainsΩOneBonds.extend_gauge`).  For all the gauge transformations, on the
plaquettes of `W` only, it is `plaqDev_extend_gauge_of_subset`. -/
theorem DomainSeq.ContainsΩOneBonds.plaqDev_extend_gauge (hW : D.ContainsΩOneBonds W)
    {u : GaugeTransform G.carrier S.size} (hu : u ∈ D.detGauges G) (B : GField G S.size)
    (U : SupportField G W) (p : Site S.size × Fin 4 × Fin 4) :
    plaqDev ((U.gauge ⇑u).extend B) p = plaqDev (U.extend B) p := by
  rw [hW.extend_gauge hu, plaqDev_gauge]

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  [NeZero R] {𝔱 : TransportRule G S} {a₀v a₁v B₃ : ℝ}

/-- **The gauge invariant functions of the minimiser are continuous in the data** (Core,
`thm:minimiser`(ii); "continuous functions of the data where they are defined", the proof of
`lem:step-term`).  Let the hypotheses `DomainSeq.MinimiserHyp` of `thm:minimiser` hold on `W`, and
let the data `d x` depend continuously on a parameter `x` at the orders `i ≤ j`, `Ω_{j+1} = ∅`.
Then every continuous function `φ` of the field invariant under `𝒢_𝐁`, taken at the minimiser of the
data `d x`, is continuous on the set of the `x` at which these data are regular with the constant
`a^v_1`.

The minimiser is critical and lies in `𝔘_W(B₃ a^v_1)`.  The critical fields of this set form a
closed set (`isClosed_regularCriticalFields`), hence so do the pairs `(x, U)` with
`U ∈ 𝔘_W(B₃ a^v_1)` critical in `𝔘_W(a^v_0) ∩ 𝔙_W(d x)`
(`isClosed_setOf_isCritical_and_mem_regularFields`).  At regular data the critical fields form the
orbit of the minimiser (`MinimalOrbit.isCritical_iff_mem_orbit`), on which `φ` is constant
(`IsClosed.continuousOn_of_forall_mem_eq`).

The minimiser itself, in the axial gauge of the mean transports, is continuous on the regular data
too: `MinimiserConstants.IsMinimalOrbit.exists_continuousOn_axialMinimiser`
(`Core/BackgroundFieldContinuity.lean`), from the same closed set and the uniqueness of the critical
field in the axial gauge. -/
theorem continuousOn_comp_axialMinimiser {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (H : D.MinimiserHyp hr W hG a₀v a₁v B₃)
    {d : X → Data G S} {j : ℕ} (hΩ : D.Ω (j + 1) = ∅) (hd : ∀ i ≤ j, Continuous fun x ↦ d x i)
    {φ : SupportField G W → Y} (hφ : Continuous φ)
    (hinv : ∀ u ∈ D.detGauges G, ∀ U, φ (U.gauge ⇑u) = φ U) :
    ContinuousOn (fun x ↦ φ (axialMinimiser hr D W hG 𝔱 a₀v a₁v (d x)))
      {x | IsRegularData hr D W (d x) a₁v} := by
  have hO := constraintSet_subset_avgDomainOn (hr := hr) (hG := hG) H.two_mul_L_le
    H.containsLayerBlocks H.a₀v_nonneg H.a₀v_le
  have hC : IsClosed (regularCriticalFields D W hG (B₃ * a₁v)) :=
    isClosed_regularCriticalFields H.four_mul_L_le H.supportCollar
      H.B₃_mul_a₁v_le_criticalMarginConst
  refine (isClosed_setOf_isCritical_and_mem_regularFields hO hC hΩ hd).continuousOn_of_forall_mem_eq
    hφ (fun x hx ↦ ?_) fun x hx U hU ↦ ?_
  · -- the minimiser is critical and lies in `𝔘_W(B₃ a^v_1)`
    have hmin := H.isMinimal_axialMinimiser 𝔱 hx
    exact ⟨_, H.minimalOrbit.isCritical_of_isMinimal H.a₁v_nonneg le_rfl hx hmin,
      H.axialMinimiser_mem_regularFields 𝔱 H.a₁v_nonneg le_rfl hx⟩
  · -- a critical field is in the orbit of the minimiser
    obtain ⟨u, hu, rfl⟩ := DomainSeq.mem_orbit_detGauges_iff.1
      ((H.minimalOrbit.isCritical_iff_mem_orbit H.a₁v_nonneg le_rfl hx
        (H.isMinimal_axialMinimiser 𝔱 hx) U).1 hU.1)
    exact hinv u hu _

end Minimiser

/-! ### The minimiser with free data -/

namespace CubeTestParams

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  (P : CubeTestParams C G) (𝔱 : TransportRule G C.toScales) (n : ℕ) (hn : n ≤ C.k)
  (Z : Finset (Site C.size))

variable {n hn Z}

/-- **The fields `V_n` at which `U_{n,Z}` is defined form a closed set** (Core, `sec:free-data`,
`thm:minimiser`(i)), under the uniqueness hypotheses `DomainSeq.MinimiserUniquenessHyp` on `Z`:
they are the fields with regular data
(`isAxialMinimiserDefined_iff_isRegularData`), and the data `M^i(Q^{s*}_n V_n)` are continuous in
`V_n` (`isClosed_setOf_isRegularData_cubeData`). -/
theorem isClosed_setOf_isFreeDefined {B₃ : ℝ}
    (H : (P.freeSeq n hn Z).MinimiserUniquenessHyp P.hr Z P.hG P.a₀v P.a₁v B₃) :
    IsClosed {V | P.IsFreeDefined 𝔱 n hn Z V} := by
  simp only [IsFreeDefined, isAxialMinimiserDefined_iff_isRegularData H]
  exact isClosed_setOf_isRegularData_cubeData C P.hr _ Z hn (P.freeSeq_Ω_succ n hn Z) P.a₁v

variable (n hn Z)

/-- **The plaquette deviations of `U_{n,Z}` are continuous where it is defined** (Core,
`thm:minimiser`; the proof of `lem:step-term`), under the hypotheses `DomainSeq.MinimiserHyp` of
`thm:minimiser` on `Z`: the minimal configuration is unique up to gauge where the data are regular,
so that its gauge invariant plaquette deviations are determined by the data
(`continuousOn_comp_axialMinimiser`). -/
theorem continuousOn_plaqDev_freeMinimiser {B₃ : ℝ}
    (H : (P.freeSeq n hn Z).MinimiserHyp P.hr Z P.hG P.a₀v P.a₁v B₃)
    (p : Site C.size × Fin 4 × Fin 4) :
    ContinuousOn (fun V ↦ plaqDev ((P.freeMinimiser 𝔱 n hn Z V).extend 1) p)
      {V | P.IsFreeDefined 𝔱 n hn Z V} :=
  (continuousOn_comp_axialMinimiser H (P.freeSeq_Ω_succ n hn Z)
    (fun _ hi ↦ continuous_cubeData_of_le C P.hr hn hi)
    ((continuous_plaqDev p).comp (SupportField.continuous_extend 1))
    fun _ hu U ↦ H.containsΩOneBonds.plaqDev_extend_gauge hu 1 U p).mono fun _ hV ↦ hV.1

/-- **`U_{n,Z}` is continuous up to gauge where it is defined** (Core, `thm:minimiser`; the proof of
`lem:step-term`), under the hypotheses `DomainSeq.MinimiserHyp` of `thm:minimiser` on `Z`.  The set
where it is defined is closed (`isClosed_setOf_isFreeDefined`), and the plaquette deviations are
continuous on it (`continuousOn_plaqDev_freeMinimiser`). -/
theorem isFreeMinimiserContinuous {B₃ : ℝ}
    (H : (P.freeSeq n hn Z).MinimiserHyp P.hr Z P.hG P.a₀v P.a₁v B₃) :
    P.IsFreeMinimiserContinuous 𝔱 n hn Z where
  isClosed := P.isClosed_setOf_isFreeDefined 𝔱 H.toMinimiserUniquenessHyp
  continuousOn_plaqDev := P.continuousOn_plaqDev_freeMinimiser 𝔱 n hn Z H

end CubeTestParams

/-- **`U_{n,Z}` is a Borel function of the field** (`CubeTestParams.measurable_freeMinimiser`) under
the uniqueness hypotheses of `thm:minimiser` on `Z` (Core, `sec:free-data`). -/
theorem DomainSeq.MinimiserUniquenessHyp.measurable_freeMinimiser [NeZero N] {G : GaugeGroup N}
    [CompactSpace G.carrier] {C : CubeSystem} {P : CubeTestParams C G} {n : ℕ} {hn : n ≤ C.k}
    {Z : Finset (Site C.size)} {B₃ : ℝ}
    (H : (P.freeSeq n hn Z).MinimiserUniquenessHyp P.hr Z P.hG P.a₀v P.a₁v B₃)
    (𝔱 : TransportRule G C.toScales) : Measurable (P.freeMinimiser 𝔱 n hn Z) :=
  P.measurable_freeMinimiser 𝔱 n hn Z H.two_mul_L_le H.containsLayerBlocks H.containsΩOneBonds
    H.minimalOrbit H.a₁v_nonneg fun W ↦
      constraintSet_subset_avgDomainOn H.two_mul_L_le H.containsLayerBlocks H.a₀v_nonneg H.a₀v_le W

end WilsonLoop

end CoreLean
