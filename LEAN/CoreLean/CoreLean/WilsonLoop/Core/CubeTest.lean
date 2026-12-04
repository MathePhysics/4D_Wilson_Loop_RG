import CoreLean.WilsonLoop.Core.CubeProblem
import CoreLean.WilsonLoop.Analysis.ArgminMeasurable

/-!
# The plaquette test of a cube at the scale `j`

This file defines, without any choice of a minimiser, the plaquette test `f_□(V_j)` of a cube
`□` of the grid `𝗌_j` (Core, `def:cube-minimiser`(ii), `eq:plaquette-test`, l.12780-12792), proves
that it is a Borel function of the gauge field `V_j` on `T^{(j)}`, identifies it with the Core's
test under an explicit hypothesis carrying `thm:minimiser`(i), (ii) and the uniqueness of the
minimal orbit, and decomposes a measure on the gauge fields of `T^{(j)}` by these tests
(`def:soft-test`, l.12794).  Here "the Core" is `Continuum Limit Drafts/BALABAN_CORE.tex`, and
`l.N` are lines of that file.

## The definition of the Core

For `j ∈ [k]`, a cube `□` of `𝗌_j` and a gauge field `V_j` on `T^{(j)}`, let `W = □^{∼4}` and let
`V_□` be the data `M^i(Q^{s*}_j V_j)` on the determining set of the minimal sequence of `W`.  If
these data are regular with a constant `ε₁ ≤ a^v_1`, then `U_{j,□}(V_j)` is *the* minimal
configuration for them on `W` in the axial gauge (`thm:support`), and
`f_□(V_j) = sup_{p ⊂ □^∼} (a_j/a₀)² |U_{j,□}(V_j)(∂p) - 1|`; otherwise `f_□(V_j) = ∞`.
The minimal configurations are those of `𝔘_W(a^v_0) ∩ 𝔙_W(V_□)` of least action `A_W`
(`def:minimal`, l.5425; `thm:minimiser`(i), l.5600).

## The definition here

`CoreLean.WilsonLoop.cubeTest` is `⊤` if the data `V_□` are not regular with the constant
`a^v_1`, and otherwise the largest value of the plaquette quantity `φ = cubePlaqValue` over *all*
the minimisers of the action on the fibre over `V_j` of the closed graph
`CoreLean.WilsonLoop.cubeGraph`, which is `⊤` when the fibre is empty
(`CoreLean.WilsonLoop.argminSupOrTop`).  Since `φ` is gauge invariant
(`CoreLean.WilsonLoop.cubePlaqValue_gauge`), this is `φ` at any one minimiser as soon as the
minimisers form one gauge orbit, and in particular at the axial representative of the Core
(`CoreLean.WilsonLoop.cubeTest_eq_of_isMinimal`).

## Departures from the Core

* **The domain `𝒪` of the averages.**  The average is continuous only on the closed set `𝒪` of
  the fields whose loops lie in the ball of radius `r_G` (`def:average`, l.1036;
  `CoreLean.WilsonLoop.fineAvgDomain`).  The fibre of `cubeGraph` over `V_j` is
  `𝔘_W(a^v_0) ∩ 𝔙_W(V_□) ∩ 𝒪`, and it is empty unless the straight extension `Q^{s*}_j V_j`
  lies in `𝒪` (`CoreLean.WilsonLoop.cubeDataDomain`); on that set the data are continuous in
  `V_j` (`CoreLean.WilsonLoop.continuousOn_cubeData`), which makes the graph closed.  Neither
  restriction changes the test in the Core's regime, but neither is proved here:
  - the loops of the straight extension have trivial holonomy (the remark after
    `def:cube-minimiser`, l.12791), so `Q^{s*}_j V_j ∈ 𝒪`; this needs the comparison of the
    averages described in `CoreLean.WilsonLoop.CubeProblem` ("Not formalised");
  - `𝔘_W(a^v_0) ⊆ 𝒪` for small `a^v_0` (the remark after `def:average`, l.1053,
    `lem:average-domain`; `CoreLean.BlockHolonomies.block_holonomies_i`).
  The identification theorems take both as explicit hypotheses (`hdom`, `hO`).
* **Regularity with a constant `ε₁ ≤ a^v_1`** is regularity with the constant `a^v_1`, since the
  condition of `def:regular-data` is monotone in the constant; the test uses the latter.
* **The minimal configuration** of the Core is replaced by the supremum over all minimisers (no
  choice).  The identification needs that the minimisers form one orbit of `𝒢_𝐁`; the Core states
  the orbit property for the *critical* configurations (`thm:minimiser`(ii)), and the property of
  the minimisers, called (i′) here, follows from the strict convexity in its proof (l.6883,
  `lem:slice-convexity`, `lem:admissible-explicit`(iii)) but is not stated in the Core.  The
  hypothesis `CoreLean.WilsonLoop.MinimalOrbit` carries (i), (i′) and (ii).
* **The axial gauge** (`def:axial-gauge`, l.4641) is not formalised; it is not needed, since the
  value at the axial minimiser is the value at every minimiser
  (`CoreLean.WilsonLoop.cubeTest_eq_of_isMinimal` holds for every minimal `U`).
* **The scale `j = 0`.**  The definition makes sense for every `j ≤ k`; the Core uses it for
  `j ≥ 1`, and at `j = 0` uses the plaquettes of `V₀` itself (`CoreLean.WilsonLoop.plaqTest`).
* **`𝒢_𝐁`** is the set of the gauge transformations of the fine sites equal to `1` at the points
  of the determining set `𝐁 = ⨆_j Γ_j`, a point `y ∈ T^{(j)}` being the centre of its block
  (the convention of `CoreLean.WilsonLoop.DomainSeq.layerBonds`).

## Main definitions

* `CoreLean.WilsonLoop.cubeDataDomain`, `CoreLean.WilsonLoop.cubeGraph`: the parameters at which
  the data are continuous, and the closed graph `{(V_j, U) | U ∈ 𝔘_W(α) ∩ 𝔙_W(V_□) ∩ 𝒪}`.
* `CoreLean.WilsonLoop.cubeTestValue`: `φ(U) = sup_{p ⊂ □^∼} (a_j/a₀)² |U(∂p) - 1|` in `[0, ∞]`.
* `CoreLean.WilsonLoop.cubeTest`: the plaquette test `f_□(V_j)`.
* `CoreLean.WilsonLoop.DomainSeq.detGauges`: `𝒢_𝐁`.
* `CoreLean.WilsonLoop.MinimalOrbit`: `thm:minimiser`(i), (i′), (ii) on a support, as a `Prop`.
* `CoreLean.WilsonLoop.cubeSoftPiece`: the term `P` of the soft decomposition of a measure on the
  gauge fields of `T^{(j)}` by the tests of the cubes of `𝗌_j` in a finite set.

## Main results

* `CoreLean.WilsonLoop.isClosed_cubeGraph`: the graph is closed.
* `CoreLean.WilsonLoop.measurable_cubeTest`: the test is Borel measurable.
* `CoreLean.WilsonLoop.cubeTestValue_gauge`, `CoreLean.WilsonLoop.cubeTest_eq_of_forall_gauge`:
  the test reads the minimisers only through the gauge invariant `φ`.
* `CoreLean.WilsonLoop.cubeTest_eq_of_isMinimal`: under `MinimalOrbit`, `f_□(V_j) = φ(U)` for
  every minimal `U`, in particular for `U_{j,□}(V_j)`; `CoreLean.WilsonLoop.exists_cubeTest_eq`:
  such a `U` exists in `𝔘_W(B₃ a^v_1)`, so that the test is finite.
* `CoreLean.WilsonLoop.sum_cubeSoftPiece`, `CoreLean.WilsonLoop.ae_cubeSoftPiece`: the soft
  decomposition and the supports of its terms.
* `CoreLean.WilsonLoop.cubeSoftPiece_renorm`: the decomposition of `Tϱ` by the tests at the scale
  `1` of the average `V₁ = M(V₀)` is the image of the decomposition of `ϱ` by the tests of
  `M(V₀)` (the first step of the Core, `def:step-regions`(i) at `n = 0`, l.12813).
-/

open MeasureTheory Finset

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### Auxiliary results -/

section Aux

/-- A closed set meets the set where two functions continuous on it agree in a closed set. -/
theorem isClosed_inter_setOf_eq {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    [T2Space Z] {K : Set X} {f g : X → Z} (hK : IsClosed K) (hf : ContinuousOn f K)
    (hg : ContinuousOn g K) : IsClosed (K ∩ {x | f x = g x}) :=
  (hf.prodMk hg).preimage_isClosed_of_isClosed hK isClosed_diagonal

/-- If a closed set `K` meets each of the sets `T i` in a closed set, it meets their intersection
in a closed set. -/
theorem isClosed_inter_iInter_of_inter {X : Type*} {ι : Sort*} [TopologicalSpace X] {K : Set X}
    {T : ι → Set X} (hK : IsClosed K) (h : ∀ i, IsClosed (K ∩ T i)) :
    IsClosed (K ∩ ⋂ i, T i) := by
  have e : K ∩ ⋂ i, T i = K ∩ ⋂ i, (K ∩ T i) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h ↦ ⟨h.1, fun i ↦ ⟨h.1, h.2 i⟩⟩, fun h ↦ ⟨h.1, fun i ↦ (h.2 i).2⟩⟩
  rw [e]
  exact hK.inter (isClosed_iInter h)

end Aux

namespace SupportField

variable {G : GaugeGroup N} {n : ℕ} [NeZero n] {D : Finset (Site n)}

/-- The extension of a field on `D` by a background depends continuously on both. -/
theorem continuous_extend_prod :
    Continuous fun p : GField G n × SupportField G D ↦ p.2.extend p.1 := by
  refine continuous_pi fun μ ↦ continuous_pi fun x ↦ ?_
  by_cases h : (μ, x) ∈ bondsIn D
  · simp only [extend, h, ↓reduceDIte]
    exact (continuous_apply _).comp continuous_snd
  · simp only [extend, h, ↓reduceDIte]
    exact (continuous_apply x).comp ((continuous_apply μ).comp continuous_fst)

end SupportField

/-! ### Measurability of the regularity of data -/

section RegularData

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ} {he : e ≤ S.mT}
  {R : ℕ} (hr : G.IsLogRadius r) (D : DomainSeq S e he R) (W : Finset (Site S.size))
  {α : Type*} [MeasurableSpace α] {d : α → Data G S}

/-- The data on the plaquettes of the layers (`def:regular-data`) depend measurably on data which
depend measurably on a parameter. -/
theorem measurable_dataPlaqField (hd : ∀ i, Measurable fun a ↦ d a i) :
    ∀ i (hi : i ≤ S.k), Measurable fun a ↦ dataPlaqField hr D (d a) i hi
  | 0, _ => hd 0
  | i + 1, hi => by
    refine measurable_pi_iff.2 fun μ ↦ measurable_pi_iff.2 fun y ↦ ?_
    simp only [dataPlaqField]
    split_ifs
    · exact (measurable_pi_apply y).comp ((measurable_pi_apply μ).comp (hd (i + 1)))
    · exact (measurable_pi_apply y).comp ((measurable_pi_apply μ).comp
        ((measurable_blockAverage G hr S.L).comp
          ((GField.continuous_cast _).measurable.comp (hd i))))

/-- The regularity of data (`def:regular-data`) is a measurable condition on data which depend
measurably on a parameter. -/
theorem measurableSet_isRegularData (hd : ∀ i, Measurable fun a ↦ d a i) (ε₁ : ℝ) :
    MeasurableSet {a | IsRegularData hr D W (d a) ε₁} := by
  simp only [IsRegularData, Set.ofPred_forall]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun hi ↦ MeasurableSet.iInter fun p ↦
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact measurableSet_le (NNReal.continuous_coe.measurable.comp
    ((continuous_plaqDev p).measurable.comp (measurable_dataPlaqField hr D hd i hi)))
    measurable_const

end RegularData

/-! ### The gauge transformations trivial on the determining set and the minimal orbit -/

section MinimalOrbit

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ} {he : e ≤ S.mT}
  {R : ℕ}

variable (G) in
/-- The group `𝒢_𝐁` of the gauge transformations of the fine sites which equal `1` on the
determining set `𝐁 = ⨆_{j ≤ k} Γ_j` of the sequence of domains (Core, `def:regular-fields`,
l.4615), a point `y` of `Γ_j ⊆ T^{(j)}` being the centre of its block `B^j(y)`. -/
def DomainSeq.detGauges (D : DomainSeq S e he R) : Set (Site S.size → G.carrier) :=
  {u | ∀ i (hi : i ≤ S.k), ∀ y ∈ D.layer i hi, u ((S.cells i hi).centre y) = 1}

variable (hr : G.IsLogRadius r) (D : DomainSeq S e he R) (W : Finset (Site S.size))
  (hG : G.LieInput)

/-- **The minimal orbit on a support** (Core, `thm:minimiser`(i), (ii) with `thm:support`, and the
statement (i′) on the minimisers), for given numbers `a^v_0`, `a^v_1`, `B₃` and a family `Q` of the
operators `Q(U)` of `def:operators` (which define the critical fields,
`CoreLean.WilsonLoop.IsCritical`).  It is a hypothesis, not proved here. -/
structure MinimalOrbit {β : Type*} [Zero β] (Q : SupportField G W → Form1 N S.size → β)
    (a₀v a₁v B₃ : ℝ) : Prop where
  /-- `thm:minimiser`(i) and (ii): for data regular with a constant `ε₁ ≤ a^v_1` there is a field
  `U ∈ 𝔘_W(B₃ ε₁) ∩ 𝔙_W(V)` minimal in `𝔘_W(a^v_0) ∩ 𝔙_W(V)`, and the critical configurations in
  `𝔘_W(a^v_0) ∩ 𝔙_W(V)` form exactly the orbit of `U` under `𝒢_𝐁`. -/
  exists_isMinimal : ∀ (V : Data G S) (ε₁ : ℝ), ε₁ ≤ a₁v → IsRegularData hr D W V ε₁ →
    ∃ U ∈ regularFields D W hG (B₃ * ε₁), IsMinimal hr D W hG a₀v V U ∧
      ∀ U', IsCritical hr D W hG a₀v V Q U' ↔ ∃ u ∈ D.detGauges G, U' = U.gauge u
  /-- (i′): the minimal fields in `𝔘_W(a^v_0) ∩ 𝔙_W(V)` form one orbit of `𝒢_𝐁`.  This is not
  stated in the Core; it follows from the strictness of the minimum in its proof of (i) (l.6883,
  `lem:slice-convexity`) and `lem:admissible-explicit`(iii). -/
  isMinimal_orbit : ∀ (V : Data G S) (ε₁ : ℝ), ε₁ ≤ a₁v → IsRegularData hr D W V ε₁ →
    ∀ U U', IsMinimal hr D W hG a₀v V U → IsMinimal hr D W hG a₀v V U' →
      ∃ u ∈ D.detGauges G, U' = U.gauge u

variable {hr D W hG}

/-- The hypothesis `MinimalOrbit` contains the existence statement `MinimiserExists`. -/
theorem MinimalOrbit.minimiserExists {β : Type*} [Zero β]
    {Q : SupportField G W → Form1 N S.size → β} {a₀v a₁v B₃ : ℝ}
    (H : MinimalOrbit hr D W hG Q a₀v a₁v B₃) : MinimiserExists hr D W hG a₀v a₁v B₃ :=
  fun V ε₁ hε₁ hV ↦
    let ⟨U, hU, hmin, _⟩ := H.exists_isMinimal V ε₁ hε₁ hV
    ⟨U, hU, hmin⟩

end MinimalOrbit

/-! ### The graph of the problem of a cube -/

section Graph

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (C : CubeSystem)
  (hr : G.IsLogRadius r) (eMc M₁ : ℕ) (heMc : eMc ≤ C.mT) (j : ℕ) (hj : j ≤ C.k)
  (c : (C.s j hj).Idx) (hG : G.LieInput)

/-- The gauge fields `V_j` of `T^{(j)}` whose straight extension lies in the domain `𝒪` of the
averages, on which the data `V_□` depend continuously on `V_j`
(`CoreLean.WilsonLoop.continuousOn_cubeData`). -/
def cubeDataDomain : Set (GField G (C.cellNum j)) :=
  {V | straightExt C.toScales j hj V ∈ fineAvgDomain C.toScales hr}

/-- The set of the parameters whose straight extension lies in `𝒪` is closed. -/
theorem isClosed_cubeDataDomain : IsClosed (cubeDataDomain (G := G) C hr j hj) :=
  (isClosed_fineAvgDomain C.toScales hr).preimage (continuous_straightExt C.toScales j hj)

/-- The background `V₀ = Q^{s*}_j V_j` by which the fields on `□^{∼4}` are continued depends
continuously on `V_j`. -/
theorem continuous_cubeData_background :
    Continuous fun V : GField G (C.cellNum j) ↦ (cubeData C hr j hj V).background := by
  simp only [Data.background, cubeData, Nat.zero_le, ↓reduceDIte, fieldAverage, averagePow_zero, id]
  exact (GField.continuous_cast _).comp ((GField.continuous_cast _).comp
    (continuous_straightExt C.toScales j hj))

/-- The graph of the problem of the cube `c` of `𝗌_j` (Core, `def:cube-minimiser`(ii)): the pairs
of a gauge field `V_j` of `T^{(j)}` whose straight extension lies in `𝒪`, and of a field `U` on
`W = □^{∼4}` in `𝔘_W(α) ∩ 𝔙_W(V_□) ∩ 𝒪`. -/
def cubeGraph (α : ℝ) :
    Set (GField G (C.cellNum j) × SupportField G (cubeSupport C j hj c 4)) :=
  {p | p.1 ∈ cubeDataDomain C hr j hj ∧
    p.2 ∈ cubeConstraintSet C hr eMc M₁ heMc j hj c hG α p.1 ∩
      avgDomainOn hr (cubeSupport C j hj c 4) (cubeData C hr j hj p.1)}

/-- **The graph of the problem of a cube is closed.** -/
theorem isClosed_cubeGraph (α : ℝ) : IsClosed (cubeGraph C hr eMc M₁ heMc j hj c hG α) := by
  set W := cubeSupport C j hj c 4
  set D := cubeSeq C eMc M₁ heMc j hj c
  set E : GField G (C.cellNum j) × SupportField G W → GField G C.size :=
    fun p ↦ p.2.extend (cubeData C hr j hj p.1).background with hE_def
  have hE : Continuous E := SupportField.continuous_extend_prod.comp
    (((continuous_cubeData_background C hr j hj).comp continuous_fst).prodMk continuous_snd)
  set K := {p : GField G (C.cellNum j) × SupportField G W |
    p.1 ∈ cubeDataDomain C hr j hj ∧ E p ∈ fineAvgDomain C.toScales hr}
  have hK : IsClosed K := ((isClosed_cubeDataDomain C hr j hj).preimage continuous_fst).inter
    ((isClosed_fineAvgDomain C.toScales hr).preimage hE)
  have e : cubeGraph C hr eMc M₁ heMc j hj c hG α = (K ∩ {p | ∀ i (hi : i ≤ C.k),
      ∀ b ∈ D.layerBonds i hi, (C.cells i hi).centre b.2 ∈ W →
        (C.cells i hi).centre (b.2 + unit _ b.1) ∈ W →
          fieldAverage C.toScales hr i hi (E p) b.1 b.2 = cubeData C hr j hj p.1 i b.1 b.2}) ∩
      Prod.snd ⁻¹' regularFields D W hG α := by
    ext p
    simp only [cubeGraph, cubeConstraintSet, constraintSet, fieldsWithData, avgDomainOn, K,
      W, D, hE_def, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
    tauto
  rw [e]
  refine IsClosed.inter ?_ ((isClosed_regularFields D W hG α).preimage continuous_snd)
  simp only [Set.ofPred_forall]
  refine isClosed_inter_iInter_of_inter hK fun i ↦ isClosed_inter_iInter_of_inter hK fun hi ↦
    isClosed_inter_iInter_of_inter hK fun b ↦ isClosed_inter_iInter_of_inter hK fun _ ↦
    isClosed_inter_iInter_of_inter hK fun _ ↦ isClosed_inter_iInter_of_inter hK fun _ ↦ ?_
  refine isClosed_inter_setOf_eq hK ?_ ?_
  · exact (continuous_apply b.2).comp_continuousOn ((continuous_apply b.1).comp_continuousOn
      ((continuousOn_fieldAverage C.toScales hr i hi).comp hE.continuousOn fun p hp ↦ hp.2))
  · exact (continuous_apply b.2).comp_continuousOn ((continuous_apply b.1).comp_continuousOn
      ((continuousOn_cubeData C hr j hj i).comp continuous_fst.continuousOn fun p hp ↦ hp.1))

variable {C hr eMc M₁ heMc j hj c hG}

/-- Where the straight extension and the constraint set lie in `𝒪`, the fibre of the graph is the
constraint set `𝔘_W(α) ∩ 𝔙_W(V_□)` of the Core. -/
theorem mk_mem_cubeGraph_iff {α : ℝ} {V : GField G (C.cellNum j)}
    (hdom : V ∈ cubeDataDomain C hr j hj)
    (hO : cubeConstraintSet C hr eMc M₁ heMc j hj c hG α V ⊆
      avgDomainOn hr (cubeSupport C j hj c 4) (cubeData C hr j hj V))
    {U : SupportField G (cubeSupport C j hj c 4)} :
    (V, U) ∈ cubeGraph C hr eMc M₁ heMc j hj c hG α ↔
      U ∈ cubeConstraintSet C hr eMc M₁ heMc j hj c hG α V :=
  ⟨fun h ↦ h.2.1, fun h ↦ ⟨hdom, h, hO h⟩⟩

/-- Off `cubeDataDomain` the fibre of the graph is empty. -/
theorem mk_notMem_cubeGraph {α : ℝ} {V : GField G (C.cellNum j)}
    (hdom : V ∉ cubeDataDomain C hr j hj) (U : SupportField G (cubeSupport C j hj c 4)) :
    (V, U) ∉ cubeGraph C hr eMc M₁ heMc j hj c hG α :=
  fun h ↦ hdom h.1

end Graph

/-! ### The plaquette test -/

section Test

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (C : CubeSystem)
  (hr : G.IsLogRadius r) (eMc M₁ : ℕ) (heMc : eMc ≤ C.mT) (j : ℕ) (hj : j ≤ C.k)
  (c : (C.s j hj).Idx) (hG : G.LieInput) (a₀v a₁v : ℝ)

/-- The quantity `φ(U) = sup_{p ⊂ □^∼} (a_j/a₀)² |U(∂p) - 1|` of `eq:plaquette-test` for a field
on `□^{∼4}`, in `[0, ∞]`. -/
def cubeTestValue (U : SupportField G (cubeSupport C j hj c 4)) : ℝ≥0∞ :=
  ENNReal.ofReal (cubePlaqValue C j hj c U)

omit [CompactSpace G.carrier] in
/-- `φ` is a continuous function of the field. -/
theorem continuous_cubeTestValue : Continuous (cubeTestValue (G := G) C j hj c) :=
  ENNReal.continuous_ofReal.comp (continuous_cubePlaqValue C j hj c)

omit [CompactSpace G.carrier] in
/-- `φ` is gauge invariant (`lem:action`(ii), `lem:norms`(ii)). -/
theorem cubeTestValue_gauge (U : SupportField G (cubeSupport C j hj c 4))
    (u : Site C.size → G.carrier) :
    cubeTestValue C j hj c (U.gauge u) = cubeTestValue C j hj c U := by
  rw [cubeTestValue, cubeTestValue, cubePlaqValue_gauge]

/-- The data `V_□` of the cube are regular with the constant `a^v_1` (Core, `def:regular-data`,
`def:cube-minimiser`(ii)). -/
def IsRegularCubeData (V : GField G (C.cellNum j)) : Prop :=
  IsRegularData hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) (cubeData C hr j hj V)
    a₁v

/-- Regularity with some constant `ε₁ ≤ a^v_1`, the condition of `def:cube-minimiser`(ii), is
regularity with the constant `a^v_1`. -/
theorem isRegularCubeData_iff {V : GField G (C.cellNum j)} :
    IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v V ↔ ∃ ε₁ ≤ a₁v,
      IsRegularData hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4)
        (cubeData C hr j hj V) ε₁ :=
  ⟨fun h ↦ ⟨a₁v, le_rfl, h⟩, fun ⟨_, hε, h⟩ i hi p hp hW ↦ (h i hi p hp hW).trans hε⟩

open scoped Classical in
/-- **The plaquette test `f_□(V_j)` of a cube `□` of `𝗌_j`** (Core, `def:cube-minimiser`(ii),
`eq:plaquette-test`), without a choice of minimiser: `∞` if the data `V_□` are not regular with
the constant `a^v_1`; otherwise the largest value of `φ(U) = sup_{p ⊂ □^∼} (a_j/a₀)² |U(∂p) - 1|`
over the minimisers `U` of the action `A_W` on `𝔘_W(a^v_0) ∩ 𝔙_W(V_□) ∩ 𝒪`, and `∞` if this set
is empty.  See the module docstring for the departures from the Core. -/
def cubeTest (V : GField G (C.cellNum j)) : ℝ≥0∞ :=
  if IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v V then
    argminSupOrTop (cubeGraph C hr eMc M₁ heMc j hj c hG a₀v)
      (fun U ↦ (SupportField.action U : EReal)) (cubeTestValue C j hj c) V
  else ⊤

/-- The data of a cube depend measurably on the gauge field of `T^{(j)}`. -/
theorem measurable_cubeData (i : ℕ) :
    Measurable fun V : GField G (C.cellNum j) ↦ cubeData C hr j hj V i := by
  unfold cubeData
  split_ifs with hi
  · exact (measurable_averagePow G hr C.L i).comp ((GField.continuous_cast _).measurable.comp
      (continuous_straightExt C.toScales j hj).measurable)
  · exact measurable_const

/-- The regularity of the data of a cube is a measurable condition. -/
theorem measurableSet_isRegularCubeData :
    MeasurableSet {V | IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v V} :=
  measurableSet_isRegularData hr _ _ (measurable_cubeData C hr j hj) a₁v

/-- **The plaquette test is Borel measurable.** -/
theorem measurable_cubeTest : Measurable (cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v) := by
  classical
  refine Measurable.ite (measurableSet_isRegularCubeData C hr eMc M₁ heMc j hj c a₁v) ?_
    measurable_const
  exact measurable_argminSupOrTop (isClosed_cubeGraph C hr eMc M₁ heMc j hj c hG a₀v)
    (continuous_coe_real_ereal.comp SupportField.continuous_action)
    (fun _ ↦ EReal.coe_ne_top _) (continuous_cubeTestValue C j hj c)

variable {C hr eMc M₁ heMc j hj c hG a₀v a₁v}

/-- If the data are not regular, the test is `∞`. -/
theorem cubeTest_of_not_isRegularCubeData {V : GField G (C.cellNum j)}
    (h : ¬IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v V) :
    cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V = ⊤ := by
  simp only [cubeTest, h, ↓reduceIte]

/-- If the data are regular, the test is the largest value of `φ` over the minimisers. -/
theorem cubeTest_of_isRegularCubeData {V : GField G (C.cellNum j)}
    (h : IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v V) :
    cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V =
      argminSupOrTop (cubeGraph C hr eMc M₁ heMc j hj c hG a₀v)
        (fun U ↦ (SupportField.action U : EReal)) (cubeTestValue C j hj c) V := by
  simp only [cubeTest, h, ↓reduceIte]

/-- If the straight extension does not lie in `𝒪`, the test is `∞`. -/
theorem cubeTest_of_notMem_cubeDataDomain {V : GField G (C.cellNum j)}
    (hdom : V ∉ cubeDataDomain C hr j hj) :
    cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V = ⊤ := by
  by_cases h : IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v V
  · rw [cubeTest_of_isRegularCubeData h]
    exact argminSupOrTop_of_not_nonempty fun ⟨U, hU⟩ ↦ mk_notMem_cubeGraph hdom U hU
  · exact cubeTest_of_not_isRegularCubeData h

/-- A finite test has regular data, and a nonempty fibre. -/
theorem isRegularCubeData_of_cubeTest_ne_top {V : GField G (C.cellNum j)}
    (h : cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V ≠ ⊤) :
    IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v V ∧
      (Prod.mk V ⁻¹' cubeGraph C hr eMc M₁ heMc j hj c hG a₀v).Nonempty := by
  by_cases hreg : IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v V
  · refine ⟨hreg, not_not.1 fun hne ↦ h ?_⟩
    rw [cubeTest_of_isRegularCubeData hreg, argminSupOrTop_of_not_nonempty hne]
  · exact absurd (cubeTest_of_not_isRegularCubeData hreg) h

/-- With regular data, `φ` at every minimiser is at most the test. -/
theorem cubeTestValue_le_cubeTest {V : GField G (C.cellNum j)}
    (hreg : IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v V)
    {U : SupportField G (cubeSupport C j hj c 4)}
    (hU : U ∈ argmin (cubeGraph C hr eMc M₁ heMc j hj c hG a₀v)
      (fun U ↦ (SupportField.action U : EReal)) V) :
    cubeTestValue C j hj c U ≤ cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V := by
  have hne : (Prod.mk V ⁻¹' cubeGraph C hr eMc M₁ heMc j hj c hG a₀v).Nonempty := ⟨U, hU.1⟩
  rw [cubeTest_of_isRegularCubeData hreg, argminSupOrTop_of_nonempty hne]
  exact le_biSup (cubeTestValue C j hj c) hU

/-- **The test reads the minimisers only through `φ`.**  Let the data be regular, let the straight
extension and the constraint set lie in `𝒪`, and let `U` be a minimal field (`def:minimal`).  If
every minimal field is a gauge transform of `U`, then `f_□(V_j) = φ(U)`. -/
theorem cubeTest_eq_of_forall_gauge {V : GField G (C.cellNum j)}
    (hreg : IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v V)
    (hdom : V ∈ cubeDataDomain C hr j hj)
    (hO : cubeConstraintSet C hr eMc M₁ heMc j hj c hG a₀v V ⊆
      avgDomainOn hr (cubeSupport C j hj c 4) (cubeData C hr j hj V))
    {U : SupportField G (cubeSupport C j hj c 4)}
    (hU : IsMinimal hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG a₀v
      (cubeData C hr j hj V) U)
    (horb : ∀ U', IsMinimal hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG a₀v
      (cubeData C hr j hj V) U' → ∃ u : Site C.size → G.carrier, U' = U.gauge u) :
    cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V = cubeTestValue C j hj c U := by
  set Γ := cubeGraph C hr eMc M₁ heMc j hj c hG a₀v
  set A : SupportField G (cubeSupport C j hj c 4) → EReal := fun U ↦ (U.action : EReal)
  have hΓ : ∀ U', (V, U') ∈ Γ ↔ U' ∈ cubeConstraintSet C hr eMc M₁ heMc j hj c hG a₀v V :=
    fun U' ↦ mk_mem_cubeGraph_iff hdom hO
  have hmin : minVal Γ A V = A U :=
    le_antisymm (minVal_le ((hΓ U).2 hU.1)) (le_minVal_iff.2 fun U' hU' ↦
      EReal.coe_le_coe_iff.2 (isMinOn_iff.1 hU.2 U' ((hΓ U').1 hU')))
  have hmem : U ∈ argmin Γ A V := ⟨(hΓ U).2 hU.1, hmin.symm⟩
  have hne : (Prod.mk V ⁻¹' Γ).Nonempty := ⟨U, hmem.1⟩
  rw [cubeTest_of_isRegularCubeData hreg, argminSupOrTop_of_nonempty hne]
  refine le_antisymm (iSup₂_le fun U' hU' ↦ ?_) (le_biSup (cubeTestValue C j hj c) hmem)
  have hA : U'.action = U.action := EReal.coe_injective (hU'.2.trans hmin)
  have hU'min : IsMinimal hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG a₀v
      (cubeData C hr j hj V) U' :=
    ⟨(hΓ U').1 hU'.1, isMinOn_iff.2 fun U'' hU'' ↦ hA.le.trans (isMinOn_iff.1 hU.2 U'' hU'')⟩
  obtain ⟨u, rfl⟩ := horb U' hU'min
  rw [cubeTestValue_gauge]

/-- **Identification with the test of the Core.**  Under the hypothesis `MinimalOrbit` for the
problem of the cube (`thm:minimiser`(i), (i′), (ii) with `thm:support`), if the data are regular
and the straight extension and the constraint set lie in `𝒪`, then `f_□(V_j) = φ(U)` for every
minimal field `U`; in particular for the minimal configuration `U_{j,□}(V_j)` in the axial gauge
of `def:cube-minimiser`(ii), so that `cubeTest` is the `f_□` of `eq:plaquette-test`. -/
theorem cubeTest_eq_of_isMinimal {β : Type*} [Zero β]
    {Q : SupportField G (cubeSupport C j hj c 4) → Form1 N C.size → β} {B₃ : ℝ}
    (H : MinimalOrbit hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG Q a₀v a₁v B₃)
    {V : GField G (C.cellNum j)} (hreg : IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v V)
    (hdom : V ∈ cubeDataDomain C hr j hj)
    (hO : cubeConstraintSet C hr eMc M₁ heMc j hj c hG a₀v V ⊆
      avgDomainOn hr (cubeSupport C j hj c 4) (cubeData C hr j hj V))
    {U : SupportField G (cubeSupport C j hj c 4)}
    (hU : IsMinimal hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG a₀v
      (cubeData C hr j hj V) U) :
    cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V = cubeTestValue C j hj c U :=
  cubeTest_eq_of_forall_gauge hreg hdom hO hU fun U' hU' ↦
    let ⟨u, _, hu⟩ := H.isMinimal_orbit _ a₁v le_rfl hreg U U' hU hU'
    ⟨u, hu⟩

/-- Under the hypotheses of `cubeTest_eq_of_isMinimal`, a minimal field `U ∈ 𝔘_W(B₃ a^v_1)` exists
and `f_□(V_j) = φ(U) < ∞`. -/
theorem exists_cubeTest_eq {β : Type*} [Zero β]
    {Q : SupportField G (cubeSupport C j hj c 4) → Form1 N C.size → β} {B₃ : ℝ}
    (H : MinimalOrbit hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG Q a₀v a₁v B₃)
    {V : GField G (C.cellNum j)} (hreg : IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v V)
    (hdom : V ∈ cubeDataDomain C hr j hj)
    (hO : cubeConstraintSet C hr eMc M₁ heMc j hj c hG a₀v V ⊆
      avgDomainOn hr (cubeSupport C j hj c 4) (cubeData C hr j hj V)) :
    ∃ U ∈ regularFields (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG (B₃ * a₁v),
      IsMinimal hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG a₀v
        (cubeData C hr j hj V) U ∧
      cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V = cubeTestValue C j hj c U ∧
      cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V ≠ ⊤ := by
  obtain ⟨U, hU, hmin, -⟩ := H.exists_isMinimal _ a₁v le_rfl hreg
  have h := cubeTest_eq_of_isMinimal H hreg hdom hO hmin
  exact ⟨U, hU, hmin, h, h ▸ ENNReal.ofReal_ne_top⟩

end Test

/-! ### The soft decomposition by the plaquette tests -/

section Soft

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (C : CubeSystem)
  (hr : G.IsLogRadius r) (eMc M₁ : ℕ) (heMc : eMc ≤ C.mT) (j : ℕ) (hj : j ≤ C.k)
  (hG : G.LieInput) (a₀v a₁v : ℝ)

/-- The term `P` of the soft decomposition of a measure `ϱ` on the gauge fields of `T^{(j)}` by
the plaquette tests `f_□`, `□ ∈ s`, of cubes of `𝗌_j` at the threshold `t` (Core,
`def:soft-test`, `eq:soft-term`): `ϱ` with the density `χ(s \ P; f, t) χ^c(P; f, t)`. -/
def cubeSoftPiece (ϱ : Measure (GField G (C.cellNum j))) (κ : ℝ) (t : ℝ≥0∞)
    (s P : Finset (C.s j hj).Idx) : Measure (GField G (C.cellNum j)) :=
  softPiece ϱ κ t (fun c ↦ cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v) s P

variable {κ : ℝ} {t : ℝ≥0∞}

/-- **The soft decomposition by the plaquette tests** (Core, `def:soft-test`):
`ϱ = ∑_{P ⊆ s} Π_P ϱ`. -/
theorem sum_cubeSoftPiece (ϱ : Measure (GField G (C.cellNum j))) (hκ : 0 < κ)
    (s : Finset (C.s j hj).Idx) :
    ∑ P ∈ s.powerset, cubeSoftPiece C hr eMc M₁ heMc j hj hG a₀v a₁v ϱ κ t s P = ϱ :=
  sum_softPiece ϱ hκ (fun c ↦ measurable_cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v) s

/-- **The support of a term of the decomposition**: `Π_P ϱ` lives on the fields at which the
tests of the cubes of `s` outside `P` are below `(1 + κ_s) t`, and those of the cubes of `P`
above `t`. -/
theorem ae_cubeSoftPiece (ϱ : Measure (GField G (C.cellNum j))) (hκ : 0 < κ) (ht0 : t ≠ 0)
    (htop : t ≠ ⊤) (s P : Finset (C.s j hj).Idx) :
    ∀ᵐ V ∂cubeSoftPiece C hr eMc M₁ heMc j hj hG a₀v a₁v ϱ κ t s P,
      (∀ c ∈ s \ P, cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V < (1 + ENNReal.ofReal κ) * t) ∧
        ∀ c ∈ P, t < cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V :=
  ae_softPiece ϱ hκ ht0 htop (fun c ↦ measurable_cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v) s P

/-- On the support of a term of the decomposition, the cubes of `s` outside `P` have regular data,
a nonempty constraint set, and minimisers whose plaquettes in `□^∼` are below `(1 + κ_s) t` in
the units `(a₀/a_j)²`. -/
theorem ae_cubeSoftPiece_passed (ϱ : Measure (GField G (C.cellNum j))) (hκ : 0 < κ)
    (ht0 : t ≠ 0) (htop : t ≠ ⊤) (s P : Finset (C.s j hj).Idx) :
    ∀ᵐ V ∂cubeSoftPiece C hr eMc M₁ heMc j hj hG a₀v a₁v ϱ κ t s P, ∀ c ∈ s \ P,
      IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v V ∧
      (Prod.mk V ⁻¹' cubeGraph C hr eMc M₁ heMc j hj c hG a₀v).Nonempty ∧
      ∀ U ∈ argmin (cubeGraph C hr eMc M₁ heMc j hj c hG a₀v)
          (fun U ↦ (SupportField.action U : EReal)) V,
        cubeTestValue C j hj c U < (1 + ENNReal.ofReal κ) * t := by
  filter_upwards [ae_cubeSoftPiece C hr eMc M₁ heMc j hj hG a₀v a₁v ϱ hκ ht0 htop s P]
    with V hV c hc
  have hlt := hV.1 c hc
  have hne : cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V ≠ ⊤ :=
    (hlt.trans_le le_top).ne
  obtain ⟨hreg, hfib⟩ := isRegularCubeData_of_cubeTest_ne_top hne
  exact ⟨hreg, hfib, fun U hU ↦ (cubeTestValue_le_cubeTest hreg hU).trans_lt hlt⟩

/-- **The first step of the Core as an image** (`def:step-regions`(i) at `n = 0`, l.12813,
`thm:step-identity`): the decomposition of `Tϱ` by the tests `f_{□'}(V₁)` of the cubes of `𝗌₁`,
`V₁ = M(V₀)`, is the image under `T` of the decomposition of `ϱ` by the tests `f_{□'}(M(V₀))` of
the fine field.  The fine lattice `T^{(0)}` is written with `L · (cellNum 1)` points per side
(`CoreLean.WilsonLoop.Scales.L_mul_cellNum_succ`). -/
theorem cubeSoftPiece_renorm (h1 : 1 ≤ C.k) (ϱ : Measure (GField G (C.L * C.cellNum 1)))
    (hκ : 0 < κ) (t : ℝ≥0∞) (s P : Finset (C.s 1 h1).Idx) :
    cubeSoftPiece C hr eMc M₁ heMc 1 h1 hG a₀v a₁v (renorm G hr C.L ϱ) κ t s P =
      renorm G hr C.L (softPiece ϱ κ t
        (fun c U ↦ cubeTest C hr eMc M₁ heMc 1 h1 c hG a₀v a₁v (blockAverage G hr C.L U)) s P) :=
  softPiece_renorm G hr C.L ϱ hκ t
    (fun c ↦ measurable_cubeTest C hr eMc M₁ heMc 1 h1 c hG a₀v a₁v) s P

end Soft

end WilsonLoop

end CoreLean
