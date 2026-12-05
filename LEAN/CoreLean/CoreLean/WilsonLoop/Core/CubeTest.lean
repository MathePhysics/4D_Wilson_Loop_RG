import CoreLean.WilsonLoop.Core.StraightAverages
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.FiberArgmin

/-!
# The plaquette test of a cube at the scale `j`

This file defines, without any choice of a minimiser, the plaquette test `f_□(V_j)` of a cube
`□` of the grid `𝗌_j` (Core, `def:cube-minimiser`(ii), `eq:plaquette-test`, l.12780-12792), proves
that it is a Borel function of the gauge field `V_j` on `T^{(j)}`, shows that it reads the
minimisers only through a gauge invariant quantity (so that, under
`CoreLean.WilsonLoop.MinimalOrbit` carrying `thm:minimiser`(i), (ii) and the uniqueness of the
minimal orbit, it is the Core's test: `Core/MinimalOrbit.lean`, and at the Core's numbers
`Core/Minimiser.lean`), and decomposes a measure on
the gauge fields of `T^{(j)}` by these tests (`def:soft-test`, l.12794).  Here "the Core" is
`Continuum Limit Drafts/BALABAN_CORE.tex`, and `l.N` are lines of that file.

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
(`SetRel.fiberArgminSupOrTop`).  Since `φ` is gauge invariant
(`CoreLean.WilsonLoop.cubePlaqValue_gauge`), this is `φ` at any one minimiser as soon as the
minimisers form one gauge orbit (`CoreLean.WilsonLoop.cubeTest_eq_of_forall_gauge`), and in
particular at the axial representative of the Core (`CoreLean.WilsonLoop.cubeTest_eq_of_isMinimal`
in `Core/MinimalOrbit.lean`).

## Departures from the Core

* **The domain `𝒪_W` of the averages read.**  The average is continuous only where the loops lie
  in the ball of radius `r_G` (`def:average`).  The fibre of `cubeGraph` over `V_j` is
  `𝔘_W(a^v_0) ∩ 𝔙_W(V_□) ∩ 𝒪_W`, where `𝒪_W = avgDomainOn D W V_□`
  (`CoreLean.WilsonLoop.layerAvgDomain`) asks the first branch of `eq:average` exactly for the
  averages which the constraints of the minimal sequence `D` of order `j` read: for every bond `c`
  of a layer `Γ_i` with both ends in `W = □^{∼4}`, the averages of the orders `l + 1 ≤ i` at the
  bonds of `T^{(l+1)}` with both ends in the blocks `B^i(c₋) ∪ B^i(c₊)`, on which `M^i(U)(c)`
  depends (the locality of the average, `lem:average`(ii),
  `CoreLean.WilsonLoop.continuousOn_blockAverage_apply`).  On `𝒪_W` these averages are
  continuous, and the data `V_□` of the orders `i ≤ j` are continuous in `V_j` everywhere
  (`CoreLean.WilsonLoop.continuous_cubeData_of_le`), which makes the graph closed.  There is no
  condition on `V_j`: the straight extension lies in `𝒪_W` for every `V_j`
  (`CoreLean.WilsonLoop.straightExt_mem_layerAvgDomain`).  (Earlier
  versions asked the first branch at every order `i ≤ k` and every bond, which fails for general
  `V_j`, and then at every bond of `T^{(i)}`, `i ≤ j`, with both ends in `W`, which near `∂W`
  needs a smallness condition depending on `j`.)  The hypothesis `hO` of the identification,
  `𝔘_W(a^v_0) ∩ 𝔙_W(V_□) ⊆ 𝒪_W`, is the remark after `def:average` with
  `lem:average-domain`(i) and `prop:regular-averages`(ii); it is proved for
  `0 ≤ a^v_0 ≤ c₂`, a condition uniform in `j`, and `2L ≤ 27 M_c`, which the Core's `M_c` satisfies
  (`CoreLean.WilsonLoop.cubeTest_eq_of_isMinimal_of_small` in
  `CoreLean.WilsonLoop.Core.AveragePlaquettes`).
* **Regularity with a constant `ε₁ ≤ a^v_1`** is regularity with the constant `a^v_1`, since the
  condition of `def:regular-data` is monotone in the constant; the test uses the latter.
* **The minimal configuration** of the Core is replaced by the supremum over all minimisers (no
  choice).  The identification needs that the minimisers form one orbit of `𝒢_𝐁`; the Core states
  the orbit property for the *critical* configurations (`thm:minimiser`(ii)), and the property of
  the minimisers, called (i′) here, follows from the strict convexity in its proof (l.6883,
  `lem:slice-convexity`, `lem:admissible-explicit`(iii)) but is not stated in the Core.
  `CoreLean.WilsonLoop.MinimalOrbit` (`Core/MinimalOrbit.lean`) carries (i), (i′) and (ii); it
  holds at the numbers of `CoreLean.WilsonLoop.exists_isMinimalOrbit`.
* **The axial gauge** (`def:axial-gauge`, l.4641) is not formalised; it is not needed, since the
  value at the axial minimiser is the value at every minimiser
  (`CoreLean.WilsonLoop.cubeTest_eq_of_isMinimal` holds for every minimal `U`).
* **The scale `j = 0`.**  The definition makes sense for every `j ≤ k`; the Core uses it for
  `j ≥ 1`, and at `j = 0` uses the plaquettes of `V₀` itself (`CoreLean.WilsonLoop.plaqTest`).

## Main definitions

* `CoreLean.WilsonLoop.cubeGraph`: the closed graph `{(V_j, U) | U ∈ 𝔘_W(α) ∩ 𝔙_W(V_□) ∩ 𝒪_W}`.
* `CoreLean.WilsonLoop.cubeTestValue`: `φ(U) = sup_{p ⊂ □^∼} (a_j/a₀)² |U(∂p) - 1|` in `[0, ∞]`.
* `CoreLean.WilsonLoop.cubeTest`: the plaquette test `f_□(V_j)`.
* `CoreLean.WilsonLoop.cubeSoftPiece`: the term `P` of the soft decomposition of a measure on the
  gauge fields of `T^{(j)}` by the tests of the cubes of `𝗌_j` in a finite set.
* `CoreLean.WilsonLoop.cubeTestProduct`: the test function `χ_j(X)` of the step `j`
  ([WL] `eq:test-function`); `CoreLean.WilsonLoop.CubeTestParams`, its numbers bundled, with
  `CubeTestParams.testProduct`.

## Main results

* `CoreLean.WilsonLoop.isClosed_cubeGraph`: the graph is closed.
* `CoreLean.WilsonLoop.measurable_cubeTest`: the test is Borel measurable.
* `CoreLean.WilsonLoop.cubeTestValue_gauge`, `CoreLean.WilsonLoop.cubeTest_eq_of_forall_gauge`:
  the test reads the minimisers only through the gauge invariant `φ`.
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

/-! ### The graph of the problem of a cube -/

section Graph

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (C : CubeSystem)
  (hr : G.IsLogRadius r) (eMc M₁ : ℕ) (heMc : eMc ≤ C.mT) (j : ℕ) (hj : j ≤ C.k)
  (c : (C.s j hj).Idx) (hG : G.LieInput)

/-- The background `V₀ = Q^{s*}_j V_j` by which the fields on `□^{∼4}` are continued depends
continuously on `V_j`. -/
theorem continuous_cubeData_background :
    Continuous fun V : GField G (C.cellNum j) ↦ (cubeData C hr j hj V).background := by
  simp only [Data.background, cubeData, Nat.zero_le, ↓reduceDIte, fieldAverage, averagePow_zero, id]
  exact (GField.continuous_cast _).comp ((GField.continuous_cast _).comp
    (continuous_straightExt C.toScales j hj))

/-- The graph of the problem of the cube `c` of `𝗌_j` (Core, `def:cube-minimiser`(ii)): the pairs
of a gauge field `V_j` of `T^{(j)}` and of a field `U` on `W = □^{∼4}` in
`𝔘_W(α) ∩ 𝔙_W(V_□) ∩ 𝒪_W`, where `𝒪_W = avgDomainOn D W V_□` asks the first branch of
`eq:average` only for the averages which the constraints of the layers read
(`CoreLean.WilsonLoop.layerAvgDomain`). -/
def cubeGraph (α : ℝ) :
    Set (GField G (C.cellNum j) × SupportField G (cubeSupport C j hj c 4)) :=
  {p | p.2 ∈ cubeConstraintSet C hr eMc M₁ heMc j hj c hG α p.1 ∩
    avgDomainOn hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4)
      (cubeData C hr j hj p.1)}

/-- **The graph of the problem of a cube is closed.**  The constraints of the orders `i ≤ j` read
the averages at the bonds of the layers with both ends in `□^{∼4}`, which are continuous on `𝒪_W`
(`CoreLean.WilsonLoop.continuousOn_fieldAverage_layerAvgDomain`), and the data of these orders are
continuous in `V_j` (`CoreLean.WilsonLoop.continuous_cubeData_of_le`); there are no constraints
of the orders `i > j` (`CoreLean.WilsonLoop.cubeSeq_Ω_succ`). -/
theorem isClosed_cubeGraph (α : ℝ) : IsClosed (cubeGraph C hr eMc M₁ heMc j hj c hG α) := by
  set W := cubeSupport C j hj c 4
  set D := cubeSeq C eMc M₁ heMc j hj c
  set E : GField G (C.cellNum j) × SupportField G W → GField G C.size :=
    fun p ↦ p.2.extend (cubeData C hr j hj p.1).background with hE_def
  have hE : Continuous E := SupportField.continuous_extend_prod.comp
    (((continuous_cubeData_background C hr j hj).comp continuous_fst).prodMk continuous_snd)
  set K := {p : GField G (C.cellNum j) × SupportField G W | E p ∈ layerAvgDomain hr D W}
  have hK : IsClosed K := (isClosed_layerAvgDomain hr D W).preimage hE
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
    isClosed_inter_iInter_of_inter hK fun b ↦ isClosed_inter_iInter_of_inter hK fun hb ↦
    isClosed_inter_iInter_of_inter hK fun hb1 ↦ isClosed_inter_iInter_of_inter hK fun hb2 ↦ ?_
  rcases Nat.lt_or_ge j i with hji | hij
  · exact absurd hb (D.notMem_layerBonds_of_lt (cubeSeq_Ω_succ C eMc M₁ heMc j hj c) hi hji b)
  refine isClosed_inter_setOf_eq hK ?_ ?_
  · exact (continuousOn_fieldAverage_layerAvgDomain hi hb hb1 hb2).comp
      hE.continuousOn fun p hp ↦ hp
  · exact ((continuous_apply b.2).comp ((continuous_apply b.1).comp
      ((continuous_cubeData_of_le C hr hj hij).comp continuous_fst))).continuousOn

variable {C hr eMc M₁ heMc j hj c hG}

/-- Where the constraint set lies in `𝒪_W`, the fibre of the graph is the constraint set
`𝔘_W(α) ∩ 𝔙_W(V_□)` of the Core. -/
theorem mk_mem_cubeGraph_iff {α : ℝ} {V : GField G (C.cellNum j)}
    (hO : cubeConstraintSet C hr eMc M₁ heMc j hj c hG α V ⊆
      avgDomainOn hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4)
        (cubeData C hr j hj V))
    {U : SupportField G (cubeSupport C j hj c 4)} :
    (V, U) ∈ cubeGraph C hr eMc M₁ heMc j hj c hG α ↔
      U ∈ cubeConstraintSet C hr eMc M₁ heMc j hj c hG α V :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, hO h⟩⟩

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
over the minimisers `U` of the action `A_W` on `𝔘_W(a^v_0) ∩ 𝔙_W(V_□) ∩ 𝒪_W`, and `∞` if this set
is empty.  See the module docstring for the departures from the Core. -/
def cubeTest (V : GField G (C.cellNum j)) : ℝ≥0∞ :=
  if IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v V then
    SetRel.fiberArgminSupOrTop (cubeGraph C hr eMc M₁ heMc j hj c hG a₀v)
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
  exact SetRel.measurable_fiberArgminSupOrTop
    (isClosed_cubeGraph C hr eMc M₁ heMc j hj c hG a₀v)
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
      SetRel.fiberArgminSupOrTop (cubeGraph C hr eMc M₁ heMc j hj c hG a₀v)
        (fun U ↦ (SupportField.action U : EReal)) (cubeTestValue C j hj c) V := by
  simp only [cubeTest, h, ↓reduceIte]

/-- A finite test has regular data, and a nonempty fibre. -/
theorem isRegularCubeData_of_cubeTest_ne_top {V : GField G (C.cellNum j)}
    (h : cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V ≠ ⊤) :
    IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v V ∧
      (Prod.mk V ⁻¹' cubeGraph C hr eMc M₁ heMc j hj c hG a₀v).Nonempty := by
  by_cases hreg : IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v V
  · refine ⟨hreg, not_not.1 fun hne ↦ h ?_⟩
    rw [cubeTest_of_isRegularCubeData hreg, SetRel.fiberArgminSupOrTop_of_not_nonempty hne]
  · exact absurd (cubeTest_of_not_isRegularCubeData hreg) h

/-- With regular data, `φ` at every minimiser is at most the test. -/
theorem cubeTestValue_le_cubeTest {V : GField G (C.cellNum j)}
    (hreg : IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v V)
    {U : SupportField G (cubeSupport C j hj c 4)}
    (hU : U ∈ SetRel.fiberArgmin (cubeGraph C hr eMc M₁ heMc j hj c hG a₀v)
      (fun U ↦ (SupportField.action U : EReal)) V) :
    cubeTestValue C j hj c U ≤ cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V := by
  have hne : (Prod.mk V ⁻¹' cubeGraph C hr eMc M₁ heMc j hj c hG a₀v).Nonempty := ⟨U, hU.1⟩
  rw [cubeTest_of_isRegularCubeData hreg, SetRel.fiberArgminSupOrTop_of_nonempty hne]
  exact le_biSup (cubeTestValue C j hj c) hU

/-- **The test reads the minimisers only through `φ`.**  Let the data be regular, let the
constraint set lie in `𝒪_W`, and let `U` be a minimal field (`def:minimal`).  If
every minimal field is a gauge transform of `U`, then `f_□(V_j) = φ(U)`. -/
theorem cubeTest_eq_of_forall_gauge {V : GField G (C.cellNum j)}
    (hreg : IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v V)
    (hO : cubeConstraintSet C hr eMc M₁ heMc j hj c hG a₀v V ⊆
      avgDomainOn hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4)
        (cubeData C hr j hj V))
    {U : SupportField G (cubeSupport C j hj c 4)}
    (hU : IsMinimal hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG a₀v
      (cubeData C hr j hj V) U)
    (horb : ∀ U', IsMinimal hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG a₀v
      (cubeData C hr j hj V) U' → ∃ u : Site C.size → G.carrier, U' = U.gauge u) :
    cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V = cubeTestValue C j hj c U := by
  set Γ := cubeGraph C hr eMc M₁ heMc j hj c hG a₀v
  set A : SupportField G (cubeSupport C j hj c 4) → EReal := fun U ↦ (U.action : EReal)
  have hΓ : Prod.mk V ⁻¹' Γ = cubeConstraintSet C hr eMc M₁ heMc j hj c hG a₀v V :=
    Set.ext fun _ ↦ mk_mem_cubeGraph_iff hO
  -- the minimisers of the fibre are the minimal fields
  have hmem : ∀ U', U' ∈ SetRel.fiberArgmin Γ A V ↔ IsMinimal hr (cubeSeq C eMc M₁ heMc j hj c)
      (cubeSupport C j hj c 4) hG a₀v (cubeData C hr j hj V) U' := fun U' ↦ by
    rw [SetRel.mem_fiberArgmin_iff_isMinOn, ← Set.mem_preimage (f := Prod.mk V), hΓ]
    simp only [IsMinimal, isMinOn_iff, A, EReal.coe_le_coe_iff, cubeConstraintSet]
  have hne : (Prod.mk V ⁻¹' Γ).Nonempty := ⟨U, ((hmem U).2 hU).1⟩
  rw [cubeTest_of_isRegularCubeData hreg, SetRel.fiberArgminSupOrTop_of_nonempty hne]
  refine le_antisymm (iSup₂_le fun U' hU' ↦ ?_) (le_biSup (cubeTestValue C j hj c) ((hmem U).2 hU))
  obtain ⟨u, rfl⟩ := horb U' ((hmem U').1 hU')
  rw [cubeTestValue_gauge]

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
      ∀ U ∈ SetRel.fiberArgmin (cubeGraph C hr eMc M₁ heMc j hj c hG a₀v)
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

/-- **The test function `χ_j(X)` of the step `j` on a set `X`** (Core, `def:soft-test`; [WL]
`eq:test-function`): the product `∏_{□ ⊂ X} χ̄(f_□(V_j) / t)` over the cubes `□` of `𝗌_j`
contained in `X` of the soft test functions of the plaquette tests, at the threshold `t`; the
Core takes `t = ε_j` and `X` a union of cubes of `𝗌_j`.  For `X = Ω_j` it is the factor
`χ_j(Ω_j)` of the function under the operation of a term (Core, `eq:density`). -/
def cubeTestProduct (κ : ℝ) (t : ℝ≥0∞) (X : Finset (Site C.size))
    (V : GField G (C.cellNum j)) : ℝ :=
  softProduct κ t (fun c ↦ cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V) ((C.s j hj).inner X)

theorem cubeTestProduct_mem_Icc (κ : ℝ) (t : ℝ≥0∞) (X : Finset (Site C.size))
    (V : GField G (C.cellNum j)) :
    cubeTestProduct C hr eMc M₁ heMc j hj hG a₀v a₁v κ t X V ∈ Set.Icc (0 : ℝ) 1 :=
  softProduct_mem_Icc _ _ _ _

theorem measurable_cubeTestProduct (hκ : 0 < κ) (t : ℝ≥0∞) (X : Finset (Site C.size)) :
    Measurable (cubeTestProduct C hr eMc M₁ heMc j hj hG a₀v a₁v κ t X) :=
  measurable_softProduct hκ (fun c ↦ measurable_cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v) _

end Soft

/-! ### The numbers of the plaquette tests, bundled -/

/-- **The numbers of the plaquette tests** `f_□` of Core `def:cube-minimiser`(ii): a log radius
`r_G` of the gauge group (`hr`: Core `lem:logarithm`(ii), the logarithm on the ball of radius
`r_G` about `1`, on which the averages are defined), the closure of `𝔤` under sums and `i[·, ·]`
(`hG`: the first sentence of Core `lem:lie-algebra`, a named input), the exponent `eMc` of the
block size `M_c = L^{eMc}` of the minimal sequences of the cubes (`def:minimal-sequence`,
`eq:layer-condition`) with `heMc : eMc ≤ m_𝕋` (the bound on the block exponent of a sequence of
domains, `DomainSeq`), the distance `M₁` of the first domain of these sequences from the
complement (the block size of `thm:minimiser`), and the numbers `a^v_0`, `a^v_1` of the
minimisers. -/
structure CubeTestParams (C : CubeSystem) (G : GaugeGroup N) where
  /-- The log radius `r_G` of the gauge group. -/
  r : ℝ
  /-- `r_G` is a log radius of the group (Core, `lem:logarithm`(ii)). -/
  hr : G.IsLogRadius r
  /-- `𝔤` is closed under sums and `i[·, ·]` (Core, `lem:lie-algebra`). -/
  hG : G.LieInput
  /-- The exponent of the block size `M_c = L^{eMc}` of the minimal sequences of the cubes. -/
  eMc : ℕ
  /-- `eMc ≤ m_𝕋`, the bound on the block exponent of a sequence of domains. -/
  heMc : eMc ≤ C.mT
  /-- The distance `M₁` of the first domain of the minimal sequences from the complement. -/
  M₁ : ℕ
  /-- The number `a^v_0` of the minimisers. -/
  a₀v : ℝ
  /-- The number `a^v_1` of the minimisers. -/
  a₁v : ℝ

namespace CubeTestParams

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (P : CubeTestParams C G)

/-- The plaquette test `f_□(V_j)` of a cube `□` of `𝗌_j` (`cubeTest`) at the numbers `P`. -/
def test (j : ℕ) (hj : j ≤ C.k) (c : (C.s j hj).Idx) (V : GField G (C.cellNum j)) : ℝ≥0∞ :=
  cubeTest C P.hr P.eMc P.M₁ P.heMc j hj c P.hG P.a₀v P.a₁v V

/-- The plaquette test at the numbers `P` is a Borel function of the field. -/
theorem measurable_test (j : ℕ) (hj : j ≤ C.k) (c : (C.s j hj).Idx) :
    Measurable (P.test j hj c) :=
  measurable_cubeTest ..

/-- The test function `χ_j(X)` (`cubeTestProduct`) at the numbers `P`. -/
def testProduct (j : ℕ) (hj : j ≤ C.k) (κ : ℝ) (t : ℝ≥0∞) (X : Finset (Site C.size))
    (V : GField G (C.cellNum j)) : ℝ :=
  cubeTestProduct C P.hr P.eMc P.M₁ P.heMc j hj P.hG P.a₀v P.a₁v κ t X V

/-- The test function `χ_j(X)` is the product of the soft test functions of the plaquette tests
of the cubes of `𝗌_j` in `X`. -/
theorem testProduct_eq_softProduct (j : ℕ) (hj : j ≤ C.k) (κ : ℝ) (t : ℝ≥0∞)
    (X : Finset (Site C.size)) (V : GField G (C.cellNum j)) :
    P.testProduct j hj κ t X V = softProduct κ t (fun c ↦ P.test j hj c V) ((C.s j hj).inner X) :=
  rfl

/-- The test function `χ_j(X)` takes its values in `[0, 1]`. -/
theorem testProduct_mem_Icc (j : ℕ) (hj : j ≤ C.k) (κ : ℝ) (t : ℝ≥0∞) (X : Finset (Site C.size))
    (V : GField G (C.cellNum j)) : P.testProduct j hj κ t X V ∈ Set.Icc (0 : ℝ) 1 :=
  cubeTestProduct_mem_Icc ..

/-- The test function `χ_j(X)` is a measurable function of the field, for a positive softness. -/
theorem measurable_testProduct (j : ℕ) (hj : j ≤ C.k) {κ : ℝ} (hκ : 0 < κ) (t : ℝ≥0∞)
    (X : Finset (Site C.size)) : Measurable (P.testProduct j hj κ t X) :=
  measurable_cubeTestProduct C P.hr P.eMc P.M₁ P.heMc j hj P.hG P.a₀v P.a₁v hκ t X

end CubeTestParams

end WilsonLoop

end CoreLean
