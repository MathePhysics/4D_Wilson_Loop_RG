import CoreLean.WilsonLoop.Core.CriticalFields

/-!
# The minimal orbit on a support, and the plaquette test of a cube at a minimiser

`thm:minimiser`(i), (ii) of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, l.5604, proof
l.6883), stated on a support by `thm:support` (l.7026): for data regular with a constant
`ε₁ ≤ a^v_1` there is a field `U ∈ 𝔘(B₃ ε₁) ∩ 𝔙(V)` minimal in `𝔘(a^v_0) ∩ 𝔙(V)`, and the
critical configurations in `𝔘(a^v_0) ∩ 𝔙(V)` form exactly the orbit of `U` under the group
`𝒢_𝐁` of the gauge transformations trivial on the determining set.  This theorem is not proved
here (nor upstream): it is the named hypothesis `CoreLean.WilsonLoop.MinimalOrbit`, which this
file states with the critical fields of `def:minimal`(i) (`CoreLean.WilsonLoop.IsCritical`,
`Core/CriticalFields.lean`), and from which it identifies the plaquette test of a cube
(`Core/CubeTest.lean`) with the test of the Core.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.detGauges`: `𝒢_𝐁`.
* `CoreLean.WilsonLoop.MinimalOrbit`: `thm:minimiser`(i), (i′), (ii) on a support, as a `Prop`.

## Main statements

* `CoreLean.WilsonLoop.MinimalOrbit.minimiserExists`: `MinimalOrbit` contains
  `CoreLean.WilsonLoop.MinimiserExists`.
* `CoreLean.WilsonLoop.MinimalOrbit.isCritical_iff_exists_detGauges`: under `MinimalOrbit`, the
  critical fields are the gauge transforms of any minimal field by `𝒢_𝐁`.
* `CoreLean.WilsonLoop.cubeTest_eq_of_isMinimal`: under `MinimalOrbit`, `f_□(V_j) = φ(U)` for
  every minimal `U`, in particular for `U_{j,□}(V_j)`; `CoreLean.WilsonLoop.exists_cubeTest_eq`:
  such a `U` exists in `𝔘_W(B₃ a^v_1)`, so that the test is finite;
  `CoreLean.WilsonLoop.cubeTest_eq_of_isMinimal_of_small`: the same with no hypothesis on the
  domain of the averages, for `0 ≤ a^v_0 ≤ c₂`.

## Implementation notes

* **(i′).**  The Core states the orbit property for the *critical* configurations (ii).  The
  identification of the test needs it for the *minimal* ones, called (i′) here: it follows from
  the strictness of the minimum in the Core's proof of (i) (l.6883, `lem:slice-convexity`,
  `lem:admissible-explicit`(iii)) but is not stated in the Core.  It does not follow from (ii)
  and `lem:critical`(ii) (`CoreLean.WilsonLoop.IsMinimal.isCritical`), which makes a
  minimal field critical only with a strict margin in its plaquette bound.
* **`𝒢_𝐁`** is the set of the gauge transformations of the fine sites equal to `1` at the points
  of the determining set `𝐁 = ⨆_j Γ_j`, a point `y ∈ T^{(j)}` being the centre of its block
  (the convention of `CoreLean.WilsonLoop.DomainSeq.layerBonds`).
* **The critical fields of a cube.**  On the problem of a cube `IsCritical` is the Core's notion
  of `def:support`(iii): `□^{∼4}` has upstream's collar for its minimal sequence when `M₁ ≥ 2L`
  (`CoreLean.WilsonLoop.cubeSeq_supportCollar`), and `(ii)` of `MinimalOrbit` there is restated
  with upstream's supported critical fields in
  `CoreLean.WilsonLoop.MinimalOrbit.supported_iff_exists_detGauges_cubeSeq`
  (`Core/CubeCollar.lean`).
* **The constants.**  `MinimalOrbit` is stated for given numbers `a^v_0`, `a^v_1`, `B₃` and a
  given sequence and support; the Core's theorem chooses them (depending on `L` and `G` only) and
  then holds for every sequence with `R ≥ R₂`.

## References

* Core, `def:regular-fields`, `def:minimal`, `thm:minimiser`(i), (ii), `thm:support`,
  `def:cube-minimiser`(ii), `eq:plaquette-test`.
-/

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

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

variable [NeZero R] (hr : G.IsLogRadius r) (D : DomainSeq S e he R) (W : Finset (Site S.size))
  (hG : G.LieInput)

/-- **The minimal orbit on a support** (Core, `thm:minimiser`(i), (ii) with `thm:support`, and the
statement (i′) on the minimisers), for given numbers `a^v_0`, `a^v_1`, `B₃`.  The critical fields
are those of `def:minimal`(i), with the operator `Q(U)` of `def:operators`
(`CoreLean.WilsonLoop.IsCritical`).  It is a hypothesis, not proved here. -/
structure MinimalOrbit (a₀v a₁v B₃ : ℝ) : Prop where
  /-- `thm:minimiser`(i) and (ii): for data regular with a constant `ε₁ ≤ a^v_1` there is a field
  `U ∈ 𝔘_W(B₃ ε₁) ∩ 𝔙_W(V)` minimal in `𝔘_W(a^v_0) ∩ 𝔙_W(V)`, and the critical configurations in
  `𝔘_W(a^v_0) ∩ 𝔙_W(V)` form exactly the orbit of `U` under `𝒢_𝐁`. -/
  exists_isMinimal : ∀ (V : Data G S) (ε₁ : ℝ), ε₁ ≤ a₁v → IsRegularData hr D W V ε₁ →
    ∃ U ∈ regularFields D W hG (B₃ * ε₁), IsMinimal hr D W hG a₀v V U ∧
      ∀ U', IsCritical hr D W hG a₀v V U' ↔ ∃ u ∈ D.detGauges G, U' = U.gauge u
  /-- (i′): the minimal fields in `𝔘_W(a^v_0) ∩ 𝔙_W(V)` form one orbit of `𝒢_𝐁`.  This is not
  stated in the Core; it follows from the strictness of the minimum in its proof of (i) (l.6883,
  `lem:slice-convexity`) and `lem:admissible-explicit`(iii). -/
  isMinimal_orbit : ∀ (V : Data G S) (ε₁ : ℝ), ε₁ ≤ a₁v → IsRegularData hr D W V ε₁ →
    ∀ U U', IsMinimal hr D W hG a₀v V U → IsMinimal hr D W hG a₀v V U' →
      ∃ u ∈ D.detGauges G, U' = U.gauge u

variable {hr D W hG} {a₀v a₁v B₃ : ℝ}

/-- The hypothesis `MinimalOrbit` contains the existence statement `MinimiserExists`. -/
theorem MinimalOrbit.minimiserExists (H : MinimalOrbit hr D W hG a₀v a₁v B₃) :
    MinimiserExists hr D W hG a₀v a₁v B₃ :=
  fun V ε₁ hε₁ hV ↦
    let ⟨U, hU, hmin, _⟩ := H.exists_isMinimal V ε₁ hε₁ hV
    ⟨U, hU, hmin⟩

/-- Under `MinimalOrbit`, for regular data the critical fields in `𝔘_W(a^v_0) ∩ 𝔙_W(V)` are the
gauge transforms by `𝒢_𝐁` of *any* minimal field (`thm:minimiser`(ii) with (i′)). -/
theorem MinimalOrbit.isCritical_iff_exists_detGauges (H : MinimalOrbit hr D W hG a₀v a₁v B₃)
    {V : Data G S} {ε₁ : ℝ} (hε₁ : ε₁ ≤ a₁v) (hV : IsRegularData hr D W V ε₁) {U : SupportField G W}
    (hU : IsMinimal hr D W hG a₀v V U) (U' : SupportField G W) :
    IsCritical hr D W hG a₀v V U' ↔ ∃ u ∈ D.detGauges G, U' = U.gauge u := by
  obtain ⟨U₀, -, hmin₀, horb⟩ := H.exists_isMinimal V ε₁ hε₁ hV
  obtain ⟨v, hv, rfl⟩ := H.isMinimal_orbit V ε₁ hε₁ hV U₀ U hmin₀ hU
  rw [horb]
  refine ⟨fun ⟨u, hu, h⟩ ↦ ⟨u * v⁻¹, fun i hi y hy ↦ ?_, ?_⟩,
    fun ⟨u, hu, h⟩ ↦ ⟨u * v, fun i hi y hy ↦ ?_, ?_⟩⟩
  · simp [hu i hi y hy, hv i hi y hy]
  · rw [h, SupportField.gauge_gauge, inv_mul_cancel_right]
  · simp [hu i hi y hy, hv i hi y hy]
  · rw [h, SupportField.gauge_gauge]

/-- Under `MinimalOrbit`, for regular data every minimal field is critical. -/
theorem MinimalOrbit.isCritical_of_isMinimal (H : MinimalOrbit hr D W hG a₀v a₁v B₃)
    {V : Data G S} {ε₁ : ℝ} (hε₁ : ε₁ ≤ a₁v) (hV : IsRegularData hr D W V ε₁)
    {U : SupportField G W} (hU : IsMinimal hr D W hG a₀v V U) :
    IsCritical hr D W hG a₀v V U :=
  (H.isCritical_iff_exists_detGauges hε₁ hV hU U).2
    ⟨1, fun _ _ _ _ ↦ rfl, (SupportField.gauge_one U).symm⟩

end MinimalOrbit

/-! ### The plaquette test of a cube at a minimiser -/

section Test

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {C : CubeSystem}
  {hr : G.IsLogRadius r} {eMc M₁ : ℕ} {heMc : eMc ≤ C.mT} {j : ℕ} {hj : j ≤ C.k}
  {c : (C.s j hj).Idx} {hG : G.LieInput} {a₀v a₁v : ℝ}

/-- **Identification with the test of the Core.**  Under the hypothesis `MinimalOrbit` for the
problem of the cube (`thm:minimiser`(i), (i′), (ii) with `thm:support`), if the data are regular
and the constraint set lies in `𝒪_W`, then `f_□(V_j) = φ(U)` for every
minimal field `U`; in particular for the minimal configuration `U_{j,□}(V_j)` in the axial gauge
of `def:cube-minimiser`(ii), so that `cubeTest` is the `f_□` of `eq:plaquette-test`. -/
theorem cubeTest_eq_of_isMinimal {B₃ : ℝ}
    (H : MinimalOrbit hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG a₀v a₁v B₃)
    {V : GField G (C.cellNum j)} (hreg : IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v V)
    (hO : cubeConstraintSet C hr eMc M₁ heMc j hj c hG a₀v V ⊆
      avgDomainOn hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4)
        (cubeData C hr j hj V))
    {U : SupportField G (cubeSupport C j hj c 4)}
    (hU : IsMinimal hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG a₀v
      (cubeData C hr j hj V) U) :
    cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V = cubeTestValue C j hj c U :=
  cubeTest_eq_of_forall_gauge hreg hO hU fun U' hU' ↦
    let ⟨u, _, hu⟩ := H.isMinimal_orbit _ a₁v le_rfl hreg U U' hU hU'
    ⟨u, hu⟩

/-- Under the hypotheses of `cubeTest_eq_of_isMinimal`, a minimal field `U ∈ 𝔘_W(B₃ a^v_1)` exists
and `f_□(V_j) = φ(U) < ∞`. -/
theorem exists_cubeTest_eq {B₃ : ℝ}
    (H : MinimalOrbit hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG a₀v a₁v B₃)
    {V : GField G (C.cellNum j)} (hreg : IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v V)
    (hO : cubeConstraintSet C hr eMc M₁ heMc j hj c hG a₀v V ⊆
      avgDomainOn hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4)
        (cubeData C hr j hj V)) :
    ∃ U ∈ regularFields (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG (B₃ * a₁v),
      IsMinimal hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG a₀v
        (cubeData C hr j hj V) U ∧
      cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V = cubeTestValue C j hj c U ∧
      cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V ≠ ⊤ := by
  obtain ⟨U, hU, hmin, -⟩ := H.exists_isMinimal _ a₁v le_rfl hreg
  have h := cubeTest_eq_of_isMinimal H hreg hO hmin
  exact ⟨U, hU, hmin, h, h ▸ ENNReal.ofReal_ne_top⟩

end Test

/-! ### The test of a cube with no hypothesis on the domain -/

section Cube

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} (hr : G.IsLogRadius r)
  (C : CubeSystem) {eMc M₁ : ℕ} {heMc : eMc ≤ C.mT} {j : ℕ} {hj : j ≤ C.k} {c : (C.s j hj).Idx}
  {hG : G.LieInput} {a₀v : ℝ}

/-- **Identification with the test of the Core with no hypothesis on the domain**: under
`MinimalOrbit`, regular data, `0 ≤ a^v_0 ≤ c₂` and `2L ≤ 27 M_c`, `f_□(V_j) = φ(U)` for every
minimal field `U` (`CoreLean.WilsonLoop.cubeTest_eq_of_isMinimal`).  The condition on `a^v_0` is
uniform in the scale `j`, as in the Core. -/
theorem cubeTest_eq_of_isMinimal_of_small {a₁v B₃ : ℝ}
    (H : MinimalOrbit hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG a₀v a₁v B₃)
    (hM : 2 * C.L ≤ 27 * C.L ^ eMc) (ha : 0 ≤ a₀v) (hc : a₀v ≤ regAvgSmallConst G r C.L)
    {V : GField G (C.cellNum j)} (hreg : IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v V)
    {U : SupportField G (cubeSupport C j hj c 4)}
    (hU : IsMinimal hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG a₀v
      (cubeData C hr j hj V) U) :
    cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V = cubeTestValue C j hj c U :=
  cubeTest_eq_of_isMinimal H hreg (cubeConstraintSet_subset_avgDomainOn hr C hM ha hc V) hU

end Cube

end WilsonLoop

end CoreLean
