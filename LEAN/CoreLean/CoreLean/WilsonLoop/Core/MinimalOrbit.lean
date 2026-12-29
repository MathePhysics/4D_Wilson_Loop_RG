module

public import CoreLean.WilsonLoop.Core.CriticalFields

/-!
# The minimal orbit on a support, and the plaquette test of a cube at a minimiser

`thm:minimiser`(i), (ii) of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, and its
proof), stated on a support by `thm:support`: for data regular with a constant
`ε₁ ≤ a^v_1` there is a field `U ∈ 𝔘(B₃ ε₁) ∩ 𝔙(V)` minimal in `𝔘(a^v_0) ∩ 𝔙(V)`, and the
critical configurations in `𝔘(a^v_0) ∩ 𝔙(V)` form exactly the orbit of `U` under the group `𝒢_𝐁`
of the gauge transformations trivial on the determining set.  This file states the conclusion of
the theorem for *given* numbers `a^v_0`, `a^v_1`, `B₃`, a given sequence of domains and a given
set `W` (`CoreLean.WilsonLoop.CriticalOrbit`), and with the orbit of the minimisers (i′)
(`CoreLean.WilsonLoop.MinimalOrbit`), with the critical fields of `def:minimal`(i)
(`CoreLean.WilsonLoop.IsCritical`, `Core/CriticalFields.lean`).  From `MinimalOrbit` it
identifies the plaquette test of a cube (`Core/CubeTest.lean`) with the test of the Core.

The theorem of the Core, that these statements hold at its numbers on every support, is
`CoreLean.WilsonLoop.exists_isCriticalOrbit` and, with (i′),
`CoreLean.WilsonLoop.exists_isMinimalOrbit` (`Core/Minimiser.lean`), which also gives the results
of this file at those numbers without hypothesis.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.detGauges`: the subgroup `𝒢_𝐁` of the gauge transformations,
  acting on the fields on `W` by `SupportField.gauge`; its orbits are
  `MulAction.orbit (D.detGauges G) U` (`CoreLean.WilsonLoop.DomainSeq.mem_orbit_detGauges_iff`).
* `CoreLean.WilsonLoop.CriticalOrbit`: the conclusion of `thm:minimiser`(i), (ii) on `W`, for
  given numbers.
* `CoreLean.WilsonLoop.MinimalOrbit`: the same with (i′).

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.apply_centre_eq_one_of_mem_detGauges_of_mem_layerBonds`: for
  `2L ≤ RM`, an element of `𝒢_𝐁` is `1` at both ends of every bond of a layer.
* `CoreLean.WilsonLoop.CriticalOrbit.minimiserExists`: `CriticalOrbit` contains
  `CoreLean.WilsonLoop.MinimiserExists`.
* `CoreLean.WilsonLoop.CriticalOrbit.isCritical_iff_mem_orbit`: under `CriticalOrbit`, the
  critical fields form the orbit under `𝒢_𝐁` of any critical field;
  `CoreLean.WilsonLoop.MinimalOrbit.isCritical_iff_mem_orbit`: under `MinimalOrbit`, of any
  minimal field.
* `CoreLean.WilsonLoop.cubeTest_eq_of_isMinimal`: under `MinimalOrbit`, `f_□(V_j) = φ(U)` for
  every minimal `U`, in particular for `U_{j,□}(V_j)`; `CoreLean.WilsonLoop.exists_cubeTest_eq`:
  such a `U` exists in `𝔘_W(B₃ a^v_1)`, so that the test is finite;
  `CoreLean.WilsonLoop.cubeTest_eq_of_isMinimal_of_small`: the same with no hypothesis on the
  domain of the averages, for `0 ≤ a^v_0 ≤ c₂`.

## Implementation notes

* **Given numbers.**  The statements of this file hold for arbitrary numbers, sequences and sets
  `W` satisfying `CriticalOrbit` or `MinimalOrbit`; at the Core's numbers and on supports they
  are unconditional by `Core/Minimiser.lean`.
* **(i′).**  The Core states the orbit property for the *critical* configurations (ii).  The
  identification of the test needs it for the *minimal* ones, called (i′) here: it follows from
  the strictness of the minimum in the Core's proof of (i) ("Minimality", `lem:slice-convexity`,
  `lem:admissible-explicit`(iii)) but is not stated in the Core, whose remark after the theorem
  derives it only for the minimal fields in `𝔘(B₃ ε₁)`
  (`CoreLean.WilsonLoop.MinimiserConstants.IsCriticalOrbit.mem_orbit_of_isMinimal`).  It
  does not follow from (ii) and `lem:critical`(ii) (`CoreLean.WilsonLoop.IsMinimal.isCritical`),
  which makes a minimal field critical only with a strict margin in its plaquette bound.
* **`𝒢_𝐁`** is the subgroup of the gauge transformations of the fine sites equal to `1` at the
  points of the determining set `𝐁 = ⨆_j Γ_j`, a point `y ∈ T^{(j)}` being the centre of its
  block (the convention of `CoreLean.WilsonLoop.DomainSeq.layerBonds`).
* **The critical fields of a cube.**  On the problem of a cube `IsCritical` is the Core's notion
  of `def:support`(iii): `□^{∼4}` has upstream's collar for its minimal sequence when `M₁ ≥ 2L`
  (`CoreLean.WilsonLoop.cubeSeq_supportCollar`), and `(ii)` of `MinimalOrbit` there is restated
  with upstream's supported critical fields in
  `CoreLean.WilsonLoop.MinimalOrbit.supported_iff_mem_orbit_cubeSeq`
  (`Core/CubeCollar.lean`).

## References

* Core, `def:regular-fields`, `def:minimal`, `thm:minimiser`(i), (ii), `thm:support`,
  `def:cube-minimiser`(ii), `eq:plaquette-test`.
-/

@[expose] public section

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### The gauge transformations trivial on the determining set and the minimal orbit -/

section MinimalOrbit

variable {G : GaugeGroup N} {r : ℝ} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}

variable (G) in
/-- The group `𝒢_𝐁` of the gauge transformations of the fine sites which equal `1` on the
determining set `𝐁 = ⨆_{j ≤ k} Γ_j` of the sequence of domains (Core, `def:regular-fields`),
a point `y` of `Γ_j ⊆ T^{(j)}` being the centre of its block `B^j(y)`. -/
def DomainSeq.detGauges (D : DomainSeq S e he R) : Subgroup (GaugeTransform G.carrier S.size) where
  carrier := {u | ∀ i (hi : i ≤ S.k), ∀ y ∈ D.layer i hi, u ((S.cells i hi).centre y) = 1}
  mul_mem' hu hv i hi y hy := by
    rw [GaugeTransform.mul_apply, hu i hi y hy, hv i hi y hy, one_mul]
  one_mem' _ _ _ _ := rfl
  inv_mem' hu i hi y hy := by rw [GaugeTransform.inv_apply, hu i hi y hy, inv_one]

@[simp]
theorem DomainSeq.mem_detGauges {D : DomainSeq S e he R} {u : GaugeTransform G.carrier S.size} :
    u ∈ D.detGauges G ↔ ∀ i (hi : i ≤ S.k), ∀ y ∈ D.layer i hi, u ((S.cells i hi).centre y) = 1 :=
  Iff.rfl

/-- The orbit of a field on `W` under `𝒢_𝐁` consists of its gauge transforms by the elements of
`𝒢_𝐁`. -/
theorem DomainSeq.mem_orbit_detGauges_iff {D : DomainSeq S e he R} {W : Finset (Site S.size)}
    {U U' : SupportField G W} :
    U' ∈ MulAction.orbit (D.detGauges G) U ↔ ∃ u ∈ D.detGauges G, U' = U.gauge u :=
  ⟨fun ⟨g, hg⟩ ↦ ⟨g, g.2, hg.symm⟩, fun ⟨u, hu, h⟩ ↦ ⟨⟨u, hu⟩, h.symm⟩⟩

/-- **Both ends of a bond of a layer are centres of cubes of the determining set** (Core,
`def:regular-fields`; the step "`u ∈ 𝒢_𝐁`, for which `V^u = V`" of the proof of
`lem:problem-covariance`): for `2L ≤ RM`, an element `u ∈ 𝒢_𝐁` equals `1` at both ends of every
bond of the layer `Γ_j`.  An end in `Ω_j` is the centre of a cube of `Γ_j`; an end outside `Ω_j`
lies in `Ω_{j-1}` (`DomainSeq.bondCells_subset_Ω_pred`) and, a point of `T^{(j)} ⊆ T^{(j-1)}`, is
the centre of a cube of `Γ_{j-1}`. -/
theorem DomainSeq.apply_centre_eq_one_of_mem_detGauges_of_mem_layerBonds
    (hRM : 2 * S.L ≤ R * S.L ^ e) {D : DomainSeq S e he R} {u : GaugeTransform G.carrier S.size}
    (hu : u ∈ D.detGauges G) {j : ℕ} {hj : j ≤ S.k}
    {b : Fin 4 × Site (S.cellNum j)} (hb : b ∈ D.layerBonds j hj) :
    u ((S.cells j hj).centre b.2) = 1 ∧
      u ((S.cells j hj).centre (b.2 + unit (S.cellNum j) b.1 : Site (S.cellNum j))) = 1 := by
  have key : ∀ z : Site (S.cellNum j), (S.cells j hj).centre z ∈ S.bondCells hj b →
      (S.cells j hj).centre z ∉ D.Ω (j + 1) → u ((S.cells j hj).centre z) = 1 := by
    intro z hzb hz
    by_cases hzj : (S.cells j hj).centre z ∈ D.Ω j
    · exact hu j hj z (D.mem_layer.2 (Finset.mem_sdiff.2 ⟨hzj, hz⟩))
    obtain _ | i := j
    · exact absurd (D.Ω_zero ▸ Finset.mem_univ _) hzj
    -- the end outside `Ω_{i+1}` is a centre of a cube of `Γ_i`
    have hzi : (S.cells (i + 1) hj).centre z ∈ D.Ω i := D.bondCells_subset_Ω_pred hRM hj hb hzb
    set x := (S.cells (i + 1) hj).centre z
    have hx : (S.cells i (by omega)).centre ((S.cells i (by omega)).cubeOf x) = x :=
      CubeGrid.centre_cubeOf_eq_self_iff.2 fun μ ↦ Blocks.IsMul.of_mul (l := S.L) <| by
        change Blocks.IsMul (S.L ^ i * S.L) _
        rw [← pow_succ]
        exact (S.cells (i + 1) hj).isMul_centre z μ
    have h := hu i (by omega) ((S.cells i (by omega)).cubeOf x)
      (D.mem_layer.2 (Finset.mem_sdiff.2 ⟨hx ▸ hzi, hx ▸ hzj⟩))
    rwa [hx] at h
  obtain ⟨-, h₁, h₂⟩ := D.mem_layerBonds.1 hb
  exact ⟨key _ (S.centre_mem_bondCells_left hj b) h₁, key _ (S.centre_mem_bondCells_right hj b) h₂⟩

variable [CompactSpace G.carrier] [NeZero R] (hr : G.IsLogRadius r) (D : DomainSeq S e he R)
  (W : Finset (Site S.size)) (hG : G.LieInput)

/-- **The critical orbit of a minimiser on a support** (Core, `thm:minimiser`(i), (ii), on a
support by `thm:support`), for given numbers `a^v_0`, `a^v_1`, `B₃`: for data regular on `W` with
a constant `0 ≤ ε₁ ≤ a^v_1` there is a field `U ∈ 𝔘_W(B₃ ε₁) ∩ 𝔙_W(V)` minimal in
`𝔘_W(a^v_0) ∩ 𝔙_W(V)`, and the critical configurations in `𝔘_W(a^v_0) ∩ 𝔙_W(V)` form exactly the
orbit of `U` under `𝒢_𝐁`.  The critical fields are those of `def:minimal`(i), with the operator
`Q(U)` of `def:operators` (`CoreLean.WilsonLoop.IsCritical`).  That this holds at the Core's
numbers, for every sequence of domains and every support, is
`CoreLean.WilsonLoop.exists_isCriticalOrbit` (`Core/Minimiser.lean`). -/
def CriticalOrbit (a₀v a₁v B₃ : ℝ) : Prop :=
  ∀ (V : Data G S) (ε₁ : ℝ), 0 ≤ ε₁ → ε₁ ≤ a₁v → IsRegularData hr D W V ε₁ →
    ∃ U ∈ regularFields D W hG (B₃ * ε₁), IsMinimal hr D W hG a₀v V U ∧
      {U' | IsCritical hr D W hG a₀v V U'} = MulAction.orbit (D.detGauges G) U

/-- **The minimal orbit on a support**: `CriticalOrbit` (Core, `thm:minimiser`(i), (ii) with
`thm:support`) together with the statement (i′) that the minimal fields form one orbit of `𝒢_𝐁`,
for given numbers `a^v_0`, `a^v_1`, `B₃`.  That this holds at suitable numbers, for every sequence
of domains and every support, is `CoreLean.WilsonLoop.exists_isMinimalOrbit`
(`Core/Minimiser.lean`). -/
structure MinimalOrbit (a₀v a₁v B₃ : ℝ) : Prop where
  /-- `thm:minimiser`(i) and (ii). -/
  criticalOrbit : CriticalOrbit hr D W hG a₀v a₁v B₃
  /-- (i′): the minimal fields in `𝔘_W(a^v_0) ∩ 𝔙_W(V)` form one orbit of `𝒢_𝐁`.  This is not
  stated in the Core; it follows from the strictness of the minimum in its proof of (i)
  ("Minimality", `lem:slice-convexity`) and `lem:admissible-explicit`(iii). -/
  isMinimal_orbit : ∀ (V : Data G S) (ε₁ : ℝ), 0 ≤ ε₁ → ε₁ ≤ a₁v → IsRegularData hr D W V ε₁ →
    ∀ U U', IsMinimal hr D W hG a₀v V U → IsMinimal hr D W hG a₀v V U' →
      U' ∈ MulAction.orbit (D.detGauges G) U

variable {hr D W hG} {a₀v a₁v B₃ : ℝ}

/-- `CriticalOrbit` contains the existence statement `MinimiserExists` (`thm:minimiser`(i)). -/
theorem CriticalOrbit.minimiserExists (H : CriticalOrbit hr D W hG a₀v a₁v B₃) :
    MinimiserExists hr D W hG a₀v a₁v B₃ :=
  fun V ε₁ hε₁₀ hε₁ hV ↦
    let ⟨U, hU, hmin, _⟩ := H V ε₁ hε₁₀ hε₁ hV
    ⟨U, hU, hmin⟩

/-- Under `CriticalOrbit`, for regular data the critical fields in `𝔘_W(a^v_0) ∩ 𝔙_W(V)` form the
orbit under `𝒢_𝐁` of *any* critical field (`thm:minimiser`(ii)). -/
theorem CriticalOrbit.isCritical_iff_mem_orbit (H : CriticalOrbit hr D W hG a₀v a₁v B₃)
    {V : Data G S} {ε₁ : ℝ} (hε₁₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ a₁v) (hV : IsRegularData hr D W V ε₁)
    {U : SupportField G W} (hU : IsCritical hr D W hG a₀v V U) (U' : SupportField G W) :
    IsCritical hr D W hG a₀v V U' ↔ U' ∈ MulAction.orbit (D.detGauges G) U := by
  obtain ⟨U₀, -, -, horb⟩ := H V ε₁ hε₁₀ hε₁ hV
  have hU₀ : U ∈ MulAction.orbit (D.detGauges G) U₀ := horb ▸ hU
  rw [MulAction.orbit_eq_iff.2 hU₀, ← horb]; rfl

/-- `CriticalOrbit` for a smaller bound `a^v_1' ≤ a^v_1` of the regularity of the data and a
larger constant `B₃' ≥ B₃` of the regularity of the minimiser. -/
theorem CriticalOrbit.mono (H : CriticalOrbit hr D W hG a₀v a₁v B₃) {a₁v' B₃' : ℝ}
    (h : a₁v' ≤ a₁v) (hB : B₃ ≤ B₃') : CriticalOrbit hr D W hG a₀v a₁v' B₃' :=
  fun V ε₁ hε₁₀ hε₁ hV ↦
    let ⟨U, hU, hmin, horb⟩ := H V ε₁ hε₁₀ (hε₁.trans h) hV
    ⟨U, regularFields_mono (mul_le_mul_of_nonneg_right hB hε₁₀) hU, hmin, horb⟩

/-- `MinimalOrbit` for a smaller bound `a^v_1' ≤ a^v_1` of the regularity of the data and a larger
constant `B₃' ≥ B₃` of the regularity of the minimiser. -/
theorem MinimalOrbit.mono (H : MinimalOrbit hr D W hG a₀v a₁v B₃) {a₁v' B₃' : ℝ}
    (h : a₁v' ≤ a₁v) (hB : B₃ ≤ B₃') : MinimalOrbit hr D W hG a₀v a₁v' B₃' :=
  ⟨H.criticalOrbit.mono h hB,
    fun V ε₁ hε₁₀ hε₁ hV ↦ H.isMinimal_orbit V ε₁ hε₁₀ (hε₁.trans h) hV⟩

/-- The hypothesis `MinimalOrbit` contains the existence statement `MinimiserExists`. -/
theorem MinimalOrbit.minimiserExists (H : MinimalOrbit hr D W hG a₀v a₁v B₃) :
    MinimiserExists hr D W hG a₀v a₁v B₃ :=
  H.criticalOrbit.minimiserExists

/-- Under `MinimalOrbit`, for regular data every minimal field is critical. -/
theorem MinimalOrbit.isCritical_of_isMinimal (H : MinimalOrbit hr D W hG a₀v a₁v B₃)
    {V : Data G S} {ε₁ : ℝ} (hε₁₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ a₁v) (hV : IsRegularData hr D W V ε₁)
    {U : SupportField G W} (hU : IsMinimal hr D W hG a₀v V U) :
    IsCritical hr D W hG a₀v V U := by
  obtain ⟨U₀, -, hmin₀, horb⟩ := H.criticalOrbit V ε₁ hε₁₀ hε₁ hV
  have h : U ∈ {U' | IsCritical hr D W hG a₀v V U'} :=
    horb ▸ H.isMinimal_orbit V ε₁ hε₁₀ hε₁ hV U₀ U hmin₀ hU
  exact h

/-- Under `MinimalOrbit`, for regular data the critical fields in `𝔘_W(a^v_0) ∩ 𝔙_W(V)` form the
orbit under `𝒢_𝐁` of *any* minimal field (`thm:minimiser`(ii) with (i′)). -/
theorem MinimalOrbit.isCritical_iff_mem_orbit (H : MinimalOrbit hr D W hG a₀v a₁v B₃)
    {V : Data G S} {ε₁ : ℝ} (hε₁₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ a₁v) (hV : IsRegularData hr D W V ε₁)
    {U : SupportField G W} (hU : IsMinimal hr D W hG a₀v V U) (U' : SupportField G W) :
    IsCritical hr D W hG a₀v V U' ↔ U' ∈ MulAction.orbit (D.detGauges G) U :=
  H.criticalOrbit.isCritical_iff_mem_orbit hε₁₀ hε₁ hV
    (H.isCritical_of_isMinimal hε₁₀ hε₁ hV hU) U'

end MinimalOrbit

/-! ### The plaquette test of a cube at a minimiser -/

section Test

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {C : CubeSystem}
  {hr : G.IsLogRadius r} {eMc M₁ : ℕ} {heMc : eMc ≤ C.mT} {j : ℕ} {hj : j ≤ C.k}
  {c : (C.s j hj).Idx} {hG : G.LieInput} {a₀v a₁v : ℝ}

/-- **Identification with the test of the Core.**  Under `MinimalOrbit` for the problem of the
cube (`thm:minimiser`(i), (i′), (ii) with `thm:support`), if `a^v_1 ≥ 0` (the Core's
`a^v_1 > 0`), the data are regular and the constraint set lies in `𝒪_W`, then
`f_□(V_j) = φ(U)` for every minimal field `U`; in particular for the minimal configuration
`U_{j,□}(V_j)` in the axial gauge of `def:cube-minimiser`(ii), so that `cubeTest` is the `f_□`
of `eq:plaquette-test`. -/
theorem cubeTest_eq_of_isMinimal {B₃ : ℝ}
    (H : MinimalOrbit hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG a₀v a₁v B₃)
    (ha₁ : 0 ≤ a₁v) {V : GField G (C.cellNum j)}
    (hreg : IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v V)
    (hO : cubeConstraintSet C hr eMc M₁ heMc j hj c hG a₀v V ⊆
      avgDomainOn hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4)
        (cubeData C hr j hj V))
    {U : SupportField G (cubeSupport C j hj c 4)}
    (hU : IsMinimal hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG a₀v
      (cubeData C hr j hj V) U) :
    cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V = cubeTestValue C j hj c U :=
  cubeTest_eq_of_forall_gauge hreg hO hU fun U' hU' ↦
    let ⟨u, _, hu⟩ := DomainSeq.mem_orbit_detGauges_iff.1
      (H.isMinimal_orbit _ a₁v ha₁ le_rfl hreg U U' hU hU')
    ⟨u, hu⟩

/-- Under the hypotheses of `cubeTest_eq_of_isMinimal`, a minimal field `U ∈ 𝔘_W(B₃ a^v_1)` exists
and `f_□(V_j) = φ(U) < ∞`. -/
theorem exists_cubeTest_eq {B₃ : ℝ}
    (H : MinimalOrbit hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG a₀v a₁v B₃)
    (ha₁ : 0 ≤ a₁v) {V : GField G (C.cellNum j)}
    (hreg : IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v V)
    (hO : cubeConstraintSet C hr eMc M₁ heMc j hj c hG a₀v V ⊆
      avgDomainOn hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4)
        (cubeData C hr j hj V)) :
    ∃ U ∈ regularFields (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG (B₃ * a₁v),
      IsMinimal hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG a₀v
        (cubeData C hr j hj V) U ∧
      cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V = cubeTestValue C j hj c U ∧
      cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V ≠ ⊤ := by
  obtain ⟨U, hU, hmin, -⟩ := H.criticalOrbit _ a₁v ha₁ le_rfl hreg
  have h := cubeTest_eq_of_isMinimal H ha₁ hreg hO hmin
  exact ⟨U, hU, hmin, h, h ▸ ENNReal.ofReal_ne_top⟩

end Test

/-! ### The test of a cube with no hypothesis on the domain -/

section Cube

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} (hr : G.IsLogRadius r)
  (C : CubeSystem) {eMc M₁ : ℕ} {heMc : eMc ≤ C.mT} {j : ℕ} {hj : j ≤ C.k} {c : (C.s j hj).Idx}
  {hG : G.LieInput} {a₀v : ℝ}

/-- **Identification with the test of the Core with no hypothesis on the domain**: under
`MinimalOrbit`, regular data, `0 ≤ a^v_0 ≤ c₂`, `0 ≤ a^v_1` and `2L ≤ 27 M_c`,
`f_□(V_j) = φ(U)` for every minimal field `U` (`CoreLean.WilsonLoop.cubeTest_eq_of_isMinimal`).
The condition on `a^v_0` is uniform in the scale `j`, as in the Core. -/
theorem cubeTest_eq_of_isMinimal_of_small {a₁v B₃ : ℝ}
    (H : MinimalOrbit hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG a₀v a₁v B₃)
    (hM : 2 * C.L ≤ 27 * C.L ^ eMc) (ha : 0 ≤ a₀v) (hc : a₀v ≤ regAvgSmallConst G r C.L)
    (ha₁ : 0 ≤ a₁v) {V : GField G (C.cellNum j)}
    (hreg : IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v V)
    {U : SupportField G (cubeSupport C j hj c 4)}
    (hU : IsMinimal hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG a₀v
      (cubeData C hr j hj V) U) :
    cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V = cubeTestValue C j hj c U :=
  cubeTest_eq_of_isMinimal H ha₁ hreg (cubeConstraintSet_subset_avgDomainOn hr C hM ha hc V) hU

end Cube

end WilsonLoop

end CoreLean
