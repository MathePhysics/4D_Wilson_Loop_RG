module

public import CoreLean.WilsonLoop.Core.AxialAveragesCompare
public import CoreLean.WilsonLoop.Core.SmallerSupport
public import CoreLean.WilsonLoop.Core.StepGaugeFixing

/-!
# The bonds of a field with small transports and small plaquettes

Core `lem:axial-smallness` bounds a field `V` of `T^{(i)}` in blocks of order one by its plaquettes
and its average, if its transports `V_𝔱(y, z)` from the centres of the blocks are trivial.  In the
proof of `lem:old-tests`(ii), "The function `B`", the Core uses it for a field whose transports are
only close to `1`: the gauge transformation `u(z) = V_𝔱(y, z)` makes them trivial, does not change
the average, as `u = 1` at the centres, and moves a bond by at most `‖u - 1‖` at its two ends.  This
file has the statement for small transports, for one field and for two fields.

## Main statements

* `CoreLean.WilsonLoop.TransportRule.transport_gauge_transport`: the transports of the transform of
  a field by its own transports are trivial;
  `CoreLean.WilsonLoop.TransportRule.stepAverage_gauge_transport`: it has the same average.
* `CoreLean.WilsonLoop.exists_bondDeviation_straightExt_stepAverage_le`: a field with small
  plaquettes and small transports is close to the reference field of `cor:axial-straight`, whose
  transports are trivial: `1` inside the blocks and `M(V)` between them.
* `CoreLean.WilsonLoop.exists_bondDeviation_le_of_stepAverage`: two fields with small plaquettes,
  small transports and close averages are close.

## References

* Core, `lem:axial-smallness`, `cor:axial-straight`, `def:transports`, `lem:average`(iii), and the
  proof of `lem:old-tests`(ii), "The function `B`".
-/

@[expose] public section

open Finset

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open CubeGrid

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The transform by the transports -/

namespace TransportRule

variable {S : Scales} (𝔱 : TransportRule G S) {i : ℕ} (hi : i + 1 ≤ S.k)
  (V : GField G (S.cellNum i))

/-- **The transform of a field by its transports has trivial transports** (Core, `def:transports`,
the proof of `lem:old-tests`(ii), "The function `B`"): for `u(z) = V_𝔱(y, z)`, `y` the centre of
the block of `z`, `V^u_𝔱(y, z) = u(y) V_𝔱(y, z) u(z)⁻¹ = 1`. -/
theorem transport_gauge_transport (z : Site (S.cellNum i)) :
    𝔱.transport i hi (V.gauge (𝔱.transport i hi V)) z = 1 := by
  rw [𝔱.transport_gauge,
    𝔱.transport_of_blockCentre_eq i hi V _ (Scales.blockCentre_blockCentre hi z), one_mul,
    mul_inv_cancel]

/-- **The transform of a field by its transports has the same average** (Core, `lem:average`(iii)):
the transports to the centres of the blocks are `1`. -/
theorem stepAverage_gauge_transport [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) :
    stepAverage S hr i hi (V.gauge (𝔱.transport i hi V)) = stepAverage S hr i hi V :=
  stepAverage_gauge_of_eq_one hr S hi V fun y ↦
    𝔱.transport_of_blockCentre_eq i hi V _ (Scales.blockCentre_centreChild hi y)

end TransportRule

/-! ### Fields with small transports -/

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ}

/-- **`lem:axial-smallness` for small transports** (Core, for the rules `ax` and `m`, as it is used
in the proof of `lem:old-tests`(ii), "The function `B`"): there is a number `c > 0`, depending on
`G` and `r_G` only, with the following property.  Let `R` be a union of blocks of points of
`T^{(i+1)}`, and `V` a field of `T^{(i)}` whose plaquettes in `R` are at most `α L⁻²`,
`0 ≤ α ≤ c`, and with `‖V_𝔱(y, z) - 1‖ ≤ τ` for the points `z` of `R`, `y` the centre of the block
of `z`.  Then `V` deviates at the bonds in `R` by at most `2τ + 59 √N α` from the reference field of
its average, which is `1` at the bonds in one block and `M(V)(c)` at the bonds between the blocks of
a bond `c` (`fieldAverage_straightExt_apply`). -/
theorem exists_bondDeviation_straightExt_stepAverage_le (hr : G.IsLogRadius r)
    (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ ⦃S : Scales⦄ (t : RetainedGauge.TransportRule) ⦃i : ℕ⦄ (hi : i + 1 ≤ S.k)
      ⦃R : Finset (Site S.size)⦄,
      (S.cells (i + 1) hi).IsUnion R → ∀ (V : GField G (S.cellNum i)) ⦃α τ : ℝ⦄, 0 ≤ α → α ≤ c →
      S.PlaqSmallOn i (Nat.le_of_succ_le hi) R (α * ((S.L : ℝ) ^ 2)⁻¹) V →
      (∀ z, (S.cells i (Nat.le_of_succ_le hi)).centre z ∈ R →
        ‖(((TransportRule.ofRetained S hr hG t).transport i hi V z : GLN) : Mat) - 1‖ ≤ τ) →
      ∀ b ∈ S.bondsWithin i (Nat.le_of_succ_le hi) R,
        bondDeviation V (fieldAverage S hr i (Nat.le_of_succ_le hi)
          (straightExt S (i + 1) hi (stepAverage S hr i hi V))) b ≤
            ENNReal.ofReal (2 * τ + 59 * √N * α) := by
  obtain ⟨c₁, hc₁, H₁⟩ := exists_norm_sub_one_le_of_transport_eq_one hr hG
  obtain ⟨c₂, hc₂, H₂⟩ := exists_norm_sub_stepAverage_le_of_transport_eq_one hr hG
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun S t i hi R hR V α τ hα hαc hP hτ ⟨ρ, z⟩ hb ↦ ?_⟩
  obtain ⟨hz, hz'⟩ := Scales.mem_bondsWithin.1 hb
  set 𝔱 := TransportRule.ofRetained S hr hG t
  set u := 𝔱.transport i hi V with hu
  -- a point of a block which meets `R` lies in `R`
  have hdvd := Scales.cells_side_dvd_cells (Nat.le_of_succ_le hi) hi i.le_succ
  have hblock : ∀ {w w' : Site (S.cellNum i)},
      parent (S.cells i (by omega)) (S.cells (i + 1) hi) w =
        parent (S.cells i (by omega)) (S.cells (i + 1) hi) w' →
      (S.cells i (by omega)).centre w' ∈ R → (S.cells i (by omega)).centre w ∈ R :=
    fun {w w'} h hw' ↦ hR _ hw' (CubeGrid.mem_sites.2
      ((CubeGrid.cubeOf_centre_eq_parent hdvd w).trans
        (h.trans (CubeGrid.cubeOf_centre_eq_parent hdvd w').symm)))
  have hP' : ∀ (w : Site (S.cellNum i)) (μ ν : Fin 4),
      (∀ v ∈ plaqCorners w μ ν, (S.cells i (by omega)).centre v ∈ R) →
      (plaqDev (V.gauge u) (w, μ, ν) : ℝ) ≤ α * ((S.L : ℝ) ^ 2)⁻¹ := fun w μ ν hw ↦ by
    rw [plaqDev_gauge]
    exact plaqDev_le_of_forall_mem_plaquettesIn (by positivity) hP
      fun v hv ↦ CubeGrid.mem_pointsIn.2 (hw v hv)
  -- the transform by the transports, at the bond
  have hV : bondDeviation V (V.gauge u) (ρ, z) ≤ ENNReal.ofReal (2 * τ) := by
    rw [bondDeviation_comm]
    refine (bondDeviation_gauge_self_le V u (ρ, z)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [two_mul]
    exact add_le_add (hτ z hz) (hτ _ hz')
  have hτ₀ : 0 ≤ τ := (norm_nonneg _).trans (hτ z hz)
  refine (bondDeviation_le_add _ (V.gauge u) _ _).trans ((add_le_add hV ?_).trans_eq
    (ENNReal.ofReal_add (by positivity) (by positivity)).symm)
  rw [bondDeviation_le_ofReal_iff_norm_sub_le (by positivity)]
  rcases CubeGrid.parent_add_unit hdvd z ρ with h | h
  · -- a bond in one block
    rw [fieldAverage_straightExt_eq_one_of_parent_eq hr le_rfl hi _ h, OneMemClass.coe_one,
      Units.val_one]
    exact H₁ t hi (V.gauge u) hα (hαc.trans (min_le_left _ _)) _
      (fun w μ ν hw ↦ hP' w μ ν fun v hv ↦ hblock (Scales.mem_blockPts.1 (hw hv)) hz)
      (fun w _ ↦ 𝔱.transport_gauge_transport hi V w) ρ z rfl h
  · -- a bond between two blocks
    rw [← fieldAverage_succ_straightExt_eq_of_parent_eq hr le_rfl hi _ rfl h,
      fieldAverage_straightExt_self]
    have key := H₂ t hi (V.gauge u) hα (hαc.trans (min_le_right _ _)) ρ _
      (fun w μ ν hw ↦ hP' w μ ν fun v hv ↦
        (Scales.mem_bondPts.1 (hw hv)).elim (hblock · hz) fun h' ↦ hblock (h'.trans h.symm) hz')
      (fun w _ ↦ 𝔱.transport_gauge_transport hi V w) z rfl h
    rwa [𝔱.stepAverage_gauge_transport hi V hr] at key

/-- **Two fields with small transports and close averages are close** (Core, the proof of
`lem:old-tests`(ii), "The function `B`", by `lem:axial-smallness`): with the number `c` of
`exists_bondDeviation_straightExt_stepAverage_le`, let `V`, `V'` be fields of `T^{(i)}` whose
plaquettes in a union `R` of blocks of points of `T^{(i+1)}` are at most `α L⁻²` and `α' L⁻²`,
`0 ≤ α, α' ≤ c`, and whose transports to the points of `R` are within `τ` and `τ'` of `1`.  If
`M(V)` and `M(V')` deviate by at most `d` at the bonds of `T^{(i+1)}` in `R`, then `V` and `V'`
deviate by at most `(2τ + 59 √N α) + d + (2τ' + 59 √N α')` at the bonds of `T^{(i)}` in `R`. -/
theorem exists_bondDeviation_le_of_stepAverage (hr : G.IsLogRadius r)
    (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ ⦃S : Scales⦄ (t : RetainedGauge.TransportRule) ⦃i : ℕ⦄ (hi : i + 1 ≤ S.k)
      ⦃R : Finset (Site S.size)⦄,
      (S.cells (i + 1) hi).IsUnion R → ∀ (V V' : GField G (S.cellNum i)) ⦃α α' τ τ' : ℝ⦄,
      0 ≤ α → α ≤ c → 0 ≤ α' → α' ≤ c →
      S.PlaqSmallOn i (Nat.le_of_succ_le hi) R (α * ((S.L : ℝ) ^ 2)⁻¹) V →
      S.PlaqSmallOn i (Nat.le_of_succ_le hi) R (α' * ((S.L : ℝ) ^ 2)⁻¹) V' →
      (∀ z, (S.cells i (Nat.le_of_succ_le hi)).centre z ∈ R →
        ‖(((TransportRule.ofRetained S hr hG t).transport i hi V z : GLN) : Mat) - 1‖ ≤ τ) →
      (∀ z, (S.cells i (Nat.le_of_succ_le hi)).centre z ∈ R →
        ‖(((TransportRule.ofRetained S hr hG t).transport i hi V' z : GLN) : Mat) - 1‖ ≤ τ') →
      ∀ ⦃d : ℝ≥0∞⦄, (∀ b ∈ S.bondsWithin (i + 1) hi R,
        bondDeviation (stepAverage S hr i hi V) (stepAverage S hr i hi V') b ≤ d) →
      ∀ b ∈ S.bondsWithin i (Nat.le_of_succ_le hi) R, bondDeviation V V' b ≤
        ENNReal.ofReal (2 * τ + 59 * √N * α) + d + ENNReal.ofReal (2 * τ' + 59 * √N * α') := by
  obtain ⟨c, hc, H⟩ := exists_bondDeviation_straightExt_stepAverage_le hr hG
  refine ⟨c, hc, fun S t i hi R hR V V' α α' τ τ' hα hαc hα' hαc' hP hP' hτ hτ' d hd b hb ↦ ?_⟩
  have h := H t hi hR V hα hαc hP hτ b hb
  have h' := H t hi hR V' hα' hαc' hP' hτ' b hb
  obtain ⟨hz, hz'⟩ := Scales.mem_bondsWithin.1 hb
  exact (bondDeviation_le_add_add _ _ _ _ b).trans (add_le_add (add_le_add h
    (bondDeviation_fieldAverage_straightExt_le hr i.le_succ hi hR (fun b hb ↦ hd b
      (Scales.mem_bondsWithin.2 ((mem_bondsIn.1 hb).imp mem_pointsIn.1 mem_pointsIn.1))) hz hz'))
    h')

end WilsonLoop

end CoreLean
