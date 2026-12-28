module

public import CoreLean.WilsonLoop.Core.AxialStraightData

/-!
# The averages of two fields in the axial gauge with close averages of a higher order

Core `cor:axial-straight` compares the averages `M^i(U)`, `i ≤ j`, of a field in the axial gauge
with those of the straight extension `Q^{s*}_j A` of `A = M^j(U)`. The Core uses it for two fields
at once: in the proof of `lem:old-tests`(i), "The lower layers", and in that of (ii), "The function
`B`", two configurations in the axial gauge whose averages of the order `j` are close have close
averages of the lower orders. The averages of `Q^{s*}_j A` at a bond of `T^{(i)}` are `1` or a value
of `A` (`lem:chain-transport`(iii)), so that the averages of two straight extensions are as close as
the two fields.

## Main statements

* `CoreLean.WilsonLoop.bondDeviation_le_add_add`: the deviation of two fields through two
  intermediate ones.
* `CoreLean.WilsonLoop.bondDeviation_fieldAverage_straightExt_le`: the averages of the straight
  extensions of two fields of `T^{(j)}` deviate at most as the two fields.
* `CoreLean.WilsonLoop.exists_bondDeviation_fieldAverage_le_of_chainStep_eq_one`: the averages
  `M^i(U)` and `M^i(U')` of two fields in the axial gauge deviate by at most `C_s (α + α')` more
  than `M^j(U)` and `M^j(U')`.

## References

* Core, `cor:axial-straight`, `lem:chain-transport`(iii), `lem:old-tests` and its proofs of (i),
  "The lower layers", and of (ii), "The function `B`".
-/

@[expose] public section

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

omit [CompactSpace G.carrier] in
/-- **The deviation of two fields through two intermediate ones**: `‖V(b) V'(b)⁻¹ - 1‖` is at most
the sum of the deviations of `V` from `W`, of `W` from `W'`, and of `V'` from `W'` (`def:group`, the
triangle inequality twice). -/
theorem bondDeviation_le_add_add {m : ℕ} (V V' W W' : GField G m) (b : Fin 4 × Site m) :
    bondDeviation V V' b ≤
      bondDeviation V W b + bondDeviation W W' b + bondDeviation V' W' b := by
  rw [bondDeviation_comm V' W']
  exact (bondDeviation_le_add _ W' _ _).trans (add_le_add (bondDeviation_le_add _ W _ _) le_rfl)

/-- **The averages of the straight extensions of two fields deviate at most as the fields** (Core,
`lem:chain-transport`(iii)): for a union `R` of blocks of points of `T^{(j)}` and two fields `A`,
`A'` of `T^{(j)}` with `‖A(b) A'(b)⁻¹ - 1‖ ≤ d` at the bonds of `T^{(j)}` in `R`, the averages of
the order `i ≤ j` of `Q^{s*}_j A` and `Q^{s*}_j A'` deviate by at most `d` at the bonds of `T^{(i)}`
in `R`: a bond in one block carries `1` for both, and a bond between two blocks the values of `A`
and `A'` at the bond of `T^{(j)}` between them (`fieldAverage_straightExt_apply`). -/
theorem bondDeviation_fieldAverage_straightExt_le {S : Scales} (hr : G.IsLogRadius r) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ S.k) {R : Finset (Site S.size)} (hR : (S.cells j hj).IsUnion R)
    {A A' : GField G (S.cellNum j)} {d : ℝ≥0∞}
    (hA : ∀ b ∈ bondsIn (n := S.cellNum j) ((S.cells j hj).pointsIn R), bondDeviation A A' b ≤ d)
    {c : Fin 4 × Site (S.cellNum i)} (h₁ : (S.cells i (hij.trans hj)).centre c.2 ∈ R)
    (h₂ : (S.cells i (hij.trans hj)).centre (c.2 + unit _ c.1) ∈ R) :
    bondDeviation (fieldAverage S hr i (hij.trans hj) (straightExt S j hj A))
      (fieldAverage S hr i (hij.trans hj) (straightExt S j hj A')) c ≤ d := by
  set y : Site (S.cellNum j) :=
    (S.cells j hj).cubeOf ((S.cells i (hij.trans hj)).centre c.2) with hy
  have hX := fun W : GField G (S.cellNum j) ↦ fieldAverage_straightExt_apply hr hij hj W c.1 c.2
  by_cases h : y = (S.cells j hj).cubeOf ((S.cells i (hij.trans hj)).centre (c.2 + unit _ c.1))
  · have hX₁ : ∀ W : GField G (S.cellNum j),
        fieldAverage S hr i (hij.trans hj) (straightExt S j hj W) c.1 c.2 = 1 :=
      fun W ↦ (hX W).trans (ite_eq_left h)
    refine le_of_eq_of_le ?_ zero_le
    exact (bondDeviation_congr rfl ((hX₁ A').trans (hX₁ A).symm)).trans (bondDeviation_self _ _)
  · have hX₂ : ∀ W : GField G (S.cellNum j),
        fieldAverage S hr i (hij.trans hj) (straightExt S j hj W) c.1 c.2 = W c.1 y :=
      fun W ↦ (hX W).trans (ite_eq_right h)
    have hyc : (S.cells j hj).cubeOf ((S.cells i (hij.trans hj)).centre (c.2 + unit _ c.1)) =
        y + unit (S.cellNum j) c.1 := by
      have e := Scales.cubeOf_cellsOn_eq_cubeOf_centre hij hj
      refine (e _).symm.trans ((((S.cellsOn hij hj).cubeOf_add_unit c.2 c.1).resolve_left
        fun h' ↦ h ((e _).symm.trans (h'.symm.trans (e _)))).trans ?_)
      exact congrArg (· + unit (S.cellNum j) c.1) (e _)
    have hb := hA (c.1, y) (mem_bondsIn.2 ⟨CubeGrid.mem_pointsIn.2
      ((hR.centre_mem_iff _).2 (hR _ h₁)), CubeGrid.mem_pointsIn.2 ?_⟩)
    · refine le_of_eq_of_le ?_ hb
      simp only [bondDeviation, hX₂]
    · exact hyc ▸ (hR.centre_mem_iff _).2 (hR _ h₂)

variable [NeZero N]

/-- **Two fields in the axial gauge with close averages of the order `j` have close averages of the
lower orders** (Core, `cor:axial-straight`, as it is used in the proof of `lem:old-tests`(i), "The
lower layers"): there are numbers `C_s ≥ 1` and `c_s > 0`, depending on `G` and `r_G` only,
with the following property. Let `𝔱` be the rule `ax` or `m` (`TransportRule.ofRetained`), `R` a
union of blocks of points of `T^{(j)}`, and `U`, `U'` two gauge fields of the torus whose plaquettes
in `R` are at most `α (a₀/a_j)²` and `α' (a₀/a_j)²`, `0 ≤ α, α' ≤ c_s`, and whose transports along
the chains of the points of `R` are trivial below the order `j`. If `M^j(U)` and `M^j(U')` deviate
by at most `d` at the bonds of `T^{(j)}` in `R`, then `M^i(U)` and `M^i(U')` deviate by at most
`C_s α + d + C_s α'` at the bonds of `T^{(i)}` in `R`, `i ≤ j`. -/
theorem exists_bondDeviation_fieldAverage_le_of_chainStep_eq_one (hr : G.IsLogRadius r)
    (hG : G.LieInput) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ ⦃S : Scales⦄ (t : RetainedGauge.TransportRule) ⦃j : ℕ⦄
      (hj : j ≤ S.k)
      ⦃R : Finset (Site S.size)⦄, (S.cells j hj).IsUnion R → ∀ (U U' : GField G S.size)
      ⦃α α' : ℝ⦄, 0 ≤ α → α ≤ cs → 0 ≤ α' → α' ≤ cs →
      (∀ x ν ρ, plaqCorners x ν ρ ⊆ R →
        (plaqDev U (x, ν, ρ) : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2) →
      (∀ x ν ρ, plaqCorners x ν ρ ⊆ R →
        (plaqDev U' (x, ν, ρ) : ℝ) ≤ α' * (S.spacing 0 / S.spacing j) ^ 2) →
      (∀ x ∈ R, ∀ n < j, (TransportRule.ofRetained S hr hG t).chainStep hr U n x = 1) →
      (∀ x ∈ R, ∀ n < j, (TransportRule.ofRetained S hr hG t).chainStep hr U' n x = 1) →
      ∀ ⦃d : ℝ≥0∞⦄, (∀ b ∈ bondsIn (n := S.cellNum j) ((S.cells j hj).pointsIn R),
        bondDeviation (fieldAverage S hr j hj U) (fieldAverage S hr j hj U') b ≤ d) →
      ∀ ⦃i : ℕ⦄ (hij : i ≤ j) (c : Fin 4 × Site (S.cellNum i)),
        (S.cells i (hij.trans hj)).centre c.2 ∈ R →
        (S.cells i (hij.trans hj)).centre (c.2 + unit _ c.1) ∈ R →
        bondDeviation (fieldAverage S hr i (hij.trans hj) U)
          (fieldAverage S hr i (hij.trans hj) U') c ≤
          ENNReal.ofReal (Cs * α) + d + ENNReal.ofReal (Cs * α') := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_bondDeviation_fieldAverage_straightExt_le_of_eq hr hG
  refine ⟨Cs, hCs, cs, hcs, fun S t j hj R hR U U' α α' hα hαc hα' hαc' hP hP' hU hU' d hd i hij
    c hc hc' ↦ ?_⟩
  have h := H t hj hR U _ hα hαc hP hU (EqOnBondsIn.refl _ _) hij c hc hc'
  have h' := H t hj hR U' _ hα' hαc' hP' hU' (EqOnBondsIn.refl _ _) hij c hc hc'
  exact (bondDeviation_le_add_add _ _ _ _ c).trans (add_le_add (add_le_add h
    (bondDeviation_fieldAverage_straightExt_le hr hij hj hR hd hc hc')) h')

end WilsonLoop

end CoreLean
