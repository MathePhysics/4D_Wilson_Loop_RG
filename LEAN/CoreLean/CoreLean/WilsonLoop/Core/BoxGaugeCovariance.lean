module

public import CoreLean.WilsonLoop.Core.BackgroundGaugeCovariance
public import CoreLean.WilsonLoop.Core.BoxGauge

/-!
# The gauge transformation `u₀` of the box under the gauge transformations of the field

The factor of the box is invariant under the gauge transformations of the fine lattice (Core,
`def:r-operation`(i), `lem:stage-invariance`(iii)).  Such a transformation changes `U^r_0` by a
gauge transformation `w` which is constant on `Λ_X`, `w = k` there.  The gauge transformation `u₀`
of `prop:box-background`(iv), `CubeTestParams.boxGauge`, then becomes `k u₀ k⁻¹` on `Λ_X`, because
the conditions which determine it are covariant under a constant `k ∈ G`.  So the transformed field
`F^{u₀}` is changed by `w`.  This holds for every field, also where `boxGauge` has a junk value.

## Main statements

* `CoreLean.WilsonLoop.CubeTestParams.hasCollar_freeSeq`: the hypothesis on `Λ` of these results.
* `CoreLean.WilsonLoop.CubeTestParams.boxGauge_gauge_const`: `u₀(F^k) = k u₀(F) k⁻¹` for a constant
  `k ∈ G`.
* `CoreLean.WilsonLoop.CubeTestParams.boxGauge_gauge_mul`: `u₀(F^w) w = w u₀(F)` for a gauge
  transformation `w` which is constant on `Λ`, with any values off `Λ`.
* `CoreLean.WilsonLoop.CubeTestParams.gauge_gauge_boxGauge`: `(F^w)^{u₀(F^w)} = (F^{u₀(F)})^w`.

## References

* Core, `prop:box-background`(iv), `prop:box-general`(iii), `def:box-fluctuation`(i),
  `prop:cube-gauge` (the proof of (iii)), `def:r-operation`(i).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.CubeTestParams

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  {P : CubeTestParams C G} {n : ℕ} {hn : n ≤ C.k} {Λ : Finset (Site C.size)} {F : GField G C.size}

omit [CompactSpace G.carrier] in
/-- **A union `Λ` of cubes of a side `L^m ≥ L M_c a_0` contains the collar of its minimal sequence**
(Core, the remark after `def:minimal-sequence`), for `M₁ ≥ 1` and `M_c ≥ L`: the first domain is at
the distance `M_c a_1` from the complement of `Λ`. -/
theorem hasCollar_freeSeq (hL : 2 ≤ C.L) (he : 1 ≤ P.eMc) (hM₁ : 1 ≤ P.M₁) {m : ℕ}
    (hm : P.eMc + 1 ≤ m) {hm' : m ≤ C.mT + C.k} (hΛ : (C.grid m hm').IsUnion Λ) :
    (P.freeSeq n hn Λ).HasCollar Λ := by
  intro x y hy hxy
  rcases Nat.eq_zero_or_pos n with rfl | hn₀
  · rw [minimalSeq_Ω, minimalΩ_of_lt one_pos] at hy
    exact absurd hy (notMem_empty _)
  rw [minimalSeq_Ω, minimalΩ_of_le hn₀, minimalDomain_one (hm.trans hm')] at hy
  by_contra hx
  have h := CubeGrid.distGE_side_deep (hΛ.of_dvd (Scales.grid_side_dvd _ _ hm)) hM₁ x
    (mem_compl.2 hx) y hy
  have h₂ : C.L ^ 2 ≤ C.L ^ (P.eMc + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h₃ : 2 * C.L ≤ C.L ^ 2 := by nlinarith
  simp only [Scales.grid_side] at h
  omega

/-- The averages in `Λ` of the transform of a field by a constant `k ∈ G` are the conjugates of the
averages of the field. -/
theorem toLayer_boxAverageData_gauge_const (k : G.carrier)
    (c : SequenceIndex.LBond (P.freeSeq n hn Λ).toSeqDom) :
    (P.boxAverageData Λ (F.gauge fun _ ↦ k)).toLayer (P.freeSeq n hn Λ) c =
      (k : (Matrix (Fin N) (Fin N) ℂ)ˣ) * (P.boxAverageData Λ F).toLayer (P.freeSeq n hn Λ) c *
        (k : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹ := by
  have key (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)) :
      P.boxAverageData Λ (F.gauge fun _ ↦ k) i b.1 b.2 =
        k * P.boxAverageData Λ F i b.1 b.2 * k⁻¹ := by
    by_cases hb : b ∈ C.bondsWithin i hi Λ
    · rw [boxAverageData, boxAverageData, Data.piecewise_apply_of_mem hi hb,
        Data.piecewise_apply_of_mem hi hb, Data.averages_gauge, Data.gauge_apply_of_le _ _ hi]
      rfl
    · rw [boxAverageData, boxAverageData, Data.piecewise_apply_of_notMem hi hb,
        Data.piecewise_apply_of_notMem hi hb]
      exact (by group : k * 1 * k⁻¹ = 1).symm
  exact congrArg Subtype.val (key c.scale c.2.1 (c.1.2.2, (P.freeSeq n hn Λ).lbondSite c))

variable [NeZero N]

/-- **`u₀(F^k) = k u₀(F) k⁻¹` for a constant `k ∈ G`** (Core, `prop:box-background`(iv), with the
covariance of the proof of `prop:cube-gauge`(iii)), for every field `F`. -/
theorem boxGauge_gauge_const (hW : (P.freeSeq n hn Λ).HasCollar Λ)
    (hRM : 2 * C.L ≤ 27 * C.L ^ P.eMc) (hL : 11 ≤ C.L) (k : G.carrier) (x : Site C.size) :
    P.boxGauge n hn Λ (F.gauge fun _ ↦ k) x = k * P.boxGauge n hn Λ F x * k⁻¹ := by
  have hmT : 2 ≤ C.mT := by have := C.eM₂_add_two_le; have := C.eM_le_mT; omega
  have h : (P.freeSeq n hn Λ).axialRep (TransportRule.mean C.toScales P.hr P.hG) P.hr
      (F.gauge fun _ ↦ k) = .ofFun (fun _ ↦ k) * (P.freeSeq n hn Λ).axialRep
        (TransportRule.mean C.toScales P.hr P.hG) P.hr F * (.ofFun fun _ ↦ k)⁻¹ :=
    DomainSeq.axialRep_gauge F (.ofFun fun _ ↦ k) fun _ _ _ ↦ rfl
  rw [boxGauge, boxGauge, GaugeTransform.mul_apply, GaugeTransform.mul_apply,
    GaugeTransform.inv_apply, GaugeTransform.inv_apply,
    DomainSeq.backgroundGauge_apply_of_conj hW hRM hL hmT k (toLayer_boxAverageData_gauge_const k)]
  simp only [h, GaugeTransform.mul_apply, GaugeTransform.inv_apply, GaugeTransform.ofFun_apply]
  group

/-- **`u₀(F^w) w = w u₀(F)` for a gauge transformation `w` which is a constant `k ∈ G` on `Λ`**
(Core, `prop:box-background`(iv)), `Λ` a union of cells of `T^{(n)}`, for every field `F`: on `Λ`
this is `boxGauge_gauge_const`, and off `Λ` both `u₀` are `1`. -/
theorem boxGauge_gauge_mul (hΛ : (C.cells n hn).IsUnion Λ) (hW : (P.freeSeq n hn Λ).HasCollar Λ)
    (hRM : 2 * C.L ≤ 27 * C.L ^ P.eMc) (hL : 11 ≤ C.L) {w : Site C.size → G.carrier}
    {k : G.carrier} (hw : ∀ x ∈ Λ, w x = k) (x : Site C.size) :
    P.boxGauge n hn Λ (F.gauge w) x * w x = w x * P.boxGauge n hn Λ F x := by
  by_cases hx : x ∈ Λ
  · rw [boxGauge_congr hΛ (F' := F.gauge fun _ ↦ k) fun b hb ↦ ?_,
      boxGauge_gauge_const hW hRM hL, hw x hx, inv_mul_cancel_right]
    obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
    simp only [GField.gauge, hw _ h₁, hw _ h₂]
  · rw [boxGauge_eq_one_of_notMem hx, boxGauge_eq_one_of_notMem hx, one_mul, mul_one]

/-- **The transform of a field by its `u₀` is covariant**: `(F^w)^{u₀(F^w)} = (F^{u₀(F)})^w` for a
gauge transformation `w` which is constant on `Λ` (Core, `def:box-fluctuation`(i),
`def:r-operation`(i)). -/
theorem gauge_gauge_boxGauge (hΛ : (C.cells n hn).IsUnion Λ) (hW : (P.freeSeq n hn Λ).HasCollar Λ)
    (hRM : 2 * C.L ≤ 27 * C.L ^ P.eMc) (hL : 11 ≤ C.L) {w : Site C.size → G.carrier}
    {k : G.carrier} (hw : ∀ x ∈ Λ, w x = k) :
    (F.gauge w).gauge ⇑(P.boxGauge n hn Λ (F.gauge w)) =
      (F.gauge ⇑(P.boxGauge n hn Λ F)).gauge w := by
  rw [GField.gauge_gauge, GField.gauge_gauge]
  exact congrArg F.gauge (funext (boxGauge_gauge_mul hΛ hW hRM hL hw))

end CoreLean.WilsonLoop.CubeTestParams
