module

public import CoreLean.JacF
public import CoreLean.WilsonLoop.Core.JacobianRatioBridge
public import CoreLean.WilsonLoop.Core.JacobianTerm
public import CoreLean.WilsonLoop.Core.RealNearTrivial

/-!
# The numbers `𝗓_c` of upstream's step are ours

The number `𝗓_c(𝐕) = -tr log (I + E_c)`, `E_c = L⁴ q_c Ad_{u(z_c)}⁻¹ - I` (Core,
`eq:jacobian-term`, `lem:jacobian-factor`) has two formalisations.

* Upstream's `JacF.zJ`, from which the terms `𝖹(X; q)` of the family of a step are formed, has the
  logarithm as an operator (`JacLog.logOne`) on `𝔤^c`, and the maps of `𝔤^c` are formed with a
  projection of the matrices (`JacZ.res`).
* Ours, `jacobianTerm`, has the series of the traces (`LinearMap.traceLogOneAdd`), and at a real
  configuration it is `realJacobianTerm = -log (L^{3d} |det (L q_c)|)`, from which the
  normalisation `Z^{(j)}` is formed (`log_centralFactor_eq`).

They are equal at every configuration with a gauge of `lem:jacobian-factor`(i)
(`IsJacobianGauge`), which exists under the hypothesis of `lem:unit-average-bond`.

## Main statements

* `CoreLean.JacLog.trL_logOne_eq_traceLogOneAdd`: `tr log (1 + T)` with the logarithm as an operator
  is the sum of the series of the traces, for `‖T‖ < 1`.
* `CoreLean.WilsonLoop.IsJacobianGauge.zJ_eq_jacobianTerm`: **upstream's `𝗓_c` is ours**, at a
  complex configuration.
* `CoreLean.WilsonLoop.IsRealNearTrivial.zJ_eq_realJacobianTerm`: at a real configuration both are
  the real number `realJacobianTerm`.
* `CoreLean.RetainedUnit.CoordSetting.CastsTo.zJ_eq_realJacobianTerm`: the same at the bonds of a
  setting of upstream which corresponds to ours.

## Implementation notes

Upstream asks for the gauge value `g ∈ G` that the operator norm of `E_c` on `𝔤^c` be at most `1/4`,
where `E_c` is composed with a projection onto `𝔤^c`; `IsJacobianGauge` asks that `E_c` preserves
`𝔤^c` in addition, so that the projection has no effect.  Both choose a gauge value, and the two
values may differ: this is the independence of the gauge, upstream's for connected `G`.

## References

* Core, `eq:jacobian-term`, `lem:jacobian-factor`(i), (iv), `def:unit-average`(ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SequenceIndex SequenceAverages MultiscaleAverages GaugeGroup RelativeAverage

/-! ### `tr log (1 + T)` -/

namespace JacLog

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- **`tr log (1 + T)` is the sum of the series of the traces**, for `‖T‖ < 1`: upstream's trace of
the logarithm as an operator is `LinearMap.traceLogOneAdd`. -/
theorem trL_logOne_eq_traceLogOneAdd {T : V →L[ℂ] V} (hT : ‖T‖ < 1) :
    trL (logOne T) = LinearMap.traceLogOneAdd (T : V →ₗ[ℂ] V) := by
  rw [logOne, trL.map_tsum (summable_logOne hT)]
  exact tsum_congr fun k ↦ by
    rw [map_smul, trL_apply, ContinuousLinearMap.toLinearMap_pow, smul_eq_mul, logCoeff]

end JacLog

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The numbers `𝗓_c` -/

namespace WilsonLoop

section Bond

variable (hG : G.LieInput) {m L : ℕ} [NeZero (L * m)] {r : ℝ} {V : Config N (L * m)}
  {c : Fin 4 × Site m} {q : Matrix (Fin N) (Fin N) ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ}
  {w : (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- Upstream's `E_c` on `𝔤^c` is ours at a gauge of `lem:jacobian-factor`(i). -/
theorem IsJacobianGauge.Emap_apply (hw : IsJacobianGauge G L q w) (Z : JacReal.VC hG) :
    ((JacZ.Emap hG (((L : ℂ) ^ 4) • q) w Z : JacReal.VC hG) : Mat) = jacobianDefect L q w Z := by
  rw [show JacZ.Emap hG (((L : ℂ) ^ 4) • q) w = JacZ.res hG (jacobianDefect L q w) by
      rw [JacZ.Emap, ← JacZ.res_one hG, ← JacZ.res_sub]; rfl,
    JacZ.res_eq_restrC hG _ fun _ hZ ↦ hw.mapsTo hZ, JacReal.restrC_apply]

/-- At a gauge of `lem:jacobian-factor`(i) upstream's `E_c` has norm at most `1/4` on `𝔤^c`. -/
theorem IsJacobianGauge.norm_Emap_le (hw : IsJacobianGauge G L q w) :
    ‖JacZ.Emap hG (((L : ℂ) ^ 4) • q) w‖ ≤ 1 / 4 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun Z ↦ ?_
  change ‖((JacZ.Emap hG (((L : ℂ) ^ 4) • q) w Z : JacReal.VC hG) : Mat)‖ ≤ 1 / 4 * ‖(Z : Mat)‖
  rw [hw.Emap_apply]
  exact hw.norm_apply_le Z Z.2

/-- **Upstream's `𝗓_c` is ours** (Core, `eq:jacobian-term`, `lem:jacobian-factor`(i)) at a complex
configuration with a gauge of `lem:jacobian-factor`(i), at a bond `c` whose loops lie strictly
inside the ball of radius `r_G`, for connected `G` and odd `L`. -/
theorem IsJacobianGauge.zJ_eq_jacobianTerm [ConnectedSpace G.carrier] (hL : Odd L)
    (hV : V.AvgLoopsLtAt r L c.1 c.2) (hw : IsJacobianGauge G L (unitQc r L V c) w) :
    JacF.zJ hG V (scaleSite L c.2) c.1 (L / 2) = jacobianTerm hG r L V c := by
  have hq : JacF.L4q V (scaleSite L c.2) c.1 (L / 2) = ((L : ℂ) ^ 4) • unitQc r L V c := by
    rw [JacF.L4q, unitQc_eq_qc hL hV, Nat.two_mul_div_two_add_one_of_odd hL]
  have hE := hw.norm_Emap_le hG
  rw [JacF.zJ_eq hG (isConnected_iff_connectedSpace.2 ‹_›) hw.mem (hq ▸ hE), hq,
    JacLog.trL_logOne_eq_traceLogOneAdd (hE.trans_lt (by norm_num)), hw.jacobianTerm_eq,
    jacobianTermWith]
  congr 2
  exact LinearMap.ext fun Z ↦ Subtype.ext
    ((hw.Emap_apply hG Z).trans (jacobianMap_apply hG hw.mapsTo Z).symm)

/-- **At a real configuration upstream's `𝗓_c` is the real number `-log (L^{3d} |det (L q_c)|)`**
(Core, `lem:jacobian-factor`(iv)), under the hypothesis of `lem:unit-average-bond` with a form with
values in `𝔤`. -/
theorem IsRealNearTrivial.zJ_eq_realJacobianTerm [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsRealNearTrivial L G V c (unitNearRadius r L)) :
    JacF.zJ hG V (scaleSite L c.2) c.1 (L / 2) = realJacobianTerm hG r L V c := by
  have hρ : unitNearRadius r L ≤ 2 * unitNearRadius r L :=
    le_mul_of_one_le_left (by unfold unitNearRadius; positivity) one_le_two
  obtain ⟨w, hw⟩ := h.exists_isJacobianGauge hG hr hL hm hρ
  obtain ⟨u, A, hA, -⟩ := id h
  rw [hw.zJ_eq_jacobianTerm hG hL
      (hA.avgLoopsLtAt hr hL hm (unitNearRadius_le_unitRadius hr.pos hL.pos)),
    h.jacobianTerm_eq_realJacobianTerm hG hr hL hm hρ]

end Bond

end WilsonLoop

/-! ### The bonds of a setting of upstream -/

open WilsonLoop

/-- Upstream's `𝗓_c` on a lattice whose size is written differently. -/
theorem JacF.zJ_cast (hG : G.LieInput) {n n' : ℕ} [NeZero n] [NeZero n'] (e : n = n')
    (V : Config N n) (y : Site n) (μ : Fin 4) (h : ℕ) :
    JacF.zJ hG (V.cast e) (y.cast e) μ h = JacF.zJ hG V y μ h := by
  subst e
  rfl

/-- **The numbers `𝗓_c` of a setting of upstream are the real numbers of ours** (Core,
`lem:jacobian-factor`(iv)) at the bonds of `𝖼'`, for a real setting. -/
theorem RetainedUnit.CoordSetting.CastsTo.zJ_eq_realJacobianTerm [NeZero N]
    [ConnectedSpace G.carrier] (hG : G.LieInput) {S : SeqDom} {n m : ℕ} [NeZero (S.L * m)]
    {rM r : ℝ} {σ : RetainedUnit.CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n}
    {em : nn (hS S) S.mT S.k (n + 1) = m} {e : nn (hS S) S.mT S.k n = S.L * m}
    {sets : CoordinateSets S.L m} {V F : Config N (S.L * m)} (H : σ.CastsTo em e sets V)
    (hn : n < S.k) (hr : G.IsLogRadius r) (hV : IsRealCoordinateSetting G r sets F V)
    {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1))} (hc : c ∈ σ.cset) :
    JacF.zJ hG σ.Vref (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S) =
      realJacobianTerm hG r S.L V (c.1, c.2.cast em) := by
  have hm : 2 ≤ m := em ▸ two_le_nn (hS S) S.mT S.k (n + 1)
  have h := (hV.isRealNearTrivial hr S.L_odd ((H.mem_cset_iff c).1 hc)).zJ_eq_realJacobianTerm hG hr
    S.L_odd hm
  obtain ⟨-, -, rfl⟩ := H
  subst em
  rw [← h, scaleSite_eq_cast_up hn e, ← hS_eq_div_two, JacF.zJ_cast]
  rfl

end CoreLean
