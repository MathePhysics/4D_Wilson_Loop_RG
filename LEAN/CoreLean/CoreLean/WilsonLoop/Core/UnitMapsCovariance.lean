module

public import CoreLean.WilsonLoop.Core.UnitAverageCovariance
public import CoreLean.WilsonLoop.Core.UnitForm
public import CoreLean.WilsonLoop.ForMathlib.Algebra.GroupWithZero.Units.Basic

/-!
# Covariance of the maps of the unit lattice: `C̃`, `C̃^{(2)}`, `h`, `C` and `𝐆^{(2)}`

The form of the unit lattice of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:unit-form`) is built from the maps of `def:unit-average` at the average `V = V^{(n)}`: the
remainder `C̃`, its part `C̃^{(2)}` of the second order, the map `h` and the projection `C`, and
from the gauge-fixing form `𝐆^{(2)}` of the transports of the blocks.  The proof of
`thm:unit-lattice`(iv) uses that they are covariant under the gauge transformations with values
in `G` ("`Q̃`, `C̃`, `h`, and `C` are covariant and `𝐆^{(2)}` is invariant up to the adjoint action
on `B`, by `lem:unit-maps`(iv) and the remark after `def:unit-form`, the transports of the blocks
being conjugated at their two ends").  This file proves these statements, from the covariance of
`F` and `Q̃` (`unitAvgLog_gauge`, `unitQ_gauge`, `Core/UnitAverageCovariance.lean`) and of the
mean transports (upstream's `RelativeAverage.trans_gauge`).

## Main statements

* `CoreLean.WilsonLoop.unitC_gauge`, `unitC2Bilin_gauge`:
  `C̃(V^u; Ad_u B)(c) = Ad_{u(c_-)} C̃(V; B)(c)`, and the same for the polar form of `C̃^{(2)}`.
* `CoreLean.WilsonLoop.unitH_gauge`: `h(V^u) Ad_{u ∘ L} = Ad_u h(V)`.
* `CoreLean.WilsonLoop.unitProj_gauge`: `C(V^u) Ad_u = Ad_u C(V)`.
* `CoreLean.WilsonLoop.unitTransportLin_gauge`: where the transports of the block of `y` are means
  (`GoodAt`), `B̃(y, x)` at `(V^u, Ad_u B)` is `Ad_{u(L y)} B̃(y, x)`.
* `CoreLean.WilsonLoop.unitGaugeForm_gauge`: `𝐆^{(2)}` at `(V^u, Ad_u B, Ad_u B')` is `𝐆^{(2)}` at
  `(V, B, B')`, where the transports of the blocks are means (`Config.HasBlockMeanTransports`).

## Implementation notes

* The gauge transformations take values in `G` at the sites where the covariance is used (the
  ends `c_-` of the bonds of the block lattice, the centres of the blocks); `C̃` and `C̃^{(2)}` need
  no more, as `F` (`unitAvgLog_gauge`).  The values elsewhere are any invertible matrices.
* `lem:unit-maps`(iv) is stated for complex gauge transformations `w` such that `V^w` is again of
  the form of its hypothesis; the statements here are its case where `w` lies in `G` at the sites
  named above, which is the case the proof of `thm:unit-lattice`(iv) uses.  The complex case is
  not stated (it needs the covariance of the averages of `lem:average`(iii) under complex gauge
  transformations).
* `C̃^{(2)}` is a second derivative at `0`; its covariance is that of `C̃` through the continuous
  linear equivalences `Ad_u` and `Ad_{u(c_-)}`
  (`ContinuousLinearEquiv.fderiv_fderiv_comp_comp_symm_apply`), with no differentiability.
* `h` is built on the inverses `(L q_c)⁻¹` (`Ring.inverse`, junk where `q_c` is not invertible);
  they are conjugated by the covariance of `q_c` (`unitQc_gauge`, `Ring.inverse_mul_units`), so
  that `h` is covariant at every configuration.
* `B̃(y, x)` is a derivative at `B = 0` of a function of the moved field `e^{iB} V`; its covariance
  holds near `0`, where the transports of `e^{iB} V` are means too
  (`RelativeAverage.eventually_goodAt`).

## References

* Core, `def:unit-average`, `lem:unit-maps`(iv), `def:unit-form`(i) and the remark after it,
  `def:group-mean`, `lem:group-mean`, the proof of `thm:unit-lattice`(iv).
-/

@[expose] public section

open Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open AverageHolo RelativeAverage LatticePaths BlockPaths

variable {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)] {G : GaugeGroup N}

/-! ### `C̃` and `C̃^{(2)}` -/

/-- **Covariance of `C̃`** (Core, the case `w ∈ G` of `lem:unit-maps`(iv); the complex case is not
stated): for a gauge transformation `u` whose value at `c_-` lies in `G`,
`C̃(V^u; Ad_u B)(c) = Ad_{u(c_-)} C̃(V; B)(c)`, from the covariance of `F` and `Q̃`
(`unitAvgLog_gauge`, `unitQ_gauge`). -/
theorem unitC_gauge (V : Config N (L * m)) (u : Site (L * m) → GLN) (B : Form1 N (L * m))
    (μ : Fin 4) (y : Site m) (hu : u (scaleSite L y) ∈ G.carrier) :
    unitC r L (V.gauge u) (AdF u B) μ y = Ad (u (scaleSite L y)) (unitC r L V B μ y) := by
  simp only [unitC, Pi.sub_apply, Pi.smul_apply, unitAvgLog_gauge V u B μ y hu,
    unitQ_gauge V u B μ y hu, Ad_sub, Ad_smul]

/-- **Covariance of `C̃^{(2)}`** (Core, the case `w ∈ G` of `lem:unit-maps`(iv); the complex case
is not stated): for a gauge transformation `u` whose value at `c_-` lies in `G`, the polar form
of `C̃^{(2)}` satisfies `C̃^{(2)}(V^u; Ad_u B, Ad_u B')(c) = Ad_{u(c_-)} C̃^{(2)}(V; B, B')(c)`:
the second derivative at `0` of the covariance of `C̃`. -/
theorem unitC2Bilin_gauge (V : Config N (L * m)) (u : Site (L * m) → GLN)
    (B B' : Form1 N (L * m)) (μ : Fin 4) (y : Site m) (hu : u (scaleSite L y) ∈ G.carrier) :
    unitC2Bilin r L (V.gauge u) (AdF u B) (AdF u B') μ y =
      Ad (u (scaleSite L y)) (unitC2Bilin r L V B B' μ y) := by
  have hf : (fun B ↦ unitC r L (V.gauge u) B μ y) =
      AdCLE (u (scaleSite L y)) ∘ (fun B ↦ unitC r L V B μ y) ∘ (AdFCLE u).symm := by
    funext B
    have e := unitC_gauge (r := r) V u (AdF (fun z ↦ (u z)⁻¹) B) μ y hu
    rw [AdF_inv] at e
    exact e
  rw [unitC2Bilin_apply, unitC2Bilin_apply, hf,
    ContinuousLinearEquiv.fderiv_fderiv_comp_comp_symm_apply]
  simp only [AdFCLE_symm_apply, AdF_inv', map_zero, Ad_smul]
  rfl

/-! ### `h` and `C` -/

/-- **Covariance of `(L q_c)⁻¹`**: for a gauge transformation `u` whose value at `c_-` lies in
`G`, `(L q_c(V^u))⁻¹ Ad_{u(c_-)} = Ad_{u(z_c)} (L q_c(V))⁻¹`, `z_c` the first end of the central
bond; at every configuration, the inverses being `Ring.inverse` (`unitQc_gauge`,
`Ring.inverse_mul_units`, `Ring.inverse_units_mul`). -/
theorem ringInverse_unitQc_gauge (V : Config N (L * m)) (u : Site (L * m) → GLN)
    (c : Fin 4 × Site m) (Z : Mat) (hu : u (scaleSite L c.2) ∈ G.carrier) :
    Ring.inverse ((L : ℂ) • unitQc r L (V.gauge u) c) (Ad (u (scaleSite L c.2)) Z) =
      Ad (u (unitCentralBond L c).2) (Ring.inverse ((L : ℂ) • unitQc r L V c) Z) := by
  set w := u (scaleSite L c.2)
  set z := u (unitCentralBond L c).2
  have hq : (L : ℂ) • unitQc r L (V.gauge u) c =
      ↑(AdCLE w).toUnit * ((L : ℂ) • unitQc r L V c) * ↑(AdCLE z).toUnit⁻¹ := by
    refine ContinuousLinearMap.ext fun X ↦ ?_
    have e := unitQc_gauge (r := r) V u c (Ad z⁻¹ X) hu
    rw [← Ad_mul, mul_inv_cancel, Ad_one] at e
    rw [smul_apply, e]
    exact (Ad_smul _ _ _).symm
  rw [hq, Ring.inverse_mul_units, Ring.inverse_units_mul, inv_inv]
  exact congrArg (Ad z) (congrArg _ (Ad_inv_Ad w Z))

/-- **Covariance of `h`** (Core, the case `w ∈ G` of `lem:unit-maps`(iv); the complex case is not
stated): for a gauge transformation `u` whose values at the ends `c_-` of the bonds `c ∈ cs` lie
in `G`, `h(V^u) Ad_{u ∘ L} = Ad_u h(V)`, the gauge
transformation of the block lattice being the restriction of `u` to the centres `L y`. -/
theorem unitH_gauge (V : Config N (L * m)) (u : Site (L * m) → GLN)
    (cs : Finset (Fin 4 × Site m)) (hu : ∀ c ∈ cs, u (scaleSite L c.2) ∈ G.carrier)
    (μ : Form1 N m) :
    unitH r L (V.gauge u) cs (AdF (u ∘ scaleSite L) μ) = AdF u (unitH r L V cs μ) := by
  rw [unitH_apply, unitH_apply, ← AdFL_apply u, map_sum]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [AdFL_apply, AdF_single]
  exact congrArg _ (ringInverse_unitQc_gauge V u c (μ c.1 c.2) (hu c hc))

/-- **Covariance of `C`** (Core, the case `w ∈ G` of `lem:unit-maps`(iv); the complex case is not
stated): for a gauge transformation `u` whose values at the centres `L y` of the blocks lie in
`G`, `C(V^u) Ad_u = Ad_u C(V)`. -/
theorem unitProj_gauge (V : Config N (L * m)) (u : Site (L * m) → GLN)
    (cs : Finset (Fin 4 × Site m)) (hu : ∀ y, u (scaleSite L y) ∈ G.carrier)
    (B : Form1 N (L * m)) :
    unitProj r L (V.gauge u) cs (AdF u B) = AdF u (unitProj r L V cs B) := by
  have hQ : (L : ℂ) • unitQ r L (V.gauge u) (AdF u B) =
      AdF (u ∘ scaleSite L) ((L : ℂ) • unitQ r L V B) := by
    funext μ y
    simp only [Pi.smul_apply, unitQ_gauge V u B μ y (hu y), AdF, Function.comp_apply, Ad_smul]
  rw [unitProj_apply, unitProj_apply, hQ, unitH_gauge V u cs fun c _ ↦ hu c.2]
  funext μ x
  simp only [AdF, Pi.sub_apply, Ad_sub]

/-! ### The transports of the blocks and `𝐆^{(2)}` -/

/-- **Covariance of `B̃(y, x)`** (Core, the case `w ∈ G` of `lem:unit-maps`(iv), the remark after
`def:unit-form`, from `lem:group-mean`; the complex case is not stated): where the transports of
the block of `y` are holomorphic means (`GoodAt` at `L y`), under a gauge transformation `u`
whose value at `L y` lies in `G`, `B̃(y, x)` at `(V^u, Ad_u B)` is `Ad_{u(L y)} B̃(y, x)` at
`(V, B)`: the transports of `e^{iB} V` near `B = 0` and of `V` are conjugated at their two ends
(`RelativeAverage.trans_gauge`), and the end `x` cancels in `(e^{iB} V)(y, x) V(y, x)⁻¹`. -/
theorem unitTransportLin_gauge {V : Config N (L * m)} {y : Site m}
    (hV : GoodAt V (scaleSite L y) (L / 2)) (u : Site (L * m) → GLN)
    (hu : u (scaleSite L y) ∈ G.carrier) (x : blockPts L) (B : Form1 N (L * m)) :
    unitTransportLin L (V.gauge u) y x (AdF u B) =
      Ad (u (scaleSite L y)) (unitTransportLin L V y x B) := by
  set w := u (scaleSite L y)
  have hAd : ∀ X : Mat, ‖Ad w X‖ ≤ 2 * ‖X‖ := fun X ↦ by
    rw [GaugeGroup.opNorm_Ad hu]
    linarith [norm_nonneg X]
  -- the transport of a field with mean transports at `L y` is covariant
  have htr : ∀ W : Config N (L * m), GoodAt W (scaleSite L y) (L / 2) →
      unitTransport L (W.gauge u) y x =
        w * unitTransport L W y x * (u (ofs (scaleSite L y) (offP (L / 2) x)))⁻¹ :=
    fun W hW ↦ trans_gauge W u _ _ x hAd fun i ↦
      ((norm_le_pi_norm _ i).trans_lt (hW.2 x)).le.trans (by norm_num)
  set f : Form1 N (L * m) → Mat := fun B ↦ (1 / Complex.I : ℂ) •
    LogM ((unitTransport L (moveC V B) y x * (unitTransport L V y x)⁻¹ : GLN) : Mat)
  have hev : (fun B ↦ (1 / Complex.I : ℂ) •
      LogM ((unitTransport L (moveC (V.gauge u) B) y x *
        (unitTransport L (V.gauge u) y x)⁻¹ : GLN) : Mat)) =ᶠ[𝓝 0]
      AdCLE w ∘ f ∘ (AdFCLE u).symm := by
    have hc : Tendsto (AdFCLE u).symm (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using (AdFCLE u).symm.continuous.tendsto 0
    filter_upwards [hc.eventually (eventually_goodAt hV)] with B hB
    simp only [Function.comp_apply, AdFCLE_symm_apply] at hB ⊢
    change _ = Ad w _
    set B₀ := AdF (fun z ↦ (u z)⁻¹) B
    have hm : moveC (V.gauge u) B = (moveC V B₀).gauge u := by
      rw [← moveC_gauge, AdF_inv]
    set z := u (ofs (scaleSite L y) (offP (L / 2) x))
    have hq : ((w * unitTransport L (moveC V B₀) y x * z⁻¹ *
        (w * unitTransport L V y x * z⁻¹)⁻¹ : GLN) : Mat) =
        Ad w ((unitTransport L (moveC V B₀) y x * (unitTransport L V y x)⁻¹ : GLN) : Mat) := by
      simp [Ad, mul_assoc]
    rw [hm, htr _ hB, htr _ hV, hq, CoreLean.LogM_Ad, Ad_smul]
  rw [unitTransportLin, unitTransportLin, hev.fderiv_eq,
    ContinuousLinearEquiv.fderiv_comp_comp_symm_apply, map_zero]
  simp only [AdFCLE_symm_apply, AdF_inv']
  rfl

/-- **Invariance of `𝐆^{(2)}`** (Core, the remark after `def:unit-form`, the proof of
`thm:unit-lattice`(iv)): where the transports of the blocks of `ys` are holomorphic means
(`Config.HasBlockMeanTransports`), under a gauge transformation `u` whose values at the centres of
these blocks lie in `G`, `𝐆^{(2)}` at `(V^u, Ad_u B, Ad_u B')` is `𝐆^{(2)}` at `(V, B, B')`. -/
theorem unitGaugeForm_gauge {V : Config N (L * m)} {ys : Finset (Site m)}
    (hV : V.HasBlockMeanTransports L ys) (u : Site (L * m) → GLN)
    (hu : ∀ y ∈ ys, u (scaleSite L y) ∈ G.carrier) (B B' : Form1 N (L * m)) :
    unitGaugeForm L (V.gauge u) ys (AdF u B) (AdF u B') = unitGaugeForm L V ys B B' := by
  simp only [unitGaugeForm_apply]
  refine Finset.sum_congr rfl fun y hy ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [unitTransportLin_gauge (hV y hy) u (hu y hy), unitTransportLin_gauge (hV y hy) u (hu y hy),
    ntr_Ad_mul, Ad_inv_Ad]

end WilsonLoop

end CoreLean
