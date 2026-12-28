module

public import CoreLean.WilsonLoop.Core.BlockAverageContinuousAt
public import CoreLean.WilsonLoop.Core.FormPullbackEquiv
public import CoreLean.WilsonLoop.Core.UnitAverage

/-!
# The left side of `eq:unit-average` and the symmetries of the lattice

The form `F(V; B)(c) = (1/i) log (M(e^{iB} V)(c) M(V)(c)⁻¹)` of Core `def:unit-average`(i)
(`unitAvgLog`) is covariant under the symmetries of the block lattice: for a symmetry `h` of the
block lattice, acting on the unit lattice as `k = h.scale L`, and a gauge field `V` with values in
`G` whose loops lie strictly inside the ball, `F(kV; k^*_V B) = h^*_{M V} F(V; B)` for `B` near
`0`, the pull-backs of the forms being taken at `V` and at its average `M(V)`
(`LatticeSymm.formPullback`).  This is the germ from which the covariance of the linearised
average `Q̃` (`unitQ_pullback`, `Core/GaussianNormalisationLatticeSymm.lean`) follows by
differentiation at `0`.

## Main statements

* `CoreLean.WilsonLoop.smul_LogM_val_mul_inv_eq_orientedForm`: the logarithm of the relative
  configuration on the oriented bonds is an oriented form.
* `CoreLean.WilsonLoop.unitAvgLog_pullback`: `F(kV; k^*_V B) = h^*_{M V} F(V; B)` near `B = 0`
  (`LatticeSymm.IsUnitAvgLogCovariant`).
* `CoreLean.WilsonLoop.unitAvgLog_pullback_translation`: for the translations, at every
  configuration and every `B`.

## Implementation notes

The argument: `e^{i k^*_V B} kV = k(e^{iB} V)` (`LatticeSymm.act_moveC`, upstream's
`AverageHolo.act_moveC` with `AverageHolo.actF` the pull-back `k^*_V` of the forms); near `B = 0`
the configuration `W = e^{iB} V` satisfies `Config.AvgLoopsRevIn`
(`Config.eventually_avgLoopsRevIn`), so that `M(kW) = h M(W)` (`Config.blockAverage_act_scale`,
`lem:average`(iv)); at a bond `c` which `h` reverses,
`M(kW)(c) M(kV)(c)⁻¹ = M(V)(h_* c)⁻¹ X⁻¹ M(V)(h_* c)` with `X = M(W)(h_* c) M(V)(h_* c)⁻¹` near
`1`, where `log X⁻¹ = -log X`
(`ContinuousAt.eventually_LogM_inv_eq_neg`), `X` depending continuously on `B` for every `L`
(`Config.continuousAt_blockAverage_apply`).

## References

* Core `def:unit-average`(i), `lem:average`(i), (iv), `def:grid-maps`(iii),
  `lem:permuted-grid-maps`.
-/

@[expose] public section

open Filter

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The logarithm of the relative configuration on the oriented bonds is an oriented form**:
for configurations `A`, `C` with `log X⁻¹ = -log X` at the ratios `X = A(b) C(b)⁻¹` of the positive
bonds, `(1/i) log (A(b) C(b)⁻¹)` is, on every oriented bond `b`, the value at `b` read at `C`
(`orientedForm`) of the form `(1/i) log (A C⁻¹)` of the positive bonds: at a negative bond
`A(b) C(b)⁻¹ = Ad_{C(b⁻¹)}⁻¹ X⁻¹`. -/
theorem smul_LogM_val_mul_inv_eq_orientedForm {n : ℕ} (A C : Config N n)
    (hlog : ∀ ν z, LogM ((A ν z * (C ν z)⁻¹)⁻¹ : GLN) = -LogM ((A ν z * (C ν z)⁻¹ : GLN) : Mat))
    (b : Bond n) :
    (1 / Complex.I : ℂ) • LogM ((A.val b * (C.val b)⁻¹ : GLN) : Mat) =
      orientedForm C (fun ν z ↦ (1 / Complex.I : ℂ) • LogM ((A ν z * (C ν z)⁻¹ : GLN) : Mat))
        b := by
  obtain ⟨x, μ, _ | _⟩ := b
  · rw [orientedForm_mk_false, Ad_smul, ← smul_neg, ← Ad_neg, ← hlog, ← LogM_Ad]
    congr 2
    simp [Config.val, Ad]
  · rfl

/-- **The left side of `eq:unit-average` is carried by the symmetry `h` at `V`** (Core
`def:unit-average`(i), `lem:average`(iv)): for `B` near `0`, `F(kV; k^*_V B) = h^*_{M V} F(V; B)`,
`k = h.scale L`, the pull-backs of the forms being taken at `V` and at its average `M(V)`.  The
covariance of the derivatives of `F` at `0` (`unitQ_pullback`, `unitC2Bilin_pullback`,
`unitH_pullback`) follows from it.  It holds at the gauge fields whose loops lie strictly inside the
ball for every `h` (`unitAvgLog_pullback`), and at every configuration for the translations
(`isUnitAvgLogCovariant_translation`). -/
def LatticeSymm.IsUnitAvgLogCovariant {m : ℕ} (h : LatticeSymm m) (r : ℝ) (L : ℕ)
    [NeZero (L * m)] (V : Config N (L * m)) : Prop :=
  ∀ᶠ B in 𝓝 (0 : Form1 N (L * m)),
    unitAvgLog r L (AverageHolo.act (h.scale L).bond V) ((h.scale L).formPullback V B) =
      h.formPullback (V.blockAverage r L) (unitAvgLog r L V B)

/-- **The left side of `eq:unit-average` is covariant under the symmetries of the block lattice**
(Core `def:unit-average`(i), `lem:average`(iv), `lem:permuted-grid-maps` for the averages): for a
symmetry `h` of the block lattice, acting on the unit lattice as `k = h.scale L`, and a gauge field
`V` of the unit lattice with values in `G` whose loops lie strictly inside the ball
(`Config.AvgLoopsLtIn`), `F(kV; k^*_V B) = h^*_{M V} F(V; B)` for `B` near `0`: at a bond `c` of
the block lattice, `F(V; B)(h_* c)` where `h` keeps the orientation of `c`, and
`-Ad_{M(V)(h_* c)}⁻¹ F(V; B)(h_* c)` where it reverses it.  The argument is in the module
docstring.

The source states the covariance of the operators of `def:unit-average` at the real pairs
(`lem:permuted-grid-maps`), whose loops lie within `r_G/2` of `1` (`lem:average-domain`(i)); the
statement takes the regime `Config.AvgLoopsLtIn`, as `unitQ_pullback` does. -/
theorem unitAvgLog_pullback {m L : ℕ} [NeZero m] [NeZero (L * m)] {G : GaugeGroup N} {r : ℝ}
    (hr : G.IsLogRadius r) {V : Config N (L * m)} (hV : LatticeKappa.IsGField G V)
    (hl : V.AvgLoopsLtIn r L) (h : LatticeSymm m) : h.IsUnitAvgLogCovariant r L V := by
  have hW : ∀ σ w, ContinuousAt (fun B : Form1 N (L * m) ↦
      ((AverageHolo.moveC V B σ w : GLN) : Mat)) 0 := fun σ w ↦
    (AverageHolo.analyticAt_moveC_apply (U := fun _ ↦ V) (B := id) (fun _ _ ↦ analyticAt_const)
      analyticAt_id σ w).continuousAt
  have h0 : AverageHolo.moveC V 0 = V := AverageHolo.moveC_zero V
  have hl0 : (AverageHolo.moveC V 0).AvgLoopsLtIn r L := by rwa [h0]
  -- `log X⁻¹ = -log X` at the ratios `X = M(e^{iB} V)(c) M(V)(c)⁻¹`, near `X = 1`
  have hlog : ∀ ν z, ∀ᶠ B in 𝓝 (0 : Form1 N (L * m)),
      LogM (((AverageHolo.moveC V B).blockAverage r L ν z * (V.blockAverage r L ν z)⁻¹)⁻¹ : GLN) =
        -LogM (((AverageHolo.moveC V B).blockAverage r L ν z * (V.blockAverage r L ν z)⁻¹ : GLN) :
          Mat) := by
    intro ν z
    refine ContinuousAt.eventually_LogM_inv_eq_neg ?_ ?_ ?_ ?_
    · simp only [Units.val_mul]
      exact (Config.continuousAt_blockAverage_apply hr.lt_one.le hW (hl0 ν z)).mul
        continuousAt_const
    all_goals simp [h0, LogM_one]
  filter_upwards [Config.eventually_avgLoopsRevIn hr hW (by rwa [h0]) hl0,
    eventually_all.2 fun ν ↦ eventually_all.2 (hlog ν)] with B hB hB'
  funext μ y
  simp only [unitAvgLog, ← LatticeSymm.act_moveC, Config.blockAverage_act_scale hB,
    Config.blockAverage_act_scale (Config.avgLoopsRevIn_of_isGField hr hV),
    LatticeSymm.formPullback_apply_eq_orientedForm]
  exact smul_LogM_val_mul_inv_eq_orientedForm _ _ hB' _

/-- **The left side of `eq:unit-average` is covariant under the translations of the block lattice
at every configuration** (Core `def:unit-average`(i), `lem:average`(iv)): for the translation by
`t`, acting on the unit lattice as the translation by `L t`, `F(kV; k^*_V B) = F(V; B)(· + t)` for
every configuration `V` and every form `B`, with no condition on the loops: a translation keeps the
orientation of every bond, so the average is carried at every configuration
(`Config.blockAverage_act_translation`) and no logarithm of an inverse is taken. -/
theorem unitAvgLog_pullback_translation {m L : ℕ} [NeZero m] [NeZero (L * m)] (r : ℝ)
    (V : Config N (L * m)) (t : Site m) (B : Form1 N (L * m)) :
    unitAvgLog r L (AverageHolo.act ((LatticeSymm.translation t).scale L).bond V)
        (((LatticeSymm.translation t).scale L).formPullback V B) =
      (LatticeSymm.translation t).formPullback (V.blockAverage r L) (unitAvgLog r L V B) := by
  funext μ y
  rw [LatticeSymm.formPullback_apply_eq_orientedForm, LatticeSymm.bond_translation,
    orientedForm_mk_true]
  simp only [unitAvgLog, ← LatticeSymm.act_moveC, Config.blockAverage_act_translation,
    LatticeSymm.act_translation, StraightExtension.translate, sub_neg_eq_add]

/-- **The translations carry the left side of `eq:unit-average` at every configuration**
(`unitAvgLog_pullback_translation`). -/
theorem isUnitAvgLogCovariant_translation {m L : ℕ} [NeZero m] [NeZero (L * m)] (r : ℝ)
    (V : Config N (L * m)) (t : Site m) :
    (LatticeSymm.translation t).IsUnitAvgLogCovariant r L V :=
  Eventually.of_forall (unitAvgLog_pullback_translation r V t)

end WilsonLoop

end CoreLean
