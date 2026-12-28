module

public import CoreLean.WilsonLoop.Core.AverageTranslation
public import CoreLean.WilsonLoop.Core.CentralBondLatticeSymm
public import CoreLean.WilsonLoop.Core.LatticeSymmSignedPerm
public import CoreLean.WilsonLoop.Core.MeanBaseChange
public import CoreLean.WilsonLoop.Core.UnitAverageLatticeSymm
public import CoreLean.WilsonLoop.Core.UnitForm
public import CoreLean.WilsonLoop.Core.UnitGaugeFormSymm
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.EquivGerm

/-!
# The maps of the unit lattice under the symmetries of the block lattice

For a symmetry `h` of the block lattice, acting on the unit lattice as `k = h.scale L`
(`x ↦ O x + L t`), and a configuration `V` of the unit lattice, the maps of `def:unit-average` and
`def:unit-form` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) at the pulled-back configuration
`kV` are those at `V` conjugated by the pull-backs `k^*_V` of the forms of the unit lattice and
`h^*_{M V}` of the forms of the block lattice (`def:grid-maps`(iii), `lem:permuted-grid-maps`,
`lem:average`(iv)):

* the linearised average: `Q̃(kV) k^*_V B = h^*_{M V} Q̃(V) B` (`unitQ_pullback`), the derivative
  at `0` of the covariance of `F` (`unitAvgLog_pullback`);
* the polar form of `C̃^{(2)}`: `C̃^{(2)}(kV; k^*_V B, k^*_V B') = h^*_{M V} C̃^{(2)}(V; B, B')`
  (`unitC2Bilin_pullback`), the second derivative at `0` of the covariance of `C̃ = F - L Q̃`
  near `0` (`unitC_pullback`);
* the map `h`: `h(kV) h^*_{M V} μ = k^*_V h(V) μ` (`unitH_pullback`): `k` maps the central bond
  `b_0(c)` of a bond `c` of the block lattice onto the central bond of `h_* c` (the blocks have an
  odd side, `LatticeSymm.scale_imageBond_unitCentralBond`), and `q_c(kV)` is `q_{h_* c}(V)`
  composed with the weights (`unitQc_pullback`), so that `(L q_c)⁻¹` is too
  (`ringInverse_smul_unitQc_pullback`);
* the gauge-fixing form: `𝐆^{(2)}(kV; k^*_V B, k^*_V B') = 𝐆^{(2)}(V; B, B')`
  (`unitGaugeForm_pullback`): `k` maps the paths `𝐆(y, x)` onto `𝐆(h y, O x)`, so it carries the
  mean transports (the remark after `def:grid-maps`), and the trace is invariant.

All four are proved.

## Main statements

* `CoreLean.WilsonLoop.unitQ_pullback`, `unitC_pullback`, `unitQc_pullback`,
  `ringInverse_smul_unitQc_pullback`.
* `CoreLean.WilsonLoop.unitC2Bilin_pullback`, `unitH_pullback`.
* `CoreLean.WilsonLoop.unitGaugeForm_pullback_of`, `unitGaugeForm_pullback`.
* `CoreLean.WilsonLoop.unitTransport_act_translation`, `unitTransportLin_pullback_translation`,
  `unitGaugeForm_pullback_translation`: for the translations, at every configuration.

## Implementation notes

* **The regime.**  The covariance of the derivatives of the average is stated wherever the left
  side `F` of `eq:unit-average` is carried by the symmetry near `B = 0`
  (`LatticeSymm.IsUnitAvgLogCovariant`): for every symmetry at a gauge field `V` with values in
  `G` whose loops lie strictly inside the ball (`unitAvgLog_pullback`; the source states the
  covariance at the real pairs, `lem:permuted-grid-maps`, `lem:average-domain`(i)), and for the
  translations at every configuration (`isUnitAvgLogCovariant_translation`).
* **The transports.**  The transports of the blocks are means at `V`
  (`Config.HasBlockMeanTransports`) only: the condition is open, and the transports are carried
  from one side (`SignedPerm.trans_config_of_goodAt`), so none is needed at `kV`, where Lean's
  condition, a bound relative to the first path of each family, need not hold
  (`exists_hasBlockMeanTransports_not_permute`).

## References

* Core, `def:unit-average`(i)–(ii), `def:unit-form`(i), `eq:unit-gauge-fixing`, `def:group-mean`,
  `def:grid-maps`(iii) and the remark after it, `lem:permuted-grid-maps`, `lem:average`(iv).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

open GaugeGroup

/-! ### The linearised average and the symmetries of the lattice -/

/-- **The average of a configuration with values in `G` is a configuration with values in `G`**
(Core `lem:average`(i), `Config.blockAverage_mem_of_isGField`). -/
theorem _root_.CoreLean.LatticeKappa.IsGField.blockAverage {n L : ℕ} [NeZero (L * n)]
    {G : GaugeGroup N} (hG : G.LieInput) {r : ℝ} (hr : G.IsLogRadius r) {V : Config N (L * n)}
    (hV : LatticeKappa.IsGField G V) : LatticeKappa.IsGField G (V.blockAverage r L) :=
  Config.blockAverage_mem_of_isGField hG hr L hV

/-- **`Q̃` is covariant under the symmetries of the block lattice** (Core `def:unit-average`(i),
the derivative at `B = 0` of `lem:average`(iv)): for a symmetry `h` of the block lattice, acting
on the unit lattice as `k = h.scale L`, and a configuration `V` of the unit lattice at which `h`
carries `F` (`LatticeSymm.IsUnitAvgLogCovariant`), `Q̃(kV) k^*_V B = h^*_{M V} Q̃(V) B`, the
pull-backs of the forms being taken at `V` and at its average `M(V)` (`LatticeSymm.formPullback`).

The derivative at `0` of the covariance of `F` (`unitAvgLog_pullback`, from the symmetry of the
average at the complex configurations `e^{iB} V`, `Config.blockAverage_act_scale`): near `B = 0`,
`F(kV; k^*_V B)(c) = w_c F(V; B)(h_* c)`, the weight `w_c` (`LatticeSymm.formWeight`) being the
identity where `h` keeps the orientation of `c` and `-Ad_{M(V)(h_* c)}⁻¹` where it reverses it;
`k^*_V` and `w_c` are continuous linear equivalences (`LatticeSymm.formPullbackCLE`), so the
derivatives at `0` of the two sides agree with no differentiability of `F`
(`ContinuousLinearEquiv.fderiv_apply_of_comp_eventuallyEq_comp`), for every `L`, and `Q̃` is
`L⁻¹` times the derivative of `F` at `0`.

The source states this covariance at the real pairs (`lem:permuted-grid-maps`), whose loops lie
within `r_G/2` of `1` (`lem:average-domain`(i)), where `F` is carried by every symmetry
(`unitAvgLog_pullback`); for the translations it holds at every configuration
(`isUnitAvgLogCovariant_translation`). -/
theorem unitQ_pullback {m L : ℕ} [NeZero m] [NeZero (L * m)] {r : ℝ} {V : Config N (L * m)}
    {h : LatticeSymm m} (hF : h.IsUnitAvgLogCovariant r L V) (B : Form1 N (L * m)) :
    unitQ r L (AverageHolo.act (h.scale L).bond V) ((h.scale L).formPullback V B) =
      h.formPullback (V.blockAverage r L) (unitQ r L V B) := by
  funext μ y
  set c := h.imageBond (μ, y)
  set w := h.formWeight (V.blockAverage r L) (μ, y)
  have hfg : (fun B' ↦ unitAvgLog r L (AverageHolo.act (h.scale L).bond V) B' μ y) ∘
      (h.scale L).formPullbackCLE V =ᶠ[𝓝 0] w ∘ fun B' ↦ unitAvgLog r L V B' c.1 c.2 :=
    hF.mono fun B' hB' ↦ by
      simp only [Function.comp_apply, LatticeSymm.formPullbackCLE_apply, hB']
      exact h.formPullback_apply_eq_formWeight _ _ (μ, y)
  have hd := ContinuousLinearEquiv.fderiv_apply_of_comp_eventuallyEq_comp _ _ hfg B
  rw [map_zero, LatticeSymm.formPullbackCLE_apply] at hd
  rw [unitQ_apply, hd, ← map_smul]
  exact (h.formPullback_apply_eq_formWeight (V.blockAverage r L) (unitQ r L V B) (μ, y)).symm


/-- **The remainder `C̃` is covariant under the symmetries of the block lattice near `B = 0`**
(Core `def:unit-average`(i), `lem:average`(iv)): `C̃(kV; k^*_V B) = h^*_{M V} C̃(V; B)` for `B`
near `0`, from `C̃ = F - L Q̃`, the covariance of `F` near `0` (`unitAvgLog_pullback`) and that of
`Q̃` (`unitQ_pullback`). -/
theorem unitC_pullback {m L : ℕ} [NeZero m] [NeZero (L * m)] {r : ℝ} {V : Config N (L * m)}
    {h : LatticeSymm m} (hF : h.IsUnitAvgLogCovariant r L V) :
    ∀ᶠ B in 𝓝 (0 : Form1 N (L * m)),
      unitC r L (AverageHolo.act (h.scale L).bond V) ((h.scale L).formPullback V B) =
        h.formPullback (V.blockAverage r L) (unitC r L V B) := by
  filter_upwards [hF] with B hB
  rw [unitC, unitC, hB, unitQ_pullback hF, map_sub, map_smul]

/-- **The maps `q_c` are covariant under the symmetries of the block lattice** (Core
`def:unit-average`(ii), `lem:permuted-grid-maps`): for blocks of an odd side `L`,
`q_c(kV) = w_c ∘ q_{h_* c}(V) ∘ w'⁻¹`, where `w_c` is the weight of `h^*_{M V}` at `c` and `w'`
that of `k^*_V` at the central bond `b_0(c)`: `k` maps `b_0(c)` onto `b_0(h_* c)`
(`LatticeSymm.scale_imageBond_unitCentralBond`), so `δ_{b_0(c)} Z = k^*_V δ_{b_0(h_* c)} (w'⁻¹ Z)`,
and `Q̃` is covariant (`unitQ_pullback`). -/
theorem unitQc_pullback {m L : ℕ} [NeZero m] [NeZero (L * m)] {r : ℝ} (hL : Odd L)
    {V : Config N (L * m)} {h : LatticeSymm m} (hF : h.IsUnitAvgLogCovariant r L V)
    (c : Fin 4 × Site m) :
    unitQc r L (AverageHolo.act (h.scale L).bond V) c =
      (h.formWeight (V.blockAverage r L) c : Matrix (Fin N) (Fin N) ℂ →L[ℂ] _) ∘L
        unitQc r L V (h.imageBond c) ∘L
          (((h.scale L).formWeight V (unitCentralBond L c)).symm :
            Matrix (Fin N) (Fin N) ℂ →L[ℂ] _) := by
  refine ContinuousLinearMap.ext fun Z ↦ ?_
  set w' := (h.scale L).formWeight V (unitCentralBond L c)
  have hs : Form1.single (unitCentralBond L c) Z =
      (h.scale L).formPullback V
        (Form1.single (unitCentralBond L (h.imageBond c)) (w'.symm Z)) := by
    rw [← h.scale_imageBond_unitCentralBond hL, LatticeSymm.formPullback_single_imageBond,
      w'.apply_symm_apply]
  rw [unitQc_apply, hs, unitQ_pullback hF, h.formPullback_apply_eq_formWeight _ _ c]
  rfl

/-- **The inverse `(L q_c)⁻¹` is covariant under the symmetries of the block lattice** (Core
`def:unit-average`(ii)): `(L q_c(kV))⁻¹ = w' ∘ (L q_{h_* c}(V))⁻¹ ∘ w_c⁻¹`, `Ring.inverse` being
taken in the endomorphisms of `M_N(ℂ)`, whether or not `L q_c` is invertible
(`unitQc_pullback`; the inverse of a composition with continuous linear equivalences,
`ContinuousLinearMap.inverse_equiv_comp`, `ContinuousLinearMap.inverse_comp_equiv`). -/
theorem ringInverse_smul_unitQc_pullback {m L : ℕ} [NeZero m] [NeZero (L * m)] {r : ℝ}
    (hL : Odd L) {V : Config N (L * m)} {h : LatticeSymm m} (hF : h.IsUnitAvgLogCovariant r L V)
    (c : Fin 4 × Site m) :
    Ring.inverse ((L : ℂ) • unitQc r L (AverageHolo.act (h.scale L).bond V) c) =
      ((h.scale L).formWeight V (unitCentralBond L c) :
          Matrix (Fin N) (Fin N) ℂ →L[ℂ] _) ∘L
        Ring.inverse ((L : ℂ) • unitQc r L V (h.imageBond c)) ∘L
          ((h.formWeight (V.blockAverage r L) c).symm : Matrix (Fin N) (Fin N) ℂ →L[ℂ] _) := by
  rw [unitQc_pullback hL hF, ← ContinuousLinearMap.comp_smul,
    ← ContinuousLinearMap.smul_comp, ContinuousLinearMap.ringInverse_eq_inverse,
    ContinuousLinearMap.inverse_equiv_comp, ContinuousLinearMap.inverse_comp_equiv]
  rfl

/-- **The polar form of `C̃^{(2)}` is covariant under the symmetries of the block lattice** (Core
`def:unit-average`(i), the second derivative at `B = 0` of `lem:average`(iv);
`lem:permuted-grid-maps`): for a symmetry `h` of the block lattice, acting on the unit lattice as
`k = h.scale L`, and a configuration `V` of the unit lattice at which `h` carries `F`
(`LatticeSymm.IsUnitAvgLogCovariant`),
`C̃^{(2)}(kV; k^*_V B, k^*_V B') = h^*_{M V} C̃^{(2)}(V; B, B')`.

Near `B = 0`, `C̃(kV; k^*_V B)(c) = w_c C̃(V; B)(h_* c)` (`unitC_pullback`: the covariance of
`F` near `0`, `unitAvgLog_pullback`, and that of `Q̃`, `unitQ_pullback`); `k^*_V` and `w_c` are
continuous linear equivalences, so the second derivatives at `0` of the two sides agree with no
differentiability of `C̃`
(`ContinuousLinearEquiv.fderiv_fderiv_apply_of_comp_eventuallyEq_comp`). -/
theorem unitC2Bilin_pullback {m L : ℕ} [NeZero m] [NeZero (L * m)] {r : ℝ}
    {V : Config N (L * m)} {h : LatticeSymm m} (hF : h.IsUnitAvgLogCovariant r L V)
    (B B' : Form1 N (L * m)) :
    unitC2Bilin r L (AverageHolo.act (h.scale L).bond V) ((h.scale L).formPullback V B)
        ((h.scale L).formPullback V B') =
      h.formPullback (V.blockAverage r L) (unitC2Bilin r L V B B') := by
  funext μ y
  set c := h.imageBond (μ, y)
  have hfg : (fun B' ↦ unitC r L (AverageHolo.act (h.scale L).bond V) B' μ y) ∘
      (h.scale L).formPullbackCLE V =ᶠ[𝓝 0]
        h.formWeight (V.blockAverage r L) (μ, y) ∘ fun B' ↦ unitC r L V B' c.1 c.2 :=
    (unitC_pullback hF).mono fun B' hB' ↦ by
      simp only [Function.comp_apply, LatticeSymm.formPullbackCLE_apply, hB']
      exact h.formPullback_apply_eq_formWeight _ _ (μ, y)
  have hd := ContinuousLinearEquiv.fderiv_fderiv_apply_of_comp_eventuallyEq_comp _ _ hfg B B'
  rw [map_zero, LatticeSymm.formPullbackCLE_apply, LatticeSymm.formPullbackCLE_apply] at hd
  rw [unitC2Bilin_apply, hd, ← map_smul, h.formPullback_apply_eq_formWeight _ _ (μ, y)]
  rfl

/-- **The map `h` is covariant under the symmetries of the block lattice** (Core
`def:unit-average`(ii), `lem:permuted-grid-maps`): for a symmetry `h` of the block lattice whose
blocks have an odd side `L`, acting on the unit lattice as `k = h.scale L`, a configuration `V` at
which `h` carries `F` (`LatticeSymm.IsUnitAvgLogCovariant`), and sets `cs`, `cs'` of bonds of the
block lattice with `h_* c ∈ cs ↔ c ∈ cs'`, `h(kV; cs') h^*_{M V} μ = k^*_V h(V; cs) μ`.

`k` maps the central bond `b_0(c)` onto the central bond `b_0(h_* c)` up to orientation (`L`
odd, `LatticeSymm.scale_imageBond_unitCentralBond`), so that
`q_c(kV) = w_c ∘ q_{h_* c}(V) ∘ w'^{-1}` (`unitQc_pullback`), `w_c` and `w'` the weights of
`h^*_{M V}` at `c` and of `k^*_V` at `b_0(c)`, and `Ring.inverse` commutes with the composition
with continuous linear equivalences (`ringInverse_smul_unitQc_pullback`); then the sum over
`c ∈ cs'` is reindexed by `h_*` onto the sum over `cs`, the pull-back of a form carried by
`b_0(h_* c)` being carried by `b_0(c)` (`LatticeSymm.formPullback_single_imageBond`). -/
theorem unitH_pullback {m L : ℕ} [NeZero m] [NeZero (L * m)] {r : ℝ} (hL : Odd L)
    {V : Config N (L * m)} {h : LatticeSymm m} (hF : h.IsUnitAvgLogCovariant r L V)
    {cs cs' : Finset (Fin 4 × Site m)}
    (hcs : ∀ c, h.imageBond c ∈ cs ↔ c ∈ cs') (μ : Form1 N m) :
    unitH r L (AverageHolo.act (h.scale L).bond V) cs' (h.formPullback (V.blockAverage r L) μ) =
      (h.scale L).formPullback V (unitH r L V cs μ) := by
  rw [unitH_apply, unitH_apply, map_sum]
  refine Finset.sum_equiv h.bondPerm (fun c ↦ (hcs c).symm) fun c _ ↦ ?_
  rw [LatticeSymm.bondPerm_apply, ← h.scale_imageBond_unitCentralBond hL,
    LatticeSymm.formPullback_single_imageBond, ringInverse_smul_unitQc_pullback hL hF,
    h.formPullback_apply_eq_formWeight _ _ c, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]

/-- **The gauge-fixing form is carried by a symmetry which carries the transports** (Core
`eq:unit-gauge-fixing`, `def:unit-form`(i), `def:grid-maps`(iii)): for a symmetry `h` of the block
lattice, acting on the unit lattice as `k = h.scale L`, sets `ys`, `ys'` of sites of the block
lattice with `h y ∈ ys ↔ y ∈ ys'`, and a configuration `V` at which the linear parts of the
transports of the blocks of `ys'` are carried, `B̃(kV; y, x)(k^*_V B) = B̃(V; h y, O x)(B)`,
`𝐆^{(2)}(kV; k^*_V B, k^*_V B') = 𝐆^{(2)}(V; B, B')`: the sum over `y ∈ ys'` and the points
`x ≠ y` of the block is reindexed by `h` and `O` (`sum_blockPtsNonCentre_ptsP`).  The transports
are carried where they are means (`unitGaugeForm_pullback`), and for the translations at every
configuration (`unitGaugeForm_pullback_translation`). -/
theorem unitGaugeForm_pullback_of {m L : ℕ} [NeZero m] [NeZero (L * m)] {V : Config N (L * m)}
    (h : LatticeSymm m) {ys ys' : Finset (Site m)} (hys : ∀ y, h.site y ∈ ys ↔ y ∈ ys')
    (htr : ∀ y ∈ ys', ∀ x B, unitTransportLin L (AverageHolo.act (h.scale L).bond V) y x
      ((h.scale L).formPullback V B) = unitTransportLin L V (h.site y) (h.retainedPerm.ptsP x) B)
    (B B' : Form1 N (L * m)) :
    unitGaugeForm L (AverageHolo.act (h.scale L).bond V) ys' ((h.scale L).formPullback V B)
        ((h.scale L).formPullback V B') =
      unitGaugeForm L V ys B B' := by
  rw [unitGaugeForm_apply, unitGaugeForm_apply]
  refine Finset.sum_equiv h.siteEquiv (fun y ↦ (hys y).symm) fun y hy ↦ ?_
  simp only [htr y hy, LatticeSymm.siteEquiv_apply]
  exact sum_blockPtsNonCentre_ptsP h.retainedPerm fun x ↦
    ntr (unitTransportLin L V (h.site y) x B * unitTransportLin L V (h.site y) x B')

/-- **The gauge-fixing form is invariant under the symmetries of the block lattice** (Core
`eq:unit-gauge-fixing`, `def:unit-form`(i), `def:group-mean`, `def:grid-maps`(iii) and the remark
after it: "`τ` maps `𝐆(y, x)` onto `𝐆(τy, τx)` [...] hence it carries the mean transports"): for a
symmetry `h` of the block lattice, acting on the unit lattice as `k = h.scale L`, sets `ys`, `ys'`
of sites of the block lattice with `h y ∈ ys ↔ y ∈ ys'`, and a configuration `V` whose transports
of the blocks of `ys` are means (`Config.HasBlockMeanTransports`),
`𝐆^{(2)}(kV; k^*_V B, k^*_V B') = 𝐆^{(2)}(V; B, B')`.

The linear parts of the transports are carried, `B̃(kV; y, x)(k^*_V B) = B̃(V; h y, O x)(B)`
(`unitTransportLin_pullback`): the transports of `kV` are those of `V` at the images,
`(kV)(y, x) = V(h y, O x)`, at every configuration near `V`, since the condition `GoodAt` is open
and the transports are carried from one side (`SignedPerm.trans_config_of_goodAt`), so that no
condition at `kV` is needed (`unitGaugeForm_pullback_of`). -/
theorem unitGaugeForm_pullback {m L : ℕ} [NeZero m] [NeZero (L * m)] {V : Config N (L * m)}
    (h : LatticeSymm m) {ys ys' : Finset (Site m)} (hys : ∀ y, h.site y ∈ ys ↔ y ∈ ys')
    (hd : V.HasBlockMeanTransports L ys) (B B' : Form1 N (L * m)) :
    unitGaugeForm L (AverageHolo.act (h.scale L).bond V) ys' ((h.scale L).formPullback V B)
        ((h.scale L).formPullback V B') =
      unitGaugeForm L V ys B B' :=
  unitGaugeForm_pullback_of h hys
    (fun y hy x B ↦ unitTransportLin_pullback h (hd _ ((hys y).2 hy)) x B) B B'

/-! ### The translations, at every configuration -/

/-- **The transports of the blocks commute with the translations at every configuration** (Core
`def:group-mean`(ii)): `(kW)(y, x) = W(y + t, x)` for the translation by `t` of the block lattice,
`k = θ_t.scale L` the translation by `L t` of the unit lattice (`trans_translate`). -/
theorem unitTransport_act_translation {m L : ℕ} [NeZero m] [NeZero (L * m)]
    (W : Config N (L * m)) (t y : Site m) (x : blockPts L) :
    unitTransport L (AverageHolo.act ((LatticeSymm.translation t).scale L).bond W) y x =
      unitTransport L W (y + t) x := by
  rw [unitTransport, unitTransport, LatticeSymm.scale_translation, LatticeSymm.act_translation]
  have e : scaleSite L y = scaleSite L (y + t) + -scaleSite L t := by
    rw [scaleSite_add, add_neg_cancel_right]
  rw [e, RelativeAverage.trans_translate]

/-- **The linear parts of the transports are carried by the translations at every configuration**
(Core `def:unit-form`(i)): `B̃(kV; y, x)(k^*_V B) = B̃(V; y + t, x)(B)`, `k = θ_t.scale L`, with
no condition on `V`: the transports of `e^{i k^*_V B} kV = k(e^{iB} V)` are those of `e^{iB} V`
at the translated sites, for every `B` (`unitTransport_act_translation`, `LatticeSymm.act_moveC`).
-/
theorem unitTransportLin_pullback_translation {m L : ℕ} [NeZero m] [NeZero (L * m)]
    (V : Config N (L * m)) (t y : Site m) (x : blockPts L) (B : Form1 N (L * m)) :
    unitTransportLin L (AverageHolo.act ((LatticeSymm.translation t).scale L).bond V) y x
        (((LatticeSymm.translation t).scale L).formPullback V B) =
      unitTransportLin L V (y + t) x B := by
  have hfg : (fun B' : Form1 N (L * m) ↦ (1 / Complex.I : ℂ) • LogM
      ((unitTransport L (AverageHolo.moveC
        (AverageHolo.act ((LatticeSymm.translation t).scale L).bond V) B') y x *
        (unitTransport L (AverageHolo.act ((LatticeSymm.translation t).scale L).bond V) y x)⁻¹ :
          (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) ∘
        ((LatticeSymm.translation t).scale L).formPullbackCLE V =ᶠ[𝓝 0]
      (ContinuousLinearEquiv.refl ℂ (Matrix (Fin N) (Fin N) ℂ)) ∘ fun B' ↦
        (1 / Complex.I : ℂ) • LogM ((unitTransport L (AverageHolo.moveC V B') (y + t) x *
          (unitTransport L V (y + t) x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
            Matrix (Fin N) (Fin N) ℂ) :=
    Filter.Eventually.of_forall fun B' ↦ by
      simp only [Function.comp_apply, LatticeSymm.formPullbackCLE_apply, ← LatticeSymm.act_moveC,
        unitTransport_act_translation, ContinuousLinearEquiv.refl_apply]
  have hd := ContinuousLinearEquiv.fderiv_apply_of_comp_eventuallyEq_comp _ _ hfg B
  rw [map_zero, LatticeSymm.formPullbackCLE_apply] at hd
  exact hd

/-- The signed permutation of the points of a block by a translation is the identity. -/
@[simp]
theorem LatticeSymm.retainedPerm_translation_ptsP {m h : ℕ} (t : Site m) (x : BlockPaths.Pts h) :
    (LatticeSymm.translation t).retainedPerm.ptsP x = x :=
  rfl

/-- **The gauge-fixing form is invariant under the translations at every configuration** (Core
`eq:unit-gauge-fixing`, `def:unit-form`(i)): for the translation by `t` of the block lattice and
sets `ys`, `ys'` with `y + t ∈ ys ↔ y ∈ ys'`, `𝐆^{(2)}(kV; k^*_V B, k^*_V B') = 𝐆^{(2)}(V; B, B')`,
`k = θ_t.scale L`, with no condition on the transports of `V`
(`unitTransportLin_pullback_translation`, `unitGaugeForm_pullback_of`). -/
theorem unitGaugeForm_pullback_translation {m L : ℕ} [NeZero m] [NeZero (L * m)]
    (V : Config N (L * m)) (t : Site m) {ys ys' : Finset (Site m)}
    (hys : ∀ y, y + t ∈ ys ↔ y ∈ ys') (B B' : Form1 N (L * m)) :
    unitGaugeForm L (AverageHolo.act ((LatticeSymm.translation t).scale L).bond V) ys'
        (((LatticeSymm.translation t).scale L).formPullback V B)
        (((LatticeSymm.translation t).scale L).formPullback V B') =
      unitGaugeForm L V ys B B' :=
  unitGaugeForm_pullback_of (LatticeSymm.translation t)
    (fun y ↦ by rw [LatticeSymm.translation_site]; exact hys y)
    (fun y _ x B ↦ by
      rw [unitTransportLin_pullback_translation, LatticeSymm.translation_site,
        LatticeSymm.retainedPerm_translation_ptsP])
    B B'

end WilsonLoop

end CoreLean
