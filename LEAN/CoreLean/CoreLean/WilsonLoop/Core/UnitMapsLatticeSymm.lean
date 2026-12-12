import CoreLean.WilsonLoop.Core.LatticeSymmSignedPerm
import CoreLean.WilsonLoop.Core.MeanBaseChange
import CoreLean.WilsonLoop.Core.UnitAverageLatticeSymm
import CoreLean.WilsonLoop.Core.UnitForm
import CoreLean.WilsonLoop.Core.UnitGaugeFormSymm
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.EquivGerm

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
  (`unitC2Bilin_pullback`), the second derivative at `0` of the covariance of `F`
  (`unitAvgLog_pullback`);
* the map `h`: `h(kV) h^*_{M V} μ = k^*_V h(V) μ` (`unitH_pullback`): `k` maps the central bond
  `b_0(c)` of a bond `c` of the block lattice onto the central bond of `h_* c` (the blocks have an
  odd side), and `q_c(kV)` is `q_{h_* c}(V)` conjugated by the weights (`unitQ_pullback`);
* the gauge-fixing form: `𝐆^{(2)}(kV; k^*_V B, k^*_V B') = 𝐆^{(2)}(V; B, B')`
  (`unitGaugeForm_pullback`): `k` maps the paths `𝐆(y, x)` onto `𝐆(h y, O x)`, so it carries the
  mean transports (the remark after `def:grid-maps`), and the trace is invariant.

The second and the third are owed.

## Main statements

* `CoreLean.WilsonLoop.unitQ_pullback`, `CoreLean.WilsonLoop.unitGaugeForm_pullback`.
* `CoreLean.WilsonLoop.unitC2Bilin_pullback`, `unitH_pullback` (owed).

## Implementation notes

* **The regime.**  As for `unitQ_pullback`, the covariance of the derivatives of the average is
  stated where the loops of `V` lie strictly inside the ball (`Config.AvgLoopsLtIn`), at a gauge
  field `V` with values in `G` and a logarithm radius `r`: the source states it at the real pairs
  (`lem:permuted-grid-maps`, `lem:average-domain`(i)).
* **The transports.**  The transports of the blocks are means at `V`
  (`Config.HasBlockMeanTransports`) only: the condition is open, and the transports are carried
  from one side (`SignedPerm.trans_config_of_goodAt`), so none is needed at `kV`, where Lean's
  condition, a bound relative to the first path of each family, need not hold
  (`exists_hasBlockMeanTransports_not_permute`).

## References

* Core, `def:unit-average`(i)–(ii), `def:unit-form`(i), `eq:unit-gauge-fixing`, `def:group-mean`,
  `def:grid-maps`(iii) and the remark after it, `lem:permuted-grid-maps`, `lem:average`(iv).
-/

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
on the unit lattice as `k = h.scale L`, and a configuration `V` of the unit lattice with values in
`G`, `Q̃(kV) k^*_V B = h^*_{M V} Q̃(V) B`, the pull-backs of the forms being taken at `V` and at its
average `M(V)` (`LatticeSymm.formPullback`).

The derivative at `0` of the covariance of `F` (`unitAvgLog_pullback`, from the symmetry of the
average at the complex configurations `e^{iB} V`, `Config.blockAverage_act_scale`): near `B = 0`,
`F(kV; k^*_V B)(c) = w_c F(V; B)(h_* c)`, the weight `w_c` (`LatticeSymm.formWeight`) being the
identity where `h` keeps the orientation of `c` and `-Ad_{M(V)(h_* c)}⁻¹` where it reverses it;
`k^*_V` and `w_c` are continuous linear equivalences (`LatticeSymm.formPullbackCLE`), so the
derivatives at `0` of the two sides agree with no differentiability of `F`
(`ContinuousLinearEquiv.fderiv_apply_of_comp_eventuallyEq_comp`), for every `L`, and `Q̃` is
`L⁻¹` times the derivative of `F` at `0`.

The source states this covariance at the real pairs only (`lem:permuted-grid-maps`, for the
operators of `def:unit-average` and the averages; the remark after `def:grid-maps`: at a complex
configuration the bounds at the plaquettes depend on their orientation), whose loops lie within
`r_G/2` of `1` (`lem:average-domain`(i)).  The statement takes that regime: the loops of `V` lie
strictly inside the ball (`Config.AvgLoopsLtIn`).  The ball of `def:average` is tested on the loops
of `e^{iB} V` and on those of the transformed configuration, and at a reversed bond the two tests
differ for complex `B`; with the loops of `V` strictly inside, both pass for `B` near `0`. -/
theorem unitQ_pullback {m L : ℕ} [NeZero m] [NeZero (L * m)] {G : GaugeGroup N} {r : ℝ}
    (hr : G.IsLogRadius r) {V : Config N (L * m)} (hV : LatticeKappa.IsGField G V)
    (hl : V.AvgLoopsLtIn r L) (h : LatticeSymm m) (B : Form1 N (L * m)) :
    unitQ r L (AverageHolo.act (h.scale L).bond V) ((h.scale L).formPullback V B) =
      h.formPullback (V.blockAverage r L) (unitQ r L V B) := by
  funext μ y
  set c := h.imageBond (μ, y)
  set w := h.formWeight (V.blockAverage r L) (μ, y)
  have hfg : (fun B' ↦ unitAvgLog r L (AverageHolo.act (h.scale L).bond V) B' μ y) ∘
      (h.scale L).formPullbackCLE V =ᶠ[𝓝 0] w ∘ fun B' ↦ unitAvgLog r L V B' c.1 c.2 :=
    (unitAvgLog_pullback hr hV hl h).mono fun B' hB' ↦ by
      simp only [Function.comp_apply, LatticeSymm.formPullbackCLE_apply, hB']
      exact h.formPullback_apply_eq_formWeight _ _ (μ, y)
  have hd := ContinuousLinearEquiv.fderiv_apply_of_comp_eventuallyEq_comp _ _ hfg B
  rw [map_zero, LatticeSymm.formPullbackCLE_apply] at hd
  rw [unitQ_apply, hd, ← map_smul]
  exact (h.formPullback_apply_eq_formWeight (V.blockAverage r L) (unitQ r L V B) (μ, y)).symm


/-- **The polar form of `C̃^{(2)}` is covariant under the symmetries of the block lattice** (Core
`def:unit-average`(i), the second derivative at `B = 0` of `lem:average`(iv);
`lem:permuted-grid-maps`): for a symmetry `h` of the block lattice, acting on the unit lattice as
`k = h.scale L`, and a gauge field `V` of the unit lattice with values in `G` whose loops lie
strictly inside the ball, `C̃^{(2)}(kV; k^*_V B, k^*_V B') = h^*_{M V} C̃^{(2)}(V; B, B')`.

Owed: near `B = 0`, `F(kV; k^*_V B)(c) = w_c F(V; B)(h_* c)` (`unitAvgLog_pullback`), and
`C̃ = F - L Q̃` with `Q̃` covariant (`unitQ_pullback`); `k^*_V` and `w_c` are continuous linear
equivalences, so the second derivatives at `0` of the two sides agree (the second-order analogue
of `ContinuousLinearEquiv.fderiv_apply_of_comp_eventuallyEq_comp`). -/
theorem unitC2Bilin_pullback {m L : ℕ} [NeZero m] [NeZero (L * m)] {G : GaugeGroup N} {r : ℝ}
    (hr : G.IsLogRadius r) {V : Config N (L * m)} (hV : LatticeKappa.IsGField G V)
    (hl : V.AvgLoopsLtIn r L) (h : LatticeSymm m) (B B' : Form1 N (L * m)) :
    unitC2Bilin r L (AverageHolo.act (h.scale L).bond V) ((h.scale L).formPullback V B)
        ((h.scale L).formPullback V B') =
      h.formPullback (V.blockAverage r L) (unitC2Bilin r L V B B') := by
  sorry

/-- **The map `h` is covariant under the symmetries of the block lattice** (Core
`def:unit-average`(ii), `lem:permuted-grid-maps`): for a symmetry `h` of the block lattice whose
blocks have an odd side `L`, acting on the unit lattice as `k = h.scale L`, a gauge field `V` with
values in `G` whose loops lie strictly inside the ball, and sets `cs`, `cs'` of bonds of the block
lattice with `h_* c ∈ cs ↔ c ∈ cs'`, `h(kV; cs') h^*_{M V} μ = k^*_V h(V; cs) μ`.

Owed: `k` maps the central bond `b_0(c)` onto the central bond `b_0(h_* c)` up to orientation
(`L` odd), so that `q_c(kV) = w_c ∘ q_{h_* c}(V) ∘ w'^{-1}` by `unitQ_pullback`, `w_c` and `w'` the
weights of `h^*_{M V}` at `c` and of `k^*_V` at `b_0(c)`, and `Ring.inverse` commutes with the
conjugation by linear equivalences. -/
theorem unitH_pullback {m L : ℕ} [NeZero m] [NeZero (L * m)] {G : GaugeGroup N} {r : ℝ}
    (hr : G.IsLogRadius r) (hL : Odd L) {V : Config N (L * m)} (hV : LatticeKappa.IsGField G V)
    (hl : V.AvgLoopsLtIn r L) (h : LatticeSymm m) {cs cs' : Finset (Fin 4 × Site m)}
    (hcs : ∀ c, h.imageBond c ∈ cs ↔ c ∈ cs') (μ : Form1 N m) :
    unitH r L (AverageHolo.act (h.scale L).bond V) cs' (h.formPullback (V.blockAverage r L) μ) =
      (h.scale L).formPullback V (unitH r L V cs μ) := by
  sorry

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
condition at `kV` is needed.  Then the sum over `y ∈ ys'` and the points `x ≠ y` of the block is
reindexed by `h` and `O` (`sum_blockPtsNonCentre_ptsP`). -/
theorem unitGaugeForm_pullback {m L : ℕ} [NeZero m] [NeZero (L * m)] {V : Config N (L * m)}
    (h : LatticeSymm m) {ys ys' : Finset (Site m)} (hys : ∀ y, h.site y ∈ ys ↔ y ∈ ys')
    (hd : V.HasBlockMeanTransports L ys) (B B' : Form1 N (L * m)) :
    unitGaugeForm L (AverageHolo.act (h.scale L).bond V) ys' ((h.scale L).formPullback V B)
        ((h.scale L).formPullback V B') =
      unitGaugeForm L V ys B B' := by
  rw [unitGaugeForm_apply, unitGaugeForm_apply]
  refine Finset.sum_equiv h.siteEquiv (fun y ↦ (hys y).symm) fun y hy ↦ ?_
  simp only [unitTransportLin_pullback h (hd _ ((hys y).2 hy)), LatticeSymm.siteEquiv_apply]
  exact sum_blockPtsNonCentre_ptsP h.retainedPerm fun x ↦
    ntr (unitTransportLin L V (h.site y) x B * unitTransportLin L V (h.site y) x B')

end WilsonLoop

end CoreLean
