module

public import CoreLean.WilsonLoop.Proof.ChainRunSetting
public import CoreLean.WilsonLoop.Proof.HistoryInsertionDeviation
import CoreLean.WilsonLoop.Proof.RunBackgroundCritical
import CoreLean.WilsonLoop.Proof.RunOuterVariables

/-!
# The per-insertion inequality at a field of a flat run — [WL] `prop:new-deviation`

[WL] `prop:new-deviation` gives the inequality `eq:per-insertion` of the class of dressed loops for
the groups made at the step of the term, with the coefficient
`b_𝒢 = (C_g / (c_an ᾱ)) e^{θ(𝒢)} S_𝒢`.  Here the term is one of a density of a chain run of the
construction, without large-field regions, and the field is one at which its integrand does not
vanish (`ParameterConstants.ChainRunSetting.TermField`).  The axial background of the term, the
regularity of its data, its history set, `thm:minimiser` and the vanishing of the outer variables
are those of the run, and are not hypotheses.

## Main statements

* `ParameterConstants.ChainRunSetting.TermField.outerVariables_eq_zero`: the terms of the densities
  of a run have no outer variables.
* `ParameterConstants.ChainRunSetting.TermField.weighted_insertionAt_le`: the weighted estimate
  for a group made at the step of the term, with a bound `B` of its insertion on the domain of its
  production.
* `ParameterConstants.ChainRunSetting.TermField.perInsertion_le_of_madeSize`: `eq:per-insertion` for
  this group, with the coefficient of `prop:new-deviation`, from the recorded size `S_W`.

## Implementation notes

* **The class of the form is not assumed.**  The statements take the facts about one group which
  they use (its domain, holomorphy, covariance, flat value and size), and not
  `FullDressedLoopForm.IsFullyDressed`, whose clause `perInsertion_le` they are to supply.
* **The numbers of the gauge.**  `a₀`, `a₁`, `B₃`, `m`, `R₂` are those of the support theorem behind
  `lem:background-gauge` (`RetainedSupportOrbitAtCutoffs`).  The conditions `hK`, `ha₀`, `ha₁`,
  `hB₃`, `hm` and `hR₂` are met by a choice of these constants before `γ`, and `hRM` and `hcollar`
  by every block exponent above a bound which depends on that choice
  (`exists_comparisonGaugeConstants`).  The bounds of `δ̄_n` and of the radius `R`, and the
  membership of the background pair in `𝒮_n(U)` on the dependence set of the group, are expected
  for small `γ` (`PreCouplingConstants.eventually_cauchyRadius_and_mem_stepNbhd` for the radius and
  the pair).
* **The coefficient.**  [WL] has `C_g = c_h B₃ (4 C_box + 3) M` and the radius `c_an ᾱ`
  (`eq:cauchy-constants`).  Here the fields of `𝒮_n(U)` are measured in the operator norm, so that
  the coefficient has `B₃` in the place of `c_h B₃`, and `R` is any radius with the stated bounds.
  The radius `c_an ᾱ` meets `10 R ≤ c_F 𝖺` when `c_G ≥ 5` (`ten_mul_cauchyRadius_le`).

## References

* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `eq:per-insertion`,
  `eq:production-space`, `sec:count`, `lem:background-gauge`, `eq:cauchy-constants`,
  `prop:new-deviation`, `eq:new-per-insertion`.
-/

@[expose] public section

open CoreLean.RetainedVariational

open scoped Matrix.Norms.L2Operator TensorProduct ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

/-- Membership on the dependence set of a group made at step `n` ([WL] `eq:production-space`,
`eq:space-of-step`), with the step radius at that order. -/
theorem TermGroup.mem_productionNbhd_iff {N : ℕ} {G : GaugeGroup N} {C : CubeSystem}
    {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {k n : ℕ} {hk : k ≤ C.k}
    (W : TermGroup C γ hk) {Λ : ℝ} {b : DressedLoopConstants Λ} {bs : ℕ → DressedLoopBounds}
    {V : GField G C.size} {p : PairOn N (W.2.dependenceSet (8 * C.M))}
    (hn : (W.1 : ℕ) + 1 = n) :
    p ∈ W.productionNbhd b bs V ↔
      p ∈ stepNbhd G C.toScales b.βd b.cF n (bs n).stepRadius V.toConfig
        (W.2.dependenceSet (8 * C.M)) := by
  subst n
  rfl

namespace ParameterConstants.ChainRunSetting.TermField

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {P : ZeroCouplingSetting G L} {PC : ParameterConstants L} {eMc : ℕ} {O : OldTestsConstants}
  {Hc : HistoryPlaquetteConstants} {Z : PC.ChainRunSetting G P eMc O Hc} (z : Z.TermField)

/-- **The terms of the densities of a run have no outer variables**
(`RunData.outerVariables_run_eq_zero`, from the term of `ϱ₀`). -/
theorem outerVariables_eq_zero (x : z.term.Field) : z.term.outerVariables x = 0 :=
  Z.runData.outerVariables_run_eq_zero _ (fun _ ↦ Density.outerVariables_initialTerm _) _
    z.n z.n_le z.i x

variable [ConnectedSpace G.carrier] {κ : Type*} [DecidableEq κ] [Finite κ] {d : κ → ℕ}
  {γ : κ → List (Bond Z.setting.cubeSystem.size)} {Λ : ℝ} (π : ∀ i, UnitaryRep G (d i))
  (F : FullDressedLoopForm z.term γ (d := d)) (b : DressedLoopConstants Λ)
  (bs : ℕ → DressedLoopBounds) {m R₂ l : ℕ} [NeZero l]
  {h : L ^ z.n * l = Z.setting.cubeSystem.size} (ℓ : κ → Loop l) (s : ℕ) (a₀ a₁ B₃ R : ℝ)
  -- the numbers of the support theorem which gives the gauge, and the block size
  (hK : RetainedSupportOrbitAtCutoffs G.lieInput_of_compactSpace L m R₂ a₀ a₁ B₃)
  (ha₀ : a₀ ≤ regAvgSmallConst G P.r L) (ha₁ : a₁ ≤ a₀) (hB₃ : 1 ≤ B₃) (hm : 2 ≤ m)
  (hR₂ : 1 ≤ R₂) (hRM : L * R₂ * L ^ m ≤ Z.setting.cubeSystem.M)
  (hcollar : 2 * (L ^ z.n + 8 * Z.setting.cubeSystem.M) ≤ Z.setting.cubeSystem.M * L ^ z.n)
  -- the regularity constant of the data
  (hδ : Z.runData.δ z.n ≤ Z.runData.c.a₁v)
  (hδa : Z.runData.c.minimiser.B₃ * Z.runData.δ z.n ≤ a₀)
  -- the Cauchy radius
  (hR : 0 < R) (hRs : R ≤ (bs z.n).stepRadius) (hR' : R ≤ 1 / 512)
  (hRF : 10 * R ≤ b.cF * (bs z.n).stepRadius) (hRa : R ≤ B₃ * a₁ * R₂ * (L ^ m : ℕ))
  -- the term and the loops
  (hZ : z.term.label.NoLargeFields) (hγ : IsStepLoops γ (L ^ z.n) l h ℓ Λ s)
  (hreal : z.term.realPoints ⊆ F.realConf z.n)
  -- the group, and the background pair on its dependence set
  (W : TermGroup Z.setting.cubeSystem γ z.term.label.ord_le) (p : κ × ℕ)
  (hpair : PairOn.ofCurrent (Z.scales.spacing 0) Z.runData.c.hG
      (W.2.dependenceSet (8 * Z.setting.cubeSystem.M)) z.backgroundConfig ∈
    stepNbhd G Z.scales b.βd b.cF z.n (bs z.n).stepRadius z.backgroundConfig
      (W.2.dependenceSet (8 * Z.setting.cubeSystem.M)))
  (hWn : (W.1 : ℕ) + 1 = z.n) (hW : F.toDressedLoopForm.IsDeviationSpecies W)
  (hp : p ∈ W.2.traversals Z.setting.cubeSystem.M) (hconn : Cubes.IsTouchConn W.2.domain)
  (hD : ∀ q ∈ F.productionSpace b bs W, q.1 ∈ F.domain W)
  (hhol : PairOn.HolomorphicOn G (W.productionNbhd b bs (1 : GField G Z.scales.size))
    (fun q ↦ F.insertion W q 0))
  (hcov : IsCovariantInsertion ℂ γ (fun i ↦ (π i).toGL) W.2.intervals (F.domain W)
    (fun q ↦ F.insertion W q 0))
  (hzero : F.insertion W PairOn.trivial 0 = 0)

include hK ha₀ ha₁ hB₃ hm hR₂ hRM hcollar hδ hδa hR hRs hR' hRF hRa hZ hγ hreal hpair hWn hW hp
  hconn hD hhol hcov hzero

/-- **The weighted deviation bound of a new insertion at a field of a flat run** ([WL]
`prop:new-deviation`, `eq:new-per-insertion`).  Let `z` be a field of the support of a term of
order `n ≥ 1`, without large-field regions, of a density of a chain run, and `U` its background.
Let the `γ_c` be loops of the step `n` (`IsStepLoops`, the setting of `sec:count`).  Let `W` be a
group of the deviation species made at the step `n`, with a connected domain, and `p` a traversal of
its step.  Let its insertion be covariant on its domain, which contains the domain `𝒟_W` of its
production, vanish at the trivial pair, and be holomorphic on `𝒮_n(1)|_{X^+_W}`, and let
`sup_{𝒟_W} ‖Y_W‖ ≤ B`.  Then
`e^{θ(W)} ‖Y_W(U, J(U))‖ ≤ B₃ (4 C_box + 3) M / R · e^{θ(W)} B · Dev_p(W; U)`.

Assumed here: the gauge numbers `a₀`, `a₁`, `B₃`, `m`, `R₂` of the support theorem and their
conditions (expected from `lem:background-gauge`, `app:constants`), the bounds of `δ̄_n` and of the
Cauchy radius `R` (expected from `eq:cauchy-constants` for small `γ`), that the real points of the
term are real configurations of the step (expected from `def:dressed-loop`(iii)), and that the pair
of `U` with its current lies in `𝒮_n(U)|_{X^+_W}` (expected from `sec:carried-complex`(b)). -/
theorem weighted_insertionAt_le (B : ℝ) (hB₀ : 0 ≤ B)
    (hB : F.productionSup b bs W ≤ ENNReal.ofReal B) :
    Real.exp (F.θ W) * ‖F.toDressedLoopForm.insertionAt
        (Z.scales.spacing 0) Z.runData.c.hG z.y W‖ ≤
      (B₃ * (4 * (boxConstant : ℝ) + 3) * Z.setting.cubeSystem.M / R *
        Real.exp (F.θ W) * B) * W.insertionDeviation p (z.term.backgroundField z.y) := by
  have hL : 11 ≤ L := le_trans (by norm_num) P.fortyNine_le_L
  have hl : l = Z.setting.cubeSystem.cellNum z.n :=
    Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < L)) <| h.trans
      (Z.setting.cubeSystem.L_pow_mul_cellNum (z.n_le.trans (Nat.le_add_left _ _))).symm
  have hout := z.outerVariables_eq_zero z.y
  have hbg := hreal (z.term.mem_realPoints_of_integrand_ne_zero z.integrand_ne_zero)
  rw [hout] at hbg
  have hUD : PairOn.ofCurrent (Z.scales.spacing 0) Z.runData.c.hG
      (W.2.dependenceSet (8 * Z.setting.cubeSystem.M)) (z.term.backgroundField z.y).toConfig ∈
        W.productionNbhd b bs (z.term.backgroundField z.y) := by
    rw [W.mem_productionNbhd_iff hWn, ← z.backgroundConfig_eq]
    exact hpair
  exact F.weighted_insertionAt_le_of_axialBackground z.term Z.runData.c Z.runData.c.𝔱 z.y π W p b
    bs B₃ R B hK (Z.hasPreCouplingNumbers.r_eq ▸ ha₀) ha₁ (by linarith) hL hm hR₂ hRM
    z.hasAxialBackground Z.isMinimalOrbit hZ z.dataRegular z.mem_history.1 z.mem_history.2
    (Z.isRunData.δ_pos z.n).le hδ hδa hWn hl hcollar hγ hW.2.2 hp hconn (by linarith) le_rfl hR hRs
    hR' hRF hRa hout (hreal z.term.one_mem_realPoints) hbg hUD hD hhol hcov hzero hB₀ hB

/-- **The per-insertion inequality for a new group at a field of a flat run** ([WL]
`eq:per-insertion` with the coefficient of `prop:new-deviation`).  In the setting of
`weighted_insertionAt_le`, with loops of the step (`IsStepLoops`, the setting of `sec:count`), let
the recorded size `S_W` of the group be finite and at least
`sup_{𝒟_W} ‖Y_W‖ + |c_W|` (`def:dressed-loop`(vii)), and let the form have the coefficient
`b_W = B₃ (4 C_box + 3) M / R · e^{θ(W)} S_W`.  Then
`e^{θ(W)} ‖Y_W(U, J(U))‖ ≤ b_W Dev_p(W; U)`.

This is the clause `perInsertion_le` of `DressedLoopForm.IsDressed` for the group `W` at the field
`z`, at the traversals of the step of `W`.  The class of the form is not assumed. -/
theorem perInsertion_le_of_madeSize
    (hsize : F.productionSup b bs W + ‖F.subtracted W‖ₑ ≤ F.madeSize W) (hfin : F.madeSize W ≠ ⊤)
    (hcoeff : F.perInsertionCoeff W =
      B₃ * (4 * (boxConstant : ℝ) + 3) * Z.setting.cubeSystem.M / R *
        Real.exp (F.θ W) * (F.madeSize W).toReal) :
    Real.exp (F.θ W) * ‖F.toDressedLoopForm.insertionAt
        (Z.scales.spacing 0) Z.runData.c.hG z.y W‖ ≤
      F.perInsertionCoeff W * W.insertionDeviation p (z.term.backgroundField z.y) := by
  rw [hcoeff]
  exact z.weighted_insertionAt_le π F b bs ℓ s a₀ a₁ B₃ R hK ha₀ ha₁ hB₃ hm hR₂ hRM hcollar hδ hδa
    hR hRs hR' hRF hRa hZ hγ hreal W p hpair hWn hW hp hconn hD hhol hcov hzero _
    ENNReal.toReal_nonneg (by rw [ENNReal.ofReal_toReal hfin]; exact le_self_add.trans hsize)

end ParameterConstants.ChainRunSetting.TermField

end CoreLean.WilsonLoop
