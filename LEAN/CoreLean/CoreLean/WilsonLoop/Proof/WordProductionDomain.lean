module

public import CoreLean.WilsonLoop.Proof.DressedInsertionFamily
public import CoreLean.WilsonLoop.Proof.FlatMoveNeighbourhood
public import CoreLean.WilsonLoop.Proof.InductiveStepConditions
public import CoreLean.WilsonLoop.Proof.MemberProductionMoves

/-!
# The members of a flat word at their production domains — [WL] `lem:word-expansion`

The factors of the word of a family `𝔅` of the step `k` are evaluated at the moved pairs
`(e^{iη𝐇(s, B)}U, J)`, one curve of parameters `s` for all members.  Under
`eq:expansion-condition` this file puts these pairs, for every `s` of a ball, in the set
`𝒮_{j(W)}(U)|_{X^+_W}` of `eq:production-space` of every member `W` at once, on a term without
large-field regions, and concludes that the insertions are analytic along the moved pairs.

## Main definitions

* `LocalisationField.MapsToProductionNbhds`: for every `W ∈ 𝔅` the moved pairs on `X^+_W` lie in
  the set of the production of `W`, for all parameters of a ball.

## Main statements

* `ParameterConstants.TubeSetting.mapsToProductionNbhds_of_shift`: the condition at one step
  `n ≥ k`, from a small real representative and the bound of the shifts.
* `ParameterConstants.ChainRunSetting.half_radius_of_expansionConditionAt`: the inequality
  `c_𝐉 h_n ≤ 𝖺_n / 2` from `eq:expansion-condition`, for any `β`.
* `ParameterConstants.ChainRunSetting.mapsToProductionNbhds_of_expansionConditionAt`: the
  condition at the step `k` of a chain run, under `eq:expansion-condition`.
* `ParameterConstants.ChainRunSetting.mapsToProduction_and_analyticOnMovedPairs`: the condition
  and the analyticity of the family of insertions of a fully dressed loop.

## Implementation notes

The small real representative of `(U, J(U))` and the bounds of the localised field are
hypotheses.  The first is expected from Core `prop:membership-background` and
`prop:chain-membership`, the second from `eq:localised-h-size`.  The bounds include the Hölder
quotient of the gradient; a bound of the gradient alone does not give it.  The number `β = 3/80` of
`eq:expansion-condition` and the Hölder exponent `β_d` of the spaces of pairs are different
numbers.

## References

* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `eq:space-of-step`,
  `eq:production-space`, `eq:localised-h-size`, `eq:expansion-condition`,
  `eq:parameter-expansion`, `lem:word-expansion`, `lem:space-inclusion`(i).
* Core `def:pair-space`, `prop:space-stability`(i).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The condition on a family -/

/-- **The moved pairs lie in the production sets of all members** ([WL] `eq:production-space`,
`lem:word-expansion`): for every group `W` of the family `𝔅` and all parameters `‖s‖ < R`, the
moved pair `(e^{iη𝐇(s, B)}U, J)` on `X^+_W` lies in the set `𝒮_{j(W)}(U)|_{X^+_W}` of the step at
which `W` was made.  The parameters, the field `B` and the centre `U` are the same for all
members. -/
def LocalisationField.MapsToProductionNbhds {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {Λ : ℝ}
    {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {k : ℕ} {hk : k ≤ C.k} {m : ℕ}
    [NeZero m] {ι : Type*} [Fintype ι] (H : LocalisationField G C.size m ι)
    (𝔅 : Finset (TermGroup C γ hk)) (c : DressedLoopConstants Λ) (bs : ℕ → DressedLoopBounds)
    (a : ℂ) (hG : G.LieInput) (η : ℂ) (U : GField G C.size) (B : Form1 N m) (R : ℝ) : Prop :=
  ∀ W ∈ 𝔅, Set.MapsTo (H.movedPair a hG η U B (W.2.dependenceSet (8 * C.M))) (Metric.ball 0 R)
    (W.productionNbhd c bs U)

namespace ParameterConstants

variable {N L m : ℕ} [NeZero N] [NeZero m] {G : GaugeGroup N} [CompactSpace G.carrier]
  [ConnectedSpace G.carrier] {PC : ParameterConstants L} {κ ι : Type*} [DecidableEq κ]
  [Fintype ι] {Λ : ℝ} {k j : ℕ}

/-! ### One step of a tube setting -/

/-- **Small shifts of a real configuration map into the production sets** ([WL]
`lem:word-expansion`, with `lem:space-inclusion`(i)): let `n ≥ k` be a step with the radius `𝖺_n`.
Assume that `(U, J(U))` has the real representative `U` with the bounds `δ ≤ c_F 𝖺_n / 4` at the
scale `n` (expected from Core `prop:membership-background` and `prop:chain-membership`), and that
for `‖s‖ < R` the move is `η𝐇(s, B) = a₀ A_s` with a field `A_s` in `𝔤^c` of the size `ρ` at the
scale `n` (expected from `eq:localised-h-size`), where `(C₂₂ / c_F) ρ ≤ 𝖺_n / 2` and
`𝖺_n ≤ C₁₃` (expected from `eq:step-radius` at small coupling).  Then the moved pairs lie in the
production sets of all groups made up to the step `k`. -/
theorem TubeSetting.mapsToProductionNbhds_of_shift (S : PC.TubeSetting)
    {γ : κ → List (Bond S.cubeSystem.size)} {hk : k ≤ S.cubeSystem.k}
    (c : DressedRunConstants Λ PC.A₁ PC.p₀) (x : ℕ → ℝ) (E : Ensemble (S.cubeSystem.cellNum j) G)
    (Q : PairSpaceParams N S.cubeSystem G) (H : LocalisationField G S.cubeSystem.size m ι)
    (U : GField G S.cubeSystem.size) (B : Form1 N m) (𝔅 : Finset (TermGroup S.cubeSystem γ hk))
    (R δ ρ : ℝ) (η : ℂ) (A : (ι → ℂ) → Form1 N S.cubeSystem.size) {n : ℕ} (hkn : k ≤ n)
    (hn : n ≤ S.k) (hq₀ : 0 ≤ PC.q₀) (hβd : Q.βd = c.βd)
    (ha₁₃ : (S.runBounds c x E n).stepRadius ≤ spaceStabilityC13 N) (hδ : 0 ≤ δ)
    (hδa : δ ≤ c.cF * (S.runBounds c x E n).stepRadius / 4)
    (hρa : spaceStabilityC22 N / c.cF * ρ ≤ (S.runBounds c x E n).stepRadius / 2)
    (hU : IsPairSpaceRep S.cubeSystem G Q.βd Q.Br n δ 0 δ
      (PairOn.ofCurrent (S.cubeSystem.spacing 0) Q.setting.hG univ U.toConfig)
      (SupportField.restrict univ U) 0)
    (hA : ∀ s ∈ Metric.ball 0 R, (S.cubeSystem.spacing 0 : ℂ) • A s = η • H s B ∧
      (∀ μ x, A s μ x ∈ G.lieC) ∧
      IsShiftOfSize S.cubeSystem.toScales U.toConfig univ n c.βd ρ (A s) 0) :
    H.MapsToProductionNbhds 𝔅 c.toDressedLoopConstants (S.runBounds c x E)
      (S.cubeSystem.spacing 0) Q.setting.hG η U B R := by
  intro W _ s hs
  obtain ⟨hAs, hmem, hshift⟩ := hA s hs
  have hρ : 0 ≤ ρ := (mul_nonneg (S.cubeSystem.spacing_pos n).le (norm_nonneg _)).trans
    (hshift.A_le (0, 0) (mem_bondsIn.2 ⟨mem_univ _, mem_univ _⟩))
  have hmove : H.movedPair (S.cubeSystem.spacing 0) Q.setting.hG η U B univ s ∈
      stepNbhd G S.cubeSystem.toScales c.βd c.cF n (S.runBounds c x E n).stepRadius
        U.toConfig univ := by
    rw [LocalisationField.movedPair, ← hAs, ← RetainedSmallField.SignedPerm.expMul_eq_moveC, ← hβd]
    exact mem_stepNbhd_of_shift_of_real_rep Q U c.cF _ δ ρ (A s) hn c.cF_pos c.cF_le_one
      (S.runBounds_stepRadius_pos x c E hn) ha₁₃ hδ hδa hρ hρa hU hmem (hβd ▸ hshift) univ
  exact S.restrict_mem_productionNbhd c x E hq₀ hkn hn hmove W (subset_univ _)

/-! ### The step of a chain run -/

namespace ChainRunSetting

variable {P : ZeroCouplingSetting G L} {eMc : ℕ} {O : OldTestsConstants}
  {Hc : HistoryPlaquetteConstants} (Z : PC.ChainRunSetting G P eMc O Hc)

omit [ConnectedSpace G.carrier] in
/-- **The bound of the moves from [WL] `eq:expansion-condition`**: since `min(β, 1) ≤ 1`, the
inequality `c_𝐉 h_n ≤ ½ min(β, 1) 𝖺_n` gives `c_𝐉 h_n ≤ 𝖺_n / 2`, for every `β`, where the radius
`𝖺_n` is that of the bounds of the run. -/
theorem half_radius_of_expansionConditionAt {β C₂₂ CH r : ℝ} {n : ℕ}
    {c : DressedRunConstants Λ PC.A₁ PC.p₀} (E : Ensemble (Z.setting.cubeSystem.cellNum j) G)
    (hn : n ≤ Z.setting.k) (h : Z.ExpansionConditionAt β c.toDressedLoopConstants C₂₂ CH r n) :
    C₂₂ / c.cF * Z.localisedFieldBound CH r n ≤
      (Z.setting.runBounds c Z.run.x E n).stepRadius / 2 := by
  have ha := (Z.setting.runBounds_stepRadius_pos Z.run.x c E hn).le
  rw [TubeSetting.runBounds_stepRadius] at ha ⊢
  refine h.trans ?_
  rw [mul_assoc, one_div, inv_mul_eq_div]
  gcongr
  exact mul_le_of_le_one_left ha (min_le_right β 1)

variable {γ : κ → List (Bond Z.setting.cubeSystem.size)}
  (c : DressedRunConstants Λ PC.A₁ PC.p₀) (E : Ensemble (Z.setting.cubeSystem.cellNum j) G)
  (Q : PairSpaceParams N Z.setting.cubeSystem G) (H : LocalisationField G Z.scales.size m ι)
  (U : GField G Z.scales.size) (B : Form1 N m)

/-- **The moved pairs of a word lie in the production sets of its members** ([WL]
`lem:word-expansion`, `eq:expansion-condition` with its `β = 3/80`): the case `n = k`, `ρ = h_k` of
`TubeSetting.mapsToProductionNbhds_of_shift` at a chain run.  The small real representative and the
size `h_k` of the localised field are assumed as there. -/
theorem mapsToProductionNbhds_of_expansionConditionAt {hk : k ≤ Z.setting.cubeSystem.k}
    (𝔅 : Finset (TermGroup Z.setting.cubeSystem γ hk)) (CH r R δ : ℝ) (η : ℂ)
    (A : (ι → ℂ) → Form1 N Z.scales.size) (hq₀ : 0 ≤ PC.q₀) (hβd : Q.βd = c.βd)
    (ha₁₃ : (Z.setting.runBounds c Z.run.x E k).stepRadius ≤ spaceStabilityC13 N) (hδ : 0 ≤ δ)
    (hδa : δ ≤ c.cF * (Z.setting.runBounds c Z.run.x E k).stepRadius / 4)
    (hexp : Z.ExpansionConditionAt wlCascadeBeta c.toDressedLoopConstants (spaceStabilityC22 N)
      CH r k)
    (hU : IsPairSpaceRep Z.setting.cubeSystem G Q.βd Q.Br k δ 0 δ
      (PairOn.ofCurrent (Z.scales.spacing 0) Q.setting.hG univ U.toConfig)
      (SupportField.restrict univ U) 0)
    (hA : ∀ s ∈ Metric.ball 0 R, (Z.scales.spacing 0 : ℂ) • A s = η • H s B ∧
      (∀ μ x, A s μ x ∈ G.lieC) ∧
      IsShiftOfSize Z.scales U.toConfig univ k c.βd (Z.localisedFieldBound CH r k) (A s) 0) :
    H.MapsToProductionNbhds 𝔅 c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E)
      (Z.scales.spacing 0) Q.setting.hG η U B R :=
  Z.setting.mapsToProductionNbhds_of_shift c Z.run.x E Q H U B 𝔅 R δ _ η A le_rfl hk hq₀ hβd
    ha₁₃ hδ hδa (Z.half_radius_of_expansionConditionAt E hk hexp) hU hA

variable [Fintype κ] {d : κ → ℕ} {t : CoreTerm Z.setting.cubeSystem G k}
  (π : ∀ i, UnitaryRep G (d i)) (F : FullDressedLoopForm t γ (d := d))
  (𝔅 : Finset (TermGroup Z.setting.cubeSystem γ t.label.ord_le))

/-- **The insertions of a word are analytic along the moved pairs of its expansion** ([WL]
`lem:word-expansion`, `eq:expansion-condition`, `eq:production-space`): let `F` be a fully dressed
loop on a term without large-field regions, `𝔅` a finite family of its groups, `(U, 0)` a real
configuration of the step `k`, and `‖B‖ < ε` a field in `𝔤^c`.  Suppose the inequality of
`eq:expansion-condition` at the step `k`, with its `β = 3/80` and with `C₂₂` of Core
`prop:space-stability`.  Then for `‖s‖ < R`, where `R` is at most the radius of the parameters,
the moved pairs lie in the sets `𝒮_{j(W)}(U)|_{X^+_W}` of all members `W`, and the family of the
insertions `q ↦ Y_W(q, 0)` is analytic along them.

Three inputs are assumed here: the small real representative of `(U, J(U))` at the scale `k`
(expected from Core `prop:membership-background` and `prop:chain-membership`), the five numbers of
the field `A_s` with `a₀ A_s = η𝐇(s, B)` (expected from `eq:localised-h-size`), and `𝖺_k ≤ C₁₃` for
the radius of the step (expected from `eq:step-radius` at small coupling).  The values of `A_s` in
`𝔤^c` are those of the localised field. -/
theorem mapsToProduction_and_analyticOnMovedPairs (CH r R δ : ℝ) (η : ℂ)
    (A : (ι → ℂ) → Form1 N Z.scales.size)
    (hF : F.IsFullyDressed π c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E)
      (Z.scales.spacing 0) Q.setting.hG)
    (h𝔅 : ∀ W ∈ 𝔅, W ∈ F.groups) (hℓ : t.label.NoLargeFields) (hUk : (U, 0) ∈ F.realConf k)
    (hq₀ : 0 ≤ PC.q₀) (hβd : Q.βd = c.βd) (hR : R ≤ H.paramRadius) (hB : ‖B‖ < H.fieldRadius)
    (hBmem : ∀ μ x, B μ x ∈ G.lieC)
    (ha₁₃ : (Z.setting.runBounds c Z.run.x E k).stepRadius ≤ spaceStabilityC13 N) (hδ : 0 ≤ δ)
    (hδa : δ ≤ c.cF * (Z.setting.runBounds c Z.run.x E k).stepRadius / 4)
    (hexp : Z.ExpansionConditionAt wlCascadeBeta c.toDressedLoopConstants (spaceStabilityC22 N)
      CH r k)
    (hU : IsPairSpaceRep Z.setting.cubeSystem G Q.βd Q.Br k δ 0 δ
      (PairOn.ofCurrent (Z.scales.spacing 0) Q.setting.hG univ U.toConfig)
      (SupportField.restrict univ U) 0)
    (hA : ∀ s ∈ Metric.ball 0 R, (Z.scales.spacing 0 : ℂ) • A s = η • H s B ∧
      IsShiftOfSize Z.scales U.toConfig univ k c.βd (Z.localisedFieldBound CH r k) (A s) 0) :
    (∀ W ∈ 𝔅, Set.MapsTo (H.movedPair (Z.scales.spacing 0) Q.setting.hG η U B
        (W.2.dependenceSet (8 * Z.setting.cubeSystem.M))) (Metric.ball 0 R)
      (W.productionNbhd c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E) U)) ∧
    (hF.isDressed.insertionFamily h𝔅).AnalyticOnMovedPairs H
      (Z.scales.spacing 0) Q.setting.hG η U B R := by
  have hmem : ∀ s ∈ Metric.ball 0 R, ∀ μ x, A s μ x ∈ G.lieC := fun s hs μ x ↦ by
    have ha₀ : (Z.scales.spacing 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Z.scales.spacing_pos 0).ne'
    rw [(eq_inv_smul_iff₀ ha₀).2 (hA s hs).1]
    exact (G.lieCSubmodule Q.setting.hG).smul_mem _ ((G.lieCSubmodule Q.setting.hG).smul_mem _
      (H.mem_lieC s B ((mem_ball_zero_iff.1 hs).trans_le hR) hB hBmem μ x))
  have hD := Z.mapsToProductionNbhds_of_expansionConditionAt c E Q H U B 𝔅 CH r R δ η A hq₀ hβd
    ha₁₃ hδ hδa hexp hU fun s hs ↦ ⟨(hA s hs).1, hmem s hs, (hA s hs).2⟩
  exact ⟨hD, hF.analyticOnMovedPairs_insertionFamily h𝔅
    (fun W _ ↦ hF.realConf_subset_realConf_made hℓ W hUk) hR hB hBmem hD⟩

end ChainRunSetting

end ParameterConstants

end CoreLean.WilsonLoop
