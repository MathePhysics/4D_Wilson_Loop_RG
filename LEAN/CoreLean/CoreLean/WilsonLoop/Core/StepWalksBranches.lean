module

public import CoreLean.WilsonLoop.Core.WalkFamilySecondEntry
public import CoreLean.WilsonLoop.Core.StepWalksUpstream
public import CoreLean.WalkIsWide
public import CoreLean.WilsonLoop.GaugeGroup.Logarithm
public import CoreLean.UnitFormSetting
public import CoreLean.UnitFormDomains
public import CoreLean.P3Y
public import CoreLean.UFW2b
public import CoreLean.P3V3b
public import CoreLean.WilsonLoop.Core.StepWalksNeumann
public import CoreLean.WilsonLoop.Core.StepWalksReblock
public import CoreLean.WilsonLoop.Core.StepWalksTransfer
public import CoreLean.WilsonLoop.Core.WalkFamilyDataNorm
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.InvSqrtIntegral
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.LogIntegral

/-!
# The walk families of a step in the order of the Core — `lem:unit-form-walks`,
`lem:unit-second-entry`, `lem:square-root-walks`, `lem:logarithm-walks`, `thm:unit-lattice`(v)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, §12.3–§13) proves the existence of the walk
families of a step lemma by lemma, each proof using the families of the earlier lemmas.  This file
states these lemmas, one theorem for each, in the form of `StepWalks.lean`
(`IsUnitFormWalks`, `IsSecondEntryWalks`, `IsResolventWalks`, `IsInvSqrtWalks`, `IsLogWalks`),
with the earlier families as inputs.  They are the independent branches of the skeleton; from them
`exists_isStepWalks_coreOrder` chooses the families of all steps at once, with no `sorry` of its
own.

`exists_isStepWalks` (`Core/StepWalksExistence.lean`) proves the families of all steps from
upstream's `WalkFamilies.ActStep`, with the rate and the constants chosen after the exponent `β` of
the local domains and with `10 M a_k < ℓ_𝕋`.  `exists_isStepWalks_coreOrder` chooses the rate and
the constants which the Core chooses from `L` and `G` before `β`, and asks no condition on the
torus; it is the stronger statement, and rests on the three sorried lemmas below.  The proofs of
`lem:square-root-walks` and `lem:logarithm-walks` here are the Core's (integrals of the resolvents,
`Core/StepWalksNeumann.lean`, `Core/StepWalksResolventIntegral.lean`), and are free of `sorry`.

## The quantifiers

The Core fixes its numbers in an order.  The rate bound of `lem:unit-second-entry`, `γ_r` and the
constants `C_U`, `δ_U`, `δ_I`, `2C^U_{inv}` depend on `L` and `G` only (the lemmas say so).  The
exponent `β` of the local domains `𝔔^γ_v` comes next: the numbers `c_cube`, `c_E`, `c_Γ`, `c'_Γ`
of the local domains depend on `L`, `G` and `β` (`lem:block-extension`, l. 10267; the table of the
numbers, l. 23763), and so do `M_w`, `a_w`, the constants `C_I`, `γ_U`, `C_{1/2}`, `C_{log}` and the
lower bound of `M`; then come `γ ≤ γ_U` and the step.  The Core fixes one block size `M_w = L^{m_w}`
of the walks, large enough for all lemmas (`def:parameter-operators`(i)), and its constants `C_I`,
`γ_U`, `C_{1/2}`, `C_{log}` are those of this `M_w`; so the theorems which provide them choose them
after `m_w ≥ m_{w,0}`, and do not claim one choice for all block sizes.  Each lemma requires the
numbers `M_w` large and `c_cube, …, a_w` small enough, and its own constants are uniform in the
step.  The theorems state this as thresholds: each gives its thresholds (`WalkNumbers.IsSmall`,
`mw₀ ≤ mw`, `IsWalkStep` with the lower bounds `ϱ` of `M` and `Rw` of the separation), after `β`
where `β` is in play, and holds for **all** numbers beyond them, so that
`exists_isStepWalks_coreOrder` can
take the numbers beyond the thresholds of all lemmas, and expose its own thresholds to its users.
The constants of the earlier families are universally quantified inputs, chosen before the constants
which depend on them (`γ_r` depends on `C_U` and `δ_U`, `eq:unit-inverse-constants`).

The three statements at numbers chosen with the constants (`exists_walkNumbers_isUnitFormWalks`,
`exists_walkNumbers_isSecondEntryWalks`, `exists_walkNumbers_isResolventWalks`) are sorried in this
order of the Core.  Upstream proves the families of a step only with the rate and the constants
depending on `β` (`WalkFamilies.unit_step`, `WalkFamilies.exists_actStep`);
`Core/StepWalksActStep.lean` brings these into the form of `Core/StepWalks.lean`, and users who need
only this version take that route.

The facts about the setting of a step which are not about the families are separate theorems: the
existence of the coordinate settings of upstream's `Γ_S` (`exists_isStepCoord`) and the bound
`‖Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)‖₂ ≤ ½` of `lem:unit-second-entry`(ii)
(`exists_dataNorm₂_gammaS_sub_le`).

## Main statements

* `exists_isUnitFormWalks` (`lem:unit-form-walks`(i)), `exists_isSecondEntryWalks`
  (`lem:unit-second-entry`(ii)), `exists_isResolventWalks` (`lem:unit-inverse-walks`(iv),
  `lem:unit-second-entry`(iii), `thm:unit-lattice`(v)), `exists_isInvSqrtWalks`
  (`lem:square-root-walks`), `exists_isLogWalks` (`lem:logarithm-walks`): the branches;
  `exists_isUnitFormWalks`, `exists_isSecondEntryWalks` and `exists_isResolventWalks` are proved
  from `exists_walkNumbers_isUnitFormWalks`, `exists_walkNumbers_isSecondEntryWalks` and
  `exists_walkNumbers_isResolventWalks`, the lemmas at numbers chosen with the constants (sorried;
  their docstrings say how upstream's statements differ); `exists_isInvSqrtWalks` is proved from
  the family of the resolvents for large `x` (`exists_isResolventWalksOn_Ici`, proved from
  `exists_isShiftedResolventWalksOn_inv_Ici` and the family of the identity) and the
  integral formula of the inverse square root
  (`ContinuousLinearMap.IsSymmPosDefOn.isInvSqrtOn_integral`); `exists_isLogWalks` is
  proved in the same way from the family of the resolvents less `x^{-1}` for large `x`
  (`exists_isShiftedResolventWalksOn_inv_Ici`, proved from the Neumann series of
  `isShiftedResolventWalksOn_shiftedNeumannFamily` in `Core/StepWalksNeumann.lean`) and the
  integral formula of the logarithm (`ContinuousLinearMap.IsSymmPosDefOn.isLogOn_integral`).
  Both are free of `sorry`.
* `exists_isStepCoord` (proved from upstream's `WalkFamilies.setting_exists`),
  `exists_dataNorm₂_gammaS_sub_le` (proved from `exists_isSecondEntryWalks`): about the setting.
* `exists_isStepWalks_coreOrder`: the walk families of all steps and the existence of the coordinate
  settings, proved from the branches and `exists_isStepCoord`.

The numbers `WalkNumbers` and the steps `IsWalkStep` are in `Core/StepWalksExistence.lean`, the
hypotheses of upstream's statements which they give in `Core/StepWalksUpstream.lean`.

## References

* Core, `def:step-setting`, `def:parameter-operators`, `def:unit-walks`, `lem:unit-form-walks`,
  `eq:unit-inverse-constants`, `lem:unit-inverse-walks`, `lem:unit-second-entry`,
  `lem:square-root-walks`, `lem:logarithm-walks`, `thm:unit-lattice`(v).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

open Set MeasureTheory Real

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies RetainedUnit
  MultiscaleAverages

/-! ### Choices of thresholds -/

/-- A choice of a witness of an implication: if `p` gives an `a` with `q a`, there is an `a` which
has `q a` whenever `p` holds. -/
private theorem exists_imp_of_imp_exists {α : Sort*} [Nonempty α] {p : Prop} {q : α → Prop}
    (h : p → ∃ a, q a) : ∃ a, p → q a := by
  by_cases hp : p
  · obtain ⟨a, ha⟩ := h hp
    exact ⟨a, fun _ ↦ ha⟩
  · exact ⟨Classical.arbitrary α, fun h' ↦ (hp h').elim⟩

/-- Five elements above `y` of a linear order have a common lower bound above `y`. -/
private theorem exists_gt_le₅ {α : Type*} [LinearOrder α] {y x₁ x₂ x₃ x₄ x₅ : α} (h₁ : y < x₁)
    (h₂ : y < x₂) (h₃ : y < x₃) (h₄ : y < x₄) (h₅ : y < x₅) :
    ∃ x, y < x ∧ x ≤ x₁ ∧ x ≤ x₂ ∧ x ≤ x₃ ∧ x ≤ x₄ ∧ x ≤ x₅ :=
  ⟨min (min x₁ x₂) (min x₃ (min x₄ x₅)), lt_min (lt_min h₁ h₂) (lt_min h₃ (lt_min h₄ h₅)),
    min_le_of_left_le (min_le_left _ _), min_le_of_left_le (min_le_right _ _),
    min_le_of_right_le (min_le_left _ _),
    min_le_of_right_le (min_le_of_right_le (min_le_left _ _)),
    min_le_of_right_le (min_le_of_right_le (min_le_right _ _))⟩

/-- Five elements of a linear order have a common upper bound. -/
private theorem exists_ge₅ {α : Type*} [LinearOrder α] (x₁ x₂ x₃ x₄ x₅ : α) :
    ∃ x, x₁ ≤ x ∧ x₂ ≤ x ∧ x₃ ≤ x ∧ x₄ ≤ x ∧ x₅ ≤ x :=
  ⟨max (max x₁ x₂) (max x₃ (max x₄ x₅)), le_max_of_le_left (le_max_left _ _),
    le_max_of_le_left (le_max_right _ _), le_max_of_le_right (le_max_left _ _),
    le_max_of_le_right (le_max_of_le_right (le_max_left _ _)),
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _))⟩

/-! ### The branches -/

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) [CompactSpace G.carrier]
  [ConnectedSpace G.carrier] {L : ℕ} (hL : 28 ≤ L)
  {rM : ℝ} (hrM : 0 < rM)


omit [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
/-- **The union of the weighted integrals of the families of the resolvents of a step** (Core, the
proofs of `lem:square-root-walks` and `lem:logarithm-walks`, "The integral"):
`IsResolventWalksOn.exists_union_integral` for the local domains `𝔔_{ΓX}` of numbers below
`1/256`, a step as in the Core, the family of `lem:unit-second-entry`(iii) on `[0, γ_r]` with the
constant `C_inv` and the rate `δ_I`, and a family of the resolvents less `c(x)1_S` on `[γ_r, ∞)`
with the constants `B` and the rate `δ_I/8`: the union of the integrals is a family on the data on
`S` with the constants `(∫_0^{γ_r} |w|C_inv + ∫_{γ_r}^∞ |w|B, 0, δ_I/8)`, with
`lem:second-entry`(i), and an expansion of
`∫_0^{γ_r} w(x)X(x) dx + ∫_{γ_r}^∞ w(x)(X(x) - c(x)1_S) dx` for inverses `X(x)` of
`x + Γ_S(𝐔, 𝐉)` for all `x > 0`. -/
theorem IsResolventWalks.exists_union_integral_qGamX {d : WalkNumbers} {c₀ a : ℝ}
    (hd : d.IsSmall c₀ a) (hc₀ : c₀ ≤ 1 / 256) {mw : ℕ} {ϱ : ℝ} {Rw : ℕ} {S : SeqDom} {n : ℕ}
    (hs : IsWalkStep L mw ϱ Rw S n) {hmw hC hM hR}
    {hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR Set.univ}
    {Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))} {γ β γr Cinv δI : ℝ} {c w : ℝ → ℂ}
    {B : ℝ → ℝ} {F₂ F₃ : DataParamFamily hD (200 * S.L) N}
    (h₂ : IsResolventWalks hG Sb (d.qGamX G hM hR n γ β) d.aw rM γr Cinv δI F₂)
    (h₃ : IsShiftedResolventWalksOn hG Sb (d.qGamX G hM hR n γ β) d.aw rM (Ici γr) c B (δI / 8)
      F₃) (hγr : 0 ≤ γr) (hδI : 0 ≤ δI) (hw : ContinuousOn w (Ioi 0))
    (hBs : IntegrableOn (fun x ↦ ‖w x‖ * Cinv) (Ioc 0 γr))
    (hBl : IntegrableOn (fun x ↦ ‖w x‖ * B x) (Ioi γr)) :
    ∃ F : DataFamily hD (200 * S.L) N,
      IsDataFamilyOn hG Sb (d.qGamX G hM hR n γ β)
        ((∫ x in Ioc 0 γr, ‖w x‖ * Cinv) + ∫ x in Ioi γr, ‖w x‖ * B x) (δI / 8) F ∧
      F.IsPairFunction G (d.qGamX G hM hR n γ β) ∧
      ∀ Φ, IsWalkQuad G hD (200 * S.L) (d.qGamX G hM hR n γ β) d.aw Φ →
      ∀ σ, IsStepCoord S n rM Φ.U σ →
        ∃ X : ℝ → _, (∀ x ∈ Ioi (0 : ℝ), ContinuousLinearMap.IsInverseOn (restrS S n Sb)
          (lieCData hG (oldSeq S n) : Set _)
          ((x : ℂ) • restrS S n Sb + GammaS hG S n Set.univ Φ.U Φ.J σ Sb) (X x)) ∧
        IntegrableOn (fun x ↦ w x • X x) (Ioc 0 γr) ∧
        IntegrableOn (fun x ↦ w x • (X x - c x • restrS S n Sb)) (Ioi γr) ∧
        F.IsExpansion Φ ((∫ x in Ioc 0 γr, w x • X x) +
          ∫ x in Ioi γr, w x • (X x - c x • restrS S n Sb)) := by
  have hsep : 27 * ((20 + 2 * (200 * S.L)) * (retainedBaseReblock (oldSeq S n) mw hmw hC).L) ≤
      (retainedBaseReblock (oldSeq S n) mw hmw hC).R := by
    have := hs.walkBlock_le_walkR hmw hC
    rwa [← hs.L_eq] at this
  exact IsResolventWalksOn.exists_union_integral hG
    ((((isResolventWalks_iff_isResolventWalksOn hG).1 h₂).mono hG (fun _ _ ↦ subset_rfl) le_rfl
      (by linarith)).mono_set hG Ioc_subset_Icc_self)
    (h₃.mono_set hG Ioi_subset_Ici_self) hγr hw hBs hBl (by positivity)
    (hd.isLocalDomains_qGamX hG hc₀ n γ β) hsep

include hG hL hrM

omit hG [ConnectedSpace G.carrier] in
/-- **The coordinate settings of the step exist** (Core, `def:unit-form`, `lem:unit-form-walks`(i):
"the objects of `def:unit-form` exist"): at every pair `(𝐔, 0)` on `T^{(0)}` admissible for `𝔔_Γ`
(the Core's pairs also have their configuration as in `thm:walks`; this is not needed), there is a
coordinate setting of the step `S` at the scale `n` (`IsStepCoord`), for numbers beyond thresholds
which depend on `L`, `G` and `rM` only.  With `admissible_qGam_of_subset_qGam'` and
`WalkNumbers.qGamX_subset_qGam'`, it serves the quadruples admissible for `𝔔_{ΓX}`. -/
theorem exists_isStepCoord :
    ∃ (c a ϱ : ℝ) (mw₀ Rw : ℕ), 0 < c ∧ 0 < a ∧
      ∀ d : WalkNumbers, d.IsSmall c a → ∀ mw, mw₀ ≤ mw → ∀ S n, IsWalkStep L mw ϱ Rw S n →
      ∀ hmw hC hM hR {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)]
        (hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR ΩD), ∀ U,
        WalkFamilies.Admissible hD (200 * S.L) (d.qGam G hM hR) Set.univ ⟨U, 0, 0, 0⟩ →
        ∃ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n, IsStepCoord S n rM U σ := by
  obtain ⟨c, hc, hset⟩ := WalkFamilies.setting_exists G (GaugeGroup.isClosed_mats G)
    (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)) ((L - 1) / 2) (by omega) hrM
  refine ⟨c, 1, 0, 3, 0, hc, one_pos, fun d hd mw hmw₀ S n hs hmw hC hM hR ΩD _ hD U hU ↦ ?_⟩
  have hR₂ : 2 * S.L ≤ (retainedBaseReblock (oldSeq S n) mw hmw hC).R :=
    le_trans (by rw [hs.L_eq]; nlinarith only) (hs.walkBlock_le_walkR hmw hC)
  have hRM : 2 * (S.L : ℝ) ≤
      (((retainedBaseReblock (oldSeq S n) mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) := by
    exact_mod_cast hR₂.trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos mw))
  exact hset S hs.hS_eq hs.lt_k mw hmw hC hD hs.four_mul_hS_add_four_le_nn hR₂ hRM
    (Nat.pow_le_pow_right S.Lpos hmw₀) (by have := hs.le_R; omega) (d.qGam G hM hR)
    (fun q _ hΦ ↦ qSmall_mono_c hd.cGam_le_of_le (qGam_zero_sub G _ _ _ _ q hΦ)) ⟨U, 0, 0, 0⟩ hU

/-- **`lem:unit-form-walks`(i) at numbers chosen with the constants**: there are numbers
`c_cube, c_E, c_Γ, a_w > 0` (the numbers `d₀`), constants `C_U ≥ 0`, `δ_U > 0` and thresholds of the
step, which depend on `L`, `G` and `rM` only, such that for every step as in the Core and every
`S ⊆ 𝖻^*(𝒪)` there is a family with `IsUnitFormWalks` on `𝔔_Γ` of these numbers, with
`R_X = 50L` and `R_W = 200L`.  This is the form of upstream's statements, which choose the numbers
(`WalkFamilies.UnitFormWalksStatementT2`); `exists_isUnitFormWalks` follows by moving the family to
the smaller numbers (`IsUnitFormWalks.mono`).

The statement keeps the Core's radii `0` and `R_X` of the walks, which the evidence does not
support (tentative): `lem:block-walks`(i) claims the radii `0` for the family of `Y`, hence
`0` and `R_X` here, but the Core's own proof of `lem:scalar-block-inverse-walks` (l. 9937: "radius
`0` for the first three and `2` for the last two") and `lem:g-walks` (terms in `□̃⁶`) give walks of
the radii at most `2` only.  Upstream proves this form with the radii at most `2` or `R_X`
(`WalkFamilies.unit_form_walks_T2` with the family of `Y` of `WalkFamilies.y_family_perS`, as
assembled in `WalkFamilies.unit_lattice_v_T'`), and at every step
(`WalkFamilies.exists_actStep`, with the family `UnitPieces.famF₀`) only with the constants `C_U`,
`δ_U` depending on the exponent `β` of the later lemmas, whereas `lem:unit-form-walks` does not
involve `β`. -/
theorem exists_walkNumbers_isUnitFormWalks :
    ∃ (d₀ : WalkNumbers) (CU δU ϱ : ℝ) (mw₀ Rw : ℕ), 0 < d₀.ccube ∧ 0 < d₀.cE ∧ 0 < d₀.cGam ∧
      0 < d₀.aw ∧ 0 ≤ CU ∧ 0 < δU ∧
      ∀ mw, mw₀ ≤ mw → ∀ S n, IsWalkStep L mw ϱ Rw S n →
      ∀ hmw hC hM hR (hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR
        Set.univ), ∀ Sb ⊆ bStarO S n, ∃ F : DataFamily hD (200 * S.L) N,
        IsUnitFormWalks hG Sb (50 * S.L) (d₀.qGam G hM hR) d₀.aw rM CU δU F := by
  -- Planned: upstream's `unit_form_walks_T2` with the family of `y_family_perS` on the walk
  -- sequence of the step, in upstream's `WalkSetting` (`IsWalkStep.exists_walkSetting`), its
  -- conclusions (i) read by `IsUnitFormWalks.of_isWalkFamily`; open: the radii `0` and `R_X`.
  have _ := @WalkFamilies.unit_form_walks_T2
  have _ := @WalkFamilies.y_family_perS
  have _ := @IsWalkStep.exists_walkSetting
  have _ := @IsUnitFormWalks.of_isWalkFamily
  -- For a family at the settings of a smaller radius.
  have _ := @IsUnitFormWalks.changeRadius
  sorry

/-- **`lem:unit-form-walks`(i)**: there are thresholds of the numbers and constants `C_U ≥ 0`,
`δ_U > 0`, which depend on `L`, `G` and `rM` only, such that for all numbers beyond the thresholds,
every step as in the Core and every `S ⊆ 𝖻^*(𝒪)` there is a family with `IsUnitFormWalks`, with
`R_X = 50L`, `R_W = 200L` and the local domains `𝔔_Γ`.  (The lemma does not involve `β`.)  Proved
from `exists_walkNumbers_isUnitFormWalks`: the numbers below its numbers have smaller local
domains. -/
theorem exists_isUnitFormWalks :
    ∃ (c a CU δU ϱ : ℝ) (mw₀ Rw : ℕ), 0 < c ∧ 0 < a ∧ 0 ≤ CU ∧ 0 < δU ∧
      ∀ d : WalkNumbers, d.IsSmall c a → ∀ mw, mw₀ ≤ mw → ∀ S n, IsWalkStep L mw ϱ Rw S n →
      ∀ hmw hC hM hR (hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR
        Set.univ), ∀ Sb ⊆ bStarO S n, ∃ F : DataFamily hD (200 * S.L) N,
        IsUnitFormWalks hG Sb (50 * S.L) (d.qGam G hM hR) d.aw rM CU δU F := by
  obtain ⟨d₀, CU, δU, ϱ, mw₀, Rw, hc, hE, hΓ, ha, hCU, hδU, H⟩ :=
    exists_walkNumbers_isUnitFormWalks hG hL hrM (N := N)
  refine ⟨min d₀.ccube (min d₀.cE d₀.cGam), d₀.aw, CU, δU, ϱ, mw₀, Rw,
    lt_min hc (lt_min hE hΓ), ha, hCU, hδU,
    fun d hd mw hmw S n hs hmw' hC hM hR hD Sb hSb ↦ ?_⟩
  obtain ⟨F, hF⟩ := H mw hmw S n hs hmw' hC hM hR hD Sb hSb
  exact ⟨F, hF.mono hG (hd.qGam_subset G (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _)))
    hd.aw_le⟩

/-- **`lem:unit-second-entry`(ii) at numbers chosen with the constants**: there is a rate `δ > 0`,
which depends on `L`, `G` and `rM` only, and for every `β ∈ (0, 1)` there are small numbers `d₀`
(`WalkNumbers.IsOrdered`: `0 < c'_Γ ≤ c_Γ ≤ c_E ≤ c_cube`, `0 < a_w`) and thresholds of the step,
which depend on `L`, `G`, `rM` and `β` only, and for every block size `M_w = L^{m_w}` of the walks
beyond the threshold there are constants `C_I ≥ 0`, `γ_U > 0` such that for every `γ ≤ γ_U`, every
step as in the Core and every `S ⊆ 𝖻^*(𝒪)` there is a family with `IsSecondEntryWalks` with the
constants `(C_I γ, 0, δ)` and the local domains `𝔔_{ΓX}` of the numbers `d₀`.  The constants come
after `m_w` because the Core fixes `M_w` (`def:parameter-operators`(i)): they depend on `L`, `G` and
`β` at that `M_w`.
`exists_isSecondEntryWalks` follows by moving the family to smaller numbers and a smaller rate
(`IsSecondEntryWalks.mono`).

Upstream's `WalkFamilies.unit_second_entry_T''`(ii) uses the family of
`(x + Γ_S(𝐔, 0))^{-1}` from `WalkFamilies.unit_inverse_walks_T3`(iv), as in
`WalkFamilies.unit_lattice_v_T'`. The walk sequence has upstream's `WalkSetting`
(`IsWalkStep.exists_walkSetting`), and `USEBody` gives the mapping property `PresLie` required
by `IsSecondEntryWalks.of_isWalkFamily`. The pair property for the same terms and every
choice of bounds is upstream's `WalkFamilies.seProper_stFU`.

One point remains: upstream proves only the version in which the rate `δ_I = 2^{-24}min{δ_D, θ_U}`
depends on `β`, whereas the Core chooses the rate from `L` and `G` (`lem:unit-second-entry`), and
this statement keeps the order of the Core.  For users who fix `β` before the rate, the version of
upstream is `WalkFamilies.ActStep.exists_isSecondEntryWalks` of `Core/StepWalksActStep.lean`, with
`WalkFamilies.exists_actStep`.  Upstream's
`WalkFamilies.UnitInverseWalksStatementT3` asks for `10 L^{m_M} < L^{m_T}` of the sequence of the
step, which `IsWalkStep` does not give.  The same sequence with the block size `L^{m_M - 2}` has it
(`IsWalkStep.ten_mul_pow_sub_two_lt`), and its family gives one for the sequence of the step
(`IsSecondEntryWalks.exists_of_reblock`).  Upstream gives the family only for coordinate settings of
radius `rM ≤ rMax`, with `rMax` depending on `L`, whereas this statement takes every `rM > 0`;
`Γ_S` does not depend on the setting, so that `IsSecondEntryWalks.changeRadius`, with the settings
of `exists_isStepCoord`, gives the family for every radius. -/
theorem exists_walkNumbers_isSecondEntryWalks :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, 0 < β → β < 1 →
      ∃ (d₀ : WalkNumbers) (ϱ : ℝ) (mw₀ Rw : ℕ), d₀.IsOrdered ∧
      ∀ mw, mw₀ ≤ mw → ∃ CI γU : ℝ, 0 ≤ CI ∧ 0 < γU ∧
      ∀ γ, 0 < γ → γ ≤ γU → ∀ S n, IsWalkStep L mw ϱ Rw S n →
      ∀ hmw hC hM hR (hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR
        Set.univ), ∀ Sb ⊆ bStarO S n, ∃ F : DataFamily hD (200 * S.L) N,
        IsSecondEntryWalks hG Sb (d₀.qGamX G hM hR n γ β) d₀.aw rM (CI * γ) δ F := by
  -- At the constants and radius of the step, use (ii) of `USEBody` with these same terms.
  have _ := @WalkFamilies.seProper_stFU
  have _ := @WalkFamilies.unit_second_entry_T''
  have _ := @WalkFamilies.unit_inverse_walks_T3
  have _ := @WalkFamilies.unit_lattice_v_T'
  have _ := @IsWalkStep.exists_walkSetting
  have _ := @IsSecondEntryWalks.of_isWalkFamily
  have _ := @IsSecondEntryWalks.changeRadius
  have _ := @IsWalkStep.ten_mul_pow_sub_two_lt
  have _ := @IsSecondEntryWalks.exists_of_reblock
  sorry

/-- **`lem:unit-second-entry`(ii)**: there is a rate `δ > 0`, which depends on `L`, `G` and `rM`
only, and for every `β ∈ (0, 1)` there are thresholds of the numbers, which depend on `L`, `G`, `rM`
and `β` only, and for every block size `M_w = L^{m_w}` of the walks beyond the threshold there are
constants `C_I ≥ 0`, `γ_U > 0` such that for every rate `δ_I ≤ δ` (the Core's
`δ_I = 2^{-24}min{δ_D, θ_U}` is one; a family with a rate is one with every smaller rate), every
`γ ≤ γ_U`, all numbers beyond the thresholds, every step as in the Core and every `S ⊆ 𝖻^*(𝒪)`
there is a family with `IsSecondEntryWalks` with the constants `(C_I γ, 0, δ_I)` and the local
domains `𝔔_{ΓX}`.  The constants come after `m_w` because the Core fixes `M_w`
(`def:parameter-operators`(i)): they depend on `L`, `G` and `β` at that `M_w`.  Proved
from `exists_walkNumbers_isSecondEntryWalks`: the numbers below its numbers have smaller local
domains (`WalkNumbers.IsSmall.qGamX_subset_of_isSmall`). -/
theorem exists_isSecondEntryWalks :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, 0 < β → β < 1 →
      ∃ (c a ϱ : ℝ) (mw₀ Rw : ℕ), 0 < c ∧ 0 < a ∧
      ∀ mw, mw₀ ≤ mw → ∃ CI γU : ℝ, 0 ≤ CI ∧ 0 < γU ∧
      ∀ δI, 0 < δI → δI ≤ δ → ∀ γ, 0 < γ → γ ≤ γU →
      ∀ d : WalkNumbers, d.IsSmall c a → ∀ S n, IsWalkStep L mw ϱ Rw S n →
      ∀ hmw hC hM hR (hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR
        Set.univ), ∀ Sb ⊆ bStarO S n, ∃ F : DataFamily hD (200 * S.L) N,
        IsSecondEntryWalks hG Sb (d.qGamX G hM hR n γ β) d.aw rM (CI * γ) δI F := by
  obtain ⟨δ, hδ, H⟩ := exists_walkNumbers_isSecondEntryWalks hG hL hrM (N := N)
  refine ⟨δ, hδ, fun β hβ hβ₁ ↦ ?_⟩
  obtain ⟨d₀, ϱ, mw₀, Rw, hd₀, H⟩ := H β hβ hβ₁
  refine ⟨d₀.cGam', d₀.aw, ϱ, mw₀, Rw, hd₀.cGam'_pos, hd₀.aw_pos, fun mw hmw ↦ ?_⟩
  obtain ⟨CI, γU, hCI, hγU, H⟩ := H mw hmw
  refine ⟨CI, γU, hCI, hγU, fun δI _ hδI γ hγ hγU' d hd S n hs hmw' hC hM hR hD Sb hSb ↦ ?_⟩
  obtain ⟨F, hF⟩ := H γ hγ hγU' S n hs hmw' hC hM hR hD Sb hSb
  exact ⟨F, hF.mono hG (hd₀.qGamX_subset_of_isSmall G hd le_rfl n β) hd.aw_le hδI⟩

/-- **`lem:unit-second-entry`(iii), `thm:unit-lattice`(v), at numbers chosen with the
constants**: there is a number `γ₀ ≥ 1` such that for every `γ_r ≥ γ₀` there are a constant
`2C^U_{inv} ≥ 0` and a rate `δ > 0`, and for every `β ∈ (0, 1)` small numbers `d₀` and thresholds of
the step, which depend on `L`, `G`, `rM`, `γ_r` and `β` only, and for every block size
`M_w = L^{m_w}` of the walks beyond the threshold a number `γ_U > 0`, such that for every `γ ≤ γ_U`,
every step as in the Core and every `S ⊆ 𝖻^*(𝒪)` there is a family with `IsResolventWalks` on
`[0, γ_r]` with the constants `(2C^U_{inv}, 0, δ)` and the local domains `𝔔_{ΓX}` of the numbers
`d₀`.  The number `γ_U` comes after `m_w` because the Core fixes `M_w`
(`def:parameter-operators`(i)): it depends on `L`, `G` and `β` at that `M_w`.
`exists_isResolventWalks` follows by moving the family to smaller
numbers and a smaller rate (`IsResolventWalks.mono`).

Upstream's `WalkFamilies.unit_second_entry_T''`(iii) uses the family `uipKR` of
`WalkFamilies.unit_inverse_walks_T3`(iv), as in `WalkFamilies.unit_lattice_v_T'`(b).
The zero-current inverse has `PresLie` by (iv), which `USEBody` passes to the resolvent.
`isPairFunction_useAtResolvent` proves the pair property of the resulting family at every
parameter, using `isPairFunction_uipKR` and the difference family.

The terms are compressed by `1_S` on both sides, as `IsResolventWalks.of_isWalkFamily` requires, by
`isCompressedBy_uipKR` and `WalkTermFamily.IsCompressedBy.resolvent`.

One point remains: upstream proves only the version in which the constant and the rate depend on
`β`, whereas the Core chooses them from `L` and `G`, and this statement keeps the order of the Core.
For users who fix `β` before the rate, the version of upstream is
`WalkFamilies.ActStep.exists_isResolventWalks` of `Core/StepWalksActStep.lean`, with
`WalkFamilies.exists_actStep`.  The condition `10 L^{m_M} < L^{m_T}` of upstream is met as in
`exists_walkNumbers_isSecondEntryWalks`, by `IsShiftedResolventWalksOn.exists_of_reblock`.  Upstream
gives the interval `[0, γ_r]` only for the `γ_r` of `eq:unit-inverse-constants` and coordinate
settings only for `rM ≤ rMax` (`WalkFamilies.UnitInverseWalksStatementT3`), whereas this statement
takes every `γ_r ≥ γ₀` and every `rM > 0`: a larger constant `C_U` gives a larger `γ_r`
(`exists_le_uiwGr`), and `IsShiftedResolventWalksOn.changeRadius` gives every radius. -/
theorem exists_walkNumbers_isResolventWalks :
    ∃ γ₀ : ℝ, 1 ≤ γ₀ ∧ ∀ γr, γ₀ ≤ γr → ∃ Cinv δ : ℝ, 0 ≤ Cinv ∧ 0 < δ ∧
      ∀ β : ℝ, 0 < β → β < 1 → ∃ (d₀ : WalkNumbers) (ϱ : ℝ) (mw₀ Rw : ℕ), d₀.IsOrdered ∧
      ∀ mw, mw₀ ≤ mw → ∃ γU : ℝ, 0 < γU ∧
      ∀ γ, 0 < γ → γ ≤ γU → ∀ S n, IsWalkStep L mw ϱ Rw S n →
      ∀ hmw hC hM hR (hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR
        Set.univ), ∀ Sb ⊆ bStarO S n, ∃ F : DataParamFamily hD (200 * S.L) N,
        IsResolventWalks hG Sb (d₀.qGamX G hM hR n γ β) d₀.aw rM γr Cinv δ F := by
  -- Use (iii) of `USEBody` with the restriction from the zero-current domains.
  have _ := @isPairFunction_useAtResolvent
  have _ := @WalkNumbers.qGamX_subset_qGam'
  have _ := @WalkFamilies.unit_second_entry_T''
  have _ := @WalkFamilies.unit_inverse_walks_T3
  have _ := @WalkFamilies.unit_lattice_v_T'
  have _ := @IsWalkStep.exists_walkSetting
  have _ := @IsResolventWalks.of_isWalkFamily
  have _ := @isCompressedBy_uipKR
  -- (at the universe `0` of the data: a bare reference would leave its universe undetermined)
  have _ := @WalkTermFamily.IsCompressedBy.resolvent.{0}
  have _ := @exists_le_uiwGr
  have _ := @IsShiftedResolventWalksOn.changeRadius
  have _ := @IsShiftedResolventWalksOn.exists_of_reblock
  sorry

/-- **`lem:unit-inverse-walks`(iv), `lem:unit-second-entry`(iii), `thm:unit-lattice`(v)**: for all
constants `C_U ≥ 0`, `δ_U > 0` of a family of `Γ_S(𝐔, 0)` there is a number `γ₀ ≥ 1`
(`eq:unit-inverse-constants`) such that for every `γ_r ≥ γ₀` there are a constant `2C^U_{inv}` and
a rate `δ ≤ δ_U/4`, and for every `β` thresholds of the numbers, and for every block size
`M_w = L^{m_w}` of the walks beyond its threshold and every `C_I` a number `γ_U` and thresholds of
the step, such that for every `δ_I ≤ δ`, every `γ ≤ γ_U`, all numbers beyond the
thresholds, every step as in the Core and every `S ⊆ 𝖻^*(𝒪)`, from a family with
`IsUnitFormWalks` (constants `(C_U, 0, δ_U)`) and a family with `IsSecondEntryWalks` (constants
`(C_I γ, 0, δ_I)`) there is a family with `IsResolventWalks` on `[0, γ_r]` with the constants
`(2C^U_{inv}, 0, δ_I)`.  The number `γ_U` is uniform in `δ_I ≤ δ` because the conclusion does not
depend on the input families: the Core's own family at its rate `δ_I` serves every smaller rate,
whereas the Core's proof run with the given second family would need `γ ≤ γ_U(δ_I)`.  It comes after
`m_w` because the Core fixes `M_w` (`def:parameter-operators`(i)): `C_I` and `γ_U` depend on `L`,
`G` and `β` at that `M_w`.  Proved from
`exists_walkNumbers_isResolventWalks`, by moving its family to the smaller numbers and rate. -/
theorem exists_isResolventWalks :
    ∀ CU δU : ℝ, 0 ≤ CU → 0 < δU → ∃ γ₀ : ℝ, 1 ≤ γ₀ ∧ ∀ γr, γ₀ ≤ γr →
      ∃ Cinv δ : ℝ, 0 ≤ Cinv ∧ 0 < δ ∧ δ ≤ δU / 4 ∧
      ∀ β : ℝ, 0 < β → β < 1 → ∃ (c a : ℝ) (mw₀ : ℕ), 0 < c ∧ 0 < a ∧
      ∀ mw, mw₀ ≤ mw → ∀ CI, 0 ≤ CI → ∃ (γU ϱ : ℝ) (Rw : ℕ), 0 < γU ∧
      ∀ δI, 0 < δI → δI ≤ δ → ∀ γ, 0 < γ → γ ≤ γU →
      ∀ d : WalkNumbers, d.IsSmall c a → ∀ S n, IsWalkStep L mw ϱ Rw S n →
      ∀ hmw hC hM hR (hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR
        Set.univ), ∀ Sb ⊆ bStarO S n, ∀ F₀ F₁ : DataFamily hD (200 * S.L) N,
        IsUnitFormWalks hG Sb (50 * S.L) (d.qGam G hM hR) d.aw rM CU δU F₀ →
        IsSecondEntryWalks hG Sb (d.qGamX G hM hR n γ β) d.aw rM (CI * γ) δI F₁ →
        ∃ F : DataParamFamily hD (200 * S.L) N,
          IsResolventWalks hG Sb (d.qGamX G hM hR n γ β) d.aw rM γr Cinv δI F := by
  intro CU δU _ hδU
  obtain ⟨γ₀, hγ₀, H⟩ := exists_walkNumbers_isResolventWalks hG hL hrM (N := N)
  refine ⟨γ₀, hγ₀, fun γr hγr ↦ ?_⟩
  obtain ⟨Cinv, δ, hCinv, hδ, H⟩ := H γr hγr
  refine ⟨Cinv, min δ (δU / 4), hCinv, lt_min hδ (by positivity), min_le_right _ _,
    fun β hβ hβ₁ ↦ ?_⟩
  obtain ⟨d₀, ϱ, mw₀, Rw, hd₀, H⟩ := H β hβ hβ₁
  refine ⟨d₀.cGam', d₀.aw, mw₀, hd₀.cGam'_pos, hd₀.aw_pos, fun mw hmw _ _ ↦ ?_⟩
  obtain ⟨γU, hγU, H⟩ := H mw hmw
  refine ⟨γU, ϱ, Rw, hγU,
    fun δI _ hδI γ hγ hγU' d hd S n hs hmw' hC hM hR hD Sb hSb _ _ _ _ ↦ ?_⟩
  obtain ⟨F, hF⟩ := H γ hγ hγU' S n hs hmw' hC hM hR hD Sb hSb
  exact ⟨F, hF.mono hG (hd₀.qGamX_subset_of_isSmall G hd le_rfl n β) hd.aw_le le_rfl
    (hδI.trans (min_le_left _ _))⟩

omit [CompactSpace G.carrier] [ConnectedSpace G.carrier] hrM in
/-- **The family of the resolvents less `x^{-1}` for large `x`** (Core, the proof of
`lem:logarithm-walks`, "Large `x`"): for all constants `C_U ≥ 0`, `δ_U > 0` of a family of
`Γ_S(𝐔, 0)` there is a number `γ₀ ≥ 1` such that for every `γ_r ≥ γ₀`, every rate `δ_I ≤ δ_U/4`
and every `β` there are thresholds of the numbers, and for every `C_I` a constant `C ≥ 0` (the
Core's `C'_{log} = 2C_U + 2(1 + 2C_U)c₁(¼, ¼δ_I)N''θ_J` at `γ = γ_U`, which bounds it for
`γ ≤ γ_U`, as `θ_J` is proportional to `γ`), a number `γ_U` and thresholds of the step, such that
for every `γ ≤ γ_U`, all numbers beyond the thresholds, every step as in the Core and every
`S ⊆ 𝖻^*(𝒪)`, from families with `IsUnitFormWalks` and `IsSecondEntryWalks` there is a family of
the resolvents less `x^{-1}`, `(x + Γ_S(𝐔, 𝐉))^{-1} - x^{-1}1_S`, on `[γ_r, ∞)` with the constants
`(C x^{-2}, 0, δ_I/8)` (`IsShiftedResolventWalksOn` with the shift `x^{-1}`).  The Core builds
it as the union of the family `𝒜(x)` of `x^{-1}((I + x^{-1}Γ^0)^{-1} - I)` and the family `ℬ(x)`
of the products of `(x + Γ^0)^{-1}` and `(I + Γ^J(x + Γ^0)^{-1})^{-1} - I`
(`lem:walk-expansion-product`), the construction of `exists_isResolventWalksOn_Ici` without the
family of the identity `x^{-1}h̄²_□`; its index set does not depend on `x`, and its terms are
products of powers of `x^{-1}` and of terms which do not depend on `x`. -/
theorem exists_isShiftedResolventWalksOn_inv_Ici :
    ∀ CU δU : ℝ, 0 ≤ CU → 0 < δU → ∃ γ₀ : ℝ, 1 ≤ γ₀ ∧
      ∀ γr, γ₀ ≤ γr → ∀ δI, 0 < δI → δI ≤ δU / 4 →
      ∀ β : ℝ, 0 < β → β < 1 → ∃ (c a : ℝ) (mw₀ : ℕ), 0 < c ∧ 0 < a ∧
      ∀ CI, 0 ≤ CI → ∃ (C γU ϱ : ℝ) (Rw : ℕ), 0 ≤ C ∧ 0 < γU ∧
      ∀ γ, 0 < γ → γ ≤ γU →
      ∀ d : WalkNumbers, d.IsSmall c a → ∀ mw, mw₀ ≤ mw → ∀ S n, IsWalkStep L mw ϱ Rw S n →
      ∀ hmw hC hM hR (hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR
        Set.univ), ∀ Sb ⊆ bStarO S n, ∀ F₀ F₁ : DataFamily hD (200 * S.L) N,
        IsUnitFormWalks hG Sb (50 * S.L) (d.qGam G hM hR) d.aw rM CU δU F₀ →
        IsSecondEntryWalks hG Sb (d.qGamX G hM hR n γ β) d.aw rM (CI * γ) δI F₁ →
        ∃ F : DataParamFamily hD (200 * S.L) N,
          IsShiftedResolventWalksOn hG Sb (d.qGamX G hM hR n γ β) d.aw rM (Ici γr)
            (fun x ↦ (x : ℂ)⁻¹) (fun x ↦ C * (x ^ 2)⁻¹) (δI / 8) F := by
  intro CU δU hCU hδU
  have hL1 : 1 ≤ L := by omega
  set N'' := countN2 L (200 * L)
  have hN : 0 ≤ N'' := by unfold N'' countN2; positivity
  refine ⟨max 1 (2 * summationC1 L (1 / 2) (δU / 2) * N'' * CU), le_max_left _ _,
    fun γr hγr δI hδI hδIU β _ _ ↦ ⟨1, 1, 0, one_pos, one_pos, fun CI hCI ↦ ?_⟩⟩
  set K := summationC1 L (1 / 2) (δI / 4) * N'' * summationC1 L (1 / 4) δI * N'' * CI *
    (1 + 2 * CU)
  have hK : 0 ≤ K := by
    have := summationC1_nonneg L (1 / 2) (δI / 4)
    have := summationC1_nonneg L (1 / 4) δI
    positivity
  set γU := 1 / (2 * (K + 1))
  set θ := summationC1 L (1 / 4) δI * N'' * (CI * γU) * (1 + 2 * CU)
  have hθ0 : 0 ≤ θ := by have := summationC1_nonneg L (1 / 4) δI; positivity
  refine ⟨2 * CU + 2 * (1 + 2 * CU) * summationC1 L (1 / 4) (δI / 4) * N'' * θ, γU,
    summationR1 L (1 / 4) (δI / 4), 0,
    by have := summationC1_nonneg L (1 / 4) (δI / 4); positivity, by positivity,
    fun γ hγ hγU d _ mw _ S n hs hmw hC hM hR hD Sb _ F₀ F₁ hF₀ hF₁ ↦ ?_⟩
  -- the numbers of the step are those at the size `L`
  have hLT : (retainedBaseReblock (oldSeq S n) mw hmw hC).L = L := hs.L_eq
  have hc1 : ∀ α δ, ((retainedBaseReblock (oldSeq S n) mw hmw hC).toContSeq).c1 α δ =
      summationC1 L α δ := fun α δ ↦ by
    rw [← summationC1_eq_c1]
    exact congrArg (summationC1 · α δ) hLT
  have hN'' : countN2 (retainedBaseReblock (oldSeq S n) mw hmw hC).L (200 * S.L) = N'' := by
    rw [hLT, hs.L_eq]
  have hsep : 27 * ((20 + 2 * (200 * S.L)) * (retainedBaseReblock (oldSeq S n) mw hmw hC).L) ≤
      (retainedBaseReblock (oldSeq S n) mw hmw hC).R := by
    have := hs.walkBlock_le_walkR hmw hC
    rwa [← hs.L_eq] at this
  have hr1 : ((retainedBaseReblock (oldSeq S n) mw hmw hC).toContSeq).r1 (1 / 4) (δI / 4) ≤
      (((retainedBaseReblock (oldSeq S n) mw hmw hC).R *
        (retainedBaseReblock (oldSeq S n) mw hmw hC).L ^
          (retainedBaseReblock (oldSeq S n) mw hmw hC).mM : ℕ) : ℝ) := by
    rw [← summationR1_eq_r1]
    exact (congrArg (summationR1 · (1 / 4) (δI / 4)) hLT).trans_le (hs.le_walkRM hmw hC)
  have hF := isShiftedResolventWalksOn_shiftedNeumannFamily hG hsep
    (hF₀.isDataFamilyOn_qGamX hG) (hF₀.isPairFunction hG)
    (fun Φ hΦ σ hσ ↦ hF₀.isExpansion_qGamX hG hΦ hσ)
    hF₁.toIsDataFamilyOn hF₁.isPairFunction hF₁.isExpansion hδI hδIU
    (le_trans (le_max_left _ _) hγr) hr1 (θ := θ) (by
      rw [hc1, hN'']
      exact (le_max_right _ _).trans hγr) (by
      rw [hc1, hN'']
      have := summationC1_nonneg L (1 / 4) δI
      change _ ≤ summationC1 L (1 / 4) δI * N'' * (CI * γU) * (1 + 2 * CU)
      gcongr) (by
      rw [hc1, hN'']
      calc summationC1 L (1 / 2) (δI / 4) * N'' * θ = K * γU := by ring
        _ ≤ 1 / 2 := by
          rw [show K * γU = K / (2 * (K + 1)) by ring, div_le_iff₀ (by positivity)]
          linarith)
  rw [hc1, hN''] at hF
  exact ⟨_, hF⟩

omit [CompactSpace G.carrier] [ConnectedSpace G.carrier] hrM in
/-- **The family of the resolvents for large `x`** (Core, the proof of `lem:square-root-walks`,
"Large `x`"): for all constants `C_U ≥ 0`, `δ_U > 0` of a family of `Γ_S(𝐔, 0)` there is a number
`γ₀ ≥ 1` such that for every `γ_r ≥ γ₀`, every rate `δ_I ≤ δ_U/4` and every `β` there are
thresholds of the numbers, and for every `C_I` a constant `C ≥ 0` (the Core's
`(1 + 2C_U)(1 + 2c₁(¼, ¼δ_I)N''θ_J) = C'_{log} + 1` at `γ = γ_U`, which bounds it for `γ ≤ γ_U`,
as `θ_J` is proportional to `γ`), a number `γ_U` and thresholds of the step, such that for
every `γ ≤ γ_U`, all numbers beyond the thresholds, every step as in the Core and every
`S ⊆ 𝖻^*(𝒪)`, from families with `IsUnitFormWalks` and `IsSecondEntryWalks` there is a family of
the resolvents `(x + Γ_S(𝐔, 𝐉))^{-1}` on `[γ_r, ∞)` with the constants `(C x^{-1}, 0, δ_I/8)`
(`IsResolventWalksOn`).  The Core builds it from the Neumann series of `(I + x^{-1}Γ^0)^{-1}` and
of `(I + Γ^J(x + Γ^0)^{-1})^{-1}` (`lem:walk-expansion-product`), with the family of the identity
`h̄²_□`; its index set does not depend on `x`, and its terms are products of powers of `x^{-1}`
and of terms which do not depend on `x`.  It is the union of the family of the resolvents less
`x^{-1}1_S` (`exists_isShiftedResolventWalksOn_inv_Ici`) and the family `x^{-1}h̄²_□` of
`x^{-1}1_S` (`IsShiftedResolventWalksOn.unshift`), with
`C'_{log}x^{-2} + x^{-1} ≤ (C'_{log} + 1)x^{-1}` for `x ≥ 1`. -/
theorem exists_isResolventWalksOn_Ici :
    ∀ CU δU : ℝ, 0 ≤ CU → 0 < δU → ∃ γ₀ : ℝ, 1 ≤ γ₀ ∧
      ∀ γr, γ₀ ≤ γr → ∀ δI, 0 < δI → δI ≤ δU / 4 →
      ∀ β : ℝ, 0 < β → β < 1 → ∃ (c a : ℝ) (mw₀ : ℕ), 0 < c ∧ 0 < a ∧
      ∀ CI, 0 ≤ CI → ∃ (C γU ϱ : ℝ) (Rw : ℕ), 0 ≤ C ∧ 0 < γU ∧
      ∀ γ, 0 < γ → γ ≤ γU →
      ∀ d : WalkNumbers, d.IsSmall c a → ∀ mw, mw₀ ≤ mw → ∀ S n, IsWalkStep L mw ϱ Rw S n →
      ∀ hmw hC hM hR (hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR
        Set.univ), ∀ Sb ⊆ bStarO S n, ∀ F₀ F₁ : DataFamily hD (200 * S.L) N,
        IsUnitFormWalks hG Sb (50 * S.L) (d.qGam G hM hR) d.aw rM CU δU F₀ →
        IsSecondEntryWalks hG Sb (d.qGamX G hM hR n γ β) d.aw rM (CI * γ) δI F₁ →
        ∃ F : DataParamFamily hD (200 * S.L) N,
          IsResolventWalksOn hG Sb (d.qGamX G hM hR n γ β) d.aw rM (Ici γr)
            (fun x ↦ C * x⁻¹) (δI / 8) F := by
  intro CU δU hCU hδU
  obtain ⟨γ₀, hγ₀, H⟩ := exists_isShiftedResolventWalksOn_inv_Ici hG hL (N := N) CU δU hCU hδU
  refine ⟨γ₀, hγ₀, fun γr hγr δI hδI hδIU β hβ hβ₁ ↦ ?_⟩
  obtain ⟨c, a, mw₀, hc, ha, H⟩ := H γr hγr δI hδI hδIU β hβ hβ₁
  refine ⟨c, a, mw₀, hc, ha, fun CI hCI ↦ ?_⟩
  obtain ⟨C, γU, ϱ, Rw, hC, hγU, H⟩ := H CI hCI
  refine ⟨C + 1, γU, ϱ, Rw, by positivity, hγU, fun γ hγ hγU' d hd mw hmw S n hs hmw' hC' hM hR hD
    Sb hSb F₀ F₁ hF₀ hF₁ ↦ ?_⟩
  obtain ⟨F, hF⟩ := H γ hγ hγU' d hd mw hmw S n hs hmw' hC' hM hR hD Sb hSb F₀ F₁ hF₀ hF₁
  have hpos : ∀ x ∈ Ici γr, 0 < x := fun x hx ↦ by
    have : γr ≤ x := hx
    linarith
  have hcont : ContinuousOn (fun x : ℝ ↦ (x : ℂ)⁻¹) (Ici γr) :=
    (Complex.continuous_ofReal.continuousOn).inv₀ fun x hx ↦
      Complex.ofReal_ne_zero.2 (hpos x hx).ne'
  refine ⟨_, (hF.unshift hG hcont (by positivity)).mono_const hG fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := hγ₀.trans (hγr.trans hx)
  have hx0 := hpos x hx
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hx0.le, add_mul, one_mul]
  gcongr
  nlinarith


omit [CompactSpace G.carrier] [ConnectedSpace G.carrier] hrM in
/-- **`lem:square-root-walks`**: for all constants `C_U ≥ 0`, `δ_U > 0` of a family of
`Γ_S(𝐔, 0)` there is a number `γ₀ ≥ 1` such that for every `γ_r ≥ γ₀`, every `2C^U_{inv} ≥ 0`,
every rate `δ_I ≤ δ_U/4` and every `β` there are thresholds of the numbers, and for every `C_I` a
constant `C_{1/2}`, a number `γ_U` and thresholds of the step, such that for every `γ ≤ γ_U`, all
numbers beyond the thresholds, every step as in the Core and every `S ⊆ 𝖻^*(𝒪)`, from families
with `IsUnitFormWalks`, `IsSecondEntryWalks` and `IsResolventWalks` there is a family with
`IsInvSqrtWalks` with the constants `(C_{1/2}, 0, δ_I/8)`.

The proof is the Core's: the family is the union of the integrals of the family of
`(x + Γ_S(𝐔, 𝐉))^{-1}` on `(0, γ_r]` (`IsResolventWalks`) and of the family for large `x` on
`(γ_r, ∞)` (`exists_isResolventWalksOn_Ici`), against the weight `π^{-1}x^{-1/2}`
(`IsResolventWalks.exists_union_integral_qGamX`), and the integral of the inverses is
`Γ_S(𝐔, 𝐉)^{-1/2}` (`ContinuousLinearMap.IsSymmPosDefOn.isInvSqrtOn_integral`).  The constant
`C_{1/2}` is the integral
`π^{-1}∫_0^{γ_r} x^{-1/2} 2C^U_{inv} dx + π^{-1}∫_{γ_r}^∞ x^{-1/2} C x^{-1} dx`, which is the
Core's `C_{1/2}`: the first term is `(4/π)γ_r^{1/2}C^U_{inv}` for the constant `2C^U_{inv}` of the
resolvents, the second `(2/π)γ_r^{-1/2}C`. -/
theorem exists_isInvSqrtWalks :
    ∀ CU δU : ℝ, 0 ≤ CU → 0 < δU → ∃ γ₀ : ℝ, 1 ≤ γ₀ ∧
      ∀ γr, γ₀ ≤ γr → ∀ Cinv, 0 ≤ Cinv → ∀ δI, 0 < δI → δI ≤ δU / 4 →
      ∀ β : ℝ, 0 < β → β < 1 → ∃ (c a : ℝ) (mw₀ : ℕ), 0 < c ∧ 0 < a ∧
      ∀ CI, 0 ≤ CI → ∃ (Csqrt γU ϱ : ℝ) (Rw : ℕ), 0 ≤ Csqrt ∧ 0 < γU ∧
      ∀ γ, 0 < γ → γ ≤ γU →
      ∀ d : WalkNumbers, d.IsSmall c a → ∀ mw, mw₀ ≤ mw → ∀ S n, IsWalkStep L mw ϱ Rw S n →
      ∀ hmw hC hM hR (hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR
        Set.univ), ∀ Sb ⊆ bStarO S n, ∀ (F₀ F₁ : DataFamily hD (200 * S.L) N)
        (F₂ : DataParamFamily hD (200 * S.L) N),
        IsUnitFormWalks hG Sb (50 * S.L) (d.qGam G hM hR) d.aw rM CU δU F₀ →
        IsSecondEntryWalks hG Sb (d.qGamX G hM hR n γ β) d.aw rM (CI * γ) δI F₁ →
        IsResolventWalks hG Sb (d.qGamX G hM hR n γ β) d.aw rM γr Cinv δI F₂ →
        ∃ F : DataFamily hD (200 * S.L) N,
          IsInvSqrtWalks hG Sb (d.qGamX G hM hR n γ β) d.aw rM Csqrt (δI / 8) F := by
  intro CU δU hCU hδU
  obtain ⟨γ₀, hγ₀, H⟩ := exists_isResolventWalksOn_Ici hG hL (N := N) CU δU hCU hδU
  refine ⟨γ₀, hγ₀, fun γr hγr Cinv hCinv δI hδI hδIU β hβ hβ₁ ↦ ?_⟩
  obtain ⟨c, a, mw₀, hc, ha, H⟩ := H γr hγr δI hδI hδIU β hβ hβ₁
  refine ⟨min c (1 / 256), a, mw₀, lt_min hc (by norm_num), ha, fun CI hCI ↦ ?_⟩
  obtain ⟨C, γU, ϱ, Rw, hC0, hγU, H⟩ := H CI hCI
  have hγr₀ : 0 < γr := zero_lt_one.trans_le (hγ₀.trans hγr)
  -- the weight `π⁻¹x^{-1/2}` and its integrals against the constants
  set w : ℝ → ℂ := fun x ↦ ((π⁻¹ * x ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) with hw_def
  have hw : ∀ s ⊆ Ioi (0 : ℝ), ContinuousOn w s := fun s hs ↦
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul
      (continuousOn_id.rpow_const fun x hx ↦ Or.inl (hs hx).ne'))
  have hBs : IntegrableOn (fun x ↦ ‖w x‖ * Cinv) (Ioc 0 γr) :=
    (((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := γr)
      (by norm_num : (-1 : ℝ) < -(1 / 2))).1.const_mul π⁻¹).ofReal (𝕜 := ℂ)).norm.mul_const Cinv
  have hBl : IntegrableOn (fun x ↦ ‖w x‖ * (C * x⁻¹)) (Ioi γr) := by
    refine IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt
      (by norm_num : -(3 / 2) < (-1 : ℝ)) hγr₀).const_mul (π⁻¹ * C)) (fun x hx ↦ ?_)
      measurableSet_Ioi
    have hx₀ : 0 < x := hγr₀.trans hx
    rw [hw_def, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ π⁻¹ * x ^ (-(1 / 2) : ℝ)),
      show -(3 / 2 : ℝ) = -(1 / 2) - 1 by norm_num, Real.rpow_sub_one hx₀.ne', div_eq_mul_inv]
    ring
  refine ⟨(∫ x in Ioc 0 γr, ‖w x‖ * Cinv) + ∫ x in Ioi γr, ‖w x‖ * (C * x⁻¹), γU, ϱ, Rw,
    add_nonneg (setIntegral_nonneg measurableSet_Ioc fun x _ ↦ by positivity)
      (setIntegral_nonneg measurableSet_Ioi fun x hx ↦
        mul_nonneg (norm_nonneg _) (mul_nonneg hC0 (inv_nonneg.2 (hγr₀.trans hx).le))), hγU,
    fun γ hγ hγU' d hd mw hmw S n hs hmw' hC hM hR hD Sb hSb F₀ F₁ F₂ h₀ h₁ h₂ ↦ ?_⟩
  obtain ⟨F₃, h₃⟩ := H γ hγ hγU' d (hd.mono (min_le_left _ _) le_rfl) mw hmw S n hs hmw' hC hM hR
    hD Sb hSb F₀ F₁ h₀ h₁
  obtain ⟨F, hF, hpair, hexp⟩ := h₂.exists_union_integral_qGamX hG hd (min_le_right _ _) hs h₃
    hγr₀.le hδI.le (hw _ subset_rfl) hBs hBl
  refine ⟨F,
    { toIsDataFamilyOn := hF
      isPairFunction := hpair
      isExpansion := fun Φ hΦ σ hσ hA ↦ ?_ }⟩
  obtain ⟨X, hXinv, hint₂, hint₃, hexpX⟩ := hexp Φ hΦ σ hσ
  refine ⟨_, ?_, hexpX⟩
  -- `Γ^{-1/2} = π⁻¹∫_0^∞ x^{-1/2}(x + Γ)^{-1} dx`, split at `γ_r`
  have hX₃ : EqOn (fun x ↦ w x • X x) (fun x ↦ w x • (X x - (0 : ℝ → ℂ) x • restrS S n Sb))
      (Ioi γr) := fun x _ ↦ by simp
  have hint₃' := hint₃.congr_fun hX₃.symm measurableSet_Ioi
  have hint : IntegrableOn (fun x ↦ w x • X x) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hγr₀.le]
    exact hint₂.union hint₃'
  have heq : (∫ x in Ioi 0, w x • X x) = (∫ x in Ioc 0 γr, w x • X x) +
      ∫ x in Ioi γr, w x • (X x - (0 : ℝ → ℂ) x • restrS S n Sb) := by
    rw [← Ioc_union_Ioi_eq_Ioi hγr₀.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi hint₂ hint₃', setIntegral_congr_fun measurableSet_Ioi hX₃]
  have key := hA.isInvSqrtOn_integral (isRealFormOn_lieData hG _)
    (fun μ hμ ↦ lieData_subset_lieCData hG _ hμ.1) hXinv hint
  exact (congrArg (ContinuousLinearMap.IsInvSqrtOn _ _ _ _) heq).mp key

omit [CompactSpace G.carrier] [ConnectedSpace G.carrier] hrM in
/-- **`lem:logarithm-walks`**: for all constants `C_U ≥ 0`, `δ_U > 0` of a family of `Γ_S(𝐔, 0)`
there is a number `γ₀ ≥ 1` such that for every `γ_r ≥ γ₀`, every `2C^U_{inv} ≥ 0`, every rate
`δ_I ≤ δ_U/4` and every `β` there are thresholds of the numbers, and for every `C_I` a constant
`C_{log}`, a number `γ_U` and thresholds of the step, such that for every `γ ≤ γ_U`, all numbers
beyond the thresholds, every step as in the Core and every `S ⊆ 𝖻^*(𝒪)`, from families with
`IsUnitFormWalks`, `IsSecondEntryWalks` and `IsResolventWalks` there is a family with
`IsLogWalks` with the constants `(C_{log}, 0, δ_I/8)`.

The proof is the Core's: the family is the union of the integrals of the family of
`(x + Γ_S(𝐔, 𝐉))^{-1}` on `(0, γ_r]` (`IsResolventWalks`) and of the family of
`(x + Γ_S(𝐔, 𝐉))^{-1} - x^{-1}1_S` on `(γ_r, ∞)` (`exists_isShiftedResolventWalksOn_inv_Ici`),
against the weight `-1` (`IsResolventWalks.exists_union_integral_qGamX`), and the integral is
`log(Γ_S(𝐔, 𝐉)/γ_r)` (`ContinuousLinearMap.IsSymmPosDefOn.isLogOn_integral`).
The constant `C_{log}` is the integral `∫_0^{γ_r} 2C^U_{inv} dx + ∫_{γ_r}^∞ C x^{-2} dx`, which is
the Core's `C_{log} = 2γ_r C^U_{inv} + γ_r^{-1}C'_{log}` for the constant `2C^U_{inv}` of the
resolvents and `C = C'_{log}`. -/
theorem exists_isLogWalks :
    ∀ CU δU : ℝ, 0 ≤ CU → 0 < δU → ∃ γ₀ : ℝ, 1 ≤ γ₀ ∧
      ∀ γr, γ₀ ≤ γr → ∀ Cinv, 0 ≤ Cinv → ∀ δI, 0 < δI → δI ≤ δU / 4 →
      ∀ β : ℝ, 0 < β → β < 1 → ∃ (c a : ℝ) (mw₀ : ℕ), 0 < c ∧ 0 < a ∧
      ∀ CI, 0 ≤ CI → ∃ (Clog γU ϱ : ℝ) (Rw : ℕ), 0 ≤ Clog ∧ 0 < γU ∧
      ∀ γ, 0 < γ → γ ≤ γU →
      ∀ d : WalkNumbers, d.IsSmall c a → ∀ mw, mw₀ ≤ mw → ∀ S n, IsWalkStep L mw ϱ Rw S n →
      ∀ hmw hC hM hR (hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR
        Set.univ), ∀ Sb ⊆ bStarO S n, ∀ (F₀ F₁ : DataFamily hD (200 * S.L) N)
        (F₂ : DataParamFamily hD (200 * S.L) N),
        IsUnitFormWalks hG Sb (50 * S.L) (d.qGam G hM hR) d.aw rM CU δU F₀ →
        IsSecondEntryWalks hG Sb (d.qGamX G hM hR n γ β) d.aw rM (CI * γ) δI F₁ →
        IsResolventWalks hG Sb (d.qGamX G hM hR n γ β) d.aw rM γr Cinv δI F₂ →
        ∃ F : DataFamily hD (200 * S.L) N,
          IsLogWalks hG Sb (d.qGamX G hM hR n γ β) d.aw rM γr Clog (δI / 8) F := by
  intro CU δU hCU hδU
  obtain ⟨γ₀, hγ₀, H⟩ := exists_isShiftedResolventWalksOn_inv_Ici hG hL (N := N) CU δU hCU hδU
  refine ⟨γ₀, hγ₀, fun γr hγr Cinv hCinv δI hδI hδIU β hβ hβ₁ ↦ ?_⟩
  obtain ⟨c, a, mw₀, hc, ha, H⟩ := H γr hγr δI hδI hδIU β hβ hβ₁
  refine ⟨min c (1 / 256), a, mw₀, lt_min hc (by norm_num), ha, fun CI hCI ↦ ?_⟩
  obtain ⟨C, γU, ϱ, Rw, hC0, hγU, H⟩ := H CI hCI
  have hγr₀ : 0 < γr := zero_lt_one.trans_le (hγ₀.trans hγr)
  -- the weight `-1` and its integrals against the constants
  set w : ℝ → ℂ := fun _ ↦ -1 with hw_def
  have hw (s : Set ℝ) : ContinuousOn w s := continuousOn_const
  have hBs : IntegrableOn (fun x ↦ ‖w x‖ * Cinv) (Ioc 0 γr) := by
    simp [hw_def]
  have hBl : IntegrableOn (fun x ↦ ‖w x‖ * (C * (x ^ 2)⁻¹)) (Ioi γr) := by
    refine IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt
      (by norm_num : (-2 : ℝ) < -1) hγr₀).const_mul C) (fun x hx ↦ ?_) measurableSet_Ioi
    rw [hw_def, norm_neg, norm_one, one_mul, Real.rpow_neg (hγr₀.trans hx).le, Real.rpow_two]
  refine ⟨(∫ x in Ioc 0 γr, ‖w x‖ * Cinv) + ∫ x in Ioi γr, ‖w x‖ * (C * (x ^ 2)⁻¹), γU, ϱ, Rw,
    add_nonneg (setIntegral_nonneg measurableSet_Ioc fun x _ ↦ by positivity)
      (setIntegral_nonneg measurableSet_Ioi fun x _ ↦ by positivity), hγU,
    fun γ hγ hγU' d hd mw hmw S n hs hmw' hC hM hR hD Sb hSb F₀ F₁ F₂ h₀ h₁ h₂ ↦ ?_⟩
  obtain ⟨F₃, h₃⟩ := H γ hγ hγU' d (hd.mono (min_le_left _ _) le_rfl) mw hmw S n hs hmw' hC hM hR
    hD Sb hSb F₀ F₁ h₀ h₁
  obtain ⟨F, hF, hpair, hexp⟩ := h₂.exists_union_integral_qGamX hG hd (min_le_right _ _) hs h₃
    hγr₀.le hδI.le (hw _) hBs hBl
  refine ⟨F,
    { toIsDataFamilyOn := hF
      isPairFunction := hpair
      isExpansion := fun Φ hΦ σ hσ hA ↦ ?_ }⟩
  obtain ⟨X, hXinv, hint₂, hint₃, hexpX⟩ := hexp Φ hΦ σ hσ
  refine ⟨_, ?_, hexpX⟩
  -- `log(Γ/γ_r) = -∫_0^{γ_r}(x + Γ)^{-1} dx - ∫_{γ_r}^∞((x + Γ)^{-1} - x^{-1}) dx`
  have hneg (f : ℝ → type_of% (X 0)) : (fun x ↦ w x • f x) = -f := by ext1 x; simp [hw_def]
  rw [hneg X] at hint₂
  rw [hneg (fun x ↦ X x - (x : ℂ)⁻¹ • restrS S n Sb)] at hint₃
  have heq : (∫ x in Ioc 0 γr, w x • X x) +
      ∫ x in Ioi γr, w x • (X x - (x : ℂ)⁻¹ • restrS S n Sb) =
      -(∫ x in Ioc 0 γr, X x) - ∫ x in Ioi γr, X x - (x : ℂ)⁻¹ • restrS S n Sb := by
    rw [hneg X, hneg (fun x ↦ X x - (x : ℂ)⁻¹ • restrS S n Sb), Pi.neg_def, Pi.neg_def,
      integral_neg, integral_neg, sub_eq_add_neg]
  have key := hA.isLogOn_integral (isRealFormOn_lieData hG _)
    (fun μ hμ ↦ lieData_subset_lieCData hG _ hμ.1) hXinv hγr₀ (integrable_neg_iff.1 hint₂)
    (integrable_neg_iff.1 hint₃)
  exact (congrArg (ContinuousLinearMap.IsLogOn _ _ _ _) heq).mpr key

/-- **The bound `‖Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)‖₂ ≤ ½` of `lem:unit-second-entry`(ii)** (Core, the
Schur test), in the norm `‖μ‖₂` of the data (`dataNorm₂`, formed with upstream's normalised
`hs2`; the bound does not depend on the scale of the norm), on the data with values in `𝔤^c`, on
which the Core bounds the operator: for every `β` there are thresholds of the numbers and of the
step, and for every block size `M_w = L^{m_w}` of the walks beyond its threshold a number `γ_U`
(after `m_w`, because the Core fixes `M_w`, `def:parameter-operators`(i): `γ_U` depends on `L`, `G`
and `β` at that `M_w`), such that for every `γ ≤ γ_U`, all numbers beyond the thresholds,
every step as in the Core, every `S ⊆ 𝖻^*(𝒪)`, every quadruple on `T^{(0)}` admissible for
`𝔔_{ΓX}` whose configuration is as in `thm:walks` and every coordinate setting of the step
there, `‖(Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)) μ‖₂ ≤ ½ ‖μ‖₂` for the data `μ` with values in `𝔤^c`.  Proved from
the family of `exists_isSecondEntryWalks`: by `IsDataFamilyOn.dataNorm₂_le` the operator has a norm
of at most `4√N N_𝒟 C_I γ c₁(½, 2δ)`, at most `½` for `γ` small. -/
theorem exists_dataNorm₂_gammaS_sub_le :
    ∀ β : ℝ, 0 < β → β < 1 → ∃ (c a ϱ : ℝ) (mw₀ Rw : ℕ), 0 < c ∧ 0 < a ∧
      ∀ mw, mw₀ ≤ mw → ∃ γU : ℝ, 0 < γU ∧ ∀ γ, 0 < γ → γ ≤ γU →
      ∀ d : WalkNumbers, d.IsSmall c a → ∀ S n, IsWalkStep L mw ϱ Rw S n →
      ∀ hmw hC hM hR (hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR
        Set.univ), ∀ Sb ⊆ bStarO S n,
        ∀ Φ, IsWalkQuad G hD (200 * S.L) (d.qGamX G hM hR n γ β) d.aw Φ →
        ∀ σ, IsStepCoord S n rM Φ.U σ → ∀ μ ∈ lieCData hG (oldSeq S n),
          dataNorm₂ ((GammaS hG S n Set.univ Φ.U Φ.J σ Sb - GammaS hG S n Set.univ Φ.U 0 σ Sb) μ) ≤
            1 / 2 * dataNorm₂ μ := by
  intro β hβ hβ₁
  obtain ⟨δ, hδ, H⟩ := exists_isSecondEntryWalks hG hL hrM (N := N)
  obtain ⟨c, a, ϱ, mw₀, Rw, hc, ha, H⟩ := H β hβ hβ₁
  refine ⟨c, a, max ϱ (summationR1 L (1 / 2) (2 * δ)), mw₀, Rw, hc, ha, fun mw hmw ↦ ?_⟩
  obtain ⟨CI, γU, hCI, hγU, H⟩ := H mw hmw
  set K := 4 * √N * countND (200 * L) * CI * summationC1 L (1 / 2) (2 * δ) with hK
  have hK0 : 0 ≤ K := by
    have := summationC1_nonneg L (1 / 2) (2 * δ)
    unfold K countND
    positivity
  refine ⟨min γU (1 / (2 * (K + 1))), lt_min hγU (by positivity),
    fun γ hγ hγ' d hd S n hs hmw' hC hM hR hD Sb hSb Φ hΦ σ hσ μ _ ↦ ?_⟩
  obtain ⟨F, hF⟩ := H δ hδ le_rfl γ hγ (hγ'.trans (min_le_left _ _)) d hd S n
    (hs.mono (le_max_left _ _) le_rfl) hmw' hC hM hR hD Sb hSb
  have hsep := hs.walkBlock_le_walkR hmw' hC
  have hr := (le_max_right _ _).trans (hs.le_walkRM hmw' hC)
  obtain rfl := hs.L_eq
  refine (hF.toIsDataFamilyOn.dataNorm₂_le (by positivity) hδ hsep hr hΦ.admissible
    (hF.isExpansion Φ hΦ σ hσ) μ).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (dataNorm₂_nonneg μ)
  have h := (le_div_iff₀ (by positivity)).1 (hγ'.trans (min_le_right _ _))
  calc _ = K * γ := by rw [hK]; ring
    _ ≤ 1 / 2 := by linarith

/-! ### The walk families of all steps -/

/-- **The walk families of all steps** (Core, `lem:unit-form-walks`(i),
`lem:unit-second-entry`(ii),(iii), `lem:square-root-walks`, `lem:logarithm-walks`,
`thm:unit-lattice`(v)), with the Core's quantifiers:

* `γ_r ≥ 1` (`eq:unit-inverse-constants`) and the constants `C_U`, `δ_U`, `δ_I ≤ δ_U/4` and
  `2C^U_{inv}` depend on `L` and `G` only (and on the radius `rM` of upstream's coordinate
  settings);
* for every `β ∈ (0, 1)` (the exponent of the local domains `𝔔^γ_v`), the thresholds `c`, `a`,
  `m_{w,0}` of the numbers of the local domains and of `thm:walks` depend on `L`, `G` and `β` only;
* for every exponent `m_w ≥ m_{w,0}` of the block size `M_w = L^{m_w}` of the walks, the constants
  `C_I`, `γ_U`, `C_{1/2}`, `C_{log}` and the lower bounds `ϱ` of `M` and `R_w` of the separation of
  the walks: the Core fixes one `M_w` (`def:parameter-operators`(i)), and these numbers depend on
  `L`, `G` and `β` at that `M_w`;
* for all numbers `d` below the thresholds and every `γ ∈ (0, γ_U]` there are walk families `W` of
  all steps such that the families of every step as in the Core (`IsWalkStep`) have the properties
  of `StepWalks.IsStepWalks`, with `R_X = 50L`, `R_W = 200L` and the local domains `𝔔_Γ` and
  `𝔔_{ΓX}` of the numbers `d` (`WalkNumbers.qGam`, `WalkNumbers.qGamX`); and at every quadruple
  of such a step admissible for `𝔔_{ΓX}` on the torus (in particular at those of the expansions,
  whose configuration is as in `thm:walks` and whose entries are forms) there is a
  coordinate setting of the step (`IsStepCoord`, "the objects of `def:unit-form` exist",
  `lem:unit-form-walks`(i)), so that the expansions of `IsStepWalks`, stated at every such
  setting, are not vacuous.

The thresholds are exposed, so that users can impose their own conditions on the same numbers.
The threshold `c` is at most `1/48`, so that the numbers below it satisfy `c_cube ≤ 1/48` of
`def:unit-walks` (`c'_Γ ≤ c_Γ ≤ c_E ≤ c_cube ≤ c₆ ≤ 1/48`, Core l. 1963, 20581, 20631; upstream's
`ccube ≤ 1/48` in `UnitWalksStatement`).
The walk families of a step depend on `m_w`, `d` and `γ` (the constants of the family of
`lem:unit-second-entry`(ii) are `(C_I γ, 0, δ_I)`); they are chosen at every step and have the
properties at the steps as in the Core.  Proved from `exists_isStepCoord` and the branches
`exists_isUnitFormWalks`,
`exists_isSecondEntryWalks`, `exists_isResolventWalks`, `exists_isInvSqrtWalks` and
`exists_isLogWalks`. -/
theorem exists_isStepWalks_coreOrder :
    ∃ (γr CU δU δI Cinv : ℝ), 1 ≤ γr ∧ 0 ≤ CU ∧ 0 < δU ∧ 0 < δI ∧ δI ≤ δU / 4 ∧ 0 ≤ Cinv ∧
    ∀ β : ℝ, 0 < β → β < 1 →
    ∃ (c a : ℝ) (mw₀ : ℕ), 0 < c ∧ c ≤ 1 / 48 ∧ 0 < a ∧
    ∀ mw, mw₀ ≤ mw → ∃ (CI γU Csqrt Clog ϱ : ℝ) (Rw : ℕ), 0 ≤ CI ∧ 0 < γU ∧ 0 ≤ Csqrt ∧ 0 ≤ Clog ∧
    ∀ d : WalkNumbers, d.IsSmall c a → ∀ γ : ℝ, 0 < γ → γ ≤ γU →
    (∀ S n, IsWalkStep L mw ϱ Rw S n → ∀ hmw hC hM hR
        (hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR Set.univ) Φ,
        WalkFamilies.Admissible hD (200 * S.L) (d.qGamX G hM hR n γ β) Set.univ Φ →
        ∃ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n, IsStepCoord S n rM Φ.U σ) ∧
    ∃ W : ∀ (S : SeqDom) (n : ℕ) hmw hC hM hR
        (hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR Set.univ),
        StepWalks hD (200 * S.L) N (Fin 4 × Site (nn (hS S) S.mT S.k n)),
      ∀ S n, IsWalkStep L mw ϱ Rw S n → ∀ hmw hC hM hR hD,
        (W S n hmw hC hM hR hD).IsStepWalks hG (50 * S.L) (d.qGam G hM hR)
          (d.qGamX G hM hR n γ β) d.aw rM γr γ
          { CU := CU, δU := δU, CI := CI, δI := δI, Cinv := Cinv, Csqrt := Csqrt,
            Clog := Clog } := by
  -- The constants which depend on `L` and `G` only.
  obtain ⟨c₁, a₁, CU, δU, ϱ₁, mw₁, Rw₁, hc₁, ha₁, hCU, hδU, H₁⟩ :=
    exists_isUnitFormWalks hG hL hrM (N := N)
  obtain ⟨δ₂, hδ₂, H₂⟩ := exists_isSecondEntryWalks hG hL hrM (N := N)
  obtain ⟨γ₃, hγ₃, H₃⟩ := exists_isResolventWalks hG hL hrM CU δU hCU hδU
  obtain ⟨γ₄, -, H₄⟩ := exists_isInvSqrtWalks hG hL CU δU hCU hδU
  obtain ⟨γ₅, -, H₅⟩ := exists_isLogWalks hG hL CU δU hCU hδU
  obtain ⟨γr, hγr₃, hγr₄, hγr₅⟩ : ∃ γr : ℝ, γ₃ ≤ γr ∧ γ₄ ≤ γr ∧ γ₅ ≤ γr :=
    ⟨max γ₃ (max γ₄ γ₅), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨Cinv, δ₃, hCinv, hδ₃, hδ₃U, H₃⟩ := H₃ γr hγr₃
  obtain ⟨δI, hδI, hδI₂, hδI₃⟩ : ∃ δI : ℝ, 0 < δI ∧ δI ≤ δ₂ ∧ δI ≤ δ₃ :=
    ⟨min δ₂ δ₃, lt_min hδ₂ hδ₃, min_le_left _ _, min_le_right _ _⟩
  have hδIU : δI ≤ δU / 4 := hδI₃.trans hδ₃U
  refine ⟨γr, CU, δU, δI, Cinv, hγ₃.trans hγr₃, hCU, hδU, hδI, hδIU, hCinv, fun β hβ hβ₁ ↦ ?_⟩
  -- The thresholds which depend on `L`, `G` and `β` only.
  obtain ⟨c₂, a₂, ϱ₂, mw₂, Rw₂, hc₂, ha₂, H₂⟩ := H₂ β hβ hβ₁
  obtain ⟨c₃, a₃, mw₃, hc₃, ha₃, H₃⟩ := H₃ β hβ hβ₁
  obtain ⟨c₄, a₄, mw₄, hc₄, ha₄, H₄⟩ := H₄ γr hγr₄ Cinv hCinv δI hδI hδIU β hβ hβ₁
  obtain ⟨c₅, a₅, mw₅, hc₅, ha₅, H₅⟩ := H₅ γr hγr₅ Cinv hCinv δI hδI hδIU β hβ hβ₁
  -- The coordinate settings of the step.
  obtain ⟨c₆, a₆, ϱ₆, mw₆, Rw₆, hc₆, ha₆, H₆⟩ := exists_isStepCoord (G := G) hL hrM
  obtain ⟨c, hc, hc₁, hc₂, hc₃, hc₄, hc₅⟩ :=
    exists_gt_le₅ hc₁ hc₂ hc₃ hc₄ (lt_min hc₅ (lt_min hc₆ (by norm_num : (0 : ℝ) < 1 / 48)))
  have hc48 : c ≤ 1 / 48 := hc₅.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hc₆ : c ≤ c₆ := hc₅.trans ((min_le_right _ _).trans (min_le_left _ _))
  replace hc₅ : c ≤ c₅ := hc₅.trans (min_le_left _ _)
  obtain ⟨a, ha, ha₁, ha₂, ha₃, ha₄, ha₅⟩ := exists_gt_le₅ ha₁ ha₂ ha₃ ha₄ (lt_min ha₅ ha₆)
  have ha₆ : a ≤ a₆ := ha₅.trans (min_le_right _ _)
  replace ha₅ : a ≤ a₅ := ha₅.trans (min_le_left _ _)
  obtain ⟨mw₀, hmw₁, hmw₂, hmw₃, hmw₄, hmw₅⟩ := exists_ge₅ mw₁ mw₂ mw₃ mw₄ (max mw₅ mw₆)
  have hmw₆ : mw₆ ≤ mw₀ := (le_max_right _ _).trans hmw₅
  replace hmw₅ : mw₅ ≤ mw₀ := (le_max_left _ _).trans hmw₅
  refine ⟨c, a, mw₀, hc, hc48, ha, fun mw hmw ↦ ?_⟩
  -- The constants at the block size of the walks.
  obtain ⟨CI, γ₂, hCI, hγ₂, H₂⟩ := H₂ mw (hmw₂.trans hmw)
  obtain ⟨γ₃', ϱ₃, Rw₃, hγ₃', H₃⟩ := H₃ mw (hmw₃.trans hmw) CI hCI
  obtain ⟨Csqrt, γ₄', ϱ₄, Rw₄, hCsqrt, hγ₄', H₄⟩ := H₄ CI hCI
  obtain ⟨Clog, γ₅', ϱ₅, Rw₅, hClog, hγ₅', H₅⟩ := H₅ CI hCI
  obtain ⟨γU, hγU, hγU₂, hγU₃, hγU₄, hγU₅, -⟩ := exists_gt_le₅ hγ₂ hγ₃' hγ₄' hγ₅' hγ₅'
  obtain ⟨ϱ, hϱ₁, hϱ₂, hϱ₃, hϱ₄, hϱ₅⟩ := exists_ge₅ ϱ₁ ϱ₂ ϱ₃ ϱ₄ (max ϱ₅ ϱ₆)
  have hϱ₆ : ϱ₆ ≤ ϱ := (le_max_right _ _).trans hϱ₅
  replace hϱ₅ : ϱ₅ ≤ ϱ := (le_max_left _ _).trans hϱ₅
  obtain ⟨Rw, hRw₁, hRw₂, hRw₃, hRw₄, hRw₅⟩ := exists_ge₅ Rw₁ Rw₂ Rw₃ Rw₄ (max Rw₅ Rw₆)
  have hRw₆ : Rw₆ ≤ Rw := (le_max_right _ _).trans hRw₅
  replace hRw₅ : Rw₅ ≤ Rw := (le_max_left _ _).trans hRw₅
  refine ⟨CI, γU, Csqrt, Clog, ϱ, Rw, hCI, hγU, hCsqrt, hClog,
    fun d hd γ hγ hγU' ↦ ⟨fun S n hs hmw' hC hM hR hD Φ hΦ ↦ ?_, ?_⟩⟩
  · -- The coordinate settings exist at the quadruples of `𝔔_{ΓX}`.
    have hL := S.Lpos
    exact H₆ d (hd.mono hc₆ ha₆) mw (hmw₆.trans hmw) S n (hs.mono hϱ₆ hRw₆) hmw' hC hM hR
      (ΩD := Set.univ) hD Φ.U
      (admissible_qGam_of_subset_qGam' hD (by change 200 * S.L ≠ 0; omega)
        (by change 200 * S.L ≠ 50 * S.L; omega) (d.qGamX_subset_qGam' G hM hR n γ β) hΦ)
  have hd' : ∀ {c' a' : ℝ}, c ≤ c' → a ≤ a' → d.IsSmall c' a' := fun hc' ha' ↦ hd.mono hc' ha'
  -- The families of a step, chosen lemma by lemma.
  have key : ∀ (S : SeqDom) (n : ℕ) hmw hC hM hR
      (hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR Set.univ),
      ∃ W : StepWalks hD (200 * S.L) N (Fin 4 × Site (nn (hS S) S.mT S.k n)),
        IsWalkStep L mw ϱ Rw S n → W.IsStepWalks hG (50 * S.L) (d.qGam G hM hR)
          (d.qGamX G hM hR n γ β) d.aw rM γr γ
          { CU := CU, δU := δU, CI := CI, δI := δI, Cinv := Cinv, Csqrt := Csqrt,
            Clog := Clog } := by
    intro S n hmw' hC hM hR hD
    refine exists_imp_of_imp_exists fun hs ↦ ?_
    choose F₀ hF₀ using fun Sb ↦ exists_imp_of_imp_exists
      (H₁ d (hd' hc₁ ha₁) mw (hmw₁.trans hmw) S n (hs.mono hϱ₁ hRw₁) hmw' hC hM hR hD Sb)
    choose F₁ hF₁ using fun Sb ↦ exists_imp_of_imp_exists
      (H₂ δI hδI hδI₂ γ hγ (hγU'.trans hγU₂) d (hd' hc₂ ha₂) S n (hs.mono hϱ₂ hRw₂) hmw' hC hM hR
        hD Sb)
    choose F₂ hF₂ using fun Sb ↦ exists_imp_of_imp_exists fun hSb : Sb ⊆ bStarO S n ↦
      H₃ δI hδI hδI₃ γ hγ (hγU'.trans hγU₃) d (hd' hc₃ ha₃) S n (hs.mono hϱ₃ hRw₃) hmw' hC hM hR hD
        Sb hSb (F₀ Sb) (F₁ Sb) (hF₀ Sb hSb) (hF₁ Sb hSb)
    choose F₃ hF₃ using fun Sb ↦ exists_imp_of_imp_exists fun hSb : Sb ⊆ bStarO S n ↦
      H₄ γ hγ (hγU'.trans hγU₄) d (hd' hc₄ ha₄) mw (hmw₄.trans hmw) S n (hs.mono hϱ₄ hRw₄) hmw'
        hC hM hR hD Sb hSb (F₀ Sb) (F₁ Sb) (F₂ Sb) (hF₀ Sb hSb) (hF₁ Sb hSb) (hF₂ Sb hSb)
    choose F₄ hF₄ using fun Sb ↦ exists_imp_of_imp_exists fun hSb : Sb ⊆ bStarO S n ↦
      H₅ γ hγ (hγU'.trans hγU₅) d (hd' hc₅ ha₅) mw (hmw₅.trans hmw) S n (hs.mono hϱ₅ hRw₅) hmw'
        hC hM hR hD Sb hSb (F₀ Sb) (F₁ Sb) (F₂ Sb) (hF₀ Sb hSb) (hF₁ Sb hSb) (hF₂ Sb hSb)
    exact ⟨⟨F₀, F₁, F₂, F₃, F₄⟩, hF₀, hF₁, hF₂, hF₃, hF₄⟩
  choose W hW using key
  exact ⟨W, fun S n hs hmw hC hM hR hD ↦ hW S n hmw hC hM hR hD hs⟩

end CoreLean.WilsonLoop
