module

public import CoreLean.WilsonLoop.Proof.ChainRunData
public import CoreLean.WilsonLoop.Proof.ConstructionEstimates
public import CoreLean.WilsonLoop.Proof.InductiveStepConditions
public import CoreLean.WilsonLoop.Proof.InductiveStepData
public import CoreLean.WilsonLoop.Proof.InductiveThresholds

/-!
# The assembly of the inductive step — [WL] `thm:inductive-step`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:inductive-class`,
the assembly paragraph of `sec:assembly`) builds the dressed loop of a new term in two parts:
the *regrouped form* of `eq:regrouped`, in which the loop carried to the term is the
normalisation of the step `n` times the partition function `Ξ` of the reference gas of the groups
made at the step times the value of a form without the scalars of the step, and its *flat part*
(§6, `thm:flat-part`, `prop:r-flat-part`), which writes `Ξ` as the recovered step factors times
the exponential of the new local terms and of a remainder.  The predicates of this file keep of
these what the completion needs: together they give a form of the new term in the strong class
(`InductiveStepData.exists_newForm_of_isRegroupedForm`). We use a common family for all four
cases according to whether the step has an operation and the term has large-field regions.

## Main definitions

* `TubeSetting.HasInductiveStepChoices` selects the word rate before the block size and
  requires the four regrouping estimates at one family of constants.
* `FullDressedLoopForm.withScalars`: a form with the constant and the local terms of its last step
  replaced.
* `InductiveStepData.IsRegroupedForm`, `InductiveStepData.HasFlatPart`: a sufficient condition
  for a new form, in the shape of [WL] `eq:regrouped` and of the flat part of §6.

## Main statements

* `InductiveStepData.exists_newForm_of_isRegroupedForm`: a regrouped form with a flat part gives a
  new form.
* `TubeSetting.newLoopFor_of_choices` derives the inductive step from this joint choice.

## References

* [WL] `thm:inductive-step`, `sec:assembly`, `eq:regrouped`, `prop:regrouping`, `thm:flat-part`,
  `prop:r-flat-part`, `eq:recover-step`, `prop:old-regions`, `app:constants`.
* Supplement `S-eq:operation-regrouped`, `S-prop:ensemble-operation`, `S-prop:operation-groups`.
-/

@[expose] public section

open Filter

open scoped NNReal Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-! ### The scalars of the last step of a form -/

namespace FullDressedLoopForm

variable {C : CubeSystem} {k : ℕ} {t : CoreTerm C G (k + 1)} {κ : Type*} [DecidableEq κ]
  {d : κ → ℕ} {γ : κ → List (Bond C.size)} (F : FullDressedLoopForm t γ (d := d)) (a : ℂ)
  (e : Multiset (TaggedGroup (C.groupGrid t.label.ord_le (Fin.last k)) γ ℕ) → ℂ)

/-- **A form with the scalars of its last step replaced**: the form `F` of a term of the order
`k + 1` with the constant `E_const = a` and the local terms `e^{(k)}_X = e X` of the step `k + 1`
([WL] `def:dressed-loop`(e)).  Its groups, insertions and interactions are those of `F`. -/
def withScalars : FullDressedLoopForm t γ (d := d) :=
  { F with
    constant := a
    localTerm := Function.update F.localTerm (Fin.last k) e }

@[simp]
theorem constant_withScalars : (F.withScalars a e).constant = a :=
  rfl

@[simp]
theorem localTerm_withScalars_last : (F.withScalars a e).localTerm (Fin.last k) = e :=
  Function.update_self _ _ _

@[simp]
theorem localTerm_withScalars_castSucc (j : Fin k) :
    (F.withScalars a e).localTerm j.castSucc = F.localTerm j.castSucc :=
  Function.update_of_ne (Fin.castSucc_lt_last j).ne _ _

/-- **The exponent of a form with new scalars**: `𝓔 = a + Σ_{j < k} Σ_X e^{(j)}_X + Σ_X e X`. -/
theorem exponent_withScalars : (F.withScalars a e).exponent =
    a + ((∑ j : Fin k, ∑' X, F.localTerm j.castSucc X) + ∑' X, e X) := by
  simp only [DressedLoopForm.exponent, Fin.sum_univ_castSucc, constant_withScalars,
    localTerm_withScalars_castSucc, localTerm_withScalars_last]

@[simp]
theorem regularGroups_withScalars : (F.withScalars a e).regularGroups = F.regularGroups :=
  rfl

/-- The reference gas, hence its partition function, does not see the scalars. -/
@[simp]
theorem partitionFunction_withScalars :
    (F.withScalars a e).referenceGas.partitionFunction = F.referenceGas.partitionFunction :=
  rfl

variable {F} {t₀ : CoreTerm C G (k + 1)} {F₀ : FullDressedLoopForm t₀ γ (d := d)}

/-- **The regular part does not see the scalars** (for the flat clause, [WL]
`prop:old-regions`(ii)): the regular groups of a form with new scalars
are those of the form, with the same data. -/
theorem RegularPartIn.withScalars (h : F.RegularPartIn F₀) (a₀ : ℂ)
    (e₀ : Multiset (TaggedGroup (C.groupGrid t₀.label.ord_le (Fin.last k)) γ ℕ) → ℂ) :
    (F.withScalars a e).RegularPartIn (F₀.withScalars a₀ e₀) where
  regularGroups_subset := by
    rw [regularGroups_withScalars, regularGroups_withScalars]
    exact h.regularGroups_subset
  insertion_eq := h.insertion_eq
  subtracted_eq := h.subtracted_eq
  perInsertionCoeff_eq := h.perInsertionCoeff_eq
  madeSize_eq := h.madeSize_eq

section

variable (F) [Fintype κ] (π : ∀ c, UnitaryRep G (d c))

/-- The sum over the nonempty families does not see the scalars. -/
@[simp]
theorem familySum_withScalars (s : ℂ) (hG : G.LieInput) (x : t.Field) :
    (F.withScalars a e).familySum π s hG x = F.familySum π s hG x :=
  rfl

/-- **The value of a form with new scalars** ([WL] `eq:dressed-loop`):
`κ₀ e^{𝓔} [Π_i f^{(i)} + Σ_{𝔅 ≠ ∅} Q(𝔅) w(𝔅)]`, the family sum being that of `F`. -/
theorem value_withScalars (s : ℂ) (hG : G.LieInput) (κ₀ : ℂ) (x : t.Field) :
    (F.withScalars a e).value π s hG κ₀ x =
      κ₀ * Complex.exp (F.withScalars a e).exponent *
        (t.leadingWord π γ x + F.familySum π s hG x) := by
  rw [DressedLoopForm.value, familySum_withScalars]

variable {F a e π} in
/-- The scalar identity of [WL] `eq:recover-step` preserves the value in `sec:assembly`
for any form, independently of its interaction exponents. -/
theorem value_withScalars_eq_of_recovery {s κ₀ r : ℂ} {hG : G.LieInput}
    (hr : r * Complex.exp (F.withScalars a e).exponent =
      F.referenceGas.partitionFunction * Complex.exp F.exponent) (x : t.Field) :
    (F.withScalars a e).value π s hG (κ₀ * r) x =
      F.value π s hG (κ₀ * F.referenceGas.partitionFunction) x := by
  rw [value_withScalars, mul_assoc κ₀ r, hr, ← mul_assoc κ₀, DressedLoopForm.value]

end

end FullDressedLoopForm

variable [CompactSpace G.carrier] [NeZero N]

/-! ### Claims of the inductive step -/

namespace ParameterConstants.TubeSetting

variable {L : ℕ} [NeZero L]

/-- **A property of the data of the inductive step** at every coupling, chain run, level,
ensemble, step, bound `γ_♯` and constants of the class. -/
abbrev InductiveStepProperty (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λstar : ℝ) : Type _ :=
  ∀ {γ : ℝ} {hγ : C.IsSmallCoupling γ}
    {Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc} {q : ℕ}
    {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G} {n : ℕ} {h : n + 1 ≤ Z.k}
    {γs : StoppingCouplingBound} {c : DressedRunConstants Λstar C.A₁ C.p₀},
    Z.InductiveStepData Λstar γs c q E n h → Prop

/-- A conditional claim for an interval of reserves. At fixed construction data there is a
bound `ν₀ > 0` such that at every reserve `0 < ν ≤ ν₀` there are thresholds `T` of the constants of
the class, and for all constants `c(c_𝒞)` of the class, nondecreasing on `c_𝒞 ≥ 0`, which meet them
at every `c_𝒞` (`DressedRunConstants.IsInductiveChoice`, with the constant `β₀`, the block size
`M = L^m` and the blocking factor `L` of the construction: the reserve is `ν`, and the rates
`c^T_E`, `c^Z` are those of `ν`), there is a bound `γ_♯` such that, for all small `γ`, the property
`Φ` holds for the data of the inductive step (`ChainRunSetting.InductiveStepData`) at every chain
run, level, ensemble and step, for every bound `γ_s ≤ γ_♯` on `γ_q`.

This quantification supports the abstract operations `InductiveStepClaim.and` and
`InductiveStepClaim.imp`. At fixed block size the counts and localisation impose a positive
lower bound on the reserve. The formulation of [WL] `thm:inductive-step` uses the separate
`HasInductiveStepChoices` below. -/
def InductiveStepClaim (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λstar : ℝ)
    (Φ : InductiveStepProperty C P eMc O Hc Λstar) : Prop :=
  ∃ ν₀ > 0, ∀ ν, 0 < ν → ν ≤ ν₀ → ∃ T : InductiveThresholds Λstar ν,
    ∀ c : ℝ → DressedRunConstants Λstar C.A₁ C.p₀, MonotoneOn c (Set.Ici 0) →
      (∀ x, (c x).IsInductiveChoice C.β₀ (L ^ C.m : ℕ) L T x) → ∃ γs₀ : StoppingCouplingBound,
        ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
          (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (q : ℕ)
          (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G) (n : ℕ)
          (h : n + 1 ≤ Z.k) (γs : StoppingCouplingBound), γs ≤ γs₀ →
          ∀ D : Z.InductiveStepData Λstar γs (c E.repConst) q E n h, Φ D

namespace InductiveStepClaim

variable {C : PreCouplingConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants} {Λstar : ℝ}

/-- **A claim of a weaker property**: if `Φ D` implies `Ψ D` for all data of the inductive step,
a claim of `Φ` is one of `Ψ`. -/
theorem imp {Φ Ψ : InductiveStepProperty C P eMc O Hc Λstar}
    (hΦ : InductiveStepClaim C P eMc O Hc Λstar Φ)
    (hΦΨ : ∀ {γ : ℝ} {hγ : C.IsSmallCoupling γ}
      {Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc} {q : ℕ}
      {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G} {n : ℕ} {h : n + 1 ≤ Z.k}
      {γs : StoppingCouplingBound} {c : DressedRunConstants Λstar C.A₁ C.p₀}
      (D : Z.InductiveStepData Λstar γs c q E n h), Φ D → Ψ D) :
    InductiveStepClaim C P eMc O Hc Λstar Ψ := by
  obtain ⟨ν₀, hν₀, hT⟩ := hΦ
  refine ⟨ν₀, hν₀, fun ν hν hνν₀ ↦ ?_⟩
  obtain ⟨T, hT⟩ := hT ν hν hνν₀
  refine ⟨T, fun c hmono hc ↦ ?_⟩
  obtain ⟨γs₀, hγs₀⟩ := hT c hmono hc
  exact ⟨γs₀, hγs₀.mono fun γ h hγ Z q E n hn γs hγs D ↦ hΦΨ D (h hγ Z q E n hn γs hγs D)⟩

/-- **Two claims combine** ([WL] `app:constants`(b): the conditions are collected): at the reserves
below both bounds, with the supremum of the thresholds
and the minimum of the bounds on `γ_q`. -/
theorem and {Φ Ψ : InductiveStepProperty C P eMc O Hc Λstar}
    (hΦ : InductiveStepClaim C P eMc O Hc Λstar Φ) (hΨ : InductiveStepClaim C P eMc O Hc Λstar Ψ) :
    InductiveStepClaim C P eMc O Hc Λstar fun D ↦ Φ D ∧ Ψ D := by
  obtain ⟨ν₀, hν₀, hT⟩ := hΦ
  obtain ⟨ν₀', hν₀', hT'⟩ := hΨ
  refine ⟨min ν₀ ν₀', lt_min hν₀ hν₀', fun ν hν hνν₀ ↦ ?_⟩
  obtain ⟨T, hT⟩ := hT ν hν (hνν₀.trans (min_le_left _ _))
  obtain ⟨T', hT'⟩ := hT' ν hν (hνν₀.trans (min_le_right _ _))
  refine ⟨T ⊔ T', fun c hmono hc ↦ ?_⟩
  obtain ⟨γs₀, hγs₀⟩ := hT c hmono fun x ↦ (hc x).anti (T.le_sup_left T')
  obtain ⟨γs₀', hγs₀'⟩ := hT' c hmono fun x ↦ (hc x).anti (T.le_sup_right T')
  refine ⟨γs₀ ⊓ γs₀', ?_⟩
  filter_upwards [hγs₀, hγs₀'] with γ h h' hγ Z q E n hn γs hγs D
  exact ⟨h hγ Z q E n hn γs (hγs.trans inf_le_left) D,
    h' hγ Z q E n hn γs (hγs.trans inf_le_right) D⟩

/-- **The inductive step from a claim of its conclusion** ([WL] `thm:inductive-step`): a claim
that the new term has a new form with its flat clause gives the statement of
`exists_isFullyDressedLoop_newLoop`, at the reserve `ν₀` of the claim, with the constants
`InductiveThresholds.toConstants` of its thresholds, nondecreasing in `c_𝒞`, and the bound of
the claim. -/
theorem exists_newLoop
    (hΦ : InductiveStepClaim C P eMc O Hc Λstar fun D ↦
      ∃ F, D.IsNewForm F ∧ D.HasNewFlatRegularPart F) :
    ∃ (γs : StoppingCouplingBound) (c : ℝ → DressedRunConstants Λstar C.A₁ C.p₀),
      MonotoneOn c (Set.Ici 0) ∧
      ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
        (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (q : ℕ)
        (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G) (n : ℕ)
        (h : n + 1 ≤ Z.k) (D : Z.InductiveStepData Λstar γs (c E.repConst) q E n h),
        ∃ F, D.IsNewForm F ∧ D.HasNewFlatRegularPart F := by
  obtain ⟨ν₀, hν₀, hT⟩ := hΦ
  obtain ⟨T, hT⟩ := hT ν₀ hν₀ le_rfl
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hM : (0 : ℝ) < (L ^ C.m : ℕ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos L) _)
  have hmono := (T.monotone_toConstants (A₁ := C.A₁) (p₀ := C.p₀) C.β₀ hM hL).monotoneOn
    (Set.Ici 0)
  obtain ⟨γs₀, hγs₀⟩ := hT _ hmono (T.isInductiveChoice_toConstants C.β₀ hM hL)
  exact ⟨γs₀, _, hmono, hγs₀.mono fun γ h hγ Z q E n hn D ↦ h hγ Z q E n hn γs₀ le_rfl D⟩

end InductiveStepClaim

end ParameterConstants.TubeSetting
/-! ### Regrouped forms and their flat parts -/

namespace ParameterConstants.ChainRunSetting.InductiveStepData

variable {L : ℕ} [NeZero L] {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants} {Z : PC.ChainRunSetting G P eMc O Hc}
  {Λstar : ℝ} {γs : StoppingCouplingBound} {c : DressedRunConstants Λstar PC.A₁ PC.p₀} {q : ℕ}
  {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G} {n : ℕ} {h : n + 1 ≤ Z.k}
  (D : Z.InductiveStepData Λstar γs c q E n h)

/-- **The step `n + 1` is an `𝐑`-step** (`DepthConstants.IsRStep`, the predicate which the bounds
of the run read, `TubeSetting.stepRemainderData`). -/
def IsRStep (_D : Z.InductiveStepData Λstar γs c q E n h) : Prop :=
  PC.IsRStep Z.setting.tube.gbar Z.setting.K (n + 1)

/-- **The normalisation of the step `n`** `κ^{(n)} = Π_i Π_{j ≤ n} κ_j(C_i, χ_i)` of the
construction. -/
abbrev oldNormalisation : ℂ :=
  D.rg.ensembleStepFactor Z.setting.K q Z.setting.tube.gbar E n

/-- **The recovered step factors** `Π_i κ_{n+1}(C_i, χ_i)`, read off the words of the run
([WL] `eq:recover-step`, `ChainRun.recoveredStepFactor`). -/
abbrev recoveredStepFactor (_D : Z.InductiveStepData Λstar γs c q E n h) : ℂ :=
  (E.loops.map fun p ↦ Z.run.recoveredStepFactor q n p.1 p.2).prod

theorem newNormalisation_eq : D.newNormalisation = D.oldNormalisation * D.recoveredStepFactor :=
  rfl

/-- **A regrouped form of the new term**, a sufficient condition for a new form together with a
flat part (`exists_newForm_of_isRegroupedForm`; [WL] `eq:regrouped`, Supplement
`S-eq:operation-regrouped` at an `𝐑`-step): a form of the new term without local terms of the step
`n + 1`, which with the constant `0` is in the strong class with the bounds of the run, and whose
value with the normalisation `κ^{(n)} Ξ` is the loop carried to the new term, where `Ξ` is the
partition function of the reference gas of the groups made at the step `n + 1` with the activities
`c_W` (`DressedLoopForm.referenceGas`).  [WL] obtains this from the identity
`Σ_𝔅 Π_{W ∈ 𝔅} (Y'_W + c_W) w = Ξ Σ_𝔅 Q(𝔅) Π_{W ∈ 𝔅} Y'_W w` of the resummation of the hard core
(`sec:reference-gas`), with the interactions `Q(𝔅) = exp(-Σ_Γ φ(Γ))` of
`DressedLoopForm.interaction`: for one made group `W`, `Ξ = 1 + c_W` and `Q({W}) = 1/(1 + c_W)`, so
that both sides are `w_∅ + c_W w_∅ + Y'_W w`.

The predicate leaves the constant `E_const` of the form free, and does not identify its earlier
local terms with those of the parent form; the construction of [WL] fixes them from the parent
(the term of the empty selection at an operation), and a proof of the claims from it states this
separately. -/
structure IsRegroupedForm (F : D.NewForm) : Prop where
  localTerm_last : ∀ X, F.localTerm (Fin.last n) X = 0
  isFullyDressed : (F.withScalars 0 0).IsFullyDressed
    (fun c ↦ E.loops[c].2.toUnitaryRep) c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E)
    (Z.setting.cubeSystem.toScales.spacing 0 : ℂ) D.lieInput
  value_eq : ∀ x, D.newTerm.integrand x ≠ 0 → D.newLoop x =
    F.value (fun c ↦ E.loops[c].2.toUnitaryRep) (Z.setting.cubeSystem.toScales.spacing 0 : ℂ)
      D.lieInput (D.oldNormalisation * F.referenceGas.partitionFunction) x

/-- **A flat part of a form of the new term**, the second half of the sufficient condition for a
new form (`exists_newForm_of_isRegroupedForm`; [WL] §6, `thm:flat-part`, `prop:r-flat-part`,
`eq:recover-step`): scalars `a`, `e` of the step `n + 1` with which the form is in the strong
class with the bounds of the run, and which carry the partition function of the reference gas:
`Π_i κ_{n+1}(C_i, χ_i) e^{𝓔'} = Ξ e^{𝓔}` for the exponents `𝓔'` of the form with the scalars `a`,
`e` and `𝓔` of the form.

This exponential identity leaves the parent scalar free. In [WL] `eq:step-identity`, `𝓔` is
the parent exponent (the empty selection at an operation). The chosen cluster logarithms give
the boundary increment, the sum of the single-loop remainders and the cross term, together
with both single-loop and cross contributions of the operation when present. The construction
must bound these terms and prove convergence in `eq:recover-step`. -/
def HasFlatPart (F : D.NewForm) : Prop :=
  ∃ a e, (F.withScalars a e).IsFullyDressed (fun c ↦ E.loops[c].2.toUnitaryRep)
      c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E)
      (Z.setting.cubeSystem.toScales.spacing 0 : ℂ) D.lieInput ∧
    D.recoveredStepFactor * Complex.exp (F.withScalars a e).exponent =
      F.referenceGas.partitionFunction * Complex.exp F.exponent

variable {D} in
/-- **A regrouped form with a flat part gives a new form** ([WL] `sec:assembly`): with its scalars,
it is in the strong class, and its value with the normalisation `κ^{(n)} Π_i κ_{n+1}(C_i, χ_i)` is
that of the regrouped form with `κ^{(n)} Ξ`, the loop carried to the new term. -/
theorem exists_newForm_of_isRegroupedForm {F : D.NewForm} (hF : D.IsRegroupedForm F)
    (hflat : D.HasFlatPart F) : ∃ a e, D.IsNewForm (F.withScalars a e) := by
  obtain ⟨a, e, hd, heq⟩ := hflat
  refine ⟨a, e, hd, fun x hx ↦ ?_⟩
  rw [hF.value_eq x hx, newNormalisation_eq,
    FullDressedLoopForm.value_withScalars_eq_of_recovery heq]

end ParameterConstants.ChainRunSetting.InductiveStepData

namespace ParameterConstants.ChainRunSetting

variable {L : ℕ} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants}

/-- The density constants on the run and a run of Core `thm:inductive` for its history at its
actual coefficients ([WL] `thm:densities`, `eq:beta-definition`), with the joint laws of the
densities of the run (`TubeSetting.IsHistoryCoreRun`). In particular the term rate is `K.κ`. The
numbers `F` of the Core run are fixed before `γ` ([WL] `app:constants`, Core `sec:constants`), so
the constants of an estimate for all the runs with this property may depend on them. -/
def HasStepDensities {PC : ParameterConstants L} (Z : PC.ChainRunSetting G P eMc O Hc)
    (K : DensityConstructionConstants) (F : CoreRunNumbers G L) : Prop :=
  (∀ S, (Z.run.runData S).c.IsConstructionConstants K S.1.ref) ∧
  ∃ (βc : ℕ → (ℕ → ℝ) → ℝ) (R : Z.setting.HistoryRun G),
    Z.run.β = P.historyStepBeta (PC.tubeThreshold Z.tube Z.K) + βc ∧
    Z.setting.IsHistoryCoreRun Z.runData K F (P.historyStepBeta (PC.tubeThreshold Z.tube Z.K)) βc
      Z.run.x R

end ParameterConstants.ChainRunSetting

namespace ParameterConstants.TubeSetting

variable {L : ℕ} [NeZero L] {Λ ν : ℝ}

/-- [WL] `thm:inductive-step` at a fixed family. A single stopping bound works for all the
runs with the data of a construction at the constants in `J` and the fixed numbers in `I`, on all
the tori which the recovery of the step factors reads (`ChainRunSetting.HasDataOnTori`), at all
their steps. -/
def InductiveStepAt (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λ : ℝ)
    (J : DensityConstructionConstants → Prop) (I : FixedNumbers G L → Prop)
    (c : ℝ → DressedRunConstants Λ C.A₁ C.p₀)
    (Φ : InductiveStepProperty C P eMc O Hc Λ) : Prop :=
  ∃ γs : StoppingCouplingBound, ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
    (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc),
    (∀ K, J K → ∀ p, I p → Z.HasDataOnTori K p) → ∀ (q : ℕ)
    (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G) (n : ℕ)
    (h : n + 1 ≤ Z.k) (D : Z.InductiveStepData Λ γs (c E.repConst) q E n h), Φ D

/-- The conclusion of [WL] `thm:inductive-step` with the flat witnesses of `prop:old-regions`.
Use `J = (· = K)` and `I = (· = p)` for the construction with densities at `K` and `p.core` and
with the numbers `p` of its run data, which [WL] `app:constants` fixes before the family. Taking
`J` or `I` constantly false puts no restriction on the run. -/
def NewLoopFor (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λ : ℝ)
    (J : DensityConstructionConstants → Prop) (I : FixedNumbers G L → Prop) : Prop :=
  ∃ c : ℝ → DressedRunConstants Λ C.A₁ C.p₀, MonotoneOn c (Set.Ici 0) ∧
    InductiveStepAt C P eMc O Hc Λ J I c fun D ↦ ∃ F, D.IsNewForm F ∧ D.HasNewFlatRegularPart F

/-- The constants of [WL] `app:constants`(b) at the actual block of the construction. -/
def inductiveFamily (C : PreCouplingConstants L) (T : InductiveThresholds Λ ν) :
    ℝ → DressedRunConstants Λ C.A₁ C.p₀ :=
  T.toConstants C.β₀ (M := ↑(L ^ C.m : ℕ)) (L := ↑L)
    (Nat.cast_pos.mpr (pow_pos (NeZero.pos L) _)) (Nat.cast_pos.mpr (NeZero.pos L))

/-- The four cases of [WL] `sec:assembly` share the same class and stopping bound.

**The regrouped form at a step without operation, on a term without large-field regions**
([WL] `prop:step-identity`, `lem:word-expansion`, `prop:marked-polymers`, `prop:regrouping`,
`thm:size-bound`, `cor:production-bound`, `prop:new-deviation`, `prop:carried-real`,
`prop:carried-sup`, `lem:cross-wrapping`, `thm:flat-part`, `eq:recover-step`).  The step
identity writes the loop carried to the new term as `⟨F⟩` of the old forms; the expansion of the
words and of the marked polymers, regrouped into the groups of the step (`eq:pre-grouping`,
`prop:regrouping`), and the resummation of the hard core of the groups made at the step give the
regrouped form, whose clauses at the step `n + 1` are those of `sec:assembly`; the flat part is
`thm:flat-part`, with the step factor recovered by `eq:recover-step`.

**The regrouped form at an `𝐑`-step, on a term without large-field regions** ([WL]
`sec:large-field-step`, `prop:r-flat-part`, Supplement `S-prop:ensemble-operation`,
`S-prop:operation-groups`, `S-eq:operation-regrouped`). Repeat the ordinary argument with
`runBoundsBeforeOperation` before applying the operation to the ensemble of these forms.

**The regular part at a step without operation, on a term with large-field regions** ([WL]
`prop:interior-groups`, `prop:region-attached`, `prop:collar-size`, `prop:collar-count`,
`prop:collar-groups`, `prop:old-regions`, `lem:label-locality`; Supplement `S-prop:attached`).
The new term has a regrouped form with a flat part whose regular groups are regular
groups, with the same data, of a regrouped form with a flat part at a new term `p` without
large-field regions.

The flat clause of the step `n`
gives each old form a flat witness `F₀` on a term `i₀` without large-field regions, which contains
its regular groups with the same data, but which need not be the old form on `i₀`.  The data of the
step with the old form on `i₀` replaced by `F₀` are again data of the inductive step (`F₀` is a new
form with its own flat witness), and the regrouped form of these data at a flat child `p` of `i₀`
(`ChainRunSetting.exists_noLargeFields_density_succ_of_noLargeFields`) is the witness: the regular
groups of the new term are interior groups whose constituents are old regular groups, equal on both
sides, and groups of the step, which are local in the label (`lem:label-locality`), hence equal.

**The regular part at an `𝐑`-step on a term with large-field regions** ([WL]
`sec:large-field-step`, `prop:old-regions`, Supplement `S-prop:ensemble-operation`,
`S-prop:operation-groups`(iii), (v)). The comparison must agree across all seed selections
that contribute to the same term. -/
def RegroupingCases (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λ : ℝ) :
    InductiveStepProperty C P eMc O Hc Λ :=
  fun D ↦
    (¬D.IsRStep → D.newTerm.label.NoLargeFields →
      ∃ F, D.IsRegroupedForm F ∧ D.HasFlatPart F) ∧
    (D.IsRStep → D.newTerm.label.NoLargeFields →
      ∃ F, D.IsRegroupedForm F ∧ D.HasFlatPart F) ∧
    (¬D.IsRStep → ¬D.newTerm.label.NoLargeFields →
      ∃ p, (D.withNewIndex p).newTerm.label.NoLargeFields ∧
        ∃ F₀, (D.withNewIndex p).IsRegroupedForm F₀ ∧ (D.withNewIndex p).HasFlatPart F₀ ∧
          ∃ F, D.IsRegroupedForm F ∧ D.HasFlatPart F ∧ F.RegularPartIn F₀) ∧
    (D.IsRStep → ¬D.newTerm.label.NoLargeFields →
      ∃ p, (D.withNewIndex p).newTerm.label.NoLargeFields ∧
        ∃ F₀, (D.withNewIndex p).IsRegroupedForm F₀ ∧ (D.withNewIndex p).HasFlatPart F₀ ∧
          ∃ F, D.IsRegroupedForm F ∧ D.HasFlatPart F ∧ F.RegularPartIn F₀)

/-- Joint choice for [WL] `thm:inductive-step`. At fixed reserve choose the word rate as a
function of the term rate before the construction threshold. The block condition uses the
chosen localisation data and the word rate of the counts. Every run supplies `e + 2 ≤ C.m`.
Positivity of `C_ρ` at zero gives a common positive lower bound for `prop:rooted-sums`.
The factor `K_m` of the second threshold is large, as in `ForallFixedNumbersBeyond`. The
construction threshold may depend on it, and the class on all the fixed numbers, including
those of Core `thm:inductive`. The word rate depends on none of them. -/
def HasInductiveStepChoices (G : GaugeGroup N) [CompactSpace G.carrier] (Λ ν : ℝ)
    (L : ℕ) [NeZero L] : Prop :=
  0 < ν ∧ ν ≤ 1 / (1.2 * 10 ^ 6 * Λ) ∧ ∃ f : ℝ → ℝ, ∃ K₀ : ℝ≥0, ∀ Km : ℝ≥0, K₀ ≤ Km →
    ForallWLConstantsBeyond G L fun P _ C e O H K ↦
      C.toConstructionExponents.IsStageZero ∧
      1 ≤ f K.κ ∧ 2 ^ 10 * K.κ ≤ f K.κ ∧ CountConditions ν Λ L K.κ (f K.κ) ∧
      ∃ LP : LocalisationNumbers G P.r L, LP.Holds P.isLogRadius G.lieInput_of_compactSpace ∧
        (e + 2 ≤ C.m → (LP.data P.K e).IsBlockSize (f K.κ) (L ^ C.m)) ∧
        ∀ p : FixedNumbers G L, p.Km = Km →
          ∃ T : InductiveThresholds Λ ν, 0 < T.amplitudeAt .rho 0 ∧
            InductiveStepAt C P e O H Λ (· = K) (· = p) (inductiveFamily C T)
              (RegroupingCases C P e O H Λ)

/-- Complete the regrouped forms and their flat witnesses at the selected constants
([WL] `sec:assembly`, `prop:old-regions`). The regular part is unchanged by completion. -/
theorem newLoopFor_of_choices (hj : HasInductiveStepChoices G Λ ν L) :
    ForallFixedNumbersBeyond G L fun P _ C e O H K p ↦
      C.toConstructionExponents.IsStageZero ∧ NewLoopFor C P e O H Λ (· = K) (· = p) := by
  obtain ⟨_, _, _, K₀, hf⟩ := hj
  refine ⟨K₀, fun Km hKm ↦ (hf Km hKm).mono fun P _ C e O H K _ h p hp ↦ ?_⟩
  obtain ⟨hC, _, _, _, _, _, _, hT⟩ := h
  obtain ⟨T, _, γs, hs⟩ := hT p hp
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hM : (0 : ℝ) < (L ^ C.m : ℕ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos L) _)
  refine ⟨hC, inductiveFamily C T, (T.monotone_toConstants C.β₀ hM hL).monotoneOn _, γs, ?_⟩
  filter_upwards [hs] with γ h hγ Z hZ q E n hn D
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h hγ Z hZ q E n hn D
  by_cases hp : D.newTerm.label.NoLargeFields
  · obtain ⟨F, hF, hflat⟩ := (em D.IsRStep).elim (h₂ · hp) (h₁ · hp)
    obtain ⟨a, e, hnew⟩ := D.exists_newForm_of_isRegroupedForm hF hflat
    exact ⟨_, hnew, .of_noLargeFields D hp hnew⟩
  · obtain ⟨p, hp₀, F₀, hF₀, hflat₀, F, hF, hflat, hreg⟩ :=
      (em D.IsRStep).elim (h₄ · hp) (h₃ · hp)
    obtain ⟨a₀, e₀, hnew₀⟩ := (D.withNewIndex p).exists_newForm_of_isRegroupedForm hF₀ hflat₀
    obtain ⟨a, e, hnew⟩ := D.exists_newForm_of_isRegroupedForm hF hflat
    exact ⟨_, hnew, p, hp₀, _, hnew₀, hreg.withScalars a e a₀ e₀⟩

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
