module

public import CoreLean.WilsonLoop.Proof.DressedLoopRun
public import CoreLean.WilsonLoop.Proof.KeepGroupClass
public import CoreLean.WilsonLoop.Proof.RunCauchyRadius
import CoreLean.WilsonLoop.Proof.CountableProduction
import CoreLean.WilsonLoop.Proof.MemberProductionMoves

/-!
# A form with countably many groups on a flat term — [WL] `eq:dressed-loop`

On a term without large-field regions, a fully dressed form of a function can be replaced by one
with countably many groups: delete the groups of recorded size `S_W = 0`.  The remaining groups are
countable by [WL] `eq:production-clause`.  The activity of a deleted group vanishes, since it is
bounded by `S_W`.  Its insertion vanishes at every field of the support of the term, since there
the background with its current lies in the set `𝒮_k(U)` about the background `U`
(`eq:space-of-step`), hence in the domain of the production of the group
(`lem:space-inclusion`(i)), where `S_W` bounds the insertion.  So the form and its restriction have
the same value on the support.

## Main statements

* `FullDressedLoopForm.IsFullyDressedFormOf.keepGroups`: deletion of groups, with zero activity if
  made at the current step and with zero insertions on the support, gives a fully dressed form of
  the same function.
* `PreCouplingConstants.eventually_enorm_insertionAt_le_madeSize`: for small coupling,
  `‖Y_W‖ ≤ S_W` at the fields of the support of the terms without large-field regions of a run.
* `PreCouplingConstants.eventually_countable_and_isFullyDressedFormOf_keepGroups`: for small
  coupling, the restriction to the groups with `S_W ≠ 0` has countably many groups and is a fully
  dressed form of the same function.
* `FullDressedLoopForm.IsEndpointFormOf.keepGroups` and
  `PreCouplingConstants.eventually_countable_and_isEndpointFormOf_keepGroups` preserve the
  exponent chosen in [WL] `sec:assembly`.

## Implementation notes

The restricted form is chosen before the field, and nothing is said about the values off the
support.  Only the rates `c₀ : DressedLoopConstants Λ` of the class are fixed before the coupling.
For fixed `c₀` the bound on the coupling is uniform in the amplitudes (the other constants of
`DressedRunConstants`, which may depend on the ensemble, [WL] `def:dressed-loop`(v)), the run, the
ensemble and the loops.

## References

* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `def:dressed-loop`,
  `eq:dressed-loop`, `eq:space-of-step`, `eq:production-space`, `eq:production-clause`,
  `def:groups-of-step`, `lem:space-inclusion`.
-/

public section

open Filter Finset

open scoped ENNReal Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Deletion of groups from a form of a function -/

/-- **Deletion of groups from a fully dressed form of a function** ([WL] `def:dressed-loop`,
`eq:dressed-loop`): if the deleted groups made at the current step have zero activity, and the
deleted groups have zero insertions at every field of the support, the form with the groups
`S ⊆ groups` is a fully dressed form of the same function, with the same constants and bounds. -/
theorem FullDressedLoopForm.IsFullyDressedFormOf.keepGroups {N : ℕ} {G : GaugeGroup N}
    {C : CubeSystem} {k : ℕ} {t : CoreTerm C G k} {κ : Type*} [DecidableEq κ] [Fintype κ]
    {γ : κ → List (Bond C.size)} {d : κ → ℕ} {F : FullDressedLoopForm t γ (d := d)}
    {S : Set (TermGroup C γ t.label.ord_le)} {Λ : ℝ} {π : ∀ i, UnitaryRep G (d i)}
    {c : DressedLoopConstants Λ} {bs : ℕ → DressedLoopBounds} {a : ℂ} {hG : G.LieInput} {κ₀ : ℂ}
    {A : t.Field → ℂ} (h : F.IsFullyDressedFormOf π c bs a hG κ₀ A) (hS : S ⊆ F.groups)
    (hc : ∀ W ∈ F.madeGroups, W ∉ S → F.subtracted W = 0)
    (hzero : ∀ x, t.integrand x ≠ 0 → ∀ W ∈ F.groups, W ∉ S → F.insertionAt a hG x W = 0) :
    (F.keepGroups S).IsFullyDressedFormOf π c bs a hG κ₀ A where
  isFullyDressed := isFullyDressed_keepGroups h.isFullyDressed hS hc
  value_eq x hx :=
    (h.value_eq x hx).trans (F.value_keepGroups S π a hG hS hc (hzero x hx) κ₀).symm

/-- Under the deletion hypotheses of `IsFullyDressedFormOf.keepGroups`, the restricted form
of the same function keeps the endpoint exponent of [WL] `sec:assembly`. -/
theorem FullDressedLoopForm.IsEndpointFormOf.keepGroups {N : ℕ} {G : GaugeGroup N}
    {C : CubeSystem} {k : ℕ} {t : CoreTerm C G k} {κ : Type*} [DecidableEq κ] [Fintype κ]
    {γ : κ → List (Bond C.size)} {d : κ → ℕ} {F : FullDressedLoopForm t γ (d := d)}
    {S : Set (TermGroup C γ t.label.ord_le)} {Λ : ℝ} {π : ∀ i, UnitaryRep G (d i)}
    {c : DressedLoopConstants Λ} {bs : ℕ → DressedLoopBounds} {a : ℂ} {hG : G.LieInput} {κ₀ : ℂ}
    {A : t.Field → ℂ} (h : F.IsEndpointFormOf π c bs a hG κ₀ A) (hS : S ⊆ F.groups)
    (hc : ∀ W ∈ F.madeGroups, W ∉ S → F.subtracted W = 0)
    (hzero : ∀ x, t.integrand x ≠ 0 → ∀ W ∈ F.groups, W ∉ S → F.insertionAt a hG x W = 0) :
    (F.keepGroups S).IsEndpointFormOf π c bs a hG κ₀ A :=
  ⟨h.toIsFullyDressedFormOf.keepGroups hS hc hzero,
    F.hasProductionTheta_keepGroups S hS h.hasProductionTheta⟩

namespace PreCouplingConstants

variable {N L : ℕ} [NeZero N] [NeZero L] {G : GaugeGroup N} [CompactSpace G.carrier]
  (C : PreCouplingConstants L) (hC : C.toConstructionExponents.IsStageZero)
  (P : ZeroCouplingSetting G L) (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants)
  {Λ : ℝ} (c₀ : DressedLoopConstants Λ)
include hC

/-- **The insertions on the support are bounded by the recorded sizes** ([WL]
`def:dressed-loop`(iii),(vii), `lem:space-inclusion`(i)): for fixed rates `c₀` and small `g`,
uniformly in the amplitudes of the constants `c`, the run, the step, the ensemble and the loops, a
form in the strong class on a term without large-field regions satisfies `‖Y_W‖ ≤ S_W` for its
groups, at every field at which the integrand of the term does not vanish.  There the background
`U` with its current lies in `𝒮_k(U)`, which restricts to the domain of the production of `W`. -/
theorem eventually_enorm_insertionAt_le_madeSize :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (hg : C.IsSmallCoupling g)
      (c : DressedRunConstants Λ C.A₁ C.p₀) (_ : c.toDressedLoopConstants = c₀)
      (Z : (C.toParameterConstants g hg).ChainRunSetting G P eMc O Hc) (j : ℕ)
      (E : Ensemble (Z.setting.cubeSystem.cellNum j) G) {κ : Type*} [DecidableEq κ] [Fintype κ]
      {d : κ → ℕ} (π : ∀ i, UnitaryRep G (d i)) (k : ℕ) (hk : k ≤ Z.k) (i : (Z.density k hk).Index),
      ((Z.density k hk).term i).label.NoLargeFields →
      ∀ (γ : κ → List (Bond Z.scales.size))
        (F : FullDressedLoopForm ((Z.density k hk).term i) γ (d := d)),
      F.IsFullyDressed π c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E)
        (Z.scales.spacing 0) Z.runData.c.hG →
      ∀ x, ((Z.density k hk).term i).integrand x ≠ 0 → ∀ W ∈ F.groups,
        ‖F.insertionAt (Z.scales.spacing 0) Z.runData.c.hG x W‖ₑ ≤ F.madeSize W := by
  filter_upwards [C.eventually_ofCurrent_mem_stepNbhd hC P eMc O Hc c₀.cf_pos c₀.cF_pos c₀.βd]
    with g hmem hg c hc Z j E κ _ _ d π k hk i hi γ F hF x hx W hW
  subst hc
  -- a group of the step `k` was made at a step `j(W) ≤ k`, so that `k ≥ 1`
  let z : Z.TermField := ⟨k, hk, Nat.one_le_of_lt W.1.isLt, i, x, hx⟩
  have hU := hF.mem_realConf_of_integrand_ne_zero hi le_rfl hx
  exact ParameterConstants.TubeSetting.enorm_insertion_restrict_le_madeSize hF hi hC.q₀_pos.le
    le_rfl hk hU (hmem hg Z z hi Z.runData.c.hG univ) hW (subset_univ _)

/-- **A form with countably many groups on a flat term** ([WL] `eq:dressed-loop`,
`eq:production-clause`): for fixed rates `c₀` and small `g`, uniformly in the amplitudes of the
constants `c`, the run, the step, the ensemble and the loops, let `F` be a fully dressed form of a
function `A` on a term without large-field regions.  Its restriction to the groups of recorded size
`S_W ≠ 0` has countably many groups, its regular groups are regular groups of `F` with the same
data, and it is a fully dressed form of `A` with the same constants, bounds and normalisation.  The
term may have empty support. -/
theorem eventually_countable_and_isFullyDressedFormOf_keepGroups :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (hg : C.IsSmallCoupling g)
      (c : DressedRunConstants Λ C.A₁ C.p₀) (_ : c.toDressedLoopConstants = c₀)
      (Z : (C.toParameterConstants g hg).ChainRunSetting G P eMc O Hc) (j : ℕ)
      (E : Ensemble (Z.setting.cubeSystem.cellNum j) G) {κ : Type*} [DecidableEq κ] [Fintype κ]
      {d : κ → ℕ} (π : ∀ i, UnitaryRep G (d i)) (k : ℕ) (hk : k ≤ Z.k) (i : (Z.density k hk).Index),
      ((Z.density k hk).term i).label.NoLargeFields →
      ∀ (γ : κ → List (Bond Z.scales.size))
        (F : FullDressedLoopForm ((Z.density k hk).term i) γ (d := d)) (κ₀ : ℂ)
        (A : ((Z.density k hk).term i).Field → ℂ),
      F.IsFullyDressedFormOf π c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E)
        (Z.scales.spacing 0) Z.runData.c.hG κ₀ A →
      {W | W ∈ F.groups ∧ F.madeSize W ≠ 0}.Countable ∧
        (F.keepGroups {W | W ∈ F.groups ∧ F.madeSize W ≠ 0}).RegularPartIn F ∧
        (F.keepGroups {W | W ∈ F.groups ∧ F.madeSize W ≠ 0}).IsFullyDressedFormOf π
          c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E) (Z.scales.spacing 0)
          Z.runData.c.hG κ₀ A := by
  filter_upwards [C.eventually_enorm_insertionAt_le_madeSize hC P eMc O Hc c₀]
    with g hle hg c hc Z j E κ _ _ d π k hk i hi γ F κ₀ A hF
  have hF' := hF.isFullyDressed
  have hS : {W | W ∈ F.groups ∧ F.madeSize W ≠ 0} ⊆ F.groups := fun _ h ↦ h.1
  have hsize : ∀ W ∈ F.groups, W ∉ {W | W ∈ F.groups ∧ F.madeSize W ≠ 0} → F.madeSize W = 0 :=
    fun W hW h ↦ not_not.1 fun h0 ↦ h ⟨hW, h0⟩
  refine ⟨hF'.countable_nonzero_madeSize hi, F.regularPartIn_keepGroups _ hS,
    hF.keepGroups hS (fun W hW h ↦ ?_) fun x hx W hW h ↦ ?_⟩
  · have hW' := F.madeGroups_subset hW
    exact eNorm_eq_zero.1 (le_zero_iff.1 (hsize W hW' h ▸ hF'.enorm_subtracted_le_madeSize hW'))
  · exact eNorm_eq_zero.1
      (le_zero_iff.1 (hsize W hW h ▸ hle hg c hc Z j E π k hk i hi γ F hF' x hx W hW))

/-- On a flat term at small coupling, deleting the groups of recorded size zero preserves
the endpoint of [WL] `sec:assembly` as well as the value on the support. The remaining groups
are countable by `eq:production-clause`. The restricted form satisfies `RegularPartIn F`, so
its regular groups are regular groups of `F` with the same data. -/
theorem eventually_countable_and_isEndpointFormOf_keepGroups :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (hg : C.IsSmallCoupling g)
      (c : DressedRunConstants Λ C.A₁ C.p₀) (_ : c.toDressedLoopConstants = c₀)
      (Z : (C.toParameterConstants g hg).ChainRunSetting G P eMc O Hc) (j : ℕ)
      (E : Ensemble (Z.setting.cubeSystem.cellNum j) G) {κ : Type*} [DecidableEq κ] [Fintype κ]
      {d : κ → ℕ} (π : ∀ i, UnitaryRep G (d i)) (k : ℕ) (hk : k ≤ Z.k) (i : (Z.density k hk).Index),
      ((Z.density k hk).term i).label.NoLargeFields →
      ∀ (γ : κ → List (Bond Z.scales.size))
        (F : FullDressedLoopForm ((Z.density k hk).term i) γ (d := d)) (κ₀ : ℂ)
        (A : ((Z.density k hk).term i).Field → ℂ),
      F.IsEndpointFormOf π c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E)
        (Z.scales.spacing 0) Z.runData.c.hG κ₀ A →
      {W | W ∈ F.groups ∧ F.madeSize W ≠ 0}.Countable ∧
        (F.keepGroups {W | W ∈ F.groups ∧ F.madeSize W ≠ 0}).RegularPartIn F ∧
        (F.keepGroups {W | W ∈ F.groups ∧ F.madeSize W ≠ 0}).IsEndpointFormOf π
          c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E) (Z.scales.spacing 0)
          Z.runData.c.hG κ₀ A := by
  filter_upwards [C.eventually_countable_and_isFullyDressedFormOf_keepGroups hC P eMc O Hc c₀]
    with g h hg c hc Z j E κ _ _ d π k hk i hi γ F κ₀ A hF
  obtain ⟨hcount, hreg, hval⟩ := h hg c hc Z j E π k hk i hi γ F κ₀ A hF.toIsFullyDressedFormOf
  exact ⟨hcount, hreg, hval,
    F.hasProductionTheta_keepGroups _ (fun _ hW ↦ hW.1) hF.hasProductionTheta⟩

end PreCouplingConstants

end CoreLean.WilsonLoop
