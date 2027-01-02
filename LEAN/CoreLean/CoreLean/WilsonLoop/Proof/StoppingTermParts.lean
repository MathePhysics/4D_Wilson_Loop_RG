module

public import CoreLean.WilsonLoop.Proof.ConstructionEstimates
public import CoreLean.WilsonLoop.Proof.LargeFieldTermStopping

/-!
# The bounds of the terms at the stopping step: the term `ℓ₀` and the terms with large fields

The two parts of [WL] `lem:term-bound` ("The term `ℓ₀`" and "The other terms" of its proof), each
for every construction of [WL] with the densities of the Core, at constants beyond a threshold and a
small bound `γ_♯` (`ForallWLConstantsBeyond`, `ZeroCouplingSetting.ForallWLConstructionsBelow`).
`exists_eventually_hasStoppingTermBounds_of_hasDensities` (`Proof/StoppingTermSteps.lean`) is proved
from them.

## Main statements

* `eventually_hasTrivialTermBounds_of_hasDensities`: the bounds on `ℓ₀` with the quantities of
  `eq:nonvanishing-quantities`, and the bound of the leading words of `prop:nonvanishing`, proved in
  `Proof/TrivialTermBounds.lean` from `cor:dressed-every-step`. It rests on the open regrouping
  cases of `thm:inductive-step` in the strong class at one new term
  (`ParameterConstants.TubeSetting.exists_regroupingCases`).
* `exists_eventually_hasLargeFieldTermBounds_of_hasDensities`: `eq:term-bound` on the terms
  `ℓ ≠ ℓ₀`, with the constant `C_w = C_fam + 1` of the attached weights, proved in
  `Proof/LargeFieldTermStopping.lean`.  It rests, besides `thm:inductive-step`, on
  `eq:attached-condition` through the stopping step
  (`ZeroCouplingSetting.WLConstruction.exists_attachedConditionAtStopping`, proved) and on the
  bound of the regular groups summed over the traversals of the stopping step
  (`ParameterConstants.ChainRunSetting.exists_regularInsertionTotal_stoppingIndex_le`, proved in
  `Proof/InsertionTotalRate.lean`).

## Implementation notes

* **`C_w` does not depend on the ensemble.**  In `eq:attached-weight`, `C_w = C_fam + 1` with the
  constant `C_fam = C_*` of `eq:carry-product` (Supplement `S-eq:carry-bound`), which is built from
  the constants of the class of the dressed loops.  We read [WL] so that `C_*` does not depend on
  `c_𝒞`, which enters only through the smallness of `γ_q`: `C_w` is therefore chosen after the
  constants of the construction and before the bound `γ_♯(c_𝒞)`.
* Neither part asks more than `lem:term-bound` with `eq:nonvanishing-quantities`.  The bound on the
  terms with large fields follows from `HasStoppingTermBounds`, as the loops of the terms do not
  depend on the data of the form on `ℓ₀`.

## References

* [WL] `lem:term-bound`, `eq:term-bound`, `eq:attached-weight`, `eq:attached-condition`,
  `eq:carry-product`, `cor:remainder-sum`, `eq:insertion-total`, `eq:nonvanishing-quantities`,
  `cor:background-stopping`, `lem:flat-holonomy`, `prop:nonvanishing`.
* Supplement `S-eq:carry-bound`, `S-prop:attached`.
-/

@[expose] public section

open scoped NNReal Topology

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

open ParameterConstants.TubeSetting

/-- [WL] `lem:term-bound` for the trivial term under the density assumptions of the step. -/
theorem ZeroCouplingSetting.forallWLConstructionsBelow_hasTrivialTermBounds_of_step
    {G : GaugeGroup N}
    [NeZero N] [CompactSpace G.carrier] {L : ℕ} [NeZero L]
    (P : ZeroCouplingSetting G L)
    (T : TermConstants) (C : PreCouplingConstants L) (hC : C.toConstructionExponents.IsStageZero)
    (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) {Λstar : ℝ}
    (hΛ : 2 ≤ Λstar) (hL : blockingThreshold Λstar ≤ L)
    (J : DensityConstructionConstants → Prop) (I : FixedNumbers → Prop)
    (hs : NewLoopFor C P eMc O Hc Λstar J I) :
    P.ForallWLConstructionsBelow T C eMc O Hc
      (fun w ↦ (∀ K, J K → w.HasDensities K) ∧ ∀ p, I p → w.HasFixedNumbers p)
      (·.HasTrivialTermBounds Λstar) := by
  obtain ⟨γs, hγs⟩ :=
    forallWLConstructionsBelow_isDressedAtStopping_of_step P T C hC eMc O Hc hΛ hL J I hs
  refine ⟨γs, hγs.mono fun γ h w hw hwγ hd ↦ ?_⟩
  obtain ⟨c, hmono, hc⟩ := h w hw hwγ hd
  refine hc.hasTrivialTermBounds ?_ (zero_lt_two.trans_le hΛ) hmono
  obtain ⟨hγ, hPC⟩ := hw.exists_PC_eq
  rw [hPC]
  exact hC

/-- **[WL] `lem:term-bound` on the term `ℓ₀` for every construction** with given constants of
stage 0, a small bound `γ_♯` and a small `γ`, for `Λ_* ≥ 2` and `L ≥ L₀(Λ_*)`
(`ZeroCouplingSetting.WLConstruction.HasTrivialTermBounds`).

No property of the densities is assumed.  What the bounds rest on is that the loops of the terms of
the stopping step are dressed loops of the class ([WL] `cor:dressed-every-step`), which is the
field `isEnsembleDressedAt` of `ZeroCouplingSetting.WLConstruction.IsDressedAtStopping`.  Every
construction with these constants has it by `forallWLConstructionsBelow_isDressedAtStopping`, which
requires the open unrestricted step `exists_isFullyDressedLoop_newLoop`. -/
theorem ZeroCouplingSetting.forallWLConstructionsBelow_hasTrivialTermBounds {G : GaugeGroup N}
    [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] {L : ℕ} [NeZero L]
    (P : ZeroCouplingSetting G L)
    (T : TermConstants) (C : PreCouplingConstants L) (hC : C.toConstructionExponents.IsStageZero)
    (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) {Λstar : ℝ}
    (hΛ : 2 ≤ Λstar) (hL : blockingThreshold Λstar ≤ L) :
    P.ForallWLConstructionsBelow T C eMc O Hc (fun _ ↦ True) (·.HasTrivialTermBounds Λstar) :=
  (forallWLConstructionsBelow_hasTrivialTermBounds_of_step P T C hC eMc O Hc hΛ hL _ _
    (newLoopFor_of_unrestricted C hC P eMc O Hc Λstar hΛ hL)).mono_left
      fun _ _ ↦ ⟨fun _ hf ↦ hf.elim, fun _ hf ↦ hf.elim⟩

/-- **[WL] `lem:term-bound` on the term `ℓ₀`, with the quantities of `eq:nonvanishing-quantities`
and the bound of the leading words, for every construction with the densities of the Core.** For a
simple group, every `Λ_* ≥ 2`, every `L ≥ L₀(Λ_*)` and every large `K_m` there is a threshold of the
constants such that, for every `a_⋆ > 0`, every construction of [WL] at constants with the
conditions of [WL] beyond it, a small bound `γ_♯`, a small `γ`, the densities of the Core and the
numbers `K_m`, `a_⋆` of its run data (`ZeroCouplingSetting.WLConstruction.HasFixedNumbers`, assumed
here) has the bounds on `ℓ₀` at the stopping step
(`ZeroCouplingSetting.WLConstruction.HasTrivialTermBounds`): `|E_const| ≤ B_E(𝒞)`, the sum over the
nonempty families at most `e^{I} - 1`, and, for loops of small diameter with `h_y(ḡ) P_q(Cᵢ)² ≤
m_G`, the leading words within `∑ᵢ c_{πᵢ} h_y(ḡ) P_q(Cᵢ)²` of one.

The number `I` is `I_*(𝒞) + 2 B_E(𝒞)` where [WL] has `I_*(𝒞)`, because several terms of the density
can carry the label of `ℓ₀`, each with a constant of its own (`HasTrivialTermBounds`).  The order of
the constants is that of `ForallFixedNumbersBeyond`.

Use `exists_isFullyDressedLoop_newLoop_beyond` with the construction's densities to obtain
dressed loops at stopping (`cor:dressed-every-step`). -/
theorem eventually_hasTrivialTermBounds_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (Λstar : ℝ) (L : ℕ)
    [NeZero L] (hΛ : 2 ≤ Λstar) (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallFixedNumbersBeyond G L fun P T C eMc O Hc K p ↦
      P.ForallWLConstructionsBelow T C eMc O Hc
        (fun w ↦ w.HasDensities K ∧ w.HasFixedNumbers p)
        (·.HasTrivialTermBounds Λstar) := by
  have := hsimple.neZero
  refine (exists_isFullyDressedLoop_newLoop_beyond (G := G) Λstar hΛ hL).mono
    fun P T C e O H K p _ ⟨hC, hs⟩ ↦ ?_
  exact (P.forallWLConstructionsBelow_hasTrivialTermBounds_of_step
    T C hC e O H hΛ hL _ _ hs).mono_left
    fun _ hw ↦ ⟨fun _ hB ↦ hB.symm ▸ hw.1, fun _ hp ↦ hp.symm ▸ hw.2⟩

/-- **[WL] `lem:term-bound` on the terms with large fields, for every construction with the
densities of the Core** (`eq:term-bound` for `ℓ ≠ ℓ₀`, with the weights of `eq:attached-weight`).
For a simple group, every `Λ_* ≥ 2`, every `L ≥ L₀(Λ_*)` and every large `K_m` there is a threshold
of the constants such that for all constants with the conditions of [WL] beyond it and every
`a_⋆ > 0` there is a constant `C_w ≥ 1` such that every construction of [WL] with these constants, a
small bound `γ_♯`, a small `γ`, the densities of the Core and the numbers `K_m`, `a_⋆` of its run
data (`ZeroCouplingSetting.WLConstruction.HasFixedNumbers`, assumed here) has
`|Ŵ_ℓ| ≤ e^{B_E(𝒞) + I_*(𝒞)} ∏_{X ∈ Z(ℓ)} e^{C_w P(X)}` on the support
of every term `ℓ ≠ ℓ₀` at the stopping step
(`ZeroCouplingSetting.WLConstruction.HasLargeFieldTermBounds`).

In [WL], `C_w = C_fam + 1`. The sum over the compatible attached families is at most `e^{C_fam ∑_X
P(X)}` (`eq:carry-product`), and the local terms of the exponent cost at most `∑_X P(X)`
(`eq:attached-condition`), which is the `1`. `C_fam` is the constant `C_*` of Supplement
`S-eq:carry-bound`, a constant of the class (`DressedLoopConstants.Cfam`); `c_𝒞` enters only
through the smallness of `γ_q`, so that `C_w` is chosen before `γ_♯(c_𝒞)` and is the same for all
ensembles (`ZeroCouplingSetting.exists_forallWLConstructionsBelow_hasLargeFieldTermBounds_of_step`).
The class contains `eq:carry-product` and the cost of the local terms per cube, and
gives the bound of the regular groups with the constants of `ℓ₀` (`prop:old-regions`(ii),
`DressedLoopForm.IsDressed.ordinaryInsertionWeight_le`); the proof rests on
`eq:attached-condition` (`WLConstruction.exists_attachedConditionAtStopping`, proved) and the sum
of the latter bounds over the traversals of the stopping step
(`ParameterConstants.ChainRunSetting.exists_regularInsertionTotal_stoppingIndex_le`, proved).

As on the trivial term, apply the step at the density constants of the construction,
using its block threshold at the chosen word rate.  The order of the constants is that of
`ForallFixedNumbersBeyond`. -/
theorem exists_eventually_hasLargeFieldTermBounds_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (Λstar : ℝ) (L : ℕ)
    [NeZero L] (hΛ : 2 ≤ Λstar) (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallFixedNumbersBeyond G L fun P T C eMc O Hc K p ↦
      ∃ Cw : ℝ, 1 ≤ Cw ∧ P.ForallWLConstructionsBelow T C eMc O Hc
        (fun w ↦ w.HasDensities K ∧ w.HasFixedNumbers p)
        (·.HasLargeFieldTermBounds Λstar Cw) := by
  have := hsimple.neZero
  refine (exists_isFullyDressedLoop_newLoop_beyond (G := G) Λstar hΛ hL).mono
    fun P T C e O H K p _ ⟨hC, hs⟩ ↦ ?_
  exact (P.exists_forallWLConstructionsBelow_hasLargeFieldTermBounds_of_step
    T C hC e O H hΛ hL _ _ hs).imp
    fun _ h ↦ ⟨h.1, h.2.mono_left fun _ hw ↦
      ⟨fun _ hB ↦ hB.symm ▸ hw.1, fun _ hp ↦ hp.symm ▸ hw.2⟩⟩

end WilsonLoop

end CoreLean
