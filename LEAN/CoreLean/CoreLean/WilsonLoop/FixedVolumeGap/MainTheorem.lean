module

public import CoreLean.WilsonLoop.FixedVolumeGap.Commutator
public import CoreLean.WilsonLoop.FixedVolumeGap.FluxInvariance
public import CoreLean.WilsonLoop.FixedVolumeGap.FluxUnique
public import CoreLean.WilsonLoop.FixedVolumeGap.Statement
public import CoreLean.WilsonLoop.GaugeGroup.Infinite
public import CoreLean.WilsonLoop.MainTheorem

/-!
# The mass gap at fixed spatial volume for the construction of [WL]

The headline `CoreLean.WilsonLoop.boundAndLimit_fixedVolumeGap`: for the construction of [WL]
(`RGConstruction.IsWLConstruction`), the conclusions of [WL] Theorem 1.5 (`BoundAndLimit`,
`Nonvanishing`, as in `CoreLean.WilsonLoop.boundAndLimit`) and the mass gap at fixed spatial volume
of [FV] `thm:main` (upstream's `drafts/FINITE_VOLUME_MASS_GAP.tex`, fv:56–66), with its magnetic
clause (`RGConstruction.FixedVolumeGap`), hold together.

## The proof tree

[FV] proves its theorem "for the tuning of [W]": its estimates use the densities and the two-run
comparisons of the construction of [WL] on rectangular tori, and they hold for the constructions
which the proof of [WL] provides, at the settings of `ZeroCouplingSetting.wlRegime` and small `γ`.
The five results of [FV] on the cutoff theory are therefore stated as properties which the
constructions of [WL] can be taken to have (`WLConstructionsAdmit`): given constructions with a
property `Q` which implies what the result uses, there are constructions with `Q` and the result.
Since `Q` is arbitrary and sees the whole construction, this is the universal statement: every
construction of [WL] (`RGConstruction.IsWLConstruction`) at fixed constants and small `γ`, of a
family which exists for all small `γ`, which has what the result uses has the result (see
`WLConstructionsAdmit`).  It holds if `RGConstruction.IsWLConstruction` determines the tuning of
[W] as far as the estimates of [FV] use it, which is not yet checked: the five leaves are tentative
in that respect.

* `wlConstructionsAdmit_heatTraceBounded` — [FV] `lem:trace` (needs [I] and the pressure of the
  lattice theory on rectangles);
* `wlConstructionsAdmit_singularValuesConvergeL1` — [FV] `prop:cutoff` (needs [FV]
  `prop:rectangles`, the extension of the density estimates of [WL] to rectangular tori, and
  `lem:trace`);
* `wlConstructionsAdmit_limitSingularValues_pos` — [FV] `prop:squares` (needs [I] and
  `eq:interval`, which bounds the interval operators by the uniform bound of [WL] Theorem 1.5:
  this is where `BoundAndLimit` enters);
* `wlConstructionsAdmit_limitSingularValues_one_lt` — [FV] `sec:strict`, `eq:T13` (needs the
  magnetic sectors of [FV] §§4–10 and [I]);
* `wlConstructionsAdmit_magneticSectors` — the magnetic clause of [FV] `thm:main` (§4, §6
  "The first two levels in each class", `sec:strict`; needs the universal cover of `G`,
  `lem:sparse`, `lem:correction` and [I]);
* `wlConstructionsAdmit_magneticCommutatorsVanish` — [FV]'s commutator estimate (fv:278), proved
  from the linear growth of the bare couplings (`magneticCommutatorsVanish_of_le`); its open
  inputs are `lem:sparse` (`exists_torusGibbs_forall_isMarked_le`, needs [I]), the existence half
  of `lem:correction` (`UniversalCover.fluxClasses_nonempty_of_isSparse`,
  `UniversalCover.fluxClasses_slice_nonempty_of_isSparse`) and the transfer-matrix identity of
  fv:278 (`hilbertSchmidtNormSq_commutator_projection_halfPeriodTransfer`).

They are chained with the construction of [WL] (`exists_isWLConstruction_boundAndLimit_of_window`)
in `boundAndLimit_fixedVolumeGap`, and `FixedVolumeGapAt.of_inputs` assembles the conclusion by
functional analysis.
-/

@[expose] public section

open Filter

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} (G : GaugeGroup N) [CompactSpace G.carrier]

/-- **The constructions of [WL] admit the property `X` given `Y`**: at the settings `P` of
`ZeroCouplingSetting.wlRegime` (eventually), for all constants `T` of the terms, every window
constant `C_W` and every property `Q` of the constructions of [WL] at `P` which implies `Y`, if
there are constructions of [WL] with `Q` for all small `γ`
(`ZeroCouplingSetting.ExistsWLConstruction`), then there are constructions with `Q` and `X`.
This is the form in which a result of [FV] "for the tuning of [W]" is a property of the
constructions of [WL]: the estimates which prove it hold for the constructions which the proof of
[WL] provides.

**It is a universal statement** (`wlConstructionsAdmit_iff`).  Since `Q` is arbitrary and sees
the whole construction, the predicate is equivalent to: for every choice of the constants `C`
(with the stage 0 inequalities), `M_c`, `O`, `Hc` and `γ_♯` for which constructions of [WL] with
`Y` exist at all small `γ`, every construction at `P` with these constants at every small `γ`
which has `Y` has `X` (the hypothesis of `ZeroCouplingSetting.WLConstructionsAt.and_of_eventually`).
One direction is `and_of_eventually`; for the other, if constructions with `Y` and without `X`
existed at arbitrarily small `γ`, the property `Q` "these constants, `Y`, and not `X` if a
construction with the same constants, `Y` and without `X` exists" would contradict the predicate
(a construction records `C` and `γ` in its constants `w.PC`).  So the six leaves below assert `X`
of every construction of [WL] with `Y`, and `X` depends only on the bare couplings
`rg.bareCoupling`.  This is true if `RGConstruction.IsWLConstruction` determines the tuning of [W]
as far as the estimates of [FV] use it (tentative: not yet checked against [FV]
`prop:rectangles`). -/
def WLConstructionsAdmit [NeZero N] (L : ℕ) [NeZero L] (Y X : RGConstruction G L → Prop) : Prop :=
  ∀ᶠ P in ZeroCouplingSetting.wlRegime G L, ∀ (T : TermConstants) (CW : ℝ)
    (Q : P.WLConstruction T → Prop), (∀ w, Q w → Y w.rg) →
      P.ExistsWLConstruction T CW Q → P.ExistsWLConstruction T CW fun w ↦ Q w ∧ X w.rg

open scoped Topology in
/-- **`WLConstructionsAdmit` is a universal statement** (the argument of its docstring): `Y`
admits `X` exactly when, at the settings `P` of `ZeroCouplingSetting.wlRegime` (eventually), for
all constants `T`, `C` (with the stage 0 inequalities), `M_c`, `O`, `Hc` and `γ_♯` for which
constructions of [WL] with `Y` exist at all small `γ`, every construction at `P` with these
constants at every small `γ` which has `Y` has `X`.  For the converse, the property `Q` "the
constants are these, `Y`, and not `X` if a construction with the same constants, `Y` and not `X`
exists" is admitted at every `γ`; a construction records `C` and `γ` in its constants `w.PC`. -/
theorem wlConstructionsAdmit_iff [NeZero N] {L : ℕ} [NeZero L] {Y X : RGConstruction G L → Prop} :
    WLConstructionsAdmit G L Y X ↔ ∀ᶠ P in ZeroCouplingSetting.wlRegime G L,
      ∀ (T : TermConstants) (C : PreCouplingConstants L) (eMc : ℕ) (O : OldTestsConstants)
        (Hc : HistoryPlaquetteConstants) (γs : StoppingCouplingBound),
        C.toConstructionExponents.IsStageZero →
        P.WLConstructionsAt T C eMc O Hc γs (fun w ↦ Y w.rg) →
        ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ w : P.WLConstruction T, w.HasConstants C eMc O Hc γ →
          w.γsharp = γs → Y w.rg → X w.rg := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h] with P hP T C eMc O Hc γs hst hY
    by_contra hne
    -- a construction with these constants, `Y`, and not `X` if a construction with the same
    -- constants, `Y` and not `X` exists
    let Q : P.WLConstruction T → Prop := fun w ↦ (∃ γ, w.HasConstants C eMc O Hc γ) ∧
      w.γsharp = γs ∧ Y w.rg ∧ (¬ X w.rg ∨ ∀ w' : P.WLConstruction T, w'.PC = w.PC →
        w'.eMc = eMc → w'.O = O → w'.Hc = Hc → w'.γsharp = γs → Y w'.rg → X w'.rg)
    have hQ : P.ExistsWLConstruction T C.CW Q := by
      refine ⟨C, eMc, O, Hc, γs, rfl, hst, ?_⟩
      filter_upwards [hY] with γ ⟨w, hw, hws, hYw⟩
      by_cases hbad : ∃ w' : P.WLConstruction T, w'.HasConstants C eMc O Hc γ ∧
          w'.γsharp = γs ∧ Y w'.rg ∧ ¬ X w'.rg
      · obtain ⟨w', hw', hws', hY', hX'⟩ := hbad
        exact ⟨w', hw', hws', ⟨γ, hw'⟩, hws', hY', Or.inl hX'⟩
      · refine ⟨w, hw, hws, ⟨γ, hw⟩, hws, hYw, Or.inr fun w' hPC heMc hO hHc hγs hY' ↦ ?_⟩
        by_contra hX'
        obtain ⟨hγ, hPCw⟩ := hw.exists_PC_eq
        exact hbad ⟨w', ⟨⟨hγ, hPC.trans hPCw⟩, heMc, hO, hHc⟩, hγs, hY', hX'⟩
    obtain ⟨C', eMc', O', Hc', γs', -, -, hC'⟩ := hP T C.CW Q (fun w hw ↦ hw.2.2.1) hQ
    obtain ⟨γ, hbad, w, hw, -, ⟨⟨γ₁, hw₁⟩, -, -, hor⟩, hX⟩ :=
      (Filter.not_eventually.1 hne).and_eventually hC' |>.exists
    push Not at hbad
    obtain ⟨w', hw', hws', hY', hX'⟩ := hbad
    obtain ⟨hγ, hPC⟩ := hw.exists_PC_eq
    obtain ⟨hγ₁, hPC₁⟩ := hw₁.exists_PC_eq
    obtain ⟨hγ', hPC'⟩ := hw'.exists_PC_eq
    have hγγ₁ : γ = γ₁ := by
      simpa using congrArg ParameterConstants.γ (hPC.symm.trans hPC₁)
    subst hγγ₁
    refine hX' (hor.resolve_left (not_not.2 hX) w' (hPC'.trans hPC₁.symm) hw'.eMc_eq hw'.O_eq
      hw'.Hc_eq hws' hY')
  · filter_upwards [h] with P hP T CW Q hQY ⟨C, eMc, O, Hc, γs, hCW, hst, hC⟩
    exact ⟨C, eMc, O, Hc, γs, hCW, hst, hC.and_of_eventually
      ((hP T C eMc O Hc γs hst (hC.mono fun w hw ↦ hQY w hw)).mono
        fun γ hγ w hw hws hQw ↦ hγ w hw hws (hQY w hQw))⟩

/-- **A property implied by `Y` is admitted given `Y`**: if every RG construction with `Y` has `X`,
then the constructions of [WL] admit `X` given `Y`. -/
theorem wlConstructionsAdmit_of_forall [NeZero N] {L : ℕ} [NeZero L]
    {Y X : RGConstruction G L → Prop} (h : ∀ rg, Y rg → X rg) : WLConstructionsAdmit G L Y X :=
  .of_forall fun _ _ _ _ hQY hE ↦ hE.mono fun w hw ↦ ⟨hw, h _ (hQY w hw)⟩

section Predicates

variable {G} {L : ℕ} [NeZero L]

/-- [FV] `lem:trace` for the bare couplings of `rg` at every `ḡ ∈ (0, γ₀]`, `m_T` and `u > 0`. -/
def RGConstruction.HeatTraceBounded (rg : RGConstruction G L) : Prop :=
  rg.AtTunings fun mT β ↦ ∀ u : ℝ, 0 < u → WilsonLoop.HeatTraceBounded G L mT u β

/-- [FV] `prop:cutoff` for the bare couplings of `rg` at every `ḡ ∈ (0, γ₀]` and `m_T`. -/
def RGConstruction.SingularValuesConvergeL1 (rg : RGConstruction G L) : Prop :=
  rg.AtTunings fun mT β ↦ WilsonLoop.SingularValuesConvergeL1 G L mT β

/-- [FV] `prop:squares` for the bare couplings of `rg`: all the limiting singular values are
positive, that is all the limiting energies are finite.  The limiting singular values are
`limUnder` of the cutoff ones; this is meant under `RGConstruction.SingularValuesConvergeL1`, which
the leaf `wlConstructionsAdmit_limitSingularValues_pos` assumes. -/
def RGConstruction.LimitLevelsFinite (rg : RGConstruction G L) : Prop :=
  rg.AtTunings fun mT β ↦ ∀ i, 0 < limitSingularValues G L mT β i

/-- [FV] `sec:strict`, `eq:T13`, for the bare couplings of `rg`: `b_1 < b_0`, that is the vacuum is
simple and `m_R > 0`.  As `RGConstruction.LimitLevelsFinite`, this is meant under
`RGConstruction.SingularValuesConvergeL1`. -/
def RGConstruction.LimitVacuumGap (rg : RGConstruction G L) : Prop :=
  rg.AtTunings fun mT β ↦ limitSingularValues G L mT β 1 < limitSingularValues G L mT β 0

/-- The magnetic clause of [FV] `thm:main` (`MagneticSectorsAt`) for the bare couplings of `rg` at
every `ḡ ∈ (0, γ₀]`, `m_T` and `u > 0`. -/
def RGConstruction.MagneticSectors (rg : RGConstruction G L) : Prop :=
  rg.AtTunings fun mT β ↦ ∀ u : ℝ, 0 < u → MagneticSectorsAt G L mT u β

/-- [FV]'s commutator estimate `‖[P_{m,K}, B_K]‖_HS = o(1)` (`MagneticCommutatorsVanish`, fv:278)
for the bare couplings of `rg` at every `ḡ ∈ (0, γ₀]` and `m_T`. -/
def RGConstruction.MagneticCommutatorsVanish (rg : RGConstruction G L) : Prop :=
  rg.AtTunings fun mT β ↦ WilsonLoop.MagneticCommutatorsVanish G L mT β

/-- The mass gap at fixed spatial volume from the four results of [FV] on the cutoff theory and
its magnetic clause. -/
theorem RGConstruction.fixedVolumeGap_of {rg : RGConstruction G L} (htr : rg.HeatTraceBounded)
    (hcut : rg.SingularValuesConvergeL1) (hpos : rg.LimitLevelsFinite)
    (hgap : rg.LimitVacuumGap) (hmag : rg.MagneticSectors) : rg.FixedVolumeGap :=
  ((htr.and <| hcut.and <| hpos.and <| hgap.and hmag).and rg.atTunings_nonneg).mono
    fun _ _ ⟨⟨htr, hcut, hpos, hgap, hmag⟩, hβ⟩ _ hu ↦
      ⟨FixedVolumeGapAt.of_inputs hu hβ (htr _ hu) hcut hpos hgap, hmag _ hu⟩

end Predicates

variable {G} [ConnectedSpace G.carrier]

/-- **[FV] `lem:trace`** (fv:87–99): for every `t > 0`, `F_K(t) ≤ C_R(t)` for all late `K`.  The
proof compares `F_K(s)` with the pressures of the cubes `C_s` and `C_R` (monotonicity of the
pressure in each length, by reflection positivity) and bounds their difference by the straight
integration of [I] (ll. 2209–2223, 2249–2262, 2378–2384).  Needs [I]. -/
theorem wlConstructionsAdmit_heatTraceBounded
    (hsimple : G.IsSimple) (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    WLConstructionsAdmit G L (fun rg ↦ BoundAndLimit rg Λstar) RGConstruction.HeatTraceBounded := by
  sorry

/-- **[FV] `prop:cutoff`** (fv:114–151): the lists `b_{·,K}` converge in `ℓ¹` along the full
sequence of cutoffs.  The moments `∑_i b_{i,K}^{2r} = Z_K(Y) / Z_K(C_R)^r` on the rectangles
`Y = (rR, R, R, R)` converge by [FV] `prop:rectangles` (the density estimates of [WL], [C] and [S]
on rectangular tori) and `eq:constant`; the power sums along `r = L^p` recover each `b_i`, and
relative compactness in `ℓ¹` (from `lem:trace`) gives the convergence.  Needs [WL] on rectangles. -/
theorem wlConstructionsAdmit_singularValuesConvergeL1
    (hsimple : G.IsSimple) (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    WLConstructionsAdmit G L (fun rg ↦ BoundAndLimit rg Λstar ∧ rg.HeatTraceBounded)
      RGConstruction.SingularValuesConvergeL1 := by
  sorry

/-- **[FV] `prop:squares`** (fv:180–219), with `prop:cutoff`: every ground vector has spectral
support at arbitrarily large finite energies, so all the ordered limiting energies are finite and
all the limiting singular values are positive.  The interval operators are bounded by
`eq:interval` (fv:170–172), which is the uniform bound of [WL] Theorem 1.5 (`BoundAndLimit`) on
the reflected arrays, with `lem:trace`; the two tests of [I] (ll. 911, 999–1071) do the rest.
Needs [I]. -/
theorem wlConstructionsAdmit_limitSingularValues_pos
    (hsimple : G.IsSimple) (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    WLConstructionsAdmit G L (fun rg ↦ BoundAndLimit rg Λstar ∧ rg.HeatTraceBounded ∧
      rg.SingularValuesConvergeL1) RGConstruction.LimitLevelsFinite := by
  -- [FV] works with the transfer operator on the gauge-invariant functions
  have _ := @transfer_apply_mem_gaugeInvariantL2
  have _ := @transfer_eq_zero_of_mem_orthogonal
  sorry

/-- **[FV] `sec:strict`** (fv:811–849), `eq:T13`: the vacuum is simple and
`m_R ≥ (l₀ R)⁻¹ min (log (1/θ_*), -log (1 - δ) / n) > 0`, that is `b_1 < b_0`.  The proof goes
through the magnetic sectors of [FV] §§4–10: the flux projections (`eq:fluxtrace`), their order
(`eq:order`), the exchange estimate `prop:exchange` and `eq:sectorbound`, and the charged pair
`eq:T12`.  Needs [I] and the universal cover of `G`. -/
theorem wlConstructionsAdmit_limitSingularValues_one_lt
    (hsimple : G.IsSimple) (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    WLConstructionsAdmit G L (fun rg ↦ BoundAndLimit rg Λstar ∧ rg.HeatTraceBounded ∧
      rg.SingularValuesConvergeL1 ∧ rg.LimitLevelsFinite) RGConstruction.LimitVacuumGap := by
  -- the magnetic sectors of [FV] §4 split the gauge-invariant functions
  have _ := @transfer_apply_mem_gaugeInvariantL2
  have _ := @transfer_eq_zero_of_mem_orthogonal
  sorry

omit [ConnectedSpace G.carrier] in
/-- **[FV]'s commutator estimate** (§4, fv:278): `‖[P_{m,K}, B_K]‖²_HS → 0`
(`MagneticCommutatorsVanish`), for the couplings `β_K = g₀(K, ḡ)⁻²` of every construction of [WL].
These grow linearly in `K`, `β_K ≥ ḡ⁻² + b K - C_W` with `b > 0` ([WL] `eq:bare-coupling-window`,
`RGConstruction.CouplingFlow.inWindow`), and `L ≥ 2^52`, so that `magneticCommutatorsVanish_of_le`
applies: closing two half-periods, the square of the norm is the probability under `Pr_{K,C_R}`
that the flux labels of the slices `0` and `R/2` differ
(`hilbertSchmidtNormSq_commutator_projection_halfPeriodTransfer`); they agree on the sparse event
(`FluxLabelling.apply_slice_eq_of_isSparse`, [FV] `lem:correction`), whose probability tends to
one (`exists_tendsto_torusGibbs_not_isSparse`, [FV] `lem:sparse`).  Unlike its siblings, it
needs neither `2 ≤ Λ_*` nor `L` odd. -/
theorem wlConstructionsAdmit_magneticCommutatorsVanish
    (hsimple : G.IsSimple) (Λstar : ℝ) (L : ℕ) [NeZero L] (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    WLConstructionsAdmit G L (fun rg ↦ BoundAndLimit rg Λstar)
      RGConstruction.MagneticCommutatorsVanish := by
  have := hsimple.neZero
  have hL₂ : 2 ≤ L := by
    have h := (two_pow_le_blockingThreshold Λstar).trans hL
    have h2 : (2 : ℝ) ≤ 2 ^ 52 := by norm_num
    exact_mod_cast h2.trans h
  refine wlConstructionsAdmit_of_forall G fun rg hrg gbar hg hg' mT ↦ ?_
  refine magneticCommutatorsVanish_of_le hL₂ rg.constants.b_pos (C := rg.constants.CW) fun K ↦ ?_
  obtain ⟨-, hlow, -⟩ := hrg.1.inWindow hg hg' K
  have h0 : 0 ≤ gbar ^ (-2 : ℤ) := Even.zpow_nonneg (by decide) _
  simp only [RGConstruction.bareBeta, RGConstruction.bareCoupling] at hlow ⊢
  linarith

/-- **The magnetic clause of [FV] `thm:main`** (fv:61–62): on each common extraction of the
magnetic projections every spatial class survives and has a simple lowest state, and only the zero
class attains energy zero (`MagneticSectorsAt`).  [FV] §4 (fv:222–304): the flux labels are read
from the lifts to the universal cover (`GaugeGroup.exists_universalCover`) on the sparse event of
`lem:sparse` with the local corrections of `lem:correction`; the commutator estimate
`‖[P_{m,K}, B_K]‖_HS = o(1)` (`wlConstructionsAdmit_magneticCommutatorsVanish`, a hypothesis here)
and `∑_m P_{m,K} = 1` (`FluxLabelling.finsum_projection`) give the limiting projections, summing
to the identity and commuting with `H_R`, and `eq:fluxtrace`,
`eq:restricted`, `eq:order`.  §6 ("The first two levels in each class", fv:546–593) gives a
simple lowest level in each class with `F_m ≥ 1` (so each class survives; the spatial class is
prescribed by the twisted integral of §5, `sec:twist`), and `sec:strict` (`eq:fluxratio`,
`eq:T13`) gives `E_m^min > 0` for `m ≠ 0`.  Needs [I] and the universal cover of `G`. -/
theorem wlConstructionsAdmit_magneticSectors
    (hsimple : G.IsSimple) (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    WLConstructionsAdmit G L (fun rg ↦ BoundAndLimit rg Λstar ∧ rg.HeatTraceBounded ∧
      rg.SingularValuesConvergeL1 ∧ rg.LimitLevelsFinite ∧ rg.LimitVacuumGap ∧
      rg.MagneticCommutatorsVanish) RGConstruction.MagneticSectors := by
  -- the flux sectors are labelled by the kernel of the universal cover
  have _ := @GaugeGroup.exists_universalCover
  -- the magnetic projections sum to the identity at each cutoff; with the commutator estimate
  -- (the hypothesis `rg.MagneticCommutatorsVanish`) their limits sum to the identity and commute
  -- with `H_R`
  have _ := @FluxLabelling.finsum_projection
  -- the quantifiers of the clause are not vacuous: flux labellings, ordered eigenvectors of the
  -- positive compact `B_K` and extractions exist
  have _ := @FluxLabelling.nonempty
  -- at the tuned couplings `β_K = g₀(K, ḡ)⁻² ≥ 0` (`RGConstruction.atTunings_nonneg`)
  have _ := fun (rg : RGConstruction G L) ↦ rg.atTunings_nonneg.mono
    (Q := fun mT β ↦ ∀ K, ∃ v, (halfPeriodTransfer G L mT β K).IsOrderedEigenvectors v)
    fun mT β hβ K ↦ haveI := hsimple.infinite
      exists_isOrderedEigenvectors_halfPeriodTransfer G L mT β (hβ K)
  have _ := @exists_strictMono_tendsto_projection
  -- the limiting answer does not depend on the choices of the flux cocycles: on the sparse event
  -- the flux class is unique (fv:264, fv:276, [FV] `lem:correction`)
  have _ := @GaugeGroup.UniversalCover.fluxClasses_subsingleton_of_isSparse
  sorry

/-- **Theorem 1.5 of [WL] and the mass gap at fixed spatial volume of [FV]** (`thm:main`, with its
magnetic clause) for the construction of [WL].  For a compact connected group `G ⊂ U(N)` with
simple Lie algebra, every `Λ_* ≥ 2` and every odd `L ≥ L₀(Λ_*)`, at every setting `P` of
`ZeroCouplingSetting.wlRegime` there is a construction of [WL] (`RGConstruction.IsWLConstruction`)
for which the bound and the limit (`BoundAndLimit`), the nonvanishing (`Nonvanishing`), and, for its
tuning `β_K = g₀(K, ḡ)⁻²` at every `ḡ ∈ (0, γ₀]`, every spatial period `R = 2 u L^{m_T}`, the
convergence of the spectrum of the transfer operator in `ℓ¹`, the convergence of each ordered energy
to a finite limit, the trace class heat operators, the simple vacuum with `0 < m_R = E_1 < ∞`,
the correlation bound for all bounded operators, and the magnetic sectors
(`RGConstruction.FixedVolumeGap`) hold.

The construction is that of `CoreLean.WilsonLoop.boundAndLimit`, with the same debts (the
coefficients `β^c` and some numbers of the run data are still free; see `MainTheorem.lean`). -/
theorem boundAndLimit_fixedVolumeGap
    (hsimple : G.IsSimple) (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ∀ᶠ P in ZeroCouplingSetting.wlRegime G L,
      ∃ (T : TermConstants) (PC : ParameterConstants L) (βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ)
        (𝔇 : PC.RunFamily G) (rg : RGConstruction G L), rg.IsWLConstruction PC T P βc 𝔇 ∧
          BoundAndLimit rg Λstar ∧ Nonvanishing rg Λstar ∧ rg.FixedVolumeGap := by
  have := hsimple.neZero
  filter_upwards [(exists_abs_sum_zeroCouplingCoeff_sub_le hsimple).filter_mono
      (ZeroCouplingSetting.wlRegime_le_regime G L),
    exists_isWLConstruction_boundAndLimit_of_window G hsimple Λstar L hΛ hOdd hL,
    wlConstructionsAdmit_heatTraceBounded hsimple Λstar L hΛ hOdd hL,
    wlConstructionsAdmit_singularValuesConvergeL1 hsimple Λstar L hΛ hOdd hL,
    wlConstructionsAdmit_limitSingularValues_pos hsimple Λstar L hΛ hOdd hL,
    wlConstructionsAdmit_limitSingularValues_one_lt hsimple Λstar L hΛ hOdd hL,
    wlConstructionsAdmit_magneticCommutatorsVanish hsimple Λstar L hL,
    wlConstructionsAdmit_magneticSectors hsimple Λstar L hΛ hOdd hL]
    with P ⟨CW, hCW, hwin⟩ ⟨T, hW⟩ h₁ h₂ h₃ h₄ hc h₅
  have hT := h₅ T CW _
    (fun _ h ↦ ⟨h.1.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩)
    (hc T CW _ (fun _ h ↦ h.1.1.1.1.1)
      (h₄ T CW _ (fun _ h ↦ ⟨h.1.1.1.1, h.1.1.2, h.1.2, h.2⟩)
        (h₃ T CW _ (fun _ h ↦ ⟨h.1.1.1, h.1.2, h.2⟩)
          (h₂ T CW _ (fun _ h ↦ ⟨h.1.1, h.2⟩) (h₁ T CW _ (fun _ h ↦ h.1) (hW CW hCW hwin))))))
  obtain ⟨w, ⟨⟨⟨⟨⟨⟨hb, hn⟩, htr⟩, hcut⟩, hpos⟩, hgap⟩, -⟩, hmag⟩ := hT.exists_wlConstruction
  exact ⟨T, w.PC, w.βc, w.runFamily, w.rg, w.isWLConstruction, hb, hn,
    RGConstruction.fixedVolumeGap_of htr hcut hpos hgap hmag⟩

end WilsonLoop

end CoreLean
