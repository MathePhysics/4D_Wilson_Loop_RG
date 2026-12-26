module

public import CoreLean.WilsonLoop.Core.BoundaryChangeExistence
public import CoreLean.WilsonLoop.Core.OldTestsExistence
public import CoreLean.WilsonLoop.Core.StepReferenceFamily
public import CoreLean.WilsonLoop.Core.WLRegime

/-!
# The numbers of a step of the Core — `lem:old-tests`, `prop:boundary-change`

The results of the Core on a step hold with numbers which depend on the numbers of `thm:minimiser`
and on the block size `M_c = L^{eMc}` of the minimal sequences only: `c₈`, `C₁₂` and `δ₂` of
`lem:old-tests`, `c_bc` and `C₁₃` of `prop:boundary-change`, and the bound on `ε'` of the case of a
step of `thm:fluctuation-coordinates`.  [WL] `app:constants` takes them from the Core at stage 2,
before the block sizes `M₂`, `M`, the constants `A₀`, `A₁` of the thresholds and `γ`.  This file
gathers them, with the properties which the choice of the later constants reads, and proves that
they exist.

All small numbers with a rate below that of `prop:comparison` are numbers of `lem:old-tests`
(`exists_forall_isOldTestsConstants`), so `C₁₂` is chosen beyond `1` there, at a given rate; the
numbers of `prop:boundary-change` exist for such numbers with a lower rate `δ₂`
(`IsOldTestsConstants.exists_isBoundaryChangeConstants`), which keeps `C₁₂`.

## Main definitions

* `StepConstants`: the numbers of the three results, with `C₁₂ > 0`.
* `MinimiserConstants.IsStepConstants`: they are numbers of the three results for the numbers `K` of
  `thm:minimiser` and the block size `M_c`, for which `M_c ≥ L (R₂ + 1) M₁`.

## Main statements

* `MinimiserConstants.of_sigma_eq`: transport of a property along an equality of the log radius and
  the numbers of `thm:minimiser`.
* `MinimiserConstants.IsMinimalOrbit.eventually_exists_isStepConstants`: they exist for every large
  block size `M_c`, "large" in terms of the numbers of `thm:minimiser`.
  `MinimiserConstants.IsMinimalOrbit.eventually_exists_isStepConstants_δ₂_le`: with a rate `δ₂`
  below any given rate, such as that of numbers of `thm:background-field`.
* `ZeroCouplingSetting.exists_eventually_isStepConstants`: a block size `M_c`, beyond any given
  bound, and numbers `Q` can be chosen as functions of the numbers of `thm:minimiser`, and every
  setting of the construction has room for them;
  `ZeroCouplingSetting.exists_eventually_isStepConstants_δ₂_le`: with rates below given ones.

## References

* Core, `thm:minimiser`, `eq:layer-condition`, `lem:old-tests`, `prop:boundary-change`,
  `thm:fluctuation-coordinates`.
* [WL] `app:constants`, stage 2.
-/

@[expose] public section

open Filter

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-- **The numbers of the results of the Core on a step** (Core `lem:old-tests`,
`prop:boundary-change`, `thm:fluctuation-coordinates`): the numbers `c₈`, `C₁₂`, `δ₂` of
`lem:old-tests`, with `C₁₂ > 0`, the numbers `c_bc`, `C₁₃` of `prop:boundary-change`, and the bound
on `ε' = 2 L² (1 + κ_s) ε̂` of the reference families.  Their property is
`MinimiserConstants.IsStepConstants`. -/
structure StepConstants where
  /-- The numbers of `lem:old-tests`. -/
  O : OldTestsConstants
  /-- The numbers of `prop:boundary-change`. -/
  B : BoundaryChangeConstants
  /-- The bound on `ε'` for the reference families of `thm:fluctuation-coordinates`. -/
  cRef : ℝ
  /-- `C₁₂ > 0`, so that the hypothesis `ϑ_n ≤ (π/2) C₁₂ ε_n` of `lem:step-term` can be met by a
  small ratio `A₁ / A₀`. -/
  C₁₂_pos : 0 < O.C₁₂
  /-- `c_ref > 0`, so that `ε' ≤ c_ref` can be met by a small `γ`. -/
  cRef_pos : 0 < cRef

/-- `min {c₈, (π/2) C₁₂} > 0`: the conditions `A₁ ≤ c₈ A₀` and `A₁ ≤ (π/2) C₁₂ A₀` can be met by a
small ratio `A₁ / A₀`. -/
theorem StepConstants.min_c₈_C₁₂_pos (Q : StepConstants) :
    0 < min Q.O.c₈ (Real.pi / 2 * Q.O.C₁₂) :=
  lt_min Q.O.c₈_pos (mul_pos Real.pi_div_two_pos Q.C₁₂_pos)

instance : Nonempty StepConstants :=
  ⟨{ O := ⟨1, 1, 1, one_pos, zero_le_one, one_pos⟩
     B := ⟨1 / 64, 24, by norm_num, le_rfl, le_rfl⟩
     cRef := 1
     C₁₂_pos := one_pos
     cRef_pos := one_pos }⟩

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}

/-- **A property of the log radius and the numbers of `thm:minimiser` holds at equal pairs.**  The
type of the numbers depends on the log radius, so run data share them with a setting by an equality
of pairs `(r_G, K)`. -/
theorem of_sigma_eq {p : ∀ r : ℝ, G.IsLogRadius r → MinimiserConstants G r L → Prop} {r r' : ℝ}
    {K : MinimiserConstants G r L} {K' : MinimiserConstants G r' L}
    (e : (⟨r, K⟩ : Σ r, MinimiserConstants G r L) = ⟨r', K'⟩) {hr' : G.IsLogRadius r'}
    (h : p r' hr' K') (hr : G.IsLogRadius r) : p r hr K := by
  cases e
  exact h

/-- **The numbers `Q` are those of the results of the Core on a step** for the numbers `K` of
`thm:minimiser` and the block size `M_c = L^{eMc}`: `thm:minimiser` holds at `K`,
`M_c ≥ L (R₂ + 1) M₁`, and `Q` has the properties of the numbers of `lem:old-tests`,
`prop:boundary-change` and the case of a step of `thm:fluctuation-coordinates`. -/
structure IsStepConstants (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)
    (eMc : ℕ) (Q : StepConstants) : Prop where
  /-- `thm:minimiser` holds at the numbers `K`. -/
  isMinimalOrbit : K.IsMinimalOrbit hr hG
  /-- `M_c ≥ L (R₂ + 1) M₁` (Core, the first condition of `eq:layer-condition`). -/
  L_mul_R₂_add_one_mul_M₁_le : L * (K.R₂ + 1) * K.M₁ ≤ L ^ eMc
  /-- `c₈`, `C₁₂`, `δ₂` are numbers of `lem:old-tests` for `K` and `M_c`. -/
  isOldTestsConstants : K.IsOldTestsConstants hr hG eMc Q.O
  /-- `c_bc`, `C₁₃` are numbers of `prop:boundary-change` for `K`, `M_c` and these numbers. -/
  isBoundaryChangeConstants : K.IsBoundaryChangeConstants hr hG eMc Q.O Q.B
  /-- `c_ref` is a number of the case of a step of `thm:fluctuation-coordinates` for `K`. -/
  isStepReferenceConstant : K.IsStepReferenceConstant hr hG Q.cRef

/-- **The numbers of the results of the Core on a step exist, below a given rate** (Core
`lem:old-tests`, `prop:boundary-change`, `thm:fluctuation-coordinates`; the Core has one rate `δ₂`,
that of `thm:background-field`, which the users of the numbers compare with the rate of
`lem:old-tests`): for a compact connected group, numbers `K` at which `thm:minimiser` holds and a
rate `δ > 0`, there are such numbers with a rate `δ₂ ≤ δ` for every large block size
`M_c = L^{eMc}`, with `M_c ≥ L (R₂ + 1) M₁`; how large it has to be depends on `K`.  The numbers
of `lem:old-tests` are taken at the rate `min(δ, δ_c)` (`exists_forall_isOldTestsConstants`), and
`prop:boundary-change` lowers it (`IsOldTestsConstants.exists_isBoundaryChangeConstants`). -/
theorem IsMinimalOrbit.eventually_exists_isStepConstants_δ₂_le [ConnectedSpace G.carrier]
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    (hK : K.IsMinimalOrbit hr hG) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ eMc : ℕ in atTop, ∃ Q : StepConstants, K.IsStepConstants hr hG eMc Q ∧ Q.O.δ₂ ≤ δ := by
  obtain ⟨c, hc, href⟩ := HistoryTests.exists_isStepReferenceFamily K hr hG
  obtain ⟨δc, hδc, hO⟩ := exists_forall_isOldTestsConstants L hr hG
  filter_upwards [hO K hK, eventually_ge_atTop (L * (K.R₂ + 1) * K.M₁)] with eMc hO heMc
  -- numbers at the rate `min(δ, δ_c)` with `C₁₂ ≥ 1`, which the change of the rate for
  -- `prop:boundary-change` keeps
  obtain ⟨O, hOδ, hO, hC₁₂⟩ := OldTestsConstants.exists_δ₂_eq_of_atSmall
    (p := fun O ↦ K.IsOldTestsConstants hr hG eMc O ∧ 1 ≤ O.C₁₂) (lt_min hδ hδc)
    ((hO.and (OldTestsConstants.eventually_le_C₁₂ 1)).mono fun _ h hle ↦
      ⟨h.1 (hle.trans (min_le_right _ _)), h.2⟩)
  obtain ⟨δ', hδ', hle, B, hB⟩ := hO.exists_isBoundaryChangeConstants
  exact ⟨⟨O.withδ₂ δ' hδ', B, c, one_pos.trans_le hC₁₂, hc⟩, ⟨hK,
    heMc.trans (Nat.lt_pow_self K.one_lt_L).le, hO.mono (OldTestsConstants.withδ₂_le hle), hB,
    href⟩, hle.trans (hOδ.trans_le (min_le_left _ _))⟩

/-- **The numbers of the results of the Core on a step exist** (Core `lem:old-tests`,
`prop:boundary-change`, `thm:fluctuation-coordinates`): for a compact connected group and numbers
`K` at which `thm:minimiser` holds, there are such numbers for every large block size
`M_c = L^{eMc}`, with `M_c ≥ L (R₂ + 1) M₁`; how large it has to be depends on `K`.  Their rate can
be taken below any given rate (`eventually_exists_isStepConstants_δ₂_le`). -/
theorem IsMinimalOrbit.eventually_exists_isStepConstants [ConnectedSpace G.carrier]
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    (hK : K.IsMinimalOrbit hr hG) :
    ∀ᶠ eMc : ℕ in atTop, ∃ Q : StepConstants, K.IsStepConstants hr hG eMc Q :=
  (hK.eventually_exists_isStepConstants_δ₂_le one_pos).mono fun _ ⟨Q, hQ, _⟩ ↦ ⟨Q, hQ⟩

end MinimiserConstants

/-- **The settings of the construction have room for the numbers of the Core on a step, below
given rates** ([WL] `app:constants`, stages 2 and 3; Core `lem:old-tests`, `prop:boundary-change`,
`eq:layer-condition`; the Core has one rate `δ₂`, that of `thm:background-field`): for a compact
connected group and rates `δ > 0`, functions of the log radius and the numbers of
`thm:minimiser`, there are a block size `M_c = L^e` of the minimal sequences, beyond any given
bound `f`, and numbers `Q` of the results of the Core on a step with the rate `δ₂ ≤ δ`, all
functions of the log radius and the numbers of `thm:minimiser`, such that at the settings `P` of
the construction (`wlRegime`), whose block size `M` is large after them, `L² M_c ≤ M` and `Q` are
numbers of the results for the numbers of `P` and `M_c`.

`M_c` and `Q` do not depend on `M`, as in the sources, where `M` is chosen after them: every further
lower bound on `M` in terms of them holds at the settings of `wlRegime`
(`eventually_le_blockExp`). -/
theorem ZeroCouplingSetting.exists_eventually_isStepConstants_δ₂_le (G : GaugeGroup N) [NeZero N]
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (L : ℕ)
    (f : (Σ r, MinimiserConstants G r L) → ℕ) (δ : (Σ r, MinimiserConstants G r L) → ℝ)
    (hδ : ∀ σ, 0 < δ σ) :
    ∃ (e : (Σ r, MinimiserConstants G r L) → ℕ)
      (Q : (Σ r, MinimiserConstants G r L) → StepConstants), (∀ σ, f σ ≤ e σ) ∧
      (∀ σ, (Q σ).O.δ₂ ≤ δ σ) ∧
      ∀ᶠ P in wlRegime G L, e ⟨P.r, P.K⟩ + 2 ≤ P.e ∧
        P.K.IsStepConstants P.isLogRadius G.lieInput_of_compactSpace (e ⟨P.r, P.K⟩)
          (Q ⟨P.r, P.K⟩) := by
  have key (σ : Σ r, MinimiserConstants G r L) : ∃ (e : ℕ) (Q : StepConstants), f σ ≤ e ∧
      Q.O.δ₂ ≤ δ σ ∧ ∀ hr : G.IsLogRadius σ.1, σ.2.IsMinimalOrbit hr G.lieInput_of_compactSpace →
        σ.2.IsStepConstants hr G.lieInput_of_compactSpace e Q := by
    by_cases h : ∃ hr : G.IsLogRadius σ.1, σ.2.IsMinimalOrbit hr G.lieInput_of_compactSpace
    · obtain ⟨hr, hK⟩ := h
      obtain ⟨e, ⟨Q, hQ, hQδ⟩, he⟩ :=
        ((hK.eventually_exists_isStepConstants_δ₂_le (hδ σ)).and (eventually_ge_atTop (f σ))).exists
      exact ⟨e, Q, he, hQδ, fun _ _ ↦ hQ⟩
    · let Q₀ : StepConstants := Classical.arbitrary _
      exact ⟨f σ, { Q₀ with O := Q₀.O.withδ₂ (δ σ) (hδ σ) }, le_rfl, le_rfl,
        fun hr hK ↦ absurd ⟨hr, hK⟩ h⟩
  choose e Q hf hδQ hQ using key
  refine ⟨e, Q, hf, hδQ, ?_⟩
  filter_upwards [eventually_le_blockExp fun σ ↦ e σ + 2] with P hP
  exact ⟨hP, hQ ⟨P.r, P.K⟩ P.isLogRadius P.isMinimalOrbit⟩

/-- **The settings of the construction have room for the numbers of the Core on a step** ([WL]
`app:constants`, stages 2 and 3; Core `lem:old-tests`, `prop:boundary-change`,
`eq:layer-condition`): `exists_eventually_isStepConstants_δ₂_le` without the bound on the rate. -/
theorem ZeroCouplingSetting.exists_eventually_isStepConstants (G : GaugeGroup N) [NeZero N]
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (L : ℕ)
    (f : (Σ r, MinimiserConstants G r L) → ℕ) :
    ∃ (e : (Σ r, MinimiserConstants G r L) → ℕ)
      (Q : (Σ r, MinimiserConstants G r L) → StepConstants), (∀ σ, f σ ≤ e σ) ∧
      ∀ᶠ P in wlRegime G L, e ⟨P.r, P.K⟩ + 2 ≤ P.e ∧
        P.K.IsStepConstants P.isLogRadius G.lieInput_of_compactSpace (e ⟨P.r, P.K⟩)
          (Q ⟨P.r, P.K⟩) := by
  obtain ⟨e, Q, hf, -, h⟩ :=
    ZeroCouplingSetting.exists_eventually_isStepConstants_δ₂_le G L f (fun _ ↦ 1) fun _ ↦ one_pos
  exact ⟨e, Q, hf, h⟩

end WilsonLoop

end CoreLean
