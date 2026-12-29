module

public import CoreLean.LP5k
public import CoreLean.WilsonLoop.Core.DataActionGradient
public import CoreLean.WilsonLoop.Core.SupportedMinimalOrbit

/-!
# Holomorphic families of the minimisers on a support

Core `lem:support-moved-minimiser` moves a minimal configuration `U₀` of the data `V₀` on a support
to one of the data `V_B = e^{iB} V₀`, by the fluctuation `𝓗(𝔟_B)` and a gauge transformation.  The
action of the box reads the minimiser up to gauge only (`prop:box-denominator`, "The exponent"), so
it is enough to keep the fluctuation, which is holomorphic in `B`.

## Main definitions

* `CoreLean.RetainedVariational.IsSupportedMinimiserFamily`: on the polydisc `‖B‖_∞ ≤ r` the
  forms `φ(B)` are holomorphic and bounded, and at real `B` the configuration `e^{ia₀φ(B)} U₀` is a
  gauge transform of a minimal configuration of the data `e^{iB} V₀`.

## Main statements

* `CoreLean.RetainedVariational.RetainedSupportMovedMinimiserAt.isSupportedMinimiserFamily`: the
  chart of `lem:support-moved-minimiser` is such a family.
* `CoreLean.RetainedVariational.RetainedVariationalProblemOnSupportAt.exists_cutoff_radius`: for
  data regular with a small radius, a smaller cutoff has the same minimal configurations and the
  same families of minimisers.
* `CoreLean.RetainedVariational.RetainedVariationalProblemOnSupportAt.exists_minimiserFamily`:
  the chart of `lem:data-action` at a minimal configuration for any smaller cutoff `a`, with its
  minimisers for `a`.

Changes of the parameters of a family:

* `CoreLean.RetainedVariational.IsSupportedMinimiserFamily.of_regular`: a smaller cutoff.
* `CoreLean.RetainedVariational.IsSupportedMinimiserFamily.mono`: a smaller polydisc.
* `CoreLean.RetainedVariational.IsSupportedMinimiserFamily.of_retainedBaseReblock`: from a reblocked
  sequence to the sequence.

## Implementation notes

`IsSupportedMinimiserFamily` keeps the part of `lem:support-moved-minimiser` which the action of the
box reads.  Its docstring lists what is left out; all of it is in upstream's
`RetainedSupportMovedMinimiserAt`.

The support theorem selects its own variational cutoff `a^v_0`.  The minimisers of the later
sections are those of the numbers fixed by `thm:minimiser`, with a smaller cutoff.  By the
regularity of the critical configurations the two problems have the same minima once the data are
small enough, so the radii `ε_s` and `r_s` depend on `a`.

## References

* Core, `lem:support-moved-minimiser`, `thm:support`, `thm:background-field`(ii)–(iii),
  `thm:minimiser`(i)–(ii), `lem:data-action`, `prop:box-denominator`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex RetainedGauge PairConcrete WalkLocal BlockFormDirichlet

variable {N L : ℕ} {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)

variable (S hG) in
/-- **A holomorphic family of the minimisers on a support** (Core `lem:support-moved-minimiser`,
with `φ(B) = 𝒜_B`, which is `𝓗(𝔟_B)` if `B` vanishes on the bonds outside the inner domain): on the
polydisc `‖B‖_∞ ≤ r` of rows with values in `𝔤^c`, `φ` is holomorphic with values in `𝔤^c`,
`φ(0) = 0`, `‖φ(B)‖_{∞,*} ≤ C ‖B‖_∞`, and its derivative in the direction of one bond above the
layer `Γ_0` satisfies `eq:background-derivative`.  At real `B`, `φ(B)` is real and some gauge
transform of `e^{ia₀φ(B)} U₀` is a minimal configuration on the support for the data `e^{iB} V₀`.

This is a part of the lemma.  Left out are:
* the terms `‖D*Dφ(B)‖_{∞,(-3)}` and `‖Δ_{U₀}φ(B)‖_{∞,(-3)}` of `eq:support-moved-bounds` (those of
  `eq:background-bounds`), and the Landau gauge `RD*φ(B) = 0`;
* the choice `u_B` of the gauge transformation: that it is holomorphic in `B` with `u_0 = 1`, is `1`
  at the points of `Γ_0`, and is admissible at real `B`, and that `U(B) = (e^{ia₀φ(B)} U₀)^{u_B}` is
  in the axial gauge of `U₀`;
* the averages `M^j(U(B)) = V_B` at complex `B`. -/
structure IsSupportedMinimiserFamily (W : Set Fine[S]) (a : ℝ) (V₀ : LBond S → Matˣ)
    (U₀ : Cfg[S]) (r C C' δ₂ β : ℝ) (φ : (LBond S → Mat) → Forms[S]) : Prop where
  /-- The family starts at the base. -/
  zero : φ 0 = 0
  /-- Holomorphy holds on a neighbourhood of each point of the closed polydisc. -/
  analytic : AnalyticOnNhd ℂ φ (rowPolydiscC G (LBond S) r)
  /-- The fluctuation has values in the complexified Lie algebra. -/
  mem_lieC : ∀ B ∈ rowPolydiscC G (LBond S) r, ∀ i x, φ B i x ∈ G.lieC
  /-- The fluctuation is real at real data. -/
  mem_lie : ∀ B ∈ rowPolydisc G (LBond S) r, ∀ i x, φ B i x ∈ G.lie
  /-- The bound of the first term of `eq:background-bounds`: `‖φ(B)‖_{∞,*} ≤ C ‖B‖_∞`, for the
  values and the covariant gradient.  The terms with `D*D` and `Δ_{U₀}` are left out. -/
  norm_le : ∀ B ∈ rowPolydiscC G (LBond S) r, landauFieldNorm U₀ (fun _ ↦ 1) (φ B) ≤ C * ‖B‖
  /-- The derivative in the direction of a bond above scale zero vanishes at the inactive bonds
  and decays away from the bond (`eq:background-derivative`). -/
  derivative : ∀ B ∈ rowPolydiscC G (LBond S) r, ∀ c : LBond S, 0 < c.scale →
    ∀ δ : LBond S → Mat, (∀ d, δ d ∈ G.lieC) → (∀ d ≠ c, δ d = 0) →
      (∀ μ x, (μ, x) ∉ supportInteriorBonds S → fderiv ℂ φ B δ μ x = 0) ∧
        RetainedBackgroundDerivativeBounds U₀ c δ₂ β C C' ‖δ‖ (fderiv ℂ φ B δ)
  /-- At real data the family gives a minimal configuration up to a gauge transformation `u`, of
  which nothing else is said: neither that it is admissible, nor that the transformed configuration
  is in the axial gauge of `U₀`. -/
  minimal : ∀ B ∈ rowPolydisc G (LBond S) r, ∃ u : Fine[S] → Matˣ, (∀ x, u x ∈ G.carrier) ∧
    SupportedMinimalField S hG W a (retainedBackgroundMovedData V₀ B)
      (restrictSupport S W ((expMul (aC S) (φ B) U₀).gauge u))

variable [NeZero N]

/-- The chart of Core `lem:support-moved-minimiser` is a holomorphic family of minimisers on every
closed polydisc inside its domain. -/
theorem RetainedSupportMovedMinimiserAt.isSupportedMinimiserFamily {W : Set Fine[S]}
    {Ω : Set (Tor (ellT S.L S.mT))} {hΩ : S.IsWide Ω} {U : Cfg[S]} {V : LBond S → Matˣ}
    {D : Forms[S] → retainedLayerBonds S Ω → Mat}
    {F : lieForms (n := SequenceAverages.N0 S) hG → Forms[S]} {r r' a C C' δ₂ β : ℝ}
    (h : RetainedSupportMovedMinimiserAt hG W Ω hΩ U V D F r a C)
    (hi : RetainedSupportedInnerBackgroundAt hG Ω U V D F r δ₂ β C C')
    (hΩW : S.ef ⁻¹' Ω ⊆ W) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hr : r' < r) (hC : 0 ≤ C)
    (hr' : C * r' < Real.log 2) :
    IsSupportedMinimiserFamily S hG W a V U r' C C' δ₂ β
      (retainedSupportMovedForm hG W Ω hΩ U V D F) where
  zero := h.1
  analytic B hB := (h.2.2 B (hB.2.trans_lt hr) hB.1).1
  mem_lieC B hB := (h.2.2 B (hB.2.trans_lt hr) hB.1).2.1
  mem_lie B hB := ((h.2.2 B (hB.2.trans_lt hr) fun c ↦ G.lie_subset_lieC (hB.1 c)).2.2.2.2.2.2.2.2.1
    hB.1).1
  norm_le B hB := (landauFieldNorm_le_backgroundFieldNorm _ _).trans
    (h.2.2 B (hB.2.trans_lt hr) hB.1).2.2.2.2.2.1
  derivative B hB c hc δ hδ hsupp := (h.fderiv_movedForm_of_scale_pos hi hΩW hRM hB.1
    (hB.2.trans_lt hr) ((mul_le_mul_of_nonneg_left hB.2 hC).trans_lt hr') hc hδ hsupp).2
  minimal B hB := by
    obtain ⟨_, _, _, _, _, _, _, _, hm, _⟩ :=
      h.2.2 B (hB.2.trans_lt hr) fun c ↦ G.lie_subset_lieC (hB.1 c)
    obtain ⟨_, hu, _, hY⟩ := hm hB.1
    exact ⟨_, hu, by rwa [expMul_eq_moveC]⟩

omit [NeZero N] in
/-- A family of minimisers for the cutoff `a` is one for a smaller cutoff `a'` when the minimal
configurations of the moved data satisfy the bound `a'` (Core `thm:minimiser`(i)–(ii)). -/
theorem IsSupportedMinimiserFamily.of_regular {W : Set Fine[S]} {a a' : ℝ} {V₀ : LBond S → Matˣ}
    {U₀ : Cfg[S]} {r C C' δ₂ β : ℝ} {φ : (LBond S → Mat) → Forms[S]}
    (h : IsSupportedMinimiserFamily S hG W a V₀ U₀ r C C' δ₂ β φ) (ha : a' ≤ a)
    (hreg : ∀ B ∈ rowPolydisc G (LBond S) r, ∀ X,
      SupportedMinimalField S hG W a (retainedBackgroundMovedData V₀ B) X →
        SupportedRegularField S hG W X a') :
    IsSupportedMinimiserFamily S hG W a' V₀ U₀ r C C' δ₂ β φ where
  __ := h
  minimal B hB := by
    obtain ⟨u, hu, hm⟩ := h.minimal B hB
    exact ⟨u, hu, hm.mono_class ha (hreg B hB _ hm)⟩

omit [NeZero N] in
/-- The restriction of a family of minimisers to a smaller polydisc. -/
theorem IsSupportedMinimiserFamily.mono {W : Set Fine[S]} {a : ℝ} {V₀ : LBond S → Matˣ}
    {U₀ : Cfg[S]} {r r' C C' δ₂ β : ℝ} {φ : (LBond S → Mat) → Forms[S]}
    (h : IsSupportedMinimiserFamily S hG W a V₀ U₀ r C C' δ₂ β φ) (hr : r' ≤ r) :
    IsSupportedMinimiserFamily S hG W a V₀ U₀ r' C C' δ₂ β φ where
  zero := h.zero
  analytic := h.analytic.mono (rowPolydiscC_mono hr)
  mem_lieC B hB := h.mem_lieC B (rowPolydiscC_mono hr hB)
  mem_lie B hB := h.mem_lie B (rowPolydisc_mono hr hB)
  norm_le B hB := h.norm_le B (rowPolydiscC_mono hr hB)
  derivative B hB := h.derivative B (rowPolydiscC_mono hr hB)
  minimal B hB := h.minimal B (rowPolydisc_mono hr hB)

omit [NeZero N] in
/-- A family of minimisers of a reblocked sequence is one of the sequence: the blocks of the
operators enter neither the action, nor the data, nor the norms (Core `def:sequence`). -/
theorem IsSupportedMinimiserFamily.of_retainedBaseReblock {m : ℕ} {hm : m ≤ S.mM}
    {hc : RetainedBaseCells S m} {W : Set Fine[S]} {a : ℝ} {V₀ : LBond S → Matˣ}
    {U₀ : Cfg[S]} {r C C' δ₂ β : ℝ} {φ : (LBond S → Mat) → Forms[S]}
    (h : IsSupportedMinimiserFamily (retainedBaseReblock S m hm hc) hG W a V₀ U₀ r C C' δ₂ β φ) :
    IsSupportedMinimiserFamily S hG W a V₀ U₀ r C C' δ₂ β φ where
  zero := h.zero
  analytic := h.analytic
  mem_lieC := h.mem_lieC
  mem_lie := h.mem_lie
  norm_le := h.norm_le
  derivative := h.derivative
  minimal := h.minimal

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **The minimisers for a smaller cutoff** (Core `thm:minimiser`(i)–(ii), `thm:support`).  For
`0 < a ≤ a^v_0` there is a radius, chosen before the sequence, such that for data regular with this
radius the minimal configurations for the two cutoffs agree, and every family of minimisers for
`a^v_0` on a polydisc of at most this radius is one for `a`. -/
theorem RetainedVariationalProblemOnSupportAt.exists_cutoff_radius
    {m₁ R₁ R₂ : ℕ} {ρ cBox BBox aV0 aV1 B₃ βb a : ℝ}
    (h : RetainedVariationalProblemOnSupportAt hG L m₁ R₁ R₂ ρ cBox BBox aV0 aV1 B₃ βb)
    (hL : 3 ≤ L) (hR₂ : 2 * L ≤ R₂) (hB₃ : 0 < B₃) (haV1 : 0 < aV1) (ha : 0 < a) (ha₀ : a ≤ aV0) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧
    ∀ S : SeqDom, S.L = L → ∀ hm : m₁ ≤ S.mM,
      S.L * R₂ * S.L ^ m₁ ≤ S.L ^ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ W : Set (Tor (ellT S.L S.mT)), RetainedSupportWideCollar S m₁ R₂ W →
    let T := retainedBaseReblock S m₁ hm (retained_base_cells hm)
    let Wf := T.ef ⁻¹' W
    ∀ V₀ : LBond T → Matˣ, (∀ c, V₀ c ∈ G.carrier) → SupportedRegularData T Wf V₀ ε₁ →
      (∀ U₀ : SupportedConfig T Wf N,
        SupportedMinimalField T hG Wf a V₀ U₀ ↔ SupportedMinimalField T hG Wf aV0 V₀ U₀) ∧
      ∀ {U : Cfg[T]} {r C C' δ₂ β : ℝ} {φ : (LBond T → Mat) → Forms[T]}, r ≤ ε₁ →
        IsSupportedMinimiserFamily T hG Wf aV0 V₀ U r C C' δ₂ β φ →
        IsSupportedMinimiserFamily T hG Wf a V₀ U r C C' δ₂ β φ := by
  obtain ⟨C, C', _, _, hC, hC', _, _, ⟨r₁, hr₁, hmove⟩, _⟩ := h.background
  have hC₀ : 0 < C' := by linarith
  -- The moved data are regular with `C' ε₁`, and their minima satisfy the bound `B₃ C' ε₁ ≤ a`.
  let ε₁ := min r₁ (min aV1 (a / B₃) / C')
  have hε₁ : 0 < ε₁ := lt_min hr₁ (div_pos (lt_min haV1 (div_pos ha hB₃)) hC₀)
  have hcut : C' * ε₁ ≤ min aV1 (a / B₃) := (le_div_iff₀' hC₀).1 (min_le_right _ _)
  have ha₁ : B₃ * (C' * ε₁) ≤ a := (le_div_iff₀' hB₃).1 (hcut.trans (min_le_right _ _))
  have hle : ε₁ ≤ C' * ε₁ := le_mul_of_one_le_left hε₁.le (by linarith)
  refine ⟨ε₁, hε₁, ?_⟩
  intro S hSL hm hM hw W hW T Wf V₀ hV hreg
  refine ⟨fun U₀ ↦ (h.core.minimalOrbitAt_reblock hSL hm hM hw hW hV hε₁.le
    (hle.trans (hcut.trans (min_le_left _ _))) hreg).supportedMinimalField_iff
      ((mul_le_mul_of_nonneg_left hle hB₃.le).trans ha₁) ha₀,
    fun hr hf ↦ hf.of_regular ha₀ fun B hB X hX ↦ ?_⟩
  have hTR : R₂ ≤ T.R := retained_background_reblocked_separation S hm hM
  have hRM : 2 * T.L ≤ T.R * T.L ^ T.mM :=
    ((show 2 * S.L ≤ R₂ by omega).trans hTR).trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
  obtain ⟨hV', hreg'⟩ := hmove T hSL hRM W
    (RetainedSmallField.isWide_of_wideCollar T hW (by omega)) V₀ ε₁ hε₁.le (min_le_left _ _)
    hreg hV B (hB.2.trans (hr.trans (le_mul_of_one_le_left hε₁.le hC))) hB.1
  exact retained_supported_regularField_mono hG T Wf X ha₁
    ((h.core.minimalOrbitAt_reblock hSL hm hM hw hW hV' (mul_nonneg hC₀.le hε₁.le)
      (hcut.trans (min_le_left _ _)) hreg').regular_of_minimal hX)

/-- **The chart of `lem:data-action` with its minimisers for a smaller cutoff** (Core
`lem:support-moved-minimiser`, `lem:data-action`(i)–(ii), `thm:minimiser`).  For `0 < a ≤ a^v_0`
there are numbers, chosen before the sequence, such that at every minimal configuration `U₀` for
the cutoff `a` of data regular with `ε ≤ ε_s` the fluctuation `𝓗(𝔟_B)` of the support theorem gives
on the polydisc `‖B‖_∞ ≤ r_s` a holomorphic family of minimisers for the same cutoff `a`, and the
estimates of `lem:data-action` hold for it.  As in `exists_dataAction` we retain the chart with its
inner reconstruction, for `eq:data-expansion`. -/
theorem RetainedVariationalProblemOnSupportAt.exists_minimiserFamily
    {m₁ R₁ R₂ : ℕ} {ρ cBox BBox aV0 aV1 B₃ βb a : ℝ}
    (h : RetainedVariationalProblemOnSupportAt hG L m₁ R₁ R₂ ρ cBox BBox aV0 aV1 B₃ βb)
    (hL : 3 ≤ L) (hR₂ : 4 * L ≤ R₂) (hB₃ : 0 < B₃) (haV1 : 0 < aV1) (ha : 0 < a) (ha₀ : a ≤ aV0) :
    ∃ εs rs B₆ B₆' δ₂ CG ϱ Ccf : ℝ, 0 < εs ∧ 0 < rs ∧ 0 < B₆ ∧ 0 ≤ B₆' ∧ 0 < δ₂ ∧ 1 ≤ CG ∧
    ∀ S : SeqDom, S.L = L → ∀ hm : m₁ ≤ S.mM,
      S.L * R₂ * S.L ^ m₁ ≤ S.L ^ S.mM → 27 ≤ S.R →
      ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ W : Set (Tor (ellT S.L S.mT)), RetainedSupportWideCollar S m₁ R₂ W →
    let T := retainedBaseReblock S m₁ hm (retained_base_cells hm)
    let Ω : Set (Tor (ellT T.L T.mT)) := retainedSupportInner S m₁ R₁ W
    let Wf := T.ef ⁻¹' W
    ∀ (ε : ℝ) (V₀ : LBond T → Matˣ) (U₀ : SupportedConfig T Wf N), 0 ≤ ε → ε ≤ εs →
      (∀ c, V₀ c ∈ G.carrier) → SupportedRegularData T Wf V₀ ε →
      SupportedMinimalField T hG Wf a V₀ U₀ →
      let U := supportedConfigValue T Wf U₀
      ∃ (hΩ : T.IsWide Ω) (D : Forms[T] → retainedLayerBonds T Ω → Mat)
        (F : lieForms (n := SequenceAverages.N0 T) hG → Forms[T]) (r : ℝ), rs < r ∧
        RetainedSupportInnerPrincipalReconstruction hG Ccf T Ω U V₀ D F r ∧
        IsDataAction (S := S) hG Wf U V₀ aV0 (B₃ * ε) rs CG
          (retainedSupportMovedForm (S := T) hG Wf Ω hΩ U V₀ D F) ∧
        IsSupportedMinimiserFamily S hG Wf a V₀ U rs B₆ B₆' δ₂ βb
          (retainedSupportMovedForm (S := T) hG Wf Ω hΩ U V₀ D F) := by
  have hN := NeZero.pos N
  obtain ⟨Cd, εd, B₆, B₆', δ₂, ϱ, Ccf, _, hεd, hB₆, hB₆', hδ₂, hR, hCG, H⟩ :=
    h.exists_dataAction (by omega) hR₂ hB₃.le
  obtain ⟨ε₁, hε₁, Hcut⟩ := h.exists_cutoff_radius hL (by omega) hB₃ haV1 ha ha₀
  let c := 1 / (48 * Real.sqrt N) * (L : ℝ)⁻¹ ^ 2
  have hc : 0 < c := by unfold c; positivity
  let rs := min (dataActionRadius N L Cd εd B₆) ε₁
  have hrs : B₆ * rs < Real.log 2 := by
    have h₁ : rs ≤ 1 / (32 * B₆) := (min_le_left _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ (by positivity)] at h₁
    linarith only [h₁, Real.log_two_gt_d9]
  refine ⟨min (min εd ε₁) (c / B₃), rs, B₆, B₆', δ₂, _, ϱ, Ccf,
    lt_min (lt_min hεd hε₁) (div_pos hc hB₃), lt_min hR hε₁, hB₆, hB₆', hδ₂, hCG, ?_⟩
  intro S hSL hm hM hR27 hϱ hw W hW T Ω Wf ε V₀ U₀ hε hεs hV hreg hmin U
  obtain ⟨hcut, hfam⟩ := Hcut S hSL hm hM hw W hW V₀ hV fun j μ ν x hp hc ↦
    (hreg j μ ν x hp hc).trans (hεs.trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨hΩ, D, F, r, hr, hmoved, hi, hQ, hdata⟩ := H S hSL hm hM hR27 hϱ hw W hW ε hε
    (hεs.trans ((min_le_left _ _).trans (min_le_left _ _)))
    ((le_div_iff₀' hB₃).1 (hεs.trans (min_le_right _ _))) V₀ U₀ hV hreg ((hcut U₀).1 hmin)
  have hTR : R₂ ≤ T.R := retained_background_reblocked_separation S hm hM
  have hRM : 2 * T.L ≤ T.R * T.L ^ T.mM :=
    ((show 2 * S.L ≤ R₂ by omega).trans hTR).trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
  have hrr : rs < r := (min_le_left _ _).trans_lt hr
  have hf := hfam (min_le_right _ _) (hmoved.isSupportedMinimiserFamily hi
    (Set.preimage_mono (retained_support_inner_subset S m₁ R₁ W)) hRM hrr hB₆.le hrs)
  exact ⟨hΩ, D, F, r, hrr, hQ, .of_retainedBaseReblock (hdata.mono (min_le_left _ _)),
    .of_retainedBaseReblock hf⟩

end CoreLean.RetainedVariational
