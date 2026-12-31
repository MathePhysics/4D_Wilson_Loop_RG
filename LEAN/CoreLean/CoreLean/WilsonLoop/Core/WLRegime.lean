module

public import CoreLean.WilsonLoop.Core.MinimiserRegime
public import CoreLean.WilsonLoop.Core.ZeroCoupling

/-!
# The settings of the construction of [WL]: the order of choice of their numbers

The Core chooses the numbers of `thm:minimiser` in the order `M₁`, `R₂`, `a^v_0`, `a^v_1`, each
beyond bounds in terms of the earlier ones (the proof of `thm:minimiser`, "Constants";
`sec:constants`), as numbers which depend on `L` and `G` only ([WL] `app:constants`, stage 2).  A
result of the Core which holds for `M₁` and `R₂` large and then `a^v_0` small, such as
`thm:background-field` on a support, does not follow at arbitrary numbers with which the conclusion
of `thm:minimiser` holds (`MinimiserConstants.IsMinimalOrbit`).  The filter
`ZeroCouplingSetting.minimiserThresholds` is this order of choice.

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, Appendix A, Stage 3) chooses
the block size `M = L^e` of the construction after the numbers `M₁`, `R₂`, `a^v_0`, `a^v_1`, `B₃`
of Core `thm:minimiser`: `M_c` is the least power of `L` with the conditions of Core
`eq:layer-condition` (the first being `M_c ≥ L (R₂ + 1) M₁`), `M₂ ≥ M_c`, `M ≥ L² M₂` (Core
`def:parameters`, `eq:block-size`), and `M` satisfies the other lower bounds of the Core, in terms
of the earlier constants.  The filter `ZeroCouplingSetting.regime` of the settings with `a^v_1`
small and `M` large takes `M` large uniformly, not after the numbers of `thm:minimiser` of the
setting: in every set of it there are settings whose `R₂` exceeds `M`
(`ZeroCouplingSetting.frequently_not_layerCondition_regime`).  The filter
`ZeroCouplingSetting.largeBlock` takes `M` large depending on these numbers, and
`ZeroCouplingSetting.wlRegime` is the refinement of `regime` by both.

## Main definitions

* `ZeroCouplingSetting.LayerCondition`: `L³ (R₂ + 1) M₁ ≤ M`, Core `eq:layer-condition` and
  `eq:block-size` for `M_c ≤ L^{-2} M`.
* `ZeroCouplingSetting.withBlockExp`: the setting with a larger block size.
* `ZeroCouplingSetting.minimiserThresholds`: the settings with `M₁` and `R₂` large and then `a^v_0`
  small depending on them.
* `ZeroCouplingSetting.largeBlock`: the settings whose block exponent is large depending on the
  log radius and the numbers of `thm:minimiser`.
* `ZeroCouplingSetting.wlRegime`: `minimiserThresholds ⊓ regime ⊓ largeBlock`, the settings of [WL]
  Appendix A.

## Main statements

* `ZeroCouplingSetting.eventually_wlRegime_iff`: what `∀ᶠ P in wlRegime G L` says.
* `ZeroCouplingSetting.eventually_minimiserThresholds`: eventually in `minimiserThresholds` the
  numbers `eM₁`, `R₂`, `a^v_0` are beyond given thresholds; for each of them eventually in
  `wlRegime`, `eventually_le_eM₁`, `eventually_le_R₂`, `eventually_a₀v_le`.
* `ZeroCouplingSetting.eventually_of_exists_minimiserThresholds`: a property of the numbers which
  holds beyond some thresholds, for every log radius, holds eventually in `wlRegime`.
* `ZeroCouplingSetting.minimiserThresholds_eq_comap`: the settings with numbers beyond the
  thresholds are the preimage of these numbers; `ZeroCouplingSetting.eventually_of_orbitRegime`:
  what holds eventually in `MinimiserConstants.orbitRegime` holds eventually in `wlRegime`, with a
  large block size `M_c` in `ZeroCouplingSetting.exists_eventually_of_orbitRegime`, and with a
  choice of what exists there in `ZeroCouplingSetting.exists_eventually_of_orbitRegime_exists_mem`.
* `ZeroCouplingSetting.wlRegime_neBot`: there are such settings, for a compact connected group and
  an odd `L ≥ 49`.
* `ZeroCouplingSetting.eventually_layerCondition`: the layer condition holds in the refinement.
* `ZeroCouplingSetting.frequently_not_layerCondition_regime`: it fails at settings of every set of
  `regime`.
* `ZeroCouplingSetting.LayerCondition.exists_eMc`: under the layer condition there is a block size
  `M_c` of the minimal sequences with `M_c ≥ L (R₂ + 1) M₁` and `L² M_c ≤ M`.

## References

* [WL] Appendix A (`app:constants`), Stages 2 and 3.
* Core `def:minimal-sequence`, `eq:layer-condition`, `def:parameters`, `eq:block-size`,
  `cor:propagators`, `lem:base-setting`, `lem:critical-regular`, `thm:minimiser`,
  `thm:background-field`, `eq:data-action-numbers`, `sec:constants`.
-/

@[expose] public section

open Filter

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- **The layer condition** `L³ (R₂ + 1) M₁ ≤ M` on the block size `M = L^e` of a setting (Core
`eq:layer-condition`: the block size `M_c` of the minimal sequences is a power of `L` with
`M_c ≥ L (R₂ + 1) M₁`; `def:parameters`, `eq:block-size`: `L² M_c ≤ L² M₂ ≤ M`).  [WL] Appendix A
(Stage 3) chooses `M` after `M₁` and `R₂`, so that it holds.  It is the condition which the
constants of the densities (`DensityConstants.L_mul_R₂_add_one_mul_M₁_le`,
`DensityConstants.eMc_add_two_le`) put on a setting whose numbers they share. -/
def LayerCondition : Prop :=
  L ^ 3 * (P.K.R₂ + 1) * P.K.M₁ ≤ L ^ P.e

/-- **Under the layer condition there is a block size `M_c = L^{eMc}` of the minimal sequences**
with `M_c ≥ L (R₂ + 1) M₁` and `L² M_c ≤ M`: the fields `L_mul_R₂_add_one_mul_M₁_le` and
`eMc_add_two_le` of the constants of the densities can be met with the numbers of the setting. -/
theorem LayerCondition.exists_eMc {P : ZeroCouplingSetting G L} (h : P.LayerCondition) :
    ∃ eMc : ℕ, eMc + 2 ≤ P.e ∧ L * (P.K.R₂ + 1) * P.K.M₁ ≤ L ^ eMc := by
  have hL : 3 ≤ L := P.three_le_L
  have hx : 1 ≤ (P.K.R₂ + 1) * P.K.M₁ :=
    Nat.one_le_iff_ne_zero.2 (by have := P.K.M₁_pos; positivity)
  have h3 : L ^ 3 ≤ L ^ P.e := by
    calc L ^ 3 = L ^ 3 * 1 := (mul_one _).symm
      _ ≤ L ^ 3 * ((P.K.R₂ + 1) * P.K.M₁) := Nat.mul_le_mul_left _ hx
      _ = L ^ 3 * (P.K.R₂ + 1) * P.K.M₁ := (mul_assoc _ _ _).symm
      _ ≤ L ^ P.e := h
  have he : 3 ≤ P.e := (Nat.pow_le_pow_iff_right (by omega)).1 h3
  refine ⟨P.e - 2, by omega, Nat.le_of_mul_le_mul_left ?_ (pow_pos (by omega : 0 < L) 2)⟩
  calc L ^ 2 * (L * (P.K.R₂ + 1) * P.K.M₁) = L ^ 3 * (P.K.R₂ + 1) * P.K.M₁ := by ring
    _ ≤ L ^ P.e := h
    _ = L ^ 2 * L ^ (P.e - 2) := by rw [← pow_add]; congr 1; omega

/-- **The setting with the larger block exponent `e ≥ P.e`**: the conditions of a setting on the
block size are lower bounds. -/
def withBlockExp (e : ℕ) (he : P.e ≤ e) : ZeroCouplingSetting G L :=
  { P with
    e := e
    eM₁_le := P.eM₁_le.trans he
    R₂_mul_le := P.R₂_mul_le.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := P.three_le_L; omega) he)) }

variable {P} {e : ℕ} {he : P.e ≤ e}

@[simp] theorem withBlockExp_e : (P.withBlockExp e he).e = e := rfl

@[simp] theorem withBlockExp_r : (P.withBlockExp e he).r = P.r := rfl

@[simp] theorem withBlockExp_K : (P.withBlockExp e he).K = P.K := rfl

variable (G L)

/-- **The settings whose numbers `M₁ = L^{eM₁}`, `R₂`, `a^v_0` of `thm:minimiser` are beyond
thresholds** (`MinimiserThresholds`): the infimum, over the functions `T` of the log radius with
values the thresholds, of the sets of the settings whose numbers are beyond `T(r_G)`, that is
`e₀ ≤ eM₁`, `R₀ ≤ R₂` and `a^v_0 ≤ ā₀(eM₁, R₂)`.

This is the order in which the Core chooses these numbers, among those which depend on `L` and `G`
only (Core `sec:constants`; [WL] `app:constants`, stage 2):
* `e₀`: `M₁` is the number of `thm:propagators`, a power of `L` which is at least the sizes of the
  walks (`cor:propagators`), "increased if necessary" (`thm:minimiser`);
* `R₀`: then `R₂ = max {R₃, ⌈ϱ_s / M₁⌉, ⌈ϱ_b / M₁⌉, L (20 + 5 R₁) + 6}` (the proof of
  `thm:minimiser`, "Constants").  This is bounded in `M₁`, so the floor need not depend on `eM₁`:
  `ϱ_s` is the maximum of `6 L R₁ M₁` and of numbers without `M₁` (`lem:base-setting`), and
  `R₃ = max {R_q, ⌈(L + 1) (D_lc + 5) / M₁⌉}` with `D_lc = r_lc + (R_q + 2) M₁ + 2` and
  `R_q = max {R₁, ⌈ϱ_b / M₁⌉}` (the proof of `lem:critical-regular`);
* `ā₀`: then `a^v_0`, at most `min {c_lc, L⁻² c'₄, c_cc, c_set, L⁻² c₆}` and with
  `(20 L + 3 R₁) M₁ L³ a^v_0 ≤ c'₅` and `2 (M₁ + 1) C_pf a^v_0 ≤ min {c₅, a₅}` (`thm:minimiser` and
  the same place), bounds in terms of `M₁` and `R₁ ≤ R₂`.

The ceiling does not depend on `B₃`, on `a^v_1`, which the Core chooses after `a^v_0`, or on the
block size `M = L^e`.  Of these numbers a later result changes `a^v_1` only: `thm:background-field`
takes it smaller at the same `M₁`, `R₂`, `a^v_0`.  The bound `r_⋆` of `eq:data-action-numbers`,
formed with the numbers of `thm:background-field`, is one on `B₃ ε₁` for the
regularity `ε₁` of the data, which is chosen after `a^v_1`. -/
def minimiserThresholds : Filter (ZeroCouplingSetting G L) :=
  ⨅ T : ℝ → MinimiserThresholds, 𝓟 {P | (T P.r).Holds P.K}

/-- The basis of `minimiserThresholds`: the settings with numbers beyond `T(r_G)`. -/
theorem hasBasis_minimiserThresholds :
    (minimiserThresholds G L).HasBasis (fun _ : ℝ → MinimiserThresholds ↦ True)
      fun T ↦ {P | (T P.r).Holds P.K} :=
  hasBasis_iInf_principal fun T T' ↦ ⟨fun r ↦ T r ⊔ T' r,
    fun _ h ↦ (MinimiserThresholds.holds_sup.1 h).1,
    fun _ h ↦ (MinimiserThresholds.holds_sup.1 h).2⟩

/-- **The settings with numbers beyond the thresholds are the preimage of these numbers**: the
filter of the settings is the preimage of `MinimiserConstants.beyondThresholds`, taken at every log
radius, under `P ↦ (r_G, K)`. -/
theorem minimiserThresholds_eq_comap :
    minimiserThresholds G L = comap (fun P ↦ (⟨P.r, P.K⟩ : Σ r, MinimiserConstants G r L))
      (⨆ r, map (Sigma.mk r) (MinimiserConstants.beyondThresholds G L r)) := by
  ext s
  rw [(hasBasis_minimiserThresholds G L).mem_iff, mem_comap]
  constructor
  · rintro ⟨T, -, hT⟩
    refine ⟨{σ | (T σ.1).Holds σ.2}, mem_iSup.2 fun r ↦ ?_, hT⟩
    exact (MinimiserConstants.hasBasis_beyondThresholds G L r).mem_of_mem (i := T r) trivial
  · rintro ⟨t, ht, hs⟩
    have h (r : ℝ) := (MinimiserConstants.hasBasis_beyondThresholds G L r).mem_iff.1
      (mem_iSup.1 ht r)
    choose T _ hT using h
    exact ⟨T, trivial, fun P hP ↦ hs (hT P.r hP)⟩

/-- **The settings whose block exponent is large depending on the numbers of `thm:minimiser`**:
the infimum, over the functions `B` of the log radius and the numbers of `thm:minimiser`, of the
sets of the settings with `B(r_G, K) ≤ e`.  A property holds eventually in it iff it holds for `e`
beyond a bound which depends on `r_G` and `K` only (`eventually_wlRegime_iff`), the order of
choices of [WL] Appendix A, Stage 3. -/
def largeBlock : Filter (ZeroCouplingSetting G L) :=
  ⨅ B : (Σ r, MinimiserConstants G r L) → ℕ, 𝓟 {P | B ⟨P.r, P.K⟩ ≤ P.e}

theorem hasBasis_largeBlock :
    (largeBlock G L).HasBasis (fun _ : (Σ r, MinimiserConstants G r L) → ℕ ↦ True)
      fun B ↦ {P | B ⟨P.r, P.K⟩ ≤ P.e} :=
  hasBasis_iInf_principal fun B₁ B₂ ↦ ⟨fun s ↦ max (B₁ s) (B₂ s),
    fun P (h : max _ _ ≤ P.e) ↦ (le_max_left _ _).trans h,
    fun P (h : max _ _ ≤ P.e) ↦ (le_max_right _ _).trans h⟩

/-- **The settings of the construction of [WL]** ([WL] Appendix A), in the order of choice of their
numbers (`minimiserThresholds ⊓ regime ⊓ largeBlock`): of the numbers of `thm:minimiser`, `M₁` and
`R₂` large and then `a^v_0` small depending on them (Core `thm:minimiser`; [WL] stage 2); then
`a^v_1` small; then the block size `M = L^e` large, beyond a bound and beyond a bound in terms of
`r_G` and all the numbers of `thm:minimiser` of the setting (stage 3). -/
def wlRegime : Filter (ZeroCouplingSetting G L) :=
  minimiserThresholds G L ⊓ regime G L ⊓ largeBlock G L

theorem wlRegime_le_minimiserThresholds : wlRegime G L ≤ minimiserThresholds G L :=
  inf_le_left.trans inf_le_left

theorem wlRegime_le_regime : wlRegime G L ≤ regime G L :=
  inf_le_left.trans inf_le_right

theorem wlRegime_le_largeBlock : wlRegime G L ≤ largeBlock G L :=
  inf_le_right

/-- The basis of `wlRegime`: the settings with numbers beyond `T(r_G)`, `2 B₃ a^v_1 ≤ α`,
`M_c ≤ L^e` and `B(r_G, K) ≤ e`, for `α > 0`. -/
theorem hasBasis_wlRegime :
    (wlRegime G L).HasBasis
      (fun i : ((ℝ → MinimiserThresholds) × (ℝ × ℕ)) × ((Σ r, MinimiserConstants G r L) → ℕ) ↦
        0 < i.1.2.1)
      fun i ↦ {P | (i.1.1 P.r).Holds P.K ∧
        (2 * P.K.B₃ * P.K.a₁v ≤ i.1.2.1 ∧ i.1.2.2 ≤ L ^ P.e) ∧ i.2 ⟨P.r, P.K⟩ ≤ P.e} :=
  (((hasBasis_minimiserThresholds G L).inf (hasBasis_regime G L)).inf
    (hasBasis_largeBlock G L)).congr (fun _ ↦ by simp)
      fun _ _ ↦ Set.ext fun _ ↦ and_assoc

variable {G L}

/-- A property holds in `wlRegime` iff for some thresholds `T(r_G)`, `α > 0`, `M_c` and bound
`B(r_G, K)` it holds at every setting with numbers beyond `T(r_G)`, `2 B₃ a^v_1 ≤ α`, `M_c ≤ L^e`
and `B(r_G, K) ≤ e`. -/
theorem eventually_wlRegime_iff {Q : ZeroCouplingSetting G L → Prop} :
    (∀ᶠ P in wlRegime G L, Q P) ↔ ∃ T : ℝ → MinimiserThresholds, ∃ α > (0 : ℝ), ∃ (Mc : ℕ)
      (B : (Σ r, MinimiserConstants G r L) → ℕ), ∀ P : ZeroCouplingSetting G L,
        (T P.r).Holds P.K → 2 * P.K.B₃ * P.K.a₁v ≤ α → Mc ≤ L ^ P.e → B ⟨P.r, P.K⟩ ≤ P.e →
          Q P :=
  (hasBasis_wlRegime G L).eventually_iff.trans
    ⟨fun ⟨i, hi, h⟩ ↦ ⟨i.1.1, i.1.2.1, hi, i.1.2.2, i.2,
        fun _ h₁ h₂ h₃ h₄ ↦ h ⟨h₁, ⟨h₂, h₃⟩, h₄⟩⟩,
      fun ⟨T, α, hα, Mc, B, h⟩ ↦ ⟨((T, (α, Mc)), B), hα,
        fun P ⟨h₁, ⟨h₂, h₃⟩, h₄⟩ ↦ h P h₁ h₂ h₃ h₄⟩⟩

variable (G L)

/-- The order of choices in [WL] `app:constants`, stages 2 and 3, with the uniform
block bound expressed using `blockRegime`. -/
def wlBlockRegime : Filter (ZeroCouplingSetting G L) :=
  minimiserThresholds G L ⊓ blockRegime G L ⊓ largeBlock G L

/-- The block formulation of [WL] `app:constants` follows from the joint regime. -/
theorem wlRegime_le_wlBlockRegime : wlRegime G L ≤ wlBlockRegime G L :=
  inf_le_inf (inf_le_inf le_rfl (regime_le_blockRegime G L)) le_rfl

/-- The basis of [WL] `app:constants` without a separate bound on `a^v_1`. -/
theorem hasBasis_wlBlockRegime :
    (wlBlockRegime G L).HasBasis
      (fun _ : ((ℝ → MinimiserThresholds) × ℕ) × ((Σ r, MinimiserConstants G r L) → ℕ) ↦ True)
      fun i ↦ {P | (i.1.1 P.r).Holds P.K ∧ i.1.2 ≤ L ^ P.e ∧ i.2 ⟨P.r, P.K⟩ ≤ P.e} :=
  (((hasBasis_minimiserThresholds G L).inf (hasBasis_blockRegime G L)).inf
    (hasBasis_largeBlock G L)).congr (fun _ ↦ by simp)
      fun _ _ ↦ Set.ext fun _ ↦ and_assoc

variable {G L}

/-- The thresholds in [WL] `app:constants` suffice without a separate bound on `a^v_1`. -/
theorem eventually_wlBlockRegime_iff {Q : ZeroCouplingSetting G L → Prop} :
    (∀ᶠ P in wlBlockRegime G L, Q P) ↔ ∃ (T : ℝ → MinimiserThresholds) (Mc : ℕ)
      (B : (Σ r, MinimiserConstants G r L) → ℕ), ∀ P : ZeroCouplingSetting G L,
        (T P.r).Holds P.K → Mc ≤ L ^ P.e → B ⟨P.r, P.K⟩ ≤ P.e → Q P :=
  (hasBasis_wlBlockRegime G L).eventually_iff.trans
    ⟨fun ⟨i, _, h⟩ ↦ ⟨i.1.1, i.1.2, i.2, fun _ h₁ h₂ h₃ ↦ h ⟨h₁, h₂, h₃⟩⟩,
      fun ⟨T, Mc, B, h⟩ ↦ ⟨((T, Mc), B), trivial, fun P ⟨h₁, h₂, h₃⟩ ↦ h P h₁ h₂ h₃⟩⟩

variable (G L) in
/-- At stage 2 of [WL] `app:constants`, the ceiling on `a^v_0` already controls
`2 B₃ a^v_1` by Core `thm:minimiser`. -/
theorem wlRegime_eq_wlBlockRegime : wlRegime G L = wlBlockRegime G L := by
  refine le_antisymm (wlRegime_le_wlBlockRegime G L) ?_
  intro s hs
  obtain ⟨T, α, hα, Mc, B, h⟩ := eventually_wlRegime_iff.1 (eventually_mem_set.2 hs)
  let U : MinimiserThresholds := ⟨0, 0, fun _ _ ↦ α, fun _ _ ↦ hα⟩
  refine eventually_mem_set.1 (eventually_wlBlockRegime_iff.2
    ⟨fun r ↦ T r ⊔ U, Mc, B, fun P hP ↦ ?_⟩)
  obtain ⟨hT, hU⟩ := MinimiserThresholds.holds_sup.1 hP
  exact h P hT (P.K.two_mul_B₃_mul_a₁v_le.trans hU.a₀v_le)

/-- **The numbers `eM₁`, `R₂`, `a^v_0` are eventually beyond given thresholds** (Core
`thm:minimiser`, "Constants"), which may depend on the log radius. -/
theorem eventually_minimiserThresholds (T : ℝ → MinimiserThresholds) :
    ∀ᶠ P in minimiserThresholds G L, (T P.r).Holds P.K :=
  (hasBasis_minimiserThresholds G L).mem_of_mem (i := T) trivial

/-- **A property of the log radius and the numbers of `thm:minimiser` which holds beyond some
thresholds holds eventually in `wlRegime`**: for every log radius `r` of `G` there are thresholds
such that it holds at all numbers beyond them.  The thresholds are asked for at the log radii of `G`
only, on purpose: a setting has a log radius, and the theorems which give thresholds suppose one. -/
theorem eventually_of_exists_minimiserThresholds {Q : ∀ r, MinimiserConstants G r L → Prop}
    (h : ∀ r, G.IsLogRadius r → ∃ T : MinimiserThresholds, ∀ K : MinimiserConstants G r L,
      T.Holds K → Q r K) :
    ∀ᶠ P in wlRegime G L, Q P.r P.K := by
  choose! T hT using h
  filter_upwards [wlRegime_le_minimiserThresholds G L (eventually_minimiserThresholds T)] with P hP
  exact hT P.r P.isLogRadius P.K hP

/-- **What holds eventually at the numbers of `thm:minimiser` holds at the settings of the
construction**: a property of the log radius and of the numbers `K` which holds, for every log
radius, eventually in `MinimiserConstants.orbitRegime` holds eventually in `wlRegime`. -/
theorem eventually_of_orbitRegime
    {Q : ∀ r, G.IsLogRadius r → MinimiserConstants G r L → Prop}
    (h : ∀ r (hr : G.IsLogRadius r), ∀ᶠ K in MinimiserConstants.orbitRegime L hr
      G.lieInput_of_compactSpace, Q r hr K) :
    ∀ᶠ P in wlRegime G L, Q P.r P.isLogRadius P.K := by
  have h' := eventually_of_exists_minimiserThresholds (G := G) (L := L)
    (Q := fun r K ↦ ∀ hr : G.IsLogRadius r, K.IsMinimalOrbit hr G.lieInput_of_compactSpace →
      Q r hr K) fun r hr ↦
    (MinimiserConstants.eventually_orbitRegime_iff.1 (h r hr)).imp fun _ hT K hK _ ↦ hT K hK
  exact h'.mono fun P hP ↦ hP P.isLogRadius P.isMinimalOrbit

/-- **A choice, at the settings of the construction, of what exists eventually at the numbers of
`thm:minimiser`**: if, for every log radius, eventually in `MinimiserConstants.orbitRegime` there
is an element of a nonempty set `s` with a property, then there is one function `a` of the log
radius and the numbers `K`, with values in `s`, which has the property eventually in `wlRegime`.
This is how the sources choose a number after `K` and before what follows it, such as the rate
`δ₂` of `thm:background-field` or the block size `M_c`. -/
theorem exists_eventually_of_orbitRegime_exists_mem {α : Type*} {s : Set α} (hs : s.Nonempty)
    {Q : ∀ r, G.IsLogRadius r → MinimiserConstants G r L → α → Prop}
    (h : ∀ r (hr : G.IsLogRadius r), ∀ᶠ K in MinimiserConstants.orbitRegime L hr
      G.lieInput_of_compactSpace, ∃ a ∈ s, Q r hr K a) :
    ∃ a : (Σ r, MinimiserConstants G r L) → α, (∀ σ, a σ ∈ s) ∧ ∀ᶠ P in wlRegime G L,
      Q P.r P.isLogRadius P.K (a ⟨P.r, P.K⟩) := by
  have key (σ : Σ r, MinimiserConstants G r L) : ∃ a ∈ s, ∀ hr : G.IsLogRadius σ.1,
      (∃ a ∈ s, Q σ.1 hr σ.2 a) → Q σ.1 hr σ.2 a := by
    by_cases h : ∃ hr : G.IsLogRadius σ.1, ∃ a ∈ s, Q σ.1 hr σ.2 a
    · obtain ⟨hr, a, ha, hQ⟩ := h
      exact ⟨a, ha, fun _ _ ↦ hQ⟩
    · exact ⟨hs.some, hs.some_mem, fun hr h' ↦ absurd ⟨hr, h'⟩ h⟩
  choose a ha hQ using key
  exact ⟨a, ha, (eventually_of_orbitRegime h).mono fun P hP ↦ hQ ⟨P.r, P.K⟩ P.isLogRadius hP⟩

/-- **A choice, at the settings of the construction, of what exists eventually at the numbers of
`thm:minimiser`**: `exists_eventually_of_orbitRegime_exists_mem` with no condition on the values. -/
theorem exists_eventually_of_orbitRegime_exists {α : Type*} [Nonempty α]
    {Q : ∀ r, G.IsLogRadius r → MinimiserConstants G r L → α → Prop}
    (h : ∀ r (hr : G.IsLogRadius r), ∀ᶠ K in MinimiserConstants.orbitRegime L hr
      G.lieInput_of_compactSpace, ∃ a, Q r hr K a) :
    ∃ a : (Σ r, MinimiserConstants G r L) → α, ∀ᶠ P in wlRegime G L,
      Q P.r P.isLogRadius P.K (a ⟨P.r, P.K⟩) :=
  let ⟨a, _, ha⟩ := exists_eventually_of_orbitRegime_exists_mem Set.univ_nonempty fun r hr ↦
    (h r hr).mono fun _ ⟨a, ha⟩ ↦ ⟨a, Set.mem_univ a, ha⟩
  ⟨a, ha⟩

/-- **What holds eventually at the numbers of `thm:minimiser` and then for every large block size
`M_c` holds at the settings of the construction**, for every `M_c = L^{eMc}` beyond a function `f`
of the log radius and the numbers `K`. The block size of a step can be chosen beyond `f`
(`exists_eventually_isStepConstants`). -/
theorem exists_eventually_of_orbitRegime
    {Q : ∀ r, G.IsLogRadius r → MinimiserConstants G r L → ℕ → Prop}
    (h : ∀ r (hr : G.IsLogRadius r), ∀ᶠ K in MinimiserConstants.orbitRegime L hr
      G.lieInput_of_compactSpace, ∀ᶠ eMc in atTop, Q r hr K eMc) :
    ∃ f : (Σ r, MinimiserConstants G r L) → ℕ, ∀ᶠ P in wlRegime G L,
      ∀ eMc ≥ f ⟨P.r, P.K⟩, Q P.r P.isLogRadius P.K eMc :=
  exists_eventually_of_orbitRegime_exists fun r hr ↦ (h r hr).mono fun _ ↦ eventually_atTop.1

/-- **`eM₁` is eventually large**: `e₀(r_G) ≤ eM₁`, for `M₁ = L^{eM₁}` "increased if necessary"
(Core `thm:minimiser`, `cor:propagators`). -/
theorem eventually_le_eM₁ (e₀ : ℝ → ℕ) : ∀ᶠ P in wlRegime G L, e₀ P.r ≤ P.K.eM₁ :=
  eventually_of_exists_minimiserThresholds (Q := fun r K ↦ e₀ r ≤ K.eM₁)
    fun r _ ↦ ⟨{ (default : MinimiserThresholds) with e₀ := e₀ r }, fun _ h ↦ h.e₀_le⟩

/-- **`R₂` is eventually large**: `R₀(r_G) ≤ R₂` (Core `thm:minimiser`, "Constants"). -/
theorem eventually_le_R₂ (R₀ : ℝ → ℕ) : ∀ᶠ P in wlRegime G L, R₀ P.r ≤ P.K.R₂ :=
  eventually_of_exists_minimiserThresholds (Q := fun r K ↦ R₀ r ≤ K.R₂)
    fun r _ ↦ ⟨{ (default : MinimiserThresholds) with R₀ := R₀ r }, fun _ h ↦ h.R₀_le⟩

/-- **`a^v_0` is eventually small depending on `eM₁` and `R₂`**: `a^v_0 ≤ ā₀(r_G, eM₁, R₂)`, for a
ceiling which is positive at the log radii of `G` (Core `thm:minimiser` and its "Constants": the
bounds of `a^v_0` in terms of `M₁` and `R₁`). -/
theorem eventually_a₀v_le {ā₀ : ℝ → ℕ → ℕ → ℝ}
    (hā₀ : ∀ r, G.IsLogRadius r → ∀ e R, 0 < ā₀ r e R) :
    ∀ᶠ P in wlRegime G L, P.K.a₀v ≤ ā₀ P.r P.K.eM₁ P.K.R₂ :=
  eventually_of_exists_minimiserThresholds (Q := fun r K ↦ K.a₀v ≤ ā₀ r K.eM₁ K.R₂)
    fun r hr ↦
      ⟨{ (default : MinimiserThresholds) with ā₀ := ā₀ r, ā₀_pos := hā₀ r hr }, fun _ h ↦ h.a₀v_le⟩

/-- **The block exponent is eventually beyond every bound in terms of `r_G` and `K`.** -/
theorem eventually_le_blockExp (B : (Σ r, MinimiserConstants G r L) → ℕ) :
    ∀ᶠ P in wlRegime G L, B ⟨P.r, P.K⟩ ≤ P.e :=
  wlRegime_le_largeBlock G L <| (hasBasis_largeBlock G L).mem_of_mem (i := B) trivial

/-- **The layer condition holds eventually in `wlRegime`**: `L³ (R₂ + 1) M₁ ≤ L^e` for `e` beyond
`L³ (R₂ + 1) M₁`. -/
theorem eventually_layerCondition : ∀ᶠ P in wlRegime G L, P.LayerCondition := by
  filter_upwards [eventually_le_blockExp fun s ↦ L ^ 3 * (s.2.R₂ + 1) * s.2.M₁] with P hP
  exact (Nat.lt_pow_self (by have := P.three_le_L; omega)).le.trans
    (Nat.pow_le_pow_right (by have := P.three_le_L; omega) hP)

variable (G) in
/-- **There are settings of the construction of [WL]** for a compact connected group and an odd
`L ≥ 49`: a setting beyond the thresholds on the numbers of `thm:minimiser`, with `a^v_1` small and
the block size large (`exists_minimiserThresholds_regime`), with its block exponent raised beyond
the bound in terms of these numbers (`withBlockExp`). -/
theorem wlRegime_neBot [ConnectedSpace G.carrier] (hL : Odd L) (h49 : 49 ≤ L) :
    (wlRegime G L).NeBot := by
  refine (hasBasis_wlRegime G L).neBot_iff.2 ?_
  rintro ⟨⟨T, i⟩, B⟩ hi
  obtain ⟨P, ⟨he, hR, ha⟩, h₁, h₂⟩ := exists_minimiserThresholds_regime G hL h49 T hi i.2
  refine ⟨P.withBlockExp (P.e + B ⟨P.r, P.K⟩) (Nat.le_add_right _ _), ⟨he, hR, ha⟩,
    ⟨h₁, h₂.trans ?_⟩, Nat.le_add_left _ _⟩
  exact Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)

variable (G) in
/-- **The layer condition fails at settings of every set of `regime`**, for a compact connected
group and an odd `L ≥ 49`: a setting of a set of the regime with its `R₂` raised above `L^e`
(`MinimiserConstants.IsMinimalOrbit.mono`) and its separation `R` raised with it is still in the
set.  So `regime` does not take the block size after the numbers of `thm:minimiser`, and
`wlRegime` is a proper refinement where it matters. -/
theorem frequently_not_layerCondition_regime [ConnectedSpace G.carrier] (hL : Odd L)
    (h49 : 49 ≤ L) : ∃ᶠ P in regime G L, ¬ P.LayerCondition := by
  have hne := regime_neBot G hL h49
  rw [Filter.Frequently]
  intro hev
  obtain ⟨α, hα, Mc, h⟩ := eventually_regime_iff.1 hev
  obtain ⟨P₀, h₁, h₂⟩ := (hasBasis_regime G L).neBot_iff.1 hne (i := (α, Mc)) hα
  let K' : MinimiserConstants G P₀.r L :=
    { P₀.K with
      R₂ := P₀.K.R₂ + L ^ P₀.e
      twentyOne_mul_le_R₂ := le_trans P₀.K.twentyOne_mul_le_R₂ (Nat.le_add_right _ _)
      minimiserFloors_snd_le := le_trans P₀.K.minimiserFloors_snd_le (Nat.le_add_right _ _) }
  let P : ZeroCouplingSetting G L :=
    { P₀ with
      K := K'
      isMinimalOrbit := P₀.isMinimalOrbit.mono le_rfl (Nat.le_add_right _ _) rfl le_rfl le_rfl
      R := P₀.R + K'.R₂ * L ^ P₀.K.eM₁
      twentySeven_le_R := le_trans P₀.twentySeven_le_R (Nat.le_add_right _ _)
      eM₁_le := P₀.eM₁_le
      R₂_mul_le := by
        have : 1 ≤ L ^ P₀.e := Nat.one_le_pow _ _ (by omega)
        change K'.R₂ * L ^ P₀.K.eM₁ ≤ (P₀.R + K'.R₂ * L ^ P₀.K.eM₁) * L ^ P₀.e
        calc K'.R₂ * L ^ P₀.K.eM₁ ≤ P₀.R + K'.R₂ * L ^ P₀.K.eM₁ := Nat.le_add_left _ _
          _ = (P₀.R + K'.R₂ * L ^ P₀.K.eM₁) * 1 := (mul_one _).symm
          _ ≤ _ := Nat.mul_le_mul_left _ this }
  refine h P h₁ h₂ fun hP ↦ ?_
  have hx : 1 ≤ L ^ 3 * P.K.M₁ := Nat.one_le_iff_ne_zero.2 (by have := P.K.M₁_pos; positivity)
  have : P.K.R₂ + 1 ≤ L ^ P.e :=
    calc P.K.R₂ + 1 = (P.K.R₂ + 1) * 1 := (mul_one _).symm
      _ ≤ (P.K.R₂ + 1) * (L ^ 3 * P.K.M₁) := Nat.mul_le_mul_left _ hx
      _ = L ^ 3 * (P.K.R₂ + 1) * P.K.M₁ := by ring
      _ ≤ L ^ P.e := hP
  change P₀.K.R₂ + L ^ P₀.e + 1 ≤ L ^ P₀.e at this
  omega

end ZeroCouplingSetting

end WilsonLoop

end CoreLean
