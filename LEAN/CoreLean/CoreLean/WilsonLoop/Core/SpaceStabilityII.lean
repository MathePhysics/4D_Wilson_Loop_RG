module

public import CoreLean.SS6p
public import CoreLean.WilsonLoop.Core.SpaceStability

/-!
# The moves keep the pairs in the spaces — `prop:space-stability`(ii)

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) `prop:space-stability`(ii): there are numbers
`a₆ ∈ (0, ½c₁₃]` and `c₁₅ > 0`, depending on `L` and `G` only, such that for `α₀, α₁ ≤ a₆` the
moved pair (`eq:moved-pair`) of a representative of `𝔘^c_j(X; ½α₀, ½α₁)` by a field `𝐀` and a
function `ψ'` with values in `𝔤^c` whose five numbers of `eq:shift-domain` are at most
`ρ ≤ c₁₅ min{α₀, α₁}` belongs to `𝔘^c_j(X; α₀, α₁)`.  This file states it for our pairs, with
upstream's quantifiers (`RetainedSmallField.space_stability_ii`): the numbers are given for the
constants `P₀` of the derived configurations and are uniform in the cube system.

The proof has three parts.  The conditions (i)–(iii) follow from `prop:space-stability`(i)
(`IsPairSpaceRep.exists_move_half`).  The bounds of the condition (iv), `eq:pair-space-derived`
with `α₀` for the derived configurations of the moved configuration, are upstream's
`space_stability_ii` (`exists_derivedBounds_move`).  The charts of the condition (iv) follow from
these bounds: the bounds include the hypotheses of `def:derived-minimiser` for the moved
configuration, and the charts of the configuration of the representative are rebuilt at their
bases for the deviations of the moved configuration (`CorePairSetting.derived_of_derivedBounds`).

## Main definitions

* `CoreLean.WilsonLoop.IsHalfRepMove`: the hypotheses of `prop:space-stability`(ii) on the pair
  and the move: a representative of `𝔘^c_j(X; ½α₀, ½α₁)` with its condition (iv), and a field and
  a function with values in `𝔤^c` whose five numbers of `eq:shift-domain` are at most `ρ`;
  `PairOn.IsMoveBy.isHalfRepMove`: so are the moves of the sets of the constructions
  (`def:evaluation-pairs`(iii)) of such a representative.

## Main statements

* `CoreLean.WilsonLoop.IsPairSpaceRep.exists_move_half`: the conditions (i)–(iii) of the moved pair
  with `(α₀, α₁, α₀)`.
* `CoreLean.WilsonLoop.exists_derivedBounds_move`: the bounds of the condition (iv) of the moved
  pair.
* `CoreLean.WilsonLoop.pairConfig_movedPair`: upstream's moved configuration is ours.
* `CoreLean.WilsonLoop.exists_spaceStability_ii`: **`prop:space-stability`(ii)**;
  `exists_move_mem_pairSpace`, the membership in `𝔘^c_j(X; α₀, α₁)`.
* `CoreLean.WilsonLoop.CorePairSetting.derived_iff`: our condition (iv) is upstream's, for the
  transported real part and pair.

## Implementation notes

* **The bounds of (iv).**  Upstream proves them in `RetainedSmallField.space_stability_ii`
  (through `moved_order_bound`: the disc of configurations and the lemma of Schwarz of the Core's
  proof) for upstream's pairs; our representatives with their condition (iv) are upstream's pairs
  with the same constants (`IsPairSpaceRep.pairConditions`, `CorePairSetting.derived_iff`), so
  `exists_derivedBounds_move` is upstream's conclusion read back.  Its side condition
  `2(27 + L) M_c ≤ M` follows from `L ≥ 9` (`PairSetting.two_mul_mul_pow_mc_le`).
* **The charts of (iv).**  Our condition (iv) asks the derived configurations to be defined
  (`DerivedCharts`, a chart of `lem:support-moved-minimiser`); upstream's asks the hypotheses of
  `def:derived-minimiser` only.  The Core proves it in the proof of (ii), "The data": the
  deviation of the data of the moved configuration from the data `V₀` of `U` is defined and small.
  These are the hypotheses of `def:derived-minimiser`, which upstream's bounds include; the base
  `U₀` of a chart depends on `U` only, so the chart of the representative's configuration gives
  one of the moved configuration at the same base (`HasDerivedChart.of_derivedHypotheses`,
  through upstream's uniform theorem).
* The Core's consequence for the terms (`eq:shifted-term`, holomorphy and the bound
  `E₀e^{-κd_j(X)}`) is not stated here (see `exists_spaceStability_ii`).

## References

* Core `prop:space-stability`(ii), `def:pair-space`(iv), `eq:pair-space-derived`,
  `def:derived-minimiser`, `lem:support-moved-minimiser`, `thm:background-field`.
-/

@[expose] public section

open Set

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open Lattices RetainedSmallField RetainedVariational

/-! ### The condition (iv) as upstream's -/

/-- **Our condition (iv) is upstream's** (Core, `def:pair-space`(iv)): for a pair on the bonds of
`X` and a real part, the condition is upstream's `DerivedCharts ∧ DerivedBounds` on the closed
union of the cells of `X`, for upstream's real part `U.toSupportedOfEq` and upstream's pair
`pairOnEquiv q`. -/
theorem CorePairSetting.derived_iff [NeZero N] {C : CubeSystem} {G : GaugeGroup N}
    (Q : CorePairSetting N C G) {j : ℕ} {X : Finset (Site C.size)} {α₀ : ℝ} {q : PairOn N X}
    {U : SupportField G X} :
    Q.Derived j X α₀ (U.extend 1).toConfig q.toConfig ↔
      DerivedCharts C.seqDom Q.consts Q.eMc Q.pair.mc_le Q.pair.m₁_le j (C.toTorus X)
          (supportedConfigValue C.seqDom (fineSet C.seqDom (C.toTorus X))
            (U.toSupportedOfEq (C.fineSet_toTorus X)))
          (pairConfig C.seqDom (pairOnEquiv (C.fineSet_toTorus X) q)) ∧
        DerivedBounds C.seqDom Q.consts Q.eMc Q.pair.mc_le Q.pair.m₁_le j (C.toTorus X) α₀
          (supportedConfigValue C.seqDom (fineSet C.seqDom (C.toTorus X))
            (U.toSupportedOfEq (C.fineSet_toTorus X)))
          (pairConfig C.seqDom (pairOnEquiv (C.fineSet_toTorus X) q)) := by
  rw [SupportField.supportedConfigValue_toSupportedOfEq, pairConfig_eq_cast (C.fineSet_toTorus X),
    Equiv.symm_apply_apply]
  rfl

/-- **Upstream's moved configuration is ours** (Core `eq:moved-pair`): the first entry of
upstream's moved pair `movedPair` of the transported pair, by the transported field, is the first
entry of the transported moved pair `PairOn.move`, at the spacing `a₀` of the sequence; so are
their configurations (the function `ψ'` enters the second entries only). -/
theorem pairConfig_movedPair [NeZero N] {n : ℕ} [NeZero n] {S' : SeqDom}
    {h : n = SequenceAverages.N0 S'} {X : Finset (Site n)} {X' : Set (Tor (ellT S'.L S'.mT))}
    (hX : fineSet S' X' = Site.cast h '' (X : Set (Site n))) {G : GaugeGroup N}
    (hG : G.LieInput) (q : PairOn N X) (A : Form1 N n) (ψ₀ : Form0 N n)
    (ψ : Form0 N (SequenceAverages.N0 S')) :
    pairConfig S' (movedPair S' hG (pairOnEquiv hX q) (Form1.cast h A) ψ) =
      (q.move (PairConcrete.aC S') hG A ψ₀).toConfig.cast h := by
  have h₁ : (movedPair S' hG (pairOnEquiv hX q) (Form1.cast h A) ψ).1 =
      (pairOnEquiv hX (q.move (PairConcrete.aC S') hG A ψ₀)).1 := by
    funext b
    obtain ⟨b, rfl⟩ := (bondsInEquivOfEq hX).surjective b
    rw [pairOnEquiv_apply_fst, Equiv.symm_apply_apply, PairOn.move_U]
    change MovedPlaquette.move (pairConfig S' (pairOnEquiv hX q)) (Form1.cast h A)
      (SequenceAverages.a0 S') b.1.1 (b.1.2.cast h) = _
    rw [MovedPlaquette.move, pairConfig_eq_cast hX, Equiv.symm_apply_apply, Config.cast_apply_cast,
      Form1.cast_apply_cast, PairOn.toConfig_of_mem q b.2, PairConcrete.aC, mul_smul]
  calc pairConfig S' (movedPair S' hG (pairOnEquiv hX q) (Form1.cast h A) ψ)
      = pairConfig S' (pairOnEquiv hX (q.move (PairConcrete.aC S') hG A ψ₀)) := by
        simp only [pairConfig, h₁]
    _ = _ := by rw [pairConfig_eq_cast hX, Equiv.symm_apply_apply]

/-! ### The hypotheses on the pair and the move -/

/-- **The hypotheses of `prop:space-stability`(ii) on the pair and the move**: `q` has the
representative `(U, A')` of `𝔘^c_j(X; ½α₀, ½α₁)` (the conditions (i)–(iii) with
`(½α₀, ½α₁, ½α₀)`, `IsPairSpaceRep`, and the condition (iv) with `½α₀`, `CorePairSetting.Derived`),
at a scale `j ≤ k`, and the field `𝐀 = A` and the function `ψ'` take their values in `𝔤^c` and have
the five numbers of `eq:shift-domain` at most `ρ` (`IsShiftOfSize`, with the transports of the real
part `U`).  The bounds `α₀, α₁ ≤ a₆` and `ρ ≤ c₁₅ min{α₀, α₁}` are not part of it: they are the
content of the proposition. -/
structure IsHalfRepMove [NeZero N] {C : CubeSystem} {G : GaugeGroup N} (P : PairSpaceParams N C G)
    (j : ℕ) (X : Finset (Site C.size)) (α₀ α₁ ρ : ℝ) (q : PairOn N X) (U : SupportField G X)
    (A' A : Form1 N C.size) (ψ : Form0 N C.size) : Prop where
  /-- The scale is at most `k`. -/
  j_le : j ≤ C.k
  /-- The conditions (i)–(iii) of `𝔘^c_j(X; ½α₀, ½α₁)`. -/
  rep : IsPairSpaceRep C G P.βd P.Br j (α₀ / 2) (α₁ / 2) (α₀ / 2) q U A'
  /-- The condition (iv) of `𝔘^c_j(X; ½α₀, ½α₁)`. -/
  derived : P.setting.Derived j X (α₀ / 2) (U.extend 1).toConfig q.toConfig
  /-- The field `𝐀` takes its values in `𝔤^c`. -/
  A_mem : ∀ μ x, A μ x ∈ G.lieC
  /-- The function `ψ'` takes its values in `𝔤^c`. -/
  ψ_mem : ∀ x, ψ x ∈ G.lieC
  /-- The five numbers of `eq:shift-domain` are at most `ρ`. -/
  shift : IsShiftOfSize C.toScales (U.extend 1).toConfig X j P.βd ρ A ψ

/-! ### The conditions (i)–(iii) -/

section Half

variable [NeZero N] {C : CubeSystem} {G : GaugeGroup N} (P : PairSpaceParams N C G) {j : ℕ}
  {X : Finset (Site C.size)} {α₀ α₁ ρ : ℝ} {q : PairOn N X} {U : SupportField G X}
  {A' A : Form1 N C.size} {ψ : Form0 N C.size}

/-- **The conditions (i)–(iii) of the moved pair** (Core, the proof of `prop:space-stability`(ii),
"The conditions (i)–(iii)"): the moved pair of a representative with `(½α₀, ½α₁, ½α₀)`,
`α₀, α₁ ≤ c₁₃`, by a field and a function with values in `𝔤^c` of the size `ρ` with
`C₂₂ρ ≤ ½α₀` and `4ρ ≤ α₁`, satisfies the conditions (i)–(iii) with `(α₀, α₁, α₀)` and the same
real part, by `prop:space-stability`(i). -/
theorem IsPairSpaceRep.exists_move_half [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hq : IsPairSpaceRep C G P.βd P.Br j (α₀ / 2) (α₁ / 2) (α₀ / 2) q U A') (hj : j ≤ C.k)
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hα₀c : α₀ ≤ spaceStabilityC13 N)
    (hα₁c : α₁ ≤ spaceStabilityC13 N) (hρc : ρ ≤ spaceStabilityC13 N)
    (hρ₀ : spaceStabilityC22 N * ρ ≤ α₀ / 2) (hρ₁ : 4 * ρ ≤ α₁) (hA : ∀ μ x, A μ x ∈ G.lieC)
    (hψ : ∀ x, ψ x ∈ G.lieC)
    (hs : IsShiftOfSize C.toScales (U.extend 1).toConfig X j P.βd ρ A ψ) :
    ∃ A'' : Form1 N C.size, IsPairSpaceRep C G P.βd P.Br j α₀ α₁ α₀
      (q.move (C.spacing 0) P.setting.hG A ψ) U A'' := by
  obtain ⟨A'', h⟩ := hq.exists_move P hj (by positivity) (by positivity) (by linarith) hρc hA hψ hs
  exact ⟨A'', h.mono P.Br_nonneg (by linarith) (by linarith) (by linarith)⟩

end Half

/-! ### The condition (iv) -/

/-- **The bounds of the condition (iv) of the moved pair** (Core, the proof of
`prop:space-stability`(ii), "A disc of configurations", "The crude bound on the disc", "The lemma
of Schwarz"): there are numbers `a, c > 0`, depending on `L` and on the constants `P₀` of the
derived configurations only, such that for `0 ≤ α₀, α₁ ≤ a`, a representative of
`𝔘^c_j(X; ½α₀, ½α₁)` with its condition (iv), and a move of the size `ρ ≤ c min{α₀, α₁}`
(`IsHalfRepMove`), the derived configurations of the moved configuration satisfy
`eq:pair-space-derived` with `α₀` (upstream's `DerivedBounds`, which includes the hypotheses of
`def:derived-minimiser`).  From upstream's `space_stability_ii`, for our representative as
upstream's pair (`IsPairSpaceRep.pairConditions`, with its condition (iv),
`CorePairSetting.derived_iff`) and the five numbers of the move as upstream's
(`IsShiftOfSize.upstream_le`). -/
theorem exists_derivedBounds_move [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ {C : CubeSystem} (P : PairSpaceParams N C G), C.L = R₀.L →
      P.setting.consts.SameNumbers P₀ → 28 ≤ C.L →
    ∀ {j : ℕ} {X : Finset (Site C.size)} {α₀ α₁ ρ : ℝ} {q : PairOn N X} {U : SupportField G X}
      {A' A : Form1 N C.size} {ψ : Form0 N C.size}, 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ a → α₁ ≤ a →
      ρ ≤ c * min α₀ α₁ → IsHalfRepMove P j X α₀ α₁ ρ q U A' A ψ →
      DerivedBounds C.seqDom P.setting.consts P.setting.eMc P.setting.pair.mc_le
        P.setting.pair.m₁_le j (C.toTorus X) α₀ ((U.extend 1).toConfig.cast C.size_eq_N0)
        ((q.move (C.spacing 0) P.setting.hG A ψ).toConfig.cast C.size_eq_N0) := by
  obtain ⟨a₆, c₁₅, ha, hc, H⟩ :=
    space_stability_ii G hG G.isClosed_mats G.isConnected_carrier R₀ P₀ hP₀
  refine ⟨a₆, c₁₅, ha, hc, ?_⟩
  intro C P hL hSame h28 j X α₀ α₁ ρ q U A' A ψ hα₀ hα₁ hα₀a hα₁a hρ h
  -- the move with the size `ρ⁺ = max ρ 0`
  have hmin : 0 ≤ c₁₅ * min α₀ α₁ := mul_nonneg hc.le (le_min hα₀ hα₁)
  have hs' := h.shift.mono_const (le_max_left ρ 0)
  set D := DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)
  have hXD := D.ef_preimage_toTorus X
  set e := D.size_eq_N0
  obtain ⟨hA₁, hA₂, hA₃, hψ₁, hψ₂⟩ := hs'.upstream_le D (le_max_right ρ 0)
  have hAl : ∀ μ y, Form1.cast e A μ y ∈ G.lieC := fun μ y ↦ by
    rw [← Site.cast_cast_symm e y, Form1.cast_apply_cast]
    exact h.A_mem μ _
  have hψl : ∀ y, Form0.castₗ e ψ y ∈ G.lieC := fun y ↦ by
    rw [← Site.cast_cast_symm e y, Form0.castₗ_apply_cast]
    exact h.ψ_mem _
  -- our representative as upstream's, with its condition (iv)
  have hD' := (P.setting.derived_iff.1 h.derived).2
  have hrep :=
    (h.rep.pairConditions D (Q := P.setting.pair) (by positivity) (by positivity)).toRep hD'
  have hϱ : P.setting.pair.P.ϱ ≤ P.setting.pair.layer.ϱb := P.setting.layer_ϱb.ge
  have h₂ := P.setting.pair.two_mul_mul_pow_mc_le (by
    change 9 ≤ C.L
    omega)
  have := (H D.toSeqDom P.setting.pair hL hSame hϱ h₂ h.j_le hα₀ hα₁ hα₀a hα₁a hrep
    (Form1.cast e A) hAl (Form0.castₗ e ψ) hψl (max_le hρ hmin) hA₁ hA₂ hA₃ hψ₁ hψ₂).1.derived
  rw [pairConfig_movedPair hXD, SupportField.supportedConfigValue_toSupportedOfEq hXD U,
    PairConcrete.aC, D.a0_toSeqDom] at this
  exact this

/-- **A move of a representative of `𝔘^c_j(X; ½α₀, ½α₁)` satisfies the hypotheses of
`prop:space-stability`(ii)** (Core `def:derived-terms`: the moved pairs of the pairs of `𝔓_j(X)`,
formed at the scale `j`, are representatives of the spaces with twice the constants): the field
and the function of the move (`PairOn.IsMoveBy`, Core `def:evaluation-pairs`(iii)) take their
values in `𝔤^c` and have the five numbers of `eq:shift-domain` at most `ρ`, so that
`exists_spaceStability_ii` applies to the moved pair. -/
theorem PairOn.IsMoveBy.isHalfRepMove [NeZero N] {C : CubeSystem} {G : GaugeGroup N}
    {P : PairSpaceParams N C G} {j : ℕ} {X : Finset (Site C.size)} {α₀ α₁ ρ : ℝ}
    {q q' : PairOn N X} {U : SupportField G X} {A' A : Form1 N C.size} {ψ : Form0 N C.size}
    (h : q.IsMoveBy C P.setting.hG P.βd ρ j U q' A ψ) (hj : j ≤ C.k)
    (hrep : IsPairSpaceRep C G P.βd P.Br j (α₀ / 2) (α₁ / 2) (α₀ / 2) q U A')
    (hD : P.setting.Derived j X (α₀ / 2) (U.extend 1).toConfig q.toConfig) :
    IsHalfRepMove P j X α₀ α₁ ρ q U A' A ψ :=
  ⟨hj, hrep, hD, h.A_mem, h.ψ_mem, h.size⟩

/-! ### `prop:space-stability`(ii) -/

/-- **`prop:space-stability`(ii): the moves keep the pairs in the spaces.**  There are numbers
`a₆ ∈ (0, ½c₁₃]` and `c₁₅ > 0`, depending on `L` and on the constants `P₀` of the derived
configurations only (so on `L` and `G`), such that for every cube system with this `L`, the Core's
`L ≥ 28`, and the constants `P₀`, and for `0 ≤ α₀, α₁ ≤ a₆`: the moved pair of a representative
of `𝔘^c_j(X; ½α₀, ½α₁)` (conditions (i)–(iv)) by a field `𝐀` and a function `ψ'` with values in
`𝔤^c` whose five numbers of `eq:shift-domain` are at most `ρ ≤ c₁₅ min{α₀, α₁}`
(`IsHalfRepMove`) satisfies the conditions (i)–(iv) of `𝔘^c_j(X; α₀, α₁)`, with the same real
part `U`.

The conditions (i)–(iii) are `IsPairSpaceRep.exists_move_half`; the condition (iv) consists of
upstream's bounds (`exists_derivedBounds_move`) and of the charts, rebuilt from those of the
representative (`CorePairSetting.derived_of_derivedBounds`).

The Core's last sentence, "Consequently … `eq:shifted-term` is holomorphic … and bounded by
`E₀e^{-κd_j(X)}`", is not stated here: it is the use of this membership for the terms, which the
Wilson-loop proof takes as the hypothesis `CovariantInsertionFamily.MovedPairsMemDomains`
(`Core/MovedPairAnalytic.lean`), a recorded debt. -/
theorem exists_spaceStability_ii [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ : ℝ, 0 < a₆ ∧ a₆ ≤ spaceStabilityC13 N / 2 ∧ 0 < c₁₅ ∧
      ∀ {C : CubeSystem} (P : PairSpaceParams N C G), C.L = R₀.L →
      P.setting.consts.SameNumbers P₀ → 28 ≤ C.L →
    ∀ {j : ℕ} {X : Finset (Site C.size)} {α₀ α₁ ρ : ℝ} {q : PairOn N X} {U : SupportField G X}
      {A' A : Form1 N C.size} {ψ : Form0 N C.size}, 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
      ρ ≤ c₁₅ * min α₀ α₁ → IsHalfRepMove P j X α₀ α₁ ρ q U A' A ψ →
      ∃ A'' : Form1 N C.size, IsPairSpaceRep C G P.βd P.Br j α₀ α₁ α₀
          (q.move (C.spacing 0) P.setting.hG A ψ) U A'' ∧
        P.setting.Derived j X α₀ (U.extend 1).toConfig
          (q.move (C.spacing 0) P.setting.hG A ψ).toConfig := by
  obtain ⟨a, c, ha, hc, hB⟩ := exists_derivedBounds_move G hG R₀ P₀ hP₀
  have h13 := spaceStabilityC13_pos (N := N)
  have h22 := spaceStabilityC22_pos (N := N)
  have h10 := ten_le_spaceStabilityC22 (N := N)
  refine ⟨min a (spaceStabilityC13 N / 2), min c (1 / (2 * spaceStabilityC22 N)),
    lt_min ha (by positivity), min_le_right _ _, lt_min hc (by positivity), ?_⟩
  intro C P hL hSame h28 j X α₀ α₁ ρ q U A' A ψ hα₀ hα₁ hα₀a hα₁a hρ h
  have hmin : 0 ≤ min α₀ α₁ := le_min hα₀ hα₁
  have hρb : ρ ≤ c * min α₀ α₁ :=
    hρ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hmin)
  have hρ₂ : ρ ≤ 1 / (2 * spaceStabilityC22 N) * min α₀ α₁ :=
    hρ.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hmin)
  have hα₀13 : α₀ ≤ spaceStabilityC13 N := by linarith [min_le_right a (spaceStabilityC13 N / 2)]
  have hα₁13 : α₁ ≤ spaceStabilityC13 N := by linarith [min_le_right a (spaceStabilityC13 N / 2)]
  -- `C₂₂ρ ≤ ½ min{α₀, α₁}`, hence `C₂₂ρ ≤ ½α₀`, `4ρ ≤ α₁` and `ρ ≤ c₁₃`
  have hCρ : spaceStabilityC22 N * ρ ≤ min α₀ α₁ / 2 := by
    have := mul_le_mul_of_nonneg_left hρ₂ h22.le
    have e : spaceStabilityC22 N * (1 / (2 * spaceStabilityC22 N)) = 1 / 2 := by
      field_simp
    rw [← mul_assoc, e] at this
    linarith
  have hm₀ := min_le_left α₀ α₁
  have hm₁ := min_le_right α₀ α₁
  obtain ⟨A'', hrep⟩ := h.rep.exists_move_half P h.j_le hα₀ hα₁ hα₀13 hα₁13 (by nlinarith)
    (by linarith) (by nlinarith) h.A_mem h.ψ_mem h.shift
  exact ⟨A'', hrep, CorePairSetting.derived_of_derivedBounds h.derived
    (hB P hL hSame h28 hα₀ hα₁ (hα₀a.trans (min_le_left _ _)) (hα₁a.trans (min_le_left _ _)) hρb
      h)⟩

/-- **`prop:space-stability`(ii), the membership**: the moved pair belongs to `𝔘^c_j(X; α₀, α₁)`
(`pairSpace P j X α₀ α₁ α₀`). -/
theorem exists_move_mem_pairSpace [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ : ℝ, 0 < a₆ ∧ a₆ ≤ spaceStabilityC13 N / 2 ∧ 0 < c₁₅ ∧
      ∀ {C : CubeSystem} (P : PairSpaceParams N C G), C.L = R₀.L →
      P.setting.consts.SameNumbers P₀ → 28 ≤ C.L →
    ∀ {j : ℕ} {X : Finset (Site C.size)} {α₀ α₁ ρ : ℝ} {q : PairOn N X} {U : SupportField G X}
      {A' A : Form1 N C.size} {ψ : Form0 N C.size}, 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
      ρ ≤ c₁₅ * min α₀ α₁ → IsHalfRepMove P j X α₀ α₁ ρ q U A' A ψ →
      q.move (C.spacing 0) P.setting.hG A ψ ∈ pairSpace P j X α₀ α₁ α₀ := by
  obtain ⟨a₆, c₁₅, ha, ha13, hc, H⟩ := exists_spaceStability_ii G hG R₀ P₀ hP₀
  refine ⟨a₆, c₁₅, ha, ha13, hc, fun P hL hSame h28 _ _ _ _ _ _ _ _ _ _ hα₀ hα₁ hα₀a hα₁a hρ h ↦ ?_⟩
  obtain ⟨A'', hrep, hD⟩ := H P hL hSame h28 hα₀ hα₁ hα₀a hα₁a hρ h
  exact ⟨_, A'', hrep, hD⟩

end WilsonLoop

end CoreLean
