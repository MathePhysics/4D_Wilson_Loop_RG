module

public import CoreLean.PolarisationChart
public import CoreLean.WilsonLoop.Core.PairSettingNumbers
public import CoreLean.WilsonLoop.Core.RegularDataBridge
public import CoreLean.WilsonLoop.Core.ZeroCoupling

@[expose] public section

/-!
# Pair settings and charts on the tori of the chain

Upstream's `prop_polarisation` (Core `prop:polarisation`) and `zone_chart_univ` (the chart of Core
`thm:background-field`(iii) at the trivial pair of the torus, `def:polarisation`) are stated for a
torus `S` with a pair setting `Q` (`PairSetting`) whose constants have the numbers of good constants
`P₀` fixed beforehand (`SameNumbers`), with `ϱ ≤ ϱ_b`, the block size `2(27 + L)M_c ≤ M`, and
`β_d ≤ β_b`.  This file builds such settings on the tori of our chain: for numbers of a pair
setting fixed before the regime (`PairSettingNumbers`), the block size `M = L^e` of the settings
in the regime is above their threshold (`L^e → ∞`), and every level of every torus of the chain
carries the pair setting of the numbers, with a chart at the trivial pair.

## Main definitions

* `ZeroCouplingSetting.levelSeqDom`: the torus sequence `𝕋 = Ω_1 = ⋯ = Ω_{j+1}` of the level
  `j + 1` of the torus `𝕋_m` of the chain for the step `n + 1`, as upstream's `SeqDom`, the
  sequence of `levelMinimiser`.
* `ZeroCouplingSetting.levelPairSetting`: the pair setting of numbers fixed before the regime on it.

## Main statements

* `ZeroCouplingSetting.eventually_blockThreshold_le`: in the regime the block size is above the
  threshold of the numbers.
* `ZeroCouplingSetting.eventually_exists_pairSetting`: in the regime every level of every torus of
  the chain carries the pair setting of given numbers, with the hypotheses of `prop_polarisation`
  at `P₀`.
* `ZeroCouplingSetting.eventually_exists_pairSetting_zoneChart`: with a chart at the trivial pair
  (upstream's `zone_chart_univ`).
* `ZeroCouplingSetting.exists_good_eventually_pairSetting_zoneChart`: good constants `P₀` exist
  for which, for every `m₀`, this holds in the regime with `m₀ ≤ m_c`.

## Implementation notes

* **The numbers.**  The numbers `δ₀, δ₁, C_pf, c'₅, a₅, ϱ_b, θ_b, M_w, R_W, δ_w, δ₅` of
  `def:minimal-sequence` and the rates of `def:block-size` are taken by the Core from its
  theorems; upstream's `PairSetting` has them as free fields, and so do the statements here
  (`PairSettingNumbers`, quantified over).  The pair spaces of the setting read `β_d`, `B_r`, the
  constants `P₀` and `m_c` only, and `m_c` is the least power with the conditions on `M_c`
  (`PairSettingNumbers.mc_eq_of_layer_eq`).  So a statement about the pair spaces of the
  setting of *given* numbers is a statement about the Core's spaces only if `m_c` is the Core's.
  The Core's proofs hold for every `M_c` large enough (its results need `M` large compared with
  `M_c`, `def:block-size`), and every large power is the `M_c` of some numbers
  (`PairSettingNumbers.exists_ϱ_le_βd_le_le_mc`); so `exists_good_eventually_pairSetting_zoneChart`
  gives settings with `m_c ≥ m₀` for every `m₀`, and a statement about their pair spaces should be
  existential over the numbers, or hold for every large `m_c`.
* **The torus.**  Upstream's objects read only `L`, `k`, `m_𝕋`, `m_M` of the sequence `S` of the
  setting (`zoneT S Q univ j` is the minimal sequence of `𝕋`); `levelSeqDom` is the sequence of the
  level, whose level `j + 1` is the lattice `T^{(j+1)}` of our functionals (`nn_levelSeqDom`).
  Its numbers (`levelSeqDom_L`, `levelSeqDom_k`, `levelSeqDom_mT`, `levelSeqDom_mM`) are not `simp`
  lemmas, as for `DomainSeq.toSeqDom`: `L` and `m_𝕋` occur in the types of the points of the torus,
  where a rewrite does not apply.

## References

* Core `prop:polarisation`, `def:polarisation`, `thm:background-field`(iii),
  `def:minimal-sequence`, `def:block-size`, `def:pair-space`.
-/

open Set Filter

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages MultiscaleAverages RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-! ### The sequences of the levels -/

/-- **The sequence of the level `j + 1`** of the torus `𝕋_m` of the chain for the step `n + 1`:
the torus sequence `𝕋 = Ω_1 = ⋯ = Ω_{j+1}`, `Ω_i = ∅` for `i > j + 1` (`DomainSeq.torus`), with
the block size `L^e` and the separation `R` of the setting, as upstream's `SeqDom`.  It is the
sequence of `levelMinimiser` and `levelMinimiserField`. -/
abbrev levelSeqDom (n m j : ℕ) (hj : j ≤ n) : SeqDom :=
  (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1)
    (Nat.succ_le_succ hj)).toSeqDom

variable {n m j : ℕ} (hj : j ≤ n)

theorem levelSeqDom_L : (P.levelSeqDom n m j hj).L = L := rfl

theorem levelSeqDom_k : (P.levelSeqDom n m j hj).k = n + 1 := rfl

theorem levelSeqDom_mT : (P.levelSeqDom n m j hj).mT = P.e + m + 1 := rfl

theorem levelSeqDom_mM : (P.levelSeqDom n m j hj).mM = P.e := rfl

/-- **The level `j + 1` of the sequence is the lattice `T^{(j+1)}` of the torus** of the chain:
upstream's level has `cellNum (j + 1)` points per side (`DomainSeq.cellNum_eq_nn`). -/
theorem nn_levelSeqDom :
    nn (hS (P.levelSeqDom n m j hj)) (P.levelSeqDom n m j hj).mT (P.levelSeqDom n m j hj).k
      (j + 1) = (P.chainScales n m).cellNum (j + 1) :=
  (DomainSeq.cellNum_eq_nn _ (Nat.succ_le_succ hj)).symm

/-- The fine lattice of the torus is that of the sequence of the level (`DomainSeq.size_eq_N0`). -/
theorem size_eq_N0_levelSeqDom :
    (P.chainScales n m).size = SequenceAverages.N0 (P.levelSeqDom n m j hj) :=
  DomainSeq.size_eq_N0 _

/-! ### The pair settings of the levels -/

variable {hG : G.LieInput} {P₀ : DerivedConstants hG L}

/-- **In the regime the block size is above the threshold of the numbers**: `L^e → ∞` in the regime,
and the threshold `max{M_*(κ₁), 2(27 + L)M_c}` depends on the numbers only. -/
theorem eventually_blockThreshold_le (A : PairSettingNumbers P₀) :
    ∀ᶠ P in regime G L, A.blockThreshold ≤ L ^ P.e :=
  eventually_regime_iff.2 ⟨1, one_pos, A.blockThreshold, fun _ _ h ↦ h⟩

/-- **The pair setting of the numbers `A` on the level `j + 1`** of the torus `𝕋_m` of the chain
(`PairSettingNumbers.toPairSetting` on `levelSeqDom`), when the block size `L^e` is above the
threshold of the numbers. -/
abbrev levelPairSetting (A : PairSettingNumbers P₀) (hM : A.blockThreshold ≤ L ^ P.e)
    (n m j : ℕ) (hj : j ≤ n) : PairSetting hG (P.levelSeqDom n m j hj) :=
  A.toPairSetting (P.levelSeqDom n m j hj) hM

variable (hG) in
/-- **The tori of the chain carry pair settings in the regime** (the hypotheses of upstream's
`prop_polarisation` other than the family of regular terms): for numbers `A` of a pair setting for
constants `P₀` with `ϱ ≤ ϱ_b` and `β_d ≤ β_b`, fixed before the regime, in the regime every level
`j + 1 ≤ n + 1` of every torus `𝕋_m` of the chain carries a pair setting with the numbers of `P₀`,
`ϱ ≤ ϱ_b`, the block size `2(27 + L)M_c ≤ L^e`, `β_d ≤ β_b`, and the block size `M_c` of `A`: the
setting of the numbers (`levelPairSetting`). -/
theorem eventually_exists_pairSetting (P₀ : DerivedConstants hG L) (A : PairSettingNumbers P₀)
    (hϱ : P₀.ϱ ≤ A.layer.ϱb) (hβd : A.βd ≤ P₀.βb) :
    ∀ᶠ P in regime G L, ∀ n m j : ℕ, ∀ hj : j ≤ n,
      ∃ Q : PairSetting hG (P.levelSeqDom n m j hj), Q.P.SameNumbers P₀ ∧ Q.P.ϱ ≤ Q.layer.ϱb ∧
        2 * (27 + L) * L ^ Q.mc ≤ L ^ P.e ∧ Q.βd ≤ Q.P.βb ∧ Q.mc = A.mc := by
  filter_upwards [eventually_blockThreshold_le A] with P hP n m j hj
  exact ⟨P.levelPairSetting A hP n m j hj, .refl _, hϱ,
    A.two_mul_pow_mc_le_pow_mM (P.levelSeqDom n m j hj) hP, hβd, rfl⟩

variable (hG) in
/-- **The tori of the chain carry pair settings and charts in the regime**: as
`eventually_exists_pairSetting`, for good constants `P₀` (on a sequence `R₀` of side `L`), with a
chart of `thm:background-field`(iii) at the trivial pair of the torus at the level `j + 1`
(upstream's `zone_chart_univ`, Core `def:polarisation`). -/
theorem eventually_exists_pairSetting_zoneChart (R₀ : SeqDom) (hR₀ : R₀.L = L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (A : PairSettingNumbers P₀)
    (hϱ : P₀.ϱ ≤ A.layer.ϱb) (hβd : A.βd ≤ P₀.βb) :
    ∀ᶠ P in regime G L, ∀ n m j : ℕ, ∀ hj : j ≤ n,
      ∃ Q : PairSetting hG (P.levelSeqDom n m j hj), Q.P.SameNumbers P₀ ∧ Q.P.ϱ ≤ Q.layer.ϱb ∧
        2 * (27 + L) * L ^ Q.mc ≤ L ^ P.e ∧ Q.βd ≤ Q.P.βb ∧ Q.mc = A.mc ∧
        Nonempty (ZoneChart (P.levelSeqDom n m j hj) Q univ (j + 1) (Nat.succ_le_succ hj)) := by
  subst hR₀
  filter_upwards [eventually_exists_pairSetting hG P₀ A hϱ hβd] with P hP n m j hj
  obtain ⟨Q, hSame, hϱQ, hM, hβQ, hmc⟩ := hP n m j hj
  exact ⟨Q, hSame, hϱQ, hM, hβQ, hmc, zone_chart_univ hG (GaugeGroup.isClosed_mats G) R₀ P₀ hP₀ _
    Q rfl hSame hϱQ hM (Nat.succ_pos j) _⟩

/-- **Good constants with pair settings and charts on the chain, with large `M_c`**: for every
sequence `R₀` of side `L` there are good constants `P₀` (`derivedConstants_exist_good`) such that,
for every `m₀`, in the regime every level of every torus of the chain carries a pair setting with
the hypotheses of upstream's `prop_polarisation` at `P₀`, a block size `M_c ≥ L^{m₀}`, and a chart
at the trivial pair.  The free numbers are chosen for each `m₀`
(`PairSettingNumbers.exists_ϱ_le_βd_le_le_mc`); see the module documentation. -/
theorem exists_good_eventually_pairSetting_zoneChart [ConnectedSpace G.carrier] (hG : G.LieInput)
    (R₀ : SeqDom) (hR₀ : R₀.L = L) :
    ∃ P₀ : DerivedConstants hG R₀.L, P₀.Good ∧ ∀ m₀ : ℕ,
      ∀ᶠ P in regime G L, ∀ n m j : ℕ, ∀ hj : j ≤ n,
        ∃ Q : PairSetting hG (P.levelSeqDom n m j hj), Q.P.SameNumbers P₀ ∧ Q.P.ϱ ≤ Q.layer.ϱb ∧
          2 * (27 + L) * L ^ Q.mc ≤ L ^ P.e ∧ Q.βd ≤ Q.P.βb ∧ m₀ ≤ Q.mc ∧
          Nonempty (ZoneChart (P.levelSeqDom n m j hj) Q univ (j + 1) (Nat.succ_le_succ hj)) := by
  obtain ⟨P₀, -, -, -, -, hP₀⟩ := derivedConstants_exist_good R₀ hG (GaugeGroup.isClosed_mats G)
    G.isConnected_carrier 0 le_rfl one_pos (βb := 1 / 2) (by norm_num) (by norm_num)
  have hR₂ : 1 ≤ P₀.R₂ := by have := hP₀.2.2.1; omega
  refine ⟨P₀, hP₀, fun m₀ ↦ ?_⟩
  obtain ⟨A, hϱ, hβd, hm₀⟩ := PairSettingNumbers.exists_ϱ_le_βd_le_le_mc P₀ R₀.three_le_L hR₂ m₀
  filter_upwards [eventually_exists_pairSetting_zoneChart hG R₀ hR₀ P₀ hP₀ A hϱ hβd]
    with P hP n m j hj
  obtain ⟨Q, hSame, hϱQ, hM, hβQ, hmc, hchart⟩ := hP n m j hj
  exact ⟨Q, hSame, hϱQ, hM, hβQ, hmc ▸ hm₀, hchart⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
