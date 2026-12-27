module

public import CoreLean.USE0
public import CoreLean.WilsonLoop.Core.StepWalks
public import CoreLean.BlockExtensionFinal
public import CoreLean.MW4c0
public import CoreLean.SBW64
public import CoreLean.US1
public import CoreLean.P3V0

/-!
# The numbers and the steps of the walk families, and upstream's hypotheses

The lemmas of the Core which give the walk families of a step (`lem:unit-form-walks`,
`lem:unit-second-entry`, `lem:unit-inverse-walks`, `thm:unit-lattice`(v)) require the numbers of
the local domains and of `thm:walks` small and the step as in the Core.  This file fixes these
conditions in the form of `Core/StepWalksExistence.lean` (`WalkNumbers.IsSmall`, `IsWalkStep`) and
derives from them the hypotheses in which upstream's statements of these lemmas
(`WalkFamilies.setting_exists`, `WalkFamilies.UnitFormWalksStatementT2`,
`WalkFamilies.UnitSecondEntryStatementT''`, `WalkFamilies.UnitLatticeVStatementT'`) take the step:
the walk sequence `retainedBaseReblock (oldSeq S n) m_w …` (upstream's `walkSeq`) with its
separation, upstream's `WalkSetting`, and the conditions on the sizes of the lattices.  It also
moves the families to smaller local domains, a smaller number `a_w` and a smaller rate, so that a
family given at numbers chosen by upstream serves all numbers below them.

## Main definitions

* `CoreLean.WilsonLoop.WalkNumbers`, `WalkNumbers.IsSmall`, `WalkNumbers.IsOrdered`: the numbers
  of the local domains and of `thm:walks`, their smallness and their order; `WalkNumbers.qGam`,
  `WalkNumbers.qGamX`: the local domains `𝔔_Γ`, `𝔔_{ΓX}` with these numbers.
* `CoreLean.WilsonLoop.IsWalkStep`: the conditions of the Core on a step.

## Main statements

* `IsWalkStep.walkBlock_le_walkR`, `IsWalkStep.two_mul_L_le_walkR`,
  `IsWalkStep.twentyTwo_mul_pow_lt`, `IsWalkStep.le_walkR`, `IsWalkStep.le_walkRM`,
  `IsWalkStep.four_mul_hS_add_four_le_nn`, `IsWalkStep.exists_walkSetting`: upstream's hypotheses
  on the walk sequence of a step.
* `WalkFamilies.qY_subset_of_le`, `WalkFamilies.qGam_subset_of_le`,
  `WalkFamilies.qGam'_subset_of_le`, `WalkFamilies.qGamXT_subset_of_le`: `𝔔_Y`, `𝔔_Γ`, `𝔔'_Γ`
  and `𝔔_{ΓX}` are monotone in their numbers; `WalkNumbers.IsSmall.qGam_subset`,
  `WalkNumbers.IsSmall.qGamX_subset`, `WalkNumbers.IsSmall.qGamX_subset_of_isSmall`: so are the
  local domains of `WalkNumbers`; `WalkNumbers.qGamX_subset_qGam`: `𝔔_{ΓX} ⊆ 𝔔_Γ`.
* `WalkNumbers.qGamX_subset_qGam'`: `𝔔_{ΓX} ⊆ 𝔔'_Γ`.
* `admissible_qGam_of_subset_qGam'`, `IsWalkQuad.pair_qGam_of_subset_qGam'`: a quadruple
  admissible for local domains inside `𝔔'_Γ`, such as `𝔔_{ΓX}`, has its pair `(𝐔, 0)` admissible
  for `𝔔_Γ`.
* `isStepCoord_iff`, `isWalkQuad_iff`: our settings and quadruples are upstream's `goodσ` and
  `good`.
* `IsDataFamilyOn.of_mapsTo`, `IsDataFamilyOn.of_isWalkFamily`, `IsUnitFormWalks.of_isWalkFamily`,
  `IsSecondEntryWalks.of_isWalkFamily`, `IsResolventWalks.of_isWalkFamily`: upstream's families of
  walk terms `(ω, b, K)`, with the conclusions of upstream's statements, as our families.
* `IsWalkQuad.mono`, `IsDataFamilyOn.mono`, `IsDataFamilyOn.mono_rate`, `IsUnitFormWalks.mono`,
  `IsSecondEntryWalks.mono`, `IsDataParamFamilyOn.mono`, `IsShiftedResolventWalksOn.mono`,
  `IsInvSqrtWalks.mono`, `IsLogWalks.mono`: the
  families on smaller local domains, with a smaller `a_w` and with a smaller rate;
  `IsDataParamFamilyOn.mono_set`, `IsShiftedResolventWalksOn.mono_set`: the families on a
  smaller set of parameters; `IsDataFamilyOn.mono_const`, `IsDataParamFamilyOn.mono_const`,
  `IsShiftedResolventWalksOn.mono_const`: with larger constants.
* `IsUnitFormWalks.isDataFamilyOn_qGamX`, `IsUnitFormWalks.isPairFunction`,
  `IsUnitFormWalks.isExpansion_qGamX`: a family of `lem:unit-form-walks`(i) is a family on
  `𝔔_{ΓX}` with `lem:second-entry`(i), and an expansion of `Γ_S(𝐔, 0)` at the quadruples of
  `𝔔_{ΓX}` (the remark after `def:walk-expansion`).

## References

* Core, `def:step-setting`, `def:parameter-operators`(i), `def:unit-walks`, `lem:block-extension`,
  `thm:walks`, `lem:unit-form-walks`, `lem:unit-second-entry`, `thm:unit-lattice`(v).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies RetainedUnit
  MultiscaleAverages

/-! ### The numbers of the walk families and the steps -/

/-- **The numbers of the local domains and of `thm:walks`** (Core, `def:unit-walks`,
`lem:block-extension`, `thm:walks`): `c_cube`, `c_E`, `c_Γ`, `c'_Γ` and `a_w`. -/
structure WalkNumbers where
  /-- `c_cube` of the local domains `𝔔_u`. -/
  ccube : ℝ
  /-- `c_E` of `𝔔_Y` (`lem:block-extension`). -/
  cE : ℝ
  /-- `c_Γ` of `𝔔_Γ` (`def:unit-walks`(i)). -/
  cGam : ℝ
  /-- `c'_Γ` of `𝔔'_Γ` (`def:unit-walks`(ii)). -/
  cGam' : ℝ
  /-- `a_w` of `thm:walks`. -/
  aw : ℝ

namespace WalkNumbers

/-- **The numbers are small**: `0 < c'_Γ ≤ c_Γ ≤ c_E ≤ c_cube ≤ c` and `0 < a_w ≤ a`. -/
structure IsSmall (d : WalkNumbers) (c a : ℝ) : Prop where
  /-- `0 < c'_Γ`. -/
  cGam'_pos : 0 < d.cGam'
  /-- `c'_Γ ≤ c_Γ`. -/
  cGam'_le : d.cGam' ≤ d.cGam
  /-- `c_Γ ≤ c_E`. -/
  cGam_le : d.cGam ≤ d.cE
  /-- `c_E ≤ c_cube`. -/
  cE_le : d.cE ≤ d.ccube
  /-- `c_cube ≤ c`. -/
  ccube_le : d.ccube ≤ c
  /-- `0 < a_w`. -/
  aw_pos : 0 < d.aw
  /-- `a_w ≤ a`. -/
  aw_le : d.aw ≤ a

/-- The numbers `c_cube = c_E = c_Γ = c'_Γ = c` and `a_w = a`. -/
def const (c a : ℝ) : WalkNumbers := ⟨c, c, c, c, a⟩

theorem isSmall_const {c a c' a' : ℝ} (hc : 0 < c) (hcc : c ≤ c') (ha : 0 < a) (haa : a ≤ a') :
    (const c a).IsSmall c' a' :=
  ⟨hc, le_rfl, le_rfl, le_rfl, hcc, ha, haa⟩

namespace IsSmall

variable {d : WalkNumbers} {c a : ℝ}

theorem mono (h : d.IsSmall c a) {c' a' : ℝ} (hc : c ≤ c') (ha : a ≤ a') : d.IsSmall c' a' :=
  { h with ccube_le := h.ccube_le.trans hc, aw_le := h.aw_le.trans ha }

theorem cE_le_of_le (h : d.IsSmall c a) : d.cE ≤ c :=
  h.cE_le.trans h.ccube_le

theorem cGam_le_of_le (h : d.IsSmall c a) : d.cGam ≤ c :=
  h.cGam_le.trans h.cE_le_of_le

end IsSmall

/-- **The numbers are ordered**: `0 < c'_Γ ≤ c_Γ ≤ c_E ≤ c_cube` and `0 < a_w`, that is, they are
small for their own `c_cube` and `a_w`. -/
abbrev IsOrdered (d : WalkNumbers) : Prop :=
  d.IsSmall d.ccube d.aw

/-- Small numbers are ordered. -/
theorem IsSmall.isOrdered {d : WalkNumbers} {c a : ℝ} (h : d.IsSmall c a) : d.IsOrdered :=
  { h with ccube_le := le_rfl, aw_le := le_rfl }

section Domains

variable {N : ℕ} {T : SeqDom}

/-- **`𝔔_Γ` with the numbers `d`** (upstream's `QGam`, `def:unit-walks`(i)), with `R_X = 50L`. -/
abbrev qGam (d : WalkNumbers) (G : GaugeGroup N) (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R) :
    DomFamily (S := T) (hM := hM) (hR := hR) (N := N) :=
  QGam G d.ccube d.cE (50 * T.L) d.cGam

/-- **`𝔔_{ΓX}` with the numbers `d`** (`lem:unit-second-entry`), with `R_X = 50L`, `R_W = 200L`,
the scale `n` of the cubes `𝒟_n` and the numbers `γ`, `β` of `𝔔^γ_v`: upstream's `QGamXT`, whose
local domains `𝔔^γ_v` (`QvT`) read the second entry on the plaquettes, bonds and sites of `□̃⁹`
only, as the Core's local domains are sets of quadruples on `□̃⁹`.  (Upstream's earlier `QGamX`
reads it also on the plaquettes and bonds leaving `□̃⁹`.) -/
abbrev qGamX (d : WalkNumbers) (G : GaugeGroup N) (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R)
    (n : ℕ) (γ β : ℝ) : DomFamily (S := T) (hM := hM) (hR := hR) (N := N) :=
  QGamXT G d.ccube d.cE (50 * T.L) d.cGam (200 * T.L) n d.cGam' γ β

/-- `𝔔_{ΓX} ⊆ 𝔔'_Γ` (upstream's `qGamXT_sub_qGam'`): with `admissible_qGam_of_subset_qGam'`, a
quadruple of `𝔔_{ΓX}` gives a pair `(𝐔, 0)` of `𝔔_Γ`. -/
theorem qGamX_subset_qGam' (d : WalkNumbers) (G : GaugeGroup N) (hM : 12 ≤ T.L ^ T.mM)
    (hR : 12 * T.L ≤ T.R) (n : ℕ) (γ β : ℝ) (q : Cube T hM hR) (r : ℕ) :
    d.qGamX G hM hR n γ β q r ⊆
      QGam' (hM := hM) (hR := hR) G d.ccube d.cE (50 * T.L) d.cGam (200 * T.L) n d.cGam' q r :=
  Set.inter_subset_left

/-- **`𝔔_{ΓX} ⊆ 𝔔_Γ`** (upstream's `qGamXT_sub_qGam'` and `qGam'_sub_qGam`, with
`R_W = 200L ≠ 50L = R_X`). -/
theorem qGamX_subset_qGam [NeZero N] (d : WalkNumbers) (G : GaugeGroup N) {hM : 12 ≤ T.L ^ T.mM}
    {hR : 12 * T.L ≤ T.R} (n : ℕ) (γ β : ℝ) (q : Cube T hM hR) (r : ℕ) :
    d.qGamX G hM hR n γ β q r ⊆ d.qGam G hM hR q r :=
  have := T.Lpos
  (qGamXT_sub_qGam' q r).trans (qGam'_sub_qGam G (by omega) (by omega) q r)

/-- **The local domains `𝔔_{ΓX}` of numbers below `1/256` are local domains**
(`IsLocalDomains`: upstream's `qGamXT_localDomains`, `qGam_local`). -/
theorem IsSmall.isLocalDomains_qGamX [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {d : WalkNumbers} {c a : ℝ} (hd : d.IsSmall c a)
    (hc : c ≤ 1 / 256) (n : ℕ) (γ β : ℝ) : IsLocalDomains G (d.qGamX G hM hR n γ β) :=
  qGamXT_localDomains hG (hd.ccube_le.trans hc) ((hd.cGam'_le.trans hd.cGam_le_of_le).trans hc)
    _ _ n γ β
    (qGam_local G hG hd.cE_le (hd.cE_le_of_le.trans hc) (hd.cGam_le_of_le.trans hc) _)

end Domains

end WalkNumbers

/-- **The conditions of the Core on a step** (`def:step-setting`, `def:parameter-operators`(i),
`def:unit-walks`), for the walks with the block size `M_w = L^{m_w}`: the new sequence `S` has the
size `L`, the scale `n` is below `k` and `Ω_{n+2} = ∅`, the separation is `R ≥ 27`, the block size
`M = L^{m_M}` is at least `(20 + 2R_W)LM_w` with `R_W = 200L` and at least `ϱ`, and the separation
`27M/M_w` of the sequence of the walks is at least `R_w`.  (The Core's `20 M_w a_k < ℓ_𝕋` follows
from the bound on `M` and `m_M ≤ m_𝕋`.) -/
structure IsWalkStep (L mw : ℕ) (ϱ : ℝ) (Rw : ℕ) (S : SeqDom) (n : ℕ) : Prop where
  /-- The size of the sequence is `L`. -/
  L_eq : S.L = L
  /-- The scale is below `k`. -/
  lt_k : n < S.k
  /-- `Ω_{n+2} = ∅` (`def:step-setting`). -/
  Ω_eq_empty : S.Ω (n + 2) = ∅
  /-- The separation `R ≥ 27` (`def:step-setting`). -/
  le_R : 27 ≤ S.R
  /-- `M ≥ (20 + 2R_W)LM_w` (`def:parameter-operators`(i)). -/
  walkBlock_le : (20 + 2 * (200 * L)) * L * L ^ mw ≤ L ^ S.mM
  /-- `M ≥ ϱ`. -/
  le_blockSize : ϱ ≤ ((L ^ S.mM : ℕ) : ℝ)
  /-- The separation `27M/M_w` of the sequence of the walks is at least `R_w`. -/
  separation : Rw * L ^ mw ≤ 27 * L ^ S.mM

/-! ### Upstream's hypotheses on the walk sequence of a step -/

namespace IsWalkStep

variable {L mw : ℕ} {ϱ : ℝ} {Rw : ℕ} {S : SeqDom} {n : ℕ}

theorem mono (h : IsWalkStep L mw ϱ Rw S n) {ϱ' : ℝ} {Rw' : ℕ} (hϱ : ϱ' ≤ ϱ) (hRw : Rw' ≤ Rw) :
    IsWalkStep L mw ϱ' Rw' S n :=
  { h with
    le_blockSize := hϱ.trans h.le_blockSize
    separation := (Nat.mul_le_mul_right _ hRw).trans h.separation }

theorem three_le_L (h : IsWalkStep L mw ϱ Rw S n) : 3 ≤ L :=
  h.L_eq ▸ S.three_le_L

/-- The block size `M_w = L^{m_w}` of the walks is at most `M/L²`. -/
theorem add_two_le_mM (h : IsWalkStep L mw ϱ Rw S n) : mw + 2 ≤ S.mM := by
  have hL := h.three_le_L
  refine (Nat.pow_le_pow_iff_right (by omega : 1 < L)).1 (le_trans ?_ h.walkBlock_le)
  calc L ^ (mw + 2) = L * L * L ^ mw := by ring
    _ ≤ (20 + 2 * (200 * L)) * L * L ^ mw := by gcongr; omega

theorem mw_le_mM (h : IsWalkStep L mw ϱ Rw S n) : mw ≤ S.mM :=
  (Nat.le_add_right _ _).trans h.add_two_le_mM

theorem two_le_mT (h : IsWalkStep L mw ϱ Rw S n) : 2 ≤ S.mT :=
  ((Nat.le_add_left _ _).trans h.add_two_le_mM).trans S.mM_le

/-- `h_S = (L - 1)/2`, the half size of the blocks of the unit lattice. -/
theorem hS_eq (h : IsWalkStep L mw ϱ Rw S n) : hS S = (L - 1) / 2 := by
  rw [hS, h.L_eq]

/-- **The sizes `n_l = 2L^{m_𝕋 + k - l}` of the lattices are at least `4h + 4`** (upstream's
hypothesis `∀ l, 4 hS + 4 ≤ nn hS m_𝕋 k l` of the unit lattice; upstream's `WalkLocal.nn_ge_of`). -/
theorem four_mul_hS_add_four_le_nn (h : IsWalkStep L mw ϱ Rw S n) (l : ℕ) :
    4 * hS S + 4 ≤ nn (hS S) S.mT S.k l :=
  WalkLocal.nn_ge_of S S.three_le_L h.two_le_mT l

/-- `(20 + 2R_W)L ≤ M/M_w` with `R_W = 200L`. -/
theorem walkBlock_le_pow_sub (h : IsWalkStep L mw ϱ Rw S n) :
    (20 + 2 * (200 * L)) * L ≤ L ^ (S.mM - mw) := by
  have hL := h.three_le_L
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (by omega : 0 < L) mw)
  rw [← pow_add, Nat.sub_add_cancel h.mw_le_mM]
  exact h.walkBlock_le

variable (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

/-- **The separation of the walk sequence** (upstream's hypothesis `27(20 + 2R_W)L ≤ R` of the
walks, `R_W = 200L`): the walk sequence `retainedBaseReblock (oldSeq S n) m_w …` has the separation
`R M/M_w ≥ 27(20 + 2R_W)L`. -/
theorem walkBlock_le_walkR (h : IsWalkStep L mw ϱ Rw S n) :
    27 * ((20 + 2 * (200 * L)) * L) ≤ (retainedBaseReblock (oldSeq S n) mw hmw hC).R := by
  change _ ≤ S.R * S.L ^ (S.mM - mw)
  rw [h.L_eq]
  exact Nat.mul_le_mul h.le_R h.walkBlock_le_pow_sub

/-- **`2L ≤ R M/M_w`** (upstream's hypothesis `2 S.L ≤ R_T` of the walks, e.g. of
`WalkFamilies.gaugeY_Y`): the separation of the walk sequence of a step is at least
`27(20 + 2R_W)L ≥ 2L` (`walkBlock_le_walkR`). -/
theorem two_mul_L_le_walkR (h : IsWalkStep L mw ϱ Rw S n) :
    2 * S.L ≤ (retainedBaseReblock (oldSeq S n) mw hmw hC).R := by
  have := h.walkBlock_le_walkR hmw hC
  rw [h.L_eq]
  nlinarith

/-- **`22 M_w < M`** (upstream's hypothesis `22 L^{m_w} < L^{m_M}` of the walks, e.g. of
`WalkFamilies.gaugeY_Y`): `M ≥ (20 + 2R_W)L M_w` with `R_W = 200L`. -/
theorem twentyTwo_mul_pow_lt (h : IsWalkStep L mw ϱ Rw S n) : 22 * S.L ^ mw < S.L ^ S.mM := by
  have hL := h.three_le_L
  have h22 : 22 < (20 + 2 * (200 * L)) * L := by nlinarith
  rw [h.L_eq]
  exact (Nat.mul_lt_mul_of_pos_right h22 (pow_pos (by omega) mw)).trans_le h.walkBlock_le

/-- **The separation of the walk sequence is at least `R_w`.** -/
theorem le_walkR (h : IsWalkStep L mw ϱ Rw S n) :
    Rw ≤ (retainedBaseReblock (oldSeq S n) mw hmw hC).R := by
  change _ ≤ S.R * S.L ^ (S.mM - mw)
  have hL := h.three_le_L
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (by omega : 0 < L) mw)
  rw [h.L_eq, mul_assoc, ← pow_add, Nat.sub_add_cancel h.mw_le_mM]
  exact h.separation.trans (Nat.mul_le_mul_right _ h.le_R)

/-- **`R M ≥ ϱ` for the walk sequence of a step**: the separation times the block size of the
walk sequence `T` of a step (the number `R M` which `lem:walk-expansion-product` compares with
`r₁(α, δ)`) is at least the lower bound `ϱ` of the block size `L^M` of the step. -/
theorem le_walkRM (h : IsWalkStep L mw ϱ Rw S n) :
    ϱ ≤ (((retainedBaseReblock (oldSeq S n) mw hmw hC).R *
      (retainedBaseReblock (oldSeq S n) mw hmw hC).L ^
        (retainedBaseReblock (oldSeq S n) mw hmw hC).mM : ℕ) : ℝ) := by
  change ϱ ≤ ((S.R * S.L ^ (S.mM - mw) * S.L ^ mw : ℕ) : ℝ)
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h.mw_le_mM, h.L_eq]
  refine h.le_blockSize.trans ?_
  exact_mod_cast Nat.le_mul_of_pos_left _ (by have := h.le_R; omega)

/-- **The walk sequence of a step is in upstream's `WalkSetting`** (the setting of `thm:walks` as
upstream formalises it): for every reference sequence `R₀` of size `L` and all thresholds
`m₀, e₀, m_w, M⋆` of upstream's statements, there is a threshold of the exponent `m_w` of the walks
beyond which the walk sequence of every step as in the Core has numbers `m' + 1 ≤ e < m_w` with
`WalkSetting R₀ m₀ e₀ m_w M⋆`. -/
theorem exists_walkSetting (R₀ : SeqDom) (m₀ e₀ mwu : ℕ) (Mst : ℝ) :
    ∃ mw₀ : ℕ, ∀ {mw : ℕ} {ϱ : ℝ} {Rw : ℕ} {S : SeqDom} {n : ℕ}, mw₀ ≤ mw →
      IsWalkStep R₀.L mw ϱ Rw S n → ∀ (hmw : mw ≤ (oldSeq S n).mM)
      (hC : RetainedBaseCells (oldSeq S n) mw), ∃ e m' : ℕ, m' + 1 ≤ e ∧ e + 1 ≤ mw ∧
        WalkSetting R₀ m₀ e₀ mwu Mst (retainedBaseReblock (oldSeq S n) mw hmw hC) e m' := by
  have hL3 := R₀.three_le_L
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt Mst
    (show (1 : ℝ) < R₀.L by exact_mod_cast (by omega : 1 < R₀.L))
  refine ⟨max (max e₀ (m₀ + 4) + 1) (max mwu k₀), fun {mw ϱ Rw S n} hmw₀ h hmw hC ↦ ?_⟩
  have hLpos : 0 < R₀.L := by omega
  refine ⟨max e₀ (m₀ + 4), m₀, by omega, by omega, h.L_eq, ?_, by omega, le_rfl, le_max_left _ _,
    by change mwu ≤ mw; omega, ?_, h.four_mul_hS_add_four_le_nn, ?_, ?_⟩
  · -- `10 M_w < L^{m_𝕋}`
    change 10 * S.L ^ mw < S.L ^ S.mT
    rw [h.L_eq]
    refine lt_of_lt_of_le ?_ (h.walkBlock_le.trans (Nat.pow_le_pow_right hLpos S.mM_le))
    have : 10 < (20 + 2 * (200 * R₀.L)) * R₀.L := by nlinarith only [hL3]
    exact Nat.mul_lt_mul_of_pos_right this (pow_pos hLpos mw)
  · -- `21L ≤ L^{e - m'}`
    change 21 * R₀.L ≤ S.L ^ (max e₀ (m₀ + 4) - m₀)
    rw [h.L_eq]
    calc 21 * R₀.L ≤ R₀.L ^ 3 * R₀.L := by
          have : 27 ≤ R₀.L ^ 3 := by
            calc 27 = 3 ^ 3 := by norm_num
              _ ≤ R₀.L ^ 3 := Nat.pow_le_pow_left hL3 3
          nlinarith only [this]
      _ = R₀.L ^ 4 := by ring
      _ ≤ R₀.L ^ (max e₀ (m₀ + 4) - m₀) := Nat.pow_le_pow_right hLpos (by omega)
  · -- `21 L M_w ≤ R M`
    have h21 : 21 * R₀.L ≤ (retainedBaseReblock (oldSeq S n) mw hmw hC).R :=
      le_trans (by nlinarith only [hL3]) (h.walkBlock_le_walkR hmw hC)
    change 21 * (S.L : ℝ) * (S.L : ℝ) ^ mw ≤
      (((retainedBaseReblock (oldSeq S n) mw hmw hC).R * S.L ^ mw : ℕ) : ℝ)
    rw [h.L_eq]
    exact_mod_cast Nat.mul_le_mul_right _ h21
  · -- `M⋆ ≤ M_w`
    change Mst ≤ (S.L : ℝ) ^ mw
    rw [h.L_eq]
    exact hk₀.le.trans (pow_le_pow_right₀ (by exact_mod_cast hLpos) (by omega))

end IsWalkStep

end CoreLean.WilsonLoop

/-! ### The local domains are monotone in their numbers -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge

variable {N : ℕ} {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} (G : GaugeGroup N)

variable {ccube cE cGam ccube' cE' cGam' : ℝ}

/-- **`𝔔_Y` is monotone in its numbers** `c_cube` and `c_E` (`lem:block-extension`); upstream's
`QY_mono_cE` is the case of `c_E`. -/
theorem qY_subset_of_le (hc : ccube ≤ ccube') (hE : cE ≤ cE') (RX : ℕ) (q : Cube T hM hR)
    (r : ℕ) : QY (N := N) G ccube cE RX q r ⊆ QY G ccube' cE' RX q r := by
  intro Φ hΦ
  unfold QY at hΦ ⊢
  split_ifs at hΦ ⊢
  · exact ⟨qSmall_mono_c hc hΦ.1, qSmall_mono_c hE hΦ.2⟩
  · exact qSmall_mono_c hE hΦ
  · trivial

/-- **`𝔔_Γ` is monotone in its numbers** `c_cube`, `c_E` and `c_Γ` (`def:unit-walks`(i));
upstream's `qGam_mono` is the case of `c_E` and `c_Γ`. -/
theorem qGam_subset_of_le (hc : ccube ≤ ccube') (hE : cE ≤ cE') (hΓ : cGam ≤ cGam') (RX : ℕ)
    (q : Cube T hM hR) (r : ℕ) :
    QGam (N := N) G ccube cE RX cGam q r ⊆ QGam G ccube' cE' RX cGam' q r := by
  intro Φ hΦ
  unfold QGam at hΦ ⊢
  split_ifs at hΦ ⊢
  · exact ⟨qY_subset_of_le G hc hE RX q 0 hΦ.1, qSmall_mono_c hΓ hΦ.2⟩
  · exact qY_subset_of_le G hc hE RX q r hΦ

variable {cP cP' γ γ' : ℝ}

/-- **`𝔔'_Γ` is monotone in its numbers** `c_cube`, `c_E`, `c_Γ` and `c'_Γ` (here `cP`,
`def:unit-walks`(ii)); generalises upstream's `qGam'_mono`, the case of `c_E`, `c_Γ` and `c'_Γ`, to
`c_cube`. -/
theorem qGam'_subset_of_le (hc : ccube ≤ ccube') (hE : cE ≤ cE') (hΓ : cGam ≤ cGam')
    (hP : cP ≤ cP') (RX RW n : ℕ) (q : Cube T hM hR) (r : ℕ) :
    QGam' (N := N) G ccube cE RX cGam RW n cP q r ⊆ QGam' G ccube' cE' RX cGam' RW n cP' q r := by
  intro Φ hΦ
  unfold QGam' at hΦ ⊢
  split_ifs at hΦ ⊢
  · exact qSmall_mono_c hP hΦ
  · exact qGam_subset_of_le G hc hE hΓ RX q r hΦ

/-- **`𝔔_{ΓX}` is monotone in its numbers** `c_cube`, `c_E`, `c_Γ`, `c'_Γ` (here `cP`) and `γ`
(`lem:unit-second-entry`); upstream's `QGamXT_mono_γ` is the case of `γ`. -/
theorem qGamXT_subset_of_le (hc : ccube ≤ ccube') (hE : cE ≤ cE') (hΓ : cGam ≤ cGam')
    (hP : cP ≤ cP') (hγ : γ ≤ γ') (RX RW n : ℕ) (β : ℝ) (q : Cube T hM hR) (r : ℕ) :
    QGamXT (N := N) G ccube cE RX cGam RW n cP γ β q r ⊆
      QGamXT G ccube' cE' RX cGam' RW n cP' γ' β q r :=
  fun _ hΦ ↦ QGamXT_mono_γ hγ q r
    ⟨qGam'_subset_of_le G hc hE hΓ hP RX RW n q r hΦ.1, QvT_mono G hc γ β q r hΦ.2⟩

/-- **A quadruple admissible for local domains inside `𝔔'_Γ` has its pair `(𝐔, 0)` admissible for
`𝔔_Γ`** (Core, the proof of `lem:unit-inverse-walks`, its first sentence: `𝔔'_Γ ⊂ 𝔔_Γ`), if
`R_W ∉ {0, R_X}`: the domains of the pair agree with those of `𝔔'_Γ` except at the radius `R_W`,
where `𝔔_Γ` contains all pairs (upstream's `qGam'_sub_qGam`), and they read the configuration only
(upstream's `qGam_U`).  The local domains `𝔔_{ΓX}` of `lem:unit-second-entry` (upstream's
`QGamXT`) lie in `𝔔'_Γ` (`qGamXT_sub_qGam'`). -/
theorem _root_.CoreLean.WilsonLoop.admissible_qGam_of_subset_qGam'
    {ΩD : Set (Tor (ellT T.L T.mT))} (hD : GridDirichlet T hM hR ΩD) {ccube cE : ℝ} {RX : ℕ}
    {cGam : ℝ} {RW n : ℕ} {cGam' : ℝ} {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)}
    (h𝔔 : ∀ q r, 𝔔 q r ⊆ QGam' (hM := hM) (hR := hR) G ccube cE RX cGam RW n cGam' q r)
    (hRW₀ : RW ≠ 0) (hRWX : RW ≠ RX) {X : Set (Site (SequenceAverages.N0 T))} {Φ : Quad T N}
    (h : Admissible hD RW 𝔔 X Φ) :
    Admissible hD RW (QGam (hM := hM) (hR := hR) G ccube cE RX cGam) X ⟨Φ.U, 0, 0, 0⟩ := by
  intro q r hq hr hX
  have h₁ := h𝔔 q r (h q r hq hr hX)
  unfold QGam' at h₁
  split_ifs at h₁ with hc
  · obtain ⟨rfl, -⟩ := hc
    unfold QGam QY
    split_ifs <;> trivial
  · unfold QGam QY at h₁ ⊢
    split_ifs at h₁ ⊢ <;> exact h₁

end CoreLean.WalkFamilies

namespace CoreLean.WilsonLoop.WalkNumbers.IsSmall

open Lattices SeqDom SequenceAverages WalkBridge WalkFamilies

variable {N : ℕ} {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} (G : GaugeGroup N)
  {d d₀ : WalkNumbers} {c a : ℝ}

/-- **Numbers below a threshold have smaller local domains `𝔔_Γ`** than numbers `d₀` above the
threshold. -/
theorem qGam_subset (hd : d.IsSmall c a) (hc : c ≤ d₀.ccube) (hE : c ≤ d₀.cE) (hΓ : c ≤ d₀.cGam)
    (q : Cube T hM hR) (r : ℕ) : d.qGam (N := N) G hM hR q r ⊆ d₀.qGam G hM hR q r :=
  qGam_subset_of_le G (hd.ccube_le.trans hc) (hd.cE_le_of_le.trans hE)
    (hd.cGam_le_of_le.trans hΓ) _ q r

/-- **Numbers below a threshold have smaller local domains `𝔔_{ΓX}`** than numbers `d₀` above
the threshold, for a smaller `γ`. -/
theorem qGamX_subset (hd : d.IsSmall c a) (hc : c ≤ d₀.ccube) (hE : c ≤ d₀.cE)
    (hΓ : c ≤ d₀.cGam) (hP : c ≤ d₀.cGam') {γ γ' : ℝ} (hγ : γ ≤ γ') (n : ℕ) (β : ℝ)
    (q : Cube T hM hR) (r : ℕ) :
    d.qGamX (N := N) G hM hR n γ β q r ⊆ d₀.qGamX G hM hR n γ' β q r :=
  qGamXT_subset_of_le G (hd.ccube_le.trans hc) (hd.cE_le_of_le.trans hE)
    (hd.cGam_le_of_le.trans hΓ) ((hd.cGam'_le.trans hd.cGam_le_of_le).trans hP) hγ _ _ n β q r

/-- **Numbers below the least number `c'_Γ` of numbers `d₀` which are small have smaller local
domains `𝔔_{ΓX}`** than `d₀`, for a smaller `γ`. -/
theorem qGamX_subset_of_isSmall {c₀ a₀ : ℝ} (hd₀ : d₀.IsSmall c₀ a₀) (hd : d.IsSmall d₀.cGam' a)
    {γ γ' : ℝ} (hγ : γ ≤ γ') (n : ℕ) (β : ℝ) (q : Cube T hM hR) (r : ℕ) :
    d.qGamX (N := N) G hM hR n γ β q r ⊆ d₀.qGamX G hM hR n γ' β q r :=
  have hΓ := hd₀.cGam'_le
  hd.qGamX_subset G ((hΓ.trans hd₀.cGam_le).trans hd₀.cE_le) (hΓ.trans hd₀.cGam_le) hΓ le_rfl hγ
    n β q r

end CoreLean.WilsonLoop.WalkNumbers.IsSmall

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies RetainedUnit
  MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {n mw : ℕ}
  {hmw : mw ≤ S.mM} {hC : RetainedBaseCells (oldSeq S n) mw}
  {hM : 12 ≤ (retainedBaseReblock (oldSeq S n) mw hmw hC).L ^
    (retainedBaseReblock (oldSeq S n) mw hmw hC).mM}
  {hR : 12 * (retainedBaseReblock (oldSeq S n) mw hmw hC).L ≤
    (retainedBaseReblock (oldSeq S n) mw hmw hC).R}
  {hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR Set.univ} {RW : ℕ}
  {𝔔 𝔔' : DomFamily (S := retainedBaseReblock (oldSeq S n) mw hmw hC) (hM := hM) (hR := hR)
    (N := N)} {aw aw' : ℝ}

/-! ### Upstream's families of walk terms as our families -/

omit [NeZero N] in
/-- **A coordinate setting of the step is upstream's setting of `Γ_S`** (the condition `goodσ` of
upstream's statements, `WalkFamilies.UnitFormWalksStatementT2`, `WalkFamilies.setting_exists`). -/
theorem isStepCoord_iff {rM : ℝ} {U : Config N (nn (hS S) S.mT S.k 0)}
    {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n} :
    IsStepCoord S n rM U σ ↔ σ.Vref = Vq (hS S) S.mT S.k U n ∧ (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) ∧
      ∀ b, b ∈ σ.bset ↔ b ∈ bOext S n :=
  Iff.rfl

omit [NeZero N] in
/-- **A quadruple as in `thm:walks` is upstream's good quadruple** (the condition `good` of
upstream's `WalkFamilies.UnitSecondEntryStatementT`, `WalkFamilies.UnitLatticeVStatementT'`:
admissible for `𝔔` on the torus, with the configuration as in `thm:walks`, `K` a `2`-form and `ψ`
with values in `𝔤^c`). -/
theorem isWalkQuad_iff {Φ : Quad (retainedBaseReblock (oldSeq S n) mw hmw hC) N} :
    IsWalkQuad G hD RW 𝔔 aw Φ ↔ WalkFamilies.Admissible hD RW 𝔔 Set.univ Φ ∧
      WalkConfig G (retainedBaseReblock (oldSeq S n) mw hmw hC) Set.univ aw Φ.U ∧
      (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC :=
  ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃.K_antisymm, h₃.ψ_mem⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- **The data projection `π` takes its values in the data with values in `𝔤^c`.** -/
theorem projD_mem_lieCData (T : SeqDom) (μ : LBond T → Matrix (Fin N) (Fin N) ℂ) :
    projD hG T μ ∈ lieCData hG T :=
  mem_lieCData.2 fun c ↦ by rw [projD_apply]; exact proj_mem hG (μ c)

variable {Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))} {I : Type}
  {ω : I → RWalk hD RW} {b : I → ℝ}
  {K : I → Quad (retainedBaseReblock (oldSeq S n) mw hmw hC) N →
    (LBond (retainedBaseReblock (oldSeq S n) mw hmw hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond (retainedBaseReblock (oldSeq S n) mw hmw hC) → Matrix (Fin N) (Fin N) ℂ)}

omit [NeZero N] in
/-- **Upstream's family of walk terms on the data on `S`** (the form of the conclusions of
upstream's `lem:unit-form-walks`, `lem:unit-second-entry`, `thm:unit-lattice`(v)): a family
`(ω, b, K)` on `𝔔` from data to data with the constants `(B, 0, δ)`, compressed by `1_S`, whose
terms map the data with values in `𝔤^c` to such data at the quadruples admissible on the sets of
their walks, is a family on the data on `S` (`IsDataFamilyOn`). -/
theorem IsDataFamilyOn.of_mapsTo {B δ : ℝ}
    (hF : IsWalkFamily G (dataKind _) (dataKind _) 𝔔 B 0 δ ω b K)
    (hR : ∀ ι Φ, (restrS S n Sb).comp (K ι Φ) = K ι Φ ∧ (K ι Φ).comp (restrS S n Sb) = K ι Φ)
    (h𝔤 : ∀ ι Φ, WalkFamilies.Admissible hD RW 𝔔 (ω ι).X Φ →
      ∀ μ : LBond _ → Matrix (Fin N) (Fin N) ℂ, (∀ c, μ c ∈ G.lieC) → ∀ c, K ι Φ μ c ∈ G.lieC) :
    IsDataFamilyOn hG Sb 𝔔 B δ (⟨I, ω, b, K⟩ : DataFamily hD RW N) where
  isFamily := hF
  mapsToOn ι Φ hΦ _ hμ := mem_lieCData.2 (h𝔤 ι Φ hΦ _ (mem_lieCData.1 hμ))
  isCompressedBy := hR

/-- **Upstream's family of walk terms fixed by the data projection is a family on the data on
`S`** (the form of the conclusions of upstream's `lem:unit-form-walks`,
`WalkFamilies.UnitFormWalksStatementT2`(i)): `IsDataFamilyOn.of_mapsTo`, since `π` takes its values
in the data with values in `𝔤^c`. -/
theorem IsDataFamilyOn.of_isWalkFamily {B δ : ℝ}
    (hF : IsWalkFamily G (dataKind _) (dataKind _) 𝔔 B 0 δ ω b K)
    (hR : ∀ ι Φ, (restrS S n Sb).comp (K ι Φ) = K ι Φ ∧ (K ι Φ).comp (restrS S n Sb) = K ι Φ)
    (hπ : ∀ ι Φ, (projD hG _).comp (K ι Φ) = K ι Φ) :
    IsDataFamilyOn hG Sb 𝔔 B δ (⟨I, ω, b, K⟩ : DataFamily hD RW N) :=
  .of_mapsTo hG hF hR fun ι Φ _ μ _ ↦ by
    rw [← hπ ι Φ, ContinuousLinearMap.comp_apply]
    exact mem_lieCData.1 (projD_mem_lieCData hG _ _)

/-- **Upstream's family of `Γ_S(𝐔, 0)` is a family of `lem:unit-form-walks`(i)** (the conclusions
(i) of upstream's `WalkFamilies.UnitFormWalksStatementT2`, with the radii `0` and `R_X` of the
Core): a family on the data on `S` (`IsDataFamilyOn.of_isWalkFamily`) whose terms do not depend on
the second entry, whose walks have the radii `0` and `R_X`, which is an expansion of `Γ_S(𝐔, 0)` at
the good quadruples and settings, and whose entries are bounded as in the Core. -/
theorem IsUnitFormWalks.of_isWalkFamily {RX : ℕ} {rM CU δU : ℝ}
    (hF : IsWalkFamily G (dataKind _) (dataKind _) 𝔔 CU 0 δU ω b K)
    (hind : ∀ ι Φ Φ', Φ.U = Φ'.U → K ι Φ = K ι Φ')
    (hrad : ∀ ι, ∀ q ∈ (ω ι).cubes, q.2 = 0 ∨ q.2 = RX)
    (hR : ∀ ι Φ, (restrS S n Sb).comp (K ι Φ) = K ι Φ ∧ (K ι Φ).comp (restrS S n Sb) = K ι Φ)
    (hπ : ∀ ι Φ, (projD hG _).comp (K ι Φ) = K ι Φ)
    (hexp : ∀ Φ, IsWalkQuad G hD RW 𝔔 aw Φ → ∀ σ, IsStepCoord S n rM Φ.U σ →
      IsWalkExpansion K Φ (GammaS hG S n Set.univ Φ.U 0 σ Sb))
    (hent : ∀ ι Φ, WalkFamilies.Admissible hD RW 𝔔 (ω ι).X Φ → ∀ c c' Z,
      ‖entry (K ι Φ) c c' Z‖ ≤ b ι * Real.exp (-(δU * (ω ι).dist (cm c) (cm c'))) * ‖Z‖) :
    IsUnitFormWalks hG Sb RX 𝔔 aw rM CU δU (⟨I, ω, b, K⟩ : DataFamily hD RW N) where
  toIsDataFamilyOn := .of_isWalkFamily hG hF hR hπ
  term_eq := hind
  radius := hrad
  isExpansion _ hU σ hσ := hexp _ hU σ hσ
  entry_le ι Φ hΦ c c' Z _ := hent ι Φ hΦ c c' Z

/-- **Upstream's family of `Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)` is a family of `lem:unit-second-entry`(ii)**.
In `WalkFamilies.USEBody`, `PresLie` gives the mapping property
even before imposing admissibility. For the quadruples of the Core, upstream's
`WalkFamilies.seProper_stFU` supplies `hpair` (`WalkTermFamily.isPairFunction_iff_seProper`). The
expansion holds at good quadruples and settings (`isWalkQuad_iff`, `isStepCoord_iff`). -/
theorem IsSecondEntryWalks.of_isWalkFamily {rM B δ : ℝ}
    (hF : IsWalkFamily G (dataKind _) (dataKind _) 𝔔 B 0 δ ω b K)
    (hR : ∀ ι Φ, (restrS S n Sb).comp (K ι Φ) = K ι Φ ∧ (K ι Φ).comp (restrS S n Sb) = K ι Φ)
    (h𝔤 : ∀ ι Φ, WalkFamilies.Admissible hD RW 𝔔 (ω ι).X Φ →
      ∀ μ : LBond _ → Matrix (Fin N) (Fin N) ℂ, (∀ c, μ c ∈ G.lieC) → ∀ c, K ι Φ μ c ∈ G.lieC)
    (hpair : (⟨I, ω, b, K⟩ : DataFamily hD RW N).IsPairFunction G 𝔔)
    (hexp : ∀ Φ, IsWalkQuad G hD RW 𝔔 aw Φ → ∀ σ, IsStepCoord S n rM Φ.U σ →
      IsWalkExpansion K Φ
        (GammaS hG S n Set.univ Φ.U Φ.J σ Sb - GammaS hG S n Set.univ Φ.U 0 σ Sb)) :
    IsSecondEntryWalks hG Sb 𝔔 aw rM B δ (⟨I, ω, b, K⟩ : DataFamily hD RW N) where
  toIsDataFamilyOn := .of_mapsTo hG hF hR h𝔤
  isPairFunction := hpair
  isExpansion := hexp

/-- **Upstream's family of the resolvents `(x + Γ_S(𝐔, 𝐉))^{-1}` is a family of
`lem:unit-second-entry`(iii), `thm:unit-lattice`(v)**. Upstream's `WalkFamilies.USEBody` passes
`PresLie` from the zero-current inverse to the resolvent. Here we also need compression term by
term and `lem:second-entry`(i) on `Quad.IsCore G` (`isPairFunction_useAtResolvent` in
`WalkFamilySecondEntry`). The expansion at good quadruples and settings gives an inverse on the
data on `S` with values in `𝔤^c` (`ContinuousLinearMap.isInverseOn_iff`). -/
theorem IsResolventWalks.of_isWalkFamily {rM γr B δ : ℝ}
    {K : ℝ → I → Quad (retainedBaseReblock (oldSeq S n) mw hmw hC) N →
      (LBond (retainedBaseReblock (oldSeq S n) mw hmw hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
        (LBond (retainedBaseReblock (oldSeq S n) mw hmw hC) → Matrix (Fin N) (Fin N) ℂ)}
    (hF : ∀ x ∈ Set.Icc (0 : ℝ) γr, IsWalkFamily G (dataKind _) (dataKind _) 𝔔 B 0 δ ω b (K x))
    (hcont : ∀ ι Φ, ContinuousOn (fun x ↦ K x ι Φ) (Set.Icc 0 γr))
    (hR : ∀ x ∈ Set.Icc (0 : ℝ) γr, ∀ ι Φ,
      (restrS S n Sb).comp (K x ι Φ) = K x ι Φ ∧ (K x ι Φ).comp (restrS S n Sb) = K x ι Φ)
    (h𝔤 : ∀ x ∈ Set.Icc (0 : ℝ) γr, ∀ ι Φ, WalkFamilies.Admissible hD RW 𝔔 (ω ι).X Φ →
      ∀ μ : LBond _ → Matrix (Fin N) (Fin N) ℂ, (∀ c, μ c ∈ G.lieC) → ∀ c, K x ι Φ μ c ∈ G.lieC)
    (hpair : ∀ x ∈ Set.Icc (0 : ℝ) γr,
      (⟨I, ω, b, K x⟩ : DataFamily hD RW N).IsPairFunction G 𝔔)
    (hexp : ∀ x ∈ Set.Icc (0 : ℝ) γr, ∀ Φ, IsWalkQuad G hD RW 𝔔 aw Φ →
      ∀ σ, IsStepCoord S n rM Φ.U σ →
        ∃ Inv, Inv = (restrS (N := N) S n Sb).comp (Inv.comp (restrS S n Sb)) ∧
        (∀ μ : LBond _ → Matrix (Fin N) (Fin N) ℂ, (∀ c, μ c ∈ G.lieC) → (∀ c, Inv μ c ∈ G.lieC) ∧
          ((x : ℂ) • restrS (N := N) S n Sb + GammaS hG S n Set.univ Φ.U Φ.J σ Sb) (Inv μ) =
            restrS S n Sb μ ∧
          Inv (((x : ℂ) • restrS (N := N) S n Sb + GammaS hG S n Set.univ Φ.U Φ.J σ Sb) μ) =
            restrS S n Sb μ) ∧
        IsWalkExpansion (K x) Φ Inv) :
    IsResolventWalks hG Sb 𝔔 aw rM γr B δ
      (⟨I, ω, fun _ ↦ b, K⟩ : DataParamFamily hD RW N) where
  isDataFamilyOn x hx := .of_mapsTo hG (hF x hx) (hR x hx) (h𝔤 x hx)
  isPairFunction := hpair
  continuousOn := hcont
  isExpansion x hx Φ hΦ σ hσ := by
    obtain ⟨X, hX, hinv, hexpX⟩ := hexp x hx Φ hΦ σ hσ
    have hX0 : X - (0 : ℝ → ℂ) x • restrS S n Sb = X := by simp
    refine ⟨X, ContinuousLinearMap.isInverseOn_iff.2 ⟨hX, fun μ hμ ↦ ?_⟩,
      (congrArg (IsWalkExpansion (K x) Φ) hX0).mpr hexpX⟩
    obtain ⟨h₁, h₂, h₃⟩ := hinv μ (mem_lieCData.1 hμ)
    exact ⟨mem_lieCData.2 h₁, h₂, h₃⟩

/-! ### Smaller local domains, a smaller `a_w` and a smaller rate -/

omit [NeZero N] in
/-- **A quadruple as in `thm:walks` for smaller local domains and a smaller `a_w`** is one for the
larger ones. -/
theorem IsWalkQuad.mono {Φ : Quad (retainedBaseReblock (oldSeq S n) mw hmw hC) N}
    (h : IsWalkQuad G hD RW 𝔔 aw Φ) (h𝔔 : ∀ q r, 𝔔 q r ⊆ 𝔔' q r) (haw : aw ≤ aw') :
    IsWalkQuad G hD RW 𝔔' aw' Φ :=
  ⟨h.admissible.of_sub h𝔔, walkConfig_mono haw h.walkConfig, h.isFormQuad⟩

omit [NeZero N] in
include hG in
/-- **A quadruple as in `thm:walks` admissible for local domains inside `𝔔'_Γ` gives such a pair
`(𝐔, 0)` for `𝔔_Γ`** (`admissible_qGam_of_subset_qGam'`, `isFormQuad_zero`), if
`R_W ∉ {0, R_X}`; with `exists_isStepCoord`, there is a coordinate setting of the step at it. -/
theorem IsWalkQuad.pair_qGam_of_subset_qGam' {ccube cE : ℝ} {RX : ℕ} {cGam cGam' : ℝ}
    (h𝔔 : ∀ q r, 𝔔 q r ⊆ QGam' (hM := hM) (hR := hR) G ccube cE RX cGam RW n cGam' q r)
    (hRW₀ : RW ≠ 0) (hRWX : RW ≠ RX) {Φ : Quad (retainedBaseReblock (oldSeq S n) mw hmw hC) N}
    (h : IsWalkQuad G hD RW 𝔔 aw Φ) :
    IsWalkQuad G hD RW (QGam (hM := hM) (hR := hR) G ccube cE RX cGam) aw ⟨Φ.U, 0, 0, 0⟩ :=
  ⟨admissible_qGam_of_subset_qGam' G hD h𝔔 hRW₀ hRWX h.admissible, h.walkConfig,
    isFormQuad_zero hG _ _⟩

variable {F : DataFamily hD RW N}

omit [NeZero N] in
/-- **A family on the data on `S` is one on smaller local domains**, with the same constants
(upstream's `IsWalkFamily.mono_dom`). -/
theorem IsDataFamilyOn.mono {B δ : ℝ} (h : IsDataFamilyOn hG Sb 𝔔' B δ F)
    (h𝔔 : ∀ q r, 𝔔 q r ⊆ 𝔔' q r) : IsDataFamilyOn hG Sb 𝔔 B δ F where
  isFamily := IsWalkFamily.mono_dom h.isFamily h𝔔
  mapsToOn ι Φ hΦ := h.mapsToOn ι Φ (hΦ.of_sub h𝔔)
  isCompressedBy := h.isCompressedBy

/-- **A family on the data on `S` with the rate `δ` is one with every smaller rate** (upstream's
`IsWalkFamily.mono_rate`). -/
theorem IsDataFamilyOn.mono_rate {B δ δ' : ℝ} (h : IsDataFamilyOn hG Sb 𝔔 B δ F) (hδ : δ' ≤ δ) :
    IsDataFamilyOn hG Sb 𝔔 B δ' F where
  isFamily := h.isFamily.mono_rate (dataKind_blk_nonneg _) hδ
  mapsToOn := h.mapsToOn
  isCompressedBy := h.isCompressedBy

/-- **A family of `lem:unit-form-walks`(i) is one on smaller local domains and with a smaller
`a_w`**, with the same constants: its expansion is required at fewer pairs. -/
theorem IsUnitFormWalks.mono {RX : ℕ} {rM CU δU : ℝ}
    (h : IsUnitFormWalks hG Sb RX 𝔔' aw' rM CU δU F) (h𝔔 : ∀ q r, 𝔔 q r ⊆ 𝔔' q r)
    (haw : aw ≤ aw') : IsUnitFormWalks hG Sb RX 𝔔 aw rM CU δU F where
  toIsDataFamilyOn := h.toIsDataFamilyOn.mono hG h𝔔
  term_eq := h.term_eq
  radius := h.radius
  isExpansion U hU := h.isExpansion U (hU.mono h𝔔 haw)
  entry_le ι Φ hΦ := h.entry_le ι Φ (hΦ.of_sub h𝔔)

/-- **A family of `lem:unit-form-walks`(i) is a family on `𝔔_{ΓX}`** (Core, the remark after
`def:walk-expansion`: a family on `𝔔_Γ` whose terms do not depend on the second entry is a family on
`𝔔_{ΓX}`), with the same constants, as `𝔔_{ΓX} ⊆ 𝔔_Γ`. -/
theorem IsUnitFormWalks.isDataFamilyOn_qGamX {d : WalkNumbers} {RX : ℕ} {rM CU δU γ β : ℝ}
    (h : IsUnitFormWalks hG Sb RX (d.qGam G hM hR) aw rM CU δU F) :
    IsDataFamilyOn hG Sb (d.qGamX G hM hR n γ β) CU δU F :=
  h.toIsDataFamilyOn.mono hG (d.qGamX_subset_qGam G n γ β)

/-- **The terms of a family of `lem:unit-form-walks`(i) depend on the second entry only**
(`lem:second-entry`(i)), on all local domains: they do not depend on it at all. -/
theorem IsUnitFormWalks.isPairFunction {RX : ℕ} {rM CU δU : ℝ}
    (h : IsUnitFormWalks hG Sb RX 𝔔' aw rM CU δU F) : F.IsPairFunction G 𝔔 :=
  fun ι Φ Φ' _ _ _ _ hJ ↦ h.term_eq ι Φ Φ' hJ.1

/-- **A family of `lem:unit-form-walks`(i) is an expansion of `Γ_S(𝐔, 0)` at the quadruples of
`𝔔_{ΓX}`** (Core, the remark after `def:walk-expansion`): at every quadruple as in `thm:walks`
admissible for `𝔔_{ΓX}`, as `(𝐔, 0)` is then admissible for `𝔔_Γ`
(`admissible_qGam_of_subset_qGam'`) and the terms do not depend on the second entry. -/
theorem IsUnitFormWalks.isExpansion_qGamX {d : WalkNumbers} {RX : ℕ} {rM CU δU γ β : ℝ}
    {F : DataFamily hD (200 * S.L) N}
    (h : IsUnitFormWalks hG Sb RX (d.qGam G hM hR) aw rM CU δU F)
    {Φ : Quad (retainedBaseReblock (oldSeq S n) mw hmw hC) N}
    (hΦ : IsWalkQuad G hD (200 * S.L) (d.qGamX G hM hR n γ β) aw Φ)
    {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n} (hσ : IsStepCoord S n rM Φ.U σ) :
    F.IsExpansion Φ (GammaS hG S n Set.univ Φ.U 0 σ Sb) := by
  have hL := S.Lpos
  have hRW₀ : 200 * S.L ≠ 0 := by omega
  have hRWX : 200 * S.L ≠ 50 * S.L := by omega
  have hΦ₀ : IsWalkQuad G hD (200 * S.L) (d.qGam G hM hR) aw ⟨Φ.U, 0, 0, 0⟩ :=
    hΦ.pair_qGam_of_subset_qGam' hG (d.qGamX_subset_qGam' G hM hR n γ β) hRW₀ hRWX
  intro f
  convert h.isExpansion Φ.U hΦ₀ σ hσ f using 2 with ι
  rw [h.term_eq ι ⟨Φ.U, 0, 0, 0⟩ Φ rfl]

/-- **A family of `lem:unit-second-entry`(ii) is one on smaller local domains, with a smaller
`a_w` and with a smaller rate**, with the same constant. -/
theorem IsSecondEntryWalks.mono {rM B δ δ' : ℝ} (h : IsSecondEntryWalks hG Sb 𝔔' aw' rM B δ F)
    (h𝔔 : ∀ q r, 𝔔 q r ⊆ 𝔔' q r) (haw : aw ≤ aw') (hδ : δ' ≤ δ) :
    IsSecondEntryWalks hG Sb 𝔔 aw rM B δ' F where
  toIsDataFamilyOn := (h.toIsDataFamilyOn.mono hG h𝔔).mono_rate hG hδ
  isPairFunction := h.isPairFunction.mono h𝔔
  isExpansion Φ hΦ := h.isExpansion Φ (hΦ.mono h𝔔 haw)

/-- **A family on the data on `S` depending on a parameter is one on smaller local domains and
with a smaller rate**, with the same constants. -/
theorem IsDataParamFamilyOn.mono {δ δ' : ℝ} {s : Set ℝ} {B : ℝ → ℝ}
    {F : DataParamFamily hD RW N} (h : IsDataParamFamilyOn hG Sb 𝔔' s B δ F)
    (h𝔔 : ∀ q r, 𝔔 q r ⊆ 𝔔' q r) (hδ : δ' ≤ δ) : IsDataParamFamilyOn hG Sb 𝔔 s B δ' F where
  isDataFamilyOn x hx := ((h.isDataFamilyOn x hx).mono hG h𝔔).mono_rate hG hδ
  isPairFunction x hx := (h.isPairFunction x hx).mono h𝔔
  continuousOn := h.continuousOn

omit [NeZero N] in
/-- **A family on the data on `S` depending on a parameter is one on every subset** of the
parameters. -/
theorem IsDataParamFamilyOn.mono_set {δ : ℝ} {s t : Set ℝ} {B : ℝ → ℝ}
    {F : DataParamFamily hD RW N} (h : IsDataParamFamilyOn hG Sb 𝔔 s B δ F) (hts : t ⊆ s) :
    IsDataParamFamilyOn hG Sb 𝔔 t B δ F where
  isDataFamilyOn x hx := h.isDataFamilyOn x (hts hx)
  isPairFunction x hx := h.isPairFunction x (hts hx)
  continuousOn ι Φ := (h.continuousOn ι Φ).mono hts

/-- **A family of the shifted resolvents on a set of parameters is one on smaller local domains,
with a smaller `a_w` and with a smaller rate**, with the same constants; in particular a family of
the resolvents (`IsResolventWalksOn`, `IsResolventWalks`). -/
theorem IsShiftedResolventWalksOn.mono {rM δ δ' : ℝ} {s : Set ℝ} {c : ℝ → ℂ} {B : ℝ → ℝ}
    {F : DataParamFamily hD RW N} (h : IsShiftedResolventWalksOn hG Sb 𝔔' aw' rM s c B δ F)
    (h𝔔 : ∀ q r, 𝔔 q r ⊆ 𝔔' q r) (haw : aw ≤ aw') (hδ : δ' ≤ δ) :
    IsShiftedResolventWalksOn hG Sb 𝔔 aw rM s c B δ' F where
  toIsDataParamFamilyOn := h.toIsDataParamFamilyOn.mono hG h𝔔 hδ
  isExpansion x hx Φ hΦ := h.isExpansion x hx Φ (hΦ.mono h𝔔 haw)

/-- **A family of the shifted resolvents on a set of parameters is one on every subset.** -/
theorem IsShiftedResolventWalksOn.mono_set {rM δ : ℝ} {s t : Set ℝ} {c : ℝ → ℂ} {B : ℝ → ℝ}
    {F : DataParamFamily hD RW N} (h : IsShiftedResolventWalksOn hG Sb 𝔔 aw rM s c B δ F)
    (hts : t ⊆ s) : IsShiftedResolventWalksOn hG Sb 𝔔 aw rM t c B δ F where
  toIsDataParamFamilyOn := h.toIsDataParamFamilyOn.mono_set hG hts
  isExpansion x hx := h.isExpansion x (hts hx)

/-- **A family of `lem:square-root-walks` is one on smaller local domains, with a smaller `a_w` and
with a smaller rate**, with the same constant. -/
theorem IsInvSqrtWalks.mono {rM B δ δ' : ℝ} (h : IsInvSqrtWalks hG Sb 𝔔' aw' rM B δ F)
    (h𝔔 : ∀ q r, 𝔔 q r ⊆ 𝔔' q r) (haw : aw ≤ aw') (hδ : δ' ≤ δ) :
    IsInvSqrtWalks hG Sb 𝔔 aw rM B δ' F where
  toIsDataFamilyOn := (h.toIsDataFamilyOn.mono hG h𝔔).mono_rate hG hδ
  isPairFunction := h.isPairFunction.mono h𝔔
  isExpansion Φ hΦ := h.isExpansion Φ (hΦ.mono h𝔔 haw)

/-- **A family of `lem:logarithm-walks` is one on smaller local domains, with a smaller `a_w` and
with a smaller rate**, with the same constant. -/
theorem IsLogWalks.mono {rM γr B δ δ' : ℝ} (h : IsLogWalks hG Sb 𝔔' aw' rM γr B δ F)
    (h𝔔 : ∀ q r, 𝔔 q r ⊆ 𝔔' q r) (haw : aw ≤ aw') (hδ : δ' ≤ δ) :
    IsLogWalks hG Sb 𝔔 aw rM γr B δ' F where
  toIsDataFamilyOn := (h.toIsDataFamilyOn.mono hG h𝔔).mono_rate hG hδ
  isPairFunction := h.isPairFunction.mono h𝔔
  isExpansion Φ hΦ := h.isExpansion Φ (hΦ.mono h𝔔 haw)

/-! ### Larger constants -/

/-- **A family on the data on `S` is one with every larger constant.** -/
theorem IsDataFamilyOn.mono_const {B B' δ : ℝ} (h : IsDataFamilyOn hG Sb 𝔔 B δ F) (hB : B ≤ B') :
    IsDataFamilyOn hG Sb 𝔔 B' δ F where
  isFamily := IsWalkFamily.mono_const h.isFamily hB
  mapsToOn := h.mapsToOn
  isCompressedBy := h.isCompressedBy

/-- **A family on the data on `S` depending on a parameter is one with all larger constants.** -/
theorem IsDataParamFamilyOn.mono_const {s : Set ℝ} {B B' : ℝ → ℝ} {δ : ℝ}
    {F : DataParamFamily hD RW N} (h : IsDataParamFamilyOn hG Sb 𝔔 s B δ F)
    (hB : ∀ x ∈ s, B x ≤ B' x) : IsDataParamFamilyOn hG Sb 𝔔 s B' δ F where
  isDataFamilyOn x hx := (h.isDataFamilyOn x hx).mono_const hG (hB x hx)
  isPairFunction := h.isPairFunction
  continuousOn := h.continuousOn

/-- **A family of the shifted resolvents is one with all larger constants.** -/
theorem IsShiftedResolventWalksOn.mono_const {rM : ℝ} {s : Set ℝ} {c : ℝ → ℂ} {B B' : ℝ → ℝ}
    {δ : ℝ} {F : DataParamFamily hD RW N} (h : IsShiftedResolventWalksOn hG Sb 𝔔 aw rM s c B δ F)
    (hB : ∀ x ∈ s, B x ≤ B' x) : IsShiftedResolventWalksOn hG Sb 𝔔 aw rM s c B' δ F where
  toIsDataParamFamilyOn := h.toIsDataParamFamilyOn.mono_const hG hB
  isExpansion := h.isExpansion

end CoreLean.WilsonLoop
