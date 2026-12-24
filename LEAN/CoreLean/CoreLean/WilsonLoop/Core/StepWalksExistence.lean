module

public import CoreLean.USE0
public import CoreLean.WilsonLoop.Core.StepWalks

@[expose] public section

/-!
# The existence of the walk families of a step — `lem:unit-form-walks`, `lem:unit-second-entry`,
`lem:square-root-walks`, `lem:logarithm-walks`, `thm:unit-lattice`(v)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, §12.3–§13) proves the existence of the walk
families of a step lemma by lemma, each proof using the families of the earlier lemmas.  This file
states these lemmas, one theorem for each, in the form of `StepWalks.lean`
(`IsUnitFormWalks`, `IsSecondEntryWalks`, `IsResolventWalks`, `IsInvSqrtWalks`, `IsLogWalks`),
with the earlier families as inputs.  They are the independent branches of the skeleton; from them
`exists_isStepWalks` chooses the families of all steps at once, with no `sorry` of its own.

## The quantifiers

The Core fixes its numbers in an order.  The rate bound of `lem:unit-second-entry`, `γ_r` and the
constants `C_U`, `δ_U`, `δ_I`, `2C^U_{inv}` depend on `L` and `G` only (the lemmas say so).  The
exponent `β` of the local domains `𝔔^γ_v` comes next: the numbers `c_cube`, `c_E`, `c_Γ`, `c'_Γ`
of the local domains depend on `L`, `G` and `β` (`lem:block-extension`, l. 10267; the table of the
numbers, l. 23763), and so do `M_w`, `a_w`, the constants `C_I`, `γ_U`, `C_{1/2}`, `C_{log}` and the
lower bound of `M`; then come `γ ≤ γ_U` and the step.  Each lemma requires the numbers `M_w` large
and `c_cube, …, a_w` small enough, and its own constants are uniform in the step.  The theorems
state this as thresholds: each gives its thresholds (`WalkNumbers.IsSmall`, `mw₀ ≤ mw`,
`IsWalkStep` with the lower bounds `ϱ` of `M` and `Rw` of the separation), after `β` where `β` is
in play, and holds for **all** numbers beyond them, so that `exists_isStepWalks` can take the
numbers beyond the thresholds of all lemmas, and expose its own thresholds to its users.  The
constants of the earlier families are universally quantified inputs, chosen before the constants
which depend on them (`γ_r` depends on `C_U` and `δ_U`, `eq:unit-inverse-constants`).

The facts about the setting of a step which are not about the families are separate theorems: the
existence of the coordinate settings of upstream's `Γ_S` (`exists_isStepCoord`) and the bound
`‖Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)‖₂ ≤ ½` of `lem:unit-second-entry`(ii)
(`exists_dataNorm₂_gammaS_sub_le`).

## Main definitions

* `CoreLean.WilsonLoop.WalkNumbers`, `WalkNumbers.IsSmall`: the numbers of the local domains and of
  `thm:walks`, and their smallness; `WalkNumbers.qGam`, `WalkNumbers.qGamX`: the local domains
  `𝔔_Γ`, `𝔔_{ΓX}` with these numbers.
* `CoreLean.WilsonLoop.IsWalkStep`: the conditions of the Core on a step.

## Main statements

* `exists_isUnitFormWalks` (`lem:unit-form-walks`(i)), `exists_isSecondEntryWalks`
  (`lem:unit-second-entry`(ii)), `exists_isResolventWalks` (`lem:unit-inverse-walks`(iv),
  `lem:unit-second-entry`(iii), `thm:unit-lattice`(v)), `exists_isInvSqrtWalks`
  (`lem:square-root-walks`), `exists_isLogWalks` (`lem:logarithm-walks`): sorried, the branches.
* `exists_isStepCoord`, `exists_dataNorm₂_gammaS_sub_le`: sorried, about the setting.
* `exists_isStepWalks`: the walk families of all steps, proved from the branches.

## References

* Core, `def:step-setting`, `def:parameter-operators`, `def:unit-walks`, `lem:unit-form-walks`,
  `eq:unit-inverse-constants`, `lem:unit-inverse-walks`, `lem:unit-second-entry`,
  `lem:square-root-walks`, `lem:logarithm-walks`, `thm:unit-lattice`(v).
-/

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

section Domains

variable {N : ℕ} {T : SeqDom}

/-- **`𝔔_Γ` with the numbers `d`** (upstream's `QGam`, `def:unit-walks`(i)), with `R_X = 50L`. -/
abbrev qGam (d : WalkNumbers) (G : GaugeGroup N) (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R) :
    DomFamily (S := T) (hM := hM) (hR := hR) (N := N) :=
  QGam G d.ccube d.cE (50 * T.L) d.cGam

/-- **`𝔔_{ΓX}` with the numbers `d`** (upstream's `QGamXT`, `lem:unit-second-entry`), with
`R_X = 50L`, `R_W = 200L`, the scale `n` of the cubes `𝒟_n` and the numbers `γ`, `β` of
`𝔔^γ_v`.  The domains `𝔔^γ_v(□)` are upstream's `QvT`, which read the second entry on `□̃⁹` as
the Core's `lem:vertex-walks` does (upstream's `QGamX` is formed with `Qv`, which does not). -/
abbrev qGamX (d : WalkNumbers) (G : GaugeGroup N) (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R)
    (n : ℕ) (γ β : ℝ) : DomFamily (S := T) (hM := hM) (hR := hR) (N := N) :=
  QGamXT G d.ccube d.cE (50 * T.L) d.cGam (200 * T.L) n d.cGam' γ β

/-- `𝔔_{ΓX} ⊆ 𝔔'_Γ`: with `IsWalkQuad.pair_qGam_of_subset_qGam'`, a quadruple of `𝔔_{ΓX}` gives
a pair `(𝐔, 0)` of `𝔔_Γ`. -/
theorem qGamX_subset_qGam' (d : WalkNumbers) (G : GaugeGroup N) (hM : 12 ≤ T.L ^ T.mM)
    (hR : 12 * T.L ≤ T.R) (n : ℕ) (γ β : ℝ) (q : Cube T hM hR) (r : ℕ) :
    d.qGamX G hM hR n γ β q r ⊆
      QGam' (hM := hM) (hR := hR) G d.ccube d.cE (50 * T.L) d.cGam (200 * T.L) n d.cGam' q r :=
  Set.inter_subset_left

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

theorem IsWalkStep.mono {L mw : ℕ} {ϱ ϱ' : ℝ} {Rw Rw' : ℕ} {S : SeqDom} {n : ℕ}
    (h : IsWalkStep L mw ϱ Rw S n) (hϱ : ϱ' ≤ ϱ) (hRw : Rw' ≤ Rw) : IsWalkStep L mw ϱ' Rw' S n :=
  { h with
    le_blockSize := hϱ.trans h.le_blockSize
    separation := (Nat.mul_le_mul_right _ hRw).trans h.separation }

/-- A choice of a witness of an implication: if `p` gives an `a` with `q a`, there is an `a` which
has `q a` whenever `p` holds. -/
private theorem exists_imp_of_imp_exists {α : Sort*} [Nonempty α] {p : Prop} {q : α → Prop}
    (h : p → ∃ a, q a) : ∃ a, p → q a := by
  by_cases hp : p
  · obtain ⟨a, ha⟩ := h hp
    exact ⟨a, fun _ ↦ ha⟩
  · exact ⟨Classical.arbitrary α, fun h' ↦ (hp h').elim⟩

/-- Five elements above `y` of a linear order have a common lower bound above `y`. -/
private theorem exists_gt_le₅ {α : Type*} [LinearOrder α] {y x₁ x₂ x₃ x₄ x₅ : α} (h₁ : y < x₁)
    (h₂ : y < x₂) (h₃ : y < x₃) (h₄ : y < x₄) (h₅ : y < x₅) :
    ∃ x, y < x ∧ x ≤ x₁ ∧ x ≤ x₂ ∧ x ≤ x₃ ∧ x ≤ x₄ ∧ x ≤ x₅ :=
  ⟨min (min x₁ x₂) (min x₃ (min x₄ x₅)), lt_min (lt_min h₁ h₂) (lt_min h₃ (lt_min h₄ h₅)),
    min_le_of_left_le (min_le_left _ _), min_le_of_left_le (min_le_right _ _),
    min_le_of_right_le (min_le_left _ _),
    min_le_of_right_le (min_le_of_right_le (min_le_left _ _)),
    min_le_of_right_le (min_le_of_right_le (min_le_right _ _))⟩

/-- Five elements of a linear order have a common upper bound. -/
private theorem exists_ge₅ {α : Type*} [LinearOrder α] (x₁ x₂ x₃ x₄ x₅ : α) :
    ∃ x, x₁ ≤ x ∧ x₂ ≤ x ∧ x₃ ≤ x ∧ x₄ ≤ x ∧ x₅ ≤ x :=
  ⟨max (max x₁ x₂) (max x₃ (max x₄ x₅)), le_max_of_le_left (le_max_left _ _),
    le_max_of_le_left (le_max_right _ _), le_max_of_le_right (le_max_left _ _),
    le_max_of_le_right (le_max_of_le_right (le_max_left _ _)),
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _))⟩

/-! ### The branches -/

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) [CompactSpace G.carrier]
  [ConnectedSpace G.carrier] {L : ℕ} (hL : 28 ≤ L)
  {rM : ℝ} (hrM : 0 < rM)

include hG hL hrM

/-- **The coordinate settings of the step exist** (Core, `def:unit-form`, `lem:unit-form-walks`(i):
"the objects of `def:unit-form` exist"): at every pair `(𝐔, 0)` on `T^{(0)}` admissible for `𝔔_Γ`
whose configuration is as in `thm:walks`, there is a coordinate setting of the step `S` at the scale
`n` (`IsStepCoord`), for numbers beyond thresholds which depend on `L`, `G` and `rM` only.  With
`IsWalkQuad.pair_qGam_of_subset_qGam'` and `WalkNumbers.qGamX_subset_qGam'`, it serves the
quadruples admissible for `𝔔_{ΓX}`. -/
theorem exists_isStepCoord :
    ∃ (c a ϱ : ℝ) (mw₀ Rw : ℕ), 0 < c ∧ 0 < a ∧
      ∀ d : WalkNumbers, d.IsSmall c a → ∀ mw, mw₀ ≤ mw → ∀ S n, IsWalkStep L mw ϱ Rw S n →
      ∀ hmw hC hM hR (hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR
        Set.univ), ∀ U, IsWalkQuad G hD (200 * S.L) (d.qGam G hM hR) d.aw ⟨U, 0, 0, 0⟩ →
        ∃ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n, IsStepCoord S n rM U σ := by
  sorry

/-- **`lem:unit-form-walks`(i)**: there are thresholds of the numbers and constants `C_U ≥ 0`,
`δ_U > 0`, which depend on `L`, `G` and `rM` only, such that for all numbers beyond the thresholds,
every step as in the Core and every `S ⊆ 𝖻^*(𝒪)` there is a family with `IsUnitFormWalks`, with
`R_X = 50L`, `R_W = 200L` and the local domains `𝔔_Γ`.  (The lemma does not involve `β`.) -/
theorem exists_isUnitFormWalks :
    ∃ (c a CU δU ϱ : ℝ) (mw₀ Rw : ℕ), 0 < c ∧ 0 < a ∧ 0 ≤ CU ∧ 0 < δU ∧
      ∀ d : WalkNumbers, d.IsSmall c a → ∀ mw, mw₀ ≤ mw → ∀ S n, IsWalkStep L mw ϱ Rw S n →
      ∀ hmw hC hM hR (hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR
        Set.univ), ∀ Sb ⊆ bStarO S n, ∃ F : DataFamily hD (200 * S.L) N,
        IsUnitFormWalks hG Sb (50 * S.L) (d.qGam G hM hR) d.aw rM CU δU F := by
  sorry

/-- **`lem:unit-second-entry`(ii)**: there is a rate `δ > 0`, which depends on `L`, `G` and `rM`
only, and for every `β ∈ (0, 1)` there are thresholds of the numbers and constants `C_I ≥ 0`,
`γ_U > 0`, which depend on `L`, `G`, `rM` and `β` only, such that for every rate `δ_I ≤ δ` (the
Core's `δ_I = 2^{-24}min{δ_D, θ_U}` is one; a family with a rate is one with every smaller rate),
every `γ ≤ γ_U`, all numbers beyond the thresholds, every step as in the Core and every
`S ⊆ 𝖻^*(𝒪)` there is a family with `IsSecondEntryWalks` with the constants `(C_I γ, 0, δ_I)` and
the local domains `𝔔_{ΓX}`. -/
theorem exists_isSecondEntryWalks :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, 0 < β → β < 1 →
      ∃ (c a CI γU ϱ : ℝ) (mw₀ Rw : ℕ), 0 < c ∧ 0 < a ∧ 0 ≤ CI ∧ 0 < γU ∧
      ∀ δI, 0 < δI → δI ≤ δ → ∀ γ, 0 < γ → γ ≤ γU →
      ∀ d : WalkNumbers, d.IsSmall c a → ∀ mw, mw₀ ≤ mw → ∀ S n, IsWalkStep L mw ϱ Rw S n →
      ∀ hmw hC hM hR (hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR
        Set.univ), ∀ Sb ⊆ bStarO S n, ∃ F : DataFamily hD (200 * S.L) N,
        IsSecondEntryWalks hG Sb (d.qGamX G hM hR n γ β) d.aw rM (CI * γ) δI F := by
  sorry

/-- **`lem:unit-inverse-walks`(iv), `lem:unit-second-entry`(iii), `thm:unit-lattice`(v)**: for all
constants `C_U ≥ 0`, `δ_U > 0` of a family of `Γ_S(𝐔, 0)` there is a number `γ₀ ≥ 1`
(`eq:unit-inverse-constants`) such that for every `γ_r ≥ γ₀` there are a constant `2C^U_{inv}` and
a rate `δ ≤ δ_U/4`, and for every `β` thresholds of the numbers, and for every `C_I` a number `γ_U`
and thresholds of the step, such that for every `δ_I ≤ δ`, every `γ ≤ γ_U`, all numbers beyond the
thresholds, every step as in the Core and every `S ⊆ 𝖻^*(𝒪)`, from a family with
`IsUnitFormWalks` (constants `(C_U, 0, δ_U)`) and a family with `IsSecondEntryWalks` (constants
`(C_I γ, 0, δ_I)`) there is a family with `IsResolventWalks` on `[0, γ_r]` with the constants
`(2C^U_{inv}, 0, δ_I)`.  The number `γ_U` is uniform in `δ_I ≤ δ` because the conclusion does not
depend on the input families: the Core's own family at its rate `δ_I` serves every smaller rate,
whereas the Core's proof run with the given second family would need `γ ≤ γ_U(δ_I)`. -/
theorem exists_isResolventWalks :
    ∀ CU δU : ℝ, 0 ≤ CU → 0 < δU → ∃ γ₀ : ℝ, 1 ≤ γ₀ ∧ ∀ γr, γ₀ ≤ γr →
      ∃ Cinv δ : ℝ, 0 ≤ Cinv ∧ 0 < δ ∧ δ ≤ δU / 4 ∧
      ∀ β : ℝ, 0 < β → β < 1 → ∃ (c a : ℝ) (mw₀ : ℕ), 0 < c ∧ 0 < a ∧
      ∀ CI, 0 ≤ CI → ∃ (γU ϱ : ℝ) (Rw : ℕ), 0 < γU ∧
      ∀ δI, 0 < δI → δI ≤ δ → ∀ γ, 0 < γ → γ ≤ γU →
      ∀ d : WalkNumbers, d.IsSmall c a → ∀ mw, mw₀ ≤ mw → ∀ S n, IsWalkStep L mw ϱ Rw S n →
      ∀ hmw hC hM hR (hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR
        Set.univ), ∀ Sb ⊆ bStarO S n, ∀ F₀ F₁ : DataFamily hD (200 * S.L) N,
        IsUnitFormWalks hG Sb (50 * S.L) (d.qGam G hM hR) d.aw rM CU δU F₀ →
        IsSecondEntryWalks hG Sb (d.qGamX G hM hR n γ β) d.aw rM (CI * γ) δI F₁ →
        ∃ F : DataParamFamily hD (200 * S.L) N,
          IsResolventWalks hG Sb (d.qGamX G hM hR n γ β) d.aw rM γr Cinv δI F := by
  sorry

/-- **`lem:square-root-walks`**: for all constants `C_U ≥ 0`, `δ_U > 0` of a family of
`Γ_S(𝐔, 0)` there is a number `γ₀ ≥ 1` such that for every `γ_r ≥ γ₀`, every `2C^U_{inv} ≥ 0`,
every rate `δ_I ≤ δ_U/4` and every `β` there are thresholds of the numbers, and for every `C_I` a
constant `C_{1/2}`, a number `γ_U` and thresholds of the step, such that for every `γ ≤ γ_U`, all
numbers beyond the thresholds, every step as in the Core and every `S ⊆ 𝖻^*(𝒪)`, from families
with `IsUnitFormWalks`, `IsSecondEntryWalks` and `IsResolventWalks` there is a family with
`IsInvSqrtWalks` with the constants `(C_{1/2}, 0, δ_I/8)`. -/
theorem exists_isInvSqrtWalks :
    ∀ CU δU : ℝ, 0 ≤ CU → 0 < δU → ∃ γ₀ : ℝ, 1 ≤ γ₀ ∧
      ∀ γr, γ₀ ≤ γr → ∀ Cinv, 0 ≤ Cinv → ∀ δI, 0 < δI → δI ≤ δU / 4 →
      ∀ β : ℝ, 0 < β → β < 1 → ∃ (c a : ℝ) (mw₀ : ℕ), 0 < c ∧ 0 < a ∧
      ∀ CI, 0 ≤ CI → ∃ (Csqrt γU ϱ : ℝ) (Rw : ℕ), 0 ≤ Csqrt ∧ 0 < γU ∧
      ∀ γ, 0 < γ → γ ≤ γU →
      ∀ d : WalkNumbers, d.IsSmall c a → ∀ mw, mw₀ ≤ mw → ∀ S n, IsWalkStep L mw ϱ Rw S n →
      ∀ hmw hC hM hR (hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR
        Set.univ), ∀ Sb ⊆ bStarO S n, ∀ (F₀ F₁ : DataFamily hD (200 * S.L) N)
        (F₂ : DataParamFamily hD (200 * S.L) N),
        IsUnitFormWalks hG Sb (50 * S.L) (d.qGam G hM hR) d.aw rM CU δU F₀ →
        IsSecondEntryWalks hG Sb (d.qGamX G hM hR n γ β) d.aw rM (CI * γ) δI F₁ →
        IsResolventWalks hG Sb (d.qGamX G hM hR n γ β) d.aw rM γr Cinv δI F₂ →
        ∃ F : DataFamily hD (200 * S.L) N,
          IsInvSqrtWalks hG Sb (d.qGamX G hM hR n γ β) d.aw rM Csqrt (δI / 8) F := by
  sorry

/-- **`lem:logarithm-walks`**: as `exists_isInvSqrtWalks`, for a family with `IsLogWalks` with the
constants `(C_{log}, 0, δ_I/8)`. -/
theorem exists_isLogWalks :
    ∀ CU δU : ℝ, 0 ≤ CU → 0 < δU → ∃ γ₀ : ℝ, 1 ≤ γ₀ ∧
      ∀ γr, γ₀ ≤ γr → ∀ Cinv, 0 ≤ Cinv → ∀ δI, 0 < δI → δI ≤ δU / 4 →
      ∀ β : ℝ, 0 < β → β < 1 → ∃ (c a : ℝ) (mw₀ : ℕ), 0 < c ∧ 0 < a ∧
      ∀ CI, 0 ≤ CI → ∃ (Clog γU ϱ : ℝ) (Rw : ℕ), 0 ≤ Clog ∧ 0 < γU ∧
      ∀ γ, 0 < γ → γ ≤ γU →
      ∀ d : WalkNumbers, d.IsSmall c a → ∀ mw, mw₀ ≤ mw → ∀ S n, IsWalkStep L mw ϱ Rw S n →
      ∀ hmw hC hM hR (hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR
        Set.univ), ∀ Sb ⊆ bStarO S n, ∀ (F₀ F₁ : DataFamily hD (200 * S.L) N)
        (F₂ : DataParamFamily hD (200 * S.L) N),
        IsUnitFormWalks hG Sb (50 * S.L) (d.qGam G hM hR) d.aw rM CU δU F₀ →
        IsSecondEntryWalks hG Sb (d.qGamX G hM hR n γ β) d.aw rM (CI * γ) δI F₁ →
        IsResolventWalks hG Sb (d.qGamX G hM hR n γ β) d.aw rM γr Cinv δI F₂ →
        ∃ F : DataFamily hD (200 * S.L) N,
          IsLogWalks hG Sb (d.qGamX G hM hR n γ β) d.aw rM γr Clog (δI / 8) F := by
  sorry

/-- **The bound `‖Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)‖₂ ≤ ½` of `lem:unit-second-entry`(ii)** (Core, the Schur
test, l. 10810), in the norm `‖μ‖₂` of the data (`dataNorm₂`, formed with upstream's normalised
`hs2`; the bound does not depend on the scale of the norm), on the data with values in `𝔤^c`, on
which the Core bounds the operator: for every `β` there are thresholds of the numbers, a number
`γ_U` and thresholds of the step such that for every `γ ≤ γ_U`, all numbers beyond the thresholds,
every step as in the Core, every `S ⊆ 𝖻^*(𝒪)`, every quadruple on `T^{(0)}` admissible for
`𝔔_{ΓX}` whose configuration is as in `thm:walks` and every coordinate setting of the step
there, `‖(Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)) μ‖₂ ≤ ½ ‖μ‖₂` for the data `μ` with values in `𝔤^c`. -/
theorem exists_dataNorm₂_gammaS_sub_le :
    ∀ β : ℝ, 0 < β → β < 1 → ∃ (c a γU ϱ : ℝ) (mw₀ Rw : ℕ), 0 < c ∧ 0 < a ∧ 0 < γU ∧
      ∀ γ, 0 < γ → γ ≤ γU →
      ∀ d : WalkNumbers, d.IsSmall c a → ∀ mw, mw₀ ≤ mw → ∀ S n, IsWalkStep L mw ϱ Rw S n →
      ∀ hmw hC hM hR (hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR
        Set.univ), ∀ Sb ⊆ bStarO S n,
        ∀ Φ, IsWalkQuad G hD (200 * S.L) (d.qGamX G hM hR n γ β) d.aw Φ →
        ∀ σ, IsStepCoord S n rM Φ.U σ → ∀ μ ∈ lieCData hG (oldSeq S n),
          dataNorm₂ ((GammaS hG S n Set.univ Φ.U Φ.J σ Sb - GammaS hG S n Set.univ Φ.U 0 σ Sb) μ) ≤
            1 / 2 * dataNorm₂ μ := by
  sorry

/-! ### The walk families of all steps -/

/-- **The walk families of all steps** (Core, `lem:unit-form-walks`(i),
`lem:unit-second-entry`(ii),(iii), `lem:square-root-walks`, `lem:logarithm-walks`,
`thm:unit-lattice`(v)), with the Core's quantifiers:

* `γ_r ≥ 1` (`eq:unit-inverse-constants`) and the constants `C_U`, `δ_U`, `δ_I ≤ δ_U/4` and
  `2C^U_{inv}` depend on `L` and `G` only (and on the radius `rM` of upstream's coordinate
  settings);
* for every `β ∈ (0, 1)` (the exponent of the local domains `𝔔^γ_v`), the thresholds `c`, `a`,
  `m_{w,0}` of the numbers of the local domains and of `thm:walks`, the constants `C_I`, `γ_U`,
  `C_{1/2}`, `C_{log}` and the lower bounds `ϱ` of `M` and `R_w` of the separation of the walks
  depend on `L`, `G` and `β` only;
* for every exponent `m_w ≥ m_{w,0}` of the block size `M_w = L^{m_w}` of the walks, all
  numbers `d` below the thresholds and every `γ ∈ (0, γ_U]` there are walk families `W` of all
  steps such that the families of every step as in the Core (`IsWalkStep`) have the properties of
  `StepWalks.IsStepWalks`, with `R_X = 50L`, `R_W = 200L` and the local domains `𝔔_Γ` and
  `𝔔_{ΓX}` of the numbers `d` (`WalkNumbers.qGam`, `WalkNumbers.qGamX`).

The thresholds are exposed, so that users can impose their own conditions on the same numbers.
The threshold `c` is at most `1/48`, so that the numbers below it satisfy `c_cube ≤ 1/48` of
`def:unit-walks` (`c'_Γ ≤ c_Γ ≤ c_E ≤ c_cube ≤ c₆ ≤ 1/48`, Core l. 1963, 20581, 20631; upstream's
`ccube ≤ 1/48` in `UnitWalksStatement`).
The walk families of a step depend on `m_w`, `d` and `γ` (the constants of the family of
`lem:unit-second-entry`(ii) are `(C_I γ, 0, δ_I)`); they are chosen at every step and have the
properties at the steps as in the Core.  Proved from the branches `exists_isUnitFormWalks`,
`exists_isSecondEntryWalks`, `exists_isResolventWalks`, `exists_isInvSqrtWalks` and
`exists_isLogWalks`. -/
theorem exists_isStepWalks :
    ∃ (γr CU δU δI Cinv : ℝ), 1 ≤ γr ∧ 0 ≤ CU ∧ 0 < δU ∧ 0 < δI ∧ δI ≤ δU / 4 ∧ 0 ≤ Cinv ∧
    ∀ β : ℝ, 0 < β → β < 1 →
    ∃ (c a CI γU Csqrt Clog ϱ : ℝ) (mw₀ Rw : ℕ), 0 < c ∧ c ≤ 1 / 48 ∧ 0 < a ∧ 0 ≤ CI ∧
      0 < γU ∧ 0 ≤ Csqrt ∧ 0 ≤ Clog ∧
    ∀ mw, mw₀ ≤ mw → ∀ d : WalkNumbers, d.IsSmall c a → ∀ γ : ℝ, 0 < γ → γ ≤ γU →
    ∃ W : ∀ (S : SeqDom) (n : ℕ) hmw hC hM hR
        (hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR Set.univ),
        StepWalks hD (200 * S.L) N (Fin 4 × Site (nn (hS S) S.mT S.k n)),
      ∀ S n, IsWalkStep L mw ϱ Rw S n → ∀ hmw hC hM hR hD,
        (W S n hmw hC hM hR hD).IsStepWalks hG (50 * S.L) (d.qGam G hM hR)
          (d.qGamX G hM hR n γ β) d.aw rM γr γ
          { CU := CU, δU := δU, CI := CI, δI := δI, Cinv := Cinv, Csqrt := Csqrt,
            Clog := Clog } := by
  -- The constants which depend on `L` and `G` only.
  obtain ⟨c₁, a₁, CU, δU, ϱ₁, mw₁, Rw₁, hc₁, ha₁, hCU, hδU, H₁⟩ :=
    exists_isUnitFormWalks hG hL hrM (N := N)
  obtain ⟨δ₂, hδ₂, H₂⟩ := exists_isSecondEntryWalks hG hL hrM (N := N)
  obtain ⟨γ₃, hγ₃, H₃⟩ := exists_isResolventWalks hG hL hrM CU δU hCU hδU
  obtain ⟨γ₄, -, H₄⟩ := exists_isInvSqrtWalks hG hL hrM CU δU hCU hδU
  obtain ⟨γ₅, -, H₅⟩ := exists_isLogWalks hG hL hrM CU δU hCU hδU
  obtain ⟨γr, hγr₃, hγr₄, hγr₅⟩ : ∃ γr : ℝ, γ₃ ≤ γr ∧ γ₄ ≤ γr ∧ γ₅ ≤ γr :=
    ⟨max γ₃ (max γ₄ γ₅), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨Cinv, δ₃, hCinv, hδ₃, hδ₃U, H₃⟩ := H₃ γr hγr₃
  obtain ⟨δI, hδI, hδI₂, hδI₃⟩ : ∃ δI : ℝ, 0 < δI ∧ δI ≤ δ₂ ∧ δI ≤ δ₃ :=
    ⟨min δ₂ δ₃, lt_min hδ₂ hδ₃, min_le_left _ _, min_le_right _ _⟩
  have hδIU : δI ≤ δU / 4 := hδI₃.trans hδ₃U
  refine ⟨γr, CU, δU, δI, Cinv, hγ₃.trans hγr₃, hCU, hδU, hδI, hδIU, hCinv, fun β hβ hβ₁ ↦ ?_⟩
  -- The thresholds and the constants which depend on `L`, `G` and `β` only.
  obtain ⟨c₂, a₂, CI, γ₂, ϱ₂, mw₂, Rw₂, hc₂, ha₂, hCI, hγ₂, H₂⟩ := H₂ β hβ hβ₁
  obtain ⟨c₃, a₃, mw₃, hc₃, ha₃, H₃⟩ := H₃ β hβ hβ₁
  obtain ⟨γ₃', ϱ₃, Rw₃, hγ₃', H₃⟩ := H₃ CI hCI
  obtain ⟨c₄, a₄, mw₄, hc₄, ha₄, H₄⟩ := H₄ γr hγr₄ Cinv hCinv δI hδI hδIU β hβ hβ₁
  obtain ⟨Csqrt, γ₄', ϱ₄, Rw₄, hCsqrt, hγ₄', H₄⟩ := H₄ CI hCI
  obtain ⟨c₅, a₅, mw₅, hc₅, ha₅, H₅⟩ := H₅ γr hγr₅ Cinv hCinv δI hδI hδIU β hβ hβ₁
  obtain ⟨Clog, γ₅', ϱ₅, Rw₅, hClog, hγ₅', H₅⟩ := H₅ CI hCI
  obtain ⟨c, hc, hc₁, hc₂, hc₃, hc₄, hc₅⟩ :=
    exists_gt_le₅ hc₁ hc₂ hc₃ hc₄ (lt_min hc₅ (by norm_num : (0 : ℝ) < 1 / 48))
  have hc48 : c ≤ 1 / 48 := hc₅.trans (min_le_right _ _)
  replace hc₅ : c ≤ c₅ := hc₅.trans (min_le_left _ _)
  obtain ⟨a, ha, ha₁, ha₂, ha₃, ha₄, ha₅⟩ := exists_gt_le₅ ha₁ ha₂ ha₃ ha₄ ha₅
  obtain ⟨mw₀, hmw₁, hmw₂, hmw₃, hmw₄, hmw₅⟩ := exists_ge₅ mw₁ mw₂ mw₃ mw₄ mw₅
  obtain ⟨γU, hγU, hγU₂, hγU₃, hγU₄, hγU₅, -⟩ := exists_gt_le₅ hγ₂ hγ₃' hγ₄' hγ₅' hγ₅'
  obtain ⟨ϱ, hϱ₁, hϱ₂, hϱ₃, hϱ₄, hϱ₅⟩ := exists_ge₅ ϱ₁ ϱ₂ ϱ₃ ϱ₄ ϱ₅
  obtain ⟨Rw, hRw₁, hRw₂, hRw₃, hRw₄, hRw₅⟩ := exists_ge₅ Rw₁ Rw₂ Rw₃ Rw₄ Rw₅
  refine ⟨c, a, CI, γU, Csqrt, Clog, ϱ, mw₀, Rw, hc, hc48, ha, hCI, hγU, hCsqrt, hClog,
    fun mw hmw d hd γ hγ hγU' ↦ ?_⟩
  have hd' : ∀ {c' a' : ℝ}, c ≤ c' → a ≤ a' → d.IsSmall c' a' := fun hc' ha' ↦
    { hd with ccube_le := hd.ccube_le.trans hc', aw_le := hd.aw_le.trans ha' }
  -- The families of a step, chosen lemma by lemma.
  have key : ∀ (S : SeqDom) (n : ℕ) hmw hC hM hR
      (hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR Set.univ),
      ∃ W : StepWalks hD (200 * S.L) N (Fin 4 × Site (nn (hS S) S.mT S.k n)),
        IsWalkStep L mw ϱ Rw S n → W.IsStepWalks hG (50 * S.L) (d.qGam G hM hR)
          (d.qGamX G hM hR n γ β) d.aw rM γr γ
          { CU := CU, δU := δU, CI := CI, δI := δI, Cinv := Cinv, Csqrt := Csqrt,
            Clog := Clog } := by
    intro S n hmw' hC hM hR hD
    refine exists_imp_of_imp_exists fun hs ↦ ?_
    choose F₀ hF₀ using fun Sb ↦ exists_imp_of_imp_exists
      (H₁ d (hd' hc₁ ha₁) mw (hmw₁.trans hmw) S n (hs.mono hϱ₁ hRw₁) hmw' hC hM hR hD Sb)
    choose F₁ hF₁ using fun Sb ↦ exists_imp_of_imp_exists
      (H₂ δI hδI hδI₂ γ hγ (hγU'.trans hγU₂) d (hd' hc₂ ha₂) mw (hmw₂.trans hmw) S n
        (hs.mono hϱ₂ hRw₂) hmw' hC hM hR hD Sb)
    choose F₂ hF₂ using fun Sb ↦ exists_imp_of_imp_exists fun hSb : Sb ⊆ bStarO S n ↦
      H₃ δI hδI hδI₃ γ hγ (hγU'.trans hγU₃) d (hd' hc₃ ha₃) mw (hmw₃.trans hmw) S n
        (hs.mono hϱ₃ hRw₃) hmw' hC hM hR hD Sb hSb (F₀ Sb) (F₁ Sb) (hF₀ Sb hSb) (hF₁ Sb hSb)
    choose F₃ hF₃ using fun Sb ↦ exists_imp_of_imp_exists fun hSb : Sb ⊆ bStarO S n ↦
      H₄ γ hγ (hγU'.trans hγU₄) d (hd' hc₄ ha₄) mw (hmw₄.trans hmw) S n (hs.mono hϱ₄ hRw₄) hmw'
        hC hM hR hD Sb hSb (F₀ Sb) (F₁ Sb) (F₂ Sb) (hF₀ Sb hSb) (hF₁ Sb hSb) (hF₂ Sb hSb)
    choose F₄ hF₄ using fun Sb ↦ exists_imp_of_imp_exists fun hSb : Sb ⊆ bStarO S n ↦
      H₅ γ hγ (hγU'.trans hγU₅) d (hd' hc₅ ha₅) mw (hmw₅.trans hmw) S n (hs.mono hϱ₅ hRw₅) hmw'
        hC hM hR hD Sb hSb (F₀ Sb) (F₁ Sb) (F₂ Sb) (hF₀ Sb hSb) (hF₁ Sb hSb) (hF₂ Sb hSb)
    exact ⟨⟨F₀, F₁, F₂, F₃, F₄⟩, hF₀, hF₁, hF₂, hF₃, hF₄⟩
  choose W hW using key
  exact ⟨W, fun S n hs hmw hC hM hR hD ↦ hW S n hmw hC hM hR hD hs⟩

end CoreLean.WilsonLoop
