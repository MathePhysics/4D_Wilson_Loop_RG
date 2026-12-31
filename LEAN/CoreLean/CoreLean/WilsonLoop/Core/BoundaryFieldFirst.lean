module

public import CoreLean.WilsonLoop.Core.AdmissibleParams
public import CoreLean.WilsonLoop.Core.BoundaryFieldDecay
public import CoreLean.WilsonLoop.Core.ChainFieldsNonempty
public import CoreLean.WilsonLoop.Core.ChainFirstRowsNear

/-!
# The first field of the chain near the boundary of its domain — `lem:boundary-field-first`

Under the hypotheses of `prop:first-configuration` on the boxes the field `𝐇₃` of `eq:chain-fields`
is defined, and near the boundary of the domain `Y₃` it is at most
`C₃₆ e^{112κ₁ - δ₅M} M⁶ε 4^{-(n-m)}` in the norms of `eq:unit-norms`, with a number `C₃₆` which is
chosen before the block size `M`, the label and the fields (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:boundary-field-first`).  So it satisfies the
condition `eq:boundary-field-condition`, which `prop:membership-moves` asks of each of the three
fields of the chain, if the block size is large (`eq:boundary-room`).

## Main definitions

* `CoreLean.WilsonLoop.LocalisedSetting.IsBoundarySmall`: `eq:boundary-field-condition`, for a field
  and its domain.
* `CoreLean.WilsonLoop.LocalisedSetting.DecaysNearBoundary`: a field is at most `B 4^{-(n-m)}` near
  the boundary of its domain, the form of the three bounds of the fields.
* `CoreLean.WilsonLoop.Label.AreSmallOld.IsArgumentOver`: an argument over a regular gauge field.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.DecaysNearBoundary.isBoundarySmall`: the bound
  `B 4^{-(n-m)}` with `B ≤ b ρ_{0,n}` gives the condition, for radii as in
  `lem:factor-field`(i); `isBoundarySmall_of_isAdmissible` is the case of the admissible radii.
* `CoreLean.WilsonLoop.StepNumbers.IsAdmissible.isBoundarySmall`: the condition from a condition on
  the block size as in `eq:boundary-room`, for the admissible radii.
* `CoreLean.WilsonLoop.MinimiserConstants.IsFreeDataConstants.exists_firstField_boundary`:
  **`lem:boundary-field-first`**.
* `CoreLean.WilsonLoop.Label.AreSmallOld.firstField_boundary_hypotheses_one`: its hypotheses hold at
  the trivial pair.

## References

* Core `lem:boundary-field-first`, `prop:membership-moves`, `prop:first-configuration`,
  `lem:argument-admissible`, `lem:factor-field`(i), `def:block-size`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks Lattices SequenceIndex Transports WalkLocal

variable {N : ℕ}

/-! ### The condition on the fields near the boundaries of their domains -/

section Condition

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  (𝔖 : LocalisedSetting he R he' R')

/-- **The condition `eq:boundary-field-condition`** (Core, `prop:membership-moves`), for the field
`H` with the domain `Y` (`Y₃`, `Y₂` or `Y₁` of `def:chain-pair`): at every site `y` within the
distance `d` of `Y` and of its complement, in the layer `m(y)` of the sequence `𝔖.D`,

  `N(H; y) + [H]_β(y) ≤ b 2^{-(n-m(y))} ρ_{0,m(y)}`,

formed with the gauge field `U`.  In the Core `d = 7M_c a_n` and `b = c_∂ν₁`, and the condition is
asked of `𝐇₃` and of the fields `𝐇'₂ = Ad_{k₃}⁻¹𝐇₂` and `𝐇'₁ = Ad_{k₂}⁻¹𝐇₁` of the frames.  The Core
says "at the sites `y` within the distance `7M_c a_n` of the complement of its domain"; the sites
meant, those of the set `S_∂` before `eq:boundary-norm`, are near the domain too. -/
def LocalisedSetting.IsBoundarySmall (β : ℝ) (U : Config N S.size) (H : Form1 N S.size)
    (Y : Finset (Site S.size)) (d n : ℕ) (b : ℝ) (ρ₀ : ℕ → ℝ) : Prop :=
  ∀ y ∈ siteNbhd Y d, y ∈ siteNbhd Yᶜ d →
    unitNorm U H (𝔖.D.spacingAt y) y + 𝔖.unitHolder β U H y ≤
      b * (1 / 2) ^ (n - 𝔖.D.toDomSeq.sc y) * ρ₀ (𝔖.D.toDomSeq.sc y)

/-- **The field `H` decays near the boundary of its domain `Y` with the number `B`** (Core,
`eq:boundary-field-first`, `eq:boundary-field-second`, `eq:boundary-field-third`): at every site `y`
within the distance `d` of `Y` and of its complement, in the layer `m(y)` of the sequence `𝔖.D`,

  `N(H; y) + [H]_β(y) ≤ B 4^{-(n-m(y))}`,

formed with the gauge field `U`.  In the Core `d = 7M_c a_n`.  With `B ≤ b ρ_{0,n}` it gives
`eq:boundary-field-condition` (`LocalisedSetting.DecaysNearBoundary.isBoundarySmall`). -/
def LocalisedSetting.DecaysNearBoundary (β : ℝ) (U : Config N S.size) (H : Form1 N S.size)
    (Y : Finset (Site S.size)) (d n : ℕ) (B : ℝ) : Prop :=
  ∀ y ∈ siteNbhd Y d, y ∈ siteNbhd Yᶜ d →
    unitNorm U H (𝔖.D.spacingAt y) y + 𝔖.unitHolder β U H y ≤
      B * (1 / 4) ^ (n - 𝔖.D.toDomSeq.sc y)

variable {𝔖} {β b B : ℝ} {U : Config N S.size} {H : Form1 N S.size} {Y : Finset (Site S.size)}
  {d n : ℕ} {ρ₀ : ℕ → ℝ}

/-- `4^{-k}ρ_{0,n} ≤ 2^{-k}ρ_{0,m}`, `k = n - m`, for radii as in `lem:factor-field`(i) (Core, the
proof of `lem:boundary-field-first`). -/
theorem quarter_pow_mul_radius_le (hρ : ∀ i < n, ρ₀ n ≤ 2 * √((n : ℝ) - i) * ρ₀ i)
    (hρ₀ : ∀ i ≤ n, 0 ≤ ρ₀ i) {m : ℕ} (hm : m ≤ n) :
    (1 / 4) ^ (n - m) * ρ₀ n ≤ (1 / 2) ^ (n - m) * ρ₀ m := by
  rcases hm.eq_or_lt with rfl | hm'
  · simp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hm'
  have h₁ := hρ m hm'
  rw [show m + k + 1 - m = k + 1 by omega]
  rw [show ((m + k + 1 : ℕ) : ℝ) - m = (k + 1 : ℕ) by push_cast; ring] at h₁
  have h₂ : √((k + 1 : ℕ) : ℝ) ≤ 2 ^ k := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have : k + 1 ≤ 4 ^ k := Nat.lt_pow_self (by norm_num)
    rw [← pow_mul, mul_comm k 2, pow_mul]
    exact_mod_cast this
  have h₃ := hρ₀ m hm
  calc (1 / 4 : ℝ) ^ (k + 1) * ρ₀ (m + k + 1)
      ≤ (1 / 4) ^ (k + 1) * (2 * 2 ^ k * ρ₀ m) := by
        gcongr
        exact h₁.trans (by gcongr)
    _ = (1 / 2) ^ (k + 1) * ρ₀ m := by
        rw [show (1 / 4 : ℝ) = 1 / 2 * (1 / 2) by norm_num, mul_pow]
        have : (1 / 2 : ℝ) ^ (k + 1) * (2 * 2 ^ k) = 1 := by
          rw [← pow_succ', ← mul_pow]; norm_num
        linear_combination (1 / 2 : ℝ) ^ (k + 1) * ρ₀ m * this

/-- **A bound with the factor `4^{-(n-m)}` gives the condition** (Core, the proofs of the last
statements of `lem:boundary-field-first`, `lem:boundary-field-second` and
`lem:boundary-field-third`), for radii as in `lem:factor-field`(i): if near the boundary of `Y` the
field is at most `B 4^{-(n-m(y))}`, with `B ≤ b ρ_{0,n}`. -/
theorem LocalisedSetting.DecaysNearBoundary.isBoundarySmall
    (h : 𝔖.DecaysNearBoundary β U H Y d n B) (hΩ : 𝔖.D.Ω (n + 1) = ∅)
    (hρ : ∀ i < n, ρ₀ n ≤ 2 * √((n : ℝ) - i) * ρ₀ i) (hρ₀ : ∀ i ≤ n, 0 ≤ ρ₀ i) (hb : 0 ≤ b)
    (hB : B ≤ b * ρ₀ n) :
    𝔖.IsBoundarySmall β U H Y d n b ρ₀ := fun y hy hy' ↦ by
  have hm : 𝔖.D.toDomSeq.sc y ≤ n := 𝔖.D.sc_le_of_notMem (by simp [hΩ])
  calc _ ≤ B * (1 / 4) ^ (n - 𝔖.D.toDomSeq.sc y) := h y hy hy'
    _ ≤ b * ρ₀ n * (1 / 4) ^ (n - 𝔖.D.toDomSeq.sc y) := by gcongr
    _ = b * ((1 / 4) ^ (n - 𝔖.D.toDomSeq.sc y) * ρ₀ n) := by ring
    _ ≤ b * ((1 / 2) ^ (n - 𝔖.D.toDomSeq.sc y) * ρ₀ (𝔖.D.toDomSeq.sc y)) :=
        mul_le_mul_of_nonneg_left (quarter_pow_mul_radius_le hρ hρ₀ hm) hb
    _ = _ := by ring

end Condition

/-! ### The admissible radii -/

namespace StepNumbers.IsAdmissible

variable {s : StepNumbers} {D : ThresholdData} {C : CubeSystem} {c q : ℝ} {n : ℕ}

/-- The admissible radii are nonnegative. -/
theorem radius_nonneg (h : s.IsAdmissible D C) (hγ : D.γ < 1) (hc : 0 ≤ c) {i : ℕ} (hi : i ≤ C.k) :
    0 ≤ c * s.ĝ i * logInv (s.ĝ i) ^ q := by
  have h₀ := h.ĝ_pos i hi
  have h₁ : 0 ≤ logInv (s.ĝ i) := by
    rw [logInv_eq]
    linarith [Real.log_nonpos h₀.le ((h.ĝ_le i hi).trans hγ.le)]
  positivity

/-- **The admissible radii grow slowly** (Core, `lem:factor-field`(i)), in the form which
`LocalisedSetting.DecaysNearBoundary.isBoundarySmall` asks: `ρ_{0,n} ≤ 2(n - i)^{1/2}ρ_{0,i}` for
`ρ_{0,i} = c ĝ_i(log ĝ_i^{-2})^q`, as `1 + β₀ ≤ √2`. -/
theorem radius_le_two_mul (h : s.IsAdmissible D C) (hγ : D.γ < 1) (hc : 0 ≤ c) (hq : 0 ≤ q)
    (hn : n ≤ C.k) (i : ℕ) (hi : i < n) :
    c * s.ĝ n * logInv (s.ĝ n) ^ q ≤
      2 * √((n : ℝ) - i) * (c * s.ĝ i * logInv (s.ĝ i) ^ q) := by
  have hβ : 1 + D.β₀ ≤ 2 := by
    have h₁ : √(2 : ℝ) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith [D.β₀_le]
  have h₂ : 0 ≤ c * s.ĝ i * logInv (s.ĝ i) ^ q := h.radius_nonneg hγ hc (by omega)
  refine (h.radius_le hγ hc hq hi hn).trans ?_
  gcongr

/-- **The boundary condition from the decay, for the admissible radii** (Core, the proofs of the
last statements of `lem:boundary-field-first`, `lem:boundary-field-second` and
`lem:boundary-field-third`): if near the boundary of its domain a field is at most `B 4^{-(n-m)}`,
with `B ≤ b ρ_{0,n}` and `ρ_{0,i} = c ĝ_i(log ĝ_i^{-2})^q`, then it satisfies
`eq:boundary-field-condition`.  The condition `γ < 1` on the largest coupling, for which the
logarithms are positive, is not written in the Core, where `γ` is small. -/
theorem
    _root_.CoreLean.WilsonLoop.LocalisedSetting.DecaysNearBoundary.isBoundarySmall_of_isAdmissible
    {N e e' R R' : ℕ} {he : e ≤ C.mT} {he' : e' ≤ C.mT}
    {𝔖 : LocalisedSetting (S := C.toScales) he R he' R'} {β b B : ℝ} {U : Config N C.size}
    {H : Form1 N C.size} {Y : Finset (Site C.size)} {d : ℕ}
    (hH : 𝔖.DecaysNearBoundary β U H Y d n B) (hΩ : 𝔖.D.Ω (n + 1) = ∅)
    (h : s.IsAdmissible D C) (hγ : D.γ < 1) (hc : 0 ≤ c) (hq : 0 ≤ q) (hn : n ≤ C.k) (hb : 0 ≤ b)
    (hB : B ≤ b * (c * s.ĝ n * logInv (s.ĝ n) ^ q)) :
    𝔖.IsBoundarySmall β U H Y d n b fun i ↦ c * s.ĝ i * logInv (s.ĝ i) ^ q :=
  hH.isBoundarySmall hΩ (h.radius_le_two_mul hγ hc hq hn)
    (fun _ hi ↦ h.radius_nonneg hγ hc (hi.trans hn)) hb hB

/-- **The boundary condition from the room of the block size** (Core, the last statement of
`lem:boundary-field-first`): let `ρ_{0,i} = c ĝ_i(log ĝ_i^{-2})^q` be admissible radii,
`ρ_{1,n} ≤ C_ρ ρ_{0,n}`, and let `ε = 2ρ_{0,n} + 2C'₃ρ_{1,n}` be the number of
`prop:membership-moves`.  If near the boundary of its domain a field is at most `K ε 4^{-(n-m)}`
with `2(1 + C'₃C_ρ)K ≤ b`, then it satisfies `eq:boundary-field-condition`.  For `𝐇₃` this is
`eq:boundary-room`, with `K = C₃₆ M⁶ e^{112κ₁ - δ₅M}` and `b = c_∂ν₁`.  The condition `γ < 1` is
that of `LocalisedSetting.DecaysNearBoundary.isBoundarySmall_of_isAdmissible`. -/
theorem isBoundarySmall (h : s.IsAdmissible D C) (hγ : D.γ < 1) (hc : 0 ≤ c) (hq : 0 ≤ q)
    (hn : n ≤ C.k) {N e e' R R' : ℕ} {he : e ≤ C.mT} {he' : e' ≤ C.mT}
    {𝔖 : LocalisedSetting (S := C.toScales) he R he' R'} (hΩ : 𝔖.D.Ω (n + 1) = ∅)
    {β b C₃ Cρ ρ₁ ε κ₀ : ℝ} {U : Config N C.size} {H : Form1 N C.size} {Y : Finset (Site C.size)}
    {d : ℕ} (hC₃ : 0 ≤ C₃) (hCρ : 0 ≤ Cρ) (hρ₁ : ρ₁ ≤ Cρ * (c * s.ĝ n * logInv (s.ĝ n) ^ q))
    (hε : ε = 2 * (c * s.ĝ n * logInv (s.ĝ n) ^ q) + 2 * C₃ * ρ₁) (hκ₀ : 0 ≤ κ₀)
    (hroom : 2 * (1 + C₃ * Cρ) * κ₀ ≤ b)
    (hH : 𝔖.DecaysNearBoundary β U H Y d n (κ₀ * ε)) :
    𝔖.IsBoundarySmall β U H Y d n b fun i ↦ c * s.ĝ i * logInv (s.ĝ i) ^ q := by
  have h₀ : 0 ≤ c * s.ĝ n * logInv (s.ĝ n) ^ q := h.radius_nonneg hγ hc hn
  refine hH.isBoundarySmall_of_isAdmissible hΩ h hγ hc hq hn (le_trans (by positivity) hroom) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hroom h₀)
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ₁ hC₃) hκ₀
  rw [hε]
  linarith

end StepNumbers.IsAdmissible

/-! ### The first field of the chain -/

section FirstField

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {c₉ B₈ : ℝ}

open scoped Label

/-- **An argument over a gauge field, on the domains `Y₃^∼ ⊆ Y`** (Core, the hypotheses of
`lem:boundary-field-first`): the gauge field `U` satisfies `eq:argument-regular` with the constant
`t`, for the new sequence, on the part of `Y` in `W ∪ 𝒵`, where a pair of the label is given (Core,
`def:label`), and the frame `F` has the transformation `1` and the configuration `𝐔 = e^{ia₀A'}U` on
`Y`, where `A'` has values in `𝔤^c` and is `0` where the pair is continued by `U`; and `a(x)‖A'(x)‖` and
`a(x)²‖(∇_U A')(x)‖` are at most `n'` near `Y₃`, in the units of the new sequence. -/
structure Label.AreSmallOld.IsArgumentOver {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳)
    (hL : 28 ≤ C.L) (hG : G.LieInput) (eMc : ℕ) (Y₃ Y : Finset (C.pi n ℓ.ord_le).Idx)
    (U : GField G C.size) (t n' : ℝ) (A : Form1 N C.size) (F : PairFrame N C.size) : Prop where
  /-- The gauge field is regular on `Y ∩ (W ∪ 𝒵)`. -/
  regular : SupportField.restrict ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.support ∪ ℓ.treatedRegion 𝒳)) U ∈
    regularFields (h𝒳.chainNewSeq hL) ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.support ∪ ℓ.treatedRegion 𝒳)) hG t
  /-- The form has values in `𝔤^c`. -/
  mem_lieC : ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y), A b.1 b.2 ∈ G.lieC
  /-- The form is small near `Y₃`, in the units. -/
  norm_le : ∀ x ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₃) (9 * (C.L ^ eMc * C.L ^ n)),
    ∀ μ, (h𝒳.chainNewSeq hL).spacingAt x * ‖A μ x‖ ≤ n'
  /-- The covariant differences of the form are small near `Y₃`, in the units. -/
  norm_gradU_le : ∀ x ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₃) (9 * (C.L ^ eMc * C.L ^ n)),
    ∀ i, (h𝒳.chainNewSeq hL).spacingAt x ^ 2 * ‖gradU (C.spacing 0 : ℂ) U.toConfig A i x‖ ≤ n'
  /-- The transformation of the frame is `1`. -/
  gauge_eq : F.gauge = 1
  /-- The configuration of the frame is `𝐔 = e^{ia₀A'}U`. -/
  config_eq : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y) F.config
    (moveC U.toConfig ((C.spacing 0 : ℂ) • A))

/-- The distance `9M_c a_n`, and two more, is at most the side `M a_n` of the cubes of `π_n`, as
`M ≥ L²M_c`. -/
theorem CubeSystem.nine_mul_add_two_le_pi_side (C : CubeSystem) (hL : 28 ≤ C.L) {eMc : ℕ}
    (heMc : eMc + 2 ≤ C.eM) {n : ℕ} (hn : n ≤ C.k) :
    9 * (C.L ^ eMc * C.L ^ n) + 2 ≤ (C.pi n hn).side := by
  have h₁ := Nat.mul_le_mul_right (C.L ^ n) (C.pow_eMc_le_M hL heMc)
  have h₂ : 0 < C.L ^ eMc * C.L ^ n := Nat.mul_pos (Nat.pow_pos C.L_pos) (Nat.pow_pos C.L_pos)
  rw [C.pi_side hn]
  rw [mul_assoc] at h₁
  omega

/-- A set of sites whose enlargement by one layer of cubes of `π_n` lies in `V` lies in `V` with the
sites within the distance `9M_c a_n`, and one more, as `M ≥ L²M_c`. -/
theorem CubeSystem.siteNbhd_subset_of_enlargeSites_subset (C : CubeSystem) (hL : 28 ≤ C.L)
    {eMc : ℕ} (heMc : eMc + 2 ≤ C.eM) {n : ℕ} {hn : n ≤ C.k} {W V : Finset (Site C.size)}
    (h : (C.pi n hn).enlargeSites 1 W ⊆ V) :
    siteNbhd W (9 * (C.L ^ eMc * C.L ^ n) + 1) ⊆ V := by
  refine (siteNbhd_mono subset_rfl ?_).trans
    (((C.pi n hn).siteNbhd_subset_enlargeSites 1 _).trans h)
  have := C.nine_mul_add_two_le_pi_side hL heMc hn
  omega

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {ϱ : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
  {s₀ κ : ℝ} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
  {Y₃ Y : Finset (C.pi n ℓ.ord_le).Idx} {eW : ℕ} {hw : eW ≤ C.eM}
  {E : ParameterFamilies newWalkSeq[h𝒳, hL, hw].toSeqDom hG C.eM n κ}
  {s₃ : (C.pi n ℓ.ord_le).Idx → ℂ} {F : PairFrame N C.size} {r₀ : ℝ}

omit [NeZero N] [CompactSpace G.carrier] in
/-- A field on the bonds of the layers in a frame with the transformation `1`. -/
theorem gaugeRow_toGauge_inv (hF : F.gauge = 1)
    (𝔟 : LBond newWalkSeq[h𝒳, hL, hw].toSeqDom → Matrix (Fin N) (Fin N) ℂ) :
    ParameterFamilies.gaugeRow (F.toGauge newWalkSeq[h𝒳, hL, hw])⁻¹ 𝔟 = 𝔟 := by
  funext c
  simp [ParameterFamilies.gaugeRow, Ad, PairFrame.toGauge, hF]

omit [NeZero N] in
/-- The configuration of the pair of a frame with the transformation `1`. -/
theorem _root_.CoreLean.WilsonLoop.PairFrame.pairConfig_of_gauge_eq_one {m : ℕ}
    {F : PairFrame N m} (hF : F.gauge = 1) : F.pairConfig = F.config := by
  funext μ x
  simp [PairFrame.pairConfig, Config.gauge, hF]

/-- **The field `𝐇₃` is defined, if its constraint field is small** (Core, the proof of
`lem:boundary-field-first`, "The constraint field"), in a frame with the transformation `1`. -/
theorem isSmallCubeData_firstFieldRows (hF : F.gauge = 1)
    (h : newWalkSeq[h𝒳, hL, hw].IsCubeFieldDefined E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s₃ F (Cubes.shrink 1 Y)) (hr₀ : 0 ≤ r₀)
    (hrow : ∀ c : LBond newWalkSeq[h𝒳, hL, hw].toSeqDom,
      (C.cells c.scale c.2.1).centre (newWalkSeq[h𝒳, hL, hw].lbondSite c) ∈
        (C.pi n ℓ.ord_le).unionSites Y →
      h𝒳.firstFieldRows hL 𝔫 ϱ s₀ z hw F.config c ∈ G.lieC ∧
        c.ac * ‖h𝒳.firstFieldRows hL 𝔫 ϱ s₀ z hw F.config c‖ ≤ r₀)
    {a : ℝ} (ha : 0 ≤ a) (hc₁₂ : a * Real.exp (112 * κ) * r₀ ≤ E.c₁₂) :
    newWalkSeq[h𝒳, hL, hw].IsSmallCubeData E (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s₃ F a
      (h𝒳.firstFieldRows hL 𝔫 ϱ s₀ z hw F.pairConfig) := by
  rw [PairFrame.pairConfig_of_gauge_eq_one hF]
  refine DomainSeq.IsSmallCubeData.of_le ha hr₀ (fun c hc ↦ ?_) (fun c hc ↦ ?_) hc₁₂ <;>
    rw [gaugeRow_toGauge_inv hF]
  exacts [(hrow c (unionSites_fieldCubes_subset h.parameters hc)).1,
    (hrow c (unionSites_fieldCubes_subset h.parameters hc)).2]

/-- **The bound of `𝐇₃` near the boundary of its domain over a gauge field** (Core, the proof of
`lem:boundary-field-first`, "The bound"): `Label.AreSmallOld.unit_firstField_le` for an argument
over a gauge field, with a bound `r₀` of the constraint field in the units on `Y`. -/
theorem IsArgumentOver.unit_firstField_le {U : GField G C.size} {t n' : ℝ} {A : Form1 N C.size}
    (hF : h𝒳.IsArgumentOver hL hG 𝔫.cubeTest.eMc Y₃ Y U t n' A F)
    (hn' : n' ≤ 1) (hY₃ : Cubes.IsUnionOfComponents 𝒳 Y₃)
    (hY₃Y : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₃) ⊆
      (C.pi n ℓ.ord_le).unionSites Y)
    (hβ : E.β ≤ 1) (hθ : 2 ≤ E.θ / 2 * C.M)
    (h : newWalkSeq[h𝒳, hL, hw].IsCubeFieldDefined E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s₃ F (Cubes.shrink 1 Y)) (hr₀ : 0 ≤ r₀)
    (hrow : ∀ c : LBond newWalkSeq[h𝒳, hL, hw].toSeqDom,
      (C.cells c.scale c.2.1).centre (newWalkSeq[h𝒳, hL, hw].lbondSite c) ∈
        (C.pi n ℓ.ord_le).unionSites Y →
      h𝒳.firstFieldRows hL 𝔫 ϱ s₀ z hw F.config c ∈ G.lieC ∧
        c.ac * ‖h𝒳.firstFieldRows hL 𝔫 ϱ s₀ z hw F.config c‖ ≤ r₀)
    (hc₁₂ : Real.exp (112 * κ) * r₀ ≤ E.c₁₂) {e' R' : ℕ} {he' : e' ≤ C.mT}
    (𝔖 : LocalisedSetting (hw.trans C.eM_le_mT) (27 * C.L ^ (C.eM - eW)) he' R')
    (h𝔖 : 𝔖.D = newWalkSeq[h𝒳, hL, hw]) {y : Site C.size}
    (hy : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₃) (7 * (C.L ^ 𝔫.cubeTest.eMc * C.L ^ n)))
    (hy' : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₃)ᶜ
      (7 * (C.L ^ 𝔫.cubeTest.eMc * C.L ^ n))) :
    unitNorm U.toConfig (h𝒳.firstField hL 𝔫 ϱ s₀ z Y s₃ E F) (𝔖.D.spacingAt y) y +
        𝔖.unitHolder E.β U.toConfig (h𝒳.firstField hL 𝔫 ϱ s₀ z Y s₃ E F) y ≤
      (18 + 25000 * C.L ^ 4) * (128 * E.C₁₉ * summationC1 C.L (1 / 2) (E.θ / 2) *
        Real.exp (112 * κ - E.θ / 2 * C.M) *
          (1 / 4) ^ (n - 𝔖.D.toDomSeq.sc y) * r₀) := by
  have hsc : newWalkSeq[h𝒳, hL, hw].toDomSeq.sc y ≤ n :=
    newWalkSeq[h𝒳, hL, hw].sc_le_of_notMem (by simp [chainNewSeq_Ω_succ (h𝒳 := h𝒳) (hL := hL)])
  -- the sites near `y`
  have hnear {x : Site C.size}
      (hx : dinf y x ≤ C.L ^ newWalkSeq[h𝒳, hL, hw].toDomSeq.sc y + 1) :
      x ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₃)
        (9 * (C.L ^ 𝔫.cubeTest.eMc * C.L ^ n)) := by
    obtain ⟨q, hq, hyq⟩ := mem_siteNbhd.1 hy
    refine mem_siteNbhd.2 ⟨q, hq, ?_⟩
    have h₁ := dinf_triangle x y q
    rw [dinf_comm x y] at h₁
    have h₂ := Nat.pow_le_pow_right C.L_pos hsc
    have h₃ : C.L ^ n ≤ C.L ^ 𝔫.cubeTest.eMc * C.L ^ n :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos C.L_pos)
    have h₄ : 0 < C.L ^ n := Nat.pow_pos C.L_pos
    omega
  have hsub := C.siteNbhd_subset_of_enlargeSites_subset hL 𝔫.eMc_add_two_le hY₃Y
  have h1 (H : Form1 N C.size) : AdF1 F.gauge⁻¹ H = H := by
    funext μ x
    simp [AdF1, Ad, hF.gauge_eq]
  have key := h𝒳.unit_firstField_le (𝔫 := 𝔫) (ϱ := ϱ) (s₀ := s₀) (z := z) (y := y) hY₃ hθ h hr₀
    (fun c hc ↦ by
      rw [gaugeRow_toGauge_inv hF.gauge_eq, PairFrame.pairConfig_of_gauge_eq_one hF.gauge_eq]
      exact (hrow c (unionSites_fieldCubes_subset h.parameters hc)).1)
    (fun c hc ↦ by
      rw [gaugeRow_toGauge_inv hF.gauge_eq, PairFrame.pairConfig_of_gauge_eq_one hF.gauge_eq]
      exact (hrow c (unionSites_fieldCubes_subset h.parameters hc)).2)
    hc₁₂ hy hy' 𝔖 h𝔖 U.isGaugeField_toConfig hβ hn' (A' := A)
    (fun _ μ x hx ↦ by
      have hx' := hnear hx
      refine (hF.config_eq (μ, x) (mem_bondsIn.2
        ⟨hsub (siteNbhd_mono subset_rfl (Nat.le_succ _) hx'), hsub ?_⟩)).trans ?_
      · obtain ⟨q, hq, hxq⟩ := mem_siteNbhd.1 hx'
        exact mem_siteNbhd.2 ⟨q, hq, (dinf_triangle _ x q).trans
          ((Nat.add_le_add (dinf_add_unit x μ) hxq).trans_eq (add_comm _ _))⟩
      · simp only [expMul, moveC, Pi.smul_apply, smul_smul])
    (fun _ μ x hx ↦ hF.norm_le x (hnear hx) μ) (fun _ i x hx ↦ hF.norm_gradU_le x (hnear hx) i)
  rw [h1] at key
  rw [congrArg (·.spacingAt y) h𝔖, congrArg (·.toDomSeq.sc y) h𝔖]
  exact key

end Label.AreSmallOld

/-- **The first field of the chain near the boundary of its domain** (Core,
`lem:boundary-field-first`): let `c₉`, `B₈` be numbers of `prop:free-data`.  There are `c > 0` and
`C'₃ ≥ 1`, depending on `L` and `G` only, and for the numbers `C₁₉` and `δ₅ = θ/2` of
`prop:parameter-field` a number `C₃₆`, chosen before the block size, the label and the fields, with
the following property.  Let the domains `Y₃` and `Y` contain every component of `𝒳` which they
meet, `Y₃^∼ ⊆ Y`, and `δ₅M ≥ 2`, let the argument `𝐔 = e^{ia₀A'}U` be one over a gauge field with
the numbers `t ≤ c` and `n' ≤ 1` (`Label.AreSmallOld.IsArgumentOver`), and let the hypotheses
of `prop:first-configuration` on the boxes hold with a number `ε` with `eq:box-general-smallness`
(`Label.IsBoxArgument`).  Let the quadruple of the argument be admissible on the cubes of the field,
which is `lem:argument-admissible`, and `6400 B₈ e^{112κ₁} M^p ε ≤ c₁₂`.  Then

* the field `𝐇₃` of `eq:chain-fields` is defined, with room for a factor `a ≥ 1` in `c₁₂`;
* at the sites `y` within `7M_c a_n` of `Y₃` and of its complement, in the layer `m`,
  `N(𝐇₃; y) + [𝐇₃]_β(y) ≤ C₃₆ e^{112κ₁ - δ₅M} M^p ε 4^{-(n-m)}` (`eq:boundary-field-first`,
  `LocalisedSetting.DecaysNearBoundary`);
* if the parameters are admissible, with radii `ρ_{0,i} = c₀ĝ_i(log ĝ_i^{-2})^q` and
  `ρ_{1,n} ≤ C_ρρ_{0,n}`, and `ε = 2ρ_{0,n} + 2C'₃ρ_{1,n}`, then `eq:boundary-field-condition` holds
  for `𝐇₃` with a number `b`, `c_∂ν₁` in the Core, if
  `2(1 + C'₃C_ρ)C₃₆ M^p e^{112κ₁ - δ₅M} ≤ b` (`eq:boundary-room`).

As in `MinimiserConstants.IsFreeDataConstants.exists_firstFieldRows_le`, `p = 6` as in the Core if
the boxes in `Y` have the given coordinates, and `p = 7` in general.  The field is that of the frame
`(𝐔, K, ψ, p)` with the transformation `1`.  By `Label.AreSmallOld.firstField_congr` it is the same
for every frame of the pair in which it is defined.  The hypotheses hold together at the trivial
pair, for small `ε > 0` (`Label.AreSmallOld.firstField_boundary_hypotheses_one`).

That `t ≤ c`, with `c` depending on `L` and `G` only, is a hypothesis which the Core does not write
in the lemma: it is that of `prop:relative-average-order`(vi), which bounds the averages of
`𝐔 = e^{ia₀A'}U`, and in the Core it comes from the bound of `t` in `eq:argument-admissible`.
That `γ < 1` in the last statement is as in
`LocalisedSetting.DecaysNearBoundary.isBoundarySmall_of_isAdmissible`.

That `p` may be `7` costs nothing: `ε` is chosen after the block size, and in `eq:boundary-room` the
factor `e^{112κ₁ - δ₅M}` beats every fixed power of `M`, so that only the choice of the block size
in `def:block-size` has to allow it. -/
theorem MinimiserConstants.IsFreeDataConstants.exists_firstField_boundary
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) :
    ∃ c > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), ∀ C₁₉ θ : ℝ, 0 ≤ C₁₉ → ∃ C₃₆ ≥ (0 : ℝ),
      ∀ (C : CubeSystem) (𝔫 : StageNumbers C G),
      𝔫.UsesMinimiserConstants K hr hG eMc → eMc ≤ C.eM₂ →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams)
        (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
        (hL : 28 ≤ C.L) (Y₃ Y : Finset (C.pi n ℓ.ord_le).Idx),
      Cubes.IsUnionOfComponents 𝒳 Y₃ → Cubes.IsUnionOfComponents 𝒳 Y →
      (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₃) ⊆
        (C.pi n ℓ.ord_le).unionSites Y →
      ∀ (eW : ℕ) (hw : eW ≤ C.eM) (κ : ℝ)
        (E : ParameterFamilies newWalkSeq[h𝒳, hL, hw].toSeqDom hG C.eM n κ),
      E.C₁₉ = C₁₉ → E.θ = θ → E.β ≤ 1 → 2 ≤ θ / 2 * C.M →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ c → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c →
      ∀ (U : GField G C.size) (t n' : ℝ) (A : Form1 N C.size) (F : PairFrame N C.size),
      h𝒳.IsArgumentOver hL hG eMc Y₃ Y U t n' A F → 0 ≤ t → t ≤ c → n' ≤ 1 →
      ∀ s₃ : (C.pi n ℓ.ord_le).Idx → ℂ, newWalkSeq[h𝒳, hL, hw].IsCubeFieldDefined E
        (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s₃ F (Cubes.shrink 1 Y) →
      ∀ (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (ρ B₆ : ℝ)
        (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G),
      ℓ.IsBoxArgument P 𝒳 𝔫 R hr c₉ B₈ ρ B₆ C₃ ε Y U A z →
      ∀ p : ℕ, 6 ≤ p → (p = 6 → ∀ X ∈ 𝒳, X ⊆ Y → R X = 1) →
      ∀ a : ℝ, 1 ≤ a → a * Real.exp (112 * κ) * (6400 * B₈ * (C.M : ℝ) ^ p * ε) ≤ E.c₁₂ →
      newWalkSeq[h𝒳, hL, hw].IsSmallCubeData E (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s₃ F a
        (h𝒳.firstFieldRows hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z hw F.pairConfig) ∧
      ∀ (e' R' : ℕ) (he' : e' ≤ C.mT)
        (𝔖 : LocalisedSetting (hw.trans C.eM_le_mT) (27 * C.L ^ (C.eM - eW)) he' R'),
      𝔖.D = newWalkSeq[h𝒳, hL, hw] →
      𝔖.DecaysNearBoundary E.β U.toConfig
        (h𝒳.firstField hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z Y s₃ E F)
        ((C.pi n ℓ.ord_le).unionSites Y₃) (7 * (C.L ^ eMc * C.L ^ n)) n
        (C₃₆ * Real.exp (112 * κ - θ / 2 * C.M) * (C.M : ℝ) ^ p * ε) ∧
      ∀ (s : StepNumbers) (D : ThresholdData), s.IsAdmissible D C → D.γ < 1 →
      ∀ c₀ q Cρ ρ₁ b : ℝ, 0 ≤ c₀ → 0 ≤ q → 0 ≤ Cρ →
      ρ₁ ≤ Cρ * (c₀ * s.ĝ n * logInv (s.ĝ n) ^ q) →
      ε = 2 * (c₀ * s.ĝ n * logInv (s.ĝ n) ^ q) + 2 * C₃ * ρ₁ →
      2 * (1 + C₃ * Cρ) * (C₃₆ * (C.M : ℝ) ^ p * Real.exp (112 * κ - θ / 2 * C.M)) ≤ b →
      𝔖.IsBoundarySmall E.β U.toConfig
        (h𝒳.firstField hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z Y s₃ E F)
        ((C.pi n ℓ.ord_le).unionSites Y₃) (7 * (C.L ^ eMc * C.L ^ n)) n b
        fun i ↦ c₀ * s.ĝ i * logInv (s.ĝ i) ^ q := by
  obtain ⟨c, hc₀, C₃, hC₃, H⟩ := hc.exists_firstFieldRows_le
  have hB₈ := hc.one_le
  refine ⟨c, hc₀, C₃, hC₃, fun C₁₉ θ hC₁₉ ↦ ⟨(18 + 25000 * L ^ 4) *
    (128 * C₁₉ * summationC1 L (1 / 2) (θ / 2)) * (6400 * B₈), by
      have := summationC1_nonneg L (1 / 2) (θ / 2)
      positivity, ?_⟩⟩
  intro C 𝔫 h𝔫 hM₂ n ℓ P 𝒳 h𝒳 hL Y₃ Y hY₃ hY hY₃Y eW hw κ E hE₁₉ hEθ hEβ hθM ε hε h16 h5 U t n'
    A F hF ht htc hn' s₃ hdef R ρ B₆ z hbA p hp hpR a ha hc₁₂
  obtain rfl := h𝔫.L_eq
  have heMc : 𝔫.cubeTest.eMc = eMc := by rw [h𝔫.cubeTest_eq]; rfl
  subst hE₁₉ hEθ heMc
  have hr₀ : 0 ≤ 6400 * B₈ * (C.M : ℝ) ^ p * ε := by positivity
  -- the constraint field reads the argument on the part of `Y` in `W ∪ 𝒵`
  have hrow := H C 𝔫 h𝔫 hM₂ n ℓ P 𝒳 h𝒳 hL Y hY ε hε h16 h5 U t ht htc hF.regular A (fun b hb ↦ hF.mem_lieC b (bondsIn_mono inter_subset_left hb))
    F.config (hF.config_eq.mono inter_subset_left) R ρ B₆ z hbA p hp hpR eW hw
  refine ⟨Label.AreSmallOld.isSmallCubeData_firstFieldRows hF.gauge_eq hdef hr₀ hrow
    (zero_le_one.trans ha) hc₁₂, ?_⟩
  intro e' R' he' 𝔖 h𝔖
  have hbound := fun y hy hy' ↦ (hF.unit_firstField_le hn' hY₃ hY₃Y hEβ hθM hdef hr₀ hrow
    ((le_mul_of_one_le_left (by positivity) ha).trans_eq (mul_assoc _ _ _).symm |>.trans hc₁₂)
    𝔖 h𝔖 (y := y) hy hy').trans_eq (by ring :
      _ = (18 + 25000 * (C.L : ℝ) ^ 4) * (128 * E.C₁₉ * summationC1 C.L (1 / 2) (E.θ / 2)) *
        (6400 * B₈) * Real.exp (112 * κ - E.θ / 2 * C.M) * (C.M : ℝ) ^ p * ε *
          (1 / 4) ^ (n - 𝔖.D.toDomSeq.sc y))
  refine ⟨hbound, ?_⟩
  intro s D hs hγ c₀ q Cρ ρ₁ b hc₀' hq hCρ hρ₁ hεs hroom
  refine hs.isBoundarySmall hγ hc₀' hq ℓ.ord_le ?_ (zero_le_one.trans hC₃) hCρ hρ₁ hεs ?_ hroom
    fun y hy hy' ↦ (hbound y hy hy').trans_eq (by ring)
  · rw [h𝔖]
    exact Label.AreSmallOld.chainNewSeq_Ω_succ (h𝒳 := h𝒳) (hL := hL)
  · have := summationC1_nonneg C.L (1 / 2) (E.θ / 2)
    positivity

/-! ### The trivial pair -/

omit [CompactSpace G.carrier] in
/-- The trivial pair is an argument over the gauge field `1`, on all domains and with all constants:
the hypotheses of `lem:boundary-field-first` on the argument can be met. -/
theorem Label.AreSmallOld.isArgumentOver_one {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳)
    (hL : 28 ≤ C.L) (hG : G.LieInput) (eMc : ℕ) (Y₃ Y : Finset (C.pi n ℓ.ord_le).Idx) {t n' : ℝ}
    (ht : 0 ≤ t) (hn' : 0 ≤ n') :
    h𝒳.IsArgumentOver hL hG eMc Y₃ Y 1 t n' 0 (.ofPair 1 0) where
  regular := one_mem_regularFields ht
  mem_lieC _ _ := (G.lieCSubmodule hG).zero_mem
  norm_le x _ μ := by simpa using hn'
  norm_gradU_le x _ i := by
    simpa [gradU, Dfw] using hn'
  gauge_eq := rfl
  config_eq b _ := by
    rw [smul_zero, moveC_zero]
    rfl

omit [NeZero N] in
/-- The boxes at the gauge field `1` satisfy the hypotheses of `prop:first-configuration`, for all
`ε ≥ 0`. -/
theorem Label.isBoxArgument_one {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : ROperationParams)
    (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (hr : G.IsLogRadius r)
    (c₉ B₈ ρ B₆ C₃ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (Y : Finset (C.pi n ℓ.ord_le).Idx) :
    ℓ.IsBoxArgument P 𝒳 𝔫 R hr c₉ B₈ ρ B₆ C₃ ε Y 1 0 fun X ↦ ℓ.boxPairCentreAt P X 𝔫 (R X) c₉ B₈ ρ
      B₆ ε (fieldAverage C.toScales hr n ℓ.ord_le 1) where
  plaq X _ _ p _ := by
    rw [fieldAverage_one]
    exact (congrArg NNReal.toReal (plaqDev_one p)).trans_le hε
  norm_le X _ _ b _ := by simpa using hε
  centre_eq _ _ _ := rfl

/-- **The hypotheses of `lem:boundary-field-first` can be met** (Core `lem:boundary-field-first`):
they hold together at the trivial pair `(1, 0)` with the frame of transformation `1`, over the gauge
field `1`, for all parameters which live on the cubes of `Y⁻` and all small `ε > 0`, if the radii of
the families are positive. -/
theorem Label.AreSmallOld.firstField_boundary_hypotheses_one {C : CubeSystem} {n : ℕ}
    {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (hr : G.IsLogRadius r) (Y₃ Y : Finset (C.pi n ℓ.ord_le).Idx) {eW : ℕ} {hw : eW ≤ C.eM} {κ : ℝ}
    {E : ParameterFamilies newWalkSeq[h𝒳, hL, hw].toSeqDom hG C.eM n κ}
    (hcu : 0 < E.ccube) (hE : 0 < E.cE) (hγ : 0 < E.γ) (hc₁₂ : 0 < E.c₁₂)
    {s₃ : (C.pi n ℓ.ord_le).Idx → ℂ}
    (hs : CubeSystem.IsCubeParameters κ (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y)
      (Cubes.shrink 1 Y) s₃) (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4))
    {c t n' : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (hn' : 0 ≤ n') (c₉ B₈ ρ B₆ C₃ a : ℝ) (p : ℕ) :
    h𝒳.IsArgumentOver hL hG eMc Y₃ Y 1 t n' 0 (.ofPair 1 0) ∧
      newWalkSeq[h𝒳, hL, hw].IsCubeFieldDefined E (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s₃
        (.ofPair 1 0) (Cubes.shrink 1 Y) ∧
      ∃ ε > (0 : ℝ), (C.M : ℝ) ^ 16 * ε ≤ c ∧ (C.M : ℝ) ^ 5 * C.R n * ε ≤ c ∧
        a * Real.exp (112 * κ) * (6400 * B₈ * (C.M : ℝ) ^ p * ε) ≤ E.c₁₂ ∧
        ∃ z, ℓ.IsBoxArgument P 𝒳 𝔫 R hr c₉ B₈ ρ B₆ C₃ ε Y 1 0 z := by
  refine ⟨h𝒳.isArgumentOver_one hL hG eMc Y₃ Y ht hn',
    DomainSeq.isCubeFieldDefined_one _ _ hs hcu hE hγ, ?_⟩
  have key (b : ℝ) {d : ℝ} (hd : 0 < d) : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), b * ε ≤ d := by
    have h : Filter.Tendsto (fun ε : ℝ ↦ b * ε) (nhds 0) (nhds (b * 0)) :=
      (continuous_const_mul b).tendsto 0
    rw [mul_zero] at h
    exact (h.eventually_le_const hd).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, h₁, h₂, h₃, hε⟩ := ((key _ hc).and ((key _ hc).and ((key
    (a * Real.exp (112 * κ) * (6400 * B₈ * (C.M : ℝ) ^ p)) hc₁₂).and self_mem_nhdsWithin))).exists
  exact ⟨ε, hε, h₁, h₂, (mul_assoc _ _ _).symm.trans_le h₃, _,
    ℓ.isBoxArgument_one P 𝒳 𝔫 R hr c₉ B₈ ρ B₆ C₃ (le_of_lt hε) Y⟩

end FirstField

end CoreLean.WilsonLoop
