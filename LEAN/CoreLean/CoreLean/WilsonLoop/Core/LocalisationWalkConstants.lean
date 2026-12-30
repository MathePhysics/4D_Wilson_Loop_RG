module

public import CoreLean.WilsonLoop.Core.StepLocalisationGrid
public import CoreLean.WilsonLoop.Core.StepWalksUpstream
public import CoreLean.RetainedBlockSize

/-!
# Block sizes for the localisation field

## Main definitions

* `LocalisationWalkConstants` collects the constants of the walks and the parameter field.
* `LocalisationWalkConstants.data` gives the block-size data for the localisation field.
* `LocalisationWalkConstants.Estimates` collects the bounds used on the walk sequence.
* `LocalisationWalkConstants.walkBlock` is a block size at which the walks fit.

## Main statements

* `LocalisationWalkConstants.isWalkStep_of_walkBlock_le`: a sequence with block size at least the
  walk block is a walk step; `LocalisationWalkConstants.intermediate_size`: the block size `M/L`
  of a block size of `def:block-size` is at least the walk block.
* `LocalisationWalkConstants.estimates` derives these bounds from the block size.

## Implementation notes

The walk exponent is fixed before the minimiser constants or the order of the step.
The lower bound `R₁` in the block-size data also makes `M/L` large enough to use
`lem:background-admissible` on the intermediate sequence, even if `M = L^{m_𝕋}`.

## References

* Core `def:block-size`, `eq:block-size`, `def:parameter-operators`,
  `prop:parameter-field`, `lem:background-admissible`.
* [WL] `sec:localisation-expansion`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices WalkLocal WalkFamilies RetainedSmallField RetainedUnit

/-- Numbers chosen before the step for Core `prop:parameter-field`, with `β = 1/2`,
`R_W = 200L` and `R_X = 50L`. The propagator parameters supply the size conditions
of Core `prop:triple-set`. -/
structure LocalisationWalkConstants (L : ℕ) where
  /-- The lower bound of Core `def:walk-cubes`. -/
  hL : 28 ≤ L
  /-- Propagator parameters used in Core `prop:triple-set`. -/
  P : RetainedPropagatorCorollaryParameters L
  /-- Exponent of the walk block size `M_w`. -/
  w : ℕ
  /-- The walk block size dominates `M₁` of the propagators. -/
  m₁_le : P.size.m₁ ≤ w
  /-- The lower bound on `M_w` for the walk grid. -/
  twelve_le : 12 ≤ L ^ w
  /-- Decay rate of the families. -/
  δ : ℝ
  /-- Strict positivity of the decay rate. -/
  δ_pos : 0 < δ
  /-- Smallness threshold for the configuration of the walks. -/
  aw : ℝ
  /-- Strict positivity of the walk threshold `a_w`. -/
  aw_pos : 0 < aw
  /-- Cube smallness constant `c_cube` of the local domains. -/
  ccube : ℝ
  /-- Local domain constant `c_E` in `𝔔_X`. -/
  cE : ℝ
  /-- Strict positivity of the local domain constant. -/
  cE_pos : 0 < cE
  /-- The local domain bound implies the cube smallness bound. -/
  cE_le : cE ≤ ccube
  /-- Upper bound for the second entry parameter. -/
  γ₀ : ℝ
  /-- The second entry admits a positive radius. -/
  γ₀_pos : 0 < γ₀
  /-- Radius coefficient `c₁₂` of Core `prop:parameter-field`. -/
  c₁₂ : ℝ
  /-- Field bound `C₁₉` in the Lie algebra norm (Core `eq:parameter-field`). -/
  C₁₉ : ℝ
  /-- The constraint radius is positive. -/
  c₁₂_pos : 0 < c₁₂
  /-- Nonnegativity of the field bound. -/
  C₁₉_nonneg : 0 ≤ C₁₉
  /-- The radius `a₃` of the ball of the linearising map (Core `prop:triple-set`), for the exponent
  `κ` of the parameters. -/
  a₃ : ℝ → ℝ
  /-- The radius `a₅` of the ball of the fixed point (Core `prop:triple-set`), for the exponent `κ` of
  the parameters. -/
  a₅ : ℝ → ℝ
  /-- The two radii are positive. -/
  radii_pos : ∀ κ, 0 < a₃ κ ∧ 0 < a₅ κ

namespace LocalisationWalkConstants

variable {L : ℕ} (W : LocalisationWalkConstants L)

/-- The rates of Core `def:block-size` for the localisation field alone. Only the decay rate `δ`
of the families is used here: it is every entry except `δ_D = 2¹⁸δ` and `δ₅ = 2⁻²¹δ_D = (δ/4)/2`,
the rate of Core `prop:parameter-field`. The rates of the other theorems cited in
`def:block-size` require separate choices. -/
def rates : BlockSizeRates :=
  have h := W.δ_pos
  { δ₀ := W.δ, δ₂ := W.δ, δ₆ := W.δ, δac := W.δ, δD := 2 ^ 18 * W.δ
    θΓ := W.δ, δU := W.δ, θU := W.δ, δI := W.δ, δ₅ := W.δ / 4 / 2
    δ₀_pos := h, δ₂_pos := h, δ₆_pos := h, δac_pos := h, δD_pos := by positivity
    θΓ_pos := h, δU_pos := h, θU_pos := h, δI_pos := h, δ₅_pos := by positivity }

/-- The decay rate in Core `prop:parameter-field`. -/
theorem δ₅_eq : W.rates.δ₅ = 2⁻¹ ^ 21 * W.rates.δD := by
  change W.δ / 4 / 2 = 2⁻¹ ^ 21 * (2 ^ 18 * W.δ)
  ring

/-- Core `eq:block-size` takes `R₁ = R_sf`. We take `R₁ = L·max{(20+2R_W)L, R_sf}`
so that the first size condition also holds at `M/L`. With the other data fixed,
this raises the least admissible power `M_*` by at most a factor `L`. -/
def data (eMc : ℕ) : BlockSizeData where
  L := L
  three_le_L := le_trans (by decide) W.hL
  rates := W.rates
  RW := 200 * L
  R₁ := (max ((20 + 2 * (200 * L)) * L) W.P.size.R_sf * L : ℕ)
  Mw := (L ^ W.w : ℕ)
  Mc := (L : ℝ) ^ eMc

/-- **The walk block** `max((20 + 2R_W)L, R_sf) M_w` with `R_W = 200L`: a block size at which the
walks fit, the Core's lower bound `max{(20 + 2R_W)L, R_1} M_w` of `def:parameter-operators`(i) with
`R_sf` for `R_1` (`def:unit-walks`).  It is sufficient, not the least such size: a sequence whose
block size is at least the walk block is a walk step (`isWalkStep_of_walkBlock_le`). -/
def walkBlock : ℕ := max ((20 + 2 * (200 * L)) * L) W.P.size.R_sf * L ^ W.w

theorem walkBlock_pos : 0 < W.walkBlock := by
  have := W.hL
  unfold walkBlock
  positivity

variable {eMc m n : ℕ} {κ : ℝ}

/-- **A block size of `def:block-size` is at least `L` times the walk block**, by the choice of
`R₁` in the data. -/
theorem walkBlock_mul_le {M : ℕ} (hb : (W.data eMc).IsBlockSize κ M) : W.walkBlock * L ≤ M := by
  have h := ((W.data eMc).blockSize_condition hb).1
  have ha := (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (show 0 ≤ (W.data eMc).Mw from Nat.cast_nonneg _)).trans h
  dsimp only [data] at ha
  rw [walkBlock, mul_right_comm]
  exact_mod_cast ha

/-- At the intermediate block size `L^m = M/L` both cutoffs for the walks still hold. -/
theorem intermediate_size (hb : (W.data eMc).IsBlockSize κ (L ^ (m + 1))) :
    W.walkBlock ≤ L ^ m :=
  Nat.le_of_mul_le_mul_right (by rw [← pow_succ]; exact W.walkBlock_mul_le hb)
    (lt_of_lt_of_le (by decide) W.hL)

/-- **A sequence whose block size is at least the walk block is a walk step**, given its size
`L`, the order `n < k`, `Ω_{n+2} = ∅` and the separation `R ≥ 27`. -/
theorem isWalkStep_of_walkBlock_le {S : SeqDom} (hL : S.L = L) (hn : n < S.k)
    (hΩ : S.Ω (n + 2) = ∅) (hR : 27 ≤ S.R) (hb : W.walkBlock ≤ L ^ S.mM) :
    IsWalkStep L W.w 1 W.P.size.R_sf S n := by
  have hp : 0 < L := lt_of_lt_of_le (by decide) W.hL
  rw [walkBlock, max_mul_of_nonneg _ _ (Nat.zero_le _), max_le_iff] at hb
  refine ⟨hL, hn, hΩ, hR, hb.1, ?_, hb.2.trans (Nat.le_mul_of_pos_left _ (by decide))⟩
  exact_mod_cast Nat.one_le_of_lt (pow_pos hp S.mM)

/-- **The walk exponent is at most `e - 1`** when `L·M_walk ≤ L^e`: then `M_w = L^w ≤ L^{e-1}`. -/
theorem w_le_sub_one_of_walkBlock_mul_le {e : ℕ} (hb : W.walkBlock * L ≤ L ^ e) : W.w ≤ e - 1 := by
  have hL1 : 1 < L := lt_of_lt_of_le (by decide) W.hL
  have hw : L ^ W.w * L ≤ L ^ e := by
    refine le_trans (Nat.mul_le_mul_right _ ?_) hb
    rw [walkBlock]
    exact Nat.le_mul_of_pos_left _ (lt_of_lt_of_le
      (show 0 < (20 + 2 * (200 * L)) * L by have := W.hL; positivity) (le_max_left _ _))
  rw [← pow_succ] at hw
  have := (Nat.pow_le_pow_iff_right hL1).1 hw
  omega

/-- Geometric and decay estimates for Core `prop:parameter-field` at the original
block exponent `m` and parameter `κ₁`. On the walk sequence `T` the separation
product `RM_w` is still `27M` (Core `def:parameter-operators`). -/
structure Estimates (T : SeqDom) (m : ℕ) (κ : ℝ) : Prop where
  /-- The parameter side dominates `(20 + 2R_W)L M_w` in units of `a_n`. -/
  walkBlock : (20 + 2 * (200 * L)) * T.L * T.L ^ T.mM ≤ T.L ^ m
  /-- The block size absorbs `2¹⁴ κ₁` at the walk decay rate. -/
  large : 2 ^ 14 * κ ≤ W.δ * (T.L : ℝ) ^ m
  /-- The logarithmic condition on the separation product at rate `δ/2`. -/
  log : 4 * 3 * Real.log T.L ≤ W.δ / 2 * ((T.R * T.L ^ T.mM : ℕ) : ℝ)
  /-- Summation bound `r₁(1/4, δ/2)` for the operators with parameters. -/
  summable : T.toContSeq.r1 (1 / 4) (W.δ / 2) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)
  /-- Summation bound `r₁(1/2, δ₅)` for the field estimate. -/
  field : T.toContSeq.r1 (1 / 2) (W.δ / 4 / 2) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)
  /-- The torus geometry and propagator cutoff of Core `prop:triple-set`. -/
  geometry : ∃ Q : RetainedPropagatorCorollaryParameters T.L,
    RetainedTripleSetGeometry (S := T) Set.univ Q (W.δ / 4) 1 (W.δ / 4) ∧ Q.size.m₁ ≤ T.mM

/-- **The estimates at a larger exponent `m'` of the cubes of the parameters**: only the bound which
absorbs `κ` has to be asked again.  The separation product is one of the sequence, so this serves a
sequence whose block size is less than the side of the cubes, as the outer part of the cut sequence
in Core `def:chain-fields`. -/
theorem Estimates.of_le {T : SeqDom} {m' : ℕ} {κ' : ℝ} (h : W.Estimates T m κ) (hm : m ≤ m')
    (hκ : 2 ^ 14 * κ' ≤ W.δ * (T.L : ℝ) ^ m') : W.Estimates T m' κ' :=
  { h with
    walkBlock := h.walkBlock.trans (Nat.pow_le_pow_right T.Lpos hm)
    large := hκ }

/-- The conditions for the field with parameters at arbitrary `κ ≥ 1` follow from
Core `eq:block-size`, for a separation product at least `27 L^m` (Core `def:parameter-operators`(i)
reads the old sequence with the separation `27M/M_w`; a larger separation only helps). No upper
bound on `κ` independent of the block size is needed. -/
theorem estimates {T : SeqDom} (hL : T.L = L) (hw : T.mM = W.w)
    (hR : W.P.size.R_sf ≤ T.R) (hprod : 27 * L ^ m ≤ T.R * T.L ^ T.mM)
    (hκ : 1 ≤ κ) (hb : (W.data eMc).IsBlockSize κ (L ^ m)) :
    W.Estimates T m κ := by
  subst L
  have h28 := W.hL
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hMc : 1 ≤ (W.data eMc).Mc := one_le_pow₀ hL1
  have hδ : (W.data eMc).rates.δM ≤ W.δ / 4 / 2 := by
    refine (min_le_left _ _).trans ?_
    change 2⁻¹ ^ 35 * W.δ ≤ _
    linarith only [W.δ_pos]
  have hpos := W.δ_pos
  have hprod' : 27 * ((T.L ^ m : ℕ) : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by exact_mod_cast hprod
  have hsum (α δ : ℝ) (ha : 1 / 4 ≤ α) (hd : W.δ / 4 / 2 ≤ δ) :
      T.toContSeq.r1 α δ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    exact ((W.data eMc).blockSize_consequences hκ hMc hb (hδ.trans hd) ha).1.trans hprod'
  have hcond := (W.data eMc).blockSize_condition hb
  have hsq : 4 * (T.L : ℝ) ^ 2 ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    refine le_trans ?_ hprod'
    have hb₂ : (T.L : ℝ) ^ 2 * (W.data eMc).Mc ≤ ((T.L ^ m : ℕ) : ℝ) := hcond.2.1
    nlinarith [mul_le_mul_of_nonneg_left hMc (sq_nonneg (T.L : ℝ))]
  have hf := hsum (1/2) _ (by norm_num) le_rfl
  refine ⟨?_, ?_, ?_, hsum _ _ le_rfl (by linarith), hf, W.P, ?_, hw.symm ▸ W.m₁_le⟩
  · rw [hw]
    have ha := (mul_le_mul_of_nonneg_right (le_max_left _ _) (show 0 ≤ (W.data eMc).Mw by
      change 0 ≤ ((T.L ^ W.w : ℕ) : ℝ)
      positivity)).trans hcond.1
    dsimp only [data] at ha
    exact_mod_cast ha
  · rw [← Nat.cast_pow]
    exact ((W.data eMc).blockSize_consequences hκ hMc hb
      (hδ.trans (by linarith : W.δ / 4 / 2 ≤ W.δ)) (le_refl (1 / 4))).2.2.1
  · have hp := mul_le_mul_of_nonneg_left hprod' (by positivity : 0 ≤ W.δ / 2)
    have h : 16 * Real.log T.L ≤ W.δ / 4 / 2 * ((T.L ^ m : ℕ) : ℝ) :=
      ((le_max_right _ _).trans hcond.2.2.2).trans
        (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _))
    linarith [Real.log_nonneg hL1]
  · have ht : 16 ≤ ellT T.L T.mT := by
      have hl := Nat.pow_le_pow_right T.Lpos T.one_le_mT
      rw [pow_one] at hl
      unfold ellT
      exact_mod_cast (by omega : 16 ≤ 2 * T.L ^ T.mT)
    exact ⟨Or.inl rfl, hR, max_le (by nlinarith) (max_le hsq hf),
      hsum _ _ (by norm_num) (by linarith), ht, Or.inl (hw.symm ▸ W.m₁_le)⟩

end LocalisationWalkConstants
end CoreLean.WilsonLoop
