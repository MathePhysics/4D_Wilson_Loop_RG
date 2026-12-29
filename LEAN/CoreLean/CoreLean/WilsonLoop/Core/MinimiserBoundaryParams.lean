module

public import CoreLean.WilsonLoop.Core.BackgroundFieldNumbers
public import CoreLean.WilsonLoop.Core.LabelBoundaryField
public import CoreLean.WilsonLoop.Core.MinimiserSmallness
public import CoreLean.WilsonLoop.Core.StepSupport

/-!
# The number `ε_⋆` of `lem:two-minimisers` and the numbers of the boundary fields

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) fixes the constant of the data of its last
sections in `lem:two-minimisers`:

> Let `ε_⋆ ≔ a^v_1 R₂ M₁ (40 M_c C'_d)⁻¹`, which is the largest constant `ε₁` for which
> Theorem `thm:background-field` holds for the sequences of domains with the block size `M_c` and
> the separation `27`,

with the numbers `M₁ = L^{eM₁}`, `R₂`, `a^v_1` of `thm:minimiser` (`MinimiserConstants`), the
number `C'_d` of `thm:background-field` (`BackgroundFieldNumbers`) and the block size
`M_c = L^{eMc}` of the minimal sequences.  `thm:background-field` is stated for data regular with a
constant `ε₁`, `C'_d ε₁ ≤ a^v_1`, on the sequences of `cor:minimiser-regular`, and its part (iii)
moves the data to data regular with the constant `C'_d ε₁`, whose minimiser
`cor:minimiser-regular` treats when `40 M C'_d ε₁ ≤ a^v_1 R₂ M₁`.  The Core calls `ε_⋆` the
largest constant for `thm:background-field`; what holds literally is that `ε_⋆` is the largest `ε`
with `40 M_c C'_d ε ≤ a^v_1 R₂ M₁` (`MinimiserConstants.le_εStar_iff`), since the proof of
`thm:background-field` does not use the condition on `M`.  Moreover `C'_d ε_⋆ ≤ a^v_1` because
`R₂ M₁ ≤ 40 M_c` (`MinimiserConstants.Cd'_mul_le_a₁v_of_le_εStar`).

The numbers of the plaquette tests and of the boundary fields of the labels (`CubeTestParams`,
`BoundaryParams`) are those of `thm:minimiser`, and the block size `M_c` satisfies
`M_c ≥ L R₂ M₁`, a consequence of the first condition `M_c ≥ L (R₂ + 1) M₁` of
`eq:layer-condition`.  `BoundaryParams.IsOfMinimiser` bundles the two
facts, which the statements of the later sections need together.

## Main definitions

* `CoreLean.WilsonLoop.MinimiserConstants.εStar`: the number `ε_⋆` of `lem:two-minimisers`.
* `CoreLean.WilsonLoop.BoundaryParams.IsOfMinimiser`: the numbers of the boundary fields are those
  of `thm:minimiser` at `K`, with `M_c ≥ L R₂ M₁`.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.le_εStar_iff`: `ε ≤ ε_⋆` iff
  `40 M_c C'_d ε ≤ a^v_1 R₂ M₁`.
* `CoreLean.WilsonLoop.MinimiserConstants.Cd'_mul_le_a₁v_of_le_εStar`: `C'_d ε ≤ a^v_1` for
  `ε ≤ ε_⋆`, when `R₂ M₁ ≤ 40 M_c`.
* `CoreLean.WilsonLoop.BoundaryParams.IsOfMinimiser.Cd'_mul_le_of_le_εStar`: the same for the
  numbers of the boundary fields.
* `CoreLean.WilsonLoop.BoundaryParams.IsOfMinimiser.exists_support_toDomainSeq_eq_support`,
  `.exists_support_toDomainSeq_eq_supportPlus`: `W` and `W⁺` are supports of the sequence of a
  label at the numbers of `thm:minimiser`.
* `CoreLean.WilsonLoop.DensityConstants.isOfMinimiser_boundaryParams`: the numbers of the boundary
  fields of a density are those of `thm:minimiser`.

## References

* Core, `lem:two-minimisers`, `thm:background-field`, `cor:minimiser-regular`, `thm:minimiser`,
  `eq:layer-condition`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-! ### The number `ε_⋆` -/

namespace MinimiserConstants

variable {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L) (Kd : BackgroundFieldNumbers) (eMc : ℕ)

/-- **The number `ε_⋆ = a^v_1 R₂ M₁ / (40 M_c C'_d)` of `lem:two-minimisers`** (Core), at the
numbers `K` of `thm:minimiser`, the numbers `Kd` of `thm:background-field` and the block size
`M_c = L^{eMc}` of the minimal sequences.  The Core calls it the largest constant of the data for
which `thm:background-field` holds for the sequences with the block size `M_c`; it is the largest
`ε` with `40 M_c C'_d ε ≤ a^v_1 R₂ M₁` (`MinimiserConstants.le_εStar_iff`), the condition of
`cor:minimiser-regular` on the data moved by `thm:background-field`(iii). -/
noncomputable def εStar : ℝ :=
  K.a₁v * K.R₂ * K.M₁ / (40 * (L : ℝ) ^ eMc * Kd.Cd')

/-- `ε_⋆ > 0`. -/
theorem εStar_pos : 0 < K.εStar Kd eMc := by
  have := K.a₁v_pos
  have := Kd.Cd'_pos
  have : (0 : ℝ) < K.R₂ := Nat.cast_pos.2 K.R₂_pos
  have : (0 : ℝ) < K.M₁ := Nat.cast_pos.2 K.M₁_pos
  have : (0 : ℝ) < L := Nat.cast_pos.2 K.L_pos
  unfold εStar
  positivity

variable {K Kd eMc}

/-- **`ε_⋆` is the largest `ε` with `40 M_c C'_d ε ≤ a^v_1 R₂ M₁`** (Core, `lem:two-minimisers`):
`ε ≤ ε_⋆` iff the constant `C'_d ε` of the moved data (`thm:background-field`(iii)) satisfies the
condition `40 M_c C'_d ε ≤ a^v_1 R₂ M₁` of `cor:minimiser-regular`. -/
theorem le_εStar_iff {ε : ℝ} :
    ε ≤ K.εStar Kd eMc ↔ 40 * (L : ℝ) ^ eMc * (Kd.Cd' * ε) ≤ K.a₁v * K.R₂ * K.M₁ := by
  have := Kd.Cd'_pos
  have : (0 : ℝ) < L := Nat.cast_pos.2 K.L_pos
  rw [εStar, le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- **`ε ≤ ε_⋆` gives the condition of `cor:minimiser-regular` at the block size `M_c`**:
`40 M_c ε ≤ a^v_1 R₂ M₁` for `0 ≤ ε ≤ ε_⋆`, as `C'_d ≥ 1`. -/
theorem forty_mul_le_of_le_εStar {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε ≤ K.εStar Kd eMc) :
    40 * (L : ℝ) ^ eMc * ε ≤ K.a₁v * K.R₂ * K.M₁ := by
  refine le_trans ?_ (le_εStar_iff.1 hε)
  have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hε₀ Kd.one_le_Cd') (by positivity)

/-- **`C'_d ε ≤ a^v_1` for `ε ≤ ε_⋆`** (Core, the proof of `lem:localised-background`), when
`R₂ M₁ ≤ 40 M_c`, which holds under `M_c ≥ L R₂ M₁` (`eq:layer-condition`): `thm:background-field`
then holds with `ε`. -/
theorem Cd'_mul_le_a₁v_of_le_εStar (hRM : K.R₂ * K.M₁ ≤ 40 * L ^ eMc) {ε : ℝ}
    (hε : ε ≤ K.εStar Kd eMc) : Kd.Cd' * ε ≤ K.a₁v := by
  have h := le_εStar_iff.1 hε
  have hRM' : (K.R₂ : ℝ) * K.M₁ ≤ 40 * (L : ℝ) ^ eMc := by exact_mod_cast hRM
  have : (0 : ℝ) < L := Nat.cast_pos.2 K.L_pos
  have hpos : (0 : ℝ) < 40 * (L : ℝ) ^ eMc := by positivity
  have := K.a₁v_pos
  refine le_of_mul_le_mul_left ?_ hpos
  calc 40 * (L : ℝ) ^ eMc * (Kd.Cd' * ε) ≤ K.a₁v * (K.R₂ * K.M₁) := by
        rw [← mul_assoc K.a₁v]; exact h
    _ ≤ K.a₁v * (40 * (L : ℝ) ^ eMc) := mul_le_mul_of_nonneg_left hRM' this.le
    _ = 40 * (L : ℝ) ^ eMc * K.a₁v := mul_comm _ _

end MinimiserConstants

/-! ### The boundary fields at the numbers of `thm:minimiser` -/

namespace BoundaryParams

variable {C : CubeSystem}

/-- **The numbers of the boundary fields are those of `thm:minimiser`** (Core, `def:cube-minimiser`,
`sec:free-data`, `eq:layer-condition`): the numbers of the plaquette tests of `𝔟` are those of `K`
and of the block size `M_c = L^{eMc}` of `𝔟` (`MinimiserConstants.cubeTestParams`), and
`M_c ≥ L R₂ M₁`, a consequence of the first condition `M_c ≥ L (R₂ + 1) M₁` of
`eq:layer-condition`. -/
structure IsOfMinimiser (𝔟 : BoundaryParams C G) (K : MinimiserConstants G 𝔟.r C.L) : Prop where
  /-- The numbers of the plaquette tests are those of `K` and `M_c`. -/
  eq_cubeTestParams : 𝔟.toCubeTestParams = K.cubeTestParams 𝔟.hr 𝔟.hG C 𝔟.eMc 𝔟.heMc
  /-- `M_c ≥ L R₂ M₁`, a consequence of `M_c ≥ L (R₂ + 1) M₁` (`eq:layer-condition`). -/
  L_mul_R₂_mul_M₁_le : C.L * K.R₂ * K.M₁ ≤ C.L ^ 𝔟.eMc

namespace IsOfMinimiser

variable {𝔟 : BoundaryParams C G} {K : MinimiserConstants G 𝔟.r C.L} (h : 𝔟.IsOfMinimiser K)
include h

/-- The block size `M₁` of `𝔟` is that of `thm:minimiser`. -/
theorem M₁_eq : 𝔟.M₁ = K.M₁ :=
  (K.eq_cubeTestParams_iff.1 h.eq_cubeTestParams).2.2.1

/-- The bound `a^v_0` of `𝔟` is that of `thm:minimiser`. -/
theorem a₀v_eq : 𝔟.a₀v = K.a₀v :=
  (K.eq_cubeTestParams_iff.1 h.eq_cubeTestParams).2.2.2.1

/-- The bound `a^v_1` of `𝔟` is that of `thm:minimiser`. -/
theorem a₁v_eq : 𝔟.a₁v = K.a₁v :=
  (K.eq_cubeTestParams_iff.1 h.eq_cubeTestParams).2.2.2.2

/-- `R₂ M₁ ≤ M_c`, from `M_c ≥ L R₂ M₁`. -/
theorem R₂_mul_M₁_le : K.R₂ * K.M₁ ≤ C.L ^ 𝔟.eMc :=
  (Nat.le_mul_of_pos_left _ C.L_pos).trans (by rw [← mul_assoc]; exact h.L_mul_R₂_mul_M₁_le)

/-- `M₁ ≤ M_c`: `eM₁ ≤ eMc`. -/
theorem eM₁_le_eMc : K.eM₁ ≤ 𝔟.eMc :=
  K.eM₁_le_of_mul_le h.R₂_mul_M₁_le

/-- `M₁ ≤ M`: `eM₁ ≤ eM`, the block size `M ≥ L² M_c` of the labels being at least `M_c`. -/
theorem eM₁_le_eM : K.eM₁ ≤ C.eM :=
  h.eM₁_le_eMc.trans 𝔟.eMc_le_eM

/-- `a^v_1 ≤ r_G` for the numbers of `𝔟` (`MinimiserConstants.a₁v_le_r`). -/
theorem a₁v_le_r : 𝔟.a₁v ≤ 𝔟.r :=
  h.a₁v_eq ▸ K.a₁v_le_r

/-- `x ≤ c₂` for `2x ≤ a^v_1`, the numbers of `𝔟`
(`MinimiserConstants.le_regAvgSmallConst_of_two_mul_le`). -/
theorem le_regAvgSmallConst_of_two_mul_le {x : ℝ} (hx : 2 * x ≤ 𝔟.a₁v) :
    x ≤ regAvgSmallConst G 𝔟.r C.L :=
  K.le_regAvgSmallConst_of_two_mul_le (hx.trans_eq h.a₁v_eq)

/-- `M₁ ≤ L^{m_𝕋 + k}`: `M₁ ≤ M_c ≤ L^{m_𝕋}`. -/
theorem eM₁_le : K.eM₁ ≤ C.mT + C.k :=
  h.eM₁_le_eMc.trans (𝔟.heMc.trans (Nat.le_add_right _ _))

/-- `R₂ M₁ a₁ ≤ M a₁`, in units of `a₀`: the width of the collar of a support (`def:support`) is at
most the side of a cube of `π₁`, as `L R₂ M₁ ≤ M_c ≤ L^{-2} M`. -/
theorem R₂_mul_pow_eM₁_mul_L_le : K.R₂ * C.L ^ K.eM₁ * C.L ≤ C.L ^ (C.eM + 1) :=
  C.R₂_mul_pow_mul_L_le_of_le h.L_mul_R₂_mul_M₁_le 𝔟.eMc_add_two_le

/-- **`W` is a support of the sequence of a label** (Core, `def:label`) at the numbers of
`thm:minimiser` (`Label.exists_support_toDomainSeq_eq_support_of_le`). -/
theorem exists_support_toDomainSeq_eq_support {n : ℕ} (ℓ : Label C n) :
    ∃ W : ℓ.toDomainSeq.Support K.eM₁ h.eM₁_le K.R₂, W.sites = ℓ.support :=
  ℓ.exists_support_toDomainSeq_eq_support_of_le _ (h.eM₁_le_eM.trans (Nat.le_succ _))
    h.R₂_mul_pow_eM₁_mul_L_le

/-- **`W⁺` is a support of the sequence of a label** (Core, `def:density`(i)) at the numbers of
`thm:minimiser` (`Label.exists_support_toDomainSeq_eq_supportPlus_of_le`). -/
theorem exists_support_toDomainSeq_eq_supportPlus {n : ℕ} (ℓ : Label C n) :
    ∃ W : ℓ.toDomainSeq.Support K.eM₁ h.eM₁_le K.R₂, W.sites = ℓ.supportPlus :=
  ℓ.exists_support_toDomainSeq_eq_supportPlus_of_le _ (h.eM₁_le_eM.trans (Nat.le_succ _))
    h.R₂_mul_pow_eM₁_mul_L_le

/-- **`C'_d ε ≤ a^v_1` for `ε ≤ ε_⋆`** at the numbers of `𝔟` (`lem:two-minimisers`): under
`M_c ≥ L R₂ M₁`, `thm:background-field` holds with every `ε ≤ ε_⋆`. -/
theorem Cd'_mul_le_of_le_εStar {Kd : BackgroundFieldNumbers} {ε : ℝ}
    (hε : ε ≤ K.εStar Kd 𝔟.eMc) : Kd.Cd' * ε ≤ 𝔟.a₁v :=
  h.a₁v_eq ▸ MinimiserConstants.Cd'_mul_le_a₁v_of_le_εStar
    (h.R₂_mul_M₁_le.trans (Nat.le_mul_of_pos_left _ (by norm_num))) hε

end IsOfMinimiser

end BoundaryParams

/-- **The numbers of the boundary fields of a density are those of `thm:minimiser`**
(`def:other-terms`(ii), `eq:layer-condition`). -/
theorem DensityConstants.isOfMinimiser_boundaryParams {C : CubeSystem} (c : DensityConstants C G) :
    c.boundaryParams.IsOfMinimiser c.minimiser :=
  ⟨rfl, c.L_mul_R₂_mul_M₁_le⟩

end CoreLean.WilsonLoop
