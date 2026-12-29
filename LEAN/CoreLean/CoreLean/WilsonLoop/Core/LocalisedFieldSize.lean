module

public import CoreLean.WilsonLoop.Core.ComparisonMove
public import CoreLean.WilsonLoop.Core.Locality
public import CoreLean.WilsonLoop.Core.SmallerSupport
public import CoreLean.WilsonLoop.Lattice.DifferenceBound

/-!
# The local bounds of the move of two minimisers — `lem:localised-background`(ii), general part

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:localised-background`(ii)) bounds the move
`(𝓗', w)` of `prop:comparison` at the points far from the bonds where the data of the two
minimisers differ.  This file has the step of that proof which does not use the setting of the
lemma: the bound of `prop:comparison` (`IsComparisonMove.size_le`) read along any continuation of
the first minimiser off its support, and in the units `a_n`, `a_j` of `eq:localised-field`.

## Main statements

* `CoreLean.WilsonLoop.IsComparisonMove.comparisonFieldSize_le`: `eq:comparison` for the move along
  any field which agrees with the first minimiser on the support;
  `CoreLean.WilsonLoop.IsComparisonMove.localisedFieldSize_le`: `eq:localised-field` for the move,
  at the points with `d'(y, S) ≥ d`, if `B = 0` off the bonds of `S`.
* `CoreLean.WilsonLoop.comparisonFieldSize_congr`,
  `CoreLean.WilsonLoop.comparisonFieldSize_spacing_zero_le`: the left side of `eq:comparison`
  reads the background near the point only, and at the scale `0` it is bounded by the values of the
  form near the point.

## Implementation notes

* **The continuation.**  `prop:comparison` is stated for the first minimiser continued by `1` off
  its support, and `eq:localised-field` for the continuation by the datum `V₀`
  (`stepBackgroundField`).  At a point whose neighbours lie in the second support the two sides
  agree (`comparisonFieldSize_congr`).  A point `x` with a neighbour off the support has the scale
  `j(x) = 0`, since a support contains a collar of `Ω₁`; there the differences are bounded by the
  values of `𝓗'` at the neighbours, which satisfy `eq:comparison` for the distance `d - 8`.  This
  gives the factor `51 e^{4δ}` of the constant.  The Core's norms on a support do not have this
  case: its differences on `Y` are those of the bonds of `Y`.

## References

* Core, `lem:localised-background`(ii), `eq:localised-field`, `prop:comparison`, `eq:comparison`,
  `def:support`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

open Finset _root_.CoreLean.GaugeGroup

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {S : Scales}

/-! ### The left side of `eq:comparison` -/

/-- **The left side of `eq:comparison` reads the background near the point only**: two gauge
fields which agree on the bonds in a set `X` give the same `comparisonFieldSize` at the points whose
neighbours within the `ℓ^∞`-distance `2` lie in `X`. -/
theorem comparisonFieldSize_congr {X : Finset (Site S.size)} {U U' : GField G S.size}
    (hU : ∀ b ∈ bondsIn X, U b.1 b.2 = U' b.1 b.2) (H : Form1 N S.size) (a : ℝ) {x : Site S.size}
    (hx : ∀ y, Blocks.dinf x y ≤ 2 → y ∈ X) :
    comparisonFieldSize U H a x = comparisonFieldSize U' H a x := by
  have hUc : EqOnBondsIn X U.toConfig U'.toConfig := fun b hb ↦ congrArg Subtype.val (hU b hb)
  have h₀ : x ∈ X := hx x (by simp)
  have h₁ (μ : Fin 4) : x + unit _ μ ∈ X := hx _ ((dinf_self_add_unit x μ).trans one_le_two)
  have h₂ (μ : Fin 4) : x - unit _ μ ∈ X := hx _ ((dinf_self_sub_unit x μ).trans one_le_two)
  simp only [comparisonFieldSize, Dfw_congr _ hUc _ _ h₀ (h₁ _), Ds2_D1_congr _ hUc H _ hx,
    Lap_congr _ hUc _ h₀ h₁ h₂]

/-- **The left side of `eq:comparison` at the scale `0`** is bounded by the values of the form near
the point: in the unit `a₀` of the lattice the differences are sums of transported values
(`LatticeKappa.IsGField.norm_mul_norm_Dfw_le` and the following), so that `a₀‖𝓗(y)‖ ≤ M` within the
`ℓ^∞`-distance `2` of `x` gives the bound `51 M` at `x`, for every background with values in `G`. -/
theorem comparisonFieldSize_spacing_zero_le (U : GField G S.size) (H : Form1 N S.size)
    {x : Site S.size} {M : ℝ}
    (hM : ∀ y, Blocks.dinf x y ≤ 2 → ∀ μ, S.spacing 0 * ‖H μ y‖ ≤ M) :
    comparisonFieldSize U H (S.spacing 0) x ≤ 51 * M := by
  have hU := U.isGField_toConfig
  have ha := S.spacing_pos 0
  have ha₀ : (S.spacing 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hna : ‖(S.spacing 0 : ℂ)‖ = S.spacing 0 := by
    rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hM₀ : 0 ≤ M := (by positivity : 0 ≤ S.spacing 0 * ‖H 0 x‖).trans (hM x (by simp) 0)
  have h₁ (μ : Fin 4) := (dinf_self_add_unit x μ).trans one_le_two
  have h₂ (μ : Fin 4) := (dinf_self_sub_unit x μ).trans one_le_two
  have h₃ (μ ν : Fin 4) : Blocks.dinf x (x - unit _ ν + unit _ μ) ≤ 2 :=
    (Blocks.dinf_triangle _ _ _).trans
      (add_le_add (dinf_self_sub_unit x ν) (dinf_self_add_unit _ μ))
  -- the first differences, and those of `D_U 𝓗`
  have hfw (ν μ : Fin 4) (y : Site S.size) (hy : Blocks.dinf x y ≤ 2)
      (hy' : Blocks.dinf x (y + unit _ ν) ≤ 2) :
      S.spacing 0 ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U.toConfig ν (H μ) y‖ ≤ 2 * M := by
    have h := mul_le_mul_of_nonneg_left (hU.norm_mul_norm_Dfw_le ha₀ ν (H μ) y) ha.le
    rw [hna] at h
    nlinarith [hM _ hy μ, hM _ hy' μ]
  have hD1 (κ μ : Fin 4) (y : Site S.size) (hy : Blocks.dinf x y ≤ 2)
      (hκ : Blocks.dinf x (y + unit _ κ) ≤ 2) (hμ : Blocks.dinf x (y + unit _ μ) ≤ 2) :
      S.spacing 0 ^ 2 * ‖D1 (S.spacing 0 : ℂ) U.toConfig H κ μ y‖ ≤ 4 * M := by
    have h := mul_le_mul_of_nonneg_left (hU.norm_mul_norm_D1_le ha₀ H κ μ y) ha.le
    rw [hna] at h
    nlinarith [hM _ hy κ, hM _ hy μ, hM _ hκ μ, hM _ hμ κ]
  -- the second differences
  have hDs (μ : Fin 4) : S.spacing 0 ^ 3 *
      ‖Ds2 (S.spacing 0 : ℂ) U.toConfig (D1 (S.spacing 0 : ℂ) U.toConfig H) μ x‖ ≤ 32 * M := by
    have h := mul_le_mul_of_nonneg_left (hU.norm_mul_norm_Ds2_le ha₀
      (D1 (S.spacing 0 : ℂ) U.toConfig H) μ x) (sq_nonneg (S.spacing 0))
    rw [hna, mul_sum] at h
    refine (le_of_eq (by ring)).trans (h.trans ((sum_le_sum (g := fun _ ↦ 8 * M) fun κ _ ↦ ?_).trans
      (by simp; linarith)))
    split_ifs
    · linarith [hD1 κ μ x (by simp) (h₁ κ) (h₁ μ),
        hD1 κ μ (x - unit _ κ) (h₂ κ) (by simp) (h₃ μ κ)]
    · rw [mul_zero]
      positivity
  have hLap (μ : Fin 4) : S.spacing 0 ^ 3 * ‖Lap (S.spacing 0 : ℂ) U.toConfig (H μ) x‖ ≤
      16 * M := by
    have h := mul_le_mul_of_nonneg_left (hU.norm_mul_norm_Lap_le ha₀ (H μ) x)
      (sq_nonneg (S.spacing 0))
    rw [hna, mul_sum] at h
    refine (le_of_eq (by ring)).trans (h.trans ((sum_le_sum (g := fun _ ↦ 4 * M) fun κ _ ↦ ?_).trans
      (by simp; linarith)))
    linarith [hfw κ μ x (by simp) (h₁ κ), hfw κ μ (x - unit _ κ) (h₂ κ) (by simp)]
  -- the suprema over the components
  have hsup {ι : Type} [Fintype ι] {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
      {f : ι → Matrix (Fin N) (Fin N) ℂ} (hf : ∀ i, c * ‖f i‖ ≤ C) : c * ‖f‖ ≤ C := by
    rw [← le_div_iff₀' hc]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ (le_div_iff₀' hc).2 (hf i)
  have e₁ := hsup (f := fun i ↦ H i x) ha hM₀ (hM x (by simp))
  have e₂ := hsup (f := fun i : Fin 4 × Fin 4 ↦ Dfw (S.spacing 0 : ℂ) U.toConfig i.1 (H i.2) x)
    (pow_pos ha 2) (by positivity) fun i ↦ hfw i.1 i.2 x (by simp) (h₁ i.1)
  have e₃ := hsup (f := fun i ↦ Ds2 (S.spacing 0 : ℂ) U.toConfig
    (D1 (S.spacing 0 : ℂ) U.toConfig H) i x) (pow_pos ha 3) (by positivity) hDs
  have e₄ := hsup (f := fun i ↦ Lap (S.spacing 0 : ℂ) U.toConfig (H i) x)
    (pow_pos ha 3) (by positivity) hLap
  rw [comparisonFieldSize]
  linarith

/-! ### The bound of the move -/

namespace IsComparisonMove

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  [NeZero R] {D : DomainSeq S e he R} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Y : Finset (Site S.size)} {V V' : GField G S.size} {a₀ δ C C' : ℝ}
  {B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG} {H : Form1 N S.size}
  {hH : ∀ μ x, H μ x ∈ G.lie} {w : Site S.size → G.carrier}

omit [NeZero N] in
/-- **`eq:comparison` along a continuation of the first minimiser** (Core, `prop:comparison`(ii),
`lem:localised-background`(i)): let `𝓗` be the form of a move of `V` on the support `Y` for a
function `B` (`IsComparisonMove`).  If, seen from the centre of the block of a point `x`, every bond
of the layers has `‖B(c')‖ ≤ β₁`, or a weighted distance `≥ d` and `‖B(c')‖ ≤ β₂`
(`DomainSeq.RowSplitLE`), then, with `j = j(x)`,
`a_j‖𝓗(x)‖ + a_j²‖(∇_{V'}𝓗)(x)‖ + a_j³‖(D^*_{V'}D_{V'}𝓗)(x)‖ + a_j³‖(Δ_{V'}𝓗)(x)‖`
is at most `51 e^{4δ} C (β₁ + e^{-δd/2} β₂)`, for every gauge field `V'` which agrees with `V` on
the bonds of `Y`. -/
theorem comparisonFieldSize_le (h : IsComparisonMove hr hG D Y V a₀ δ C C' B H hH w)
    (hRM : 3 * S.L ≤ R * S.L ^ e) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hY : D.HasCollar Y)
    (hV : ∀ b ∈ bondsIn Y, V b.1 b.2 = V' b.1 b.2) {x : Site S.size} {β₁ d β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hx : D.RowSplitLE B β₁ d β₂ (SmallFieldBlocks.bc D.toDomSeq x)) :
    comparisonFieldSize V' H (S.spacing (D.toDomSeq.sc x)) x ≤
      51 * Real.exp (4 * δ) * C * (β₁ + Real.exp (-(δ / 2 * d)) * β₂) := by
  have he₁ : 1 ≤ Real.exp (4 * δ) := Real.one_le_exp (by positivity)
  by_cases hnear : ∀ y, Blocks.dinf x y ≤ 2 → y ∈ Y
  · -- the whole stencil lies in `Y`: the continuation does not matter
    rw [← comparisonFieldSize_congr hV H _ hnear, mul_assoc]
    exact (h.size_le x β₁ d β₂ hβ₁ hβ₂ hx).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))
  · -- near the boundary of `Y` the scale is `0`, and the bound of the values suffices
    push Not at hnear
    obtain ⟨y₀, hy₀, hy₀Y⟩ := hnear
    have hsc : ∀ y, Blocks.dinf x y ≤ 2 → D.toDomSeq.sc y = 0 := fun y hy ↦ by
      by_contra hne
      refine hy₀Y (hY y₀ y ((D.toDomSeq.mem_iff _ _).2 (Nat.one_le_iff_ne_zero.2 hne)) ?_)
      have h₁ := Blocks.dinf_triangle y₀ x y
      rw [Blocks.dinf_comm y₀ x] at h₁
      have := S.three_le_L
      omega
    have hsc0 := hsc x (by simp)
    have hbc : ∀ y, D.toDomSeq.sc y = 0 → SmallFieldBlocks.bc D.toDomSeq y = y := fun y hy ↦ by
      rw [D.bc_toDomSeq_eq_centre_cubeOf]
      exact S.centre_cubeOf_cells_of_eq_zero _ hy y
    have hval : ∀ y, Blocks.dinf x y ≤ 2 → ∀ μ, S.spacing 0 * ‖H μ y‖ ≤
        Real.exp (4 * δ) * (C * (β₁ + Real.exp (-(δ / 2 * d)) * β₂)) := fun y hy μ ↦ by
      have hdist : D.siteDist (SmallFieldBlocks.bc D.toDomSeq x)
          (SmallFieldBlocks.bc D.toDomSeq y) ≤ 8 := by
        rw [hbc _ hsc0, hbc _ (hsc y hy)]
        exact (D.siteDist_le_of_sc_eq_zero hRM hsc0 hy).trans_eq (by norm_num)
      have h₁ := (mul_norm_le_comparisonFieldSize V H (S.spacing_pos _).le y μ).trans
        (h.size_le y β₁ _ β₂ hβ₁ hβ₂ (hx.of_siteDist_le hdist))
      rw [hsc y hy, show -(δ / 2 * (d - 8)) = 4 * δ + -(δ / 2 * d) by ring, Real.exp_add] at h₁
      refine h₁.trans ?_
      rw [mul_left_comm (Real.exp (4 * δ))]
      refine mul_le_mul_of_nonneg_left ?_ hC
      rw [mul_add, ← mul_assoc (Real.exp (4 * δ))]
      exact add_le_add (le_mul_of_one_le_left hβ₁ he₁) le_rfl
    rw [hsc0]
    exact (comparisonFieldSize_spacing_zero_le V' H hval).trans_eq (by ring)

omit [NeZero N] in
/-- **`eq:comparison` along a continuation of the first minimiser**, as the Core states it
(`comparisonFieldSize_le` with `β₁ = 0`): the bound `51 e^{4δ} C e^{-δd/2} β` at every point `x`
with `d'(y, S) ≥ d` (`DomainSeq.RowDistGE`, `S` the bonds on which `B` does not vanish), for
`‖B‖_∞ ≤ β`. -/
theorem comparisonFieldSize_le_of_rowDistGE (h : IsComparisonMove hr hG D Y V a₀ δ C C' B H hH w)
    (hRM : 3 * S.L ≤ R * S.L ^ e) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hY : D.HasCollar Y)
    (hV : ∀ b ∈ bondsIn Y, V b.1 b.2 = V' b.1 b.2) {x : Site S.size} {d β : ℝ}
    (hx : D.RowDistGE B d (SmallFieldBlocks.bc D.toDomSeq x))
    (hβ : ∀ j b, ‖LieSpace.val (B j b)‖ ≤ β) :
    comparisonFieldSize V' H (S.spacing (D.toDomSeq.sc x)) x ≤
      51 * Real.exp (4 * δ) * C * Real.exp (-(δ / 2 * d)) * β := by
  have := h.comparisonFieldSize_le hRM hδ hC hY hV le_rfl ((norm_nonneg _).trans (hβ 0 (0, 0)))
    (hx.rowSplitLE hβ)
  rwa [zero_add, ← mul_assoc] at this

omit [NeZero N] in
/-- **`eq:localised-field` from `eq:comparison`** (Core, `lem:localised-background`(ii)): let `𝓗` be
the form of a move of `V` on the support `Y` for a function `B`, `‖B‖_∞ ≤ β`, which vanishes off the
set `S` of the bonds with an end within the distance `c` of the complement of `Y`
(`DomainSeq.collarBonds`).  Then at every point `x` of (ii) with `d'(y, S) ≥ d`
(`DomainSeq.IsDeep`), with `j = j(x)`,
`a_n‖𝓗(x)‖ + a_n²‖(∇_{V'}𝓗)(x)‖ + a_j³‖(D^*_{V'}D_{V'}𝓗)(x)‖ ≤ 51 e^{4δ} C e^{-δd/2} β`
for every gauge field `V'` which agrees with `V` on the bonds of `Y`. -/
theorem localisedFieldSize_le (h : IsComparisonMove hr hG D Y V a₀ δ C C' B H hH w)
    (hRM : 3 * S.L ≤ R * S.L ^ e) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hY : D.HasCollar Y)
    (hV : ∀ b ∈ bondsIn Y, V b.1 b.2 = V' b.1 b.2) {β : ℝ}
    (hβ : ∀ j b, ‖LieSpace.val (B j b)‖ ≤ β) {c n : ℕ}
    (hB : ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, B j b ≠ 0 → b ∈ D.collarBonds Y c j hj)
    {d : ℝ} {x : Site S.size} (hx : D.IsDeep Y c n d x) (μ ν μ' μ'' : Fin 4) :
    localisedFieldSize V' H (S.spacing n) (S.spacing (D.toDomSeq.sc x)) x μ ν μ' μ'' ≤
      51 * Real.exp (4 * δ) * C * Real.exp (-(δ / 2 * d)) * β :=
  (localisedFieldSize_le_comparisonFieldSize V' H (S.spacing_pos n).le
    (S.spacing_monotone hx.le_sc) x μ ν μ' μ'').trans
      (h.comparisonFieldSize_le_of_rowDistGE hRM hδ hC hY hV (hx.collarDistGE.rowDistGE hB) hβ)

end IsComparisonMove

end WilsonLoop

end CoreLean
