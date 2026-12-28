module

public import CoreLean.WilsonLoop.Core.LabelDataReal
public import CoreLean.WilsonLoop.Core.LabelMoveSize
public import CoreLean.WilsonLoop.Core.OldRegionLabelAction
public import CoreLean.WilsonLoop.Core.RareStepsDepth
public import CoreLean.WilsonLoop.Core.WilsonTermsSmall

/-!
# The bound `η_c` of the local Wilson part at a complex pair — `prop:wilson-local-complex`

The change of the local Wilson part of a treated component between the averages `V` and `e^{i𝔠}V` is
bounded in the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) by the number `η_c`.  It is a sum of
four terms: the change near the old region, the terms with the change of the coupling, the part of
the order at least two in the fields, and a number `ω'` which is smaller than every power of the
coupling and is explicit here.

## Main definitions

* `CoreLean.WilsonLoop.wilsonOldPlaquetteBound`: the number `β_h`.
* `CoreLean.WilsonLoop.wilsonOldRegionTerm`, `CoreLean.WilsonLoop.wilsonDecrementTerm`,
  `CoreLean.WilsonLoop.wilsonQuadraticTerm`, `CoreLean.WilsonLoop.wilsonExpTerm`: the four summands
  of `η_c`.
* `CoreLean.WilsonLoop.wilsonComplexBound`: the number `η_c`, their sum.

## Main statements

* `CoreLean.WilsonLoop.wilsonOldRegionTerm_le_wilsonComplexBound` and the same for the other three
  summands; `CoreLean.WilsonLoop.mul_wilsonComplexBound_one_le`: `C₀η₁ ≤ η_c`.
* `AdmissibleConstants.exists_wilsonComplexBound_le` proves that `η_c` tends to zero with the
  coupling at the sizes of the pairs.

## Proof of the limit

For the last clause of `prop:wilson-local-complex`, put `t = ĝ_n`, `x = log t⁻²` and `y = x^s`.
Choose `s` by `AdmissibleConstants.exists_eventually_pow_depth_succ_le` so that `K_⋄^{N+1} ≤ y²`.
Once `x` absorbs the fixed coefficients, the four terms of `η_c` at the sizes of the pairs
are bounded, in order, by

* `8 / x` for the change near the old region,
* `60 y¹⁵ t` for the change of coupling,
* `y¹⁸ √t` for the quadratic remainder,
* `2 y⁷ t` for the exponential remainder `ω'`.

## References

* Core, `prop:wilson-local-complex`, `lem:label-data-complex`, `cor:label-data-orders`,
  `lem:component-sizes`, `def:admissible`, `eq:chain-exponents`.
-/

@[expose] public section

open Filter

open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The number `η_c` -/

/-- **The number `β_h`** (Core, `prop:wilson-local-complex`):
`(1 + κ_s)ε_h + C(ϑL^{-N} + δ'_n + ∑_{h ≤ j < n} δ'_j)`, `ϑ = C₂₄M⁷ε`. -/
def wilsonOldPlaquetteBound (C : CubeSystem) (P : ROperationParams) (n : ℕ)
    (C₀ C₂₄ κs εh ε : ℝ) : ℝ :=
  (1 + κs) * εh + C₀ * (C₂₄ * (C.M : ℝ) ^ 7 * ε * ((C.L : ℝ) ^ P.depth)⁻¹ + P.δ' n +
    ∑ j ∈ Finset.Ico (P.oldOrder n) n, P.δ' j)

/-- **The first summand of `η_c`** (Core, `prop:wilson-local-complex`), of the plaquettes near the
old region: `Cg⁻²T⁴((β_h + ϑ_cL^{-N})ϑ_cL^{-N} + δ'_n(ϑ + ϑ_c)L^{-N})`, `T = LMR_{h+1}`. -/
def wilsonOldRegionTerm (C : CubeSystem) (P : ROperationParams) (n : ℕ)
    (C₀ C₂₄ κs g εh ε ρ : ℝ) : ℝ :=
  C₀ * (g ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1)) ^ 4 *
    ((wilsonOldPlaquetteBound C P n C₀ C₂₄ κs εh ε +
        C₂₄ * (C.M : ℝ) ^ 7 * ρ * ((C.L : ℝ) ^ P.depth)⁻¹) *
        (C₂₄ * (C.M : ℝ) ^ 7 * ρ * ((C.L : ℝ) ^ P.depth)⁻¹) +
      P.δ' n * (C₂₄ * (C.M : ℝ) ^ 7 * ε + C₂₄ * (C.M : ℝ) ^ 7 * ρ) *
        ((C.L : ℝ) ^ P.depth)⁻¹)

/-- **The second summand of `η_c`** (Core, `prop:wilson-local-complex`), of the change of the
coupling: `C(N + 1)β_max(LMR_n)⁴N(t_X + b₀)(t_X + b₀ + δ'_n)`. -/
def wilsonDecrementTerm (C : CubeSystem) (P : ROperationParams) (n : ℕ)
    (C₀ δ C₂₄ Kc β ε rd : ℝ) : ℝ :=
  C₀ * (P.depth + 1) * β * (C.L * C.M * C.R n) ^ 4 * P.depth *
    (Label.labelDataSize C P n δ ε + labelMoveSize C P.toOperationParams Kc C₂₄ rd) *
    (Label.labelDataSize C P n δ ε + labelMoveSize C P.toOperationParams Kc C₂₄ rd + P.δ' n)

/-- **The third summand of `η_c`** (Core, `prop:wilson-local-complex`), of the order at least two in
the fields: `C(LMR_n)⁴NK_⋄^{2N+2}M^{14}g⁻²δ'_n²ρ_c/r_⋄`. -/
def wilsonQuadraticTerm (C : CubeSystem) (P : ROperationParams) (n : ℕ)
    (C₀ Kc g rd ρ : ℝ) : ℝ :=
  C₀ * (C.L * C.M * C.R n) ^ 4 * P.depth * Kc ^ (2 * P.depth + 2) * (C.M : ℝ) ^ 14 *
    (g ^ 2)⁻¹ * P.δ' n ^ 2 * ρ / rd

/-- **The last summand `ω'` of `η_c`** (Core, `prop:wilson-local-complex`), explicit here:
`C(N + 1)g⁻²T⁴e^{-δT}`, `T = LMR_{h+1}`. -/
def wilsonExpTerm (C : CubeSystem) (P : ROperationParams) (n : ℕ) (C₀ δ g : ℝ) : ℝ :=
  C₀ * (P.depth + 1) * (g ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1)) ^ 4 *
    Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1))))

/-- **The number `η_c` of `prop:wilson-local-complex`** (Core), for the coupling `g = g_n`, the
threshold `εh = ε_h` of the order `h = n - N`, the bound `β = β_max` of the decrements, the bound
`ε` of the plaquettes of `V`, the radius `rd = r_⋄` and the bound `ρ = ρ_c` of `𝔠`.  The number
`ρ_⋄` of `cor:label-data-orders` is `2L²B₆b₀`, `b₀` as `labelMoveSize`; its factor is in `C₀`. -/
def wilsonComplexBound (C : CubeSystem) (P : ROperationParams) (n : ℕ)
    (C₀ δ C₂₄ Kc κs g εh β ε rd ρ : ℝ) : ℝ :=
  wilsonOldRegionTerm C P n C₀ C₂₄ κs g εh ε ρ + wilsonDecrementTerm C P n C₀ δ C₂₄ Kc β ε rd +
    wilsonQuadraticTerm C P n C₀ Kc g rd ρ + wilsonExpTerm C P n C₀ δ g

/-! ### Each summand is at most `η_c` -/

section Summands

variable {C : CubeSystem} {P : ROperationParams} {n : ℕ} {C₀ δ C₂₄ Kc κ g εh β ε rd ρ : ℝ}

/-- `β_h ≥ 0`. -/
theorem wilsonOldPlaquetteBound_nonneg (hC₀ : 0 ≤ C₀) (hC₂₄ : 0 ≤ C₂₄) (hκ : 0 ≤ κ)
    (hεh : 0 ≤ εh) (hε : 0 ≤ ε) : 0 ≤ wilsonOldPlaquetteBound C P n C₀ C₂₄ κ εh ε := by
  have := (P.δ'_pos n).le
  have := Finset.sum_nonneg fun j (_ : j ∈ Finset.Ico (P.oldOrder n) n) ↦ (P.δ'_pos j).le
  unfold wilsonOldPlaquetteBound
  positivity

/-- The first summand of `η_c` is not negative. -/
theorem wilsonOldRegionTerm_nonneg (hC₀ : 0 ≤ C₀) (hC₂₄ : 0 ≤ C₂₄) (hκ : 0 ≤ κ) (hεh : 0 ≤ εh)
    (hε : 0 ≤ ε) (hρ : 0 ≤ ρ) : 0 ≤ wilsonOldRegionTerm C P n C₀ C₂₄ κ g εh ε ρ := by
  have := (P.δ'_pos n).le
  have := wilsonOldPlaquetteBound_nonneg (C := C) (P := P) (n := n) hC₀ hC₂₄ hκ hεh hε
  unfold wilsonOldRegionTerm
  positivity

/-- The second summand of `η_c` is not negative. -/
theorem wilsonDecrementTerm_nonneg (hC₀ : 0 ≤ C₀) (hC₂₄ : 0 ≤ C₂₄) (hKc : 0 ≤ Kc) (hβ : 0 ≤ β)
    (hε : 0 ≤ ε) (hrd : 0 ≤ rd) : 0 ≤ wilsonDecrementTerm C P n C₀ δ C₂₄ Kc β ε rd := by
  have := (P.δ'_pos n).le
  have := Label.labelDataSize_nonneg (C := C) (P := P) (n := n) (δ := δ) hε
  have := labelMoveSize_nonneg (C := C) (P := P.toOperationParams) hKc hC₂₄ hrd
  unfold wilsonDecrementTerm
  positivity

/-- The third summand of `η_c` is not negative. -/
theorem wilsonQuadraticTerm_nonneg (hC₀ : 0 ≤ C₀) (hKc : 0 ≤ Kc) (hrd : 0 ≤ rd) (hρ : 0 ≤ ρ) :
    0 ≤ wilsonQuadraticTerm C P n C₀ Kc g rd ρ := by
  unfold wilsonQuadraticTerm
  positivity

/-- The last summand of `η_c` is not negative. -/
theorem wilsonExpTerm_nonneg (hC₀ : 0 ≤ C₀) : 0 ≤ wilsonExpTerm C P n C₀ δ g := by
  unfold wilsonExpTerm
  positivity

/-- The first summand is at most `η_c`. -/
theorem wilsonOldRegionTerm_le_wilsonComplexBound (hC₀ : 0 ≤ C₀) (hC₂₄ : 0 ≤ C₂₄) (hKc : 0 ≤ Kc)
    (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hrd : 0 ≤ rd) (hρ : 0 ≤ ρ) :
    wilsonOldRegionTerm C P n C₀ C₂₄ κ g εh ε ρ ≤
      wilsonComplexBound C P n C₀ δ C₂₄ Kc κ g εh β ε rd ρ := by
  rw [wilsonComplexBound]
  linarith [wilsonDecrementTerm_nonneg (C := C) (P := P) (n := n) (δ := δ) hC₀ hC₂₄ hKc hβ hε hrd,
    wilsonQuadraticTerm_nonneg (C := C) (P := P) (n := n) (g := g) hC₀ hKc hrd hρ,
    wilsonExpTerm_nonneg (C := C) (P := P) (n := n) (δ := δ) (g := g) hC₀]

/-- The second summand is at most `η_c`. -/
theorem wilsonDecrementTerm_le_wilsonComplexBound (hC₀ : 0 ≤ C₀) (hC₂₄ : 0 ≤ C₂₄) (hKc : 0 ≤ Kc)
    (hκ : 0 ≤ κ) (hεh : 0 ≤ εh) (hε : 0 ≤ ε) (hrd : 0 ≤ rd) (hρ : 0 ≤ ρ) :
    wilsonDecrementTerm C P n C₀ δ C₂₄ Kc β ε rd ≤
      wilsonComplexBound C P n C₀ δ C₂₄ Kc κ g εh β ε rd ρ := by
  rw [wilsonComplexBound]
  linarith [wilsonOldRegionTerm_nonneg (C := C) (P := P) (n := n) (g := g) hC₀ hC₂₄ hκ hεh hε hρ,
    wilsonQuadraticTerm_nonneg (C := C) (P := P) (n := n) (g := g) hC₀ hKc hrd hρ,
    wilsonExpTerm_nonneg (C := C) (P := P) (n := n) (δ := δ) (g := g) hC₀]

/-- The third summand is at most `η_c`. -/
theorem wilsonQuadraticTerm_le_wilsonComplexBound (hC₀ : 0 ≤ C₀) (hC₂₄ : 0 ≤ C₂₄) (hKc : 0 ≤ Kc)
    (hκ : 0 ≤ κ) (hεh : 0 ≤ εh) (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hrd : 0 ≤ rd) (hρ : 0 ≤ ρ) :
    wilsonQuadraticTerm C P n C₀ Kc g rd ρ ≤
      wilsonComplexBound C P n C₀ δ C₂₄ Kc κ g εh β ε rd ρ := by
  rw [wilsonComplexBound]
  linarith [wilsonOldRegionTerm_nonneg (C := C) (P := P) (n := n) (g := g) hC₀ hC₂₄ hκ hεh hε hρ,
    wilsonDecrementTerm_nonneg (C := C) (P := P) (n := n) (δ := δ) hC₀ hC₂₄ hKc hβ hε hrd,
    wilsonExpTerm_nonneg (C := C) (P := P) (n := n) (δ := δ) (g := g) hC₀]

/-- The last summand is at most `η_c`. -/
theorem wilsonExpTerm_le_wilsonComplexBound (hC₀ : 0 ≤ C₀) (hC₂₄ : 0 ≤ C₂₄) (hKc : 0 ≤ Kc)
    (hκ : 0 ≤ κ) (hεh : 0 ≤ εh) (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hrd : 0 ≤ rd) (hρ : 0 ≤ ρ) :
    wilsonExpTerm C P n C₀ δ g ≤ wilsonComplexBound C P n C₀ δ C₂₄ Kc κ g εh β ε rd ρ := by
  rw [wilsonComplexBound]
  linarith [wilsonOldRegionTerm_nonneg (C := C) (P := P) (n := n) (g := g) hC₀ hC₂₄ hκ hεh hε hρ,
    wilsonDecrementTerm_nonneg (C := C) (P := P) (n := n) (δ := δ) hC₀ hC₂₄ hKc hβ hε hrd,
    wilsonQuadraticTerm_nonneg (C := C) (P := P) (n := n) (g := g) hC₀ hKc hrd hρ]

/-- The first summand grows at least linearly in `C₀ ≥ 1`. -/
theorem mul_wilsonOldRegionTerm_one_le (hC₀ : 1 ≤ C₀) (hC₂₄ : 0 ≤ C₂₄) (hε : 0 ≤ ε)
    (hρ : 0 ≤ ρ) : C₀ * wilsonOldRegionTerm C P n 1 C₂₄ κ g εh ε ρ ≤
      wilsonOldRegionTerm C P n C₀ C₂₄ κ g εh ε ρ := by
  have hd := (P.δ'_pos n).le
  have hq' : 0 ≤ ∑ j ∈ Finset.Ico (P.oldOrder n) n, P.δ' j :=
    Finset.sum_nonneg fun j _ ↦ (P.δ'_pos j).le
  have hβh : wilsonOldPlaquetteBound C P n 1 C₂₄ κ εh ε ≤
      wilsonOldPlaquetteBound C P n C₀ C₂₄ κ εh ε := by
    unfold wilsonOldPlaquetteBound
    gcongr
  unfold wilsonOldRegionTerm
  rw [one_mul, ← mul_assoc, ← mul_assoc]
  gcongr

/-- `C₀η₁ ≤ η_c`, where `η₁` is the number `η_c` for the constant `1`, if `C₀ ≥ 1`.  The other
summands are linear in `C₀`. -/
theorem mul_wilsonComplexBound_one_le (hC₀ : 1 ≤ C₀) (hC₂₄ : 0 ≤ C₂₄) (hε : 0 ≤ ε)
    (hρ : 0 ≤ ρ) :
    C₀ * wilsonComplexBound C P n 1 δ C₂₄ Kc κ g εh β ε rd ρ ≤
      wilsonComplexBound C P n C₀ δ C₂₄ Kc κ g εh β ε rd ρ := by
  have h := mul_wilsonOldRegionTerm_one_le (C := C) (P := P) (n := n) (κ := κ) (g := g)
    (εh := εh) hC₀ hC₂₄ hε hρ
  rw [wilsonComplexBound, wilsonComplexBound, wilsonDecrementTerm, wilsonDecrementTerm,
    wilsonQuadraticTerm, wilsonQuadraticTerm, wilsonExpTerm, wilsonExpTerm]
  linear_combination h

end Summands

/-! ### The four terms at one coupling

Write `t = ĝ_n`, `x = log t⁻²`. We absorb fixed coefficients into `x` for large `x`.
Only the first term needs the separate powers `u = x^p₀`, `v = x^q₁`, `w = x^r`.
In the other terms a common power `y` of `x` suffices. -/

namespace AdmissibleConstants

/-- The old region term of Core `prop:wilson-local-complex`. The depth gives
`D = L^N ≥ u v w⁷ x`, so even after absorbing constants we have `x⁶ ≤ w³` to spare. -/
private theorem wilsonComplex_old_le {x t u v w D g C V κ E d s θ φ : ℝ}
    (hx : 1 ≤ x) (ht : 0 < t) (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : x ^ 2 ≤ w)
    (hD : u * v * w ^ 7 * x ≤ D) (hg : t ≤ g)
    (hC : 0 ≤ C) (hCx : C ≤ x) (hV : 0 ≤ V) (hVx : V ≤ x * w ^ 4)
    (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hE : 0 ≤ E) (hEx : E ≤ x * t * u)
    (hd : 0 ≤ d) (hdx : d ≤ x * t * u) (hs : 0 ≤ s) (hsx : s ≤ x ^ 2 * t * u)
    (hθ : 0 ≤ θ) (hθx : θ ≤ x * t * v) (hφ : 0 ≤ φ) (hφx : φ ≤ x * t * v) :
    C * (g ^ 2)⁻¹ * V * (((1 + κ) * E + C * (θ * D⁻¹ + d + s) + φ * D⁻¹) *
      (φ * D⁻¹) + d * (θ + φ) * D⁻¹) ≤ 8 / x := by
  have hx₀ := one_pos.trans_le hx
  have hw₁ := (one_le_pow₀ hx).trans hw
  have hD₀ : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hsmall (z : ℝ) (hz : z ≤ x * t * v) : z * D⁻¹ ≤ x * t * u := by
    calc z * D⁻¹ ≤ t := by
          rw [← div_eq_mul_inv, div_le_iff₀ hD₀]
          refine hz.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hD ht.le))
          calc x * t * v = t * (1 * v * 1 * x) := by ring
            _ ≤ _ := by gcongr; exact one_le_pow₀ hw₁
      _ ≤ x * t * u := (le_mul_of_one_le_left ht.le hx).trans
        (le_mul_of_one_le_right (by positivity) hu)
  have hxu : x * t * u ≤ x ^ 2 * t * u := by gcongr; exact le_self_pow₀ hx (by norm_num)
  have hβ : (1 + κ) * E + C * (θ * D⁻¹ + d + s) + φ * D⁻¹ ≤ 6 * x ^ 3 * t * u := by
    have hθ' := (hsmall θ hθx).trans hxu
    have hφ' := (hsmall φ hφx).trans hxu
    have hE' := hEx.trans hxu
    have hd' := hdx.trans hxu
    calc _ ≤ (1 + 1) * (x ^ 2 * t * u) +
            x * (x ^ 2 * t * u + x ^ 2 * t * u + x ^ 2 * t * u) + x ^ 2 * t * u := by
              gcongr (1 + ?_) * ?_ + ?_ * (?_ + ?_ + ?_) + ?_
      _ = 3 * (x ^ 2 * t * u) + 3 * x ^ 3 * t * u := by ring
      _ ≤ 3 * (x ^ 3 * t * u) + 3 * x ^ 3 * t * u := by gcongr; norm_num
      _ = _ := by ring
  have hd' : d ≤ x ^ 3 * t * u := hdx.trans (by gcongr; exact le_self_pow₀ hx (by norm_num))
  have hpow : x ^ 6 ≤ w ^ 3 := by
    rw [show 6 = 2 * 3 by norm_num, pow_mul]
    gcongr
  calc _ ≤ x * (t ^ 2)⁻¹ * (x * w ^ 4) *
          (6 * x ^ 3 * t * u * (x * t * v * D⁻¹) +
           x ^ 3 * t * u * (x * t * v + x * t * v) * D⁻¹) := by
            gcongr
    _ = 8 * x ^ 6 * (u * v * w ^ 4) / D := by field_simp; ring
    _ ≤ 8 * w ^ 3 * (u * v * w ^ 4) / (u * v * w ^ 7 * x) := by gcongr
    _ = 8 / x := by field_simp

/-- The change of coupling term of Core `prop:wilson-local-complex`. Both label sizes
are bounded by a power of the logarithm times `√t`. -/
private theorem wilsonComplex_decrement_le {t y C N β V E d a e s K B : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1) (hy : 1 ≤ y) (hCy : C ≤ y)
    (hN : 0 ≤ N) (hNy : N ≤ y) (hβ : 0 ≤ β) (hβy : β ≤ y) (hV : 0 ≤ V) (hVy : V ≤ y ^ 5)
    (hE : 0 ≤ E) (hEy : E ≤ y ^ 2 * t) (hd : 0 ≤ d) (hdy : d ≤ y ^ 2 * t)
    (ha : 0 ≤ a) (hay : a ≤ y) (he : 0 ≤ e) (het : e ≤ t ^ 3)
    (hs : 0 ≤ s) (hsy : s ≤ y ^ 3 * t) (hK : 0 ≤ K) (hKy : K ≤ y ^ 2)
    (hB : 0 ≤ B) (hBy : B ≤ y) :
    C * (N + 1) * β * V * N * (E + d + a * e + s + K * (B * √t)) *
      (E + d + a * e + s + K * (B * √t) + d) ≤ 60 * y ^ 15 * t := by
  have ht' : t ≤ √t := (Real.le_sqrt ht.le ht.le).2 (by nlinarith)
  have h3 : t ^ 3 ≤ √t :=
    (pow_le_of_le_one ht.le ht₁ (by norm_num : 3 ≠ 0)).trans ht'
  have h2 : y ^ 2 * t ≤ y ^ 3 * √t := by gcongr; norm_num
  have he' : a * e ≤ y ^ 3 * √t := by
    have ha' := hay.trans (le_self_pow₀ hy (by norm_num : 3 ≠ 0))
    exact mul_le_mul ha' (het.trans h3) he (by positivity)
  have hd' := hdy.trans h2
  have hl : E + d + a * e + s + K * (B * √t) ≤ 5 * y ^ 3 * √t := by
    calc _ ≤ y ^ 3 * √t + y ^ 3 * √t + y ^ 3 * √t + y ^ 3 * √t + y ^ 2 * (y * √t) := by
              have hE' := hEy.trans h2
              have hs' := hsy.trans (mul_le_mul_of_nonneg_left ht' (by positivity))
              gcongr
      _ = _ := by ring
  calc _ ≤ y * (y + y) * y * y ^ 5 * y * (5 * y ^ 3 * √t) * (5 * y ^ 3 * √t + y ^ 3 * √t) := by
            gcongr
    _ = 60 * y ^ 15 * (√t) ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt ht.le]

/-- The quadratic remainder of Core `prop:wilson-local-complex`. Two factors of `t` cancel
the inverse coupling squared, and `ρ / √t` leaves a factor `√t`. -/
private theorem wilsonComplex_quadratic_le {t y C V N K M g d ρ : ℝ}
    (ht : 0 < t) (hy : 1 ≤ y) (hg : t ≤ g) (hCy : C ≤ y)
    (hV : 0 ≤ V) (hVy : V ≤ y ^ 5) (hN : 0 ≤ N) (hNy : N ≤ y)
    (hK : 0 ≤ K) (hKy : K ≤ y ^ 2) (hM : 0 ≤ M) (hMy : M ≤ y)
    (hd : 0 ≤ d) (hdy : d ≤ y ^ 2 * t) (hρ : 0 ≤ ρ) (hρy : ρ ≤ y ^ 2 * t) :
    C * V * N * K ^ 2 * M * (g ^ 2)⁻¹ * d ^ 2 * ρ / √t ≤ y ^ 18 * √t := by
  calc _ ≤ y * y ^ 5 * y * (y ^ 2) ^ 2 * y * (t ^ 2)⁻¹ * (y ^ 2 * t) ^ 2 *
          (y ^ 2 * t) / √t := by gcongr
    _ = y ^ 18 * t / √t := by field_simp
    _ = _ := by rw [div_eq_iff (by positivity : √t ≠ 0), mul_assoc, Real.mul_self_sqrt ht.le]

/-- The exponential remainder `ω'` of Core `prop:wilson-local-complex`, once the exponential
is bounded by `t³`. -/
private theorem wilsonComplex_tail_le {t y C N g V e : ℝ}
    (ht : 0 < t) (hy : 1 ≤ y) (hg : t ≤ g) (hCy : C ≤ y)
    (hN : 0 ≤ N) (hNy : N ≤ y) (hV : 0 ≤ V) (hVy : V ≤ y ^ 5)
    (he : 0 ≤ e) (het : e ≤ t ^ 3) :
    C * (N + 1) * (g ^ 2)⁻¹ * V * e ≤ 2 * y ^ 7 * t := by
  calc _ ≤ y * (y + y) * (t ^ 2)⁻¹ * y ^ 5 * t ^ 3 := by gcongr
    _ = _ := by field_simp; ring

/-- The four estimates together, with the sum of the stage thresholds bounded using
`n - h ≤ N ≤ x` (Core, `prop:wilson-local-complex`, "The size of `η_c`"). -/
private theorem wilsonComplexBound_le {C : CubeSystem} {P : ROperationParams} {n : ℕ}
    {C₀ δ C₂₄ Kc κ g E β ε ρ t x u v w y : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1) (hg : t ≤ g) (hx : 1 ≤ x) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hw : x ^ 2 ≤ w) (hxy : x ≤ y) (huy : u ≤ y) (hvy : v ≤ y) (hwy : w ≤ y)
    (hD : u * v * w ^ 7 * x ≤ (C.L : ℝ) ^ P.depth) (hN : (P.depth : ℝ) ≤ x)
    (hV : (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4 ≤ x * w ^ 4)
    (hVn : (C.L * C.M * C.R n : ℝ) ^ 4 ≤ x * w ^ 4)
    (he : Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))) ≤ t ^ 3)
    (hC₀ : 0 ≤ C₀) (hC : C₀ ≤ x) (hC₂₄ : 0 ≤ C₂₄) (hKc : 1 ≤ Kc)
    (hK : Kc ^ (P.depth + 1) ≤ y ^ 2) (hB : 1 + C₂₄ * (C.M : ℝ) ^ 7 ≤ y)
    (hM : (C.M : ℝ) ^ 14 ≤ y) (ha : P.aStar ≤ y) (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    (hE : 0 ≤ E) (hEx : E ≤ x * t * u)
    (hd : ∀ j, P.oldOrder n ≤ j → j ≤ n → P.δ' j ≤ x * t * u)
    (hβ : 0 ≤ β) (hβy : β ≤ y) (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (hεx : (C.M : ℝ) ^ 7 * ε ≤ x * t * v) (hρx : ρ ≤ x * t * v)
    (hθ : C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ x * t * v)
    (hφ : C₂₄ * (C.M : ℝ) ^ 7 * ρ ≤ x * t * v) :
    wilsonComplexBound C P n C₀ δ C₂₄ Kc κ g E β ε √t ρ ≤
      8 / x + 60 * y ^ 15 * t + y ^ 18 * √t + 2 * y ^ 7 * t := by
  have hy := hx.trans hxy
  have hw₁ := (one_le_pow₀ hx).trans hw
  have hd₀ := (P.δ'_pos n).le
  have hdx := hd n (P.oldOrder_le n) le_rfl
  have hs : 0 ≤ ∑ j ∈ Finset.Ico (P.oldOrder n) n, P.δ' j :=
    Finset.sum_nonneg fun j _ ↦ (P.δ'_pos j).le
  have hsx : ∑ j ∈ Finset.Ico (P.oldOrder n) n, P.δ' j ≤ x ^ 2 * t * u := by
    refine (Finset.sum_le_card_nsmul _ _ (x * t * u) fun j hj ↦
      hd j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2.le).trans ?_
    rw [Nat.card_Ico, nsmul_eq_mul, OperationParams.oldOrder]
    have hcard : ((n - (n - P.depth) : ℕ) : ℝ) ≤ P.depth := by
      exact_mod_cast (by omega : n - (n - P.depth) ≤ P.depth)
    calc _ ≤ x * (x * t * u) := mul_le_mul_of_nonneg_right (hcard.trans hN) (by positivity)
      _ = _ := by ring
  have hvol : x * w ^ 4 ≤ y ^ 5 := by rw [pow_succ' y 4]; gcongr
  have hscale {z : ℝ} (hz : 1 ≤ z) (hzy : z ≤ y) : x * t * z ≤ y ^ 2 * t := by
    calc _ ≤ y * t * y := by gcongr
      _ = _ := by ring
  have hsy : x ^ 2 * t * u ≤ y ^ 3 * t := by
    calc _ ≤ y ^ 2 * t * y := by gcongr
      _ = _ := by ring
  have hCy := hC.trans hxy
  have hNy := hN.trans hxy
  have hdy := hdx.trans (hscale hu huy)
  rw [wilsonComplexBound, wilsonOldRegionTerm, wilsonDecrementTerm, wilsonQuadraticTerm,
    wilsonExpTerm, show 2 * P.depth + 2 = (P.depth + 1) * 2 by omega, pow_mul]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · exact wilsonComplex_old_le hx ht hu hv hw hD hg hC₀ hC (by positivity) hV hκ hκ₁
      hE hEx hd₀ hdx hs hsx (by positivity) hθ (by positivity) hφ
  · exact wilsonComplex_decrement_le ht ht₁ hy hCy (by positivity) hNy hβ hβy
      (by positivity) (hVn.trans hvol) (by positivity) (hεx.trans (hscale hv hvy)) hd₀ hdy
      P.aStar_pos.le ha (by positivity) he hs (hsx.trans hsy) (by positivity) hK (by positivity) hB
  · exact wilsonComplex_quadratic_le ht hy hg hCy (by positivity) (hVn.trans hvol)
      (by positivity) hNy (by positivity) hK (by positivity) hM hd₀ hdy hρ
      (hρx.trans (hscale hv hvy))
  · exact wilsonComplex_tail_le ht hy hg hCy (by positivity) hNy (by positivity)
      (hV.trans hvol) (by positivity) he

/-- The majorant from the four terms tends to zero for every fixed exponent `s`
(Core, `prop:wilson-local-complex`). Square the third term to use the same threshold limit. -/
private theorem eventually_wilsonComplex_majorant_le (s : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x : ℝ, x = Real.log (t ^ (-2 : ℤ)) →
      8 / x + 60 * (x ^ s) ^ 15 * t + (x ^ s) ^ 18 * √t + 2 * (x ^ s) ^ 7 * t ≤ η := by
  have hη₄ : 0 < η / 4 := by positivity
  have hthr (c : ℝ) (j : ℕ) {b : ℝ} (hb : 0 < b) :=
    (tendsto_couplingThreshold c (s * j)).eventually (ge_mem_nhds hb)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    (Real.tendsto_log_zpow_nhdsGT_zero_atTop (n := -2) (by norm_num)).eventually_ge_atTop
      (8 / (η / 4)), hthr 60 15 hη₄, hthr 1 36 (pow_pos hη₄ 2), hthr 2 7 hη₄]
    with t ht h₁ h₂ h₃ h₄ x hx
  have hx₀ : 0 < x := hx.symm ▸ Real.log_zpow_neg_two_pos ht.1 ht.2
  rw [← hx, div_le_iff₀ hη₄, mul_comm] at h₁
  have h₁ := (div_le_iff₀ hx₀).2 h₁
  simp only [couplingThreshold, ← hx, Real.rpow_mul_natCast hx₀.le] at h₂ h₃ h₄
  have h : (x ^ s) ^ 18 * √t ≤ η / 4 := by
    apply (sq_le_sq₀ (by positivity) hη₄.le).1
    rw [mul_pow, Real.sq_sqrt ht.1.le, ← pow_mul, mul_comm]
    simpa using h₃
  linarith

end AdmissibleConstants

/-! ### The limit -/

/-- **`η_c` tends to zero with `γ`** (Core, `prop:wilson-local-complex`, the last clause and "The
size of `η_c`").  For constants `a` of an admissible system, `L`, `M`, `a_⋆`, constants `C₀`, `δ`,
`C₂₄`, `K_⋄` of `η_c`, numbers `A`, `b` and a bound `η > 0` there is `γ₀ > 0`, such that `η_c ≤ η`
at every order of every admissible system with `ĝ_k ≤ γ₀`, for `ε ≤ A α_{0,n}`, `ρ_c ≤ A α_{1,n}`
and decrements of at most `b`.

The proposition allows every `ε ≤ r_⋄` and `ρ_c ≤ ¼r_⋄`, and at these the first and the third term
do not tend to zero, so the Core's clause "`η_c` tends to zero with `γ`" holds only at the sizes
which are asked here.  The Core estimates `η_c` at these, the sizes of the pairs: "By the depth of
Definition (admissible), `L^{-N} ≤ ℓ_n^{-(p₀+q₁+7r+1)}`, so that the first term of `η_c` is at most
`C M^{14} ℓ_n^{p₀+q₁+4r+2} L^{-N} ≤ C M^{14} ℓ_n^{-3r+1}`, `ε_h`, `δ'_j`, and `ρ_c` being `ĝ` times
powers of the logarithm; the second carries no factor `g_n^{-2}` and is `ĝ_n` times a power of
`ℓ_n`; and the third is `ĝ_n^{1/2}` times a power of `ℓ_n`, `K_⋄^{N+1}` being a power of `ℓ_n`."
The radii `α_{0,n}`, `α_{1,n}` are these sizes.  The conditions `0 ≤ p₀` and `0 ≤ q₀ ≤ q₁` are those
of `eq:chain-exponents` which the estimate uses. -/
theorem AdmissibleConstants.exists_wilsonComplexBound_le (a : AdmissibleConstants)
    (hp₀ : 0 ≤ a.p₀) (hq₀ : 0 ≤ a.q₀) (hq : a.q₀ ≤ a.q₁) {L : ℕ} (hL : 1 < L) (M : ℕ)
    {C₀ δ C₂₄ Kc : ℝ} (hC₀ : 0 ≤ C₀) (hδ : 0 < δ) (hC₂₄ : 0 ≤ C₂₄) (hKc : 1 ≤ Kc) (aStar : ℝ)
    {A b η : ℝ} (hη : 0 < η) :
    ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → S.L = L → S.M = M →
      ĝ S.k ≤ γ₀ → ∀ P : ROperationParams, P.aStar = aStar → ∀ n ≤ S.k,
      P.oldOrder n < n → P.depth = S.depth a ĝ n →
      (∀ j, P.oldOrder n ≤ j → j ≤ n → P.δ' j = a.opThreshold ĝ j) →
      ∀ {β ε ρ : ℝ}, 0 ≤ β → β ≤ b → 0 ≤ ε → ε ≤ A * S.α₀ n → 0 ≤ ρ → ρ ≤ A * S.α₁ n →
      wilsonComplexBound S.toCubeSystem P n C₀ δ C₂₄ Kc S.κs (S.coupling n) (S.ε (P.oldOrder n))
        β ε √(ĝ n) ρ ≤ η := by
  have hr := a.two_le_r
  have hq₁ := hq₀.trans hq
  obtain ⟨s, hs, hpow⟩ := a.exists_eventually_pow_depth_succ_le hL hKc
  unfold AdmissibleConstants.depthExponent at hs
  have hlarge : ∀ᶠ x : ℝ in atTop, (1 ≤ x ∧ C₀ ≤ x ∧ aStar ≤ x ∧ b ≤ x) ∧
      (a.A₀ ≤ x ∧ a.A₁ ≤ x ∧ (L * (M : ℝ) * (L * (L : ℝ))) ^ 4 ≤ x ∧
      (M : ℝ) ^ 14 ≤ x ∧ 1 + C₂₄ * (M : ℝ) ^ 7 ≤ x) ∧
      (M : ℝ) ^ 7 * A * a.Cα₀ ≤ x ∧ A * a.Cα₁ ≤ x ∧
      C₂₄ * (M : ℝ) ^ 7 * A * a.Cα₀ ≤ x ∧ C₂₄ * (M : ℝ) ^ 7 * A * a.Cα₁ ≤ x := by
    simp only [eventually_and, eventually_ge_atTop, and_self]
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 ∧ t ≤ Real.exp (-a.p₀) ∧ t ≤ Real.exp (-a.p₁) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, Ioo_mem_nhdsGT (Real.exp_pos (-a.p₀)),
      Ioo_mem_nhdsGT (Real.exp_pos (-a.p₁))] with t h h₀ h₁ using ⟨h.2, h₀.2.le, h₁.2.le⟩
  have hlim := AdmissibleConstants.eventually_wilsonComplex_majorant_le s hη
  have hexp := eventually_mul_exp_le_couplingThreshold 1 0 one_pos
    (by positivity : 0 < δ / 3) (one_lt_two.trans_le hr)
  obtain ⟨γ₀, hγ₀, hR, hN, hK, hx, ht⟩ := (eventually_mem_nhdsWithin.and
    ((a.eventually_R_oldOrder_succ_le_mul hL).and ((a.eventually_mul_depth_le_rpow hL 1 one_pos).and
      (hpow.and ((a.eventually_forall_log_ref hlarge).and
        (a.eventually_forall_ref (hsmall.and (hlim.and hexp)))))))).exists
  refine ⟨γ₀, hγ₀, fun S ĝ hS hSL hSM hg P hPa n hn hold hdep hd β ε ρ hβ hβb hε hεA hρ hρA ↦ ?_⟩
  obtain ⟨⟨ht₁, ht₀, htₚ⟩, hη', he⟩ := ht hS hg n hn
  obtain ⟨⟨hx, hC, ha, hb⟩, ⟨hA₀, hA₁, hV, hM, hB⟩, hεx, hρx, hθ, hφ⟩ := hx hS hg n hn
  set x := Real.log (ĝ n ^ (-2 : ℤ))
  have hx₀ := one_pos.trans_le hx
  have ht := hS.ref_pos hn
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left (hε.trans hεA) (S.α₀_pos n hn)
  have hN := hN hS hg hSL n hn
  rw [one_mul, Real.rpow_one, ← hdep] at hN
  have hxy := Real.self_le_rpow_of_one_le hx (show 1 ≤ s by linarith)
  have hKpow := hK hS hg hSL n hn
  rw [← hdep] at hKpow
  -- The lower depth estimate cancels the powers of the two thresholds.
  have hD : x ^ a.p₀ * x ^ a.q₁ * (x ^ a.r) ^ 7 * x ≤ (S.L : ℝ) ^ P.depth := by
    have h := CubeSystem.zpow_neg_depthPrime_le (C := S.toCubeSystem) (a := a) (ĝ := ĝ) (j := n)
      (CubeSystem.exists_zpow_neg_le _ _ hx₀)
    rw [← Real.rpow_mul_natCast hx₀.le, Nat.cast_ofNat, mul_comm a.r,
      ← Real.rpow_add hx₀, ← Real.rpow_add hx₀, ← Real.rpow_add_one hx₀.ne', hdep]
    exact ((CubeSystem.zpow_neg_le_rpow_neg_iff hx₀).1 h).trans
      (pow_le_pow_right₀ (by exact_mod_cast S.L_pos) CubeSystem.depthPrime_le_depth)
  have hw : x ^ 2 ≤ x ^ a.r := by
    rw [← Real.rpow_natCast, Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le hx hr
  have hRn := hS.R_le_mul_log_rpow hn ((one_le_pow₀ hx).trans hw)
  have hR' := hR hS hg hSL n hn (by rwa [← hdep])
  rw [← hdep] at hR'
  have hvol (i : ℕ) (hi : S.R i ≤ S.L * S.R n) :
      (S.L * S.M * S.R i : ℝ) ^ 4 ≤ x * (x ^ a.r) ^ 4 := by
    have hi' : (S.R i : ℝ) ≤ S.L * (S.R n : ℝ) := by exact_mod_cast hi
    calc _ ≤ (S.L * S.M * (S.L * (S.L * x ^ a.r))) ^ 4 := by
            gcongr
            exact hi'.trans (by gcongr)
      _ = (S.L * S.M * (S.L * (S.L : ℝ))) ^ 4 * (x ^ a.r) ^ 4 := by ring
      _ ≤ _ := by rw [hSL, hSM]; gcongr
  have hexp : Real.exp (-(δ * (S.L * S.M * S.R (P.oldOrder n + 1)))) ≤ ĝ n ^ 3 := by
    have hLM : (1 : ℝ) ≤ S.L * (S.M : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (mul_ne_zero S.L_pos.ne' (pow_pos S.L_pos _).ne')
    have hlow : x ^ a.r ≤ (S.R (P.oldOrder n + 1) : ℝ) :=
      (Real.rpow_le_rpow hx₀.le (hS.log_ref_anti hold hn) (by linarith)).trans
        (hS.log_rpow_le_R ((Nat.succ_le_of_lt hold).trans hn))
    have h := he _ (hlow.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hLM))
    rw [couplingThreshold, Real.rpow_zero, one_mul, one_mul, mul_one] at h
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (Real.exp_pos _).le h 3)
    rw [← Real.exp_nat_mul]
    ring_nf
  -- All stages in the sum are at or below n.
  have hthr {c p : ℝ} (hc : 0 ≤ c) (hcx : c ≤ x) (hp : p ≤ a.p₀)
      (htp : ĝ n ≤ Real.exp (-p)) {j : ℕ} (hj : j ≤ n) :
      couplingThreshold c p (ĝ j) ≤ x * ĝ n * x ^ a.p₀ := by
    refine (couplingThreshold_le_couplingThreshold hc (hS.ref_pos (hj.trans hn))
      (hS.ref_mono hj hn) ht₁ htp).trans ?_
    unfold couplingThreshold
    gcongr
  have hε' : ε ≤ A * (a.Cα₀ * ĝ n * x ^ a.q₁) := by
    rw [hS.α₀_eq n hn, couplingThreshold] at hεA
    have := a.Cα₀_pos
    exact hεA.trans (mul_le_mul_of_nonneg_left (by gcongr) hA)
  rw [hS.α₁_eq n hn, couplingThreshold] at hρA
  have hrad {z c d : ℝ} (hz : z ≤ A * (c * ĝ n * x ^ a.q₁)) (hd : 0 ≤ d)
      (hle : d * A * c ≤ x) : d * z ≤ x * ĝ n * x ^ a.q₁ := by
    refine (mul_le_mul_of_nonneg_left hz hd).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
    gcongr
  refine le_trans (AdmissibleConstants.wilsonComplexBound_le (C := S.toCubeSystem) (P := P)
    (n := n) ht ht₁.le (hS.ref_le_coupling n hn) hx (Real.one_le_rpow hx hp₀)
    (Real.one_le_rpow hx hq₁) hw hxy (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
    (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
    (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) hD hN (hvol _ hR')
    (hvol n (Nat.le_mul_of_pos_left _ S.L_pos)) hexp hC₀ hC hC₂₄ hKc hKpow
    (by rw [hSM]; exact hB.trans hxy) (by rw [hSM]; exact hM.trans hxy)
    (by rw [hPa]; exact ha.trans hxy) S.κs_pos.le S.κs_le_one
    (S.ε_pos _ (hold.le.trans hn)).le ?_ ?_ hβ (hβb.trans (hb.trans hxy)) hε hρ ?_ ?_ ?_ ?_)
    (hη' x rfl)
  · rw [hS.ε_eq _ (hold.le.trans hn)]
    exact hthr a.A₀_pos.le hA₀ le_rfl ht₀ hold.le
  · intro j hj hjn
    rw [hd j hj hjn]
    exact hthr a.A₁_pos.le hA₁ a.p₁_lt_p₀.le htₚ hjn
  · rw [hSM]
    exact hrad hε' (by positivity) hεx
  · simpa using hrad (d := 1) hρA zero_le_one (by simpa using hρx)
  · rw [hSM]
    exact hrad hε' (by positivity) hθ
  · rw [hSM]
    exact hrad hρA (by positivity) hφ

end CoreLean.WilsonLoop
