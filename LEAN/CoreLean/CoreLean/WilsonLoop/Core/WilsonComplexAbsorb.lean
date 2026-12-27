module

public import CoreLean.WilsonLoop.Core.BoxShellCount
public import CoreLean.WilsonLoop.Core.LastTestsSmall
public import CoreLean.WilsonLoop.Core.OldRegionLabelAction
public import CoreLean.WilsonLoop.Core.WilsonComplexSmall
public import CoreLean.WilsonLoop.Core.WilsonLocalComplexOrders

/-!
# The terms of the steps in the bound `η_c` — `prop:wilson-local-complex`

The steps of the proof of `prop:wilson-local-complex` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) give bounds in their own numbers.  Here each is absorbed
in `η_c` (`wilsonComplexBound`) under the conditions of smallness `IsWilsonComplexSmall`, with a
factor that depends on the constants of the step only.  All the statements are inequalities between
real numbers.

## Main statements

In the namespace `CoreLean.WilsonLoop.IsWilsonComplexSmall`, with `η₁` the number `η_c` for the
constant `C₀ = 1`:

* `labelAction_le`, `boxAction_le`: Step A, for the label and for the box.
* `wilsonFarBound_le`: (B0) and (B1)(ii).
* `lumpedActionBoundOn_le`: the number `S`; `decrement_le_bound`, `quadratic_le`: its uses with the
  change of the coupling, and in (B2).
* `collar_le`: the outer collar.

`mul_wilsonComplexBound_one_le`: `C₀η₁ ≤ η_c` for `C₀ ≥ 1`.

## References

* Core, `prop:wilson-local-complex` (the end of Step A, (B0)–(B2)), `cor:label-data-orders`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

variable {C : CubeSystem} {P : ROperationParams} {n : ℕ}
  {δ C₂₄ Kc c g εh rd κ β ε ρ : ℝ}

/-- `labelMoveSize` increases with `K_⋄` and with the radius. -/
theorem labelMoveSize_mono {Kc' rd' : ℝ} (hKc : 0 ≤ Kc) (hK : Kc ≤ Kc') (hC₂₄ : 0 ≤ C₂₄)
    (hrd : 0 ≤ rd) (h : rd ≤ rd') :
    labelMoveSize C P.toOperationParams Kc C₂₄ rd ≤
      labelMoveSize C P.toOperationParams Kc' C₂₄ rd' := by
  have := hKc.trans hK
  unfold labelMoveSize
  gcongr

theorem labelMoveSize_nonneg (hKc : 0 ≤ Kc) (hC₂₄ : 0 ≤ C₂₄) (hrd : 0 ≤ rd) :
    0 ≤ labelMoveSize C P.toOperationParams Kc C₂₄ rd := by
  unfold labelMoveSize
  positivity

/-! ### The four terms of `η_c` -/

/-- **The four terms of `η_c` for the constant `C₀ = 1`** are at most `η_c`, if the numbers are
nonnegative; the first one is written as two. -/
theorem le_wilsonComplexBound_one (hC₂₄ : 0 ≤ C₂₄) (hKc : 0 ≤ Kc) (hκ : 0 ≤ κ) (hεh : 0 ≤ εh)
    (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hrd : 0 ≤ rd) (hρ : 0 ≤ ρ) :
    (g ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4 *
        ((wilsonOldPlaquetteBound C P n 1 C₂₄ κ εh ε +
          C₂₄ * (C.M : ℝ) ^ 7 * ρ * ((C.L : ℝ) ^ P.depth)⁻¹) *
            (C₂₄ * (C.M : ℝ) ^ 7 * ρ * ((C.L : ℝ) ^ P.depth)⁻¹) +
          P.δ' n * (C₂₄ * (C.M : ℝ) ^ 7 * ε + C₂₄ * (C.M : ℝ) ^ 7 * ρ) *
            ((C.L : ℝ) ^ P.depth)⁻¹) ≤ wilsonComplexBound C P n 1 δ C₂₄ Kc κ g εh β ε rd ρ ∧
      (P.depth + 1) * β * (C.L * C.M * C.R n : ℝ) ^ 4 * P.depth *
        labelMoveSize C P.toOperationParams Kc C₂₄ rd ^ 2 ≤
          wilsonComplexBound C P n 1 δ C₂₄ Kc κ g εh β ε rd ρ ∧
      (C.L * C.M * C.R n : ℝ) ^ 4 * P.depth * Kc ^ (2 * P.depth + 2) * (C.M : ℝ) ^ 14 *
        (g ^ 2)⁻¹ * P.δ' n ^ 2 * ρ / rd ≤ wilsonComplexBound C P n 1 δ C₂₄ Kc κ g εh β ε rd ρ ∧
      (P.depth + 1) * (g ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4 *
        Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))) ≤
          wilsonComplexBound C P n 1 δ C₂₄ Kc κ g εh β ε rd ρ := by
  have hd := (P.δ'_pos n).le
  have hs := Label.labelDataSize_nonneg (C := C) (P := P) (n := n) (δ := δ) hε
  have hb₀ := labelMoveSize_nonneg (C := C) (P := P) hKc hC₂₄ hrd
  have hq' : 0 ≤ ∑ j ∈ Ico (P.oldOrder n) n, P.δ' j := sum_nonneg fun j _ ↦ (P.δ'_pos j).le
  have hβh : 0 ≤ wilsonOldPlaquetteBound C P n 1 C₂₄ κ εh ε := by
    unfold wilsonOldPlaquetteBound
    positivity
  obtain ⟨s, hs'⟩ : ∃ s, s = Label.labelDataSize C P n δ ε := ⟨_, rfl⟩
  obtain ⟨b₀, hb₀'⟩ : ∃ b₀, b₀ = labelMoveSize C P.toOperationParams Kc C₂₄ rd := ⟨_, rfl⟩
  rw [← hs'] at hs
  rw [← hb₀'] at hb₀ ⊢
  have h₂ : (P.depth + 1) * β * (C.L * C.M * C.R n : ℝ) ^ 4 * P.depth * b₀ ^ 2 ≤
      (P.depth + 1) * β * (C.L * C.M * C.R n : ℝ) ^ 4 * P.depth * (s + b₀) * (s + b₀ + P.δ' n) := by
    rw [mul_assoc _ (s + b₀), sq]
    gcongr <;> linarith
  simp only [wilsonComplexBound, one_mul, ← hs', ← hb₀']
  have p₁ : 0 ≤ (g ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4 *
      ((wilsonOldPlaquetteBound C P n 1 C₂₄ κ εh ε +
        C₂₄ * (C.M : ℝ) ^ 7 * ρ * ((C.L : ℝ) ^ P.depth)⁻¹) *
          (C₂₄ * (C.M : ℝ) ^ 7 * ρ * ((C.L : ℝ) ^ P.depth)⁻¹) +
        P.δ' n * (C₂₄ * (C.M : ℝ) ^ 7 * ε + C₂₄ * (C.M : ℝ) ^ 7 * ρ) *
          ((C.L : ℝ) ^ P.depth)⁻¹) := by positivity
  have p₂ : 0 ≤ (P.depth + 1) * β * (C.L * C.M * C.R n : ℝ) ^ 4 * P.depth * (s + b₀) *
      (s + b₀ + P.δ' n) := by positivity
  have p₃ : 0 ≤ (C.L * C.M * C.R n : ℝ) ^ 4 * P.depth * Kc ^ (2 * P.depth + 2) *
      (C.M : ℝ) ^ 14 * (g ^ 2)⁻¹ * P.δ' n ^ 2 * ρ / rd := by positivity
  have p₄ : 0 ≤ (P.depth + 1) * (g ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4 *
      Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))) := by positivity
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- `C₀η₁ ≤ η_c`, where `η₁` is the number `η_c` for the constant `1`, if `C₀ ≥ 1`. -/
theorem mul_wilsonComplexBound_one_le {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hC₂₄ : 0 ≤ C₂₄) (hε : 0 ≤ ε)
    (hρ : 0 ≤ ρ) :
    C₀ * wilsonComplexBound C P n 1 δ C₂₄ Kc κ g εh β ε rd ρ ≤
      wilsonComplexBound C P n C₀ δ C₂₄ Kc κ g εh β ε rd ρ := by
  have hd := (P.δ'_pos n).le
  have hq' : 0 ≤ ∑ j ∈ Ico (P.oldOrder n) n, P.δ' j := sum_nonneg fun j _ ↦ (P.δ'_pos j).le
  have hβh : wilsonOldPlaquetteBound C P n 1 C₂₄ κ εh ε ≤
      wilsonOldPlaquetteBound C P n C₀ C₂₄ κ εh ε := by
    unfold wilsonOldPlaquetteBound
    gcongr
  have h : C₀ * (g ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4 *
      ((wilsonOldPlaquetteBound C P n 1 C₂₄ κ εh ε +
          C₂₄ * (C.M : ℝ) ^ 7 * ρ * ((C.L : ℝ) ^ P.depth)⁻¹) *
          (C₂₄ * (C.M : ℝ) ^ 7 * ρ * ((C.L : ℝ) ^ P.depth)⁻¹) +
        P.δ' n * (C₂₄ * (C.M : ℝ) ^ 7 * ε + C₂₄ * (C.M : ℝ) ^ 7 * ρ) *
          ((C.L : ℝ) ^ P.depth)⁻¹) ≤
      C₀ * (g ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4 *
      ((wilsonOldPlaquetteBound C P n C₀ C₂₄ κ εh ε +
          C₂₄ * (C.M : ℝ) ^ 7 * ρ * ((C.L : ℝ) ^ P.depth)⁻¹) *
          (C₂₄ * (C.M : ℝ) ^ 7 * ρ * ((C.L : ℝ) ^ P.depth)⁻¹) +
        P.δ' n * (C₂₄ * (C.M : ℝ) ^ 7 * ε + C₂₄ * (C.M : ℝ) ^ 7 * ρ) *
          ((C.L : ℝ) ^ P.depth)⁻¹) := by gcongr
  rw [wilsonComplexBound, wilsonComplexBound]
  linear_combination h

/-! ### The numbers of the steps -/

/-- The absorption of Step A as an inequality between numbers: `r`, `r₁` are the bounds of the
rows, `p = ϑ_cL^{-N}`, `B = β_h`, `E = e^{-δT}`, `V = T⁴`, `Γ = g_n⁻²`. -/
private theorem labelAction_aux {Γ V E p B r r₁ u w q C₁ D m e η : ℝ} (hΓ : 0 ≤ Γ) (hV : 0 ≤ V)
    (hE : 0 ≤ E) (hp : 0 ≤ p) (hp₁ : p ≤ 1) (he : 0 ≤ e) (heB : e ≤ B) (hr : 0 ≤ r)
    (hC₁ : 1 ≤ C₁) (hD : 0 ≤ D) (hm : 0 ≤ m) (hrp : r ≤ 2 * C₁ * p) (hr₁ : r₁ ≤ 2 * C₁)
    (huB : u ≤ B + E) (hw : w ≤ Γ * e) (hq₀ : 0 ≤ q) (hq' : q ≤ D * m * Γ * V)
    (h₁ : Γ * V * ((B + p) * p) ≤ η) (h₄ : (m + 1) * Γ * V * E ≤ η) :
    V * (Γ * ((u + r) * r + E * r₁) + w * r) + E * r * q ≤ 2 * C₁ * (2 * C₁ + 3 + D) * η := by
  have hB : 0 ≤ B := he.trans heB
  have hC₁₀ : 0 ≤ C₁ := by linarith
  have h₄' : Γ * V * E ≤ η := le_trans (by nlinarith [mul_nonneg (mul_nonneg hΓ hV) hE]) h₄
  have h₄'' : m * Γ * V * E ≤ η := le_trans (by nlinarith [mul_nonneg (mul_nonneg hΓ hV) hE]) h₄
  have a₁ : (u + r) * r ≤ 4 * C₁ ^ 2 * ((B + p) * p) + 2 * C₁ * E := by
    calc (u + r) * r ≤ (B + E + 2 * C₁ * p) * (2 * C₁ * p) := by gcongr
      _ = 2 * C₁ * (B * p) + 2 * C₁ * E * p + 4 * C₁ ^ 2 * (p * p) := by ring
      _ ≤ 4 * C₁ ^ 2 * (B * p) + 2 * C₁ * E * 1 + 4 * C₁ ^ 2 * (p * p) := by
          gcongr
          · norm_num
          · exact le_self_pow₀ hC₁ two_ne_zero
      _ = _ := by ring
  have a₂ : w * r ≤ 2 * C₁ * (Γ * ((B + p) * p)) := by
    calc w * r ≤ Γ * e * (2 * C₁ * p) := by gcongr
      _ = 2 * C₁ * (Γ * (e * p)) := by ring
      _ ≤ _ := by
          gcongr
          linarith
  have a₃ : E * r * q ≤ 2 * C₁ * D * (m * Γ * V * E) := by
    calc E * r * q ≤ E * (2 * C₁ * 1) * (D * m * Γ * V) := by
          gcongr
          exact hrp.trans (by gcongr)
      _ = _ := by ring
  calc _ ≤ V * (Γ * (4 * C₁ ^ 2 * ((B + p) * p) + 2 * C₁ * E + E * (2 * C₁)) +
        2 * C₁ * (Γ * ((B + p) * p))) + 2 * C₁ * D * (m * Γ * V * E) := by gcongr
    _ = (4 * C₁ ^ 2 + 2 * C₁) * (Γ * V * ((B + p) * p)) + 4 * C₁ * (Γ * V * E) +
        2 * C₁ * D * (m * Γ * V * E) := by ring
    _ ≤ (4 * C₁ ^ 2 + 2 * C₁) * η + 4 * C₁ * η + 2 * C₁ * D * η := by gcongr
    _ = _ := by ring

/-- **The number `ω'` of the steps (B0) and (B1)(ii)** (Core, `prop:wilson-local-complex`), without
the factor `g_n⁻²`: `C T⁴Ne^{-δT}`, `T = LMR_{h+1}`. -/
def wilsonFarBound (C : CubeSystem) (P : OperationParams) (n : ℕ) (C₀ δ : ℝ) : ℝ :=
  C₀ * ((C.L * C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth *
    Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))))

namespace IsWilsonComplexSmall

variable {δ₁ Kc₁ C₀ C₁ : ℝ}

section

variable (h : IsWilsonComplexSmall C P n δ C₂₄ Kc c β g εh rd) (hc : c ≤ 1)
  (hC₂₄ : 1 ≤ C₂₄) (hKc : 1 ≤ Kc) (hκ : 0 ≤ κ) (hεh : 0 ≤ εh) (hβ : 0 ≤ β)
  (hε : 0 ≤ ε) (hrd : 0 < rd) (hρ : 0 ≤ ρ) (hρrd : ρ ≤ rd)

include h hc hC₂₄ hKc hρ hρrd hrd in
/-- `ϑ_c ≤ b₀ ≤ 1`. -/
theorem mul_le_one : C₂₄ * (C.M : ℝ) ^ 7 * ρ ≤ 1 := by
  have hq : 0 ≤ C₂₄ * (C.M : ℝ) ^ 7 := by positivity
  calc _ ≤ (1 + C₂₄ * (C.M : ℝ) ^ 7) * rd := by gcongr; linarith
    _ ≤ _ := le_labelMoveSize (C := C) (P := P.toOperationParams) hKc (by linarith) hrd.le
    _ ≤ 1 := h.move_le.trans hc

include h hC₂₄ hρ hrd in
/-- **The rows of `prop:wilson-local-complex`, Step 1, are at most `2C₁ϑ_cL^{-N}`** (Core, the last
sentence of Step A, "and the term `ω_⋄ρ_c`"), as `ω_⋄ρ_c ≤ ϑ_cL^{-N}`. -/
theorem labelRowBound_le (hC₁ : 0 ≤ C₁) (hKc₁ : 0 ≤ Kc₁) (hK : Kc₁ ≤ Kc) {y : ℝ} (hy : 0 ≤ y)
    (hyd : y ≤ P.δ' n) :
    labelRowBound C P.toOperationParams C₁ C₂₄ Kc₁ rd ρ y ((C.L : ℝ) ^ P.depth)⁻¹ ≤
      2 * C₁ * (C₂₄ * (C.M : ℝ) ^ 7 * ρ * ((C.L : ℝ) ^ P.depth)⁻¹) := by
  have hM : (1 : ℝ) ≤ (C.M : ℝ) ^ 7 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  have hKc₀ : 0 ≤ Kc := hKc₁.trans hK
  have h₁ : Kc₁ ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * ρ) * (y / rd) ≤
      C₂₄ * (C.M : ℝ) ^ 7 * ρ * ((C.L : ℝ) ^ P.depth)⁻¹ := by
    calc _ ≤ Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * ρ) * (P.δ' n / rd) := by gcongr
      _ = labelMoveSize C P.toOperationParams Kc C₂₄ (P.δ' n) * (ρ / rd) := by
          rw [labelMoveSize]
          ring
      _ ≤ rd * ((C.L : ℝ) ^ P.depth)⁻¹ * (ρ / rd) := by
          gcongr
          exact h.move_δ'_le
      _ = 1 * ρ * ((C.L : ℝ) ^ P.depth)⁻¹ := by field_simp
      _ ≤ _ := by
          gcongr
          exact one_le_mul_of_one_le_of_one_le hC₂₄ hM
  rw [labelRowBound]
  calc _ ≤ C₁ * (C₂₄ * (C.M : ℝ) ^ 7 * ρ * ((C.L : ℝ) ^ P.depth)⁻¹ +
        C₂₄ * (C.M : ℝ) ^ 7 * ρ * ((C.L : ℝ) ^ P.depth)⁻¹) := by gcongr
    _ = _ := by ring

include h hc hC₂₄ hKc hκ hεh hβ hε hrd hρ hρrd in
/-- **Step A for the label** (Core, `prop:wilson-local-complex`): the bound of
`HasSupportMovedMinimiser.exists_norm_action_labelConfigFamily_sub_le` is at most a multiple of
`η₁`, for the test `u₀ ≤ (1 + κ_s)ε_h`, the fields `y ≤ δ'_n`, the change `(N + 1)β` of the coupling
and the sum `q ≤ D N g_n⁻²T⁴` over the layers inside `W_h`. -/
theorem labelAction_le (hδ : δ ≤ δ₁) (hC₀ : 0 ≤ C₀) (hC₁ : 1 ≤ C₁) (hKc₁ : 1 ≤ Kc₁) (hK : Kc₁ ≤ Kc)
    (ha : P.aStar ≤ 1) {y u₀ D q : ℝ} (hy : 0 ≤ y) (hyd : y ≤ P.δ' n)
    (hu : u₀ ≤ (1 + κ) * εh) (hD : 0 ≤ D) (hq₀ : 0 ≤ q)
    (hq' : q ≤ D * P.depth * (g ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4) :
    C₀ * ((C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4 *
        ((g ^ 2)⁻¹ * ((u₀ + Label.labelDataSize C P n δ₁ (((C.L : ℝ) ^ P.depth)⁻¹ * ε) +
            labelRowBound C P.toOperationParams C₁ C₂₄ Kc₁ rd ρ y ((C.L : ℝ) ^ P.depth)⁻¹) *
          labelRowBound C P.toOperationParams C₁ C₂₄ Kc₁ rd ρ y ((C.L : ℝ) ^ P.depth)⁻¹ +
          Real.exp (-(δ₁ * (C.L * C.M * C.R (P.oldOrder n + 1)))) *
            labelRowBound C P.toOperationParams C₁ C₂₄ Kc₁ rd ρ y 1) +
          (P.depth + 1) * β *
            labelRowBound C P.toOperationParams C₁ C₂₄ Kc₁ rd ρ y ((C.L : ℝ) ^ P.depth)⁻¹) +
      Real.exp (-(δ₁ * (C.L * C.M * C.R (P.oldOrder n + 1)))) *
        labelRowBound C P.toOperationParams C₁ C₂₄ Kc₁ rd ρ y ((C.L : ℝ) ^ P.depth)⁻¹ * q) ≤
      C₀ * (2 * C₁ * (2 * C₁ + 3 + D)) * wilsonComplexBound C P n 1 δ C₂₄ Kc κ g εh β ε rd ρ := by
  obtain ⟨h₁, -, -, h₄⟩ := le_wilsonComplexBound_one (C := C) (P := P) (n := n) (δ := δ) (g := g)
    (by linarith : 0 ≤ C₂₄) (by linarith : 0 ≤ Kc) hκ hεh hβ hε hrd.le hρ
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = ((C.L : ℝ) ^ P.depth)⁻¹ := ⟨_, rfl⟩
  have hθ₀ : 0 ≤ θ := by rw [hθ]; positivity
  have hθ₁ : θ ≤ 1 := by
    rw [hθ]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast C.L_pos))
  have hd := (P.δ'_pos n).le
  have hdrd : P.δ' n ≤ rd := by linarith [h.δ'_le_half]
  have hsd : 0 ≤ ∑ j ∈ Ico (P.oldOrder n) n, P.δ' j := sum_nonneg fun j _ ↦ (P.δ'_pos j).le
  have hC₂₄₀ : 0 ≤ C₂₄ := by linarith
  have hrow := h.labelRowBound_le hC₂₄ hrd hρ (zero_le_one.trans hC₁) (zero_le_one.trans hKc₁) hK hy
    hyd
  have hrow₁ : labelRowBound C P.toOperationParams C₁ C₂₄ Kc₁ rd ρ y 1 ≤ 2 * C₁ := by
    refine (CoreLean.WilsonLoop.labelRowBound_le (zero_le_one.trans hC₁) hC₂₄₀ hKc₁ hrd hρ hρrd
      (hyd.trans hdrd) le_rfl).trans (mul_le_of_le_one_right (by positivity) ?_)
    exact (labelMoveSize_mono (zero_le_one.trans hKc₁) hK hC₂₄₀ hrd.le le_rfl).trans
      (h.move_le.trans hc)
  have hφ := h.mul_le_one hc hC₂₄ hKc hrd hρ hρrd
  have hexp : Real.exp (-(δ₁ * (C.L * C.M * C.R (P.oldOrder n + 1)))) ≤
      Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))) := by gcongr
  have hB : u₀ + Label.labelDataSize C P n δ₁ (θ * ε) ≤ wilsonOldPlaquetteBound C P n 1 C₂₄ κ εh ε +
      Real.exp (-(δ₁ * (C.L * C.M * C.R (P.oldOrder n + 1)))) := by
    have e₁ : (C.M : ℝ) ^ 7 * (θ * ε) ≤ C₂₄ * (C.M : ℝ) ^ 7 * ε * θ := by
      calc _ = 1 * ((C.M : ℝ) ^ 7 * ε * θ) := by ring
        _ ≤ C₂₄ * ((C.M : ℝ) ^ 7 * ε * θ) := by gcongr
        _ = _ := by ring
    have e₂ := mul_le_mul_of_nonneg_right ha
      (Real.exp_pos (-(δ₁ * (C.L * C.M * C.R (P.oldOrder n + 1))))).le
    rw [Label.labelDataSize, wilsonOldPlaquetteBound, ← hθ]
    linarith
  have hB₀ : εh ≤ wilsonOldPlaquetteBound C P n 1 C₂₄ κ εh ε := by
    have e₁ : 0 ≤ C₂₄ * (C.M : ℝ) ^ 7 * ε * θ := by positivity
    rw [wilsonOldPlaquetteBound, ← hθ]
    nlinarith
  rw [← hθ] at h₁ hrow ⊢
  rw [mul_assoc C₀ _ (wilsonComplexBound ..)]
  refine mul_le_mul_of_nonneg_left ?_ hC₀
  refine labelAction_aux (Γ := (g ^ 2)⁻¹) (m := P.depth) (e := εh)
    (B := wilsonOldPlaquetteBound C P n 1 C₂₄ κ εh ε) (p := C₂₄ * (C.M : ℝ) ^ 7 * ρ * θ)
    (by positivity) (by positivity) (Real.exp_pos _).le (by positivity)
    ((mul_le_of_le_one_right (by positivity) hθ₁).trans hφ) hεh hB₀
    (labelRowBound_nonneg (by linarith) hC₂₄₀ (by linarith) hrd.le hρ hy hθ₀)
    hC₁ hD (Nat.cast_nonneg _)
    hrow hrow₁ hB h.decrement_le hq₀ hq'
    (le_trans ?_ h₁) ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans h₄)
  gcongr
  exact le_add_of_nonneg_right (by positivity)

include hC₂₄ hKc hκ hεh hβ hε hrd hρ in
/-- **Step A for the box** (Core, `prop:wilson-local-complex`): the bound of
`HasSupportMovedMinimiser.exists_norm_action_pairBoxConfig_sub_le`, with the factor `g_n⁻²`. -/
theorem boxAction_le (hC₀ : 0 ≤ C₀) :
    (g ^ 2)⁻¹ * (C₀ * ((C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4 *
        (((C.L : ℝ) ^ P.depth)⁻¹) ^ 4 * ((C.M : ℝ) ^ 7 * (ε + ρ)) * ((C.M : ℝ) ^ 7 * ρ))) ≤
      C₀ * wilsonComplexBound C P n 1 δ C₂₄ Kc κ g εh β ε rd ρ := by
  obtain ⟨h₁, -⟩ := le_wilsonComplexBound_one (C := C) (P := P) (n := n) (δ := δ) (g := g)
    (by linarith : 0 ≤ C₂₄) (by linarith : 0 ≤ Kc) hκ hεh hβ hε hrd.le hρ
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = ((C.L : ℝ) ^ P.depth)⁻¹ := ⟨_, rfl⟩
  have hθ₀ : 0 ≤ θ := by rw [hθ]; positivity
  have hθ₁ : θ ≤ 1 := by
    rw [hθ]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast C.L_pos))
  have hd := (P.δ'_pos n).le
  have hsd : 0 ≤ ∑ j ∈ Ico (P.oldOrder n) n, P.δ' j := sum_nonneg fun j _ ↦ (P.δ'_pos j).le
  have hB : C₂₄ * (C.M : ℝ) ^ 7 * ε * θ ≤ wilsonOldPlaquetteBound C P n 1 C₂₄ κ εh ε := by
    have : 0 ≤ (1 + κ) * εh := by positivity
    rw [wilsonOldPlaquetteBound, ← hθ]
    linarith
  rw [← hθ] at h₁ ⊢
  have hθ₂ : θ ^ 4 ≤ θ ^ 2 := pow_le_pow_of_le_one hθ₀ hθ₁ (by norm_num)
  have key : θ ^ 4 * ((C.M : ℝ) ^ 7 * (ε + ρ)) * ((C.M : ℝ) ^ 7 * ρ) ≤
      (C₂₄ * (C.M : ℝ) ^ 7 * ε * θ + C₂₄ * (C.M : ℝ) ^ 7 * ρ * θ) *
        (C₂₄ * (C.M : ℝ) ^ 7 * ρ * θ) := by
    calc _ ≤ θ ^ 2 * ((C.M : ℝ) ^ 7 * (ε + ρ)) * ((C.M : ℝ) ^ 7 * ρ) := by gcongr
      _ = 1 * 1 * (((C.M : ℝ) ^ 7 * ε * θ + (C.M : ℝ) ^ 7 * ρ * θ) * ((C.M : ℝ) ^ 7 * ρ * θ)) := by
          ring
      _ ≤ C₂₄ * C₂₄ *
          (((C.M : ℝ) ^ 7 * ε * θ + (C.M : ℝ) ^ 7 * ρ * θ) * ((C.M : ℝ) ^ 7 * ρ * θ)) := by gcongr
      _ = _ := by ring
  calc _ = C₀ * ((g ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4 *
        (θ ^ 4 * ((C.M : ℝ) ^ 7 * (ε + ρ)) * ((C.M : ℝ) ^ 7 * ρ))) := by ring
    _ ≤ C₀ * ((g ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4 *
        ((wilsonOldPlaquetteBound C P n 1 C₂₄ κ εh ε + C₂₄ * (C.M : ℝ) ^ 7 * ρ * θ) *
          (C₂₄ * (C.M : ℝ) ^ 7 * ρ * θ) +
            P.δ' n * (C₂₄ * (C.M : ℝ) ^ 7 * ε + C₂₄ * (C.M : ℝ) ^ 7 * ρ) * θ)) := by
        gcongr
        exact (key.trans (by gcongr)).trans (le_add_of_nonneg_right (by positivity))
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁ hC₀

include hC₂₄ hKc hκ hεh hβ hε hrd hρ in
/-- **(B0) and (B1)(ii)** (Core, `prop:wilson-local-complex`): the number `ω'` with the factor
`g_n⁻²` is in the last term of `η_c`. -/
theorem wilsonFarBound_le (hδ : δ ≤ δ₁) (hC₀ : 0 ≤ C₀) :
    (g ^ 2)⁻¹ * wilsonFarBound C P.toOperationParams n C₀ δ₁ ≤
      C₀ * wilsonComplexBound C P n 1 δ C₂₄ Kc κ g εh β ε rd ρ := by
  obtain ⟨-, -, -, h₄⟩ := le_wilsonComplexBound_one (C := C) (P := P) (n := n) (δ := δ) (g := g)
    (by linarith : 0 ≤ C₂₄) (by linarith : 0 ≤ Kc) hκ hεh hβ hε hrd.le hρ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₄ hC₀)
  calc _ = C₀ * (P.depth * (g ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4 *
        Real.exp (-(δ₁ * (C.L * C.M * C.R (P.oldOrder n + 1))))) := by
        rw [wilsonFarBound]
        ring
    _ ≤ _ := by
        gcongr
        linarith

include h hC₂₄ hKc hrd in
/-- **The number `S` is of the order `w b₀² N(LMR_n)⁴`** (Core, `cor:label-data-orders`(i), for the
inner sites outside `W_h`): the size `t_X` for `r_⋄` is at most `4b₀`, and `R_{h+1} ≤ LR_n`. -/
theorem lumpedActionBoundOn_le {N : ℕ} [NeZero N] {G : GaugeGroup N} {ℓ : Label C n}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) {T : Finset (Site C.size)}
    (hT : T ⊆ ℓ.wilsonInnerSites X \ ℓ.oldNbhd X (P.oldOrder n) 0) (hδ : δ ≤ δ₁)
    (hKc₁ : 0 ≤ Kc₁) (hK : Kc₁ ≤ Kc) {B₆ CX w : ℝ} (hB₆ : 0 ≤ B₆) (hCX : 0 ≤ CX) (hw : 0 ≤ w) :
    hX.lumpedActionBoundOn hL 𝔫 T B₆ C₂₄ Kc₁ CX δ₁ rd rd w ≤
      720 * 100 ^ 4 * (C.L : ℝ) ^ 8 * B₆ * (4 * √N * CX + 20 * B₆) *
        (w * (C.L * C.M * C.R n : ℝ) ^ 4 * P.depth *
          labelMoveSize C P.toOperationParams Kc C₂₄ rd ^ 2) := by
  have hC₂₄₀ : 0 ≤ C₂₄ := by linarith
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, b₀ = labelMoveSize C P.toOperationParams Kc C₂₄ rd := ⟨_, rfl⟩
  have hb₀₀ : 0 ≤ b₀ := hb₀ ▸ labelMoveSize_nonneg (by linarith) hC₂₄₀ hrd.le
  have hM : (1 : ℝ) ≤ (C.M : ℝ) ^ 7 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  -- the size of the real fields
  have hs : Label.labelDataSize C P n δ₁ rd ≤ 4 * b₀ := by
    refine (Label.labelDataSize_antitone hδ).trans (h.size_le_mul.trans ?_)
    have h₁ := le_labelMoveSize (C := C) (P := P.toOperationParams) hKc hC₂₄₀ hrd.le
    rw [← hb₀] at h₁
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0 : ℝ) ≤ 4))
    rw [← mul_assoc]
    gcongr
    nlinarith [mul_le_mul_of_nonneg_right hC₂₄ (zero_le_one.trans hM)]
  have hs₀ := Label.labelDataSize_nonneg (C := C) (P := P) (n := n) (δ := δ₁) hrd.le
  have hb₁ : Kc₁ ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) ≤ b₀ :=
    hb₀ ▸ labelMoveSize_mono (C := C) (P := P) hKc₁ hK hC₂₄₀ hrd.le le_rfl
  have hb₁₀ : 0 ≤ Kc₁ ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) := by positivity
  -- the count
  have hcount : (hX.stageLocalSeq hL 𝔫 0).scaledSiteCount T ≤
      2 * 100 ^ 4 * (C.L : ℝ) ^ 4 * ((C.L * C.M * C.R n : ℝ) ^ 4 * P.depth) := by
    refine (hX.scaledSiteCount_sdiff_oldNbhd_le hL 𝔫 hT).trans ?_
    have hR : (C.R (P.oldOrder n + 1) : ℝ) ≤ C.L * C.R n := by exact_mod_cast h.R_le
    calc _ ≤ 2 * (P.depth : ℝ) * (100 * (C.L * C.M * (C.L * C.R n))) ^ 4 := by gcongr
      _ = _ := by ring
  have hcount₀ := (hX.stageLocalSeq hL 𝔫 0).scaledSiteCount_nonneg T
  rw [← hb₀, Label.IsSmallOld.lumpedActionBoundOn]
  calc _ ≤ 180 * w * (2 * 100 ^ 4 * (C.L : ℝ) ^ 4 * ((C.L * C.M * C.R n : ℝ) ^ 4 * P.depth)) *
        (2 * ((C.L : ℝ) ^ 2 * (B₆ * b₀))) *
          (√N * ((C.L : ℝ) ^ 2 * (CX * (4 * b₀))) + 10 * (2 * ((C.L : ℝ) ^ 2 * (B₆ * b₀)))) := by
        gcongr
    _ = _ := by ring

include hC₂₄ hKc hκ hεh hβ hε hrd hρ in
/-- **The terms with the change of the coupling** (Core, `prop:wilson-local-complex`, (B0) and
(B1)(v)) are in the second term of `η_c`. -/
theorem decrement_le_bound :
    (P.depth + 1) * β * (C.L * C.M * C.R n : ℝ) ^ 4 * P.depth *
      labelMoveSize C P.toOperationParams Kc C₂₄ rd ^ 2 ≤
        wilsonComplexBound C P n 1 δ C₂₄ Kc κ g εh β ε rd ρ :=
  (le_wilsonComplexBound_one (C := C) (P := P) (n := n) (δ := δ) (g := g)
    (by linarith : 0 ≤ C₂₄) (by linarith : 0 ≤ Kc) hκ hεh hβ hε hrd.le hρ).2.1

include hC₂₄ hKc hκ hεh hβ hε hrd hρ in
/-- **(B2)** (Core, `prop:wilson-local-complex`): with the number `S` for a weight of the order
`g_n⁻²`, `S(δ'_n/r_⋄)²ρ_c/r_⋄` is in the third term of `η_c`. -/
theorem quadratic_le :
    (g ^ 2)⁻¹ * (C.L * C.M * C.R n : ℝ) ^ 4 * P.depth *
        labelMoveSize C P.toOperationParams Kc C₂₄ rd ^ 2 * (P.δ' n / rd) ^ 2 * ρ / rd ≤
      4 * C₂₄ ^ 2 * wilsonComplexBound C P n 1 δ C₂₄ Kc κ g εh β ε rd ρ := by
  obtain ⟨-, -, h₃, -⟩ := le_wilsonComplexBound_one (C := C) (P := P) (n := n) (δ := δ) (g := g)
    (by linarith : 0 ≤ C₂₄) (by linarith : 0 ≤ Kc) hκ hεh hβ hε hrd.le hρ
  have hM : (1 : ℝ) ≤ (C.M : ℝ) ^ 7 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  have hKc₀ : 0 ≤ Kc := by linarith
  have h₁ : 1 + C₂₄ * (C.M : ℝ) ^ 7 ≤ 2 * C₂₄ * (C.M : ℝ) ^ 7 := by
    linarith [one_le_mul_of_one_le_of_one_le hC₂₄ hM]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₃ (by positivity))
  rw [labelMoveSize]
  calc _ = (g ^ 2)⁻¹ * (C.L * C.M * C.R n : ℝ) ^ 4 * P.depth * (Kc ^ (P.depth + 1)) ^ 2 *
        (1 + C₂₄ * (C.M : ℝ) ^ 7) ^ 2 * P.δ' n ^ 2 * ρ / rd := by field_simp
    _ ≤ (g ^ 2)⁻¹ * (C.L * C.M * C.R n : ℝ) ^ 4 * P.depth * (Kc ^ (P.depth + 1)) ^ 2 *
        (2 * C₂₄ * (C.M : ℝ) ^ 7) ^ 2 * P.δ' n ^ 2 * ρ / rd := by gcongr
    _ = _ := by rw [← pow_mul]; ring

include h hc hC₂₄ hKc hκ hεh hβ hε hrd hρ in
/-- **The outer collar** (Core, `prop:wilson-local-complex`, Step B, and `lem:wilson-tail`(5)): the
bound of `HasSupportMovedMinimiser.exists_norm_lumpedAction_collar_sub_le` for the weight `g_n⁻²` is
in the last term of `η_c`, as `MR_n ≥ L⁻²T` and `R_n ≤ R_{h+1}`. -/
theorem collar_le (hn : n ≤ C.k) (hold : P.oldOrder n < n) (hδ₀ : 0 ≤ δ₁)
    (hδ : δ * (C.L : ℝ) ^ 2 ≤ δ₁) (hC₀ : 0 ≤ C₀) (hKc₁ : 0 ≤ Kc₁) (hK : Kc₁ ≤ Kc) :
    C₀ * (g ^ 2)⁻¹ * labelMoveSize C P.toOperationParams Kc₁ C₂₄ rd *
        (C.L * C.M * C.R n : ℝ) ^ 4 * Real.exp (-(δ₁ * (C.M * C.R n))) ≤
      C₀ * wilsonComplexBound C P n 1 δ C₂₄ Kc κ g εh β ε rd ρ := by
  have hC₂₄₀ : 0 ≤ C₂₄ := by linarith
  obtain ⟨-, -, -, h₄⟩ := le_wilsonComplexBound_one (C := C) (P := P) (n := n) (δ := δ) (g := g)
    hC₂₄₀ (by linarith : 0 ≤ Kc) hκ hεh hβ hε hrd.le hρ
  have hb₁ : labelMoveSize C P.toOperationParams Kc₁ C₂₄ rd ≤ 1 :=
    (labelMoveSize_mono hKc₁ hK hC₂₄₀ hrd.le le_rfl).trans (h.move_le.trans hc)
  have hb₀ : 0 ≤ labelMoveSize C P.toOperationParams Kc₁ C₂₄ rd :=
    labelMoveSize_nonneg hKc₁ hC₂₄₀ hrd.le
  have hR : (C.R (P.oldOrder n + 1) : ℝ) ≤ C.L * C.R n := by exact_mod_cast h.R_le
  have hR' : (C.R n : ℝ) ≤ C.R (P.oldOrder n + 1) := by
    exact_mod_cast C.R_anti (Nat.succ_le_of_lt hold) hn
  have hexp : δ * (C.L * C.M * C.R (P.oldOrder n + 1)) ≤ δ₁ * (C.M * C.R n) := by
    obtain hδ' | hδ' := le_total 0 δ
    · calc _ ≤ δ * (C.L * C.M * (C.L * C.R n)) := by gcongr
        _ = δ * (C.L : ℝ) ^ 2 * (C.M * C.R n) := by ring
        _ ≤ _ := by gcongr
    · exact (mul_nonpos_of_nonpos_of_nonneg hδ' (by positivity)).trans (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₄ hC₀)
  calc _ ≤ C₀ * (g ^ 2)⁻¹ * 1 * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4 *
        Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))) := by gcongr
    _ = C₀ * (1 * (g ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4 *
        Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1))))) := by ring
    _ ≤ _ := by
        gcongr
        linarith [(Nat.cast_nonneg P.depth : (0 : ℝ) ≤ P.depth)]

end

end IsWilsonComplexSmall

end CoreLean.WilsonLoop
