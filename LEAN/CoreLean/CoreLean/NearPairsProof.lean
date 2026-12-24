module

public import CoreLean.NearIIIFull
public import CoreLean.NearPairsStatement

@[expose] public section

/-! # `prop:near-pairs`: the proof

BALABAN_CORE.tex (`7b1bc7ee4571`), `prop:near-pairs` (l. 8330–8413), for the number `C₁₇` of `prop:cube-gauge`
(`NearPairsStatement`), with `b = 1/16`.

The proof assembles the parts: `near_iii_full` (`eq:near-data`, steps 6–8 and `eq:near-plaquettes`, the bounds of
`B'' = τB(𝐀) + B'` and the holomorphy of `𝔥(A')` and of `B(𝐀)`), `near_derived_bounds` (the condition (iv)),
`near_form_sup`, `near_form_grad` (the condition (ii)), `boxGauge_one`, `plaq_one_le` (the condition (i) with the real
part `id`), `second_size_of_interior_bound` (the second entry), and `near_holo` (holomorphy). The gauge of the cube is
that of a cube chart `c₀` (`g.w = c₀.w`, `g.h = c₀.h`, FINDINGS F568).

The constants: with `C' = |C₁₇| + 1` the bounds of the gauge at the radii `(1 + 2b)α'` give `‖𝔥‖_{∞,*},
a_{n+1}‖𝔥‖_{∞,□^{∼4}} ⩽ β = C'M(1 + 2b)α'₀` and `‖w_c − id‖ ⩽ ε' = C'M(1 + 2b)(α'₀ + α'₁)`; the conditions
`eq:near-conditions` with `C₁₈` the sum of the numbers in `near_final_numeric` make `β`, `ε'`, `Lα₂`, `α₃` small, so that
`eq:near-plaquettes` holds with the coefficient `P = K₁(1 + 2b)α'₀s² + C_P(s²β² + Lα₂ + α₃)`, `s = a_j/a_{n+1}`,
`K₁ ⩽ 1.003`, `C_Ps²β² ⩽ 10^{−3}s²α'₀`; and `(1 + C₉‖B''‖)⁴P ⩽ 1.15s²α'₀ + 2C_PL(α₂ + α₃) ⩽ α₀` by the last condition.
* `six_of_interior_sub`, `small_mul_le`, `near_final_numeric`, `near_pairs`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  StepCubes Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- **The six plaquettes of an interior bond of `X ⊂ □^{∼2}` are plaquettes of `□^{∼2}`.** -/
theorem six_of_interior_sub (S : SeqDom) {X Y : Set (Tor (ellT S.L S.mT))} (hXY : X ⊆ Y) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (h : IsInteriorBond S (fineSet S X) μ x) :
    SupportCont.Six (PlaqIn (fineSet S Y)) μ x := fun ν hν => by
  obtain ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩ := h.2 ν hν
  exact ⟨plaqIn_swap ⟨hXY a0, hXY a1, hXY a2, hXY a3⟩, plaqIn_swap ⟨hXY b0, hXY b1, hXY b2, hXY b3⟩⟩

/-- `T·X ⩽ c` for `CX ⩽ 1/16`, `X ⩾ 0` and `T ⩽ cC`. -/
theorem small_mul_le {T c C X : ℝ} (hc : 0 < c) (hT : T ≤ c * C) (hX0 : 0 ≤ X) (hCX : C * X ≤ 1 / 16) :
    T * X ≤ c := by
  have h1 : T * X ≤ c * C * X := mul_le_mul_of_nonneg_right hT hX0
  have h2 : c * C * X ≤ c * (1 / 16) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hCX hc.le
  linarith only [h1, h2, hc]

/-- **The numbers of the proof** (see the module documentation): with `b = 1/16` and `C₁₈` the sum `hC18` below,
`eq:near-conditions` make `β`, `ε'`, `Lα₂`, `α₃` and `M(α*₀ + α*₁)` small (A), and for `‖B''‖ ⩽ K_b(Lβ + Lα₂ + α₃)` give
`‖B''‖ < r₉`, `C_m‖B''‖ ⩽ α₁` and `(1 + C₉‖B''‖)⁴P ⩽ α₀` (B). -/
theorem near_final_numeric {s α₀ α₀' α₁' α₁ α₂ α₃ M L C' Kb CP C₆ C₉ r₉ κ Cm C₁₈ β ε' : ℝ}
    (hα₀' : 0 < α₀') (hα₁' : 0 < α₁') (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) (hM : 0 < M)
    (hL : 1 ≤ L) (hC' : 1 ≤ C') (hKb : 0 ≤ Kb) (hCP : 0 ≤ CP) (hC₆ : 0 ≤ C₆) (hC₉ : 0 ≤ C₉) (hr₉ : 0 < r₉)
    (hκ : 0 < κ) (hCm : 0 ≤ Cm)
    (hC18 : C₁₈ = 1 + 2 * C' * L / κ + 2000 * C' + 20000 * C₆ * C' + 4000 * C₉ * Kb * C' * L +
      8 * Kb * C' * L / r₉ + 2000 * CP * C' ^ 2 + 2 * Cm * Kb * C' * L + 2 * CP * L)
    (c1 : C₁₈ * (M * (α₀' + α₁')) ≤ 1 / 16) (c2 : C₁₈ * (M ^ 2 * α₀') ≤ 1 / 16) (c3 : C₁₈ * α₁ ≤ 1 / 16)
    (c4 : C₁₈ * (M * α₀' + α₂ + α₃) ≤ α₁) (c5 : (1 + 8 * (1 / 16)) * s ^ 2 * α₀' + C₁₈ * (α₂ + α₃) ≤ α₀)
    (hβ : β = C' * M * ((1 + 2 * (1 / 16)) * α₀')) (hε : ε' = C' * M * ((1 + 2 * (1 / 16)) * (α₀' + α₁'))) :
    (L * β ≤ κ ∧ L * α₂ ≤ κ ∧ α₃ ≤ κ ∧ M * ((1 + 2 * (1 / 16)) * α₀' + (1 + 2 * (1 / 16)) * α₁') ≤ κ ∧
      ε' ≤ 1 / 2 ∧ 0 < β ∧ 0 ≤ ε') ∧
    ∀ B2 : ℝ, 0 ≤ B2 → B2 ≤ Kb * (L * β + L * α₂ + α₃) →
      B2 < r₉ ∧ Cm * B2 ≤ α₁ ∧
      (1 + C₉ * B2) ^ 4 * ((1 + C₆ * β) ^ 3 * (1 + C₆ * β) ^ 3 * ((1 + ε') * (1 - ε')⁻¹) *
        ((1 + 2 * (1 / 16)) * α₀') * s ^ 2 + CP * (s ^ 2 * β ^ 2 + L * α₂ + α₃)) ≤ α₀ ∧
      0 ≤ (1 + C₆ * β) ^ 3 * (1 + C₆ * β) ^ 3 * ((1 + ε') * (1 - ε')⁻¹) *
        ((1 + 2 * (1 / 16)) * α₀') * s ^ 2 + CP * (s ^ 2 * β ^ 2 + L * α₂ + α₃) := by
  have hL0 : 0 < L := by linarith only [hL]
  have hC'0 : 0 < C' := by linarith only [hC']
  -- `C₁₈` dominates each of its terms
  have t1 : 2 * C' * L / κ ≥ 0 := by positivity
  have t2 : 2000 * C' ≥ 0 := by positivity
  have t3 : 20000 * C₆ * C' ≥ 0 := by positivity
  have t4 : 4000 * C₉ * Kb * C' * L ≥ 0 := by positivity
  have t5 : 8 * Kb * C' * L / r₉ ≥ 0 := by positivity
  have t6 : 2000 * CP * C' ^ 2 ≥ 0 := by positivity
  have t7 : 2 * Cm * Kb * C' * L ≥ 0 := by positivity
  have t8 : 2 * CP * L ≥ 0 := by positivity
  have hC18_1 : 1 ≤ C₁₈ := by rw [hC18]; linarith only [t1, t2, t3, t4, t5, t6, t7, t8]
  have d1 : 2 * C' * L / κ ≤ C₁₈ := by rw [hC18]; linarith only [t2, t3, t4, t5, t6, t7, t8]
  have d2 : 2000 * C' ≤ C₁₈ := by rw [hC18]; linarith only [t1, t3, t4, t5, t6, t7, t8]
  have d3 : 20000 * C₆ * C' ≤ C₁₈ := by rw [hC18]; linarith only [t1, t2, t4, t5, t6, t7, t8]
  have d4 : 4000 * C₉ * Kb * C' * L ≤ C₁₈ := by rw [hC18]; linarith only [t1, t2, t3, t5, t6, t7, t8]
  have d5 : 8 * Kb * C' * L / r₉ ≤ C₁₈ := by rw [hC18]; linarith only [t1, t2, t3, t4, t6, t7, t8]
  have d6 : 2000 * CP * C' ^ 2 ≤ C₁₈ := by rw [hC18]; linarith only [t1, t2, t3, t4, t5, t7, t8]
  have d7 : 2 * Cm * Kb * C' * L ≤ C₁₈ := by rw [hC18]; linarith only [t1, t2, t3, t4, t5, t6, t8]
  have d8 : 2 * CP * L ≤ C₁₈ := by rw [hC18]; linarith only [t1, t2, t3, t4, t5, t6, t7]
  -- the small quantities
  have hX1 : 0 ≤ M * (α₀' + α₁') := by positivity
  have hY : 0 ≤ M * α₀' + α₂ + α₃ := by positivity
  have hα₁16 : α₁ ≤ 1 / 16 := (le_mul_of_one_le_left hα₁.le hC18_1).trans c3
  have hCY : C₁₈ * (M * α₀' + α₂ + α₃) ≤ 1 / 16 := c4.trans hα₁16
  have hMα : M * α₀' ≤ M * (α₀' + α₁') := mul_le_mul_of_nonneg_left (by linarith only [hα₁']) hM.le
  have hβe : β ≤ 2 * C' * (M * (α₀' + α₁')) := by
    rw [hβ]
    have : C' * M * ((1 + 2 * (1 / 16)) * α₀') = (9 / 8) * C' * (M * α₀') := by ring
    rw [this]
    have h1 : (9 / 8) * C' * (M * α₀') ≤ 2 * C' * (M * α₀') :=
      mul_le_mul_of_nonneg_right (by linarith only [hC'0]) (by positivity)
    have h2 : 2 * C' * (M * α₀') ≤ 2 * C' * (M * (α₀' + α₁')) := mul_le_mul_of_nonneg_left hMα (by positivity)
    linarith only [h1, h2]
  have hεe : ε' ≤ 2 * C' * (M * (α₀' + α₁')) := by
    rw [hε]
    have : C' * M * ((1 + 2 * (1 / 16)) * (α₀' + α₁')) = (9 / 8) * C' * (M * (α₀' + α₁')) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith only [hC'0]) hX1
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hε0 : 0 ≤ ε' := by rw [hε]; positivity
  have hdiv (T c : ℝ) (hc : 0 < c) (h : T / c ≤ C₁₈) : T ≤ c * C₁₈ := by
    rw [div_le_iff₀ hc] at h; linarith only [h]
  -- (A)
  have hLβ : L * β ≤ κ := by
    have h1 : L * β ≤ 2 * C' * L * (M * (α₀' + α₁')) := by
      have := mul_le_mul_of_nonneg_left hβe hL0.le
      linarith only [this]
    exact h1.trans (small_mul_le hκ (hdiv _ _ hκ d1) hX1 c1)
  have hMα0 := mul_pos hM hα₀'
  have hα₂s : C₁₈ * α₂ ≤ 1 / 16 := by
    have hle : α₂ ≤ M * α₀' + α₂ + α₃ := by linarith only [hMα0, hα₃]
    have : C₁₈ * α₂ ≤ C₁₈ * (M * α₀' + α₂ + α₃) := mul_le_mul_of_nonneg_left hle (by linarith only [hC18_1])
    linarith only [this, hCY]
  have hα₃s : C₁₈ * α₃ ≤ 1 / 16 := by
    have hle : α₃ ≤ M * α₀' + α₂ + α₃ := by linarith only [hMα0, hα₂]
    have : C₁₈ * α₃ ≤ C₁₈ * (M * α₀' + α₂ + α₃) := mul_le_mul_of_nonneg_left hle (by linarith only [hC18_1])
    linarith only [this, hCY]
  have hTL : 2 * C' * L / κ ≤ C₁₈ := d1
  have hLα : L * α₂ ≤ κ := by
    have h1 : L * α₂ ≤ 2 * C' * L * α₂ := mul_le_mul_of_nonneg_right (by nlinarith only [hC', hL0]) hα₂.le
    exact h1.trans (small_mul_le hκ (hdiv _ _ hκ d1) hα₂.le hα₂s)
  have hα₃κ : α₃ ≤ κ := by
    have h1 : α₃ ≤ 2 * C' * L * α₃ := le_mul_of_one_le_left hα₃.le (by nlinarith only [hC', hL])
    exact h1.trans (small_mul_le hκ (hdiv _ _ hκ d1) hα₃.le hα₃s)
  have hMκ : M * ((1 + 2 * (1 / 16)) * α₀' + (1 + 2 * (1 / 16)) * α₁') ≤ κ := by
    have h1 : M * ((1 + 2 * (1 / 16)) * α₀' + (1 + 2 * (1 / 16)) * α₁') ≤ 2 * C' * L * (M * (α₀' + α₁')) := by
      have e : M * ((1 + 2 * (1 / 16)) * α₀' + (1 + 2 * (1 / 16)) * α₁') = (9 / 8) * (M * (α₀' + α₁')) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hC', hL]) hX1
    exact h1.trans (small_mul_le hκ (hdiv _ _ hκ d1) hX1 c1)
  have hεs : ε' ≤ 1 / 1000 :=
    hεe.trans (small_mul_le (by norm_num) (by linarith only [d2] : 2 * C' ≤ 1 / 1000 * C₁₈) hX1 c1)
  refine ⟨⟨hLβ, hLα, hα₃κ, hMκ, by linarith only [hεs], hβ0, hε0⟩, fun B2 hB20 hB2 => ?_⟩
  -- (B)
  obtain ⟨Y, hYd⟩ : ∃ y : ℝ, y = M * α₀' + α₂ + α₃ := ⟨_, rfl⟩
  rw [← hYd] at hCY c4 hY
  have hB2Y : B2 ≤ Kb * (2 * C' * L) * Y := by
    have h1 : L * β ≤ 2 * C' * L * (M * α₀') := by
      rw [hβ]
      have e : L * (C' * M * ((1 + 2 * (1 / 16)) * α₀')) = (9 / 8) * (C' * L) * (M * α₀') := by ring
      have e2 : 2 * C' * L * (M * α₀') = 2 * (C' * L) * (M * α₀') := by ring
      rw [e, e2]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hC'0, hL0]) hMα0.le
    have hCL : 1 ≤ 2 * C' * L := by nlinarith only [hC', hL]
    have h2 : L * α₂ ≤ 2 * C' * L * α₂ := mul_le_mul_of_nonneg_right (by nlinarith only [hC', hL0]) hα₂.le
    have h3 : α₃ ≤ 2 * C' * L * α₃ := le_mul_of_one_le_left hα₃.le hCL
    have e : 2 * C' * L * Y = 2 * C' * L * (M * α₀') + 2 * C' * L * α₂ + 2 * C' * L * α₃ := by rw [hYd]; ring
    have h4 : L * β + L * α₂ + α₃ ≤ 2 * C' * L * Y := by linarith only [h1, h2, h3, e]
    calc B2 ≤ Kb * (L * β + L * α₂ + α₃) := hB2
      _ ≤ Kb * (2 * C' * L * Y) := mul_le_mul_of_nonneg_left h4 hKb
      _ = Kb * (2 * C' * L) * Y := by ring
  have hY0 : 0 ≤ Y := hY
  have hB2r : B2 < r₉ := by
    have h1 : 8 * Kb * C' * L * Y ≤ r₉ := small_mul_le hr₉ (hdiv _ _ hr₉ d5) hY0 hCY
    have e : Kb * (2 * C' * L) * Y = (8 * Kb * C' * L * Y) / 4 := by ring
    linarith only [hB2Y, h1, e, hr₉]
  have hCmB : Cm * B2 ≤ α₁ := by
    have h1 : Cm * B2 ≤ Cm * (Kb * (2 * C' * L) * Y) := mul_le_mul_of_nonneg_left hB2Y hCm
    have e : Cm * (Kb * (2 * C' * L) * Y) = (2 * Cm * Kb * C' * L) * Y := by ring
    have h3 : (2 * Cm * Kb * C' * L) * Y ≤ C₁₈ * Y := mul_le_mul_of_nonneg_right d7 hY0
    linarith only [h1, e, h3, c4]
  have hx : C₉ * B2 ≤ 1 / 1000 := by
    have h1 : C₉ * B2 ≤ C₉ * (Kb * (2 * C' * L) * Y) := mul_le_mul_of_nonneg_left hB2Y hC₉
    have e : C₉ * (Kb * (2 * C' * L) * Y) = (2 * (C₉ * Kb * C' * L)) * Y := by ring
    have hT : 2 * (C₉ * Kb * C' * L) ≤ 1 / 1000 * C₁₈ := by
      have e2 : 4000 * C₉ * Kb * C' * L = 4000 * (C₉ * Kb * C' * L) := by ring
      have hp : 0 ≤ C₉ * Kb * C' * L := by positivity
      linarith only [d4, e2, hp]
    have h2 := small_mul_le (by norm_num : (0 : ℝ) < 1 / 1000) hT hY0 hCY
    linarith only [h1, e, h2]
  have hy : C₆ * β ≤ 1 / 10000 := by
    have h1 : C₆ * β ≤ C₆ * (2 * C' * (M * (α₀' + α₁'))) := mul_le_mul_of_nonneg_left hβe hC₆
    have e : C₆ * (2 * C' * (M * (α₀' + α₁'))) = (2 * (C₆ * C')) * (M * (α₀' + α₁')) := by ring
    have hT : 2 * (C₆ * C') ≤ 1 / 10000 * C₁₈ := by
      have e2 : 20000 * C₆ * C' = 20000 * (C₆ * C') := by ring
      have hp : 0 ≤ C₆ * C' := by positivity
      linarith only [d3, e2, hp]
    have h2 := small_mul_le (by norm_num : (0 : ℝ) < 1 / 10000) hT hX1 c1
    linarith only [h1, e, h2]
  have hβ2 : CP * β ^ 2 ≤ 1 / 1000 * α₀' := by
    have hp : 0 ≤ CP * C' ^ 2 * (M ^ 2 * α₀') * α₀' := by positivity
    have e1 : CP * β ^ 2 = (81 / 64) * (CP * C' ^ 2 * (M ^ 2 * α₀') * α₀') := by rw [hβ]; ring
    have e2 : (2 * (CP * C' ^ 2)) * (M ^ 2 * α₀') * α₀' = 2 * (CP * C' ^ 2 * (M ^ 2 * α₀') * α₀') := by ring
    have h1 : CP * β ^ 2 ≤ (2 * (CP * C' ^ 2)) * (M ^ 2 * α₀') * α₀' := by linarith only [hp, e1, e2]
    have hT : 2 * (CP * C' ^ 2) ≤ 1 / 1000 * C₁₈ := by
      have e3 : 2000 * CP * C' ^ 2 = 2000 * (CP * C' ^ 2) := by ring
      have hp' : 0 ≤ CP * C' ^ 2 := by positivity
      linarith only [d6, e3, hp']
    have h2 := small_mul_le (by norm_num : (0 : ℝ) < 1 / 1000) hT (by positivity) c2
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hα₀'.le)
  -- `K₁ ⩽ 1.003` and `(1 + C₉‖B''‖)⁴ ⩽ 1.005`
  obtain ⟨K₁, hK₁d⟩ : ∃ x : ℝ, x = (1 + C₆ * β) ^ 3 * (1 + C₆ * β) ^ 3 * ((1 + ε') * (1 - ε')⁻¹) := ⟨_, rfl⟩
  rw [← hK₁d]
  have hy0 : 0 ≤ C₆ * β := by positivity
  have hK₁0 : 0 ≤ K₁ := by
    rw [hK₁d]
    have : 0 < 1 - ε' := by linarith only [hεs]
    positivity
  have hK₁ : K₁ ≤ 1003 / 1000 := by
    rw [hK₁d]
    have a1 : (1 + C₆ * β) ^ 3 ≤ (1 + 1 / 10000) ^ 3 :=
      pow_le_pow_left₀ (by linarith only [hy0]) (by linarith only [hy]) 3
    have a2 : (1 + ε') * (1 - ε')⁻¹ ≤ (1 + 1 / 1000) * (1 - 1 / 1000)⁻¹ :=
      mul_le_mul (by linarith only [hεs]) (inv_anti₀ (by norm_num) (by linarith only [hεs])) (by
        have : 0 < 1 - ε' := by linarith only [hεs]
        positivity) (by norm_num)
    have a3 : 0 ≤ (1 + C₆ * β) ^ 3 := by positivity
    calc (1 + C₆ * β) ^ 3 * (1 + C₆ * β) ^ 3 * ((1 + ε') * (1 - ε')⁻¹)
        ≤ (1 + 1 / 10000) ^ 3 * (1 + 1 / 10000) ^ 3 * ((1 + 1 / 1000) * (1 - 1 / 1000)⁻¹) :=
          mul_le_mul (mul_le_mul a1 a1 a3 (by norm_num)) a2 (by
            have : 0 < 1 - ε' := by linarith only [hεs]
            positivity) (by norm_num)
      _ ≤ 1003 / 1000 := by norm_num
  have hX4 : (1 + C₉ * B2) ^ 4 ≤ 1005 / 1000 :=
    (pow_le_pow_left₀ (by positivity) (by linarith only [hx] : 1 + C₉ * B2 ≤ 1 + 1 / 1000) 4).trans
      (by norm_num)
  -- the coefficient
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  have hP0 : 0 ≤ K₁ * ((1 + 2 * (1 / 16)) * α₀') * s ^ 2 + CP * (s ^ 2 * β ^ 2 + L * α₂ + α₃) := by positivity
  have hP : K₁ * ((1 + 2 * (1 / 16)) * α₀') * s ^ 2 + CP * (s ^ 2 * β ^ 2 + L * α₂ + α₃) ≤
      1139 / 1000 * (s ^ 2 * α₀') + CP * L * (α₂ + α₃) := by
    have h1 : K₁ * ((1 + 2 * (1 / 16)) * α₀') * s ^ 2 ≤ 1003 / 1000 * (9 / 8) * (s ^ 2 * α₀') := by
      have e : K₁ * ((1 + 2 * (1 / 16)) * α₀') * s ^ 2 = K₁ * ((9 / 8) * (s ^ 2 * α₀')) := by ring
      have e2 : 1003 / 1000 * (9 / 8) * (s ^ 2 * α₀') = 1003 / 1000 * ((9 / 8) * (s ^ 2 * α₀')) := by ring
      rw [e, e2]
      exact mul_le_mul_of_nonneg_right hK₁ (by positivity)
    have h2 : CP * (s ^ 2 * β ^ 2) ≤ 1 / 1000 * (s ^ 2 * α₀') := by
      have e : CP * (s ^ 2 * β ^ 2) = s ^ 2 * (CP * β ^ 2) := by ring
      have e2 : 1 / 1000 * (s ^ 2 * α₀') = s ^ 2 * (1 / 1000 * α₀') := by ring
      rw [e, e2]
      exact mul_le_mul_of_nonneg_left hβ2 hs2
    have h3 : CP * α₃ ≤ CP * (L * α₃) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hα₃.le hL) hCP
    have e : CP * (s ^ 2 * β ^ 2 + L * α₂ + α₃) = CP * (s ^ 2 * β ^ 2) + CP * (L * α₂) + CP * α₃ := by ring
    have e2 : CP * L * (α₂ + α₃) = CP * (L * α₂) + CP * (L * α₃) := by ring
    have hp : 0 ≤ s ^ 2 * α₀' := by positivity
    linarith only [h1, h2, h3, e, e2, hp]
  have hfin : (1 + C₉ * B2) ^ 4 * (K₁ * ((1 + 2 * (1 / 16)) * α₀') * s ^ 2 + CP * (s ^ 2 * β ^ 2 + L * α₂ + α₃)) ≤
      α₀ := by
    have h1 := mul_le_mul hX4 hP hP0 (by norm_num)
    have hq : 0 ≤ CP * L * (α₂ + α₃) := by positivity
    have hp : 0 ≤ s ^ 2 * α₀' := by positivity
    have h2 : 2 * CP * L * (α₂ + α₃) ≤ C₁₈ * (α₂ + α₃) := mul_le_mul_of_nonneg_right d8 (by positivity)
    have e : 1005 / 1000 * (1139 / 1000 * (s ^ 2 * α₀') + CP * L * (α₂ + α₃)) =
        1005 / 1000 * (1139 / 1000) * (s ^ 2 * α₀') + 1005 / 1000 * (CP * L * (α₂ + α₃)) := by ring
    have e2 : (1 + 8 * (1 / 16)) * s ^ 2 * α₀' = (3 / 2) * (s ^ 2 * α₀') := by ring
    have e3 : 2 * CP * L * (α₂ + α₃) = 2 * (CP * L * (α₂ + α₃)) := by ring
    linarith only [h1, e, e2, e3, h2, c5, hq, hp]
  exact ⟨hB2r, hCmB, hfin, hP0⟩

open Classical in
/-- **`prop:near-pairs`** (see the module documentation), for every number `C₁₇`, with `b = 1/16`. -/
theorem near_pairs (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (C₁₇ : ℝ) : NearPairsStatement hG R₀ P₀ C₁₇ := by
  classical
  obtain ⟨κ, Kb, CP, C₆, hκ, hKb, hCP, hC₆, hIII⟩ := near_iii_full G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨r₉, C₉, hr₉, hC₉, hIV⟩ := near_derived_bounds G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨C', hC'd⟩ : ∃ c : ℝ, c = |C₁₇| + 1 := ⟨_, rfl⟩
  have hC' : 1 ≤ C' := by rw [hC'd]; linarith only [abs_nonneg C₁₇]
  have hC17 : C₁₇ ≤ C' := by rw [hC'd]; linarith only [le_abs_self C₁₇]
  obtain ⟨L, hLd⟩ : ∃ l : ℝ, l = (R₀.L : ℝ) := ⟨_, rfl⟩
  have hL : 1 ≤ L := by rw [hLd]; exact_mod_cast R₀.Lpos
  obtain ⟨Cm, hCmd⟩ : ∃ c : ℝ, c = |P₀.Cmm| := ⟨_, rfl⟩
  have hCm : 0 ≤ Cm := by rw [hCmd]; exact abs_nonneg _
  obtain ⟨C₁₈, hC18d⟩ : ∃ c : ℝ, c = 1 + 2 * C' * L / κ + 2000 * C' + 20000 * C₆ * C' + 4000 * C₉ * Kb * C' * L +
      8 * Kb * C' * L / r₉ + 2000 * CP * C' ^ 2 + 2 * Cm * Kb * C' * L + 2 * CP * L := ⟨_, rfl⟩
  have hC18p : 0 < C₁₈ := by
    have : 0 ≤ C' := by linarith only [hC']
    have : 0 ≤ L := by linarith only [hL]
    rw [hC18d]; positivity
  refine ⟨1 / 16, C₁₈, by norm_num, le_rfl, hC18p, ?_⟩
  intro S Q hSL hSame hϱ hM hTor n hn j hj1 hjn α₀ α₁ α₀' α₁' α₂ α₃ hα₀ hα₁ hα₀' hα₁' hα₂ hα₃ c1 c2 c3 c4 c5
    k xb g hgb c₀ hgc hj c U J A' hrep A hAl hAs hAg hAh B' hB'l hB'n τ hτ0 hτ1
  have hSLr : (S.L : ℝ) = L := by rw [hLd]; exact_mod_cast hSL
  have hMpos : 0 < (S.L : ℝ) ^ S.mM := by have := S.Lpos; positivity
  have e_Cmm : Q.P.Cmm = P₀.Cmm := hSame.2.2.2.2.2.2.2.2.2.2.1
  -- the gauge of the cube at the representative is that of the chart `c₀`
  obtain ⟨hgs, -, hgl, wr, wc, hwr, hw⟩ := hgb _ U A' hrep
  have hgh : g.h (cubeMkPair n k A' U J) U A' = c₀.h (cubeMkPair n k A' U J) := (hgc _ U A').2
  have hgw : g.w (cubeMkPair n k A' U J) U A' = c₀.w (cubeMkPair n k A' U J) U := (hgc _ U A').1
  rw [hgh] at hgs hgl
  have hgauge : ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
      (cubeDerived Q n hn k (cubeMkPair n k A' U J) U).gauge (c₀.w (cubeMkPair n k A' U J) U) μ x =
        expU ((Complex.I * aC S) • c₀.h (cubeMkPair n k A' U J) μ x) := fun μ x hx => by
    have := g.gauge_eq _ U A' hrep μ x hx
    rw [hgw, hgh] at this
    exact this
  -- `β` and `ε'`
  obtain ⟨β, hβd⟩ : ∃ b : ℝ, b = C' * (S.L : ℝ) ^ S.mM * ((1 + 2 * (1 / 16)) * α₀') := ⟨_, rfl⟩
  obtain ⟨ε', hεd⟩ : ∃ e : ℝ, e = C' * (S.L : ℝ) ^ S.mM * ((1 + 2 * (1 / 16)) * (α₀' + α₁')) := ⟨_, rfl⟩
  have hland : landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
      (fun _ => 1) (c₀.h (cubeMkPair n k A' U J)) ≤ β := by
    rw [hβd]
    exact hgl.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC17 hMpos.le) (by positivity))
  have hsup4 : sp S.L S.k (n + 1) * sup1On S (cube4 S n k) (c₀.h (cubeMkPair n k A' U J)) ≤ β := by
    rw [hβd]
    exact hgs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC17 hMpos.le) (by positivity))
  have hw' : ∀ x ∈ fineSet S (cube0 S n k), c₀.w (cubeMkPair n k A' U J) U x = wr x * wc x ∧
      ‖((wc x : GLN) : Mat) - 1‖ ≤ ε' := fun x hx => by
    obtain ⟨h1, h2⟩ := hw x hx
    rw [hgw] at h1
    refine ⟨h1, h2.trans ?_⟩
    rw [hεd]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC17 hMpos.le) (by positivity)
  -- the numbers
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  obtain ⟨⟨hLβ, hLα, hα₃κ, hMκ, hε12, hβ0, hε0⟩, hBnum⟩ :=
    near_final_numeric (s := sp S.L S.k j / sp S.L S.k (n + 1)) (α₀ := α₀) (L := L) (Cm := Cm) (C₉ := C₉)
      (r₉ := r₉) hα₀' hα₁' hα₁ hα₂ hα₃ hMpos hL hC' hKb hCP hC₆ hC₉ hr₉ hκ hCm hC18d c1 c2 c3 c4 c5 hβd hεd
  rw [← hSLr] at hLβ hLα
  -- `eq:near-plaquettes`
  obtain ⟨hB2Kb, hB2lt, hB2l, hPl, hJl, hhol, hBan⟩ := hIII S Q hSL hSame hϱ hM hTor n hn k c₀ hj hj1 hjn c U J A'
    (α₀s := (1 + 2 * (1 / 16)) * α₀') (α₁s := (1 + 2 * (1 / 16)) * α₁') (by positivity) (by positivity) hβ0 hε0
    hε12 hα₂ hα₃.le hMκ hLβ hLα hα₃κ hrep hgauge hland hsup4 wr wc hwr hw' A hAl hAs B' hB'l hB'n τ hτ0 hτ1
  rw [hSLr] at hB2Kb hPl hJl
  obtain ⟨hB2r, hCmB, hfin, hP0⟩ := hBnum _ (norm_nonneg _) hB2Kb
  have hPα : (1 + C₆ * β) ^ 3 * (1 + C₆ * β) ^ 3 * ((1 + ε') * (1 - ε')⁻¹) * ((1 + 2 * (1 / 16)) * α₀') *
      (sp S.L S.k j / sp S.L S.k (n + 1)) ^ 2 +
      CP * ((sp S.L S.k j / sp S.L S.k (n + 1)) ^ 2 * β ^ 2 + L * α₂ + α₃) ≤ α₀ := by
    have h0 : 0 ≤ C₉ * ‖(τ : ℂ) • nearB Q n k j hj (c₀.h (cubeMkPair n k A' U J)) A + B'‖ := by positivity
    have h1 : 1 ≤ (1 + C₉ * ‖(τ : ℂ) • nearB Q n k j hj (c₀.h (cubeMkPair n k A' U J)) A + B'‖) ^ 4 :=
      one_le_pow₀ (by linarith only [h0])
    exact (le_mul_of_one_le_left hP0 h1).trans hfin
  have hCmmB : Q.P.Cmm * ‖(τ : ℂ) • nearB Q n k j hj (c₀.h (cubeMkPair n k A' U J)) A + B'‖ ≤ α₁ := by
    rw [e_Cmm]
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)).trans (by rw [← hCmd]; exact hCmB)
  have hHl := nearH_mem c _ hB2lt hB2l
  have hEc := nearE_mem c _ hHl
  rw [hgh]
  refine ⟨hB2lt, fun X hXloc hX => ?_, fun μ x => ?_⟩
  · -- the representative with the real part `id` and the complex part `𝓗(B'')`
    refine ⟨restrictSupport S (fineSet S X) (fun _ _ => 1),
      fun b => nearH c ((τ : ℂ) • nearB Q n k j hj (c₀.h (cubeMkPair n k A' U J)) A + B') b.val.1 b.val.2,
      ⟨fun b => current_mem (aC S) hG hEc _ _, fun b => ?_, fun _ => G.carrier.one_mem,
        fun μ ν x _ _ => ?_, fun B _ => ?_, fun b => hHl _ _, ?_, ?_, fun μ ν x hμν hP => ?_, ?_, ?_⟩⟩
    · show nearE (S := S) c ((τ : ℂ) • nearB Q n k j hj (c₀.h (cubeMkPair n k A' U J)) A + B') b.val.1 b.val.2 =
        expU ((Complex.I * aC S) •
          nearH c ((τ : ℂ) • nearB Q n k j hj (c₀.h (cubeMkPair n k A' U J)) A + B') b.val.1 b.val.2) * 1
      rw [nearE_apply, mul_one]
    · rw [one_value]; exact plaq_one_le S μ ν x hα₀.le j
    · rw [one_value]
      refine boxGauge_one S j B ?_
      have := gridSide_pos S S.mM j
      have hBr : 0 ≤ Q.Br := zero_le_one.trans Q.one_le_Br
      unfold boxSide
      positivity
    · exact (near_form_sup S Q hn k hM hj (by omega) c _ hB2lt hB2l X hX).trans hCmmB
    · rw [one_value]
      exact (near_form_grad S Q hn k hM hj (by omega) c _ hB2lt hB2l X hX).trans hCmmB
    · obtain ⟨p0, p1, p2, p3⟩ := hP
      rw [show pairConfig S (restrictPair S X (nearE (S := S) c ((τ : ℂ) • nearB Q n k j hj
          (c₀.h (cubeMkPair n k A' U J)) A + B')) (current (aC S) hG (nearE (S := S) c ((τ : ℂ) • nearB Q n k j hj
            (c₀.h (cubeMkPair n k A' U J)) A + B')))) = supportedConfigValue S (fineSet S X) (restrictSupport S
              (fineSet S X) (nearE (S := S) c ((τ : ℂ) • nearB Q n k j hj (c₀.h (cubeMkPair n k A' U J)) A + B')))
        from rfl, plaq_restrict_eq S X _ ⟨p0, p1, p2, p3⟩]
      exact (hPl μ ν x hμν ⟨hX p0, hX p1, hX p2, hX p3⟩).trans
        (mul_le_mul_of_nonneg_right hPα (sq_nonneg _))
    · exact second_size_of_interior_bound S hG Q.βd X _ _ hα₀.le (fun μ x => current_mem (aC S) hG hEc μ x)
        fun μ x hI => (hJl μ x (six_of_interior_sub S hX hI)).trans hPα
    · refine DerivedBounds.anti_congr (Y := X) subset_rfl (fun μ x _ => by rw [one_value])
        (fun μ x hx => (support_config_value_on S (fineSet S X) _ μ x hx).symm)
        (hIV S Q hSL hSame hϱ hM n hn k hj hj1 (by omega) c _ hB2r hB2l X hX _ α₀ hP0 hfin
          (fun μ ν x hμν hP => (hPl μ ν x hμν ⟨hX hP.1, hX hP.2.1, hX hP.2.2.1, hX hP.2.2.2⟩))
          (fun μ x hI => hJl μ x (six_of_interior_sub S hX hI)))
  · -- holomorphy
    have hfun : ∀ p : XBonds S (cube0 S n k) → Mat,
        g.h (cubeMkPair n k p U J) U p = c₀.h (cubeMkPair n k p U J) := fun p => (hgc _ U p).2
    simp only [hfun]
    obtain ⟨h1, h2⟩ := near_holo c (fun A'' : XBonds S (cube0 S n k) → Mat => c₀.h (cubeMkPair n k A'' U J)) A' A
      B' τ (analyticAt_pi_iff.2 fun μ' => analyticAt_pi_iff.2 fun y => hhol μ' y) hBan hB2lt hB2l μ x
    exact ⟨h1.differentiableAt, h2.differentiableAt⟩

end RetainedSmallField
end CoreLean

end
