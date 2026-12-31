module

public import CoreLean.JC3
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Module.AffineOneForm
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.Multilinear.Localized

/-!
# The setting of the cancellation in a sum of cell functions

The Supplement's `lem:cell-cancellation` bounds the derivative of a sum `𝔚 = ∑_□' 𝔚_□'` over the
cells `□'`, the cubes `∏_μ [M k_μ, M (k_μ + 1))`, where each `𝔚_□'` is gauge invariant and its
second derivative at zero is small on the linear forms `L^F_y` of constant curvature. The graph `𝒢`,
the functions on its edges, and the data bounds are those of Core, `lem:near-cancellation`, in
upstream's `CoreLean.RetainedNear` (`NCGraph`, `V`, `DataBounds`).

## Main definitions

* `RetainedNear.cell M k`, `RetainedNear.IsNearCell q R M k`: the cells, and the cells near `Q₂`.
* `RetainedNear.IsGaugeInvariantAt Γ r W`: hypothesis (a) of Core, `lem:near-cancellation`.
* `RetainedNear.HasNearBound Γ δ r CΦ X Φ W`: the bound of its hypothesis (b).
* `RetainedNear.onBonds Γ y A`: a form `A_ν(n)` at the bonds `⟨y + n, y + n + e_ν⟩` of `Q`, extended
  by zero to the other edges.
* `RetainedNear.CellHyp`: the hypotheses (a′), (b′), (c′) of `lem:cell-cancellation`.
* `RetainedNear.CellNumbers`, `RetainedNear.CellData`: the conditions on the numbers and the data.
* `RetainedNear.cellError δ R ϑ`, `RetainedNear.cellBracket h β ε`: the number `ε_R` and the bracket
  of `eq:cell-cancellation`.

## Main statements

* `RetainedNear.HasNearBound.isExpLocalized`: the bound (b) is the exponential localisation
  `MultilinearMap.IsExpLocalized` of the derivatives.
* `RetainedNear.IsGaugeInvariantAt.iteratedFDeriv_two_onBonds_eval`: Step 5 of the proof of
  `lem:cell-cancellation`: the exact part of an affine form contributes to the second derivative
  only through the edges which are not bonds of `Q`.

## Implementation notes

The pairs `(□', X)` form a finite type `ι`, with the cell `cells X : ℤ⁴`; `𝔚_□'` is the sum of the
terms of this cell, which is zero for a cell without terms. The sets `X` are assumed bounded, so
that their diameters are those of the source; they are not empty because they meet their cells.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `lem:cell-cancellation`.
* Core (`BALABAN_CORE.tex`), `lem:near-cancellation`.
-/

@[expose] public section

open Metric Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedNear

open VanishingMoments

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {q : P} {R : ℝ} {Ed : Type*}

/-! ### Cells -/

/-- The cell `∏_μ [M k_μ, M (k_μ + 1))` (Supplement, `lem:cell-cancellation`). -/
def cell (M : ℕ) (k : Z4) : Set P := {p | ∀ i, (M : ℝ) * k i ≤ p i ∧ p i < M * (k i + 1)}

/-- The cell is near: its `ℓ^∞`-distance from `Q₂` is less than `R / 2`. -/
def IsNearCell (q : P) (R : ℝ) (M : ℕ) (k : Z4) : Prop :=
  ∃ x ∈ cell M k, ∃ z ∈ cube q R, ∀ i, |x i - z i| < R / 2

/-- The points of a near cell are within `R + R / 2 + M` of the centre of `Q`. -/
theorem IsNearCell.abs_sub_lt {M : ℕ} {k : Z4} (h : IsNearCell q R M k) {p : P}
    (hp : p ∈ cell M k) (i : Fin 4) : |p i - q i| < R + R / 2 + M := by
  obtain ⟨x, hx, z, hz, hxz⟩ := h
  have h₁ := abs_lt.1 (hxz i)
  have h₂ := abs_le.1 (hz i)
  have h₃ := hx i
  have h₄ := hp i
  rw [abs_lt]
  constructor <;> linarith

/-! ### The hypotheses on one function -/

/-- **Hypothesis (a) of Core, `lem:near-cancellation`**, for a function `W` on the polydisc of
radius `2r`: the invariance `W(T_v B'') = W(B'')` for small `λ` and `B''`, `DW(0) = 0`, and
`D²W(0)[dλ, B₁] = 0`. -/
structure IsGaugeInvariantAt [Fintype Ed] (Γ : NCGraph q R Ed) (r : ℝ) (W : V hG Ed → ℂ) :
    Prop where
  inv (lam : P → gc hG) (B'' : V hG Ed) :
    (∀ c, ‖lam (Γ.src c)‖ ≤ r / 32 ∧ ‖lam (Γ.tgt c)‖ ≤ r / 32) → ‖B''‖ ≤ r / 32 →
      ∀ B' : V hG Ed, (∀ c, (B' c : Matrix (Fin N) (Fin N) ℂ) = Tv Γ lam B'' c) → W B' = W B''
  fderiv_zero : fderiv ℂ W 0 = 0
  iteratedFDeriv_two_dl (lam : P → gc hG) (B₁ : V hG Ed) :
    iteratedFDeriv ℂ 2 W 0 ![dl Γ lam, B₁] = 0

/-- **The bound of hypothesis (b) of Core, `lem:near-cancellation`**, for a function `W` with the
set `X` and the number `Φ`: for `1 ≤ m ≤ 4` and `‖B''‖ ≤ r`, `|D^m W(B'')[B₁, …, B_m]| ≤ Φ (C_Φ /
r)^m e^{-δ max_i dist(X, supp B_i)} ∏ ‖B_i‖`. As in upstream's `NCHyp`, the distance of `X` from
`supp B_i` is given by its lower bounds `D`. -/
def HasNearBound [Fintype Ed] (Γ : NCGraph q R Ed) (δ r CΦ : ℝ) (X : Set P) (Φ : ℝ)
    (W : V hG Ed → ℂ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 4 → ∀ B'' : V hG Ed, ‖B''‖ ≤ r → ∀ (Bs : Fin m → V hG Ed) (i : Fin m)
    (D : ℝ), (∀ c, Bs i c ≠ 0 → D ≤ infDist (Γ.src c) X ∧ D ≤ infDist (Γ.tgt c) X) →
      ‖iteratedFDeriv ℂ m W B'' Bs‖ ≤ Φ * (CΦ / r) ^ m * Real.exp (-δ * D) * ∏ j, ‖Bs j‖

/-- **The bound (b) is an exponential localisation** of the derivatives, with the distances
`min (dist(c₋, X)) (dist(c₊, X))` of the edges `c` from `X`. -/
theorem HasNearBound.isExpLocalized [Fintype Ed] {Γ : NCGraph q R Ed} {δ r CΦ Φ : ℝ} {X : Set P}
    {W : V hG Ed → ℂ} (h : HasNearBound Γ δ r CΦ X Φ W) {m : ℕ} (hm₁ : 1 ≤ m) (hm₄ : m ≤ 4)
    {B'' : V hG Ed} (hB'' : ‖B''‖ ≤ r) :
    (iteratedFDeriv ℂ m W B'').toMultilinearMap.IsExpLocalized (Φ * (CΦ / r) ^ m) δ
      fun c ↦ min (infDist (Γ.src c) X) (infDist (Γ.tgt c) X) := fun F i t ht ↦
  h m hm₁ hm₄ B'' hB'' F i t fun c hc ↦ le_min_iff.1 (ht c hc)

/-- The terms of Core, `lem:near-cancellation`, satisfy the bound (b). -/
theorem NCHyp.hasNearBound [Fintype Ed] [DecidableEq Ed] {Γ : NCGraph q R Ed} {ι : Type*}
    [Fintype ι] {δ r CΦ Φ0 ϑ : ℝ} {Xs : ι → Set P} {Wf : ι → V hG Ed → ℂ} {Φx : ι → ℝ}
    (H : NCHyp hG Γ δ r CΦ Φ0 ϑ Xs Wf Φx) (X : ι) :
    HasNearBound Γ δ r CΦ (Xs X) (Φx X) (Wf X) :=
  H.bnd X

/-! ### Forms at the bonds of `Q` -/

/-- The function `𝟏_Q A` on the edges, for a form `A_ν(n)`: its value at the bond
`⟨y + n, y + n + e_ν⟩` of `Q` is `A_ν(n)`, and it vanishes at the other edges. -/
def onBonds (Γ : NCGraph q R Ed) (y : Z4) (A : Fin 4 → (Fin 4 → ℝ) → gc hG) : V hG Ed :=
  Function.extend Γ.bond (fun b ↦ A b.1.2 fun i ↦ ((b.1.1 - y) i : ℝ)) 0

@[simp]
theorem onBonds_bond (Γ : NCGraph q R Ed) (y : Z4) (A : Fin 4 → (Fin 4 → ℝ) → gc hG)
    (b : BondQ q R) : onBonds Γ y A (Γ.bond b) = A b.1.2 fun i ↦ ((b.1.1 - y) i : ℝ) :=
  Γ.bond_inj.extend_apply _ _ _

theorem onBonds_of_forall_ne (Γ : NCGraph q R Ed) (y : Z4) (A : Fin 4 → (Fin 4 → ℝ) → gc hG)
    {c : Ed} (hc : ∀ b, Γ.bond b ≠ c) : onBonds Γ y A c = 0 :=
  Function.extend_apply' _ _ _ fun ⟨b, hb⟩ ↦ hc b hb

/-- The restriction to the edges other than the bonds of `Q` vanishes at the bonds of `Q`. -/
@[simp]
theorem outF_bond (Γ : NCGraph q R Ed) (F : V hG Ed) (b : BondQ q R) : outF Γ F (Γ.bond b) = 0 :=
  ite_eq_left ⟨b, rfl⟩

/-- The restriction to the edges other than the bonds of `Q` keeps the values at these edges. -/
theorem outF_of_forall_ne (Γ : NCGraph q R Ed) (F : V hG Ed) {c : Ed} (hc : ∀ b, Γ.bond b ≠ c) :
    outF Γ F c = F c :=
  ite_eq_right fun ⟨b, hb⟩ ↦ hc b hb

/-- **An affine form is exact up to its curvature** (Supplement, `lem:cell-cancellation`, Step 5),
on the edges of `𝒢`: `𝟏_Q A = dμ + 𝟏_Q L^F_y - 𝟏_o dμ` for `A_ν(n) = g_ν + ∑_κ n_κ G_{κν}` and `F =
G - Gᵀ`, where `𝟏_o` is the restriction to the edges other than the bonds of `Q`. -/
theorem onBonds_eval (Γ : NCGraph q R Ed) (y : Z4) (g : Fin 4 → gc hG)
    (S : Fin 4 → Fin 4 → gc hG) :
    onBonds Γ y (AffineOneForm.eval g S) =
      dl Γ (fun w ↦ AffineOneForm.potential g S fun i ↦ w i - y i) +
        (onBonds Γ y (AffineOneForm.linearOfCurvature fun κ ν ↦ S κ ν - S ν κ) -
          outF Γ (dl Γ fun w ↦ AffineOneForm.potential g S fun i ↦ w i - y i)) := by
  classical
  funext c
  by_cases hc : ∃ b, Γ.bond b = c
  · obtain ⟨b, rfl⟩ := hc
    have htgt : (fun i ↦ lpt (b.1.1 + ev b.1.2) i - (y i : ℝ)) =
        (fun i ↦ ((b.1.1 - y) i : ℝ)) + Pi.single b.1.2 1 := by
      funext i
      by_cases hi : i = b.1.2
      · subst hi
        simp [add_sub_right_comm]
      · simp [hi]
    have hsrc : (fun i ↦ lpt b.1.1 i - (y i : ℝ)) = fun i ↦ ((b.1.1 - y) i : ℝ) := by
      funext i
      simp
    rw [Pi.add_apply, Pi.sub_apply, outF_bond, onBonds_bond, onBonds_bond, sub_zero, dl, Γ.src_bond,
      Γ.tgt_bond, htgt, hsrc]
    exact AffineOneForm.eval_eq_potential_add_linearOfCurvature g S b.1.2 _
  · have hc' : ∀ b, Γ.bond b ≠ c := fun b hb ↦ hc ⟨b, hb⟩
    rw [Pi.add_apply, Pi.sub_apply, outF_of_forall_ne Γ _ hc', onBonds_of_forall_ne Γ y _ hc',
      onBonds_of_forall_ne Γ y _ hc', zero_sub, add_neg_cancel]

/-- **Step 5 of the proof of `lem:cell-cancellation`** (Supplement): for a gauge-invariant function
the exact part `dμ` of an affine form drops out of the second derivative at zero, so that
`D²W(0)[𝟏_Q A, ·] = D²W(0)[𝟏_Q L^F_y - 𝟏_o dμ, ·]`. -/
theorem IsGaugeInvariantAt.iteratedFDeriv_two_onBonds_eval [Fintype Ed] {Γ : NCGraph q R Ed}
    {r : ℝ} {W : V hG Ed → ℂ} (h : IsGaugeInvariantAt Γ r W) (y : Z4) (g : Fin 4 → gc hG)
    (S : Fin 4 → Fin 4 → gc hG) (B₁ : V hG Ed) :
    iteratedFDeriv ℂ 2 W 0 ![onBonds Γ y (AffineOneForm.eval g S), B₁] =
      iteratedFDeriv ℂ 2 W 0
        ![onBonds Γ y (AffineOneForm.linearOfCurvature fun κ ν ↦ S κ ν - S ν κ) -
          outF Γ (dl Γ fun w ↦ AffineOneForm.potential g S fun i ↦ w i - y i), B₁] := by
  have hd := h.iteratedFDeriv_two_dl (fun w ↦ AffineOneForm.potential g S fun i ↦ w i - y i) B₁
  rw [iteratedFDeriv_two_apply] at hd ⊢
  rw [iteratedFDeriv_two_apply, onBonds_eval]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hd ⊢
  rw [map_add, add_apply, hd, zero_add]

/-! ### The hypotheses of the lemma -/

section CellHyp

variable {ι : Type*} [Fintype ι]

/-- The function `𝔚_□' = ∑_{X ∈ 𝒳_□'} 𝔚_{□',X}` of the cell `□'` with the index `k`. -/
def cellSum (cells : ι → Z4) (Wf : ι → V hG Ed → ℂ) (k : Z4) (B : V hG Ed) : ℂ :=
  ∑ X with cells X = k, Wf X B

/-- **The hypotheses (a′), (b′), (c′) of `lem:cell-cancellation`** (Supplement) on
`𝔚 = ∑_□' ∑_X 𝔚_{□',X}`, with the pairs `(□', X)` in the finite type `ι`, for the cells of side `M`,
the rate `δ`, the radius `r`, and the numbers `C_Φ`, `Φ⁰`, `ϑ` and `Φ⁰_{□',X}`. In (c′) the norm
`|F|` is the largest of the norms `‖F_{κν}‖`. -/
structure CellHyp (hG : G.LieInput) [Fintype Ed] (Γ : NCGraph q R Ed) (δ r CΦ Φ0 ϑ : ℝ) (M : ℕ)
    (cells : ι → Z4) (Xs : ι → Set P) (Wf : ι → V hG Ed → ℂ) (Φx : ι → ℝ) : Prop where
  isBounded : ∀ X, Bornology.IsBounded (Xs X)
  meets : ∀ X, (Xs X ∩ cell M (cells X)).Nonempty
  analyticOnNhd : ∀ X, AnalyticOnNhd ℂ (Wf X) (ball 0 (2 * r))
  /-- (a′) -/
  isGaugeInvariantAt : ∀ k, IsGaugeInvariantAt Γ r (cellSum cells Wf k)
  /-- (b′), the bound -/
  hasNearBound : ∀ X, HasNearBound Γ δ r CΦ (Xs X) (Φx X) (Wf X)
  nonneg : ∀ X, 0 ≤ Φx X
  /-- (b′), the first part of `eq:near-cancellation-sum` -/
  sum_le : ∀ x ∈ cube q (4 * R), ∑ X, Φx X * (2 + diam (Xs X)) ^ 16 *
    Real.exp (-δ * infDist x (Xs X) / 64) ≤ Φ0
  /-- (b′), the second part of `eq:near-cancellation-sum`, with `R / 4` in the place of `R` -/
  sum_large_le : ∀ x ∈ cube q (4 * R), ∑ X with R / 4 ≤ diam (Xs X),
    Φx X * (2 + diam (Xs X)) ^ 16 * Real.exp (-δ * infDist x (Xs X) / 64) ≤ ϑ * Φ0
  /-- (c′) -/
  curvature : ∀ k, IsNearCell q R M k → ∀ y : Z4, lpt y ∈ cell M k →
    ∀ F F' : Fin 4 → Fin 4 → gc hG, (∀ κ ν, F ν κ = -F κ ν) → (∀ κ ν, F' ν κ = -F' κ ν) →
      ‖iteratedFDeriv ℂ 2 (cellSum cells Wf k) 0
        ![onBonds Γ y (AffineOneForm.linearOfCurvature F),
          onBonds Γ y (AffineOneForm.linearOfCurvature F')]‖ ≤
        ϑ * (CΦ / r) ^ 2 * Φ0 * R ^ 2 * ‖F‖ * ‖F'‖

variable [Fintype Ed] {Γ : NCGraph q R Ed} {δ r CΦ Φ0 ϑ : ℝ} {M : ℕ} {cells : ι → Z4}
  {Xs : ι → Set P} {Wf : ι → V hG Ed → ℂ} {Φx : ι → ℝ}

namespace CellHyp

theorem nonempty (H : CellHyp hG Γ δ r CΦ Φ0 ϑ M cells Xs Wf Φx) (X : ι) : (Xs X).Nonempty :=
  (H.meets X).left

/-- `𝔚` is holomorphic on the polydisc of radius `2r`. -/
theorem analyticOnNhd_Wsum (H : CellHyp hG Γ δ r CΦ Φ0 ϑ M cells Xs Wf Φx) :
    AnalyticOnNhd ℂ (Wsum Wf) (ball 0 (2 * r)) :=
  Finset.analyticOnNhd_fun_sum _ fun X _ ↦ H.analyticOnNhd X

/-- The derivative of `𝔚_□'` is the sum of those of its terms. -/
theorem fderiv_cellSum (H : CellHyp hG Γ δ r CΦ Φ0 ϑ M cells Xs Wf Φx) (k : Z4) {B : V hG Ed}
    (hB : B ∈ ball 0 (2 * r)) :
    fderiv ℂ (cellSum cells Wf k) B = ∑ X with cells X = k, fderiv ℂ (Wf X) B :=
  fderiv_fun_sum fun X _ ↦ (H.analyticOnNhd X B hB).differentiableAt

/-- The derivative of `𝔚` is the sum of those of its terms. -/
theorem fderiv_Wsum (H : CellHyp hG Γ δ r CΦ Φ0 ϑ M cells Xs Wf Φx) {B : V hG Ed}
    (hB : B ∈ ball 0 (2 * r)) : fderiv ℂ (Wsum Wf) B = ∑ X, fderiv ℂ (Wf X) B :=
  fderiv_fun_sum fun X _ ↦ (H.analyticOnNhd X B hB).differentiableAt

/-- `D𝔚 = ∑_□' D𝔚_□'`, over the cells which have terms. -/
theorem fderiv_Wsum_eq_sum_cellSum (H : CellHyp hG Γ δ r CΦ Φ0 ϑ M cells Xs Wf Φx) {B : V hG Ed}
    (hB : B ∈ ball 0 (2 * r)) :
    fderiv ℂ (Wsum Wf) B = ∑ k ∈ univ.image cells, fderiv ℂ (cellSum cells Wf k) B := by
  rw [H.fderiv_Wsum hB, ← sum_fiberwise_of_maps_to fun X _ ↦ mem_image_of_mem cells (mem_univ X)]
  exact sum_congr rfl fun k _ ↦ (H.fderiv_cellSum k hB).symm

/-- `D𝔚(0) = 0`, by (a′). -/
theorem fderiv_Wsum_zero (H : CellHyp hG Γ δ r CΦ Φ0 ϑ M cells Xs Wf Φx) (hr : 0 < r) :
    fderiv ℂ (Wsum Wf) 0 = 0 := by
  rw [H.fderiv_Wsum_eq_sum_cellSum (mem_ball_self (by positivity))]
  exact sum_eq_zero fun k _ ↦ (H.isGaugeInvariantAt k).fderiv_zero

end CellHyp

end CellHyp

/-! ### The numbers and the data -/

/-- **The conditions on the numbers of `lem:cell-cancellation`** (Supplement): `δ ∈ (0, 1]`, `M ≥ 1`
with `4 M ≤ R` and `δ M ≤ 128`, `h = M / R`, `r ∈ (0, 1]`, `C_Φ ≥ 1`, `Φ⁰ > 0`, `ϑ ≥ 0`, and
`α, α', β ∈ (0, 1]`. -/
structure CellNumbers (M : ℕ) (R h δ r CΦ Φ0 ϑ α α' β : ℝ) : Prop where
  δ_pos : 0 < δ
  δ_le : δ ≤ 1
  one_le_M : 1 ≤ M
  four_mul_le : 4 * M ≤ R
  δ_mul_le : δ * M ≤ 128
  h_eq : h = M / R
  r_pos : 0 < r
  r_le : r ≤ 1
  one_le_CΦ : 1 ≤ CΦ
  Φ0_pos : 0 < Φ0
  ϑ_nonneg : 0 ≤ ϑ
  α_pos : 0 < α
  α_le : α ≤ 1
  α'_pos : 0 < α'
  α'_le : α' ≤ 1
  β_pos : 0 < β
  β_le : β ≤ 1

namespace CellNumbers

variable {M : ℕ} {h δ r CΦ Φ0 ϑ α α' β : ℝ} (hn : CellNumbers M R h δ r CΦ Φ0 ϑ α α' β)

include hn

theorem M_pos : (0 : ℝ) < M := by exact_mod_cast hn.one_le_M

theorem four_le_R : 4 ≤ R := by
  have : (1 : ℝ) ≤ M := by exact_mod_cast hn.one_le_M
  linarith [hn.four_mul_le]

theorem h_pos : 0 < h := by
  rw [hn.h_eq]
  exact div_pos hn.M_pos (by linarith [hn.four_le_R])

theorem h_le : h ≤ 1 / 4 := by
  rw [hn.h_eq, div_le_iff₀ (by linarith [hn.four_le_R])]
  linarith [hn.four_mul_le]

theorem R_mul_h : R * h = M := by
  rw [hn.h_eq, mul_div_cancel₀ _ (by linarith [hn.four_le_R])]

theorem CΦ_div_nonneg : 0 ≤ CΦ / r := div_nonneg (by linarith [hn.one_le_CΦ]) hn.r_pos.le

/-- The conditions are those of the data `ε B`, for `0 < ε ≤ 1`. -/
theorem smul {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    CellNumbers M R h δ r CΦ Φ0 ϑ (ε * α) α' β :=
  { hn with
    α_pos := mul_pos hε hn.α_pos
    α_le := (mul_le_of_le_one_left hn.α_pos.le hε₁).trans hn.α_le }

end CellNumbers

/-- The number `ε_R = ϑ + e^{-δR/8}` of `eq:cell-cancellation` (Supplement). -/
def cellError (δ R ϑ : ℝ) : ℝ := ϑ + Real.exp (-δ * R / 8)

theorem le_cellError (δ R ϑ : ℝ) : ϑ ≤ cellError δ R ϑ :=
  le_add_of_nonneg_right (Real.exp_pos _).le

theorem cellError_nonneg {ϑ : ℝ} (hϑ : 0 ≤ ϑ) (δ R : ℝ) : 0 ≤ cellError δ R ϑ :=
  hϑ.trans (le_cellError δ R ϑ)

/-- The bracket `h^β + h⁻⁴ ε` of `eq:cell-cancellation` (Supplement). -/
def cellBracket (h β ε : ℝ) : ℝ := h ^ β + (h⁻¹) ^ 4 * ε

theorem cellBracket_nonneg {h ε : ℝ} (hh : 0 ≤ h) (hε : 0 ≤ ε) (β : ℝ) : 0 ≤ cellBracket h β ε :=
  add_nonneg (Real.rpow_nonneg hh β) (mul_nonneg (by positivity) hε)

/-- **The data `B` and `δB`** of Core, `lem:near-cancellation`: both vanish outside the bonds of `Q`
and satisfy `eq:near-cancellation-data`, with `α` and `α'`, and `δB` vanishes at the bonds whose
first end is not in `Q₂`. -/
structure CellData (Γ : NCGraph q R Ed) (h α α' β : ℝ) (B δB : V hG Ed) : Prop where
  data : DataBounds Γ h α β B
  dataVariation : DataBounds Γ h α' β δB
  eq_zero (b : BondQ q R) : lpt b.1.1 ∉ cube q R → δB (Γ.bond b) = 0

/-- `‖B‖ ≤ h α` for data with `eq:near-cancellation-data`. -/
theorem DataBounds.norm_le [Fintype Ed] {Γ : NCGraph q R Ed} {h α β : ℝ} {B : V hG Ed}
    (hB : DataBounds Γ h α β B) (hα : 0 ≤ h * α) : ‖B‖ ≤ h * α :=
  (pi_norm_le_iff_of_nonneg hα).2 fun c ↦ data_norm_le Γ hB hα c

end CoreLean.RetainedNear

end
