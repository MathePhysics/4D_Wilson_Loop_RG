/-
The bounds of `G`, steps (b), (c), and the bounds in `L²` (BALABAN_CORE.tex, the proof of `thm:walks`), in abstract form:

* `BB_before_series` ((b): "Since `G𝒟J = Σ_R^T(G_0𝒟J)`, the bound of `F_□𝒟` gives that of `w ≔ G𝒟J`"): if `E` has the block
  bound `(b_E, p, δ)` and `Σ_R^T = I + (Σ_R^T - I)` with `Σ_R^T - I` of the bound `(2b, 0, δ/2)`, then `Σ_R^TE` has the block
  bound `(b_E + cL^{|p|}·2b·b_E, p, δ/4)`;
* `series_right` ((c): "Since `Σ_R = I + Σ_RR`, we have `G𝒟'λ = G_0𝒟'λ + G_0Σ_R(R𝒟'λ)`"): the identity
  `G_0S = G_0 + G_0SR` for a right and left inverse `S` of `I - R`;
* `L2_block_pair` ("Lemma~\ref{lem:block-interpolation}, applied to `Σ_R - I` between two blocks, gives
  `‖1_{Δ(y)}(Σ_R - I)f‖₂ ≤ 2c_Ib_Re^{-2^{-12}δd(y, y')}‖f‖₂`"): from the bounds in the supremum norm of an operator and of its
  transpose between the blocks of `y'` and `y`, the bound in `L²` between them, `‖1_YTf‖₂² ≤ N³(be^{-δd(y,y')})²‖f‖₂²`.

The bounds of `G` in `L²` are then block bounds for the block norms of `L²` and follow from `BB_after_series` and
`BB_before_series` with these norms (subadditive by the triangle inequality in `L²`).
-/
module

public import CoreLean.WalkGBounds

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkGSeries

open BlockCalc

variable {β : Type*} [Fintype β] [DecidableEq β] {V W : Type*}

/-- **The block bound before the series**: `Σ_R^TE = E + (Σ_R^T - I)E`. -/
theorem BB_before_series [AddCommGroup W] {a : β → ℝ} {d : β → β → ℝ} (ha : ∀ y, 0 < a y)
    (hd : ∀ y z, 0 ≤ d y z) (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) {L ε : ℝ} (hL : 1 ≤ L) (hε : 0 ≤ ε)
    (hup : ∀ y z, a z ≤ L * a y * Real.exp (ε * d y z))
    (hdn : ∀ y z, (a z)⁻¹ ≤ L * (a y)⁻¹ * Real.exp (ε * d y z))
    {nrm₁ : V → β → ℝ} {nrm₂ : W → β → ℝ} (hn₁ : ∀ v y, 0 ≤ nrm₁ v y) (hn₂ : ∀ v y, 0 ≤ nrm₂ v y)
    (hsub₂ : ∀ u v y, nrm₂ (u + v) y ≤ nrm₂ u y + nrm₂ v y)
    (E : V → W) (St S1 : W → W) (hS : ∀ w, St w = w + S1 w) {bE b δ c : ℝ} {p : ℤ}
    (hbE : 0 ≤ bE) (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hεp : (p.natAbs : ℝ) * ε ≤ 1 / 2 * (δ / 2) / 2)
    (hsum : ∀ y, ∑ z, Real.exp (-(1 / 2 * (δ / 2) / 2 * d y z)) ≤ c)
    (hE : BB a d E nrm₁ nrm₂ Finset.univ Finset.univ bE p δ)
    (hS1 : BB a d S1 nrm₂ nrm₂ Finset.univ Finset.univ (2 * b) 0 (δ / 2)) :
    BB a d (St ∘ E) nrm₁ nrm₂ Finset.univ Finset.univ (bE + c * L ^ p.natAbs * (2 * b * bE)) p (δ / 4) := by
  have hba : ∀ y, 0 ≤ bE * a y ^ p := fun y => mul_nonneg hbE (zpow_pos (ha y) p).le
  have hE2 : BB a d E nrm₁ nrm₂ Finset.univ Finset.univ bE p (δ / 2) :=
    BB_rate_mono hd hn₁ (fun y _ => hba y) (by linarith) hE
  have hc := BB_comp ha hd hd_tri hL hε hup hdn hn₁ hn₂ (by positivity) hbE (by positivity)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hεp hsum hS1 hE2
  have hc' : BB a d (S1 ∘ E) nrm₁ nrm₂ Finset.univ Finset.univ (c * L ^ p.natAbs * (2 * b * bE)) p (δ / 4) := by
    have e1 : (1 - 1 / 2 : ℝ) * (δ / 2) = δ / 4 := by ring
    rw [e1, zero_add] at hc
    exact hc
  have hE4 : BB a d E nrm₁ nrm₂ Finset.univ Finset.univ bE p (δ / 4) :=
    BB_rate_mono hd hn₁ (fun y _ => hba y) (by linarith) hE
  have e : (St ∘ E) = fun f => E f + (S1 ∘ E) f := funext fun f => by simp only [Function.comp, hS]
  rw [e]
  exact BB_add hsub₂ hn₂ hE4 hc'

/-- **`G_0S = G_0 + G_0SR`** for `S(I - R) = I`. -/
theorem series_right {R : Type*} [Ring R] (G0 S Rm : R) (hS : S * (1 - Rm) = 1) : G0 * S = G0 + G0 * S * Rm := by
  have : S = 1 + S * Rm := by
    have h := hS
    rw [mul_sub, mul_one] at h
    rw [← h]; abel
  conv_lhs => rw [this]
  rw [mul_add, mul_one, mul_assoc]

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open BlockInterp in
open scoped Classical in
/-- **The bound in `L²` between two blocks** from the bounds in the supremum norm of an operator and of its transpose
between them. -/
theorem L2_block_pair {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι] [NeZero N] (a4 : ℝ)
    (ha : 0 ≤ a4) (T Tt : (ι → X → Mat) →ₗ[ℂ] (ι → X → Mat))
    (hpair : ∀ f φ, ∑ x, ∑ i, ntr (T f i x * φ i x) = ∑ x', ∑ i', ntr (f i' x' * Tt φ i' x'))
    (Y Y' : Finset X) {k : ℝ} (hk : 0 ≤ k)
    (hT : ∀ f M, (∀ i x, ‖f i x‖ ≤ M) → (∀ i x, x ∉ Y' → f i x = 0) → ∀ x ∈ Y, ∀ i, ‖T f i x‖ ≤ k * M)
    (hTt : ∀ φ M, (∀ i x, ‖φ i x‖ ≤ M) → (∀ i x, x ∉ Y → φ i x = 0) → ∀ x ∈ Y', ∀ i, ‖Tt φ i x‖ ≤ k * M)
    (f : ι → X → Mat) (hf : ∀ i x, x ∉ Y' → f i x = 0) :
    ∑ x ∈ Y, a4 * ∑ i, hs2 (T f i x) ≤ (N : ℝ) ^ 3 * k * k * ∑ x, a4 * ∑ i, hs2 (f i x) :=
  block_interpolation a4 ha T Tt hpair Y Y' hk hk hT hTt f hf

end WalkGSeries
end CoreLean

end
