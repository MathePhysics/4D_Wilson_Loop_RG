module

public import CoreLean.WilsonLoop.Core.MinimalSymbolBound
public import CoreLean.WilsonLoop.Core.OneLoopTotal
public import CoreLean.WilsonLoop.Core.SecondOrderVanishingMatrix

/-!
# The bounds of the symbol of a term of the current from a split

Supplement `S-prop:current-terms` bounds the symbol `Π^{(k)}_𝒥` of the term of the current of the
step `k + 1`.  Its proof writes the part of the second order of `𝒥^{(k)}` as
`⟨Δ_{k+1}B, τB⟩ + ½ ⟨Δ_{k+1}B, R̃ Δ_{k+1}B⟩` (step (c), `S-eq:current-polarisation-split`), with
the leg `j₁ = Q_{k+1}^T Δ_{k+1} B` of `S-eq:current-leg`, `‖Δ_{k+1}(p)‖ ≤ C γ₁ |p|²`, the vertex
`τ = Q_{k+1} Θ₁` and the loop `R̃ = Q_{k+1} 𝓕_{jj} Q_{k+1}^T`, bounds `τ` and `R̃` by
`S-lem:one-loop-lipschitz` (step (d)), shows that `τ` annihilates the gradients (step (e)), and
concludes with `S-lem:second-order-vanishing`(b) (step (f)).

This file proves step (f) for a split along a given leg (`CurrentPolarisationSplit`): a symbol
`R = Δ^* τ + τ'^* Δ + Δ^* R̃ Δ`, with a leg `Δ` which has the properties of `S-eq:current-leg`
(`IsCurrentLeg`) and factors which have those of steps (d)–(e), has the bounds of
`S-prop:current-terms` (`IsCurrentTermSymbol`), with a constant which depends only on the
constant of the split.  The source's leg, the symbol `Δ̂_{k+1}` of the minimal form, is a leg
(`isCurrentLeg_minimalSymbol`).

## Main definitions

* `CoreLean.WilsonLoop.IsCurrentLeg Δ C`: `Δ` annihilates the gradients and
  `‖Δ(θ)‖ ≤ C |θ|²`, `‖Δ(θ)‖ ≤ C`.
* `CoreLean.WilsonLoop.polarisationSplitForm Δ τ τ' ρ`: the form `Δ^* τ + τ'^* Δ + Δ^* ρ Δ` of
  `S-eq:current-polarisation-split`, with its adjoint, its kernels, its norm and its continuity.
* `CoreLean.WilsonLoop.CurrentPolarisationSplit R Δ C`: the symbol `R` is
  `Δ^* τ + τ'^* Δ + Δ^* R̃ Δ` with vertices `τ`, `τ'` which annihilate the gradients and are
  `C`-Lipschitz at `0` on `|θ| ≤ π`, and a loop `R̃`, all bounded by `C`.
* `CoreLean.WilsonLoop.currentTermSplitConst C`: the constant of the bounds which follow.
* `CoreLean.WilsonLoop.IsCurrentVertex τ C`: `τ` annihilates the gradients, is `C`-Lipschitz at `0`
  on `|θ| ≤ π` and bounded by `C`, as the vertices of a split.
* `CoreLean.WilsonLoop.CurrentPolarisationSplit.ofEqOn`: a split from vertices and a loop which
  split the symbol on a set of momenta, off which it vanishes.

## Main statements

* `CoreLean.WilsonLoop.isCurrentLeg_minimalSymbol`: `Δ̂_k` is a leg, with a constant uniform in
  `k` (`S-eq:current-leg`).
* `CoreLean.WilsonLoop.CurrentPolarisationSplit.isCurrentTermSymbol`: **step (f) of the proof of
  `S-prop:current-terms`**.
* `CoreLean.WilsonLoop.IsCurrentVertex.norm_le_mul`, `.indicator`: a vertex is `O(|θ|)`
  (`S-lem:second-order-vanishing`(b)), and its cut-off to any set of momenta is a vertex.

## Implementation notes

* **The vertices and the loop are abstract.**  The leg of a split is a parameter, so that a
  split along `Δ̂_{k+1}` (`minimalSymbol`) is the source's; the vertices and the loop are data of
  the structure, not the source's `τ = Q_{k+1} Θ₁` and `R̃ = Q_{k+1} 𝓕_{jj} Q_{k+1}^T`, which are
  not yet defined in Lean.  Naming the leg does not make a split carry more than the conclusion:
  on `[-π, π]⁴ \ {0}`, `Δ̂_{k+1}(θ)` is invertible on `v(θ)^⊥` with an inverse of norm
  `O(|θ|⁻²)` (the lower bound of `S-eq:coarse-action-bounds`), so a symbol `R` with the bounds of
  `IsCurrentTermSymbol` which vanishes off `(-π, π]⁴ \ {0}` has the split `τ = Δ̂_{k+1}^+ R`,
  `τ' = 0`, `R̃ = 0` along it, up to the constant.  The split carries the content of steps
  (a)–(e) only once its vertex and loop are the named symbols of the source.
* The source's split has one vertex, `⟨Δ_{k+1}B, τB⟩`; the split here has the two orders
  `Δ^* τ + τ'^* Δ` of the sesquilinear symbol, so that it covers either convention for the symbol
  of a second-order coefficient.
* `|θ|` is `(∑_μ θ_μ²)^{1/2}`, as in `IsCurrentTermSymbol`.

## References

* Supplement `S-prop:current-terms` (steps (c)–(f) of its proof), `S-eq:current-leg`,
  `S-eq:current-polarisation-split`, `S-lem:second-order-vanishing`(b),
  `S-lem:one-loop-lipschitz`.
-/

@[expose] public section

open Filter Matrix CoreLean.MomentumSymbols
open scoped Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The leg -/

/-- **A leg of a split of the symbol of a term of the current** (Supplement `S-eq:current-leg`:
the leg `j₁ = Q_{k+1}^T Δ_{k+1} B`, with `‖Δ_{k+1}(p)‖ ≤ C γ₁ |p|²`): `Δ(θ)` annihilates the
gradients, `Δ(θ) v(θ) = 0` with `v(θ) = (e^{iθ_μ} - 1)_μ` (`MomentumSymbols.d1sym`), and
`‖Δ(θ)‖ ≤ C |θ|²`, `‖Δ(θ)‖ ≤ C` for all `θ`, `|θ|² = ∑_μ θ_μ²`. -/
structure IsCurrentLeg (Δ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ) (C : ℝ) : Prop where
  /-- The leg annihilates the gradients. -/
  mulVec_d1sym : ∀ θ, Δ θ *ᵥ d1sym θ = 0
  /-- `‖Δ(θ)‖ ≤ C |θ|²`. -/
  norm_le_sq : ∀ θ, ‖Δ θ‖ ≤ C * ∑ μ, θ μ ^ 2
  /-- `‖Δ(θ)‖ ≤ C`. -/
  norm_le : ∀ θ, ‖Δ θ‖ ≤ C

theorem IsCurrentLeg.mono {Δ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ} {C C' : ℝ}
    (h : IsCurrentLeg Δ C) (hC : C ≤ C') : IsCurrentLeg Δ C' where
  mulVec_d1sym := h.mulVec_d1sym
  norm_le_sq θ := (h.norm_le_sq θ).trans (by gcongr)
  norm_le θ := (h.norm_le θ).trans hC

/-- **The source's leg** (Supplement `S-eq:current-leg`): the symbol `Δ̂_k` of the minimal form is
a leg, with the constant `80 γ'_1`, uniformly in the scale `k` (`2r + 1 = L^k`)
(`norm_minimalSymbol_le_sum_sq`, `norm_minimalSymbol_le`, `minimalSymbol_mulVec_d1sym`). -/
theorem isCurrentLeg_minimalSymbol (r : ℕ) :
    IsCurrentLeg (minimalSymbol r) (80 * minimalFormUpperConst) where
  mulVec_d1sym := minimalSymbol_mulVec_d1sym r
  norm_le_sq θ := (norm_minimalSymbol_le_sum_sq r θ).trans <| by
    have := minimalFormUpperConst_pos
    gcongr
    norm_num
  norm_le := norm_minimalSymbol_le r

/-! ### The form of the split -/

section Form

variable {m n α : Type*} [Fintype m]

/-- **The form of the split of `S-eq:current-polarisation-split`**:
`Δ^* τ + τ'^* Δ + Δ^* ρ Δ`, for a leg `Δ`, vertices `τ`, `τ'` and a loop `ρ`. -/
def polarisationSplitForm [NonUnitalNonAssocSemiring α] [Star α] (Δ τ τ' : Matrix m n α)
    (ρ : Matrix m m α) : Matrix n n α :=
  Δᴴ * τ + τ'ᴴ * Δ + Δᴴ * ρ * Δ

theorem polarisationSplitForm_def [NonUnitalNonAssocSemiring α] [Star α] (Δ τ τ' : Matrix m n α)
    (ρ : Matrix m m α) : polarisationSplitForm Δ τ τ' ρ = Δᴴ * τ + τ'ᴴ * Δ + Δᴴ * ρ * Δ :=
  rfl

/-- The adjoint of the form exchanges the vertices and takes the adjoint of the loop. -/
theorem conjTranspose_polarisationSplitForm [NonUnitalSemiring α] [StarRing α]
    (Δ τ τ' : Matrix m n α) (ρ : Matrix m m α) :
    (polarisationSplitForm Δ τ τ' ρ)ᴴ = polarisationSplitForm Δ τ' τ ρᴴ := by
  simp only [polarisationSplitForm, conjTranspose_add, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc]
  abel

/-- The form annihilates the vectors which the leg and the right vertex annihilate. -/
theorem polarisationSplitForm_mulVec_eq_zero [Fintype n] [NonUnitalSemiring α] [Star α]
    {Δ τ τ' : Matrix m n α} {ρ : Matrix m m α} {v : n → α} (hΔ : Δ *ᵥ v = 0) (hτ : τ *ᵥ v = 0) :
    polarisationSplitForm Δ τ τ' ρ *ᵥ v = 0 := by
  rw [polarisationSplitForm, add_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec, hΔ, hτ]
  simp

/-- The form is annihilated on the left by the vectors whose adjoints the leg and the left vertex
annihilate. -/
theorem vecMul_polarisationSplitForm_eq_zero [Fintype n] [NonUnitalSemiring α] [StarRing α]
    {Δ τ τ' : Matrix m n α} {ρ : Matrix m m α} {v : n → α} (hΔ : Δ *ᵥ v = 0)
    (hτ' : τ' *ᵥ v = 0) : star v ᵥ* polarisationSplitForm Δ τ τ' ρ = 0 := by
  have h₁ : star v ᵥ* Δᴴ = 0 := by rw [← star_mulVec, hΔ, star_zero]
  have h₂ : star v ᵥ* τ'ᴴ = 0 := by rw [← star_mulVec, hτ', star_zero]
  simp only [polarisationSplitForm, vecMul_add, ← vecMul_vecMul, h₁, h₂, zero_vecMul, add_zero]

/-- **The form is continuous in its four matrices.** -/
theorem _root_.Filter.Tendsto.polarisationSplitForm {β : Type*}
    [NonUnitalNonAssocSemiring α] [Star α] [TopologicalSpace α] [IsTopologicalSemiring α]
    [ContinuousStar α] {l : Filter β} {Δ τ τ' : β → Matrix m n α} {ρ : β → Matrix m m α}
    {Δ₀ τ₀ τ'₀ : Matrix m n α} {ρ₀ : Matrix m m α} (hΔ : Tendsto Δ l (𝓝 Δ₀))
    (hτ : Tendsto τ l (𝓝 τ₀)) (hτ' : Tendsto τ' l (𝓝 τ'₀)) (hρ : Tendsto ρ l (𝓝 ρ₀)) :
    Tendsto (fun x ↦ WilsonLoop.polarisationSplitForm (Δ x) (τ x) (τ' x) (ρ x)) l
      (𝓝 (WilsonLoop.polarisationSplitForm Δ₀ τ₀ τ'₀ ρ₀)) := by
  let X := Matrix m n α × Matrix m n α × Matrix m n α × Matrix m m α
  have c₁ : Continuous fun x : X ↦ x.1ᴴ := continuous_fst.matrix_conjTranspose
  have c₂ : Continuous fun x : X ↦ x.2.2.1ᴴ := continuous_snd.snd.fst.matrix_conjTranspose
  have hc : Continuous fun x : X ↦ x.1ᴴ * x.2.1 + x.2.2.1ᴴ * x.1 + x.1ᴴ * x.2.2.2 * x.1 :=
    ((c₁.matrix_mul continuous_snd.fst).add (c₂.matrix_mul continuous_fst)).add
      ((c₁.matrix_mul continuous_snd.snd.snd).matrix_mul continuous_fst)
  have h := (hc.tendsto (Δ₀, τ₀, τ'₀, ρ₀)).comp
    (hΔ.prodMk_nhds (hτ.prodMk_nhds (hτ'.prodMk_nhds hρ)))
  simp only [Function.comp_def] at h
  simpa only [WilsonLoop.polarisationSplitForm] using h

end Form

/-- **The norm of the form**: `‖Δ^* τ + τ'^* Δ + Δ^* ρ Δ‖ ≤ ‖Δ‖ ‖τ‖ + ‖τ'‖ ‖Δ‖ + ‖Δ‖ ‖ρ‖ ‖Δ‖`
for the operator norms. -/
theorem norm_polarisationSplitForm_le {m n 𝕜 : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] [RCLike 𝕜] (Δ τ τ' : Matrix m n 𝕜) (ρ : Matrix m m 𝕜) :
    ‖polarisationSplitForm Δ τ τ' ρ‖ ≤ ‖Δ‖ * ‖τ‖ + ‖τ'‖ * ‖Δ‖ + ‖Δ‖ * ‖ρ‖ * ‖Δ‖ := by
  have a := l2_opNorm_mul Δᴴ τ
  have b := l2_opNorm_mul τ'ᴴ Δ
  have c := l2_opNorm_mul (Δᴴ * ρ) Δ
  have d := l2_opNorm_mul Δᴴ ρ
  rw [l2_opNorm_conjTranspose] at a b d
  have d' := mul_le_mul_of_nonneg_right d (norm_nonneg Δ)
  rw [polarisationSplitForm]
  linarith [norm_add₃_le (a := Δᴴ * τ) (b := τ'ᴴ * Δ) (c := Δᴴ * ρ * Δ)]

/-! ### The split of the symbol of a term of the current -/

/-- **The split of the symbol of a term of the current along a leg** (Supplement
`S-prop:current-terms`, steps (c)–(e) of its proof):
`R(θ) = Δ(θ)^* τ(θ) + τ'(θ)^* Δ(θ) + Δ(θ)^* R̃(θ) Δ(θ)` (`S-eq:current-polarisation-split`), where

* the vertices `τ`, `τ'` (the symbol of `τ = Q_{k+1} Θ₁`) annihilate the gradients (step (e)),
  and `‖τ(θ) - τ(0)‖ ≤ C |θ|` for `|θ| ≤ π`, `‖τ(θ)‖ ≤ C` (step (d), `S-lem:one-loop-lipschitz`);
* the loop `R̃ = Q_{k+1} 𝓕_{jj} Q_{k+1}^T` has `‖R̃(θ)‖ ≤ C` (step (d)).

Here `v(θ) = (e^{iθ_μ} - 1)_μ` (`MomentumSymbols.d1sym`) and `|θ|² = ∑_μ θ_μ²`.  The source's
leg is `Δ = Δ̂_{k+1}` (`minimalSymbol`, `isCurrentLeg_minimalSymbol`).  The vertices and the loop
are data of the structure, not the source's symbols (see the implementation notes of the module):
a split along `Δ̂_{k+1}` exists, up to the constant, whenever `R` has the conclusion of
`isCurrentTermSymbol` and vanishes off `(-π, π]⁴ \ {0}`. -/
structure CurrentPolarisationSplit (R Δ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ) (C : ℝ) where
  /-- The vertex `τ(θ)` on the right. -/
  vertex : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ
  /-- The vertex `τ'(θ)` on the left. -/
  vertex' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ
  /-- The loop `R̃(θ)`. -/
  loop : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ
  /-- `S-eq:current-polarisation-split`. -/
  apply_eq : ∀ θ, R θ = polarisationSplitForm (Δ θ) (vertex θ) (vertex' θ) (loop θ)
  /-- `τ(θ) v(θ) = 0` (step (e)). -/
  vertex_mulVec_d1sym : ∀ θ, vertex θ *ᵥ d1sym θ = 0
  /-- `τ'(θ) v(θ) = 0` (step (e)). -/
  vertex'_mulVec_d1sym : ∀ θ, vertex' θ *ᵥ d1sym θ = 0
  /-- `‖τ(θ) - τ(0)‖ ≤ C |θ|` for `|θ| ≤ π` (step (d)). -/
  norm_vertex_sub_le : ∀ θ, ∑ μ, θ μ ^ 2 ≤ Real.pi ^ 2 →
    ‖vertex θ - vertex 0‖ ≤ C * (∑ μ, θ μ ^ 2) ^ (1 / 2 : ℝ)
  /-- `‖τ'(θ) - τ'(0)‖ ≤ C |θ|` for `|θ| ≤ π` (step (d)). -/
  norm_vertex'_sub_le : ∀ θ, ∑ μ, θ μ ^ 2 ≤ Real.pi ^ 2 →
    ‖vertex' θ - vertex' 0‖ ≤ C * (∑ μ, θ μ ^ 2) ^ (1 / 2 : ℝ)
  /-- `‖τ(θ)‖ ≤ C` (step (d)). -/
  norm_vertex_le : ∀ θ, ‖vertex θ‖ ≤ C
  /-- `‖τ'(θ)‖ ≤ C` (step (d)). -/
  norm_vertex'_le : ∀ θ, ‖vertex' θ‖ ≤ C
  /-- `‖R̃(θ)‖ ≤ C` (step (d)). -/
  norm_loop_le : ∀ θ, ‖loop θ‖ ≤ C

/-- **The constant of `S-prop:current-terms`** from the constant `C` of the split:
`2 C (C + 2C/π) + π C³` for `|θ| ≤ π`, plus `2 C² + C³` for all `θ`. -/
def currentTermSplitConst (C : ℝ) : ℝ :=
  2 * C * (C + 2 * C / Real.pi) + Real.pi * C ^ 3 + (2 * C ^ 2 + C ^ 3)

theorem currentTermSplitConst_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ currentTermSplitConst C := by
  unfold currentTermSplitConst
  have := Real.pi_pos
  positivity

namespace CurrentPolarisationSplit

variable {R Δ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ} {C : ℝ}

/-- A split of constant `C` is a split of every constant `C' ≥ C`. -/
def mono (s : CurrentPolarisationSplit R Δ C) {C' : ℝ} (hC : C ≤ C') :
    CurrentPolarisationSplit R Δ C' where
  __ := s
  norm_vertex_sub_le θ hθ := (s.norm_vertex_sub_le θ hθ).trans (by gcongr)
  norm_vertex'_sub_le θ hθ := (s.norm_vertex'_sub_le θ hθ).trans (by gcongr)
  norm_vertex_le θ := (s.norm_vertex_le θ).trans hC
  norm_vertex'_le θ := (s.norm_vertex'_le θ).trans hC
  norm_loop_le θ := (s.norm_loop_le θ).trans hC

/-- **Step (f) of the proof of `S-prop:current-terms`**: a symbol with a split of constant
`C ≥ 0` along a leg of constant `C` annihilates the gradients on both sides and has
`‖R(θ)‖ ≤ K |θ|³` for `|θ| ≤ π` and `‖R(θ)‖ ≤ K` for all `θ`, with
`K = currentTermSplitConst C`. -/
theorem isCurrentTermSymbol (s : CurrentPolarisationSplit R Δ C) (hΔ : IsCurrentLeg Δ C)
    (hC : 0 ≤ C) :
    IsCurrentTermSymbol R (currentTermSplitConst C) := by
  have hπ := Real.pi_pos
  -- the norm of the split
  have hR : ∀ θ, ‖R θ‖ ≤ ‖Δ θ‖ * ‖s.vertex θ‖ + ‖s.vertex' θ‖ * ‖Δ θ‖ +
      ‖Δ θ‖ * ‖s.loop θ‖ * ‖Δ θ‖ := fun θ ↦ by
    rw [s.apply_eq θ]
    exact norm_polarisationSplitForm_le _ _ _ _
  have hl := hΔ.norm_le
  have hτ := s.norm_vertex_le
  have hτ' := s.norm_vertex'_le
  have hL := s.norm_loop_le
  refine ⟨fun θ ↦ ⟨?_, ?_⟩, fun θ ↦ ?_, fun θ ↦ ?_⟩
  · -- `R(θ) v(θ) = 0`
    rw [s.apply_eq θ]
    exact polarisationSplitForm_mulVec_eq_zero (hΔ.mulVec_d1sym θ) (s.vertex_mulVec_d1sym θ)
  · -- `v(θ)^* R(θ) = 0`
    rw [s.apply_eq θ]
    exact vecMul_polarisationSplitForm_eq_zero (hΔ.mulVec_d1sym θ) (s.vertex'_mulVec_d1sym θ)
  · -- `‖R(θ)‖ ≤ K |θ|³` for `|θ| ≤ π`
    intro hθ
    set N := ∑ μ, θ μ ^ 2
    have hN : 0 ≤ N := by positivity
    set x := N ^ (1 / 2 : ℝ)
    have hx : 0 ≤ x := by positivity
    have hNx : N = x ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN]
      norm_num
    have hx3 : N ^ (3 / 2 : ℝ) = x ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN]
      norm_num
    have hxπ : x ≤ Real.pi := by
      have : Real.pi = (Real.pi ^ 2) ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hπ.le]
      rw [this]
      exact Real.rpow_le_rpow hN hθ (by norm_num)
    have hv := norm_le_of_mulVec_d1sym_eq_zero_of_lipschitzAt hC hπ s.vertex_mulVec_d1sym
      s.norm_vertex_sub_le hτ θ
    have hv' := norm_le_of_mulVec_d1sym_eq_zero_of_lipschitzAt hC hπ s.vertex'_mulVec_d1sym
      s.norm_vertex'_sub_le hτ' θ
    have hlθ : ‖Δ θ‖ ≤ C * x ^ 2 := by
      rw [← hNx]
      exact hΔ.norm_le_sq θ
    rw [hx3]
    set C' := C + 2 * C / Real.pi
    have hC' : 0 ≤ C' := by positivity
    have e₁ : ‖Δ θ‖ * ‖s.vertex θ‖ ≤ C * x ^ 2 * (C' * x) :=
      mul_le_mul hlθ hv (norm_nonneg _) (by positivity)
    have e₂ : ‖s.vertex' θ‖ * ‖Δ θ‖ ≤ C' * x * (C * x ^ 2) :=
      mul_le_mul hv' hlθ (norm_nonneg _) (by positivity)
    have e₃ : ‖Δ θ‖ * ‖s.loop θ‖ * ‖Δ θ‖ ≤ C * x ^ 2 * C * (C * x ^ 2) :=
      mul_le_mul (mul_le_mul hlθ (hL θ) (norm_nonneg _) (by positivity)) hlθ (norm_nonneg _)
        (by positivity)
    have e₄ : C * x ^ 2 * C * (C * x ^ 2) ≤ Real.pi * C ^ 3 * x ^ 3 := by
      have : x ^ 4 ≤ Real.pi * x ^ 3 := by
        rw [show x ^ 4 = x * x ^ 3 by ring]
        exact mul_le_mul_of_nonneg_right hxπ (by positivity)
      calc C * x ^ 2 * C * (C * x ^ 2) = C ^ 3 * x ^ 4 := by ring
        _ ≤ C ^ 3 * (Real.pi * x ^ 3) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = Real.pi * C ^ 3 * x ^ 3 := by ring
    have hK : 2 * C * C' + Real.pi * C ^ 3 ≤ currentTermSplitConst C := by
      unfold currentTermSplitConst
      have : 0 ≤ 2 * C ^ 2 + C ^ 3 := by positivity
      linarith
    calc ‖R θ‖ ≤ (2 * C * C' + Real.pi * C ^ 3) * x ^ 3 := by nlinarith [hR θ]
      _ ≤ currentTermSplitConst C * x ^ 3 := by gcongr
  · -- `‖R(θ)‖ ≤ K` for all `θ`
    have e₁ : ‖Δ θ‖ * ‖s.vertex θ‖ ≤ C * C := mul_le_mul (hl θ) (hτ θ) (norm_nonneg _) hC
    have e₂ : ‖s.vertex' θ‖ * ‖Δ θ‖ ≤ C * C := mul_le_mul (hτ' θ) (hl θ) (norm_nonneg _) hC
    have e₃ : ‖Δ θ‖ * ‖s.loop θ‖ * ‖Δ θ‖ ≤ C * C * C :=
      mul_le_mul (mul_le_mul (hl θ) (hL θ) (norm_nonneg _) hC) (hl θ) (norm_nonneg _)
        (by positivity)
    have : 0 ≤ 2 * C * (C + 2 * C / Real.pi) + Real.pi * C ^ 3 := by positivity
    unfold currentTermSplitConst
    nlinarith [hR θ]

end CurrentPolarisationSplit

/-! ### Splits from factors given on a set of momenta -/

/-- **A vertex of a split of the symbol of a term of the current** (Supplement
`S-prop:current-terms`, steps (d)–(e) of its proof, for `τ = Q_{k+1} Θ₁`): `τ(θ)` annihilates the
gradients, `τ(θ) v(θ) = 0` with `v(θ) = (e^{iθ_μ} - 1)_μ` (`MomentumSymbols.d1sym`), and
`‖τ(θ) - τ(0)‖ ≤ C |θ|` for `|θ| ≤ π`, `‖τ(θ)‖ ≤ C` for all `θ`, `|θ|² = ∑_μ θ_μ²`.  These are the
properties of the two vertices of `CurrentPolarisationSplit`. -/
structure IsCurrentVertex (τ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ) (C : ℝ) : Prop where
  /-- `τ(θ) v(θ) = 0` (step (e)). -/
  mulVec_d1sym : ∀ θ, τ θ *ᵥ d1sym θ = 0
  /-- `‖τ(θ) - τ(0)‖ ≤ C |θ|` for `|θ| ≤ π` (step (d)). -/
  norm_sub_le : ∀ θ, ∑ μ, θ μ ^ 2 ≤ Real.pi ^ 2 →
    ‖τ θ - τ 0‖ ≤ C * (∑ μ, θ μ ^ 2) ^ (1 / 2 : ℝ)
  /-- `‖τ(θ)‖ ≤ C` (step (d)). -/
  norm_le : ∀ θ, ‖τ θ‖ ≤ C

namespace IsCurrentVertex

variable {τ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ} {C : ℝ}

/-- **A vertex is `O(|θ|)`** (step (f) of the proof of `S-prop:current-terms`, by
`S-lem:second-order-vanishing`(b), `norm_le_of_mulVec_d1sym_eq_zero_of_lipschitzAt`):
`‖τ(θ)‖ ≤ (C + 2C/π) |θ|` for all `θ`. -/
theorem norm_le_mul (h : IsCurrentVertex τ C) (hC : 0 ≤ C) (θ : Fin 4 → ℝ) :
    ‖τ θ‖ ≤ (C + 2 * C / Real.pi) * (∑ μ, θ μ ^ 2) ^ (1 / 2 : ℝ) :=
  norm_le_of_mulVec_d1sym_eq_zero_of_lipschitzAt hC Real.pi_pos h.mulVec_d1sym h.norm_sub_le
    h.norm_le θ

/-- A vertex vanishes at `0` (`norm_le_mul`). -/
theorem apply_zero (h : IsCurrentVertex τ C) (hC : 0 ≤ C) : τ 0 = 0 := by
  have := h.norm_le_mul hC 0
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero] at this
  exact norm_le_zero_iff.1 this

/-- **A vertex cut off to a set of momenta is a vertex**, of the constant `C + 2C/π`: the cut-off
vanishes at `0` because the vertex does (`apply_zero`), so that its increments are its values,
which are `O(|θ|)` (`norm_le_mul`). -/
theorem indicator (h : IsCurrentVertex τ C) (hC : 0 ≤ C) (S : Set (Fin 4 → ℝ)) :
    IsCurrentVertex (S.indicator τ) (C + 2 * C / Real.pi) where
  mulVec_d1sym θ := by
    by_cases hθ : θ ∈ S
    · rw [Set.indicator_of_mem hθ, h.mulVec_d1sym]
    · rw [Set.indicator_of_notMem hθ, zero_mulVec]
  norm_sub_le θ _ := by
    have h0 : S.indicator τ 0 = 0 := by
      by_cases h0 : (0 : Fin 4 → ℝ) ∈ S
      · rw [Set.indicator_of_mem h0, h.apply_zero hC]
      · rw [Set.indicator_of_notMem h0]
    rw [h0, sub_zero]
    exact (norm_indicator_le_norm_self τ θ).trans (h.norm_le_mul hC θ)
  norm_le θ := (norm_indicator_le_norm_self τ θ).trans <| (h.norm_le θ).trans <|
    le_add_of_nonneg_right (by have := Real.pi_pos; positivity)

end IsCurrentVertex

namespace CurrentPolarisationSplit

variable {R Δ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ} {C : ℝ}

/-- **A split from vertices and a loop which split the symbol on a set of momenta, off which it
vanishes** (Supplement `S-prop:current-terms`, steps (c)–(e)): if
`R = Δ^* τ + τ'^* Δ + Δ^* ρ Δ` on a set `S` and `R = 0` off `S`, where `τ`, `τ'` are vertices of
the constant `C ≥ 0` (`IsCurrentVertex`) and the loop has `‖ρ(θ)‖ ≤ C`, then `R` has a split of
the constant `C + 2C/π`, with the vertices and the loop cut off to `S`
(`IsCurrentVertex.indicator`).  The source's vertex and loop are symbols in infinite volume,
defined at every momentum, while the symbols of the terms of the current are limits of coset sums,
known at the momenta of the tori and `0` elsewhere. -/
def ofEqOn {S : Set (Fin 4 → ℝ)} {τ τ' ρ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ} (hC : 0 ≤ C)
    (hS : ∀ θ ∈ S, R θ = polarisationSplitForm (Δ θ) (τ θ) (τ' θ) (ρ θ))
    (hSc : ∀ θ ∉ S, R θ = 0) (hτ : IsCurrentVertex τ C) (hτ' : IsCurrentVertex τ' C)
    (hρ : ∀ θ, ‖ρ θ‖ ≤ C) : CurrentPolarisationSplit R Δ (C + 2 * C / Real.pi) where
  vertex := S.indicator τ
  vertex' := S.indicator τ'
  loop := S.indicator ρ
  apply_eq θ := by
    by_cases hθ : θ ∈ S
    · simp only [Set.indicator_of_mem hθ, hS θ hθ]
    · simp [Set.indicator_of_notMem hθ, hSc θ hθ, polarisationSplitForm]
  vertex_mulVec_d1sym := (hτ.indicator hC S).mulVec_d1sym
  vertex'_mulVec_d1sym := (hτ'.indicator hC S).mulVec_d1sym
  norm_vertex_sub_le := (hτ.indicator hC S).norm_sub_le
  norm_vertex'_sub_le := (hτ'.indicator hC S).norm_sub_le
  norm_vertex_le := (hτ.indicator hC S).norm_le
  norm_vertex'_le := (hτ'.indicator hC S).norm_le
  norm_loop_le θ := (norm_indicator_le_norm_self ρ θ).trans <| (hρ θ).trans <|
    le_add_of_nonneg_right (by have := Real.pi_pos; positivity)

end CurrentPolarisationSplit

end CoreLean.WilsonLoop
