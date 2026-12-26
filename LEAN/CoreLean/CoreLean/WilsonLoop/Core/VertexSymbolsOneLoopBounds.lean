module

public import CoreLean.WilsonLoop.Core.OneLoopTorusSymbol
public import CoreLean.WilsonLoop.Core.VertexFamilyAdjoint
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormCell

/-!
# One-loop bounds of the symbols of a family and of its vertices

The integrand of a one-loop integral is built from the symbols of a family of operators and of its
vertices of first and second order at a plane wave of the momentum `p` (`VertexSymbols`).  The
degrees of these symbols are counted as in Supplement `S-prop:current-terms`(d): the symbol at `0`
has a degree `w` at the momentum `q`, and each insertion of the field costs a degree `κ`.  A vertex
from the momentum `q` to `q + p` has the total degree `w + κ` at the two momenta.  A vertex of
second order has the total degree `w + 2κ`; its intermediate momentum is `q + p` or `q - p`,
according to the order of the two insertions, so its symbol is a sum of a function of `(q, p)` and
of a function of `(q - p, p)`, each singular at `q` and `q + p` only.

The bounds are in the operator norm of `ℓ²` on the cells (`RealForm.cellL`), so that the constants
do not depend on the number of the points of the cells, and they are closed under the operations on
the symbols: sums, composites, inverses, transposes and constant families.

## Main definitions

* `VertexSymbols.HasOneLoopDegree e e' w κ M s`: the bounds, with the constant `M` for the
  insertions of norm at most `1`.

## Main statements

* `VertexSymbols.HasOneLoopDegree.add`, `.neg`, `.sub`, `.mono`, `.mono_degree`,
  `VertexSymbols.hasOneLoopDegree_const`.
* `VertexSymbols.HasOneLoopDegree.comp`: the degrees `w` of the factors add, and the constant is
  `6 M M'`.
* `VertexSymbols.HasOneLoopDegree.inverse`: for an inverse of the degree `v` at `0` an insertion
  costs `v + w + κ`.
* `VertexSymbols.HasOneLoopDegree.adjoint`: the transposes.

## Implementation notes

`VertexSymbols.HasUniformBounds` (`Core/TopGaugeVertices.lean`) and
`VertexSymbols.HasTopVertexBoundsAt` (`Core/TopVertexBounds.lean`) bound the values of the symbols,
without a derivative in the momentum and without a degree.  They do not follow from
`HasOneLoopDegree` with `w = κ = 0`: a singular factor of the degree `0` has no bound at its
singular point `q ≡ 0`, where those ask for one; the bounds there are homogeneous in the insertion
`X`, while the symbols here are only bounded on `‖X‖ ≤ 1`, linearity in `X` not being part of
`VertexSymbols`; and the norm there is that of the maxima over the cell, which compares to `ℓ²` only
with a constant that grows with the cell.

## References

Supplement `S-prop:current-terms`(d), `S-lem:one-loop-lipschitz`, `S-eq:vertex-symbols`.
-/

@[expose] public section

open EuclideanSpace Function
open scoped Real

noncomputable section

namespace CoreLean.WilsonLoop

namespace VertexSymbols

variable {E F F' F'' V V' V'' D D' D'' : Type*} [NormedAddCommGroup E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
  [NormedAddCommGroup F''] [InnerProductSpace ℝ F'']
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] [AddCommGroup V''] [Module ℂ V'']
  [Fintype D] [Fintype D'] [Fintype D'']
  (e : RealForm F V) (e' : RealForm F' V') (e'' : RealForm F'' V'')

/-- **One-loop bounds of the symbols of a family and of its vertices** (Supplement
`S-prop:current-terms`(d)): in the operator norm of `ℓ²` on the cells, and for insertions `X` of
norm at most `1`,
* the symbol at `0` is a singular factor of the degree `w`;
* the vertices of first order between `q` and `q + p`, in both directions, are one-loop symbols of
  the total degree `w + κ`;
* the vertices of second order are sums of a one-loop symbol at `(q, p)` and one at `(q - p, p)`,
  of the total degree `w + 2κ`. -/
structure HasOneLoopDegree (w κ M : ℝ) (s : VertexSymbols E D V D' V') : Prop where
  /-- The symbol at `0` is a singular factor of the degree `w`. -/
  zero_order : IsSingularFactor w M fun q ↦ e.cellL e' (s.f₀ q)
  /-- The vertex of first order from `q` to `q + p` has the total degree `w + κ`. -/
  first_order : ∀ ν (X : E), ‖X‖ ≤ 1 →
    IsOneLoopTorusSymbol (w + κ) M fun q p ↦ e.cellL e' (s.s₁ q p ν X)
  /-- The vertex of first order from `q + p` back to `q` has the total degree `w + κ`. -/
  first_order' : ∀ μ (X : E), ‖X‖ ≤ 1 →
    IsOneLoopTorusSymbol (w + κ) M fun q p ↦ e.cellL e' (s.s₁' (q + p) p μ X)
  /-- The vertex of second order is a sum of a one-loop symbol singular at `q`, `q + p` and one
  singular at `q - p`, `q`, of the total degree `w + 2κ`. -/
  second_order : ∀ μ ν (X : E), ‖X‖ ≤ 1 → ∃ a b,
    IsOneLoopTorusSymbol (w + 2 * κ) M a ∧ IsOneLoopTorusSymbol (w + 2 * κ) M b ∧
      ∀ q p, e.cellL e' (s.s₂ q p μ ν X) = a q p + b (q - p) p

variable {e e' e''} {w κ M w' M' : ℝ} {s t : VertexSymbols E D V D' V'}

namespace HasOneLoopDegree

theorem nonneg (h : s.HasOneLoopDegree e e' w κ M) : 0 ≤ M := h.zero_order.nonneg

theorem mono (h : s.HasOneLoopDegree e e' w κ M) (hM : M ≤ M') :
    s.HasOneLoopDegree e e' w κ M' where
  zero_order := h.zero_order.mono hM
  first_order ν X hX := (h.first_order ν X hX).mono hM
  first_order' μ X hX := (h.first_order' μ X hX).mono hM
  second_order μ ν X hX := by
    obtain ⟨a, b, ha, hb, hab⟩ := h.second_order μ ν X hX
    exact ⟨a, b, ha.mono hM, hb.mono hM, hab⟩

/-- The bounds of a family are bounds with any larger cost of an insertion. -/
theorem mono_degree {κ' : ℝ} (h : s.HasOneLoopDegree e e' w κ M) (hκ : κ ≤ κ') :
    s.HasOneLoopDegree e e' w κ' M where
  zero_order := h.zero_order
  first_order ν X hX := (h.first_order ν X hX).mono_degree (by gcongr)
  first_order' μ X hX := (h.first_order' μ X hX).mono_degree (by gcongr)
  second_order μ ν X hX := by
    obtain ⟨a, b, ha, hb, hab⟩ := h.second_order μ ν X hX
    exact ⟨a, b, ha.mono_degree (by gcongr), hb.mono_degree (by gcongr), hab⟩

theorem add (hs : s.HasOneLoopDegree e e' w κ M) (ht : t.HasOneLoopDegree e e' w κ M') :
    (s + t).HasOneLoopDegree e e' w κ (M + M') where
  zero_order := by simpa using hs.zero_order.add ht.zero_order
  first_order ν X hX := by simpa using (hs.first_order ν X hX).add (ht.first_order ν X hX)
  first_order' μ X hX := by simpa using (hs.first_order' μ X hX).add (ht.first_order' μ X hX)
  second_order μ ν X hX := by
    obtain ⟨a, b, ha, hb, hab⟩ := hs.second_order μ ν X hX
    obtain ⟨a', b', ha', hb', hab'⟩ := ht.second_order μ ν X hX
    refine ⟨_, _, ha.add ha', hb.add hb', fun q p ↦ ?_⟩
    simp only [add_s₂, Pi.add_apply, map_add, hab, hab']
    abel

theorem neg (hs : s.HasOneLoopDegree e e' w κ M) : (-s).HasOneLoopDegree e e' w κ M where
  zero_order := by simpa using hs.zero_order.neg
  first_order ν X hX := by simpa using (hs.first_order ν X hX).neg
  first_order' μ X hX := by simpa using (hs.first_order' μ X hX).neg
  second_order μ ν X hX := by
    obtain ⟨a, b, ha, hb, hab⟩ := hs.second_order μ ν X hX
    refine ⟨_, _, ha.neg, hb.neg, fun q p ↦ ?_⟩
    simp only [neg_s₂, Pi.neg_apply, map_neg, hab]
    abel

theorem sub (hs : s.HasOneLoopDegree e e' w κ M) (ht : t.HasOneLoopDegree e e' w κ M') :
    (s - t).HasOneLoopDegree e e' w κ (M + M') := by
  simpa only [sub_eq_add_neg] using hs.add ht.neg

/-- **The bounds of a constant family** are those of its symbol at `0`. -/
theorem _root_.CoreLean.WilsonLoop.VertexSymbols.hasOneLoopDegree_const
    {c₀ : EuclideanSpace ℝ (Fin 4) → (D → V) →ₗ[ℂ] (D' → V')}
    (h : IsSingularFactor w M fun q ↦ e.cellL e' (c₀ q)) :
    (const c₀ : VertexSymbols E D V D' V').HasOneLoopDegree e e' w κ M where
  zero_order := h
  first_order _ _ _ := by simpa using .zero h.nonneg
  first_order' _ _ _ := by simpa using .zero h.nonneg
  second_order _ _ _ _ := ⟨_, _, .zero h.nonneg, .zero h.nonneg, fun _ _ ↦ by simp⟩

/-- The symbol at `0` as a one-loop symbol at `q` and at `q + p`: its degree is not negative, or it
vanishes. -/
private theorem internal_shifted (hs : s.HasOneLoopDegree e e' w κ M) (hw : 0 ≤ w ∨ s.f₀ = 0) :
    IsOneLoopTorusSymbol w M (fun q _ ↦ e.cellL e' (s.f₀ q)) ∧
      IsOneLoopTorusSymbol w M fun q p ↦ e.cellL e' (s.f₀ (q + p)) := by
  rcases hw with hw | hw
  · exact ⟨hs.zero_order.internal hw, hs.zero_order.shifted hw⟩
  · simpa only [hw, Pi.zero_apply, map_zero] using
      ⟨IsOneLoopTorusSymbol.zero hs.nonneg, .zero hs.nonneg⟩

variable [FiniteDimensional ℝ F']

/-- **The bounds of a composite** (Supplement `S-prop:current-terms`(d), the count of the degrees):
the degrees at `0` add, and the cost `κ` of an insertion is the same.  The degree of a family whose
symbol vanishes at `0` may be negative. -/
theorem comp_of_nonneg_or_eq_zero {τ : VertexSymbols E D' V' D'' V''}
    {σ : VertexSymbols E D V D' V'}
    (hτ : τ.HasOneLoopDegree e' e'' w κ M) (hσ : σ.HasOneLoopDegree e e' w' κ M')
    (hw : 0 ≤ w ∨ τ.f₀ = 0) (hw' : 0 ≤ w' ∨ σ.f₀ = 0) :
    (τ.comp σ).HasOneLoopDegree e e'' (w + w') κ (6 * M * M') := by
  have hM : 0 ≤ M * M' := mul_nonneg hτ.nonneg hσ.nonneg
  obtain ⟨hτ₀, hτ₀'⟩ := hτ.internal_shifted hw
  obtain ⟨hσ₀, hσ₀'⟩ := hσ.internal_shifted hw'
  refine ⟨?_, fun ν X hX ↦ ?_, fun μ X hX ↦ ?_, fun μ ν X hX ↦ ?_⟩
  · simp only [comp_f₀, RealForm.cellL_comp e e' e'']
    exact (hτ.zero_order.comp hσ.zero_order).mono (by linarith)
  · have h := ((hτ.first_order ν X hX).comp hσ₀).mono_degree (D' := w + w' + κ) (by linarith)
    have h' := (hτ₀'.comp (hσ.first_order ν X hX)).mono_degree (D' := w + w' + κ) (by linarith)
    simp only [comp_s₁, map_add, RealForm.cellL_comp e e' e'']
    exact (h.add h').mono (by linarith)
  · have h := ((hτ.first_order' μ X hX).comp hσ₀').mono_degree (D' := w + w' + κ) (by linarith)
    have h' := (hτ₀.comp (hσ.first_order' μ X hX)).mono_degree (D' := w + w' + κ) (by linarith)
    simp only [comp_s₁', map_add, RealForm.cellL_comp e e' e'', add_sub_cancel_right]
    exact (h.add h').mono (by linarith)
  · obtain ⟨a, b, ha, hb, hab⟩ := hτ.second_order μ ν X hX
    obtain ⟨a', b', ha', hb', hab'⟩ := hσ.second_order μ ν X hX
    have hd : w + κ + (w' + κ) ≤ w + w' + 2 * κ := by linarith
    refine ⟨_, _, ((((ha.comp hσ₀).mono_degree (by linarith)).add
      (((hτ.first_order' μ X hX).comp (hσ.first_order ν X hX)).mono_degree hd)).add
      ((hτ₀.comp ha').mono_degree (by linarith))).mono (by linarith),
      ((((hb.comp hσ₀').mono_degree (by linarith)).add
      (((hτ.first_order ν X hX).comp (hσ.first_order' μ X hX)).mono_degree hd)).add
      ((hτ₀'.comp hb').mono_degree (by linarith))).mono (by linarith), fun q p ↦ ?_⟩
    simp only [comp_s₂, map_add, RealForm.cellL_comp e e' e'', hab, hab', sub_add_cancel,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
    abel

/-- **The bounds of a composite** of families with degrees which are not negative
(`comp_of_nonneg_or_eq_zero`). -/
theorem comp {τ : VertexSymbols E D' V' D'' V''} {σ : VertexSymbols E D V D' V'}
    (hτ : τ.HasOneLoopDegree e' e'' w κ M) (hσ : σ.HasOneLoopDegree e e' w' κ M') (hw : 0 ≤ w)
    (hw' : 0 ≤ w') : (τ.comp σ).HasOneLoopDegree e e'' (w + w') κ (6 * M * M') :=
  hτ.comp_of_nonneg_or_eq_zero hσ (.inl hw) (.inl hw')

/-- **The bounds of an inverse** (Supplement `S-prop:current-terms`(d); `S-prop:bare-polarisation`,
Step 2): if the inverse at `0` is a singular factor of the degree `v`, an insertion in the inverse
costs `v + w + κ`. -/
theorem inverse {σ : VertexSymbols E D V D' V'} (hσ : σ.HasOneLoopDegree e e' w κ M)
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → V') →ₗ[ℂ] (D → V)} {v K : ℝ}
    (hg : IsSingularFactor v K fun q ↦ e'.cellL e (g₀ q)) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    (σ.inverse g₀).HasOneLoopDegree e' e v (v + w + κ)
      (K + 4 * K ^ 2 * M + 16 * K ^ 3 * M ^ 2) := by
  have hK := hg.nonneg
  have hM := hσ.nonneg
  have h₁ : 0 ≤ K ^ 2 * M := by positivity
  have h₂ : 0 ≤ K ^ 3 * M ^ 2 := by positivity
  have hg₀ := hg.internal hv
  have hg₀' := hg.shifted hv
  refine ⟨hg.mono (by linarith), fun ν X hX ↦ ?_, fun μ X hX ↦ ?_, fun μ ν X hX ↦ ?_⟩
  · have h := ((hg₀'.comp ((hσ.first_order ν X hX).comp hg₀)).neg.mono_degree
      (D' := v + (v + w + κ)) (by linarith))
    simp only [inverse_s₁, map_neg, RealForm.cellL_comp e' e e', RealForm.cellL_comp e' e' e]
    exact h.mono (by linarith)
  · have h := ((hg₀.comp ((hσ.first_order' μ X hX).comp hg₀')).neg.mono_degree
      (D' := v + (v + w + κ)) (by linarith))
    simp only [inverse_s₁', map_neg, RealForm.cellL_comp e' e e', RealForm.cellL_comp e' e' e,
      add_sub_cancel_right]
    exact h.mono (by linarith)
  · obtain ⟨a, b, ha, hb, hab⟩ := hσ.second_order μ ν X hX
    have hs := hσ.first_order ν X hX
    have hs' := hσ.first_order' μ X hX
    refine ⟨_, _, (((hg₀.comp (hs'.comp (hg₀'.comp (hs.comp hg₀)))).mono_degree (by linarith)).sub
      ((hg₀.comp (ha.comp hg₀)).mono_degree (by linarith))).mono (by linarith),
      (((hg₀'.comp (hs.comp (hg₀.comp (hs'.comp hg₀')))).mono_degree (by linarith)).sub
      ((hg₀'.comp (hb.comp hg₀')).mono_degree (by linarith))).mono (by linarith), fun q p ↦ ?_⟩
    simp only [inverse_s₂, map_add, map_sub, RealForm.cellL_comp e' e e',
      RealForm.cellL_comp e' e' e, hab, sub_add_cancel, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_add]
    abel

/-- **The bounds of the transposes**: the transposed symbols have the same bounds. -/
theorem adjoint (hs : s.HasOneLoopDegree e e' w κ M) :
    (s.adjoint e e').HasOneLoopDegree e' e w κ M := by
  let L : (PiLp 2 (fun _ : D ↦ e.WithInner) →L[ℂ] PiLp 2 fun _ : D' ↦ e'.WithInner) →L[ℝ]
      (PiLp 2 (fun _ : D' ↦ e'.WithInner) →L[ℂ] PiLp 2 fun _ : D ↦ e.WithInner) :=
    AddMonoidHom.toRealLinearMap ⟨⟨ContinuousLinearMap.adjoint, map_zero _⟩, map_add _⟩
      ContinuousLinearMap.adjoint.continuous
  have hL : ‖L‖ * M ≤ M := mul_le_of_le_one_left hs.nonneg
    (L.opNorm_le_bound zero_le_one fun T ↦
      (ContinuousLinearMap.adjoint.norm_map T).trans_le (one_mul _).ge)
  have hLT (T : (D → V) →ₗ[ℂ] (D' → V')) : e'.cellL e ((RealForm.piLp (fun _ : D ↦ e) 2).adjoint
      (RealForm.piLp (fun _ : D' ↦ e') 2) T) = L (e.cellL e' T) := (e.adjoint_cellL e' T).symm
  refine ⟨?_, fun ν X hX ↦ ?_, fun μ X hX ↦ ?_, fun μ ν X hX ↦ ?_⟩
  · simp only [adjoint_f₀, hLT]
    exact (hs.zero_order.clm_comp L).mono hL
  · simp only [adjoint_s₁, hLT]
    exact ((hs.first_order' ν X hX).clm_comp L).mono hL
  · simp only [adjoint_s₁', hLT, add_sub_cancel_right]
    exact ((hs.first_order μ X hX).clm_comp L).mono hL
  · obtain ⟨a, b, ha, hb, hab⟩ := hs.second_order ν μ X hX
    refine ⟨_, _, (ha.clm_comp L).mono hL, (hb.clm_comp L).mono hL, fun q p ↦ ?_⟩
    simp only [adjoint_s₂, hLT, hab, map_add]

end HasOneLoopDegree

end VertexSymbols

end CoreLean.WilsonLoop
