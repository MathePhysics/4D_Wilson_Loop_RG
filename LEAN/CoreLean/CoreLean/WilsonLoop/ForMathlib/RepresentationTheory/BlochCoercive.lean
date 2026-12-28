module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormCoercive
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochAdjoint

/-!
# The Bloch fibres of coercive operators are coercive

The extension of a coercive real operator to a complexification is coercive, and a coercive complex
operator is invertible (`RealForm.mul_re_sesqExtend_le_re_sesqExtend_extend`,
`RealForm.isUnit_of_mul_re_sesqExtend_le`).

On the functions `X → V` on a finite set with a free action of a finite abelian group `H` and a
fundamental chart of cell `D`, the Bloch waves of a character (unitary, `H` being finite) pair
through the cells, `b_X(v_χ, w_χ) = |H| b_D(v, w)` (`Representation.piSum_blochWave_blochWave`),
so the Bloch fibres of a complex operator which commutes with the translations and is coercive
for `b_X` are coercive for `b_D` with the same constant
(`Representation.mul_re_piSum_le_re_piSum_blochFibre`):
`|H| Re b_D(T̂(χ) v, v) = Re b_X(T v_χ, v_χ) ≥ c b_X(v_χ, v_χ) = c |H| b_D(v, v)`.  In particular
the fibres of the complex extension of a coercive real operator on the `ℓ²` functions
`PiLp 2 (X → E)` commuting with the translations are coercive and invertible
(`Representation.mul_re_sesqExtend_le_re_sesqExtend_blochFibre_extend`,
`Representation.isUnit_blochFibre_extend`).  This is the step of Supplement `S-lem:coercive-step`
from the coercivity of a form on the torus to that of its symbol.

## Main statements

* `Representation.mul_re_piSum_le_re_piSum_blochFibre`: the fibres of a coercive operator commuting
  with the translations are coercive.
* `Representation.mul_re_sesqExtend_le_re_sesqExtend_blochFibre_extend`,
  `Representation.isUnit_blochFibre_extend`: the fibres of the extension of a coercive real
  operator are coercive and invertible.

## Implementation notes

Goes with the Bloch fibres of `BlochFibre.lean` (the fundamental charts
`AddAction.FundamentalChart` of a free action and the Bloch waves); with them, a Mathlib
candidate for a new file in `Mathlib/RepresentationTheory/`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-lem:coercive-step`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate RealInnerProductSpace

noncomputable section

namespace Representation

open AddAction

variable {H D X V : Type*} [AddCommGroup H] [Finite H] [AddAction H X] [Fintype D] [Fintype X]
  [AddCommGroup V] [Module ℂ V] (c : FundamentalChart H D X)

/-- **The Bloch fibres of a coercive operator are coercive** (Supplement `S-lem:coercive-step`):
if `T` commutes with the translations and `c Re b_X(f, f) ≤ Re b_X(T f, f)` for the form summed
over the points (`LinearMap.piSum`) of a sesquilinear form `b`, then at every character `χ`
(unitary, `H` being finite) the fibre `T̂(χ)` satisfies `c Re b_D(v, v) ≤ Re b_D(T̂(χ) v, v)`: at
the Bloch wave `v_χ`, `T v_χ = (T̂(χ) v)_χ` and the waves pair through the cells,
`b_X(v_χ, w_χ) = |H| b_D(v, w)` (`piSum_blochWave_blochWave`). -/
theorem mul_re_piSum_le_re_piSum_blochFibre {b : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {T : (X → V) →ₗ[ℂ] (X → V)}
    (hT : (translation ℂ V H X).IsIntertwiningMap (translation ℂ V H X) T) {r : ℝ}
    (h : ∀ f, r * (LinearMap.piSum X b f f).re ≤ (LinearMap.piSum X b (T f) f).re)
    (χ : AddChar H ℂ) (v : D → V) :
    r * (LinearMap.piSum D b v v).re ≤ (LinearMap.piSum D b (blochFibre c c χ T v) v).re := by
  have := Fintype.ofFinite H
  -- the characters of a finite group are unitary
  have hχ (h : H) : χ h * conj (χ h) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, AddChar.norm_apply, one_pow,
      Complex.ofReal_one]
  have hre (z : ℂ) : ((Fintype.card H : ℂ) * z).re = Fintype.card H * z.re := by simp
  have h₀ := h (blochWave c χ v)
  rw [hT.apply_blochWave (c' := c), piSum_blochWave_blochWave c b hχ,
    piSum_blochWave_blochWave c b hχ, hre, hre, mul_left_comm] at h₀
  exact le_of_mul_le_mul_left h₀ (Nat.cast_pos.2 Fintype.card_pos)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : RealForm E V)

/-- **The Bloch fibres of the extension of a coercive operator are coercive** (Supplement
`S-lem:coercive-step`): if a real operator `S` of `PiLp 2 (X → E)` is coercive,
`c ‖f‖² ≤ ⟪f, S f⟫`, and its complex extension commutes with the translations, then at every
character `χ` the fibre of the extension satisfies `c b_D(v, v) ≤ Re b_D(Ŝ(χ) v, v)` for the
extended inner product of `PiLp 2 (D → E)` (`RealForm.mul_re_sesqExtend_le_re_sesqExtend_extend`,
`mul_re_piSum_le_re_piSum_blochFibre`, `RealForm.sesqExtend_piLp_inner`). -/
theorem mul_re_sesqExtend_le_re_sesqExtend_blochFibre_extend
    {S : (PiLp 2 fun _ : X ↦ E) →ₗ[ℝ] PiLp 2 fun _ : X ↦ E}
    (hS : (translation ℂ V H X).IsIntertwiningMap (translation ℂ V H X)
      ((RealForm.piLp (fun _ : X ↦ e) 2).extend S))
    {r : ℝ} (h : ∀ f, r * ‖f‖ ^ 2 ≤ ⟪f, S f⟫) (χ : AddChar H ℂ) (v : D → V) :
    r * ((RealForm.piLp (fun _ : D ↦ e) 2).sesqExtend (innerₗ (PiLp 2 fun _ : D ↦ E)) v v).re ≤
      ((RealForm.piLp (fun _ : D ↦ e) 2).sesqExtend (innerₗ (PiLp 2 fun _ : D ↦ E))
        (blochFibre c c χ ((RealForm.piLp (fun _ : X ↦ e) 2).extend S) v) v).re := by
  rw [RealForm.sesqExtend_piLp_inner]
  refine mul_re_piSum_le_re_piSum_blochFibre c hS (fun f ↦ ?_) χ v
  simpa only [RealForm.sesqExtend_piLp_inner] using
    (RealForm.piLp (fun _ : X ↦ e) 2).mul_re_sesqExtend_le_re_sesqExtend_extend h f

omit [Fintype D] in
/-- **The Bloch fibres of the extension of a coercive operator are invertible** at every
character (`mul_re_sesqExtend_le_re_sesqExtend_blochFibre_extend`,
`RealForm.isUnit_of_mul_re_sesqExtend_le`). -/
theorem isUnit_blochFibre_extend [Finite D] [FiniteDimensional ℝ E]
    {S : (PiLp 2 fun _ : X ↦ E) →ₗ[ℝ] PiLp 2 fun _ : X ↦ E}
    (hS : (translation ℂ V H X).IsIntertwiningMap (translation ℂ V H X)
      ((RealForm.piLp (fun _ : X ↦ e) 2).extend S))
    {r : ℝ} (hr : 0 < r) (h : ∀ f, r * ‖f‖ ^ 2 ≤ ⟪f, S f⟫) (χ : AddChar H ℂ) :
    IsUnit (blochFibre c c χ ((RealForm.piLp (fun _ : X ↦ e) 2).extend S)) :=
  have := Fintype.ofFinite D
  (RealForm.piLp (fun _ : D ↦ e) 2).isUnit_of_mul_re_sesqExtend_le hr
    (mul_re_sesqExtend_le_re_sesqExtend_blochFibre_extend c e hS h χ)

end Representation
