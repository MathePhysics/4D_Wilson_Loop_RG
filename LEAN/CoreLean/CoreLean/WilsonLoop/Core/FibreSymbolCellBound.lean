module

public import CoreLean.WilsonLoop.Core.FibreSymbolCoercive
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormCell

/-!
# Lower bounds of the symbols on the Hilbert spaces of the cells

A lower bound of operators on the tori holds for their symbol at every momentum
(`HasFibreSymbol.mul_re_sesqExtend_le_re_sesqExtend_apply`, Supplement `S-lem:coercive-step`). Here
it is read on the Hilbert space `ℓ²(D, V)` of the functions on the cell (`RealForm.cellL`), where a
change of the phases keeps it (`mul_norm_sq_le_re_inner_phaseTwist`).

## Main statements

* `HasFibreSymbol.mul_norm_sq_le_re_inner_cellL`.

## References

* Supplement `S-lem:coercive-step`, `S-sec:symbols`.
-/

@[expose] public section

open Filter
open scoped InnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

variable {α : Type*} {l : Filter α} {d : ℕ} {K : α → ℕ} [∀ a, NeZero (K a)]
  {D E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup V] [Module ℂ V] (e : RealForm E V)
  {X : α → Type*} [∀ a, Fintype (X a)] [∀ a, AddAction (Fin d → ZMod (K a)) (X a)]
  {c : ∀ a, AddAction.FundamentalChart (Fin d → ZMod (K a)) D (X a)}
  [TopologicalSpace (Module.End ℂ (D → V))] [IsModuleTopology ℂ (Module.End ℂ (D → V))]
  {T : ∀ a, Module.End ℝ (PiLp 2 fun _ : X a ↦ E)}
  {s : EuclideanSpace ℝ (Fin d) → Module.End ℂ (D → V)}

/-- **The symbol of uniformly coercive operators is coercive on the Hilbert space of the cell** at
every momentum, with the same constant (Supplement `S-lem:coercive-step`). -/
theorem HasFibreSymbol.mul_norm_sq_le_re_inner_cellL [Fintype D] [l.NeBot] (hK : Tendsto K l atTop)
    (h : HasFibreSymbol l c c (fun a ↦ (RealForm.piLp (fun _ : X a ↦ e) 2).extend (T a)) s)
    (hs : Continuous s) (hsp : MomentumPeriodic s)
    (hT : ∀ᶠ a in l, (Representation.translation ℂ V (Fin d → ZMod (K a)) (X a)).IsIntertwiningMap
      (Representation.translation ℂ V (Fin d → ZMod (K a)) (X a))
      ((RealForm.piLp (fun _ : X a ↦ e) 2).extend (T a)))
    {r : ℝ} (hr : ∀ᶠ a in l, ∀ f, r * ‖f‖ ^ 2 ≤ ⟪f, T a f⟫_ℝ) (p : EuclideanSpace ℝ (Fin d))
    (f : PiLp 2 fun _ : D ↦ e.WithInner) :
    r * ‖f‖ ^ 2 ≤ RCLike.re ⟪f, e.cellL e (s p) f⟫_ℂ := by
  obtain ⟨v, rfl⟩ := (e.cellEquiv D).surjective f
  rw [RealForm.cellL_apply, LinearEquiv.symm_apply_apply, RealForm.inner_cellEquiv,
    RealForm.norm_sq_cellEquiv]
  exact h.mul_re_sesqExtend_le_re_sesqExtend_apply e hK hs hsp hT hr p v

end CoreLean.WilsonLoop
