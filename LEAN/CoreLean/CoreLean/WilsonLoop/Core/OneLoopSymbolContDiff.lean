module

public import CoreLean.WilsonLoop.Core.OneLoopSymbol
public import CoreLean.WilsonLoop.Core.VertexSymbolsContDiffOff

/-!
# The one-loop integrand is smooth where its internal lines are regular

Supplement `S-prop:bare-polarisation`, Step 3 ("`θ₁(ℓ, ξ) - θ₁(ℓ, 0)` … a derivative in `ξ`"), and
`S-sec:symbols` ("Symbols"): the trace formula `oneLoopSymbol` of the one-loop integrand is a
finite sum of traces of products of the symbols of the propagator and of the vertices, so it is
smooth in `(p', p)` wherever these factors are, that is, wherever its internal lines `p'`,
`p' + p` and, through the vertex of second order, `p' - p` avoid the singular set of the
propagators.

## Main statements

* `weaklyContDiffAt_uncurry_oneLoopSymbol`: the trace formula is weakly `C^n` at `(p', p)` when
  its factors are, each at its own momenta.
* `VertexSymbols.IsContDiffOff.weaklyContDiffAt_uncurry_oneLoopSymbol`: for vertex symbols smooth
  off `S` (`VertexSymbols.IsContDiffOff`) and a propagator smooth off `S`, the integrand is smooth
  at each `(p', p)` with `p', p' ± p ∉ S`; for any norm on the matrices it is then `C^n`
  (`WeaklyContDiffAt.contDiffAt`).

## References

* Supplement `S-sec:symbols` ("Symbols"), `S-prop:bare-polarisation` (Steps 2 and 3).
-/

@[expose] public section

open scoped ContDiff

noncomputable section

namespace CoreLean.WilsonLoop

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] {n : WithTop ℕ∞}

/-- **The one-loop integrand is smooth where its factors are** (Supplement `S-sec:symbols`,
"Symbols"): the trace formula `oneLoopSymbol s₀ s₁ s₁' s₂` is weakly `C^n` at `(p', p)` when the
propagator `s₀` is weakly `C^n` at `p'` and at `p' + p`, the vertices `s₁`, `s₂` are jointly
weakly `C^n` at `(p', p)`, and `s₁'` at `(p' + p, p)`, where the bubble reads it. -/
theorem weaklyContDiffAt_uncurry_oneLoopSymbol {s₀ : P → Module.End ℂ W}
    {s₁ s₁' : P → P → Fin 4 → E → Module.End ℂ W} {s₂ : P → P → Fin 4 → Fin 4 → E → Module.End ℂ W}
    {p' p : P} (h₀ : WeaklyContDiffAt ℂ n s₀ p') (h₀' : WeaklyContDiffAt ℂ n s₀ (p' + p))
    (h₁ : ∀ ν a, WeaklyContDiffAt ℂ n (fun x : P × P ↦ s₁ x.1 x.2 ν a) (p', p))
    (h₁' : ∀ μ a, WeaklyContDiffAt ℂ n (fun x : P × P ↦ s₁' x.1 x.2 μ a) (p' + p, p))
    (h₂ : ∀ μ ν a, WeaklyContDiffAt ℂ n (fun x : P × P ↦ s₂ x.1 x.2 μ ν a) (p', p)) :
    WeaklyContDiffAt ℂ n (Function.uncurry (oneLoopSymbol s₀ s₁ s₁' s₂)) (p', p) := by
  have g₀ : WeaklyContDiffAt ℂ n (fun x : P × P ↦ s₀ x.1) (p', p) :=
    h₀.comp_contDiffAt_of_eq (g := Prod.fst) contDiffAt_fst rfl
  have g₀' : WeaklyContDiffAt ℂ n (fun x : P × P ↦ s₀ (x.1 + x.2)) (p', p) :=
    h₀'.comp_contDiffAt_of_eq (g := fun x : P × P ↦ x.1 + x.2)
      (contDiffAt_fst.add contDiffAt_snd) rfl
  have g₁' (μ a) : WeaklyContDiffAt ℂ n (fun x : P × P ↦ s₁' (x.1 + x.2) x.2 μ a) (p', p) :=
    (h₁' μ a).comp_contDiffAt_of_eq (g := fun x : P × P ↦ (x.1 + x.2, x.2))
      ((contDiffAt_fst.add contDiffAt_snd).prodMk contDiffAt_snd) rfl
  refine weaklyContDiffAt_pi.2 fun μ ↦ weaklyContDiffAt_pi.2 fun ν ↦
    ContDiffAt.weaklyContDiffAt ?_
  refine contDiffAt_const.mul (ContDiffAt.sum fun a _ ↦ ContDiffAt.sub ?_ ?_)
  · exact (g₀.mul (h₂ μ ν _)) (LinearMap.trace ℂ W)
  · exact (((g₀.mul (g₁' μ _)).mul g₀').mul (h₁ ν _)) (LinearMap.trace ℂ W)

namespace VertexSymbols.IsContDiffOff

variable {D V' : Type*} [Finite D] [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
  {S : Set (EuclideanSpace ℝ (Fin 4))} {σ : VertexSymbols E D V' D V'}
  {s₀ : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (D → V')} {p' p : EuclideanSpace ℝ (Fin 4)}

/-- **The one-loop integrand of vertex symbols smooth off `S` is smooth off its singular points**
(Supplement `S-prop:bare-polarisation`, Step 3; `S-sec:symbols`, "Symbols"): with a propagator `s₀`
and vertex symbols smooth off `S` (`VertexSymbols.IsContDiffOff`), the trace formula is weakly
`C^n` at each `(p', p)` with `p', p' + p, p' - p ∉ S`. -/
theorem weaklyContDiffAt_uncurry_oneLoopSymbol (hσ : σ.IsContDiffOff n S)
    (hs₀ : ∀ q ∉ S, WeaklyContDiffAt ℂ n s₀ q) (hp' : p' ∉ S) (hp'p : p' + p ∉ S)
    (hp'p' : p' - p ∉ S) :
    WeaklyContDiffAt ℂ n (Function.uncurry (oneLoopSymbol s₀ σ.s₁ σ.s₁' σ.s₂)) (p', p) :=
  CoreLean.WilsonLoop.weaklyContDiffAt_uncurry_oneLoopSymbol (hs₀ p' hp') (hs₀ _ hp'p)
    (fun ν a ↦ hσ.weaklyContDiffAt_s₁ ν a p' p hp' hp'p)
    (fun μ a ↦ hσ.weaklyContDiffAt_s₁' μ a (p' + p) p hp'p (by rwa [add_sub_cancel_right]))
    fun μ ν a ↦ hσ.weaklyContDiffAt_s₂ μ ν a p' p hp' hp'p hp'p'

end VertexSymbols.IsContDiffOff

end CoreLean.WilsonLoop
