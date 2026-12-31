module

public import CoreLean.WilsonLoop.Core.TermPiece
public import CoreLean.WilsonLoop.Core.JoinedReal

/-!
# The value of a term at the third configuration does not depend on the gauge

Core, `def:term-pieces`(iii): the frame of the third configuration is formed by the flow of the collar and is not covariant; it enters through the representative `R = c₁^t` alone, whose value agrees on the
real family and hence by continuation.

## Main statements

* `StepFrame.IsPieceContinuation`: the values of the readings are the values at `i` of holomorphic functions on the segment from `-i` to `i`, which at real parameters near `0` are functions of the third
  configuration alone.
* `StepFrame.IsPieceContinuation.valuesAgree`: two such readings have the same values where the third configurations agree.
-/

@[expose] public section

open Finset Metric Function Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes Label ParamExp Label.TermPieceChain

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

namespace StepFrame

variable (Φ : StepFrame C G) (t : CoreTerm C G n) {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n t.label.ord_le).Idx)} {A : TermPieceChain t.label G P 𝒳} (u : A.TermPiecePoint) (b : A.PieceReading)
  (L : DensityCouplings N C) (F : ScaleForms N C.size) (p : t.Pending) (τ : t.label.TermIdx)

/-- **The values of the readings are continued from the real pairs** (Core, `def:term-pieces`(iii)): for all domains and parameters the value is that at `i` of a function which is holomorphic on the segment
from `-i` to `i` and which, at real parameters `x` near `0`, is the value `R x` of the third configuration of the real pair `b.member x` at the real parameters of the line through `s`. The number `R x U` is the value of the term at the configuration
`U`, its rotation, and its boundary fields; by the invariance of the term under transformations with values in `G` it does not depend on the frame. -/
def IsPieceContinuation (R : ℝ → Config N C.size → ℂ) (𝒟 : Set t.label.ChainDomains) (r : ℝ) : Prop :=
  ∀ D ∈ 𝒟, ∀ s ∈ ball (0 : Fin 3 → (C.pi n t.label.ord_le).Idx → ℂ) r, ∃ V : ℂ → ℂ, (∀ y ∈ Set.Icc (-1 : ℝ) 1, AnalyticAt ℂ V (y * Complex.I)) ∧
    V Complex.I = Φ.termPieceFunction t u b L F p τ D s ∧ ∀ᶠ x : ℝ in 𝓝 0, V x = R x ((b.member x).pieceThird D (pieceParameterLine s x))

variable {Φ t u b L F p τ}

/-- **Two readings which are continued from the same values at the real pairs agree** where the third configurations agree at the real pairs (Core, `def:term-pieces`(iii)). -/
theorem IsPieceContinuation.valuesAgree {R : ℝ → Config N C.size → ℂ} {𝒟 : Set t.label.ChainDomains} {r : ℝ} (h : Φ.IsPieceContinuation t u b L F p τ R 𝒟 r) {v : A.TermPiecePoint} {b' : A.PieceReading}
    (h' : Φ.IsPieceContinuation t v b' L F p τ R 𝒟 r) : Φ.PieceValuesAgree t u b L F p τ v b' 𝒟 r := by
  intro D hD D' hD' s hs s' hs' _ hx
  obtain ⟨V, hV, hV₁, hV₂⟩ := h D hD s hs
  obtain ⟨W, hW, hW₁, hW₂⟩ := h' D' hD' s' hs'
  have h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have key : V ((1 : ℝ) * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ) = W ((1 : ℝ) * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ) :=
    eq_on_segment (f := fun z => V z • (1 : Matrix (Fin N) (Fin N) ℂ)) (g := fun z => W z • (1 : Matrix (Fin N) (Fin N) ℂ)) (fun y hy => (hV y hy).smul analyticAt_const)
      (fun y hy => (hW y hy).smul analyticAt_const) ((hx.and (hV₂.and hW₂)).mono fun x ⟨e, e₁, e₂⟩ => by
        show V x • (1 : Matrix (Fin N) (Fin N) ℂ) = W x • (1 : Matrix (Fin N) (Fin N) ℂ)
        rw [e₁, e₂, e]) h1
  rw [Complex.ofReal_one, one_mul] at key
  rw [← hV₁, ← hW₁]
  exact smul_left_injective ℂ (one_ne_zero (α := Matrix (Fin N) (Fin N) ℂ)) key

/-- **The clause on the values in `ReadsTermPiece`** for one pair. -/
theorem IsPieceContinuation.values {R : ℝ → Config N C.size → ℂ} {𝒟 : Set t.label.ChainDomains} {r : ℝ} (h : Φ.IsPieceContinuation t u b L F p τ R 𝒟 r) : Φ.PieceValuesAgree t u b L F p τ u b 𝒟 r := h.valuesAgree h

end StepFrame

end CoreLean.WilsonLoop

end
