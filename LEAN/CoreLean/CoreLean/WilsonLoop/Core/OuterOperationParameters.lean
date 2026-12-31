module

public import CoreLean.WilsonLoop.Core.PieceParameterLine
public import CoreLean.WilsonLoop.Core.TermPieceChain

/-!
# The parameters on the segment of an operation

Core, `def:chain-fields`, `def:term-pieces` and `prop:chain-membership`(iii).
Each parameter travels on a line over the fixed gauge field of the
argument. Cutting to the three interiors is independent of the line.
-/

@[expose] public section

open Finset Metric

noncomputable section

namespace CoreLean.WilsonLoop.Label.TermPieceChain

open Cubes ParamExp

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {A : TermPieceChain ℓ G P 𝒳}

/-- The three truncated parameters on the domains of a piece satisfy
the parameter conditions of the chain throughout the segment. -/
theorem outerChainParameters (D : ℓ.ChainDomains) (P : OperationParams)
    (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) {κ : ℝ}
    {s : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ}
    (hs : s ∈ ball (0 : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) (Real.exp κ))
    {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    let p := pieceParameters D (pieceParameterLine s (y * Complex.I))
    ℓ.IsChainParameters P 𝒳 κ D.Y D.Y₃ D.Y₂ p.s₃ p.s₂ p.s₁ := by
  let t := pieceParameterLine s (y * Complex.I)
  have ht : ‖t‖ < Real.exp κ := by
    simpa only [mem_ball, dist_zero_right] using pieceParameterLine_mem_ball (s := s) (r := Real.exp κ) hs hy
  have hc (j : Fin 3) (B J : Finset (C.pi n ℓ.ord_le).Idx) :
      CubeSystem.IsCubeParameters (C := C) (n := n) (hn := ℓ.ord_le)
        κ J B (B.piecewise (t j) 0) := by
    refine ⟨fun a ha _ ↦ by simp [ha], ?_⟩
    intro a _
    by_cases ha : a ∈ B
    · simp only [Finset.piecewise, ha, ite_true]
      exact ((norm_le_pi_norm (t j) a).trans (norm_le_pi_norm t j)).trans_lt ht
    · simp [ha, Real.exp_pos]
  exact ⟨hc 2 _ _, hc 1 _ _, hc 0 _ _⟩

/-- The data used at all three links, with the three fields evaluated in
the frames of the piece (`def:chain-fields`). -/
def TermPiecePoint.outerPieceArguments (u : A.TermPiecePoint)
    (D : ℓ.ChainDomains) (s : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) : ℓ.ChainArguments N :=
  let p := pieceParameters D s
  let f := u.pieceFrames D s
  A.h𝒳.pairArguments (P := P) A.hL A.𝔫 A.R A.size A.centre u.F.pairConfig u.f
    (A.h𝒳.domainThirdField (P := P) (κ := A.κ) A.hL A.𝔫 A.R A.size D A.centre A.E u.F u.f p f)
    (A.h𝒳.domainSecondField (P := P) (κ := A.κ) A.hL A.𝔫 A.R A.size D A.centre A.E u.F u.f p f)
    (A.h𝒳.domainFirstField (P := P) (κ := A.κ) A.hL A.𝔫 A.R A.size D A.centre A.E u.F p)

/-- The arguments at `i` give the three configurations of the piece at
the specified parameters (`def:term-pieces`(iii)). -/
theorem TermPiecePoint.outerPieceConfig (u : A.TermPiecePoint)
    (D : ℓ.ChainDomains) (s : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) :
    let π := C.pi n ℓ.ord_le
    let Z := A.centre.chainOf 𝒳 u.f
    let B := u.outerPieceArguments D (pieceParameterLine s Complex.I)
    A.h𝒳.firstConfig A.𝔫.toBoundaryParams A.hL ℓ.supportPlus (π.unionSites D.Y₃) Z B =
        u.pieceFirst D s ∧
    A.h𝒳.secondConfig A.𝔫.toBoundaryParams A.hL ℓ.supportPlus
        (π.unionSites D.Y₂) (π.unionSites D.Y₃) Z B = u.pieceSecond D s ∧
    A.h𝒳.thirdConfig A.𝔫.toBoundaryParams A.hL ℓ.supportPlus D.Y₁
        (π.unionSites D.Y₂) (π.unionSites D.Y₃) Z B = u.pieceThird D s := by
  have hs : pieceParameterLine s Complex.I = s :=
    funext fun j ↦ funext fun a ↦ Complex.re_add_im (s j a)
  rw [hs]
  exact ⟨rfl, rfl, rfl⟩

end CoreLean.WilsonLoop.Label.TermPieceChain

end
