module

public import CoreLean.AA1
public import CoreLean.AA3a

@[expose] public section

/-! # `lem:argument-admissible`(ii), AA3b: the quadruple is small on `□̃^{r+9}`

The steps "The gauge of the cube" and "The complex part" (core l. 20627–20629): with the gauge `u` and the form `A` of
`prop:landau-variants` on the cover box (AA2f, the bound `K` of `CoverGaugeBounds` in the unit `a_j`), the configuration
`𝐔 = e^{ia₀A'}U` is small on `□̃^{r+9}` with `α = 2K` and `α₁ = L²n'`: the units of the sites of `□̃^{r+9}` are at least
`a_j/L` (AA1), so `a_j‖A'‖ + a_j²‖∇A'‖ ≤ L²(a‖A'‖ + a²‖∇A'‖) ≤ L²n'`.
* `cover_Dfw`, `aj_le_L_unit`, `qSmall_of_argument`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete
  RetainedSmallField LatticePaths RetainedVariational

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

theorem cover_Dfw (A : Fin 4 → CoverSite → Mat) (x : CoverSite) (μ ν : Fin 4) (a₀ : ℝ) :
    Dfw (a₀ : ℂ) (RelativeAverage.oneC : Config N 8) ν (coverStencil A x μ) 0 =
      ((a₀ : ℂ))⁻¹ • (A μ (x + coverUnit ν) - A μ x) := by
  have h1 := coverStencil_unit A x μ ν
  have h0 := coverStencil_zero A x μ
  simp only [Dfw, zero_add] at h1 h0 ⊢
  rw [h1, h0]
  simp [RelativeAverage.oneC]

/-- `a_j ≤ La(x)` at the sites within `(R_W + 12)M_wa_j` of a walk cube of `𝒟_j`. -/
theorem aj_le_L_unit {S : SeqDom} {n mw RW : ℕ} {hmw : mw ≤ (oldSeq S n).mM}
    {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM)
    {q : Cube (walkSeq S n mw hmw hC) hM hR} (hq : (toDomainsDirichlet _ hM hR hD).InD q) {r : ℕ} (hr : r ≤ RW)
    {x : Site (SequenceAverages.N0 S)} (hx : x ∈ enl q (r + 9)) :
    sp S.L S.k q.1 ≤ (S.L : ℝ) * vectorBlockSpacing S x := by
  have hd : dist ((walkSeq S n mw hmw hC).ef x) (cubeC hM hR (q := q)) ≤
      ((RW : ℝ) + 12) * sM (walkSeq S n mw hmw hC) q.1 := by
    refine (show dist _ _ ≤ (((r + 9 : ℕ) : ℝ) + 1) * sM _ q.1 from hx).trans
      (mul_le_mul_of_nonneg_right ?_ (sM_pos _).le)
    have : (r : ℝ) ≤ RW := by exact_mod_cast hr
    push_cast; linarith
  have hsc : (q.1 : ℕ) ≤ S.toDomSeq.sc x + 1 := sc_ge_near_walk hD hsz hq hd
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  unfold vectorBlockSpacing
  have e : sp S.L S.k q.1 = SequenceAverages.a0 S * (S.L : ℝ) ^ (q.1 : ℕ) := by
    simp only [Lattices.sp, SequenceAverages.a0]; ring
  rw [e]
  have h1 : (S.L : ℝ) ^ (q.1 : ℕ) ≤ (S.L : ℝ) ^ (S.toDomSeq.sc x + 1) := pow_le_pow_right₀ hL hsc
  rw [pow_succ] at h1
  have ha0 := SequenceAverages.a0_pos S
  nlinarith

end WalkFamilies
end CoreLean

end
