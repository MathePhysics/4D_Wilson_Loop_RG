module

public import CoreLean.WalkSupportSet
public import CoreLean.AA2d
public import CoreLean.AA3c

@[expose] public section

/-! # `lem:argument-admissible`(ii), AA3d: the quadruple is small on `□̃^{r+9}`

The steps "The gauge of the cube" and "The complex part" (core l. 20627–20629): with the gauge `u` and the form `A` of
`prop:landau-variants` on the cover box (AA2f, the bound `K` of `CoverGaugeBounds` in the unit `a_j`), the configuration
`𝐔 = e^{ia₀A'}U` is small on `□̃^{r+9}` with `α = 2K` and `α₁ = L²n'` (`smallWith_of_lift'`, AA3c).
* `qSmall_of_argument`. -/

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

open Classical in
/-- **The quadruple is small on `□̃^{r+9}`** (see the module documentation). -/
theorem qSmall_of_argument (G : GaugeGroup N) (hG : G.LieInput) {S : SeqDom} {n mw RW : ℕ}
    {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    (hnk : n ≤ S.k) (hT10 : 10 * S.L ^ S.mM < S.L ^ S.mT) (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM)
    {Ysh : Set (Tor (ellT S.L S.mT))} {W : Set (Site (SequenceAverages.N0 S))}
    {q : Cube (walkSeq S n mw hmw hC) hM hR} (hq : (toDomainsDirichlet _ hM hR hD).InD q) {r : ℕ} (hr : r ≤ RW)
    (hsub : enl q (r + 9) ⊆ fineSet S (Ysh ∩ latSupport S W))
    (U : Config N (SequenceAverages.N0 S)) (A' : Form1 N (SequenceAverages.N0 S)) (hA'lie : ∀ μ x, A' μ x ∈ G.lieC)
    {n' : ℝ} (hn'0 : 0 ≤ n')
    (hn' : FormBoundOn S (fineSet S (Ysh ∩ latSupport S W)) U A' n')
    {m₁ : ℕ} (hw : Odd (S.L ^ (m₁ + (q.1 : ℕ)))) {K : ℝ} (hK0 : 0 ≤ K)
    (u : CoverSite → GLN) (A : Fin 4 → CoverSite → Mat)
    (hu : ∀ x ∈ (boxOf (S.L ^ (m₁ + (q.1 : ℕ))) hw.pos (cubeLo hM hR q (r + 9)) (cubeHi hM hR q (r + 9))
        (cubeLo_le_hi hM hR q (r + 9))).fineSites (S.L ^ (m₁ + (q.1 : ℕ))) 0, u x ∈ G.carrier)
    (hA : ∀ μ x, A μ x ∈ G.lie)
    (hg : ∀ μ x, x ∈ (boxOf (S.L ^ (m₁ + (q.1 : ℕ))) hw.pos (cubeLo hM hR q (r + 9)) (cubeHi hM hR q (r + 9))
        (cubeLo_le_hi hM hR q (r + 9))).fineSites (S.L ^ (m₁ + (q.1 : ℕ))) 0 →
      x + coverUnit μ ∈ (boxOf (S.L ^ (m₁ + (q.1 : ℕ))) hw.pos (cubeLo hM hR q (r + 9)) (cubeHi hM hR q (r + 9))
        (cubeLo_le_hi hM hR q (r + 9))).fineSites (S.L ^ (m₁ + (q.1 : ℕ))) 0 →
      u x * U μ (reduceCover (SequenceAverages.N0 S) x) * (u (x + coverUnit μ))⁻¹ =
        expU (Complex.I • ((eta S.L S.k : ℂ) • A μ x)))
    (hKb : CoverGaugeBounds ((boxOf (S.L ^ (m₁ + (q.1 : ℕ))) hw.pos (cubeLo hM hR q (r + 9))
        (cubeHi hM hR q (r + 9)) (cubeLo_le_hi hM hR q (r + 9))).fineSites (S.L ^ (m₁ + (q.1 : ℕ))) 0)
        (eta S.L S.k) (sp S.L S.k q.1) K A)
    (Φ : Quad (walkSeq S n mw hmw hC) N) (hΦ : Φ.U = AverageHolo.moveC U (PairConcrete.aC S • A')) {c : ℝ}
    (hc : 2 * K + (S.L : ℝ) ^ 2 * n' < c) :
    Φ ∈ QSmall G c (r + 9) q := by
  have hj : (q.1 : ℕ) ≤ n := scale_le_of_InD hD hq
  have hT' : (r + 9 + 1) * (walkSeq S n mw hmw hC).L ^ ((walkSeq S n mw hmw hC).mM + (q.1 : ℕ)) + 1 ≤
      (walkSeq S n mw hmw hC).L ^ ((walkSeq S n mw hmw hC).mT + (walkSeq S n mw hmw hC).k) :=
    box_half_size (L := S.L) (mM := S.mM) (mT := S.mT) (k := S.k) (mw := mw) (n := n) (j := q.1) (m := r + 9)
      (RW := RW) S.Lpos hj hnk (by omega) hsz hT10
  have hη := eta_pos (k := S.k) S.Lpos
  have hspe : sp S.L S.k q.1 = (S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k := by simp only [Lattices.sp]
  have hsite : ∀ x ∈ enl q (r + 9), (S.L : ℝ) ^ (q.1 : ℕ) * SequenceAverages.a0 S ≤
      (S.L : ℝ) * vectorBlockSpacing S x := fun x hx => by
    have := aj_le_L_unit hD hsz hq hr hx
    rw [hspe] at this
    exact this
  have hSW := smallWith_of_lift' G (walkSeq S n mw hmw hC) q.1 (Q := enl q (r + 9))
    (liftZ (cubeCI hM hR q))
    (fun x hx => boxOf_fineSites hw (cubeLo_le_hi hM hR q (r + 9)) (lift_mem_box hx))
    (fun x _ => proj_liftZ _ x) (fun x μ hx _ => lift_bond_m hT' μ hx)
    U u A (eta S.L S.k) hu (fun μ z _ _ => hA μ z) hg (αa := K) (αb := K)
    (fun μ z hz _ => coverA_value hη hspe hKb μ hz)
    (fun μ ν z hz _ _ _ => coverA_diff hη hspe hKb μ ν hz)
    (PairConcrete.aC S • A')
    (fun μ x => (GaugeGroup.mem_lieCSubmodule hG).1
      (Submodule.smul_mem _ _ ((GaugeGroup.mem_lieCSubmodule hG).2 (hA'lie μ x))))
    (β := (S.L : ℝ) ^ 2 * n')
    (fun μ x hx _ => formB_value S A' hn'0 (hsite x hx) (hn' x (hsub hx)).1 μ)
    (fun μ μ' ν x hx _ h2 h3 h4 => formB_combined S A' U (hsite x hx) μ μ' ν ((hn' x (hsub hx)).2 μ' ν ⟨hsub hx, hsub h3, hsub h2, hsub h4⟩))
    hK0
  refine ⟨K + K, (S.L : ℝ) ^ 2 * n', by positivity, by positivity, by linarith, U, PairConcrete.aC S • A',
    fun μ x _ _ => by rw [hΦ]; rfl, hSW⟩

end WalkFamilies
end CoreLean

end
