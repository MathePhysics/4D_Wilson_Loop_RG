module

public import CoreLean.AA3c
public import CoreLean.WalkSupportSet
public import CoreLean.AA6a

@[expose] public section

/-! # `lem:argument-admissible`(ii), AA6b: the statement

`ArgumentAdmissibleIIStatementT` (AA0), with the constants `m₁` of `retained_landau_box`, `c'₅ = c_box/L³` and
`B'₂ = B_boxL³` of `cube_box_gauge`. At a cube `□` of the walks with `□̃^{r+9} ⊂ Y^♯`: the numbers `t`, `n'`, `γ₀` are
nonnegative (`enl9_plaq`); the configuration is small with `α = 2B_boxM'L³t ≤ 2L²B'₂M_⋆t` and `α₁ = L²n'` (resp.
`(1 + |z|)L²n'`) (`cube_box_gauge`, `qSmall_of_argument`); for `r = 0` the size in `𝔔^γ_v(□)` is at most `6L³γ₀`
(resp. `6L³(1 + |z|)γ₀`) (`vx_of_argument`, `vx_of_argument_mix`); and `admissible_of_parts` gives the admissibility.
* `argument_signs`, `argument_qsmall`, `argument_admissible_ii_T`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete
  RetainedSmallField LatticePaths RetainedVariational AverageHolo

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- The signs of `t`, `n'`, `γ₀` from a plaquette of `□̃⁹ ⊂ Y^♯`. -/
theorem argument_signs {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {n mw RW : ℕ}
    {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    (hnk : n < S.k) (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM)
    {Ysh : Set (Tor (ellT S.L S.mT))} {W : Set (Site (SequenceAverages.N0 S))}
    {q : Cube (walkSeq S n mw hmw hC) hM hR} (hq : (toDomainsDirichlet _ hM hR hD).InD q)
    (hsub : enl q 9 ⊆ fineSet S (Ysh ∩ latSupport S W))
    (U : Config N (SequenceAverages.N0 S)) (A' : Form1 N (SequenceAverages.N0 S)) (K : Form2 N (SequenceAverages.N0 S))
    (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S)) {t n' γ₀ βd : ℝ}
    (hPl : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S ((tilde S (gridSide S (S.L ^ S.mM) n) Ysh ∩ latSupport S W))) μ ν x →
      hs ((plaq U μ ν x : Mat) - 1) ≤ t * (SequenceAverages.a0 S / vectorBlockSpacing S x) ^ 2)
    (hn' : FormBoundOn S (fineSet S (Ysh ∩ latSupport S W)) U A' n')
    (hLS : LocalSizeAt (Ysh ∩ latSupport S W) U βd γ₀ K ψ p) :
    0 ≤ t ∧ 0 ≤ n' ∧ 0 ≤ γ₀ := by
  obtain ⟨x, h0, h1, h2, h3⟩ := enl9_plaq hD hnk hsz hq
  have hv := vectorBlockSpacing_pos S x
  have ha0 := SequenceAverages.a0_pos S
  refine ⟨?_, ?_, ?_⟩
  · have hP : PlaqIn (fineSet S ((tilde S (gridSide S (S.L ^ S.mM) n) Ysh ∩ latSupport S W))) 0 1 x :=
      ⟨⟨Or.inl (hsub h0).1, (hsub h0).2⟩, ⟨Or.inl (hsub h1).1, (hsub h1).2⟩, ⟨Or.inl (hsub h2).1, (hsub h2).2⟩,
        ⟨Or.inl (hsub h3).1, (hsub h3).2⟩⟩
    have h := (hs_nonneg _).trans (hPl 0 1 x (by decide) hP)
    have hpos : 0 < (SequenceAverages.a0 S / vectorBlockSpacing S x) ^ 2 := by positivity
    exact nonneg_of_mul_nonneg_left h hpos
  · exact (by positivity : (0 : ℝ) ≤ vectorBlockSpacing S x * ‖fun μ => A' μ x‖).trans (hn' x (hsub h0)).1
  · have h := (hLS x (hsub h0)).2.2.1
    have : 0 ≤ vectorBlockSpacing S x ^ 2 * ‖ψ x‖ := by positivity
    linarith

end WalkFamilies
end CoreLean

end
