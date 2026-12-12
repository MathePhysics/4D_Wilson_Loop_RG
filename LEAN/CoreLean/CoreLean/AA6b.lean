import CoreLean.AA6a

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
    (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR
      (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))))
    (hnk : n < S.k) (hT10 : 10 * S.L ^ S.mM < S.L ^ S.mT) (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM)
    {Ysh : Set (Tor (ellT S.L S.mT))}
    {q : Cube (walkSeq S n mw hmw hC) hM hR} (hq : (toDomainsDirichlet _ hM hR hD).InD q)
    (hsub : enl q 9 ⊆ fineSet S Ysh)
    (U : Config N (SequenceAverages.N0 S)) (A' : Form1 N (SequenceAverages.N0 S)) (K : Form2 N (SequenceAverages.N0 S))
    (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S)) {t n' γ₀ βd : ℝ}
    (hPl : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S (tilde S (gridSide S (S.L ^ S.mM) n) Ysh)) μ ν x →
      hs ((plaq U μ ν x : Mat) - 1) ≤ t * (SequenceAverages.a0 S / vectorBlockSpacing S x) ^ 2)
    (hn' : ∀ x ∈ fineSet S Ysh, vectorBlockSpacing S x * ‖fun μ => A' μ x‖ +
      vectorBlockSpacing S x ^ 2 * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) U A' q x‖ ≤ n')
    (hLS : LocalSizeAt (tilde S (gridSide S (S.L ^ S.mM) n) Ysh) U βd γ₀ K ψ p) :
    0 ≤ t ∧ 0 ≤ n' ∧ 0 ≤ γ₀ := by
  obtain ⟨x, h0, h1, h2, h3⟩ := enl9_plaq hD hnk hT10 hsz hq
  have hv := vectorBlockSpacing_pos S x
  have ha0 := SequenceAverages.a0_pos S
  refine ⟨?_, ?_, ?_⟩
  · have hP : PlaqIn (fineSet S (tilde S (gridSide S (S.L ^ S.mM) n) Ysh)) 0 1 x :=
      ⟨Or.inl (hsub h0), Or.inl (hsub h1), Or.inl (hsub h2), Or.inl (hsub h3)⟩
    have h := (hs_nonneg _).trans (hPl 0 1 x (by decide) hP)
    have hpos : 0 < (SequenceAverages.a0 S / vectorBlockSpacing S x) ^ 2 := by positivity
    exact nonneg_of_mul_nonneg_left h hpos
  · have h := hn' x (hsub h0)
    have : 0 ≤ vectorBlockSpacing S x * ‖fun μ => A' μ x‖ + vectorBlockSpacing S x ^ 2 *
        ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) U A' q x‖ := by positivity
    linarith
  · have h := (hLS x (Or.inl (hsub h0))).2.2.1
    have : 0 ≤ vectorBlockSpacing S x ^ 2 * ‖ψ x‖ := by positivity
    linarith

end WalkFamilies
end CoreLean

end
