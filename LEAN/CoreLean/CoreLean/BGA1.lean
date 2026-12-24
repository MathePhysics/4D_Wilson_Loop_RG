module

public import CoreLean.AA6c

@[expose] public section

/-! # `lem:background-admissible`, BGA1: smallness on the cubes of the walks from `eq:argument-regular`

The step "the gauge of the cube" of the proof of `lem:argument-admissible`(ii), as a statement of its own: a
configuration with values in `G` whose plaquettes and current satisfy `eq:argument-regular` with the constant `t`
on the set `Ỹ` of a union `Y` of cubes, moved by a form `A''` with values in `𝔤^c` of the size `n''`, is small on every
cube `□̃^{r+9} ⊆ Y` of the walks, `r ≤ R_W`, with `α + α₁ < c'_Γ`, when
`2L²B'_2M_⋆t + L²n'' < c'_Γ` and `M_⋆t ≤ c'_5`. The constants `c'_5` and `B'_2` are those of the gauge on the cover box
(`cube_box_gauge`, from `prop:landau-variants`). The proof is that of the step in `argument_admissible_ii_T`.
* `argument_small`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete
  RetainedSmallField LatticePaths RetainedVariational AverageHolo

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The smallness on the cubes of the walks** from `eq:argument-regular` (see the module documentation). -/
theorem argument_small (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) :
    ∃ (c5' B2' : ℝ) (m₁ : ℕ), 0 < c5' ∧ 0 ≤ B2' ∧
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (mw RW : ℕ) (hmw : mw ≤ (oldSeq S n).mM), (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM →
      6 * S.L * (21 * S.L) * S.L ^ m₁ ≤ S.L ^ mw →
    ∀ (hC : RetainedBaseCells (oldSeq S n) mw),
    ∀ (hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM)
      (hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R)
      (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR
        (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))),
    ∀ (cGam' : ℝ) (Ysh : Set (Tor (ellT S.L S.mT))), IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Ysh →
    let Yt := tilde S (gridSide S (S.L ^ S.mM) n) Ysh
    let a := fun x : Site (SequenceAverages.N0 S) => vectorBlockSpacing S x
    ∀ (U : Config N (SequenceAverages.N0 S)) (t : ℝ), 0 ≤ t → (∀ μ x, U μ x ∈ G.carrier) →
    (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S Yt) μ ν x →
      hs ((plaq U μ ν x : Mat) - 1) ≤ t * (SequenceAverages.a0 S / a x) ^ 2) →
    (∀ μ x, IsInteriorBond S (fineSet S Yt) μ x → a x ^ 3 * ‖current (PairConcrete.aC S) hG U μ x‖ ≤ t) →
    let Mstar : ℝ := (2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁
    Mstar * t ≤ c5' →
    ∀ (A'' : Form1 N (SequenceAverages.N0 S)) (n'' : ℝ), (∀ μ x, A'' μ x ∈ G.lieC) → 0 ≤ n'' →
      (∀ x ∈ fineSet S Ysh, a x * ‖fun μ => A'' μ x‖ +
        a x ^ 2 * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) U A'' q x‖ ≤ n'') →
      2 * (S.L : ℝ) ^ 2 * B2' * Mstar * t + (S.L : ℝ) ^ 2 * n'' < cGam' →
      ∀ Φ' : Quad (walkSeq S n mw hmw hC) N, Φ'.U = moveC U (PairConcrete.aC S • A'') →
      ∀ qc r, (toDomainsDirichlet (walkSeq S n mw hmw hC) hM hR hD).InD qc → r ≤ RW →
        enl qc (r + 9) ⊆ fineSet S Ysh → Φ' ∈ QSmall G cGam' (r + 9) qc := by
  obtain ⟨m₁, hBox⟩ := retained_landau_box R₀ G hG hGc hconn
  have hL3 : 3 ≤ R₀.L := R₀.three_le_L
  have hSize : 2 ≤ 21 * R₀.L * R₀.L ^ m₁ := by
    have := pow_pos R₀.Lpos m₁
    nlinarith
  obtain ⟨cB, BB, hcB, hBB, hCube⟩ := cube_box_gauge hG R₀.L m₁ hL3 R₀.L_odd hSize hBox
  have hL0 : (0 : ℝ) < R₀.L := by exact_mod_cast R₀.Lpos
  refine ⟨cB / (R₀.L : ℝ) ^ 3, BB * (R₀.L : ℝ) ^ 3, m₁, by positivity, by positivity, ?_⟩
  intro S n hSL hnk hT10 mw RW hmw hsz h126 hC hM hR hD cGam' Ysh hYsh Yt a U t ht hUG hPl hJ Mstar hM5
    A'' n'' hlie hn0 hn hc Φ' hΦ' qc r hqc hr hY
  have hSLr : (S.L : ℝ) = R₀.L := by exact_mod_cast hSL
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hMstar0 : 0 ≤ Mstar := by positivity
  have hField := argumentRegular_baseBounds (Z := fineSet S Yt) hG U ht hPl hJ
  have hw : Odd (S.L ^ (m₁ + (qc.1 : ℕ))) := S.L_odd.pow
  obtain ⟨hM'le, hgauge⟩ := hCube hD hSL hnk hT10 hsz h126 hYsh U ht hUG hField hqc hr hY hw
  set M' := (Finset.univ.sup (boxOf (S.L ^ (m₁ + (qc.1 : ℕ))) hw.pos (cubeLo hM hR qc (r + 9))
    (cubeHi hM hR qc (r + 9)) (cubeLo_le_hi hM hR qc (r + 9))).cells) * S.L ^ m₁ with hM'def
  have hM'R : (M' : ℝ) ≤ Mstar := by
    have : ((M' : ℕ) : ℝ) ≤ (((2 * RW + 20) * S.L * S.L ^ mw + 2 * S.L ^ m₁ : ℕ) : ℝ) := by
      exact_mod_cast hM'le
    refine this.trans (le_of_eq ?_)
    push_cast; ring
  have hLt : 0 ≤ (S.L : ℝ) ^ 3 * t := by positivity
  have hbudget : (M' : ℝ) * ((S.L : ℝ) ^ 3 * t) ≤ cB := by
    have h1 : Mstar * t ≤ cB / (S.L : ℝ) ^ 3 := by rw [hSLr]; exact hM5
    have h2 : Mstar * t * (S.L : ℝ) ^ 3 ≤ cB := by
      rwa [le_div_iff₀ (by positivity)] at h1
    calc (M' : ℝ) * ((S.L : ℝ) ^ 3 * t) ≤ Mstar * ((S.L : ℝ) ^ 3 * t) :=
          mul_le_mul_of_nonneg_right hM'R hLt
      _ = Mstar * t * (S.L : ℝ) ^ 3 := by ring
      _ ≤ cB := h2
  obtain ⟨u, A, hu, hA, hg, hKb⟩ := hgauge hbudget
  have hK0 : 0 ≤ BB * M' * ((S.L : ℝ) ^ 3 * t) := by positivity
  refine qSmall_of_argument G hG hD hnk hT10 hsz hqc hr hY U A'' hlie hn0 hn hw hK0 u A hu hA hg hKb Φ' hΦ' ?_
  have hL2 : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ hL1
  have h3 : 2 * (BB * M' * ((S.L : ℝ) ^ 3 * t)) ≤ 2 * (S.L : ℝ) ^ 2 * (BB * (R₀.L : ℝ) ^ 3) * Mstar * t := by
    rw [← hSLr]
    have hx : 0 ≤ BB * (S.L : ℝ) ^ 3 * t := by positivity
    calc 2 * (BB * M' * ((S.L : ℝ) ^ 3 * t)) = 2 * (BB * (S.L : ℝ) ^ 3 * t) * M' := by ring
      _ ≤ 2 * (BB * (S.L : ℝ) ^ 3 * t) * Mstar := mul_le_mul_of_nonneg_left hM'R (by positivity)
      _ ≤ 2 * (S.L : ℝ) ^ 2 * (BB * (S.L : ℝ) ^ 3 * t) * Mstar := by
          have : 2 * (BB * (S.L : ℝ) ^ 3 * t) ≤ 2 * (S.L : ℝ) ^ 2 * (BB * (S.L : ℝ) ^ 3 * t) := by nlinarith
          exact mul_le_mul_of_nonneg_right this hMstar0
      _ = 2 * (S.L : ℝ) ^ 2 * (BB * (S.L : ℝ) ^ 3) * Mstar * t := by ring
  linarith

end WalkFamilies
end CoreLean
