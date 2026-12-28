module

public import CoreLean.AA2a
public import CoreLean.AA2f
public import CoreLean.AA3d

@[expose] public section

/-! # `lem:background-admissible`, BGA1: smallness of the background on the cubes of the walks

The step "the gauge of the cube" of the proof of `lem:argument-admissible`(ii) for a configuration with values in `G`
which satisfies `eq:plaquette-regular` with the constant `t` on a support `W` of the step (`IsWalkSupport`): it is small
on every cube `□̃^{r+9}` of the walks, `r ≤ R_W`, with `α + α₁ < c'_Γ`, when `2L²B'_2M_⋆t < c'_Γ` and `M_⋆t ≤ c'_5`. The
constants `c'_5` and `B'_2` are those of the gauge on the cover box (`cube_box_gauge`, from `prop:landau-variants`), whose
enlargement lies in `W` (`bigBox_support`). The proof is that of the step in `argument_admissible_ii_T`.
* `background_small`. -/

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
theorem background_small (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) :
    ∃ (c5' B2' : ℝ) (m₁ : ℕ), 0 < c5' ∧ 0 ≤ B2' ∧
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (mw RW : ℕ) (hmw : mw ≤ (oldSeq S n).mM), (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM →
      6 * S.L * (21 * S.L) * S.L ^ m₁ ≤ S.L ^ mw →
    ∀ (hC : RetainedBaseCells (oldSeq S n) mw),
    ∀ (hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM)
      (hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R)
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
    ∀ (cGam' : ℝ) (W : Set (Site (SequenceAverages.N0 S))), IsWalkSupport S n mw RW ΩD W →
    ∀ (U : Config N (SequenceAverages.N0 S)) (t : ℝ), 0 ≤ t → (∀ μ x, U μ x ∈ G.carrier) →
    RetainedBaseFieldBounds (S := S) hG W U t →
    let Mstar : ℝ := (2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁
    Mstar * t ≤ c5' → 2 * (S.L : ℝ) ^ 2 * B2' * Mstar * t < cGam' →
      ∀ Φ' : Quad (walkSeq S n mw hmw hC) N, Φ'.U = U →
      ∀ qc r, (toDomainsDirichlet (walkSeq S n mw hmw hC) hM hR hD).InD qc → r ≤ RW → Φ' ∈ QSmall G cGam' (r + 9) qc := by
  obtain ⟨m₁, hBox⟩ := retained_landau_box R₀ G hG hGc hconn
  have hL3 : 3 ≤ R₀.L := R₀.three_le_L
  have hSize : 2 ≤ 21 * R₀.L * R₀.L ^ m₁ := by
    have := pow_pos R₀.Lpos m₁
    nlinarith
  obtain ⟨cB, BB, hcB, hBB, hCube⟩ := cube_box_gauge hG R₀.L m₁ hL3 R₀.L_odd hSize hBox
  have hL0 : (0 : ℝ) < R₀.L := by exact_mod_cast R₀.Lpos
  refine ⟨cB / (R₀.L : ℝ) ^ 3, BB * (R₀.L : ℝ) ^ 3, m₁, by positivity, by positivity, ?_⟩
  intro S n hSL hnk hT10 mw RW hmw hsz h126 hC hM hR ΩD hD hWD cGam' W hW U t ht hUG hField Mstar hM5 hc
    Φ' hΦ' qc r hqc hr
  have hSLr : (S.L : ℝ) = R₀.L := by exact_mod_cast hSL
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hMstar0 : 0 ≤ Mstar := by positivity
  have hw : Odd (S.L ^ (m₁ + (qc.1 : ℕ))) := S.L_odd.pow
  obtain ⟨hM'le, hgauge⟩ := hCube hD hSL hnk hT10 hsz h126 U ht hUG hField hqc hr hw
    fun x hx => bigBox_support hD hnk hT10 hsz h126 hW hqc hr hw hx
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
  refine qSmall_of_argument G hG hD hnk hT10 hsz (Ysh := Set.univ) (W := Set.univ) hqc hr
    (fun _ _ => ⟨Set.mem_univ _, fun _ _ => Set.mem_univ _⟩) U
    (0 : Form1 N (SequenceAverages.N0 S)) (fun _ _ => (G.lieCSubmodule hG).zero_mem) le_rfl (FormBoundOn.of_norm fun x _ => ?_) hw hK0 u A hu
    hA hg hKb Φ' (hΦ'.trans (by rw [smul_zero, moveC_zero])) ?_
  · have e2 : (fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) U (0 : Form1 N _) q x) = 0 := by
      funext q
      funext y
      simp [Transports.gradU, Dfw, Ad]
    have e1 : (fun μ => (0 : Form1 N (SequenceAverages.N0 S)) μ x) = 0 := rfl
    rw [e1, e2, norm_zero, norm_zero, mul_zero, mul_zero, add_zero]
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
  rw [mul_zero, add_zero]
  exact h3.trans_lt hc

end WalkFamilies
end CoreLean
