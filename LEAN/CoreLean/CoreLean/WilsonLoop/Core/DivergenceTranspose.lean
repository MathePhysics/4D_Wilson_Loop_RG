module

public import CoreLean.WilsonLoop.Core.ParameterLineariseTranspose
import CoreLean.ParamFieldJ
import CoreLean.RetainedTripleSetTransposeBounds
import CoreLean.RetainedTripleSetLocality

/-!
# The transpose of the lift on a source in divergence form

The data `μ₁ = Hᵀ(𝖭₀(A) + Δ(𝐔)A)` and `μ₂ = Hᵀ𝐉` of Supplement `eq:gradient-representation` are
transposes at one-forms `D^*_𝐔 K + D_𝐔ψ + p`.  Such a one-form has no bound of order `-3` which is
uniform in the spacing, but its transpose has one, by the sizes of `K`, `ψ` and `p` near `Z`, since
the differences act on the lift.  This is Core `eq:minimiser-transpose` for the lift of a triple.

## Main statements

* `retainedTripleSetLiftTranspose_divergence_le`: the bound of `Hᵀ(D^*_V K + D_Vψ + p)`.

## Implementation notes

`WalkLocal.retainedTripleSet_lift_transpose_bound` is the same bound for a background in `Gᶜ` near
`Z`, for `G ≤ Gᶜ`.  Here the transports at the bonds which meet `Z` are assumed to be bounded, which
holds for a configuration with values in `G` there, and nothing is asked of `G`.

## References

Core `eq:minimiser-transpose`, `eq:linearising-transposes`.  Supplement `prop:two-run-gradients`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete ConcretePairing
  WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}

/-- The constant of `Hᵀ` on the sources in divergence form, for the bound `B` of `H` at the rate
`θ` and the rate `ρ` of the sum over the blocks. -/
def divergenceTransposeConst (N L : ℕ) (B θ ρ : ℝ) : ℝ :=
  N * (B * √N * summationC1 L (1 / 2) ρ *
    (32 + 8 * (L : ℝ) ^ 2 * Real.exp (6 * θ) + 4))

theorem divergenceTransposeConst_nonneg (N L : ℕ) {B : ℝ} (θ ρ : ℝ) (hB : 0 ≤ B) :
    0 ≤ divergenceTransposeConst N L B θ ρ := by
  have := summationC1_nonneg L (1 / 2) ρ
  unfold divergenceTransposeConst
  positivity

/-- The sum over the blocks of a decaying weight (Core `lem:summation`). -/
theorem sum_exp_neg_dB_le {θ ρ : ℝ} (hρ : 0 < ρ) (hρθ : ρ ≤ 2 * θ)
    (hsep : S.toContSeq.r1 (1 / 2) ρ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (c : Bp S) :
    ∑ y : Bp S, Real.exp (-(θ * dB S y c)) ≤ summationC1 S.L (1 / 2) ρ := by
  have h := S.summation_fine (α := 1 / 2) (δ := ρ) (by norm_num) hρ hsep c.2
  rw [← Finset.sum_coe_sort] at h
  refine (Finset.sum_le_sum fun y _ ↦ Real.exp_le_exp.2 (neg_le_neg ?_)).trans h
  rw [dB, S.dF_comm y.1 c.1]
  exact mul_le_mul_of_nonneg_right (by linarith) (dB_nonneg S c y)

variable {hG : G.LieInput} {Z : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)}
  {op : RetainedTripleSetOperators hG Z} {β B θ ρ : ℝ}

omit [NeZero N] in
/-- The transport estimate for Core `eq:minimiser-transpose`. A configuration with values in
`G` on the enlargement of `Z` has inverse adjoint transports bounded by two on bonds meeting
`Z`, as required by `retainedTripleSetLiftTranspose_divergence_le`. -/
theorem norm_Ad_inv_le_of_mem_enlargement
    (hV : ∀ μ x, S.ef x ∈ retainedTripleSetEnlargement Z → V μ x ∈ G.carrier)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : S.ef x ∈ Z ∨ S.ef (x + unit _ μ) ∈ Z)
    (X : Matrix (Fin N) (Fin N) ℂ) : ‖Ad (V μ x)⁻¹ X‖ ≤ 2 * ‖X‖ := by
  have hx' : S.ef x ∈ retainedTripleSetEnlargement Z := by
    rcases hx with hx | hx
    · exact retainedTripleSet_mem_enlargement hx (by rw [dist_self]; exact (a0_pos S).le)
    · exact retainedTripleSet_mem_enlargement hx
        (by rw [dist_comm]; exact RetainedSmallField.dist_ef_add_unit S x μ)
  rw [GaugeGroup.opNorm_Ad (G.carrier.inv_mem (hV μ x hx'))]
  exact le_mul_of_one_le_left (norm_nonneg _) one_le_two

/-- **The transpose of `H` on a source in divergence form** (Core `eq:minimiser-transpose`): if in
the enlargement of `Z` the tensor `K` is antisymmetric and `a²‖K‖`, `a²‖ψ‖` and `a³‖p‖` are at most
`M`, then `Hᵀ(D^*_V K + D_Vψ + p)` is at most a constant times `M` in the norm of order `-3`. The
transports back along the bonds which meet `Z` are assumed here to be bounded by `2`. -/
theorem retainedTripleSetLiftTranspose_divergence_le (hB : 0 ≤ B) (hρ : 0 < ρ) (hρθ : ρ ≤ 2 * θ)
    (hsep : S.toContSeq.r1 (1 / 2) ρ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hop : RetainedTripleSetOperatorBounds hG Z V op β B θ)
    (hV : ∀ μ x, S.ef x ∈ Z ∨ S.ef (x + unit _ μ) ∈ Z → ∀ X, ‖Ad (V μ x)⁻¹ X‖ ≤ 2 * ‖X‖)
    {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)}
    {p : Form1 N (SequenceAverages.N0 S)} {M : ℝ} (hM : 0 ≤ M)
    (hanti : ∀ μ ν x, S.ef x ∈ retainedTripleSetEnlargement Z → K μ ν x = -K ν μ x)
    (hK : ∀ μ ν x, S.ef x ∈ retainedTripleSetEnlargement Z →
      vectorBlockSpacing S x ^ 2 * ‖K μ ν x‖ ≤ M)
    (hψ : ∀ x, S.ef x ∈ retainedTripleSetEnlargement Z → vectorBlockSpacing S x ^ 2 * ‖ψ x‖ ≤ M)
    (hp : ∀ μ x, S.ef x ∈ retainedTripleSetEnlargement Z →
      vectorBlockSpacing S x ^ 3 * ‖p μ x‖ ≤ M) :
    retainedTripleSetLayerOrderThreeNorm Z (fun _ ↦ 1) (retainedTripleSetLiftTranspose hG Z op
      (landauDivergenceCurrent V K ψ p)) ≤ divergenceTransposeConst N S.L B θ ρ * M := by
  classical
  let Z' := retainedTripleSetEnlargement Z
  -- The entries cut off outside the enlargement give the same transpose.
  let K' : Form2 N (SequenceAverages.N0 S) := fun μ ν x ↦ if S.ef x ∈ Z' then K μ ν x else 0
  let ψ' : Form0 N (SequenceAverages.N0 S) := fun x ↦ if S.ef x ∈ Z' then ψ x else 0
  let p' : Form1 N (SequenceAverages.N0 S) := fun μ x ↦ if S.ef x ∈ Z' then p μ x else 0
  have hcongr : retainedTripleSetLiftTranspose hG Z op (landauDivergenceCurrent V K' ψ' p') =
      retainedTripleSetLiftTranspose hG Z op (landauDivergenceCurrent V K ψ p) :=
    retainedTripleSetLiftTranspose_compress_congr hG Z op
      (retainedTripleSet_current_congr hG (Y := Set.univ) (fun _ _ ↦ Set.subset_univ _) V V
        (fun _ _ _ ↦ rfl) (K', ψ', p') (K, ψ, p) (fun _ _ _ hx ↦ ite_eq_left hx)
        (fun _ hx ↦ ite_eq_left hx) (fun _ _ hx ↦ ite_eq_left hx))
  have hcut {a : ℝ} {x : Site (SequenceAverages.N0 S)} {X : Matrix (Fin N) (Fin N) ℂ}
      (h : S.ef x ∈ Z' → a * ‖X‖ ≤ M) : a * ‖if S.ef x ∈ Z' then X else 0‖ ≤ M := by
    split_ifs with hx
    exacts [h hx, by rwa [norm_zero, mul_zero]]
  have hθ : 0 ≤ θ := by linarith
  have hb : 0 ≤ B * √N := mul_nonneg hB (Real.sqrt_nonneg _)
  have hC := summationC1_nonneg S.L (1 / 2) ρ
  refine (retainedTripleSetLayerOrderThreeNorm_le Z _ _ (mul_nonneg
    (divergenceTransposeConst_nonneg N S.L θ ρ hB) hM)).2 fun c ↦ ?_
  rw [← hcongr, retainedAverageLayerWeight, neg_neg, one_mul,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine (tripleSet_lift_transpose_bound Z V (retainedTripleSetLift hG Z op)
    (retainedTripleSetLiftTranspose hG Z op) (retainedTripleSetLiftTranspose_pair hG Z op) hRM hb hθ
    hC (sum_exp_neg_dB_le hρ hρθ hsep) (fun w hw ν ↦ retainedTripleSetLift_weighted_bound hG Z V op
      hB hop w hw ν) (fun ν μ x ↦ ?_) K' ψ' p' (fun μ ν x ↦ ?_) hM hM hM
    (fun μ ν x ↦ hcut (hK μ ν x)) (fun x ↦ hcut (hψ x)) (fun μ x ↦ hcut (hp μ x)) c).trans_eq ?_
  · -- The difference of the lift vanishes at the bonds which do not meet `Z`.
    by_cases h : S.ef (x - unit _ μ) ∈ Z ∨ S.ef (x - unit _ μ + unit _ μ) ∈ Z
    · exact hV μ _ h _
    · rw [not_or] at h
      have h₀ : Dfw (aC S) V μ (retainedTripleSetLift hG Z op ν μ) (x - unit _ μ) = 0 := by
        have h₁ : retainedTripleSetLift hG Z op ν μ (x - unit _ μ) = 0 :=
          retainedTripleSet_supported_zero hG Z _ μ _ h.1
        have h₂ : retainedTripleSetLift hG Z op ν μ (x - unit _ μ + unit _ μ) = 0 :=
          retainedTripleSet_supported_zero hG Z _ μ _ h.2
        rw [Dfw, h₁, h₂]
        simp [Ad]
      simp [h₀, Ad]
  · simp only [K']
    split_ifs with h
    exacts [hanti μ ν x h, neg_zero.symm]
  · unfold divergenceTransposeConst
    ring

end CoreLean.WalkLocal
