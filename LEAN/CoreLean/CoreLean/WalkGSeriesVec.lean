/-
`thm:walks`(ii) for `G` at the walk configuration (BALABAN_CORE.tex, the proof of `thm:walks`, the step "the series":
"By \eqref{eq:first-remainder}, `Δ_𝖺` has the right inverse `G_0Σ_R` on a space of finite dimension; it is therefore
invertible, and `G = G_0Σ_R`"), on the fine model: from `first_remainder_vec` and `‖R_Gπ‖ < 1` (in the supremum norm,
which `sup_of_blocks` bounds by `bc` from `eq:vector-factor`), the compressed kernel of `Δ_𝖺` is invertible and
`G = G_0Σ_{n≥0}(R_Gπ)ⁿ`.

* `piF1_D_univ`, `piF1_univ_mul`, `Gfam_P_left`, `Gfam_P_right`, `P_G0`, `G0_P`; `G_series_vec`.
-/
module

public import CoreLean.WalkGSeries
public import CoreLean.WalkVFacAssembly

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBounds WalkBridge SequenceOperators CompressedInverse

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

lemma piF1_D_univ {n : ℕ} [NeZero n] [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (ΩD : Set (Site n))
    (A : Form1 N n) : piF1 hG ΩD (piF1 hG Set.univ A) = piF1 hG ΩD A := by
  funext μ x
  have hU : bondsOf (Set.univ : Set (Site n)) μ = Set.univ := Set.eq_univ_of_forall fun _ => ⟨trivial, trivial⟩
  by_cases hx : x ∈ bondsOf ΩD μ <;> simp [piF1, Set.indicator_apply, hx, hU, piProj_idem]

lemma piF1_univ_mul {n : ℕ} [NeZero n] [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) :
    piF1 hG (Set.univ : Set (Site n)) * piF1 hG Set.univ = piF1 hG Set.univ :=
  LinearMap.ext fun A => piF1_idem hG _ A

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
  (heM : e + 1 ≤ S.mM)

lemma Gfam_P_left [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) :
    piF1 hG Set.univ * Gfam hM hR hme heM hG U q = Gfam hM hR hme heM hG U q := by
  unfold Gfam
  split_ifs with hq
  · refine LinearMap.ext fun f => ?_
    set D := cubeD (S := S) hM hR hq hme heM
    have h1 : piF1 hG D (GsT hM hR hq hme heM hG U f) = GsT hM hR hq hme heM hG U f := P_cinv (piF1_idem hG D) f
    show piF1 hG Set.univ (GsT hM hR hq hme heM hG U f) = GsT hM hR hq hme heM hG U f
    rw [← h1]
    exact piF1_univ_piF1 hG D _
  · exact mul_zero _

lemma Gfam_P_right [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) :
    Gfam hM hR hme heM hG U q * piF1 hG Set.univ = Gfam hM hR hme heM hG U q := by
  unfold Gfam
  split_ifs with hq
  · refine LinearMap.ext fun f => ?_
    set D := cubeD (S := S) hM hR hq hme heM
    have h2 : ∀ f, GsT hM hR hq hme heM hG U (piF1 hG D f) = GsT hM hR hq hme heM hG U f := fun f =>
      cinv_P (piF1_idem hG D) f
    show GsT hM hR hq hme heM hG U (piF1 hG Set.univ f) = GsT hM hR hq hme heM hG U f
    rw [← h2 (piF1 hG Set.univ f), piF1_D_univ, h2]
  · exact zero_mul _

lemma P_G0 [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) :
    piF1 hG Set.univ * WalkIdentities.G0 (fun q => HL (N := N) (hW S hM hR q)) (Gfam hM hR hme heM hG U) =
      WalkIdentities.G0 (fun q => HL (N := N) (hW S hM hR q)) (Gfam hM hR hme heM hG U) := by
  unfold WalkIdentities.G0
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hc : piF1 hG Set.univ * HL (N := N) (hW S hM hR q) = HL (hW S hM hR q) * piF1 hG Set.univ :=
    LinearMap.ext fun A => piF1_hmul hG _ _ A
  rw [← mul_assoc, ← mul_assoc, hc, mul_assoc (HL _) (piF1 hG Set.univ), Gfam_P_left]

lemma G0_P [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) :
    WalkIdentities.G0 (fun q => HL (N := N) (hW S hM hR q)) (Gfam hM hR hme heM hG U) * piF1 hG Set.univ =
      WalkIdentities.G0 (fun q => HL (N := N) (hW S hM hR q)) (Gfam hM hR hme heM hG U) := by
  unfold WalkIdentities.G0
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hc : piF1 hG Set.univ * HL (N := N) (hW S hM hR q) = HL (hW S hM hR q) * piF1 hG Set.univ :=
    LinearMap.ext fun A => piF1_hmul hG _ _ A
  rw [mul_assoc, ← hc, ← mul_assoc, mul_assoc (HL _), Gfam_P_right]

open scoped Classical in
/-- **`thm:walks`(ii) for `G`**: if `‖R_Gπ‖ < 1`, then the compressed kernel of `Δ_𝖺` is invertible and
`G = G_0Σ_{n≥0}(R_Gπ)ⁿ`. -/
theorem G_series_vec [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hM2 : 2 ≤ S.mM) (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hRMT : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q),
      2 * ((cubeT hM hR hq hme heM).L : ℝ) ≤
        (((cubeT hM hR hq hme heM).R * (cubeT hM hR hq hme heM).L ^ (cubeT hM hR hq hme heM).mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hK : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q),
      IsUnit (ckern (piF1 hG (cubeD (S := S) hM hR hq hme heM))
        (DeltaAD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          (cubeD (S := S) hM hR hq hme heM)
          (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos (cubeT hM hR hq hme heM)).ne'))))
    (hRs : ‖LinearMap.toContinuousLinearMap (WalkIdentities.RG (Asop S hG U)
      (Asop S hG U - DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'))
      (Pfam hM hR hme heM hG U) (fun q => HL (N := N) (hW S hM hR q)) (Gfam hM hR hme heM hG U) *
        piF1 hG Set.univ)‖ < 1) :
    IsUnit (ckern (piF1 hG Set.univ) (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'))) ∧
      GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') =
        WalkIdentities.G0 (fun q => HL (N := N) (hW S hM hR q)) (Gfam hM hR hme heM hG U) *
          ((∑' n : ℕ, LinearMap.toContinuousLinearMap (WalkIdentities.RG (Asop S hG U)
            (Asop S hG U - DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ
              (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'))
            (Pfam hM hR hme heM hG U) (fun q => HL (N := N) (hW S hM hR q)) (Gfam hM hR hme heM hG U) *
              piF1 hG Set.univ) ^ n : Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S)) :
            Module.End ℂ (Form1 N (SequenceAverages.N0 S))) := by
  have hA := first_remainder_vec hM hR hme heM hG U hM2 hRMS hRMT hn hK
  rw [sub_sub_cancel, ← mul_assoc] at hA
  exact WalkGSeries.cinv_series _ _ _ _ (piF1_univ_mul hG) (P_G0 hM hR hme heM hG U) (G0_P hM hR hme heM hG U) hA hRs

end WalkLocal
end CoreLean

end
