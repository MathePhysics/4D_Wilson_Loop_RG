module

public import CoreLean.RemStepCells
public import CoreLean.RemPhiLocal
public import CoreLean.ParamLocA
public import CoreLean.LocalUnitsProof
public import CoreLean.RAF14

@[expose] public section

/-! # `Φ_□` reads the field on `Y_c(□)`

The proof of `lem:remainder-local`(i): `Φ_□(ℋ_n(s; 𝔟)|_□)`, the restriction to the centre. At a site `x` with
`ζ_□(x) ≠ 0`, `|x_ν − y_ν| < ⅔Ma_n` (`cubeZeta_support`), and the corners of the plaquettes at `x` lie within `a₀ ≤ Ma_n/6`
more, so within `⅚Ma_n` of the centre `y` of `□` and in the cells of `Y_c(□)` (`mem_stepCells_of_near`); hence `Φ_□` of
a form equals `Φ_□` of its part on `Y_c(□)` (`phiBox_congr`).
* `a0_le_stepSide`, `corner_near`, `phiBox_formP_step`. -/

open Metric

noncomputable section

namespace CoreLean
namespace StepCubes

open Lattices SeqDom SequenceAverages

variable {N : ℕ} [NeZero N] (S : SeqDom)

/-- `6a₀ ≤ Ma_n` for `6 ≤ M`. -/
theorem a0_le_stepSide (hM6 : 6 ≤ S.L ^ S.mM) (n : ℕ) : 6 * a0 S ≤ stepSide S n := by
  unfold stepSide sp
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have h1 : (6 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hM6
  have h2 : (1 : ℝ) ≤ (S.L : ℝ) ^ n := one_le_pow₀ hL
  have he : 0 < eta S.L S.k := eta_pos S.Lpos
  calc 6 * a0 S = 6 * 1 * eta S.L S.k := by simp [a0]
    _ ≤ (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ n * eta S.L S.k := by gcongr
    _ = (S.L : ℝ) ^ S.mM * ((S.L : ℝ) ^ n * eta S.L S.k) := by ring

/-- **The points within `a₀` of a site in the support of `ζ_□` are within `⅚Ma_n` of the centre.** -/
theorem corner_near {n : ℕ} (k : Fin 4 → Fin (stepQ S n)) (x z : Site (SequenceAverages.N0 S))
    (hζ : stepZeta S n k x ≠ 0) (hz : dist (S.ef z) (S.ef x) ≤ a0 S) (h6 : 6 * a0 S ≤ stepSide S n) (ν : Fin 4) :
    ‖S.ef z ν - ((stepSide S n * ((k ν : ℕ) + 1 / 2) : ℝ) : AddCircle (ellT S.L S.mT))‖ < 5 / 6 * stepSide S n := by
  have hp : 0 < ellT S.L S.mT := Fact.out
  have hs := cubeZeta_support (ellT S.L S.mT) (stepSide S n) (stepSide_pos S n) k (S.ef x) hζ ν
  set t := S.ef x ν - ((stepSide S n * ((k ν : ℕ) + 1 / 2) : ℝ) : AddCircle (ellT S.L S.mT))
  have ht : ‖t‖ < 2 / 3 * stepSide S n := by
    have e : ((rep (ellT S.L S.mT) t : ℝ) : AddCircle (ellT S.L S.mT)) = t := coe_rep _ t
    rw [← e]
    exact (norm_coe_le_abs hp _).trans_lt hs
  have hzx : ‖S.ef z ν - S.ef x ν‖ ≤ a0 S := by
    rw [← Pi.sub_apply]
    exact (norm_le_pi_norm (S.ef z - S.ef x) ν).trans (by rw [← dist_eq_norm]; exact hz)
  calc ‖S.ef z ν - ((stepSide S n * ((k ν : ℕ) + 1 / 2) : ℝ) : AddCircle (ellT S.L S.mT))‖
      = ‖(S.ef z ν - S.ef x ν) + t‖ := by simp only [t]; congr 1; abel
    _ ≤ ‖S.ef z ν - S.ef x ν‖ + ‖t‖ := norm_add_le _ _
    _ < 5 / 6 * stepSide S n := by linarith

/-- **`Φ_□(𝐀) = Φ_□(𝐀|_{Y_c(□)})`.** -/
theorem phiBox_formP_step [NeZero (SequenceAverages.N0 S)] (hM6 : 6 ≤ S.L ^ S.mM) {n : ℕ}
    (k : Fin 4 → Fin (stepQ S n)) (U : Config N (SequenceAverages.N0 S)) (η : ℝ)
    (A : Form1 N (SequenceAverages.N0 S)) :
    DirectAction.phiBox (stepZeta S n k) U η
        (WalkFamilies.formP (⋃ c ∈ stepCells S n k, cell (stepSide S n) c) A) =
      DirectAction.phiBox (stepZeta S n k) U η A := by
  have h6 := a0_le_stepSide S hM6 n
  have hin : ∀ x z : Site (SequenceAverages.N0 S), stepZeta S n k x ≠ 0 → dist (S.ef z) (S.ef x) ≤ a0 S →
      S.ef z ∈ ⋃ c ∈ stepCells S n k, cell (stepSide S n) c := fun x z hζ hz => by
    obtain ⟨c, hc, hzc⟩ := mem_stepCells_of_near S n k (S.ef z) (corner_near S k x z hζ hz h6)
    exact Set.mem_biUnion hc hzc
  have hfp : ∀ (μ : Fin 4) (z : Site (SequenceAverages.N0 S)),
      S.ef z ∈ ⋃ c ∈ stepCells S n k, cell (stepSide S n) c →
      WalkFamilies.formP (⋃ c ∈ stepCells S n k, cell (stepSide S n) c) A μ z = A μ z := fun μ z hz => by
    simp only [WalkFamilies.formP, if_pos hz]
  symm
  refine DirectAction.phiBox_congr _ U η A _ fun x hζ μ ν _ => ⟨?_, ?_, ?_, ?_⟩
  · exact (hfp μ x (hin x x hζ (by rw [dist_self]; exact (a0_pos S).le))).symm
  · exact (hfp ν _ (hin x _ hζ (WalkFamilies.dist_ef_add_unit x μ))).symm
  · exact (hfp μ _ (hin x _ hζ (WalkFamilies.dist_ef_add_unit x ν))).symm
  · exact (hfp ν x (hin x x hζ (by rw [dist_self]; exact (a0_pos S).le))).symm


/-- **`Σ_□Φ_□(𝐇|_{Y_c(□)}) = A(e^{ia₀𝐇}U) − A(U)`** (`eq:cube-partition`). -/
theorem step_phiBox_sum [NeZero (SequenceAverages.N0 S)] (hM6 : 6 ≤ S.L ^ S.mM) {n : ℕ} (hn : n ≤ S.k)
    (U : Config N (SequenceAverages.N0 S)) (H : Form1 N (SequenceAverages.N0 S)) :
    ∑ k : Fin 4 → Fin (stepQ S n), DirectAction.phiBox (stepZeta S n k) U (a0 S)
        (WalkFamilies.formP (⋃ c ∈ stepCells S n k, cell (stepSide S n) c) H) =
      action (AverageHolo.moveC U (PairConcrete.aC S • H)) - action U := by
  simp only [phiBox_formP_step S hM6]
  rw [DirectAction.phiBox_sum Finset.univ (fun k => stepZeta S n k) (fun x => stepZeta_sum S hn x) U (a0 S) H]
  rw [← WalkLocal.expMul_eq_moveC]

end StepCubes
end CoreLean
