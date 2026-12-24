module

public import CoreLean.NearActionField
public import CoreLean.NearActionAnalytic
public import CoreLean.NearGraph

@[expose] public section

/-! # The action terms of the near function and `prop:near-derivatives`(v)

BALABAN_CORE.tex (`4ce7812bd99d`), `lem:near-function`: "Let `𝒵_□` be the set of the points `z ∈ T^{(j)}` for which the function
`h^{(j)}_z` of `eq:base-point-partition` vanishes outside `□^{∼2}`"; proof, "The action terms": "By
Proposition `prop:near-derivatives`(v), with `Z = □₀`, the union `X'_z ⊂ □^{∼3}` of the cubes of side `a₀` which meet `X_z`,
`F = G_z`, and `S = Cα₂²`".

`zBox` is `𝒵_□`, the sites `z` of `T^{(j)}` whose function `h_z` vanishes at the sites outside `□^{∼2}`. For them the set
`actSet S j z` is at the distance `½Ma_n` from the complement of `□₀` (`actSet_far`), the hypothesis of
`prop:near-derivatives`(v), and `G_z` is holomorphic everywhere (`actF_analyticAt`).
* `zBox`, `hBase_self`, `actF_analyticAt`, `actSet_far`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages RetainedVariational PairConcrete StepCubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

variable (S : SeqDom)

open Classical in
/-- **`𝒵_□`**: the sites `z ∈ T^{(j)}` whose `h_z` vanishes outside `□^{∼2}`. -/
def zBox (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) : Finset (Site (SequenceAverages.N0 S)) :=
  Finset.univ.filter fun z => Blocks.InLat S.L j z ∧ ∀ x, hBase S.L j z x ≠ 0 → S.ef x ∈ cube2 S n k

lemma hBase_self (j : ℕ) (z : Site (SequenceAverages.N0 S)) : hBase S.L j z z = 1 := by
  unfold hBase
  simp [Blocks.cd]

omit [NeZero N] in
/-- **`G_z` is holomorphic.** -/
lemma actF_analyticAt {hG : G.LieInput} (j : ℕ) (z : Site (SequenceAverages.N0 S))
    (A : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG) : AnalyticAt ℂ (actF S j z) A :=
  (analyticAt_actionW_expMul (aC S) (hBase S.L j z) (fun _ _ => 1) (liftFormL hG A)).comp
    ((liftFormL hG).analyticAt A)

/-- **The set near `X_z` lies at the distance `½Ma_n` from the complement of `□₀`.** -/
lemma actSet_far {n : ℕ} (hn : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hjn : j ≤ n)
    (hR : 2 ≤ ngR S n j) {z : Site (SequenceAverages.N0 S)} (hz : z ∈ zBox S n k j) :
    ∀ p ∈ actSet S j z, ∀ w ∉ cube0 S n k, gridSide S (S.L ^ S.mM) n / 2 ≤ dist p w := by
  intro p hp w hw
  classical
  unfold zBox at hz
  rw [Finset.mem_filter] at hz
  have hz2 := hz.2.2 z (by rw [hBase_self]; exact one_ne_zero)
  have h2 : cube2 S n k = cell (2 * (((1 + 2 : ℕ) : ℝ) * stepSide S n)) (cornerPt S n k) :=
    tildeIter_stepCube S hn k 2
  rw [h2, mem_cell] at hz2
  rw [cube0_eq_cell S hn k, mem_cell] at hw
  push Not at hw
  push_cast at hz2 hw
  have ha0 := eta_pos (k := S.k) S.Lpos
  have hLj : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hp' : ‖p - S.ef z‖ ≤ ((S.L : ℝ) ^ j + 2) * a0 S :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 hp
  have hstep := stepSide_eq_ngR S hjn
  have hsp : sp S.L S.k j = (S.L : ℝ) ^ j * a0 S := rfl
  rw [gridSide_eq_stepSide, dist_eq_norm]
  have htri : ‖w - cornerPt S n k‖ ≤ ‖p - w‖ + ‖p - S.ef z‖ + ‖S.ef z - cornerPt S n k‖ := by
    have e : w - cornerPt S n k = -(p - w) + (p - S.ef z) + (S.ef z - cornerPt S n k) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ((norm_add_le _ _).trans ?_) le_rfl
    rw [norm_neg]
  have hj3 : ((S.L : ℝ) ^ j + 2) * a0 S ≤ 3 * sp S.L S.k j := by rw [hsp]; nlinarith
  have hs3 : 3 * sp S.L S.k j ≤ 2 * stepSide S n := by
    rw [hstep]; have := sp_pos' (S := S) j; nlinarith
  linarith

end RetainedSmallField
end CoreLean

end
