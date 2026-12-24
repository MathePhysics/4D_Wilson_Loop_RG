module

public import CoreLean.CubeLayer
public import CoreLean.RetainedLandauDivergenceStatement
public import CoreLean.P3B20

@[expose] public section

/-! # `prop:cube-gauge`, CG4b: the norm `‖𝔥‖_{∞,*}` at the points of `□^{∼4}`

Proof of `prop:cube-gauge`, "The data and the form": "By part (ii) of that theorem `‖𝔥‖_{∞,*} ≤ B₆ε` in the units of
`𝖲`; in particular, at the points of `□^{∼4}`, which lie in the layer `n + 1` of `𝖲`, `a_{n+1}‖𝔥‖` and
`a_{n+1}²‖∇_{id}𝔥‖` are at most `B₆ε`." The norm `‖·‖_{∞,*}` of a form `A` at the trivial configuration with the weight
`1` is the maximum of the suprema of `a_{sc(x)}‖A(x)‖` and of `a_{sc(x)}²‖∇_{id}A(x)‖` (`landauFieldNorm`), each a
supremum of finitely many numbers (`le_landauValueNorm`); at the points of `□^{∼4}` the scale is `n + 1` (`sc_cube4`),
so that the two terms of `eq:cube-gauge` are at most the norm (`cube4_sup_le`, `cube4_grad_le`).
* `vectorBlockSpacing_cube4`, `cube4_sup_le`, `cube4_grad_le`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes
  WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom)

/-- At the fine points of `□^{∼4}` the spacing of the minimal sequence of `□₀` is `a_{n+1}`. -/
theorem vectorBlockSpacing_cube4 {hG : G.LieInput} (Q : PairSetting hG S) {n : ℕ} (hn : n + 1 ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n)) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (x : Site (SequenceAverages.N0 S))
    (hx : S.ef x ∈ cube4 S n k) :
    vectorBlockSpacing (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) x = sp S.L S.k (n + 1) := by
  unfold vectorBlockSpacing
  rw [sc_cube4 S Q hn k hM x hx]
  unfold sp
  change eta S.L S.k * (S.L : ℝ) ^ (n + 1) = (S.L : ℝ) ^ (n + 1) * eta S.L S.k
  ring

/-- **`a_{n+1}‖A‖_∞ ≤ ‖A‖_{∞,*}` on `□^{∼4}`.** -/
theorem cube4_sup_le {hG : G.LieInput} (Q : PairSetting hG S) {n : ℕ} (hn : n + 1 ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n)) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    (A : Form1 N (SequenceAverages.N0 S)) :
    sp S.L S.k (n + 1) * sup1On S (cube4 S n k) A ≤
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
        (fun _ => 1) A := by
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have h0 : 0 ≤ landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
      (fun _ => 1) A := (landauValueNorm_nonneg _ _).trans (le_max_left _ _)
  rw [mul_comm, ← le_div_iff₀ hsp]
  refine (supOn_le_iff (div_nonneg h0 hsp.le)).2 fun q hq => ?_
  rw [le_div_iff₀ hsp]
  have hx : S.ef q.2 ∈ cube4 S n k := hq.1
  have h := le_landauValueNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ => 1) (-1)
    A q.1 q.2
  rw [vectorBlockSpacing_cube4 S Q hn k hM q.2 hx, neg_neg, Real.rpow_one] at h
  simp only [landauSiteWeight] at h
  rw [one_mul] at h
  rw [mul_comm]
  exact h.trans (by unfold landauFieldNorm; exact le_max_left _ _)

/-- **`a_{n+1}²‖∇_{id}A‖_∞ ≤ ‖A‖_{∞,*}` on `□^{∼4}`.** -/
theorem cube4_grad_le {hG : G.LieInput} (Q : PairSetting hG S) {n : ℕ} (hn : n + 1 ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n)) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    (A : Form1 N (SequenceAverages.N0 S)) :
    sp S.L S.k (n + 1) ^ 2 * supGradOn S (cube4 S n k) (fun _ _ => 1) A ≤
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
        (fun _ => 1) A := by
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have hsp2 : 0 < sp S.L S.k (n + 1) ^ 2 := by positivity
  have h0 : 0 ≤ landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
      (fun _ => 1) A := (landauValueNorm_nonneg _ _).trans (le_max_left _ _)
  rw [mul_comm, ← le_div_iff₀ hsp2]
  refine (supOn_le_iff (div_nonneg h0 hsp2.le)).2 fun q hq => ?_
  rw [le_div_iff₀ hsp2]
  have hx : S.ef q.2.2 ∈ cube4 S n k := hq.1
  have h := le_landauValueNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ => 1) (-2)
    (fun i : Fin 4 × Fin 4 => Dfw (aC (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)))
      (fun _ _ => 1) i.1 (A i.2)) (q.1, q.2.1) q.2.2
  rw [vectorBlockSpacing_cube4 S Q hn k hM q.2.2 hx, neg_neg] at h
  simp only [landauSiteWeight] at h
  have e : sp S.L S.k (n + 1) ^ (2 : ℝ) = sp S.L S.k (n + 1) ^ 2 := Real.rpow_natCast _ 2
  rw [e] at h
  rw [one_mul] at h
  rw [mul_comm]
  change sp S.L S.k (n + 1) ^ 2 * ‖Dfw (aC S) (fun _ _ => 1) q.1 (A q.2.1) q.2.2‖ ≤ _
  exact h.trans (by unfold landauFieldNorm; exact le_max_right _ _)

end RetainedSmallField
end CoreLean

end
