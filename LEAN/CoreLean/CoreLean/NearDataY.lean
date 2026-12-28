module

public import CoreLean.NearData
public import CoreLean.NearDataLat
public import CoreLean.NearDataShift
public import CoreLean.NearDataRect

@[expose] public section

/-! # `lem:near-data-differences`: the data `A(𝐀)` on the bonds of `□₀`

`B(𝐀) = F(A(𝐀)|_{□₀})` (`nearB_eq_nearF`) for the data `Y_A = A(𝐀)` on the bonds of the support `□₀` with values in
`𝔤^c` (`nearY`, by `nearA_mem` from `a₀‖𝐀‖, a₀‖𝔥‖ ⩽ 1/32` there: `eq:near-field` and `‖𝔥‖_{∞,*}` at the layer `0`,
`near_h_layer`). On the support, `extD Y_A = A(𝐀) = a₀^{−1}Ψ(a₀𝐀, a₀𝔥)` (`extD_nearY`, `nearA_eq_psi`).
* `nearY`, `nearB_eq_nearY`, `extD_nearY`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet NearDataPsi

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The hypotheses under which `A(𝐀)` has values in `𝔤^c` on the bonds of `□₀`. -/
structure NearYHyp {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n)) (h A : Form1 N (SequenceAverages.N0 S)) : Prop where
  Alie : ∀ μ x, A μ x ∈ G.lieC
  hlie : ∀ μ x, h μ x ∈ G.lieC
  Asmall : ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ → a0 S * ‖A μ x‖ ≤ 1 / 32
  hland : landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
    (fun _ => 1) h ≤ 1 / 32

theorem NearYHyp.hsmall {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ} {hn : n + 1 ≤ S.k}
    {k : Fin 4 → Fin (stepQ S n)} {h A : Form1 N (SequenceAverages.N0 S)} (H : NearYHyp (G := G) Q n hn k h A)
    (j : ℕ) (hj : j ≤ S.k) (hjn : j ≤ n) (b : nearSupport Q n k j hj) : a0 S * ‖h b.val.1 b.val.2‖ ≤ 1 / 32 := by
  have hhb := near_h_layer S Q hn k hj (by omega) h H.hland
  have ha0 : a0 S = sp S.L S.k 0 := by
    show eta S.L S.k = (S.L : ℝ) ^ 0 * eta S.L S.k
    rw [pow_zero, one_mul]
  have hb0 : b.val ∈ supportBondSet (nearT S Q n k j hj) ((nearT S Q n k j hj).ef ⁻¹' (nearT S Q n k j hj).Ω 0 ∩
      (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)) := by
    refine ⟨⟨?_, b.2.1⟩, ⟨?_, b.2.2⟩⟩ <;> simp [(nearT S Q n k j hj).Ω_zero]
  have h1 := hhb 0 b.val hb0
  rw [← ha0] at h1
  exact h1

/-- **The data `Y_A = A(𝐀)|_{□₀}`.** -/
def nearY {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ} {hn : n + 1 ≤ S.k}
    {k : Fin 4 → Fin (stepQ S n)} {h A : Form1 N (SequenceAverages.N0 S)} (H : NearYHyp (G := G) Q n hn k h A)
    (j : ℕ) (hj : j ≤ S.k) (hjn : j ≤ n) : NearData hG S Q n k j hj := fun b =>
  ⟨nearA h A b.val.1 b.val.2, nearA_mem (hG := hG) S h A _ _ (H.Alie _ _) (H.hlie _ _) (H.Asmall _ _ b.2)
    (H.hsmall j hj hjn b)⟩

theorem nearB_eq_nearY {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ} {hn : n + 1 ≤ S.k}
    {k : Fin 4 → Fin (stepQ S n)} {h A : Form1 N (SequenceAverages.N0 S)} (H : NearYHyp (G := G) Q n hn k h A)
    (j : ℕ) (hj : j ≤ S.k) (hjn : j ≤ n) :
    nearB Q n k j hj h A = nearF Q n k j hj (nearY H j hj hjn) :=
  nearB_eq_nearF Q n k j hj h A _ fun _ => rfl

open Classical in
theorem extD_nearY {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ} {hn : n + 1 ≤ S.k}
    {k : Fin 4 → Fin (stepQ S n)} {h A : Form1 N (SequenceAverages.N0 S)} (H : NearYHyp (G := G) Q n hn k h A)
    (j : ℕ) (hj : j ≤ S.k) (hjn : j ≤ n) (ρ : Fin 4) (y : Site (SequenceAverages.N0 S))
    (hy : (ρ, y) ∈ nearSupport Q n k j hj) :
    extD (nearY H j hj hjn) (ρ, y) = fieldF (a0 S) (A ρ) (h ρ) y := by
  unfold extD
  refine (dite_eq_left_of_eq_true (eq_true hy)).trans ?_
  exact (nearA_eq_psi S h A ρ y).trans (fieldF_eq (a0 S) (A ρ) (h ρ) y).symm

end RetainedSmallField
end CoreLean

end
