module

public import CoreLean.PolarisationCoefficients

@[expose] public section

/-! # The coefficients and the Ward identity of an invariant function of the data

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "(c): the comparison": "By the remark after Definition
`def:polarisation`, applied to each of the functions below, the second derivatives at `0` in the directions `X'1_b`,
`Y'1_c` are multiples of `tr X'Y'`", and (a): "`DΦ_□(0) = 0` and `D²Φ_□(0)[dλ, B₁] = 0` … of Lemma `lem:ward`(ii)".

For a function `E` of the data on the bonds of the layers of a sequence, holomorphic near `0` and invariant under the
transforms `T_λ` (the hypotheses of `nf_a`), and `𝔤` simple: the Ward data of `E` (`ward_of_invariance`) are perfect,
so there are numbers `m(b, b')` with `D²E(0)[B₁, B₂] = Σ_{b,b'}m(b, b')tr B₁(b)B₂(b')` (`D2_coefficients`),
`DE(0) = 0` (`D1_eq_zero`), and `D²E(0)[dλ, B₁] = 0` for every function `λ` of the fine sites with values in `𝔤^c`
(`ward_ii`), `(dλ)(b) = λ(b₊) − λ(b₋)` (`dlS`): `nf_ward`.
* `dlS`, `dataL_dlS`, `nf_ward`. -/

open Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational PairConcrete RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The difference `(dλ)(b) = λ(b₊) − λ(b₋)` of a function of the fine sites on the bonds of the layers. -/
def dlS {hG : G.LieInput} (T : SeqDom) (lam : Site (SequenceAverages.N0 T) → G.lieCSubmodule hG) :
    LBond T → G.lieCSubmodule hG :=
  fun b => lam (bondPlus T b) - lam (bondMinus T b)

omit [NeZero N] in
lemma dataL_dlS {hG : G.LieInput} (T : SeqDom) (lam : Site (SequenceAverages.N0 T) → G.lieCSubmodule hG)
    (W : Ward.WardData Mat (LBond T) (Site (SequenceAverages.N0 T))) (hmn : W.mn = bondMinus T)
    (hpl : W.pl = bondPlus T) : dataL hG T (dlS T lam) = W.dl (fun x => (lam x : Mat)) := by
  funext b
  simp only [dataL_apply, dlS, Submodule.coe_sub, Ward.WardData.dl, hmn, hpl]

open Classical in
/-- **The coefficients and the Ward identity** (see the module documentation). -/
theorem nf_ward (hGc : IsClosed G.mats) {hG : G.LieInput} (hsimple : SimpleLie hG) {T : SeqDom}
    (Et : (LBond T → G.lieCSubmodule hG) → ℂ) {ρ₀ s : ℝ} (hρ₀ : 0 < ρ₀) (hs : 0 < s)
    (hAn : ∀ B, ‖B‖ < ρ₀ → AnalyticAt ℂ Et B)
    (hinv : ∀ (lam : Site (SequenceAverages.N0 T) → G.lieCSubmodule hG) (B : LBond T → G.lieCSubmodule hG),
      ‖lam‖ ≤ s → ‖B‖ ≤ s → ∀ W : LBond T → G.lieCSubmodule hG,
        (∀ cb, (W cb : Mat) = TvB T (liftL hG lam) (dataL hG T B) cb) → Et W = Et B) :
    ∃ m : LBond T → LBond T → ℂ,
      (∀ B₁ B₂ : LBond T → G.lieCSubmodule hG,
        iteratedFDeriv ℂ 2 Et 0 ![B₁, B₂] = ∑ b, ∑ b', m b b' * Matrix.trace ((B₁ b : Mat) * (B₂ b' : Mat))) ∧
      fderiv ℂ Et 0 = 0 ∧
      ∀ (lam : Site (SequenceAverages.N0 T) → G.lieCSubmodule hG) (B₁ : LBond T → G.lieCSubmodule hG),
        iteratedFDeriv ℂ 2 Et 0 ![dlS T lam, B₁] = 0 := by
  classical
  obtain ⟨hirr, X₀, hX₀, Y₀, hY₀, hXY⟩ := hsimple
  obtain ⟨W, hWmn, hWpl, hWgc, hWD⟩ := ward_of_invariance G hGc hG T Et hρ₀ hs hAn hinv
  have hperf : W.Perfect := W.perfect_of_simple (hWgc ▸ hirr) ⟨X₀, hWgc ▸ hX₀, Y₀, hWgc ▸ hY₀, hXY⟩
  have hstarW : ∀ X ∈ W.gc, Matrix.conjTranspose X ∈ W.gc := fun X hX => by
    rw [hWgc] at hX ⊢
    exact GaugeGroup.conjTranspose_mem_lieC hX
  obtain ⟨m, hm⟩ := W.D2_coefficients hperf hstarW (hWgc ▸ hirr)
  refine ⟨m, fun B₁ B₂ => ?_, ?_, fun lam B₁ => ?_⟩
  · rw [← hWD 2 ![B₁, B₂], dataL_two, hm _ _ (fun b => by rw [hWgc]; exact (B₁ b).2)
      (fun b => by rw [hWgc]; exact (B₂ b).2)]
    rfl
  · refine ContinuousLinearMap.ext fun B => ?_
    have h := hWD 1 (fun _ => B)
    rw [W.D1_eq_zero hperf _ fun b => by rw [hWgc]; exact (B b).2] at h
    change fderiv ℂ Et 0 B = 0
    rw [← iteratedFDeriv_one_apply (f := Et) (x := 0) (m := fun _ => B)]
    exact h.symm
  · rw [← hWD 2 ![dlS T lam, B₁], dataL_two, dataL_dlS T lam W hWmn hWpl]
    exact W.ward_ii hperf _ (fun x => by rw [hWgc]; exact (lam x).2) _ fun b => by rw [hWgc]; exact (B₁ b).2

end RetainedSmallField
end CoreLean

end
