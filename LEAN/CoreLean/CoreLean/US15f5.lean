module

public import CoreLean.US15f4

@[expose] public section

/-! # `lem:unit-second-entry`, US15f5: the constants depend on `L` only

`useΘ`, `useXO`, `useĈ`, `useY` at two sequences with the same `L` agree (`c1_congrL`, `cse`, `countN2`), so that `C_I`
and `γ_U` can be chosen on `R₀` before the walk sequence.
* `useΘ_congr`, `useXO_congr`, `useĈ_congr`, `useY_congr`. -/

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators

variable {N : ℕ}

lemma useΘ_congr {W W' : SeqDom} (h : W.L = W'.L) (N RW : ℕ) (δ₀ θΓ Cinv Clf Cπ KC2 Bw δu Kθ BD BL Bt BPP BC BF : ℝ) :
    useΘ W N RW δ₀ θΓ Cinv Clf Cπ KC2 Bw δu Kθ BD BL Bt BPP BC BF =
      useΘ W' N RW δ₀ θΓ Cinv Clf Cπ KC2 Bw δu Kθ BD BL Bt BPP BC BF := by
  simp only [useΘ, useTheta, gptB, cse, CoreLean.SFBounds.c1_congr h, h]

lemma useXO_congr {W W' : SeqDom} (h : W.L = W'.L) (RW : ℕ) (δu Θ B : ℝ) :
    useXO W RW δu Θ B = useXO W' RW δu Θ B := by
  simp only [useXO, CoreLean.SFBounds.c1_congr h, h]

lemma useĈ_congr {W W' : SeqDom} (h : W.L = W'.L) (N RW : ℕ) (θΓ Cinv Clf δu XO XO' BF Cq K BTc BUc : ℝ) :
    useĈ W N RW θΓ Cinv Clf δu XO XO' BF Cq K BTc BUc = useĈ W' N RW θΓ Cinv Clf δu XO XO' BF Cq K BTc BUc := by
  simp only [useĈ, useBI₁, useP, useCj₁, cse, CoreLean.SFBounds.c1_congr h, h]

lemma useY_congr {W W' : SeqDom} (h : W.L = W'.L) (RW : ℕ) (θΓ Cinv Clf δu Θ XO Ĉ θU CinvU : ℝ) :
    useY W RW θΓ Cinv Clf δu Θ XO Ĉ θU CinvU = useY W' RW θΓ Cinv Clf δu Θ XO Ĉ θU CinvU := by
  simp only [useY, CoreLean.SFBounds.c1_congr h, h]

end WalkFamilies
end CoreLean

end
