module

public import CoreLean.RetainedUnitCovariance
public import CoreLean.RAF28
public import CoreLean.RemLinZero
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

@[expose] public section

/-! # `⟨H₁ΛCB̃, 𝐉⟩ = 0`

`def:fluctuation-remainder`, before `eq:fluctuation-weight`: "by `⟨H₁B, J⟩ = 0` for `Q̃B = 0`". From the last statement
of `prop:action-fluctuation` (RAF34), `|⟨H₁Λ(B'(B̃)), 𝐉⟩| ≤ C‖B̃‖²` for `B̃` with values in `𝔤^c` and `‖B̃‖ ≤ a₈`, with
`B'(B̃) = CB̃ − hD̃(CB̃)`, and `‖ΛhD̃(CB̃)‖ ≤ ‖Λ‖2L³C_ul‖CB̃‖²` (`rem_bound`), `‖CB̃‖ ≤ (1 + 2L³C_ul)‖B̃‖`
(`norm_Cmap_le`); so the linear functional `B̃ ↦ ⟨H₁ΛCB̃, 𝐉⟩` is bounded by a constant times `‖B̃‖²` near `0`, and
vanishes (`linear_zero_of_sq`).
* `lin_current_zero`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete ConcretePairing WalkLocal
  RetainedGauge RetainedVariational MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`⟨H₁ΛCB̃, 𝐉⟩ = 0`** for every `B̃` with values in `𝔤^c`, from the second-order bound of `⟨H₁Λ(B'(B̃)), 𝐉⟩`. -/
theorem lin_current_zero (S : SeqDom) {n : ℕ} {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT) (hj : n < S.k) (hrM : 0 < rM)
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {C a₈ : ℝ} (ha₈ : 0 < a₈)
    (ha₈7 : (1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * a₈ ≤ a7 (hS S) rM)
    (hRAF : ∀ B : Form1 N (nn (hS S) S.mT S.k n), (∀ ν z, B ν z ∈ G.lieC) → ‖B‖ ≤ a₈ →
      ‖pairForm1 (aC (oldSeq S n)) (retainedCriticalLiftOne (S := oldSeq S n) hG U (constraintRowL S n (ΩD := Set.univ) (Bprime σ B)))
        (current (aC (oldSeq S n)) hG U)‖ ≤ C * ‖B‖ ^ 2)
    (X : Form1 N (nn (hS S) S.mT S.k n)) (hX : ∀ ν z, X ν z ∈ G.lieC) :
    pairForm1 (aC (oldSeq S n)) (retainedCriticalLiftOne (S := oldSeq S n) hG U (constraintRowL S n (ΩD := Set.univ) (σ.Cmap X)))
      (current (aC (oldSeq S n)) hG U) = 0 := by
  set J := current (aC (oldSeq S n)) hG U
  set L1 := retainedCriticalLiftOne (S := oldSeq S n) hG U
  -- the functional on the rows, continuous in finite dimension
  set f : (BlockFormDirichlet.retainedLayerBonds (oldSeq S n) Set.univ → Mat) →ₗ[ℂ] ℂ :=
    (pairForm1 (aC (oldSeq S n))).flip J ∘ₗ L1 with hf
  set f' := LinearMap.toContinuousLinearMap f with hf'
  set ℓ : Form1 N (nn (hS S) S.mT S.k n) →ₗ[ℂ] ℂ := f ∘ₗ (constraintRowL S n (ΩD := Set.univ)).toLinearMap ∘ₗ CmapL σ with hℓ
  have hℓX : ℓ X = pairForm1 (aC (oldSeq S n)) (L1 (constraintRowL S n (ΩD := Set.univ) (σ.Cmap X))) J := rfl
  rw [← hℓX]
  set K := 2 * Lr (hS S) ^ 3 * Cul (hS S) rM
  have hK : 0 ≤ K := by
    have := Lr_pos (hS S)
    have hC : 0 ≤ Cul (hS S) rM := by unfold Cul; positivity
    positivity
  refine RemainderLocal.linear_zero_of_sq ℓ (fun B => ∀ ν z, B ν z ∈ G.lieC)
    (fun B hB t ν z => (G.lieCSubmodule hG).smul_mem (t : ℂ) (hB ν z)) ha₈
    (C := C + ‖f'‖ * ‖constraintRowL (N := N) S n (ΩD := Set.univ)‖ * K * (1 + K) ^ 2) (fun B hB hBr => ?_) X hX
  -- `ℓB = f(ΛB') + f(ΛhD̃(CB))`
  have hsplit : ℓ B = f (constraintRowL S n (ΩD := Set.univ) (Bprime σ B)) +
      f (constraintRowL S n (ΩD := Set.univ) (σ.hmap (Dset σ (a7 (hS S) rM) (σ.Cmap B)))) := by
    rw [← map_add, ← map_add]
    show f (constraintRowL S n (ΩD := Set.univ) (σ.Cmap B)) = _
    congr 2
    unfold Bprime
    abel
  have hCB : ‖σ.Cmap B‖ ≤ (1 + K) * ‖B‖ := norm_Cmap_le σ hh hm hj hrM B
  have hCBa : ‖σ.Cmap B‖ ≤ a7 (hS S) rM :=
    hCB.trans ((mul_le_mul_of_nonneg_left hBr (by positivity)).trans ha₈7)
  have hrem := rem_bound (ΩD := Set.univ) S σ hh hm hj hrM (σ.Cmap B) hCBa
  have h1 : ‖f (constraintRowL S n (ΩD := Set.univ) (Bprime σ B))‖ ≤ C * ‖B‖ ^ 2 := hRAF B hB hBr
  have h2 : ‖f (constraintRowL S n (ΩD := Set.univ) (σ.hmap (Dset σ (a7 (hS S) rM) (σ.Cmap B))))‖ ≤
      ‖f'‖ * ‖constraintRowL (N := N) S n (ΩD := Set.univ)‖ * K * (1 + K) ^ 2 * ‖B‖ ^ 2 := by
    calc ‖f (constraintRowL S n (ΩD := Set.univ) (σ.hmap (Dset σ (a7 (hS S) rM) (σ.Cmap B))))‖
        = ‖f' (constraintRowL S n (ΩD := Set.univ) (σ.hmap (Dset σ (a7 (hS S) rM) (σ.Cmap B))))‖ := rfl
      _ ≤ ‖f'‖ * ‖constraintRowL S n (ΩD := Set.univ) (σ.hmap (Dset σ (a7 (hS S) rM) (σ.Cmap B)))‖ := f'.le_opNorm _
      _ ≤ ‖f'‖ * (‖constraintRowL (N := N) S n (ΩD := Set.univ)‖ * K * ‖σ.Cmap B‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hrem (norm_nonneg _)
      _ ≤ ‖f'‖ * (‖constraintRowL (N := N) S n (ΩD := Set.univ)‖ * K * ((1 + K) * ‖B‖) ^ 2) := by
          gcongr
      _ = ‖f'‖ * ‖constraintRowL (N := N) S n (ΩD := Set.univ)‖ * K * (1 + K) ^ 2 * ‖B‖ ^ 2 := by ring
  rw [hsplit]
  calc ‖f (constraintRowL S n (ΩD := Set.univ) (Bprime σ B)) + f (constraintRowL S n (ΩD := Set.univ) (σ.hmap (Dset σ (a7 (hS S) rM) (σ.Cmap B))))‖
      ≤ ‖f (constraintRowL S n (ΩD := Set.univ) (Bprime σ B))‖ +
          ‖f (constraintRowL S n (ΩD := Set.univ) (σ.hmap (Dset σ (a7 (hS S) rM) (σ.Cmap B))))‖ := norm_add_le _ _
    _ ≤ C * ‖B‖ ^ 2 + ‖f'‖ * ‖constraintRowL (N := N) S n (ΩD := Set.univ)‖ * K * (1 + K) ^ 2 * ‖B‖ ^ 2 := add_le_add h1 h2
    _ = _ := by ring

end RetainedUnit
end CoreLean
