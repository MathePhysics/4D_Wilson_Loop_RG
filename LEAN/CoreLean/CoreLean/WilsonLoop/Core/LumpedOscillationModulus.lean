module

public import CoreLean.WilsonLoop.Core.ComparisonModulus
public import CoreLean.WilsonLoop.Core.DomSeqNearScales
public import CoreLean.WilsonLoop.Core.LayerGain
public import CoreLean.WilsonLoop.Core.ThirdInsideRows

/-!
# The Hölder modulus of the comparison field

Core (`BALABAN_CORE.tex`), `lem:lumped-oscillation`, part (4), `prop:third-inside` and `prop:interior-schauder`.
The comparison bound on the larger neighbourhood gives a modulus on the
smaller one, with the decay of its central layer.
-/

@[expose] public section

open Finset Filter
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices SeqDom RetainedVariational Transports WalkLocal Label

namespace LumpedOscillation

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {e R : ℕ} {he : e ≤ C.mT} [NeZero R]
  {D : DomainSeq C.toScales e he R}

omit [NeZero R] in
/-- The cube used for the interior estimate stays in the comparison region. -/
theorem mem_thirdInsideSites_of_dinf_le (hL : 28 ≤ C.L) (hD : ℓ.HasOldLayers P X D)
    {x y : Site C.size} (hx : x ∈ ℓ.thirdInsideSites P X 4)
    (hy : dinf y x ≤ 4 * C.L ^ D.toDomSeq.sc x) :
    y ∈ ℓ.thirdInsideSites P X 8 := by
  obtain ⟨h₁,h₂⟩ := mem_filter.1 hx
  have hj := D.sc_le_of_notMem (hD.notMem x h₁)
  have hpow : 32 * C.L ^ D.toDomSeq.sc x ≤
      C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) := by
    have hM : 2 ≤ C.M * C.R (P.oldOrder n + 1) :=
      (show 2 ≤ C.M by have := C.L_le_M; omega).trans
        (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))
    rw [pow_succ', ← mul_assoc]
    exact Nat.mul_le_mul (le_trans (by decide : 32 ≤ 2 * 28) (Nat.mul_le_mul hM hL))
      (Nat.pow_le_pow_right C.L_pos hj)
  have hp := C.one_le_M_mul_R_mul_pow (P.oldOrder n + 1)
  rw [dinf_comm] at hy
  refine mem_filter.2 ⟨by_contra fun h ↦ ?_, fun z hz ↦ ?_⟩
  · have := h₂ y h
    omega
  · have := h₂ z hz
    have := dinf_triangle x y z
    omega

omit [NeZero R] in
/-- The loss of at most one layer in the decay and of one scale in
`comparisonFieldSize` is bounded by `L¹⁹`. -/
theorem comparisonFieldSize_layer_le {N : ℕ} {G : GaugeGroup N} {U : GField G C.size}
    {H : Form1 N C.size} {x y : Site C.size} {b : ℝ} {h : ℕ}
    (hRM : 4 * C.L ≤ R * C.L ^ e) (hb : 0 ≤ b)
    (hy : dinf y x ≤ 4 * C.L ^ D.toDomSeq.sc x)
    (hH : comparisonFieldSize U H (C.spacing (D.toDomSeq.sc y)) y ≤
      b * oldLayerDecay C.L h (D.toDomSeq.sc y)) :
    comparisonFieldSize U H (C.spacing (D.toDomSeq.sc x)) y ≤
      (C.L : ℝ) ^ 19 * b * oldLayerDecay C.L h (D.toDomSeq.sc x) := by
  have h₁ : (1 : ℝ) ≤ C.L := Nat.one_le_cast.2 C.L_pos
  have h₀ := one_pos.trans_le h₁
  have hxy : D.toDomSeq.sc y ≤ D.toDomSeq.sc x + 1 := by
    apply D.toDomSeq.sc_le_succ_of_dinf_le (Nat.cast_nonneg _)
    rw [dinf_comm]
    change (dinf y x : ℝ) ≤ ((R * C.L ^ e : ℕ) : ℝ) * (C.L : ℝ) ^ D.toDomSeq.sc x
    exact_mod_cast hy.trans (Nat.mul_le_mul_right _
      ((Nat.le_mul_of_pos_right 4 C.L_pos).trans hRM))
  have hyx : D.toDomSeq.sc x ≤ D.toDomSeq.sc y + 1 := by
    by_cases hz : D.toDomSeq.sc x = 0
    · omega
    apply D.toDomSeq.sc_le_succ_of_dinf_le_mul_pow_pred
    have hpow : C.L ^ D.toDomSeq.sc x = C.L * C.L ^ (D.toDomSeq.sc x - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    change (dinf y x : ℝ) ≤ ((R * C.L ^ e : ℕ) : ℝ) * (C.L : ℝ) ^ (D.toDomSeq.sc x - 1)
    rw [hpow, ← mul_assoc] at hy
    exact_mod_cast hy.trans (Nat.mul_le_mul_right _ hRM)
  have hdec : oldLayerDecay C.L h (D.toDomSeq.sc y) ≤
      (C.L : ℝ) ^ 16 * oldLayerDecay C.L h (D.toDomSeq.sc x) := by
    rw [oldLayerDecay, oldLayerDecay, ← div_eq_mul_inv, ← one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    exact pow_le_pow_right₀ h₁ (by omega)
  have hs := (comparisonFieldSize_mono U H (C.spacing_pos _).le
    (C.spacing_monotone hyx) y)
  rw [Scales.spacing_succ] at hs
  refine (hs.trans (comparisonFieldSize_mul_le U H (C.spacing_pos _).le h₁ y)).trans ?_
  refine (mul_le_mul_of_nonneg_left (hH.trans
    (mul_le_mul_of_nonneg_left hdec hb)) (by positivity : 0 ≤ (C.L : ℝ) ^ 3)).trans_eq ?_
  ring

/-- The Hölder estimate for the first differences on `W_h^{∼2}` and the
surrounding sites with a quarter of the collar to spare. -/
theorem gradIncrement_thirdInside {N : ℕ} [NeZero N] {G : GaugeGroup N}
    {U : GField G C.size} {H : Form1 N C.size} {x : Site C.size} {j : ℕ}
    (hL : 28 ≤ C.L) (hD : ℓ.HasOldLayers P X D) (hRM : 4 * C.L ≤ R * C.L ^ e)
    (hx : x ∈ ℓ.thirdInsideSites P X 4) (hj : D.toDomSeq.sc x = j)
    (hU : HasSmallGauge G (C.spacing 0) U.toConfig x (C.L ^ j)) (hroom : 16 * C.L ^ j ≤ C.size)
    {β b : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (hb : 0 ≤ b)
    (hH : ∀ y ∈ ℓ.thirdInsideSites P X 8, comparisonFieldSize U H (C.spacing (D.toDomSeq.sc y)) y ≤
      b * oldLayerDecay C.L (P.oldOrder n) (D.toDomSeq.sc y))
    {z : Site C.size} {γ : List (Bond C.size)} (hd : d1 x z ≤ C.L ^ j) (hγ : IsShortest x z γ) :
    C.spacing j ^ 2 * gradIncrement U.toConfig H x z γ ≤
      InteriorSchauder.CI β * ((C.L : ℝ) ^ 19 * b * oldLayerDecay C.L (P.oldOrder n) j) *
        ((d1 x z : ℝ) / C.L ^ j) ^ β := by
  subst j
  exact hU.sq_mul_gradIncrement_le D hroom hβ hβ₁
    (fun y hy ↦ comparisonFieldSize_layer_le hRM hb hy
      (hH y (mem_thirdInsideSites_of_dinf_le hL hD hx hy))) hd hγ

end LumpedOscillation

end CoreLean.WilsonLoop

end
