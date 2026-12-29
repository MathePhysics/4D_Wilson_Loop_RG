module

public import CoreLean.WilsonLoop.Core.OldTestsHolds
public import CoreLean.WilsonLoop.Core.NewDataConstant
public import CoreLean.OldTestsArith

/-!
# Bounds of the constant of the new data (Core, `lem:old-tests`)
-/


@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace HistoryTests

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} (H : HistoryTests C G)

variable (hκ : 0 < 1 + H.κs)
include hκ

omit hκ in
/-- **`ε̂ ≤ ε'` for `ε̂ ≥ 0`**, for `κ_s ≥ 0`: the factor `2L²(1 + κ_s)` is at least one. -/
theorem self_le_newDataConstant (hκs : 0 ≤ H.κs) {ε : ℝ} (hε : 0 ≤ ε) :
    ε ≤ H.newDataConstant ε := by
  have hL : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  exact le_mul_of_one_le_left hε (by nlinarith)

omit hκ

/-! ### `ε'` under the hypotheses of `lem:old-tests` -/

variable {H} {O : OldTestsConstants} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)} {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k}
  {R₂ : ℕ} {W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂} {ε : ℝ}

/-- **`ε' ≤ 3 L² c₈`** (Core, the proof of `prop:boundary-change`(i)): the constant
`ε' = 2 L² (1 + κ_s) ε̂` of the regularity is at most `3 L² c₈`, by `κ_s ≤ ¼` and `ε̂ ≤ c₈`. -/
theorem OldTestsParams.newDataConstant_le (hnum : H.OldTestsNumbers O n)
    (h : H.OldTestsParams O ℓ σ hLR W ε) : H.newDataConstant ε ≤ 3 * C.L ^ 2 * O.c₈ := by
  have hκ := hnum.κs_le
  have : (0 : ℝ) ≤ C.L ^ 2 * O.c₈ := by have := O.c₈_pos; positivity
  calc H.newDataConstant ε ≤ H.newDataConstant O.c₈ :=
        H.newDataConstant_mono (by linarith [hnum.κs_pos]) h.le_c₈
    _ ≤ 3 * C.L ^ 2 * O.c₈ := by rw [newDataConstant]; nlinarith

/-- **`2 (1 + κ_s) ε_{n+1} ≤ ε'`** (Core, the proof of `lem:old-tests`(ii), "The data";
upstream's `OldTestsArith.new_data`): `ε_{n+1} ≤ 2 ε_n ≤ L² ε_n` and `ε_n ≤ ε̂`. -/
theorem OldTestsParams.two_mul_ε_succ_le_newDataConstant {O' : OldTestsConstants}
    (hnum : H.OldTestsNumbers O' n) (h : H.OldTestsParams O ℓ σ hLR W ε) :
    2 * ((1 + H.κs) * (H.ε (n + 1)).toReal) ≤ H.newDataConstant ε := by
  have hε₀ := h.pos hnum
  have hεn : (H.ε n).toReal ≤ ε := ENNReal.toReal_le_of_le_ofReal hε₀.le h.ε_le
  have hsucc : (H.ε (n + 1)).toReal ≤ 2 * (H.ε n).toReal := by
    rw [← ENNReal.toReal_ofNat, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hnum.ε_ne_top)
      hnum.ε_succ_le
  have hL : (3 : ℝ) ≤ C.L := by exact_mod_cast C.three_le_L
  have hκ := hnum.κs_pos.le
  have h1 := OldTestsArith.new_data hκ hL hsucc ENNReal.toReal_nonneg
  have h2 : 2 * (C.L : ℝ) ^ 2 * (1 + H.κs) * (H.ε n).toReal ≤
      2 * (C.L : ℝ) ^ 2 * (1 + H.κs) * ε :=
    mul_le_mul_of_nonneg_left hεn (by positivity)
  rw [HistoryTests.newDataConstant]
  linarith

end HistoryTests

namespace MinimiserConstants

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {O : OldTestsConstants} {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {ℓ : Label C n}
  {hk : n < C.k} {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)} {eM₁ : ℕ}
  {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ} {W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂} {ε : ℝ}

/-- **`4 B₃ ε' ≤ a^v_1` at the choice of `c₈`** (Core, the proofs of `lem:old-tests`(ii), (iii)
and `prop:boundary-change`(i)): for the tests of a cube system with the scale factor `L`, under the
hypotheses of (ii) and (iii) on the numbers and the parameters, the constant
`ε' = 2 L² (1 + κ_s) ε̂` of the regularity has `4 B₃ ε' ≤ 10 B₃ L² c₈ ≤ a^v_1`. -/
theorem IsC₈Choice.four_mul_B₃_mul_newDataConstant_le (h : K.IsC₈Choice hr hG eMc O)
    (hL : C.L = L) (hnum : H.OldTestsNumbers O n) (hP : H.OldTestsParams O ℓ σ hLR W ε) :
    4 * K.B₃ * H.newDataConstant ε ≤ K.a₁v := by
  refine le_trans ?_ h.ten_mul_B₃_mul_le
  have hB : 0 ≤ K.B₃ := zero_le_one.trans K.one_le_B₃
  have hκ := hnum.κs_le
  have h3 : H.newDataConstant ε ≤ H.newDataConstant O.c₈ :=
    H.newDataConstant_mono (by linarith [hnum.κs_pos]) hP.le_c₈
  have : (0 : ℝ) ≤ K.B₃ * C.L ^ 2 * O.c₈ := by have := O.c₈_pos; positivity
  unfold HistoryTests.newDataConstant at h3 ⊢
  subst hL
  nlinarith [mul_le_mul_of_nonneg_left h3 hB, mul_le_mul_of_nonneg_left hκ this]

end MinimiserConstants

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem} {H : HistoryTests C G}
  {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {O : OldTestsConstants} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
  {hLR : 27 < 8 * C.L * C.R (n + 1)} {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ}
  {W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂} {ε : ℝ}

/-- **`ε' ≤ a^v_1` at the choice of `c₈`** (Core, the proof of `lem:old-tests`(ii)): `ε' ≤ 3 L² c₈`
and `10 B₃ L² c₈ ≤ a^v_1` with `B₃ ≥ 1`. -/
theorem IsC₈Choice.newDataConstant_le_a₁v (h : K.IsC₈Choice hr hG eMc O) (hL : C.L = L)
    (hnum : H.OldTestsNumbers O n) (hP : H.OldTestsParams O ℓ σ hLR W ε) :
    H.newDataConstant ε ≤ K.a₁v := by
  subst hL
  have h1 := h.ten_mul_B₃_mul_le
  have h2 : (0 : ℝ) ≤ C.L ^ 2 * O.c₈ := by have := O.c₈_pos; positivity
  have h3 := mul_le_mul_of_nonneg_right K.one_le_B₃ h2
  linarith only [hP.newDataConstant_le hnum, h1, h2, h3]

end MinimiserConstants

end WilsonLoop

end CoreLean
