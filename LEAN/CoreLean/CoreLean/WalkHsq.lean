/-
The per-block bound of `G'^2 - G'^2_□` in the form used by `RC_mid` (BALABAN_CORE.tex, the proof of the statements of
`thm:walks` on the block inverse: "`lem:domain-difference`(iii) applied to the transported constants on the blocks of
these points"): `domain_diff_iii_sq` bounds `(G'^2 - G'^2_□)g` at `y`, for `g` in the block of `y'`, by
`Pa_{j(y)}⁴e^{-κ₁d(y, y')} + Qa_{j(y)}²L^{2(j+1)}e^{-κ₂d(y, y')}` times the bound of `g`; since `y'` lies in the support
of `h_□`, `j ≤ j(y') + 1` (`sc_ge_of_near`) and `a_{j(y')} ≤ La_{j(y)}e^{εd(y, y')}` (`lem:distance`(ii)), so that
`L^{2(j+1)} ≤ L⁶a_{j(y)}²e^{2εd(y, y')}` and the bound is `(P + L⁶Q)a_{j(y)}⁴e^{-(min{κ₁, κ₂} - 2ε)d(y, y')}`.

* `pow_cube_le`, `hsq_of_two`.
-/
module

public import CoreLean.WalkRCMid
public import CoreLean.WalkUnitsL2W

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse BlockCalc

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

include hq in
/-- **`L^{2(j+1)} ≤ L⁶a_{j(y)}²e^{2εd(y, y')}`** for `y'` in the support of `h_□`. -/
lemma pow_cube_le {y y' : Bp S} (hy' : hW S hM hR q y'.1 ≠ 0) :
    (S.L : ℝ) ^ (2 * ((q.1 : ℕ) + 1)) ≤
      (S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) *
        Real.exp (2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) * dB S y y') := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL0 : (0 : ℝ) < S.L := by linarith
  have hd := dist_lt_of_hW_ne hM hR (q := q) hy'
  have hs := sM_pos (S := S) q.1
  have hsc := sc_ge_of_near hM hR hq (x := y'.1) (by linarith)
  -- `L^{j+1} ≤ L²a_{j(y')}`
  have h1 : (S.L : ℝ) ^ ((q.1 : ℕ) + 1) ≤ (S.L : ℝ) ^ 2 * aB S y' := by
    unfold aB
    rw [← pow_add]
    exact pow_le_pow_right₀ hL (by omega)
  have h2 := aB_up S y y'
  have hε0 : 0 ≤ Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) := div_nonneg (Real.log_nonneg hL) (by positivity)
  have hap := aB_pos S y'
  have h3 : (S.L : ℝ) ^ ((q.1 : ℕ) + 1) ≤ (S.L : ℝ) ^ 3 * aB S y *
      Real.exp (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * dB S y y') := by
    calc (S.L : ℝ) ^ ((q.1 : ℕ) + 1) ≤ (S.L : ℝ) ^ 2 * aB S y' := h1
      _ ≤ (S.L : ℝ) ^ 2 * (S.L * aB S y * Real.exp (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * dB S y y')) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have h0 : 0 ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := by positivity
  calc (S.L : ℝ) ^ (2 * ((q.1 : ℕ) + 1)) = ((S.L : ℝ) ^ ((q.1 : ℕ) + 1)) ^ 2 := by rw [← pow_mul, mul_comm]
    _ ≤ ((S.L : ℝ) ^ 3 * aB S y * Real.exp (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * dB S y y')) ^ 2 :=
        pow_le_pow_left₀ h0 h3 2
    _ = _ := by
        unfold aB
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← Real.exp_nat_mul]
        congr 1
        · ring
        · congr 1; push_cast; ring

include hq in
/-- **The hypothesis `hsq` of `RC_mid` from a two-term bound** of `G'^2 - G'^2_□` on the blocks of the support of
`h_□`. -/
theorem hsq_of_two (U : Config N (SequenceAverages.N0 S)) {P Q κ₁ κ₂ : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h : ∀ (g : Site (SequenceAverages.N0 S) → Mat) (y' : Bp S), hW S hM hR q y'.1 ≠ 0 → ∀ {gs : ℝ}, 0 ≤ gs →
      (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y'.1) y'.1 → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
      ∀ (y : Bp S) {x : Site (SequenceAverages.N0 S)}, x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1 →
        ‖DqL hM hR hq hme heM U g x‖ ≤
          P * (S.L : ℝ) ^ (4 * (S.toDomSeq).sc y.1) * Real.exp (-(κ₁ * dB S y y')) * gs +
            Q * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) * (S.L : ℝ) ^ (2 * ((q.1 : ℕ) + 1)) *
              Real.exp (-(κ₂ * dB S y y')) * gs) :
    ∀ (g : Site (SequenceAverages.N0 S) → Mat) (y' : Bp S), hW S hM hR q y'.1 ≠ 0 → ∀ {gs : ℝ}, 0 ≤ gs →
      (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y'.1) y'.1 → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
      ∀ (y : Bp S) {x : Site (SequenceAverages.N0 S)}, x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1 →
        ‖DqL hM hR hq hme heM U g x‖ ≤
          (P + (S.L : ℝ) ^ 6 * Q) * (S.L : ℝ) ^ (4 * (S.toDomSeq).sc y.1) *
            Real.exp (-((min κ₁ κ₂ - 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) * dB S y y')) * gs := by
  intro g y' hy' gs hgs hsupp hb y x hx
  set ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) with hεd
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hε0 : 0 ≤ ε := div_nonneg (Real.log_nonneg hL) (by positivity)
  have hd : 0 ≤ dB S y y' := ENNReal.toReal_nonneg
  have hpc := pow_cube_le hM hR hq (y := y) hy'
  rw [← hεd] at hpc
  set A := (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) with hA
  have hA0 : 0 ≤ A := by positivity
  have h4 : (S.L : ℝ) ^ (4 * (S.toDomSeq).sc y.1) = A * A := by rw [hA, ← pow_add]; congr 1; ring
  have e1 : Real.exp (-(κ₁ * dB S y y')) ≤ Real.exp (-((min κ₁ κ₂ - 2 * ε) * dB S y y')) :=
    Real.exp_le_exp.2 (by nlinarith [min_le_left κ₁ κ₂])
  have e2 : Real.exp (2 * ε * dB S y y') * Real.exp (-(κ₂ * dB S y y')) =
      Real.exp (-((κ₂ - 2 * ε) * dB S y y')) := by rw [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (-((κ₂ - 2 * ε) * dB S y y')) ≤ Real.exp (-((min κ₁ κ₂ - 2 * ε) * dB S y y')) :=
    Real.exp_le_exp.2 (by nlinarith [min_le_right κ₁ κ₂])
  refine (h g y' hy' hgs hsupp hb y hx).trans ?_
  rw [h4]
  have hE := Real.exp_pos (-((min κ₁ κ₂ - 2 * ε) * dB S y y'))
  have t2 : Q * A * (S.L : ℝ) ^ (2 * ((q.1 : ℕ) + 1)) * Real.exp (-(κ₂ * dB S y y')) * gs ≤
      (S.L : ℝ) ^ 6 * Q * (A * A) * Real.exp (-((min κ₁ κ₂ - 2 * ε) * dB S y y')) * gs := by
    calc Q * A * (S.L : ℝ) ^ (2 * ((q.1 : ℕ) + 1)) * Real.exp (-(κ₂ * dB S y y')) * gs
        ≤ Q * A * ((S.L : ℝ) ^ 6 * A * Real.exp (2 * ε * dB S y y')) * Real.exp (-(κ₂ * dB S y y')) * gs := by
          gcongr
      _ = (S.L : ℝ) ^ 6 * Q * (A * A) *
            (Real.exp (2 * ε * dB S y y') * Real.exp (-(κ₂ * dB S y y'))) * gs := by ring
      _ ≤ _ := by rw [e2]; gcongr
  have t1 : P * (A * A) * Real.exp (-(κ₁ * dB S y y')) * gs ≤
      P * (A * A) * Real.exp (-((min κ₁ κ₂ - 2 * ε) * dB S y y')) * gs := by gcongr
  nlinarith [t1, t2]

end WalkLocal
end CoreLean

end
