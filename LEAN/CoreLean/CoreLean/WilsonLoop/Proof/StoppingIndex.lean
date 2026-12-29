module

public import Mathlib.Analysis.SpecificLimits.Normed
public import CoreLean.WilsonLoop.Proof.InverseSquare

/-!
# The stopping index

The loops of an ensemble at level `q` are drawn on the lattice `𝕋_q`, and the RG construction
of [WL] is stopped on the lattice of spacing `u L^{-j_q}`, where the stopping index `j_q ≥ q`
does not depend on the cutoff `K` ([WL] Section 3.6, "The Stopping Index").  This file defines
the cube sizes `R^{[n]}` of the scale `n` steps below the unit scale and the stopping index, and
proves the first part of [WL] `lem:stopping-index`.

A parameter of the scale `j` of a tube depends on `K` and `j` only through `n = K - j`
([WL], after `def:tube-parameters`), and the definitions are written in terms of `n`.

## Main definitions

* `CoreLean.WilsonLoop.StoppingData`: the numbers `M = L^m`, `r`, `b'`, `C_W` on which the
  stopping index depends, besides `L` and `ḡ`.
* `CoreLean.WilsonLoop.StoppingData.upper`: `u = ḡ⁻² + b' n + C_W`, the inverse square of the
  reference coupling `ĝ` of the scale `n` steps below the unit scale ([WL] `eq:tube-couplings`).
* `CoreLean.WilsonLoop.StoppingData.cubeExp`, `CoreLean.WilsonLoop.StoppingData.cubeSize`:
  the cube size `R^{[n]} = L ^ cubeExp`, the smallest power of `L` which is at least
  `(log (ḡ⁻² + b' n + C_W))^r` ([WL] `def:tube-parameters`(i), `eq:cube-size-below-unit`).
* `CoreLean.WilsonLoop.StoppingData.qbar`: `q̄(j) = 3 + m + log_L R^{[j+1]}`
  ([WL] `eq:stopping-function`).
* `CoreLean.WilsonLoop.StoppingData.stoppingIndex`: the least `j` with `j ≥ q + q̄(j)`
  ([WL] `def:stopping-index`).

## Main results

* `CoreLean.WilsonLoop.StoppingData.exists_add_qbar_le`: the stopping index exists.
* `CoreLean.WilsonLoop.StoppingData.stoppingIndex_eq`: `j_q = q + q̄(j_q)`
  ([WL] `eq:stopping-identity-index`).
* `CoreLean.WilsonLoop.StoppingData.pow_stoppingIndex_sub`: `L^{j_q - q} = L³ M R^{[j_q+1]}`.
* `CoreLean.WilsonLoop.StoppingData.level_le_stoppingIndex`: `q ≤ j_q`.
* `CoreLean.WilsonLoop.StoppingData.cubeExp_mono`,
  `CoreLean.WilsonLoop.StoppingData.cubeExp_succ_le`: `R^{[n]} ≤ R^{[n+1]} ≤ L R^{[n]}`
  ([WL] `lem:tube-cubes`(ii)).
* `CoreLean.WilsonLoop.StoppingData.step_of_le`: the fourth condition of
  [WL] `eq:gamma-conditions` at `γ` gives the condition at every `ḡ ≤ γ` and `b' ≤ b^*`.
* `CoreLean.WilsonLoop.StoppingData.cube_mul_cubeSize_stoppingIndex_le`,
  `CoreLean.WilsonLoop.StoppingData.sq_mul_cubeSize_stoppingIndex_add_le`: the last chain of
  [WL] `eq:lengths-at-step`, `a_k ≥ L³ M R_{K'} L^{K'-k}` and `a_k ≥ L² M R_k`.

## Implementation notes

The definitions are total: for a coupling `ḡ` for which the set in a definition is empty the
infimum of the natural numbers gives `0`.  The results assume `0 < ḡ ≤ 1`, which makes
`log (ḡ⁻² + b' n + C_W)` nonnegative; in [WL] this logarithm is larger than one, by the
conditions `eq:gamma-conditions` on the bound `γ ≥ ḡ`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Filter

/-- The numbers on which the stopping index of a level depends, apart from the coupling `ḡ` and
the blocking factor `L` ([WL] `lem:stopping-index`): the exponent `m` of the block size
`M = L^m`, the exponent `r` of the cube sizes, and the constants `b'` and `C_W` of the window of
the couplings. -/
structure StoppingData (L : ℕ) where
  /-- The exponent of the block size `M = L^m`. -/
  m : ℕ
  /-- The exponent `r` of the cube sizes ([WL] Appendix A: `r = 2`). -/
  r : ℕ
  /-- The constant `b'` of the upper bound of the window. -/
  b' : ℝ
  /-- The constant `C_W` of the window. -/
  CW : ℝ
  /-- `L ≥ 2`. -/
  two_le_L : 2 ≤ L
  /-- `b' ≥ 0`. -/
  b'_nonneg : 0 ≤ b'
  /-- `C_W ≥ 0`. -/
  CW_nonneg : 0 ≤ CW

namespace StoppingData

variable {L : ℕ} (D : StoppingData L) (gbar : ℝ)

/-- `u = ḡ⁻² + b' n + C_W`: the upper end of the window of the inverse squares of the couplings
`n` steps below the unit scale, and the inverse square of the reference coupling `ĝ` of that
scale ([WL] `eq:tube-couplings` with `n = K - k`). -/
def upper (n : ℕ) : ℝ := gbar ^ (-2 : ℤ) + D.b' * n + D.CW

/-- The exponent of the cube size: the least `e` with `(log u)^r ≤ L^e`. -/
def cubeExp (n : ℕ) : ℕ := sInf {e : ℕ | Real.log (D.upper gbar n) ^ D.r ≤ (L : ℝ) ^ e}

/-- The cube size `R^{[n]}`, the smallest power of `L` which is at least
`(log (ḡ⁻² + b' n + C_W))^r` ([WL] `eq:cube-size-below-unit`). -/
def cubeSize (n : ℕ) : ℕ := L ^ D.cubeExp gbar n

/-- `q̄(j) = 3 + m + log_L R^{[j+1]}` ([WL] `eq:stopping-function`). -/
def qbar (j : ℕ) : ℕ := 3 + D.m + D.cubeExp gbar (j + 1)

/-- The stopping index `j_q` of the level `q`: the least `j` with `j ≥ q + q̄(j)`
([WL] `def:stopping-index`). -/
def stoppingIndex (q : ℕ) : ℕ := sInf {j : ℕ | q + D.qbar gbar j ≤ j}

variable {D gbar}

omit D in
theorem one_lt_L (D : StoppingData L) : (1 : ℝ) < L := by exact_mod_cast D.two_le_L

theorem upper_mono {n n' : ℕ} (h : n ≤ n') : D.upper gbar n ≤ D.upper gbar n' := by
  unfold upper
  have : (n : ℝ) ≤ n' := by exact_mod_cast h
  have := mul_le_mul_of_nonneg_left this D.b'_nonneg
  linarith

/-- Some power of `L` is at least `(log u)^r`. -/
theorem exists_log_pow_le (n : ℕ) :
    ∃ e : ℕ, Real.log (D.upper gbar n) ^ D.r ≤ (L : ℝ) ^ e :=
  (pow_unbounded_of_one_lt _ D.one_lt_L).imp fun _ h ↦ h.le

/-- `(log u)^r ≤ R^{[n]}` ([WL] `def:tube-parameters`(i)). -/
theorem log_pow_le_cubeSize (n : ℕ) :
    Real.log (D.upper gbar n) ^ D.r ≤ (D.cubeSize gbar n : ℝ) := by
  have h : D.cubeExp gbar n ∈ {e : ℕ | Real.log (D.upper gbar n) ^ D.r ≤ (L : ℝ) ^ e} :=
    Nat.sInf_mem (exists_log_pow_le n)
  simpa [cubeSize] using h

/-- `R^{[n]}` is the smallest power of `L` which is at least `(log u)^r`. -/
theorem cubeExp_le {n e : ℕ} (h : Real.log (D.upper gbar n) ^ D.r ≤ (L : ℝ) ^ e) :
    D.cubeExp gbar n ≤ e :=
  Nat.sInf_le h

/-- `R^{[n]} < L (log u)^r` if `(log u)^r ≥ 1` ([WL] `lem:tube-cubes`(i)). -/
theorem cubeSize_lt (n : ℕ) (h : 1 ≤ Real.log (D.upper gbar n) ^ D.r) :
    (D.cubeSize gbar n : ℝ) < L * Real.log (D.upper gbar n) ^ D.r := by
  have hL : (0 : ℝ) < L := by linarith [D.one_lt_L]
  unfold cubeSize
  rcases Nat.eq_zero_or_pos (D.cubeExp gbar n) with h0 | hpos
  · rw [h0]
    have := D.one_lt_L
    push_cast
    nlinarith
  · have hnot : D.cubeExp gbar n - 1 ∉
        {e : ℕ | Real.log (D.upper gbar n) ^ D.r ≤ (L : ℝ) ^ e} :=
      Nat.notMem_of_lt_sInf (Nat.sub_lt hpos one_pos)
    rw [Set.mem_ofPred_eq, not_le] at hnot
    have hexp : D.cubeExp gbar n = (D.cubeExp gbar n - 1) + 1 := by omega
    rw [hexp]
    push_cast
    rw [pow_succ']
    exact mul_lt_mul_of_pos_left hnot hL

section LeOne

variable (hg : 0 < gbar) (hg1 : gbar ≤ 1)
include hg hg1

theorem one_le_upper (n : ℕ) : 1 ≤ D.upper gbar n := by
  have h1 := one_le_zpow_of_nonpos₀ (n := -2) hg hg1 (by norm_num)
  have h2 : 0 ≤ D.b' * n := mul_nonneg D.b'_nonneg n.cast_nonneg
  have h3 := D.CW_nonneg
  unfold upper
  linarith

theorem log_upper_nonneg (n : ℕ) :
    0 ≤ Real.log (D.upper gbar n) :=
  Real.log_nonneg (one_le_upper hg hg1 n)

/-- The cube sizes do not decrease with the number of steps below the unit scale
([WL] `lem:tube-cubes`(ii): `R_n ≤ R_m` for `m < n`). -/
theorem cubeExp_mono {n n' : ℕ} (h : n ≤ n') :
    D.cubeExp gbar n ≤ D.cubeExp gbar n' := by
  refine cubeExp_le (le_trans ?_ (by simpa [cubeSize] using log_pow_le_cubeSize (D := D) n'))
  exact pow_le_pow_left₀ (log_upper_nonneg hg hg1 n)
    (Real.log_le_log (by linarith [one_le_upper (D := D) hg hg1 n]) (upper_mono h)) _

theorem qbar_mono {j j' : ℕ} (h : j ≤ j') :
    D.qbar gbar j ≤ D.qbar gbar j' := by
  unfold qbar
  have := cubeExp_mono (D := D) hg hg1 (Nat.add_le_add_right h 1)
  omega

/-- The stopping index exists ([WL] `lem:stopping-index`): `j - q - q̄(j) → ∞`, because
`R^{[j+1]}` grows at most like a power of `log j`.  Here the bound `log u ≤ u` suffices. -/
theorem exists_add_qbar_le (q : ℕ) :
    ∃ j : ℕ, q + D.qbar gbar j ≤ j := by
  set c : ℕ := q + (3 + D.m) with hc
  set A : ℝ := gbar ^ (-2 : ℤ) + D.CW + 2 * D.b' with hA
  have hApos : 0 < A := by
    have := one_le_zpow_of_nonpos₀ (n := -2) hg hg1 (by norm_num)
    have := D.CW_nonneg
    have := D.b'_nonneg
    positivity
  have hε : (0 : ℝ) < 1 / (A ^ D.r * 2 ^ c) := by positivity
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt D.r (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 _ hε)
  set j : ℕ := max j₀ (max c 1) with hj
  have hjc : c ≤ j := le_trans (le_max_left _ _) (le_max_right _ _)
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast le_trans (le_max_right c 1) (le_max_right _ _)
  have hsmall := hj₀ j (le_max_left _ _)
  refine ⟨j, ?_⟩
  suffices h : D.cubeExp gbar (j + 1) ≤ j - c by unfold qbar; omega
  refine cubeExp_le ?_
  have hu1 := one_le_upper (D := D) hg hg1 (j + 1)
  have hulin : D.upper gbar (j + 1) ≤ A * j := by
    unfold upper
    have h1 := one_le_zpow_of_nonpos₀ (n := -2) hg hg1 (by norm_num)
    have h2 := D.CW_nonneg
    have h3 := D.b'_nonneg
    push_cast
    nlinarith
  have hlog : Real.log (D.upper gbar (j + 1)) ≤ A * j :=
    (Real.log_le_self (by linarith)).trans hulin
  have h2pow : (0 : ℝ) < 2 ^ j := by positivity
  have hfrac : (j : ℝ) ^ D.r < 1 / (A ^ D.r * 2 ^ c) * 2 ^ j := (div_lt_iff₀ h2pow).1 hsmall
  calc Real.log (D.upper gbar (j + 1)) ^ D.r
      ≤ (A * j) ^ D.r := pow_le_pow_left₀ (log_upper_nonneg hg hg1 _) hlog _
    _ = A ^ D.r * (j : ℝ) ^ D.r := mul_pow _ _ _
    _ ≤ A ^ D.r * (1 / (A ^ D.r * 2 ^ c) * 2 ^ j) :=
        mul_le_mul_of_nonneg_left hfrac.le (by positivity)
    _ = 2 ^ (j - c) := by
        rw [pow_sub₀ _ two_ne_zero hjc]
        field_simp
    _ ≤ (L : ℝ) ^ (j - c) :=
        pow_le_pow_left₀ zero_le_two (by exact_mod_cast D.two_le_L) _

/-- `j_q ≥ q + q̄(j_q)`. -/
theorem add_qbar_stoppingIndex_le (q : ℕ) :
    q + D.qbar gbar (D.stoppingIndex gbar q) ≤ D.stoppingIndex gbar q :=
  Nat.sInf_mem (s := {j : ℕ | q + D.qbar gbar j ≤ j}) (exists_add_qbar_le hg hg1 q)

/-- `j_q = q + q̄(j_q)` ([WL] `eq:stopping-identity-index`). -/
theorem stoppingIndex_eq (q : ℕ) :
    D.stoppingIndex gbar q = q + D.qbar gbar (D.stoppingIndex gbar q) := by
  refine le_antisymm ?_ (add_qbar_stoppingIndex_le hg hg1 q)
  have hmem := add_qbar_stoppingIndex_le (D := D) hg hg1 q
  have hpos : 0 < D.stoppingIndex gbar q := by unfold qbar at hmem; omega
  have hnot : D.stoppingIndex gbar q - 1 ∉ {j : ℕ | q + D.qbar gbar j ≤ j} :=
    Nat.notMem_of_lt_sInf (Nat.sub_lt hpos one_pos)
  rw [Set.mem_ofPred_eq, not_le] at hnot
  have hmono := qbar_mono (D := D) hg hg1 (Nat.sub_le (D.stoppingIndex gbar q) 1)
  omega

/-- `j_q ≥ q + 3`, so that `j_q > q`. -/
theorem level_add_three_le_stoppingIndex (q : ℕ) :
    q + 3 ≤ D.stoppingIndex gbar q := by
  have h := add_qbar_stoppingIndex_le (D := D) hg hg1 q
  unfold qbar at h
  omega

/-- `j_q ≥ q` ([WL], before `eq:normalisation-product`). -/
theorem level_le_stoppingIndex (q : ℕ) :
    q ≤ D.stoppingIndex gbar q :=
  le_trans (Nat.le_add_right q 3) (level_add_three_le_stoppingIndex hg hg1 q)

/-- `L^{j_q - q} = L³ M R^{[j_q+1]}` ([WL] `eq:stopping-identity-index`; there
`R^{[j_q+1]} = R_{K'-1}`): one bond of `𝕋_q` consists of `L³ M R_{K'-1}` bonds of the lattice on
which the construction is stopped. -/
theorem pow_stoppingIndex_sub (q : ℕ) :
    L ^ (D.stoppingIndex gbar q - q) =
      L ^ 3 * L ^ D.m * D.cubeSize gbar (D.stoppingIndex gbar q + 1) := by
  have h := stoppingIndex_eq (D := D) hg hg1 q
  have hsub : D.stoppingIndex gbar q - q =
      3 + D.m + D.cubeExp gbar (D.stoppingIndex gbar q + 1) := by
    unfold qbar at h
    omega
  rw [hsub, cubeSize, pow_add, pow_add]

/-- The stopping index is nondecreasing in the level. -/
theorem stoppingIndex_mono {q q' : ℕ} (h : q ≤ q') :
    D.stoppingIndex gbar q ≤ D.stoppingIndex gbar q' := by
  refine Nat.sInf_le (s := {j : ℕ | q + D.qbar gbar j ≤ j}) ?_
  have := add_qbar_stoppingIndex_le (D := D) hg hg1 q'
  simp only [Set.mem_ofPred_eq]
  omega

/-- **[WL] `eq:lengths-at-step`, the last chain, first part**: `a_k ≥ L³ M R_{K'} L^{K'-k}`
for the number `a_k = L^{j_q - q} L^{K' - k}` of bonds of the lattice of the step `k ≤ K'` in one
bond of `𝕋_q`, where `d = K' - k` and `R_{K'} = R^{[j_q]}`. -/
theorem cube_mul_cubeSize_stoppingIndex_le (q d : ℕ) :
    L ^ 3 * L ^ D.m * D.cubeSize gbar (D.stoppingIndex gbar q) * L ^ d ≤
      L ^ (D.stoppingIndex gbar q - q) * L ^ d := by
  have hL : 1 ≤ L := le_trans (by norm_num) D.two_le_L
  have h1 : D.cubeSize gbar (D.stoppingIndex gbar q) ≤
      D.cubeSize gbar (D.stoppingIndex gbar q + 1) :=
    Nat.pow_le_pow_right hL (cubeExp_mono hg hg1 (Nat.le_succ _))
  rw [pow_stoppingIndex_sub hg hg1 q]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)

end LeOne

section LtOne

/-! ### The growth of the cube sizes from a scale to the next finer one

The hypothesis `hstep` of this section is the fourth condition of [WL] `eq:gamma-conditions`,
`(1 + b^* γ² / log γ⁻²)^r < L`, at the coupling `ḡ ≤ γ` and the constant `b' ≤ b^*`;
`CoreLean.WilsonLoop.StoppingData.step_of_le` derives it from the condition at `γ`. -/

/-- The fourth condition of [WL] `eq:gamma-conditions`, `(1 + b^* γ² / log γ⁻²)^r < L`, gives
the same condition at every coupling `ḡ ≤ γ` and constant `b' ≤ b^*`, because
`x ↦ x² / log x⁻²` increases on `(0, 1)`. -/
theorem step_of_le {γ bUpp : ℝ} (hg : 0 < gbar) (hgγ : gbar ≤ γ) (hγ : γ < 1)
    (hb : D.b' ≤ bUpp)
    (h : (1 + bUpp * γ ^ 2 / Real.log (γ ^ (-2 : ℤ))) ^ D.r < (L : ℝ)) :
    (1 + D.b' * gbar ^ 2 / Real.log (gbar ^ (-2 : ℤ))) ^ D.r ≤ (L : ℝ) := by
  have hγ0 : 0 < γ := hg.trans_le hgγ
  have h1 := sq_div_log_zpow_neg_two_le hg hgγ hγ
  have h2 : 0 ≤ gbar ^ 2 / Real.log (gbar ^ (-2 : ℤ)) :=
    div_nonneg (sq_nonneg _)
      (Real.log_nonneg (one_le_zpow_of_nonpos₀ (n := -2) hg (hgγ.trans hγ.le) (by norm_num)))
  have h3 : D.b' * (gbar ^ 2 / Real.log (gbar ^ (-2 : ℤ))) ≤
      bUpp * (γ ^ 2 / Real.log (γ ^ (-2 : ℤ))) :=
    mul_le_mul hb h1 h2 (D.b'_nonneg.trans hb)
  rw [← mul_div_assoc, ← mul_div_assoc] at h3
  refine le_trans (pow_le_pow_left₀ ?_ (by linarith) _) h.le
  have := mul_nonneg D.b'_nonneg h2
  rw [← mul_div_assoc] at this
  linarith

variable (hg : 0 < gbar) (hg1 : gbar < 1)
  (hstep : (1 + D.b' * gbar ^ 2 / Real.log (gbar ^ (-2 : ℤ))) ^ D.r ≤ (L : ℝ))
include hg hg1 hstep

/-- The cube size grows at most by the factor `L` from a scale to the next finer one:
`R^{[n+1]} ∈ {R^{[n]}, L R^{[n]}}`, that is, `R_{j+1} ∈ {R_j, L⁻¹ R_j}`
([WL] `lem:tube-cubes`(ii)). -/
theorem cubeExp_succ_le (n : ℕ) :
    D.cubeExp gbar (n + 1) ≤ D.cubeExp gbar n + 1 := by
  have ht : gbar ^ (-2 : ℤ) = (gbar ^ 2)⁻¹ := zpow_neg_two_eq_inv_sq gbar
  have hg2 : 0 < gbar ^ 2 := pow_pos hg 2
  have ht1 : 1 < gbar ^ (-2 : ℤ) := by
    rw [ht]
    exact (one_lt_inv₀ hg2).2 (by nlinarith)
  have hlogt : 0 < Real.log (gbar ^ (-2 : ℤ)) := Real.log_pos ht1
  have hu : gbar ^ (-2 : ℤ) ≤ D.upper gbar n := by
    have h2 : 0 ≤ D.b' * n := mul_nonneg D.b'_nonneg n.cast_nonneg
    have h3 := D.CW_nonneg
    unfold upper
    linarith
  have hupos : 0 < D.upper gbar n := by linarith
  have hy : 0 ≤ D.b' * gbar ^ 2 := mul_nonneg D.b'_nonneg hg2.le
  -- `u_{n+1} ≤ (1 + b' ḡ²) u_n`
  have hsucc : D.upper gbar (n + 1) ≤ (1 + D.b' * gbar ^ 2) * D.upper gbar n := by
    have h1 : D.upper gbar (n + 1) = D.upper gbar n + D.b' := by
      unfold upper
      push_cast
      ring
    have h2 : D.b' = D.b' * gbar ^ 2 * gbar ^ (-2 : ℤ) := by
      rw [ht]
      field_simp
    have h3 : D.b' * gbar ^ 2 * gbar ^ (-2 : ℤ) ≤ D.b' * gbar ^ 2 * D.upper gbar n :=
      mul_le_mul_of_nonneg_left hu hy
    linarith
  have hlogu : Real.log (gbar ^ (-2 : ℤ)) ≤ Real.log (D.upper gbar n) :=
    Real.log_le_log (by linarith) hu
  -- `log u_{n+1} ≤ (1 + b' ḡ² / log ḡ⁻²) log u_n`
  have hlog : Real.log (D.upper gbar (n + 1)) ≤
      (1 + D.b' * gbar ^ 2 / Real.log (gbar ^ (-2 : ℤ))) * Real.log (D.upper gbar n) := by
    have h1 : Real.log (D.upper gbar (n + 1)) ≤
        Real.log (1 + D.b' * gbar ^ 2) + Real.log (D.upper gbar n) := by
      rw [← Real.log_mul (by positivity) hupos.ne']
      exact Real.log_le_log (by linarith [one_le_upper (D := D) hg hg1.le (n + 1)]) hsucc
    have h2 : Real.log (1 + D.b' * gbar ^ 2) ≤ D.b' * gbar ^ 2 := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + D.b' * gbar ^ 2 by positivity)
      linarith
    have h3 : D.b' * gbar ^ 2 ≤
        D.b' * gbar ^ 2 / Real.log (gbar ^ (-2 : ℤ)) * Real.log (D.upper gbar n) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlogt]
      exact mul_le_mul_of_nonneg_left hlogu hy
    linarith
  refine cubeExp_le ?_
  calc Real.log (D.upper gbar (n + 1)) ^ D.r
      ≤ ((1 + D.b' * gbar ^ 2 / Real.log (gbar ^ (-2 : ℤ))) *
          Real.log (D.upper gbar n)) ^ D.r :=
        pow_le_pow_left₀ (log_upper_nonneg hg hg1.le _) hlog _
    _ = (1 + D.b' * gbar ^ 2 / Real.log (gbar ^ (-2 : ℤ))) ^ D.r *
          Real.log (D.upper gbar n) ^ D.r := mul_pow _ _ _
    _ ≤ (L : ℝ) * (L : ℝ) ^ D.cubeExp gbar n :=
        mul_le_mul hstep (by simpa [cubeSize] using log_pow_le_cubeSize (D := D) n)
          (pow_nonneg (log_upper_nonneg hg hg1.le _) _) (by positivity)
    _ = (L : ℝ) ^ (D.cubeExp gbar n + 1) := (pow_succ' _ _).symm

/-- `R^{[n+d]} ≤ L^d R^{[n]}`, in terms of the exponents: `R_k ≤ L^{K'-k} R_{K'}`
([WL] `lem:tube-cubes`(ii) applied `K' - k` times, in the proof of `lem:stopping-index`). -/
theorem cubeExp_add_le (n d : ℕ) :
    D.cubeExp gbar (n + d) ≤ D.cubeExp gbar n + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have := cubeExp_succ_le (D := D) hg hg1 hstep (n + d)
    rw [← Nat.add_assoc]
    omega

/-- **[WL] `eq:lengths-at-step`, the last chain, second part**: `a_k ≥ L² M R_k` for the
number `a_k = L^{j_q - q} L^{K' - k}` of bonds of the lattice of the step `k ≤ K'` in one bond of
`𝕋_q`, where `d = K' - k` and `R_k = R^{[j_q + d]}`: every segment of a loop is at least `L²`
cubes of the step `k` long. -/
theorem sq_mul_cubeSize_stoppingIndex_add_le (q d : ℕ) :
    L ^ 2 * L ^ D.m * D.cubeSize gbar (D.stoppingIndex gbar q + d) ≤
      L ^ (D.stoppingIndex gbar q - q) * L ^ d := by
  have hL : 1 ≤ L := le_trans (by norm_num) D.two_le_L
  have h2 : D.cubeSize gbar (D.stoppingIndex gbar q + d) ≤
      L ^ d * D.cubeSize gbar (D.stoppingIndex gbar q) := by
    unfold cubeSize
    rw [← pow_add]
    exact Nat.pow_le_pow_right hL
      (by have := cubeExp_add_le (D := D) hg hg1 hstep (D.stoppingIndex gbar q) d; omega)
  have h3 : L ^ 2 ≤ L ^ 3 := Nat.pow_le_pow_right hL (by norm_num)
  calc L ^ 2 * L ^ D.m * D.cubeSize gbar (D.stoppingIndex gbar q + d)
      ≤ L ^ 3 * L ^ D.m * (L ^ d * D.cubeSize gbar (D.stoppingIndex gbar q)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ h3) h2
    _ = L ^ 3 * L ^ D.m * D.cubeSize gbar (D.stoppingIndex gbar q) * L ^ d := by ring
    _ ≤ L ^ (D.stoppingIndex gbar q - q) * L ^ d :=
        cube_mul_cubeSize_stoppingIndex_le hg hg1.le q d

end LtOne

end StoppingData

end WilsonLoop

end CoreLean
