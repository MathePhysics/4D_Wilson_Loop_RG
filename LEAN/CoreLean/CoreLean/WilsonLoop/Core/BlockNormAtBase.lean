module

public import CoreLean.WilsonLoop.Core.L1Dist
public import CoreLean.WilsonLoop.Core.PairSpaceUpstreamBridge
public import CoreLean.WilsonLoop.Core.ReferenceFieldLemmas
public import CoreLean.WilsonLoop.Core.StepFieldPairs

/-!
# The norms at a base from the norms of the blocks

The bounds of the functions with parameters are bounds of the norms `‖·‖_{y,β}` of the blocks,
formed with the differences and the transports of the configuration `𝐔 = e^{ia₀A'}U` of a pair.  The
estimates for the chain use the norm `N(𝐇; x)` and the quotient `[𝐇]_β(x)` of `eq:unit-norms`,
formed with the gauge field `U` of a base, in the same unit (Core, the proof of
`lem:boundary-field-first`, "The bound").  This file compares the two, from the comparison which the
proof of `lem:step-field-pairs` makes (`norm_gradU_le_of_yNorm`, `fieldBounds_pairs_of_yNorm`).

## Main statements

* `DomainSeq.unitNorm_le_of_yNorm`: `N(𝐇; x) ≤ 3h` if the norm of the block of `x` is at most `h`.
* `LocalisedSetting.unitHolder_le_of_yNorm`: `[𝐇]_β(x) ≤ 10 L⁴ h` if the norms of the blocks
  near `x` are at most `h`.

## References

* Core `eq:unit-norms`, `lem:boundary-field-first`, `lem:step-field-pairs`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices SeqDom SequenceAverages Transports WalkFamilies WalkLocal

variable {N : ℕ} {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R] {U V : Config N S.size}
  {A' H : Form1 N S.size} {β h α : ℝ} {x : Site S.size}

/-- **The norm `N(𝐇; x)` at the base** (Core, the proof of `lem:boundary-field-first`, "The bound"):
if `𝐔 = e^{ia₀A'}U` with `a(x)‖A'(x)‖ ≤ 1/32`, and the norm of `𝐇` on the block of `x`, formed with
`𝐔`, is at most `h`, then `N(𝐇; x) ≤ 3h`, formed with `U`. -/
theorem DomainSeq.unitNorm_le_of_yNorm (D : DomainSeq S e he R) (hα : α ≤ 1 / 32)
    (hV : ∀ μ, V μ x = expMul (S.spacing 0 : ℂ) A' U μ x)
    (hA : ∀ μ, D.spacingAt x * ‖A' μ x‖ ≤ α)
    (hY : yNorm (V.cast D.size_eq_N0) β (Form1.cast D.size_eq_N0 H) (blkPt (x.cast D.size_eq_N0)) ≤
      h) : unitNorm U H (D.spacingAt x) x ≤ 3 * h := by
  have h0 := (D.spacingAt_pos x).le
  have haC : PairConcrete.aC D.toSeqDom = (S.spacing 0 : ℂ) :=
    congrArg Complex.ofReal D.a0_toSeqDom
  have hh : 0 ≤ h := (yNorm_nonneg _ _ _ _).trans hY
  have h₁ : D.spacingAt x * ‖fun μ ↦ H μ x‖ ≤ h := by
    have := (site_le_yNorm (V.cast D.size_eq_N0) β (Form1.cast D.size_eq_N0 H)
      (x.cast D.size_eq_N0)).1.trans hY
    simpa only [Form1.cast_apply_cast, ← D.spacingAt_eq_vectorBlockSpacing] using this
  have h₂ : ‖fun i ↦ gradU (S.spacing 0 : ℂ) U H i x‖ ≤ 2 * h / D.spacingAt x ^ 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    rw [le_div_iff₀' (pow_pos (D.spacingAt_pos x) 2)]
    have := norm_gradU_le_of_yNorm (S := D.toSeqDom) (U := U.cast D.size_eq_N0)
      (Form1.cast D.size_eq_N0 A') (Form1.cast D.size_eq_N0 H) (μ := i.1) (ν := i.2) hα
      (by rw [Form1.cast_apply_cast, D.a0_toSeqDom, Config.cast_apply_cast, Config.cast_apply_cast,
            hV, expMul, mul_smul])
      (by rw [Form1.cast_apply_cast, ← D.spacingAt_eq_vectorBlockSpacing]; exact hA i.1) hY
    rwa [← D.spacingAt_eq_vectorBlockSpacing, haC, Dfw_cast] at this
  have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (D.spacingAt x))
  rw [mul_div_cancel₀ _ (pow_pos (D.spacingAt_pos x) 2).ne'] at h₃
  unfold unitNorm
  linarith

/-- A term of the quotient `[𝐇]_β(x)` on a lattice of the same size. -/
private theorem exists_isShortest_cast {n n' : ℕ} [NeZero n] [NeZero n'] (hn : n = n') (a : ℂ)
    (U : Config N n) (H : Form1 N n) {x z : Site n} {γ : List (Bond n)} (hγ : IsShortest x z γ)
    (i : Fin 4 × Fin 4) : ∃ γ' : List (Bond n'), IsShortest (x.cast hn) (z.cast hn) γ' ∧
      ‖Ad ((U.cast hn).hol γ') (gradU a (U.cast hn) (Form1.cast hn H) i (z.cast hn)) -
        gradU a (U.cast hn) (Form1.cast hn H) i (x.cast hn)‖ =
      ‖Ad (U.hol γ) (gradU a U H i z) - gradU a U H i x‖ := by
  subst hn
  exact ⟨γ, hγ, rfl⟩

/-- **The quotient `[𝐇]_β(x)` at the base** (Core, the proof of `lem:boundary-field-first`, "The
bound"): if `𝐔 = e^{ia₀A'}U` near `x`, with `a‖A'‖` and `a²‖∇_U A'‖` at most `α ≤ 1/(6L³)` in the
unit of each site, and the norms of `𝐇` on the blocks of the sites near `x`, formed with `𝐔`, are at
most `h`, then `[𝐇]_β(x) ≤ 10 L⁴ h`, formed with `U`. -/
theorem LocalisedSetting.unitHolder_le_of_yNorm {e' R' : ℕ} {he' : e' ≤ S.mT}
    (𝔖 : LocalisedSetting he R he' R') (hL : 11 ≤ S.L) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hU : U.IsGaugeField) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hα0 : 0 ≤ α)
    (hα : 6 * (S.L : ℝ) ^ 3 * α ≤ 1) (hh : 0 ≤ h)
    (hV : ∀ μ y, dinf x y ≤ S.L ^ 𝔖.D.toDomSeq.sc x + 1 →
      V μ y = expMul (S.spacing 0 : ℂ) A' U μ y)
    (hA : ∀ μ y, dinf x y ≤ S.L ^ 𝔖.D.toDomSeq.sc x + 1 → 𝔖.D.spacingAt y * ‖A' μ y‖ ≤ α)
    (hA' : ∀ i y, dinf x y ≤ S.L ^ 𝔖.D.toDomSeq.sc x + 1 →
      𝔖.D.spacingAt y ^ 2 * ‖gradU (S.spacing 0 : ℂ) U A' i y‖ ≤ α)
    (hY : ∀ y : Site S.size, dinf x y ≤ S.L ^ 𝔖.D.toDomSeq.sc x + 1 →
      yNorm (V.cast 𝔖.D.size_eq_N0) β
      (Form1.cast 𝔖.D.size_eq_N0 H) (blkPt (y.cast 𝔖.D.size_eq_N0)) ≤ h) :
    𝔖.unitHolder β U H x ≤ 10 * S.L ^ 4 * h := by
  set D := 𝔖.D
  set m := D.toDomSeq.sc x with hm
  have hE := D.size_eq_N0
  have haC : PairConcrete.aC D.toSeqDom = (S.spacing 0 : ℂ) :=
    congrArg Complex.ofReal D.a0_toSeqDom
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hRM' : (2 * S.L : ℝ) ≤ D.toDomSeq.RM := by
    change (2 * S.L : ℝ) ≤ ((R * S.L ^ e : ℕ) : ℝ)
    exact_mod_cast hRM
  -- the scales near `x`
  have hsc {y : Site S.size} (hy : dinf x y ≤ S.L ^ m + 1) :
      D.toDomSeq.sc y ≤ m + 1 ∧ m ≤ D.toDomSeq.sc y + 1 := by
    have hy' : (dinf x y : ℝ) ≤ 2 * (S.L : ℝ) ^ m := by
      have : (1 : ℝ) ≤ (S.L : ℝ) ^ m := one_le_pow₀ hL1
      have : (dinf x y : ℝ) ≤ (S.L : ℝ) ^ m + 1 := by exact_mod_cast hy
      linarith
    constructor
    · refine D.toDomSeq.sc_le_succ_of_dinf_le (by linarith) (hy'.trans ?_)
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · rcases Nat.eq_zero_or_pos m with h0 | h0
      · omega
      refine D.toDomSeq.sc_le_succ_of_dinf_le_mul_pow_pred ?_
      rw [dinf_comm, ← hm]
      refine hy'.trans ?_
      calc 2 * (S.L : ℝ) ^ m = 2 * S.L * (S.L : ℝ) ^ (m - 1) := by
            rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel h0]
        _ ≤ _ := mul_le_mul_of_nonneg_right hRM' (by positivity)
  have hU' : (U.cast hE).IsGaugeField := fun μ z ↦ by
    obtain ⟨y, rfl⟩ := Site.cast_surjective hE z
    rw [Config.cast_apply_cast]
    exact hU μ y
  have hX {z : Site (SequenceAverages.N0 D.toSeqDom)} (hz : dinf (x.cast hE) z ≤ S.L ^ m + 1) :
      ∃ y : Site S.size, y.cast hE = z ∧ dinf x y ≤ S.L ^ m + 1 := by
    obtain ⟨y, rfl⟩ := Site.cast_surjective hE z
    exact ⟨y, rfl, by rwa [dinf_cast] at hz⟩
  have key := fieldBounds_pairs_of_yNorm (S := D.toSeqDom) hL ((Nat.le_mul_of_pos_left _
      two_pos).trans hRM) (U := U.cast hE) (V := V.cast hE) hU'
    (Form1.cast hE A') (Form1.cast hE H) (X := {y | dinf (x.cast hE) y ≤ S.L ^ m + 1})
    (n := m + 1) (i := m + 1) le_rfl hβ0 hβ1 (η₀ := 5 * S.L ^ 3 * h) (ω := ((S.L : ℝ) ^ 3)⁻¹)
    (by positivity) (by positivity) (mul_inv_cancel₀ (pow_pos hL0 3).ne').le hα0 hα ?_ ?_ ?_ ?_ ?_
  · refine (unitHolder_le_iff (by positivity)).2 fun z _ γ hne hd hγ ↦ ?_
    have ha := D.spacingAt_pos x
    rw [gradIncrement, ← le_div_iff₀' (pow_pos ha 2)]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    obtain ⟨γ', hγ', heq⟩ := exists_isShortest_cast hE (S.spacing 0 : ℂ) U H hγ i
    rw [← heq, le_div_iff₀' (pow_pos ha 2)]
    have hends := path_ends hγ'.1
    rw [hγ'.2.2, d1_cast] at hends
    have hnear {y : Site (SequenceAverages.N0 D.toSeqDom)} (h : d1 (x.cast hE) y ≤ d1 x z) :
        dinf (x.cast hE) y ≤ S.L ^ m := (dinf_le_d1 _ _).trans (h.trans hd)
    have hnear' {y : Site (SequenceAverages.N0 D.toSeqDom)} (h : d1 (x.cast hE) y ≤ d1 x z)
        (μ : Fin 4) : dinf (x.cast hE) (y + unit _ μ) ≤ S.L ^ m + 1 := by
      have := dinf_add_unit_le D.toSeqDom y (x.cast hE) μ
      rw [dinf_comm (x.cast hE)]
      exact this.trans (Nat.succ_le_succ ((dinf_comm _ _).trans_le (hnear h)))
    have hself : d1 (x.cast hE) (x.cast hE) ≤ d1 x z := by simp [d1_self]
    have hz : d1 (x.cast hE) (z.cast hE) ≤ d1 x z := (d1_cast hE x z).le
    have h₁ := key.holder i.1 i.2 (x.cast hE) (z.cast hE) γ' ((hnear hself).trans (Nat.le_succ _))
      ((hnear hz).trans (Nat.le_succ _)) (hnear' hself _) (hnear' hz _)
      ((Site.cast_injective hE).ne hne) (by
        rw [d1_cast]
        exact hd.trans (Nat.pow_le_pow_right S.L_pos m.le_succ)) hγ'
      fun b hb ↦ ⟨(hnear (hends b hb).1).trans (Nat.le_succ _),
        (hnear (hends b hb).2).trans (Nat.le_succ _), hnear' (hends b hb).1 _,
        hnear' (hends b hb).2 _⟩
    rw [d1_cast, haC, D.sp_toSeqDom] at h₁
    have hsp : S.spacing (m + 1 : ℕ) = S.L * D.spacingAt x := by
      exact S.spacing_succ _
    have hpow : ((d1 x z : ℝ) / (S.L : ℝ) ^ (m + 1)) ^ β ≤ ((d1 x z : ℝ) / (S.L : ℝ) ^ m) ^ β := by
      gcongr
      exacts [m.le_succ]
    rw [hsp] at h₁
    change (S.L * D.spacingAt x) ^ 2 * ‖_ - _‖ ≤ 2 * S.L ^ 3 * (5 * S.L ^ 3 * h * _ ^ _) * _ at h₁
    rw [Nat.sub_self, Nat.zero_sub, pow_zero, mul_one] at h₁
    refine le_of_mul_le_mul_left ?_ (pow_pos hL0 2)
    calc _ = (S.L * D.spacingAt x) ^ 2 * _ := by rw [mul_pow, mul_assoc]; rfl
      _ ≤ _ := h₁
      _ ≤ 2 * S.L ^ 3 * (5 * S.L ^ 3 * h) * ((d1 x z : ℝ) / (S.L : ℝ) ^ m) ^ β :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by ring
  · rintro z hz
    obtain ⟨y, rfl, hy⟩ := hX hz
    rw [D.sc_toSeqDom_cast]
    exact (hsc hy).1
  · rintro μ z hz -
    obtain ⟨y, rfl, hy⟩ := hX hz
    rw [Form1.cast_apply_cast, D.a0_toSeqDom, Config.cast_apply_cast, Config.cast_apply_cast,
      hV μ y hy, expMul, mul_smul]
  · rintro μ z hz -
    obtain ⟨y, rfl, hy⟩ := hX hz
    rw [Form1.cast_apply_cast, ← D.spacingAt_eq_vectorBlockSpacing]
    exact hA μ y hy
  · rintro μ κ z hz - - -
    obtain ⟨y, rfl, hy⟩ := hX hz
    rw [← D.spacingAt_eq_vectorBlockSpacing, haC, Dfw_cast]
    exact hA' (κ, μ) y hy
  · rintro z hz
    obtain ⟨y, rfl, hy⟩ := hX hz
    refine (hY y hy).trans ?_
    rw [D.sc_toSeqDom_cast]
    have := (hsc hy).2
    rcases (show m + 1 - D.toDomSeq.sc y - 1 = 0 ∨ m + 1 - D.toDomSeq.sc y - 1 = 1 by omega) with
      h0 | h0 <;> rw [h0]
    · rw [pow_zero, mul_one]
      nlinarith [one_le_pow₀ (n := 3) hL1]
    · rw [pow_one]
      field_simp
      exact le_rfl

end CoreLean.WilsonLoop
