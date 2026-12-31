module

public import CoreLean.WilsonLoop.Core.BlockGradAtGaugeField
public import CoreLean.WilsonLoop.Core.L1Dist
public import CoreLean.WilsonLoop.Core.PairSpaceUpstreamBridge
public import CoreLean.WilsonLoop.Core.ProductForm
public import CoreLean.WilsonLoop.Core.ReferenceFieldLemmas

/-!
# The norms at a base from the norms of the blocks

The bounds of the functions with parameters are bounds of the norms `‖·‖_{y,β}` of the blocks,
formed with the differences and the transports of the configuration `𝐔 = e^{ia₀A'}U` of a pair.  The
estimates for the chain use the norm `N(𝐇; x)` and the quotient `[𝐇]_β(x)` of `eq:unit-norms`,
formed with the gauge field `U` of a base, in the same unit (Core, the proof of
`lem:boundary-field-first`, "The bound").  This file compares the two, from the bounds of the
covariant differences of `U` in the norms of the blocks (`norm_gradU_le_one_add_mul_of_yNorm`,
`norm_gradU_sub_le_of_yNorm`).  As in the Core, the numbers `a‖A'‖` and `a²‖∇_U A'‖` are at most
one, and need not be small.

## Main statements

* `DomainSeq.unitNorm_le_of_yNorm`: `N(𝐇; x) ≤ 18h` if the norm of the block of `x` is at most `h`.
* `LocalisedSetting.unitHolder_le_of_yNorm`: `[𝐇]_β(x) ≤ 25000 L⁴ h` if the norms of the
  blocks near `x` are at most `h`.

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
if `𝐔 = e^{ia₀A'}U` with `a(x)‖A'(x)‖ ≤ 1`, and the norm of `𝐇` on the block of `x`, formed with
`𝐔`, is at most `h`, then `N(𝐇; x) ≤ 18h`, formed with `U`. -/
theorem DomainSeq.unitNorm_le_of_yNorm (D : DomainSeq S e he R) (hα : α ≤ 1)
    (hV : ∀ μ, V μ x = expMul (S.spacing 0 : ℂ) A' U μ x)
    (hA : ∀ μ, D.spacingAt x * ‖A' μ x‖ ≤ α)
    (hY : yNorm (V.cast D.size_eq_N0) β (Form1.cast D.size_eq_N0 H) (blkPt (x.cast D.size_eq_N0)) ≤
      h) : unitNorm U H (D.spacingAt x) x ≤ 18 * h := by
  have h0 := (D.spacingAt_pos x).le
  have haC : PairConcrete.aC D.toSeqDom = (S.spacing 0 : ℂ) :=
    congrArg Complex.ofReal D.a0_toSeqDom
  have hh : 0 ≤ h := (yNorm_nonneg _ _ _ _).trans hY
  have h₁ : D.spacingAt x * ‖fun μ ↦ H μ x‖ ≤ h := by
    have := (site_le_yNorm (V.cast D.size_eq_N0) β (Form1.cast D.size_eq_N0 H)
      (x.cast D.size_eq_N0)).1.trans hY
    simpa only [Form1.cast_apply_cast, ← D.spacingAt_eq_vectorBlockSpacing] using this
  have h₂ : ‖fun i ↦ gradU (S.spacing 0 : ℂ) U H i x‖ ≤ 17 * h / D.spacingAt x ^ 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    rw [le_div_iff₀' (pow_pos (D.spacingAt_pos x) 2)]
    have := norm_gradU_le_one_add_mul_of_yNorm (S := D.toSeqDom) (U := U.cast D.size_eq_N0)
      (Form1.cast D.size_eq_N0 A') (Form1.cast D.size_eq_N0 H) (μ := i.1) (ν := i.2) hα
      (by rw [Form1.cast_apply_cast, D.a0_toSeqDom, Config.cast_apply_cast, Config.cast_apply_cast,
            hV, expMul, mul_smul])
      (by rw [Form1.cast_apply_cast, ← D.spacingAt_eq_vectorBlockSpacing]; exact hA i.1) hY
    rw [← D.spacingAt_eq_vectorBlockSpacing, haC, Dfw_cast] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) hh)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (D.spacingAt x))
  rw [mul_div_cancel₀ _ (pow_pos (D.spacingAt_pos x) 2).ne'] at h₃
  unfold unitNorm
  linarith

/-- **The two norms at a site of the layer `0`** (Core `eq:unit-norms`, `lem:boundary-field-first`,
"The bound"): here the unit is the spacing `a₀`, so that both norms are bounded by the size of `𝐇` at
the sites within the distance two, and nothing is asked of the configuration `𝐔`. -/
theorem LocalisedSetting.unitNorm_add_unitHolder_le_of_sc_eq_zero {e' R' : ℕ} {he' : e' ≤ S.mT}
    (𝔖 : LocalisedSetting he R he' R') (hU : U.IsGaugeField) (h0 : 𝔖.D.toDomSeq.sc x = 0)
    (hh : 0 ≤ h) (hY : ∀ y : Site S.size, dinf x y ≤ 2 → yNorm (V.cast 𝔖.D.size_eq_N0) β
      (Form1.cast 𝔖.D.size_eq_N0 H) (blkPt (y.cast 𝔖.D.size_eq_N0)) ≤ h) {β' : ℝ} :
    unitNorm U H (𝔖.D.spacingAt x) x + 𝔖.unitHolder β' U H x ≤ 7 * h := by
  have ha : 0 < S.spacing 0 := S.spacing_pos 0
  have hsp : 𝔖.D.spacingAt x = S.spacing 0 := congrArg S.spacing h0
  have hstep (y : Site S.size) (μ : Fin 4) : dinf y (y + unit _ μ) ≤ 1 :=
    (dinf_comm _ _).trans_le (dinf_add_unit y μ)
  -- the size of the field
  have h₁ (y : Site S.size) (hy : dinf x y ≤ 2) (ν : Fin 4) : S.spacing 0 * ‖H ν y‖ ≤ h := by
    have h₂ : 𝔖.D.spacingAt y * ‖fun μ ↦ H μ y‖ ≤ h := by
      have := (site_le_yNorm (V.cast 𝔖.D.size_eq_N0) β (Form1.cast 𝔖.D.size_eq_N0 H)
        (y.cast 𝔖.D.size_eq_N0)).1.trans (hY y hy)
      simpa only [Form1.cast_apply_cast, ← 𝔖.D.spacingAt_eq_vectorBlockSpacing] using this
    exact (mul_le_mul (S.spacing_monotone (Nat.zero_le _)) (norm_le_pi_norm (fun μ ↦ H μ y) ν)
      (norm_nonneg _) (𝔖.D.spacingAt_pos y).le).trans h₂
  -- the size of its covariant differences
  have h₃ (y : Site S.size) (hy : dinf x y ≤ 1) (i : Fin 4 × Fin 4) :
      S.spacing 0 ^ 2 * ‖gradU (S.spacing 0 : ℂ) U H i y‖ ≤ 2 * h := by
    have h₄ := norm_sub_le (Ad (U i.1 y) (H i.2 (y + unit _ i.1))) (H i.2 y)
    rw [SupportCont.opNorm_Ad_unitary (hU i.1 y), norm_Ad_sub_eq] at h₄
    have h₅ := mul_le_mul_of_nonneg_left h₄ ha.le
    rw [← mul_assoc, ← sq, mul_add] at h₅
    have h₆ := h₁ (y + unit _ i.1)
      ((dinf_triangle x y _).trans (Nat.add_le_add hy (hstep y i.1))) i.2
    have h₇ := h₁ y (hy.trans one_le_two) i.2
    linarith
  have hx₀ : dinf x x ≤ 1 := (dinf_self x).trans_le zero_le_one
  have hN : unitNorm U H (𝔖.D.spacingAt x) x ≤ h + 2 * h := by
    rw [hsp]
    exact unitNorm_le_add ha.le hh (by positivity) (h₁ x (hx₀.trans one_le_two)) (h₃ x hx₀)
  have hβ : 𝔖.unitHolder β' U H x ≤ 4 * h := by
    refine (unitHolder_le_iff (by positivity)).2 fun z _ γ hne hd _ ↦ ?_
    rw [h0, pow_zero] at hd
    have hd₁ : d1 x z = 1 := le_antisymm hd (Nat.one_le_iff_ne_zero.2 fun h ↦
      hne (dinf_eq_zero.1 (Nat.le_zero.1 ((dinf_le_d1 x z).trans h.le))))
    have hz : dinf x z ≤ 1 := (dinf_le_d1 x z).trans hd
    rw [h0, hd₁, hsp, pow_zero, Nat.cast_one, div_one, Real.one_rpow, mul_one, gradIncrement,
      ← le_div_iff₀' (pow_pos ha 2)]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    rw [le_div_iff₀' (pow_pos ha 2)]
    have h₄ := norm_sub_le (Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U H i z))
      (gradU (S.spacing 0 : ℂ) U H i x)
    rw [SupportCont.opNorm_Ad_unitary (LatticePaths.hol_isU hU γ)] at h₄
    have h₅ := mul_le_mul_of_nonneg_left h₄ (sq_nonneg (S.spacing 0))
    rw [mul_add] at h₅
    linarith [h₃ z hz i, h₃ x hx₀ i]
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
bound"): if `𝐔 = e^{ia₀A'}U` near `x`, with `a‖A'‖` and `a²‖∇_U A'‖` at most `α ≤ 1` in the unit of
each site, and the norms of `𝐇` on the blocks of the sites near `x`, formed with `𝐔`, are at most
`h`, then `[𝐇]_β(x) ≤ 25000 L⁴ h`, formed with `U`. -/
theorem LocalisedSetting.unitHolder_le_of_yNorm {e' R' : ℕ} {he' : e' ≤ S.mT}
    (𝔖 : LocalisedSetting he R he' R') (hL : 2 ≤ S.L) (hRM : S.L ≤ R * S.L ^ e)
    (hU : U.IsGaugeField) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hα : α ≤ 1) (hh : 0 ≤ h)
    (hV : ∀ μ y, dinf x y ≤ S.L ^ 𝔖.D.toDomSeq.sc x + 1 →
      V μ y = expMul (S.spacing 0 : ℂ) A' U μ y)
    (hA : ∀ μ y, dinf x y ≤ S.L ^ 𝔖.D.toDomSeq.sc x + 1 → 𝔖.D.spacingAt y * ‖A' μ y‖ ≤ α)
    (hA' : ∀ i y, dinf x y ≤ S.L ^ 𝔖.D.toDomSeq.sc x + 1 →
      𝔖.D.spacingAt y ^ 2 * ‖gradU (S.spacing 0 : ℂ) U A' i y‖ ≤ α)
    (hY : ∀ y : Site S.size, dinf x y ≤ S.L ^ 𝔖.D.toDomSeq.sc x + 1 →
      yNorm (V.cast 𝔖.D.size_eq_N0) β
      (Form1.cast 𝔖.D.size_eq_N0 H) (blkPt (y.cast 𝔖.D.size_eq_N0)) ≤ h) :
    𝔖.unitHolder β U H x ≤ 25000 * S.L ^ 4 * h := by
  set D := 𝔖.D
  set m := D.toDomSeq.sc x with hm
  have hE := D.size_eq_N0
  have haC : PairConcrete.aC D.toSeqDom = (S.spacing 0 : ℂ) :=
    congrArg Complex.ofReal D.a0_toSeqDom
  have hU' : (U.cast hE).IsGaugeField := fun μ z ↦ by
    obtain ⟨y, rfl⟩ := Site.cast_surjective hE z
    rw [Config.cast_apply_cast]
    exact hU μ y
  -- the sites of the statement, on the lattice of the sequence
  have hX {z : Site (SequenceAverages.N0 D.toSeqDom)} (hz : dinf (x.cast hE) z ≤ S.L ^ m + 1) :
      ∃ y : Site S.size, y.cast hE = z ∧ dinf x y ≤ S.L ^ m + 1 := by
    obtain ⟨y, rfl⟩ := Site.cast_surjective hE z
    exact ⟨y, rfl, by rwa [dinf_cast] at hz⟩
  refine (unitHolder_le_iff (by positivity)).2 fun z _ γ hne hd hγ ↦ ?_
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
  have h₁ := norm_gradU_sub_le_of_yNorm (S := D.toSeqDom) hL hRM (U := U.cast hE) (V := V.cast hE)
    hU' (Form1.cast hE A') (Form1.cast hE H) (X := {y | dinf (x.cast hE) y ≤ S.L ^ m + 1})
    (β := β) (h := h) (μ := i.1) (ν := i.2) hβ0 hβ1 ?_ ?_ ?_ ((hnear hself).trans (Nat.le_succ _))
    (hnear' hself _) ((hnear hz).trans (Nat.le_succ _)) (hnear' hz _)
    ((Site.cast_injective hE).ne hne) hγ' (by rwa [d1_cast, D.sc_toSeqDom_cast])
    (fun b hb ↦ ⟨(hnear (hends b hb).1).trans (Nat.le_succ _),
      (hnear (hends b hb).2).trans (Nat.le_succ _), hnear' (hends b hb).1 _,
      hnear' (hends b hb).2 _⟩) (hY x (by simp))
    (hY z ((dinf_le_d1 _ _).trans (hd.trans (Nat.le_succ _))))
  · rwa [d1_cast, haC, D.sc_toSeqDom_cast, ← D.spacingAt_eq_vectorBlockSpacing] at h₁
  · rintro μ z hz -
    obtain ⟨y, rfl, hy⟩ := hX hz
    rw [Form1.cast_apply_cast, D.a0_toSeqDom, Config.cast_apply_cast, Config.cast_apply_cast,
      hV μ y hy, expMul, mul_smul]
  · rintro μ z hz -
    obtain ⟨y, rfl, hy⟩ := hX hz
    rw [Form1.cast_apply_cast, ← D.spacingAt_eq_vectorBlockSpacing]
    exact (hA μ y hy).trans hα
  · rintro μ κ z hz - - -
    obtain ⟨y, rfl, hy⟩ := hX hz
    rw [← D.spacingAt_eq_vectorBlockSpacing, haC, Dfw_cast]
    exact (hA' (κ, μ) y hy).trans hα

end CoreLean.WilsonLoop
