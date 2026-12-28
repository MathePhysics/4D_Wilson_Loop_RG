module

public import CoreLean.WalkAS7
public import CoreLean.DW2a
public import CoreLean.KindsWeightedT
public import CoreLean.KindsData
public import CoreLean.KindsSources

@[expose] public section

/-!
# `lem:kinds-weighted`: the bounds (T1) and (T3) of a triple from block bounds

BALABAN_CORE.tex, `lem:kinds-weighted`, the second statement: if `H` and `H₀` map data to fields with the block bound
`(b, -1, δ)` in `X`, and `𝔰 ↦ 𝒢f_𝔰` maps sources in divergence form to fields with the block bound `(b, 1, δ)` in `X`,
and `RM ≥ r₁(¼, δ)`, `δRM ≥ 12 log L`, then (T1) and (T3) hold with `B = (2 + E_L)L³c₁(¼, δ)b` for the weights of a rate
of at most `½δ`. In the norms of the formalised `prop:triple-set`: (T1) is `‖Hν‖_{ϖ,β} ≤ B‖ϖν‖_{∞,(-1)}` with
`retainedTripleResponseNorm` and `retainedTripleSetLayerNorm` (`τ = -1`, `p = -1`, `kinds_weighted_T` with
`dataBlock_le_layerNorm`, then `responseNorm_le_of_blocks`); (T3) is the bound of `𝒢f_𝔰` by
`retainedTripleSetSourceNorm` (`τ = -3`, `p = 1`, `kinds_weighted_T_on` with `divBlock_le_sourceNorm` at the points of
the reading set, whose windows lie in the set of the sources).
* `weight_rate_mono`, `dataKind_nonneg`, `triple_T1_of_block`, `sourceNorm_nonneg`, `triple_T3_of_block`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SmallFieldBlocks Transports

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- A weight of a rate `θ` has every rate `θ' ≥ θ`. -/
lemma weight_rate_mono {θ θ' : ℝ} (h : θ ≤ θ') {w : Bp S → ℝ} (hw : landauWeightOfRate θ w) :
    landauWeightOfRate θ' w :=
  ⟨hw.1, fun y z => (hw.2 y z).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (dB_nonneg S y z))) (hw.1 z).le)⟩

lemma dataKind_nonneg (U : Config N (SequenceAverages.N0 S)) (ν : LBond S → Mat) (y : Bp S) :
    0 ≤ (dataKind (N := N) S).blk U ν y :=
  Real.sSup_nonneg (by rintro _ ⟨c, -, rfl⟩; exact norm_nonneg _)

/-- **(T1) from a block bound**: a map `T` from data to fields with the block bound `(b, -1, δ)` in `X` satisfies
`‖T ν‖_{ϖ,β} ≤ (2 + E_L)·L·c₁(¼, δ)b·‖ϖν‖_{∞,(-1)}` for the functions `ν` on the rows of `Z`, extended by `0`, and the
weights of a rate `θ ≤ ½δ`; `E_L = L²e^{θ(4L+2)}`. -/
theorem triple_T1_of_block (hRM4 : 4 * (S.L : ℝ) + 2 < ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hRML : S.L ≤ S.R * S.L ^ S.mM) (U : Config N (SequenceAverages.N0 S)) (β : ℝ)
    {T : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S)} {X : Set (Site (SequenceAverages.N0 S))}
    {b δ θ : ℝ} (hb : 0 ≤ b) (hδ : 0 < δ) (hT : HasBlockBound (dataKind S) (fieldKind1 β) U T X b (-1) δ)
    (hlog : 4 * 1 * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hθ0 : 0 ≤ θ) (hθ : θ ≤ δ / 2)
    (Z : Set (Tor (ellT S.L S.mT))) {w : Bp S → ℝ} (hw : landauWeightOfRate θ w)
    (ν : retainedTripleSetRows (S := S) Z → Mat) :
    retainedTripleResponseNorm U w β (T (extRows Z ν)) ≤
      (2 + (S.L : ℝ) ^ 2 * Real.exp (θ * (4 * S.L + 2))) *
        ((S.L : ℝ) ^ (1 : ℝ) * (S.toContSeq).c1 (1 / 4) δ * b * retainedTripleSetLayerNorm Z w ν) := by
  have hw2 := weight_rate_mono hθ hw
  have hL := retainedTripleSetLayerNorm_nonneg Z w (fun y => (hw.1 y).le) ν
  have hc1 := c1_nonnegS S (1 / 4) δ
  have hM0 : 0 ≤ (S.L : ℝ) ^ (1 : ℝ) * (S.toContSeq).c1 (1 / 4) δ * b * retainedTripleSetLayerNorm Z w ν := by
    have : (0 : ℝ) ≤ (S.L : ℝ) ^ (1 : ℝ) := Real.rpow_nonneg (by positivity) _
    positivity
  refine responseNorm_le_of_blocks hRM4 U β _ hθ0 hw hM0 (fun y => ?_)
  have hk := kinds_weighted_T (dataKind S) (fieldKind1 β) U (dataKind_nonneg U) hb hδ hT (Sx := 1) zero_le_one
    (τ := -1) (by norm_num) hlog hr hw2 (f := extRows Z ν)
    (fun y' => by
      have := dataBlock_le_layerNorm hRML U Z hw.1 ν y'
      simpa using this) y
  have e : vectorBlockSpacing S y.1 ^ (-((-1 : ℤ) + -1)) = vectorBlockSpacing S y.1 ^ 2 := by
    norm_num
  rw [e] at hk
  exact hk

omit [NeZero N] in
/-- The triple's norm of the sources is nonnegative for a positive weight. -/
lemma sourceNorm_nonneg (Y : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) {w : Bp S → ℝ}
    (hw : ∀ y, 0 < w y) (β : ℝ)
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) :
    0 ≤ retainedTripleSetSourceNorm Y U w β s := by
  have hH : ∀ {ι : Type} (F : ι → Site (SequenceAverages.N0 S) → Mat),
      0 ≤ retainedTripleSetHolder Y U w β (-2) F := fun F => by
    unfold retainedTripleSetHolder
    refine Real.iSup_nonneg fun y => mul_nonneg (mul_nonneg (hw y).le
      (Real.rpow_nonneg (mul_nonneg (SequenceAverages.a0_pos S).le (aB_pos S y).le) _))
      (add_nonneg (Real.sSup_nonneg ?_) (Real.sSup_nonneg ?_))
    · rintro _ ⟨i, x, -, rfl⟩; exact norm_nonneg _
    · rintro _ ⟨i, x, x', γ, -, -, -, -, -, rfl⟩
      exact mul_nonneg (Real.rpow_nonneg (div_nonneg (by positivity) (by positivity)) _) (norm_nonneg _)
  have hV : 0 ≤ retainedTripleSetValue Y w (-3) s.2.2 := Real.sSup_nonneg (by
    rintro _ ⟨i, x, -, rfl⟩
    exact mul_nonneg (mul_nonneg (hw _).le (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)) (norm_nonneg _))
  exact add_nonneg (add_nonneg (hH _) (hH _)) hV

/-- **(T3) from a block bound**: a map `T` from sources in divergence form to fields with the block bound
`(b, 1, δ)` in `X`, at a source vanishing off `Y` where the windows of the points of `X` lie in `Y` and `Γ` bounds the
transports of these windows: `‖T𝔰‖_{ϖ,β} ≤ (2 + E_L)·L³c₁(¼, δ)b·(Γ + 2)‖𝔰‖^{Y}_{β,ϖ}`. -/
theorem triple_T3_of_block (hRM4 : 4 * (S.L : ℝ) + 2 < ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (U : Config N (SequenceAverages.N0 S)) {β : ℝ} (hβ : 0 ≤ β)
    {T : (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) →
      Form1 N (SequenceAverages.N0 S)} {X : Set (Site (SequenceAverages.N0 S))}
    {b δ θ : ℝ} (hb : 0 ≤ b) (hδ : 0 < δ) (hT : HasBlockBound (divKind β) (fieldKind1 β) U T X b 1 δ)
    (hlog : 4 * 3 * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hθ0 : 0 ≤ θ) (hθ : θ ≤ δ / 2)
    (Y : Set (Tor (ellT S.L S.mT))) (hXY : ∀ y : Bp S, y.1 ∈ X → ∀ x ∈ blockTilde y, S.ef x ∈ Y)
    {Γ : ℝ} (hΓ0 : 0 ≤ Γ)
    (hΓ : ∀ y : Bp S, y.1 ∈ X → ∀ x x' γ, x ∈ blockTilde y → x' ∈ blockTilde y → IsShortest x x' γ →
      ∀ Z : Mat, ‖Ad (U.hol γ) Z‖ ≤ Γ * ‖Z‖)
    {w : Bp S → ℝ} (hw : landauWeightOfRate θ w)
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
    (hs : ∀ x, S.ef x ∉ Y → (∀ i j, s.1 i j x = 0) ∧ s.2.1 x = 0 ∧ ∀ i, s.2.2 i x = 0) :
    retainedTripleResponseNorm U w β (T s) ≤
      (2 + (S.L : ℝ) ^ 2 * Real.exp (θ * (4 * S.L + 2))) *
        ((S.L : ℝ) ^ (3 : ℝ) * (S.toContSeq).c1 (1 / 4) δ * b * ((Γ + 2) * retainedTripleSetSourceNorm Y U w β s)) := by
  have hw2 := weight_rate_mono hθ hw
  have hN0 : 0 ≤ (Γ + 2) * retainedTripleSetSourceNorm Y U w β s :=
    mul_nonneg (by linarith) (sourceNorm_nonneg Y U hw.1 β s)
  have hc1 := c1_nonnegS S (1 / 4) δ
  have hM0 : 0 ≤ (S.L : ℝ) ^ (3 : ℝ) * (S.toContSeq).c1 (1 / 4) δ * b *
      ((Γ + 2) * retainedTripleSetSourceNorm Y U w β s) := by
    have : (0 : ℝ) ≤ (S.L : ℝ) ^ (3 : ℝ) := Real.rpow_nonneg (by positivity) _
    positivity
  have hn : ∀ f y, 0 ≤ (divKind β).blk U f y := fun f y => (divKind_isBlockNorm (N := N) (S := S) β).nonneg U f y
  refine responseNorm_le_of_blocks hRM4 U β _ hθ0 hw hM0 (fun y => ?_)
  have hk := kinds_weighted_T_on (divKind β) (fieldKind1 β) U hn hb hδ hT (Sx := 3) (by norm_num)
    (τ := -3) (by norm_num) hlog hr hw2 hN0
    (fun y' hy' => by
      have := divBlock_le_sourceNorm Y U hβ hw.1 s hs y' (hXY y' hy') hΓ0 (hΓ y' hy')
      have e : vectorBlockSpacing S y'.1 ^ (-(-3 : ℤ)) = vectorBlockSpacing S y'.1 ^ 3 := by norm_num
      rw [e]
      exact this) y
  have e : vectorBlockSpacing S y.1 ^ (-((-3 : ℤ) + 1)) = vectorBlockSpacing S y.1 ^ 2 := by
    norm_num
  rw [e] at hk
  exact hk

end WalkFamilies
end CoreLean

end
