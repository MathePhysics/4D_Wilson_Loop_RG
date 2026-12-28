module

public import CoreLean.WalkLemmaStatements
public import CoreLean.KindsWeighted
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-!
# `lem:kinds-weighted` on the actual sequence: the first statement

BALABAN_CORE.tex, `lem:kinds-weighted` (l. 10471), `eq:kinds-weighted` for a map `T` between objects of two kinds with
the block bound `(b, p, δ)` in a set `X` (`HasBlockBound`, the form in which `lem:walk-expansion-parameters`(ii) gives
the block bounds of the operators with parameters): for a weight `ϖ` of a rate of at most `½δ` (`landauWeightOfRate`,
with the weighted distance `dB = d_F` of the points of `𝐁`), `|τ| ≤ S`, `27M ≥ r₁(¼, δ)` and `δRM ≥ 4S log L`, the bound
`ϖ(y')a_{j(y')}^{-τ}[f]_{y'} ≤ N` at every point gives `ϖ(y)a_{j(y)}^{-(τ+p)}[Tf]_y ≤ L^Sc₁(¼, δ)bN` at every point.
The proof is `Composition.kinds_weighted` in the setting `retainedCompositionSetting S`, whose spacings are
`vectorBlockSpacing` and whose distance is `dB`, with `eq:summation` at the rate `¼δ` (`SeqDom.summation_fine`).
* `summation_quarter`, `kinds_weighted_T`, `kinds_weighted_T_on`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} {S : SeqDom}

/-- **`eq:summation` at the rate `¼δ`** on the points of `𝐁`. -/
lemma summation_quarter {δ : ℝ} (hδ : 0 < δ) (hr : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (y : Bp S) : ∑ y' : Bp S, Real.exp (-(δ / 4 * dB S y y')) ≤ (S.toContSeq).c1 (1 / 4) δ := by
  classical
  have h := S.summation_fine (show (0 : ℝ) < 1 / 4 by norm_num) hδ hr y.2
  rw [Finset.sum_subtype _ (fun _ => Iff.rfl)] at h
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun y' _ => ?_
  simp only [dB]
  ring_nf

/-- **`eq:kinds-weighted`** for a map with a block bound in a set (see the module documentation). -/
theorem kinds_weighted_T {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] (κ₁ : ObjKind (N := N) (S := S) E₁) (κ₂ : ObjKind (N := N) (S := S) E₂)
    (U : Config N (SequenceAverages.N0 S)) (hn : ∀ f y, 0 ≤ κ₁.blk U f y) {T : E₁ → E₂}
    {X : Set (Site (SequenceAverages.N0 S))} {b : ℝ} {p : ℤ} {δ : ℝ} (hb : 0 ≤ b) (hδ : 0 < δ)
    (hT : HasBlockBound κ₁ κ₂ U T X b p δ) {Sx : ℝ} (hS : 0 ≤ Sx) {τ : ℤ} (hτ : |(τ : ℝ)| ≤ Sx)
    (hSL : 4 * Sx * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {w : Bp S → ℝ} (hw : landauWeightOfRate (δ / 2) w) {f : E₁} {Nb : ℝ}
    (hf : ∀ y', w y' * vectorBlockSpacing S y'.1 ^ (-τ) * κ₁.blk U f y' ≤ Nb) (y : Bp S) :
    w y * vectorBlockSpacing S y.1 ^ (-(τ + p)) * κ₂.blk U (T f) y ≤
      (S.L : ℝ) ^ Sx * (S.toContSeq).c1 (1 / 4) δ * b * Nb := by
  classical
  let B := retainedCompositionSetting S
  have ha : ∀ z : Bp S, B.a (B.j z) = vectorBlockSpacing S z.1 := fun z => by
    simp only [B, Composition.Setting.a, retainedCompositionSetting, vectorBlockSpacing]
  have hTb : ∀ g (z : Bp S), κ₂.blk U (T g) z ≤ b * B.a (B.j z) ^ p *
      ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ X), Real.exp (-(δ * B.d z y')) * κ₁.blk U g y' := by
    intro g z
    rw [ha]
    by_cases hz : z.1 ∈ X
    · exact le_of_le_of_eq (hT.2.2 g z hz) (by simp [B, retainedCompositionSetting, dB])
    · rw [hT.2.1 g z hz]
      have : 0 ≤ ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ X),
          Real.exp (-(δ * B.d z y')) * κ₁.blk U g y' :=
        Finset.sum_nonneg fun y' _ => mul_nonneg (Real.exp_pos _).le (hn g y')
      exact mul_nonneg (mul_nonneg hb (zpow_pos (vectorBlockSpacing_pos S _) _).le) this
  have hX := Composition.kinds_weighted B (fun g z => κ₁.blk U g z) (fun g z => κ₂.blk U g z) hn
    (Finset.univ.filter fun y' : Bp S => y'.1 ∈ X) T (p := p) hb hδ hS hτ hSL (summation_quarter hδ hr)
    hTb w hw.1 (fun z z' => by simpa [B, retainedCompositionSetting] using hw.2 z z')
    (fun z => by rw [ha]; exact hf z) y
  rw [ha] at hX
  simpa [B, retainedCompositionSetting] using hX

open Classical in
/-- **`eq:kinds-weighted` with the input bound on the reading set only**: the block bound sums over the points of
`X`, so the bound `ϖ(y')a_{j(y')}^{-τ}[f]_{y'} ≤ N` is needed for `y'.1 ∈ X` only. -/
theorem kinds_weighted_T_on {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] (κ₁ : ObjKind (N := N) (S := S) E₁) (κ₂ : ObjKind (N := N) (S := S) E₂)
    (U : Config N (SequenceAverages.N0 S)) (hn : ∀ f y, 0 ≤ κ₁.blk U f y) {T : E₁ → E₂}
    {X : Set (Site (SequenceAverages.N0 S))} {b : ℝ} {p : ℤ} {δ : ℝ} (hb : 0 ≤ b) (hδ : 0 < δ)
    (hT : HasBlockBound κ₁ κ₂ U T X b p δ) {Sx : ℝ} (hS : 0 ≤ Sx) {τ : ℤ} (hτ : |(τ : ℝ)| ≤ Sx)
    (hSL : 4 * Sx * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {w : Bp S → ℝ} (hw : landauWeightOfRate (δ / 2) w) {f : E₁} {Nb : ℝ} (hN : 0 ≤ Nb)
    (hf : ∀ y' : Bp S, y'.1 ∈ X → w y' * vectorBlockSpacing S y'.1 ^ (-τ) * κ₁.blk U f y' ≤ Nb) (y : Bp S) :
    w y * vectorBlockSpacing S y.1 ^ (-(τ + p)) * κ₂.blk U (T f) y ≤
      (S.L : ℝ) ^ Sx * (S.toContSeq).c1 (1 / 4) δ * b * Nb := by
  let B := retainedCompositionSetting S
  let nrm : E₁ → Bp S → ℝ := fun g z => if z.1 ∈ X then κ₁.blk U g z else 0
  have hn' : ∀ g z, 0 ≤ nrm g z := fun g z => by
    simp only [nrm]; split_ifs
    exacts [hn g z, le_rfl]
  have ha : ∀ z : Bp S, B.a (B.j z) = vectorBlockSpacing S z.1 := fun z => by
    simp only [B, Composition.Setting.a, retainedCompositionSetting, vectorBlockSpacing]
  have hTb : ∀ g (z : Bp S), κ₂.blk U (T g) z ≤ b * B.a (B.j z) ^ p *
      ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ X), Real.exp (-(δ * B.d z y')) * nrm g y' := by
    intro g z
    have hsum : ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ X), Real.exp (-(δ * B.d z y')) * nrm g y' =
        ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ X), Real.exp (-(δ * B.d z y')) * κ₁.blk U g y' :=
      Finset.sum_congr rfl fun y' hy' => by
        simp only [nrm, if_pos (Finset.mem_filter.mp hy').2]
    rw [hsum, ha]
    by_cases hz : z.1 ∈ X
    · exact le_of_le_of_eq (hT.2.2 g z hz) (by simp [B, retainedCompositionSetting, dB])
    · rw [hT.2.1 g z hz]
      have : 0 ≤ ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ X),
          Real.exp (-(δ * B.d z y')) * κ₁.blk U g y' :=
        Finset.sum_nonneg fun y' _ => mul_nonneg (Real.exp_pos _).le (hn g y')
      exact mul_nonneg (mul_nonneg hb (zpow_pos (vectorBlockSpacing_pos S _) _).le) this
  have hX := Composition.kinds_weighted B nrm (fun g z => κ₂.blk U g z) hn'
    (Finset.univ.filter fun y' : Bp S => y'.1 ∈ X) T (p := p) hb hδ hS hτ hSL (summation_quarter hδ hr)
    hTb w hw.1 (fun z z' => by simpa [B, retainedCompositionSetting] using hw.2 z z')
    (fun z => by
      rw [ha]
      simp only [nrm]
      split_ifs with hz
      · exact hf z hz
      · rw [mul_zero]; exact hN) y
  rw [ha] at hX
  simpa [B, retainedCompositionSetting] using hX

end WalkFamilies
end CoreLean

end
