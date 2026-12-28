module

public import CoreLean.WalkUnitsHF
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.BlockFormDirichletStar
public import CoreLean.RetainedGaugeTruncation
public import CoreLean.LatticeExpCount
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Real.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:transposed-walks`(ii): the Hölder bound of `ζh_□G'_□h_□λ` in the frame

BALABAN_CORE.tex, proof of `lem:transposed-walks`(ii), the term of length `0` (l. 10140, (b), (C2)): in the frame of a
cube, `ζFλ = (ζh)G'(hλ)` with the source `hλ` supported in the block of `y'` and bounded by `Λ` (`|h| ≤ 1`), so the
Hölder bound of `holder_src` for `ζh` (with the Lipschitz bound of `h`, as in `holder_FD`) applies with `g = 0`.
* `holder_F`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SFLocal LocalLaplacian InteriorSchauder
  SmallFieldDecay SmallFieldCoercivity SequenceOperators CompressedInverse SFBounds

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable [NeZero N]

section Frame

variable {T : SeqDom} {X : Fin 4 → Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {η : ℝ} {ΩD : Set (Site (SequenceAverages.N0 T))} {δ : ℝ}

/-- **The Hölder bound of `ζh_□G'_□h_□λ` for a source supported in a block.** -/
theorem holder_F {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1) {m1 : ℝ}
    (hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1)
    (hhl : ∀ x x', |h x - h x'| ≤ m1 * Blocks.d1 x x')
    {y y' : Site (SequenceAverages.N0 T)} (hy' : y' ∈ detB T.toDomSeq) {lam : Site (SequenceAverages.N0 T) → Mat}
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hsupp : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → lam x' = 0)
    (hbd : ∀ x', hs (lam x') ≤ Λ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site (SequenceAverages.N0 T) → ℝ)
    {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hζs : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y →
      |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β) :
    Transports.holderNorm T.L ((T.toDomSeq).sc y) SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • FL T (cfgX X) W ΩD h lam x) ≤
      QV T N δ β (Zβ + Zi * m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y) Zi ((T.toDomSeq).sc y) *
          (Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3 * (Real.exp (-phiY T δ y' y) * M0 T (Csc T N) y' Λ 0)) := by
  have hRM1 : 1 ≤ T.R * T.L ^ T.mM := by have := Nat.one_le_pow T.mM T.L T.Lpos; nlinarith [T.one_le_R]
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 0 y).1
  have hL : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
  set aj := (T.L : ℝ) ^ (T.toDomSeq).sc y
  have haj : 0 < aj := by positivity
  -- the function `ζh`
  set ζ1 : Site (SequenceAverages.N0 T) → ℝ := fun x => ζ x * h x
  have hζ1s : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ1 x = 0 := fun x hx => by
    simp only [ζ1, hζs x hx, zero_mul]
  have hζ1b : ∀ x, |ζ1 x| ≤ Zi := fun x => by
    simp only [ζ1]; rw [abs_mul]
    nlinarith [hζb x, hh1 x, abs_nonneg (ζ x), abs_nonneg (h x)]
  have hζ1m : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ aj →
      |ζ1 x - ζ1 x'| ≤ (Zβ + Zi * m1 * aj) * ((Blocks.d1 x x' : ℝ) / aj) ^ β := fun x x' hd => by
    simp only [ζ1]
    have e : ζ x * h x - ζ x' * h x' = (ζ x - ζ x') * h x + ζ x' * (h x - h x') := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |ζ x - ζ x'| * |h x| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / aj) ^ β :=
      (mul_le_of_le_one_right (abs_nonneg _) (hh1 _)).trans (hζm x x' hd)
    have hdβ : (Blocks.d1 x x' : ℝ) ≤ aj * ((Blocks.d1 x x' : ℝ) / aj) ^ β :=
      le_mul_rpow_div (Nat.cast_nonneg _) haj hd hβ0 hβ1.le
    have h2 : |ζ x'| * |h x - h x'| ≤ Zi * (m1 * (aj * ((Blocks.d1 x x' : ℝ) / aj) ^ β)) :=
      mul_le_mul (hζb x') ((hhl x x').trans (mul_le_mul_of_nonneg_left hdβ hm10)) (abs_nonneg _) hZi
    nlinarith
  have hZ1 : 0 ≤ Zβ + Zi * m1 * aj := by positivity
  -- the source `hλ`
  set f : Site (SequenceAverages.N0 T) → Mat := hmul h lam with hfdef
  have hfs : ∀ x, x + 0 ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → f x = 0 := fun x hx => by
    rw [add_zero] at hx
    simp [hfdef, hmul, hsupp x hx]
  have hfb : ∀ x, hs (f x) ≤ Λ := fun x => (hs_hmul_le h hh1 lam x).trans (hbd x)
  have hsplit : (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • FL T (cfgX X) W ΩD h lam x) =
      (fun (_ : Unit) x => ((ζ1 x : ℝ) : ℂ) • Gp' T.toDomSeq (cfgX X) W ΩD (f + Ds1L a1 (cfgX X) 0) x) := by
    funext _ x
    rw [FL_apply, map_zero, add_zero]
    simp only [hmul, ζ1, hfdef]
    push_cast
    rw [mul_smul]
  rw [hsplit]
  refine holder_src H hy' (v := 0) (fun z => ?_) ?_ hΛ le_rfl hfs (fun μ x _ => rfl) hfb
    (fun μ x => by simp only [Pi.zero_apply, CoreLean.SupportCont.hs_zero]; rfl) hβ0 hβ1 ζ1 hZ1 hZi hζ1s hζ1b hζ1m
  · rw [add_zero, dinf_self'' T z]; omega
  · simp only [sub_zero, T.dF_self]; positivity

end Frame

end WalkLocal
end CoreLean

end
