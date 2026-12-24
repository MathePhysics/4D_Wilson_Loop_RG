/-
The kernel of `X = Q'(πG')^2Q'^*` on the data (BALABAN_CORE.tex, the proof of the statements of `thm:walks` on the block
inverse: "the operator `Q'G'^2Q'^*` has the block bound `(2^8c_ΣL^2B_{G'}^2, 4, ¼δ)`, by `lem:domain-difference`(i)
and `lem:composition`"), in the block-bound calculus on the points of `𝐁` with the spacing `a_{j(y)}` and the weighted
distance: from the block bound `(B_G, 2, ρ)` of `G'` on the sources, the pointwise bounds of `π`, `Q'`, `Q'^*`, and
`lem:distance`(ii) for the spacing (`pow_sc_le_dF`), with `2 log L/(RM) ≤ ¼ρ` and the summation at the rate `¼ρ`.

* `aB`, `dB`, `aB_pos`, `aB_up`, `aB_dn`, `dB_nonneg`, `aB_zpow_neg_four`, `X_BB`.
-/
module

public import CoreLean.BlockCalcDiag
public import CoreLean.WalkDataNorms

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds BlockCalc

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The spacing `a_{j(y)}` at a point of `𝐁`. -/
def aB (S : SeqDom) (y : Bp S) : ℝ := (S.L : ℝ) ^ (S.toDomSeq).sc y.1

/-- The weighted distance of two points of `𝐁`. -/
def dB (S : SeqDom) (y z : Bp S) : ℝ := S.dF y.1 z.1

lemma aB_pos (S : SeqDom) (y : Bp S) : 0 < aB S y := by
  have : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  unfold aB; positivity

/-- `lem:distance`(ii) for the spacing, up. -/
lemma aB_up (S : SeqDom) (y z : Bp S) :
    aB S z ≤ S.L * aB S y * Real.exp (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * dB S y z) :=
  (pow_sc_le_dF S y.1 z.1).1

/-- `lem:distance`(ii) for the spacing, down. -/
lemma aB_dn (S : SeqDom) (y z : Bp S) :
    (aB S z)⁻¹ ≤ S.L * (aB S y)⁻¹ * Real.exp (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * dB S y z) :=
  (pow_sc_le_dF S y.1 z.1).2

lemma dB_nonneg (S : SeqDom) (y z : Bp S) : 0 ≤ dB S y z := ENNReal.toReal_nonneg

/-- `a_{j(y)}^{-4} = (L^{4j(y)})⁻¹`. -/
lemma aB_zpow_neg_four (S : SeqDom) (y : Bp S) :
    aB S y ^ (-4 : ℤ) = ((S.L : ℝ) ^ (4 * (S.toDomSeq).sc y.1))⁻¹ := by
  unfold aB
  rw [zpow_neg, zpow_ofNat, ← pow_mul, mul_comm]

/-- **The kernel of `Q'(πG')^2Q'^*` on the data.** -/
theorem X_BB (S : SeqDom) (G' π Q Qs : (Site (SequenceAverages.N0 S) → Mat) → (Site (SequenceAverages.N0 S) → Mat))
    {BG ρ cπ cQ c : ℝ} (hBG : 0 ≤ BG) (hρ : 0 ≤ ρ) (hcπ : 0 ≤ cπ) (hcQ : 0 ≤ cQ) (hc : 0 ≤ c)
    (hG : BB (aB S) (dB S) G' (nrmB S) (nrmB S) Finset.univ Finset.univ BG 2 ρ)
    (hπ : ∀ v y, nrmB S (π v) y ≤ cπ * nrmB S v y)
    (hQ : ∀ g y, nrmD S (Q g) y ≤ cQ * nrmB S g y)
    (hQs : ∀ f y, nrmB S (Qs f) y ≤ 2 * nrmD S f y)
    (hε : 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ 1 / 2 * ρ / 2)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(1 / 2 * ρ / 2 * dB S y z)) ≤ c) :
    BB (aB S) (dB S) (Q ∘ ((π ∘ G') ∘ (π ∘ G')) ∘ Qs) (nrmD S) (nrmD S) Finset.univ Finset.univ
      (cQ * (c * (S.L : ℝ) ^ (2 : ℤ).natAbs * ((cπ * BG) * (cπ * BG)) * 2)) (2 + 2) ((1 - 1 / 2) * ρ) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hε0 : 0 ≤ Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg hL1) (by positivity)
  have hnB : ∀ (v : Site (SequenceAverages.N0 S) → Mat) y, 0 ≤ nrmB S v y := fun v y => nrmB_nonneg v y
  have hnD : ∀ (v : Site (SequenceAverages.N0 S) → Mat) y, 0 ≤ nrmD S v y := fun v y => nrmD_nonneg _ v y
  have hd0 : ∀ y, dB S y y = 0 := fun y => dF_self S y.1
  -- `πG'`
  have h1 : BB (aB S) (dB S) (π ∘ G') (nrmB S) (nrmB S) Finset.univ Finset.univ (cπ * BG) 2 ρ :=
    BB_diag_left hcπ hπ hG hnB
  -- `(πG')^2`
  have h2 := BB_comp (aB_pos S) (fun y z => dB_nonneg _ y z) (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0
    (aB_up S) (aB_dn S) hnB hnB (mul_nonneg hcπ hBG) (mul_nonneg hcπ hBG) hρ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) (by simpa using hε) hsum h1 h1
  -- `(πG')^2Q'^*`
  have h3 := BB_diag_right hd0 hnD hnB (by norm_num : (0 : ℝ) ≤ 2) h2 hQs (fun y _ => by
    have := aB_pos S y
    have : 0 ≤ c * (S.L : ℝ) ^ (2 : ℤ).natAbs * ((cπ * BG) * (cπ * BG)) := by positivity
    positivity)
  -- `Q'(πG')^2Q'^*`
  exact BB_diag_left hcQ hQ h3 hnD

end WalkLocal
end CoreLean

end
