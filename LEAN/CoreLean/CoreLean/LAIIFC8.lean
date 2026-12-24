module

public import CoreLean.LR5
public import CoreLean.DT1
public import CoreLean.PermAvg
public import CoreLean.GridDetLoc1

@[expose] public section

/-! # The restriction of a representative of the space to the domain of a term

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the first two kinds": "The pair of `q`, restricted
to `X`, is a representative of `𝔘^c_j(X; ½α₀, ½α₁)`: […] for a representative of (ii) by Corollary
`cor:direct-terms`(iii), with `Z` in the place of `Y` and `λ = a_j/a_{n+1} ⩽ L^{−1}`, whose conditions `6λα'₀ ⩽ α₀` and
`2λα'₁ ⩽ α₁` are contained in `eq:localised-space-radii`." `direct_terms_iii_rep` is `direct_terms_iii` with the
representative named: the restriction of a representative `(U, A')` of `𝔘^c_{n+1}(Z; α'₀, α'₁)` to `X ⊂ Z` is represented
by `(U|_X, A'|_X)` (`restriction_finer`, `restriction_derived`), with the constants `(½α₀, ½α₁, ½α₀)` under
`6α'₀ ⩽ Lα₀`, `2α'₁ ⩽ Lα₁` (`eq:localised-space-radii`), since `λL ⩽ 1` for `j ⩽ n` (`lam_mul_L_le_one`).
* `lam_mul_L_le_one`, `direct_terms_iii_rep`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hG : G.LieInput}

omit [NeZero N] in
/-- `λL ⩽ 1` for `λ = a_j/a_{n+1}`, `j ⩽ n`. -/
lemma lam_mul_L_le_one (S : SeqDom) {j n : ℕ} (hjn : j ≤ n) :
    sp S.L S.k j / sp S.L S.k (n + 1) * (S.L : ℝ) ≤ 1 := by
  have hsn := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have ha0 : 0 < SequenceAverages.a0 S := eta_pos (k := S.k) S.Lpos
  rw [div_mul_eq_mul_div, div_le_one hsn, GridMaps.sp_eq_a0 (S := S) j, GridMaps.sp_eq_a0 (S := S) (n + 1)]
  have hp : ((S.L ^ j : ℕ) : ℝ) * (S.L : ℝ) ≤ ((S.L ^ (n + 1) : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, ← pow_succ]
    exact_mod_cast Nat.pow_le_pow_right S.Lpos (by omega)
  have e : ((S.L ^ j : ℕ) : ℝ) * SequenceAverages.a0 S * (S.L : ℝ) =
      ((S.L ^ j : ℕ) : ℝ) * (S.L : ℝ) * SequenceAverages.a0 S := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right hp ha0.le

/-- **`cor:direct-terms`(iii) with the representative named** (see the module documentation). -/
theorem direct_terms_iii_rep {Q : PairSetting hG S} {j n : ℕ} (hjn : j ≤ n) (hnk : n + 1 ≤ S.k)
    {X Y : Set (Tor (ellT S.L S.mT))} (hXY : X ⊆ Y) (hY : IsCubeUnion S (gridSide S (S.L ^ S.mM) (n + 1)) Y)
    {α₀ α₁ α₀' α₁' : ℝ} (hα₀' : 0 ≤ α₀') (hα₁' : 0 ≤ α₁') (h6 : 6 * α₀' ≤ S.L * α₀) (h2 : 2 * α₁' ≤ S.L * α₁)
    {q : PairOn (N := N) S Y} {U : SupportedConfig S (fineSet S Y) N} {A' : XBonds S Y → Mat}
    (hq : PairSpaceRep Q (n + 1) Y α₀' α₁' α₀' q U A') :
    PairSpaceRep Q j X (α₀ / 2) (α₁ / 2) (α₀ / 2) (restrictPairTo S Y X q) (restrictRealTo S Y X U)
      (restrictFormTo S Y X A') := by
  set lam := sp S.L S.k j / sp S.L S.k (n + 1) with hlam
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hsn := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have hlam0 : 0 ≤ lam := (div_pos hsj hsn).le
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hlamL : lam * (S.L : ℝ) ≤ 1 := lam_mul_L_le_one S hjn
  have hlam1 : lam ≤ 1 := by
    have : lam * 1 ≤ lam * (S.L : ℝ) := mul_le_mul_of_nonneg_left hL1 hlam0
    linarith only [this, hlamL]
  have hC := restriction_finer S hXY (Nat.lt_succ_of_le hjn) hnk hY hα₀' hq.conditions
  have hD := restriction_derived S hXY (Nat.le_succ_of_le hjn) hq.derived
  -- `λ² ⩽ 3λ`, `λα'₀ ⩽ 3λα'₀`
  have hsq : lam ^ 2 ≤ 3 * lam := by
    have : lam * lam ≤ lam * 1 := mul_le_mul_of_nonneg_left hlam1 hlam0
    rw [sq]; linarith only [this, hlam0]
  have hγ : lam ^ 2 * α₀' ≤ 3 * lam * α₀' := mul_le_mul_of_nonneg_right hsq hα₀'
  have hla : 0 ≤ lam * α₀' := mul_nonneg hlam0 hα₀'
  have hd : lam * α₀' ≤ 3 * lam * α₀' := by linarith only [hla]
  have hR : PairSpaceRep Q j X (3 * lam * α₀') (lam * α₁') (3 * lam * α₀') (restrictPairTo S Y X q)
      (restrictRealTo S Y X U) (restrictFormTo S Y X A') :=
    PairConditions.toRep ⟨hC.second_mem, hC.rep, hC.real_mem, hC.real_plaq, hC.real_boxes, hC.form_mem, hC.form_sup,
      hC.form_grad, hC.plaq_bound, isOfSize_mono hC.second_size hγ⟩ (hD.mono hd)
  -- `6λα'₀ ⩽ λLα₀ ⩽ α₀` and `2λα'₁ ⩽ α₁`
  have hα₀ : 0 ≤ α₀ := by
    have : 0 ≤ (S.L : ℝ) * α₀ := by linarith only [h6, hα₀']
    exact nonneg_of_mul_nonneg_right (by linarith only [this]) (by linarith only [hL1])
  have hα₁ : 0 ≤ α₁ := by
    have : 0 ≤ (S.L : ℝ) * α₁ := by linarith only [h2, hα₁']
    exact nonneg_of_mul_nonneg_right (by linarith only [this]) (by linarith only [hL1])
  have h6l : lam * (6 * α₀') ≤ lam * ((S.L : ℝ) * α₀) := mul_le_mul_of_nonneg_left h6 hlam0
  have h6r : lam * (S.L : ℝ) * α₀ ≤ 1 * α₀ := mul_le_mul_of_nonneg_right hlamL hα₀
  have h2l : lam * (2 * α₁') ≤ lam * ((S.L : ℝ) * α₁) := mul_le_mul_of_nonneg_left h2 hlam0
  have h2r : lam * (S.L : ℝ) * α₁ ≤ 1 * α₁ := mul_le_mul_of_nonneg_right hlamL hα₁
  have e6 : lam * (6 * α₀') = 2 * (3 * lam * α₀') := by ring
  have e6' : lam * ((S.L : ℝ) * α₀) = lam * (S.L : ℝ) * α₀ := by ring
  have e2 : lam * (2 * α₁') = 2 * (lam * α₁') := by ring
  have e2' : lam * ((S.L : ℝ) * α₁) = lam * (S.L : ℝ) * α₁ := by ring
  have h0 : 3 * lam * α₀' ≤ α₀ / 2 := by linarith only [h6l, h6r, e6, e6']
  have h1 : lam * α₁' ≤ α₁ / 2 := by linarith only [h2l, h2r, e2, e2']
  exact hR.mono h0 h1 h0

end RetainedSmallField
end CoreLean
