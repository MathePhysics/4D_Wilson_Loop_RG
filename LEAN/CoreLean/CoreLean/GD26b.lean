module

public import CoreLean.GD26a

@[expose] public section

/-! # `lem:g-walks`: the constant of one direction is small for large `M_w`

The constant `gwDirConst` of one direction (`gw_dir_family`) has nine terms. Each term contains exactly one of the
constants `B_{D_κ}`, `B_𝒜`, `B_ℬ`, `B_E`, `B_{T5}` of the families which carry a factor `a₀`, so `gwDirConst` is
homogeneous of degree one in them (`gwDirConst_smul`) and `|a₀^{-1}|·gwDirConst` does not depend on `a₀`. Each term also
contains a factor which is small for large `M_w = L^{m_M}`: one of the constants of `𝒵^P_□`, `ρ₁`, `𝒵^ρ_□`, `𝒵^ρ'_□`,
`𝒵^u_□`, `𝒯⁵_□` (each at most a number depending on `L` divided by `M_w`), or `e^{-δM_w/(4L³)} ≤ 4L³/(δM_w)`,
`e^{-δM_w/(32L³)} ≤ 32L³/(δM_w)`. With the exponentials as parameters (`gwDirE`), `gwDirConst` is monotone in them,
and with every small factor of the form `n/M_w` it is `gwDirK/M_w` (`gwDirConst_le`).
* `gwDirE`, `gwDirConst_eq`, `gwDirE_mono`, `gwDirConst_smul`, `gwDirK`, `gwDirConst_le`, `gwDirK_congr`. -/

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SmallFieldDecay CompressedInverse WalkIdentities

/-- **`gwDirConst` with the two exponentials as parameters.** -/
def gwDirE (S : SeqDom) (RW : ℕ) (δ E1 E2 BDk BZP BC BW BGG BA BRho BGa BZR BZR2 BPG BQ1 BB BZU BE BI BT : ℝ) : ℝ :=
    (((S.toContSeq).c1 (1 / 4) (δ / 2) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (((S.toContSeq).c1 (1 / 4) (δ) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) ^ 3 * (BDk * BZP * BC * BW) * BGG)) +
      (((S.toContSeq).c1 (1 / 4) (δ / 2) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (((S.toContSeq).c1 (1 / 4) (δ) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) ^ 3 * (BA * BC * BRho * BW) * BGG)) +
      (((S.toContSeq).c1 (1 / 4) (δ / 2) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (((S.toContSeq).c1 (1 / 4) (δ) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) ^ 5 * (BA * BC * BW * BGa * BZR * BW) * BGG)) +
      (((S.toContSeq).c1 (1 / 4) (δ / 2) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (((S.toContSeq).c1 (1 / 4) (δ) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) ^ 4 * (BA * BC * BW * BZR2 * BW) * BGG)) +
      (((S.toContSeq).c1 (1 / 4) (δ / 4) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (E1 * (((S.toContSeq).c1 (1 / 4) (δ) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) ^ 5 * (BA * BC * BW * BPG * BQ1 * BW)) * BGG)) +
      (((S.toContSeq).c1 (1 / 4) (δ / 2) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (((S.toContSeq).c1 (1 / 4) (δ) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (BB * BPG) * BZU)) +
      (((S.toContSeq).c1 (1 / 4) (δ / 4) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (E2 * (((S.toContSeq).c1 (1 / 4) (δ) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) ^ 3 * (BE * BC * BW * BI)) * BGG)) +
      (((S.toContSeq).c1 (1 / 4) (δ / 4) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (E2 * (((S.toContSeq).c1 (1 / 4) (δ) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) ^ 3 * (BE * BC * BW * BI)) * BGG)) +
      BT

lemma gwDirConst_eq (S : SeqDom) (RW : ℕ) (δ BDk BZP BC BW BGG BA BRho BGa BZR BZR2 BPG BQ1 BB BZU BE BI BT : ℝ) :
    gwDirConst S RW δ BDk BZP BC BW BGG BA BRho BGa BZR BZR2 BPG BQ1 BB BZU BE BI BT =
      gwDirE S RW δ (Real.exp (-(δ * (1 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3) / 4))) (Real.exp (-(δ * (1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3) / 4))) BDk BZP BC BW BGG BA BRho BGa BZR BZR2 BPG BQ1 BB BZU BE BI BT := rfl

lemma gwDirE_mono (S : SeqDom) (RW : ℕ) {δ E1 E2 E1' E2' BDk BZP BC BW BGG BA BRho BGa BZR BZR2 BPG BQ1 BB BZU BE BI BT : ℝ}
    (hE1 : E1 ≤ E1') (hE2 : E2 ≤ E2') (h1 : 0 ≤ E1) (h2 : 0 ≤ E2)
    (hDk : 0 ≤ BDk) (hZP : 0 ≤ BZP) (hC : 0 ≤ BC) (hW : 0 ≤ BW) (hGG : 0 ≤ BGG) (hA : 0 ≤ BA) (hRho : 0 ≤ BRho)
    (hGa : 0 ≤ BGa) (hZR : 0 ≤ BZR) (hZR2 : 0 ≤ BZR2) (hPG : 0 ≤ BPG) (hQ1 : 0 ≤ BQ1) (hB : 0 ≤ BB) (hZU : 0 ≤ BZU)
    (hE : 0 ≤ BE) (hI : 0 ≤ BI) :
    gwDirE S RW δ E1 E2 BDk BZP BC BW BGG BA BRho BGa BZR BZR2 BPG BQ1 BB BZU BE BI BT ≤ gwDirE S RW δ E1' E2' BDk BZP BC BW BGG BA BRho BGa BZR BZR2 BPG BQ1 BB BZU BE BI BT := by
  have hc : ∀ α r, 0 ≤ (S.toContSeq).c1 α r := fun α r => c1_nonneg (S := S) α r
  have hN : 0 ≤ countN2 S.L RW := by unfold countN2; positivity
  have h1 := hc (1 / 4) δ
  have h2 := hc (1 / 4) (δ / 4)
  unfold gwDirE
  gcongr
  all_goals positivity

/-- **`gwDirE` is homogeneous of degree one** in the constants which carry `a₀`. -/
lemma gwDirE_smul (S : SeqDom) (RW : ℕ) (δ E1 E2 a BDk BZP BC BW BGG BA BRho BGa BZR BZR2 BPG BQ1 BB BZU BE BI BT : ℝ) :
    gwDirE S RW δ E1 E2 (a * BDk) BZP BC BW BGG (a * BA) BRho BGa BZR BZR2 BPG BQ1 (a * BB) BZU (a * BE) BI (a * BT) =
      a * gwDirE S RW δ E1 E2 BDk BZP BC BW BGG BA BRho BGa BZR BZR2 BPG BQ1 BB BZU BE BI BT := by
  unfold gwDirE
  ring

/-- **The constant of one direction with the small factors divided out.** -/
def gwDirK (S : SeqDom) (RW : ℕ) (δ BDk BZP BC BW BGG BA BRho BGa BZR BZR2 BPG BQ1 BB BZU BE BI BT : ℝ) : ℝ :=
  gwDirE S RW δ (4 * (S.L : ℝ) ^ 3 / δ) (32 * (S.L : ℝ) ^ 3 / δ) BDk BZP BC BW BGG BA BRho BGa BZR BZR2 BPG BQ1 BB BZU BE BI BT

/-- **`gwDirE` with every small factor divided by `X`** is `gwDirE` divided by `X`. -/
lemma gwDirE_div (S : SeqDom) (RW : ℕ) (δ E1 E2 X BDk BZP BC BW BGG BA BRho BGa BZR BZR2 BPG BQ1 BB BZU BE BI BT : ℝ) :
    gwDirE S RW δ (E1 / X) (E2 / X) BDk (BZP / X) BC BW BGG BA (BRho / X) BGa (BZR / X) (BZR2 / X) BPG BQ1 BB
      (BZU / X) BE BI (BT / X) = gwDirE S RW δ E1 E2 BDk BZP BC BW BGG BA BRho BGa BZR BZR2 BPG BQ1 BB BZU BE BI BT / X := by
  unfold gwDirE
  ring

/-- **The constant of one direction is at most `gwDirK/M_w`.** -/
lemma gwDirConst_le (S : SeqDom) (RW : ℕ) {δ BDk BZP BC BW BGG BA BRho BGa BZR BZR2 BPG BQ1 BB BZU BE BI BT : ℝ} (hδ : 0 < δ)
    (hDk : 0 ≤ BDk) (hZP : 0 ≤ BZP) (hC : 0 ≤ BC) (hW : 0 ≤ BW) (hGG : 0 ≤ BGG) (hA : 0 ≤ BA) (hRho : 0 ≤ BRho)
    (hGa : 0 ≤ BGa) (hZR : 0 ≤ BZR) (hZR2 : 0 ≤ BZR2) (hPG : 0 ≤ BPG) (hQ1 : 0 ≤ BQ1) (hB : 0 ≤ BB) (hZU : 0 ≤ BZU)
    (hE : 0 ≤ BE) (hI : 0 ≤ BI) :
    gwDirConst S RW δ BDk (BZP / (S.L : ℝ) ^ S.mM) BC BW BGG BA (BRho / (S.L : ℝ) ^ S.mM) BGa
      (BZR / (S.L : ℝ) ^ S.mM) (BZR2 / (S.L : ℝ) ^ S.mM) BPG BQ1 BB (BZU / (S.L : ℝ) ^ S.mM) BE BI
      (BT / (S.L : ℝ) ^ S.mM) ≤ gwDirK S RW δ BDk BZP BC BW BGG BA BRho BGa BZR BZR2 BPG BQ1 BB BZU BE BI BT / (S.L : ℝ) ^ S.mM := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hX : (0 : ℝ) < (S.L : ℝ) ^ S.mM := by positivity
  have hL3 : (0 : ℝ) < (S.L : ℝ) ^ 3 := by positivity
  have e1 : Real.exp (-(δ * (1 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3) / 4)) ≤
      4 * (S.L : ℝ) ^ 3 / δ / (S.L : ℝ) ^ S.mM := by
    have hy : 0 < δ * (1 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3) / 4 := by positivity
    refine (exp_neg_le_inv hy).trans (le_of_eq ?_)
    field_simp
  have e2 : Real.exp (-(δ * (1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3) / 4)) ≤
      32 * (S.L : ℝ) ^ 3 / δ / (S.L : ℝ) ^ S.mM := by
    have hy : 0 < δ * (1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3) / 4 := by positivity
    refine (exp_neg_le_inv hy).trans (le_of_eq ?_)
    field_simp
    ring
  rw [gwDirConst_eq]
  refine (gwDirE_mono S RW e1 e2 (Real.exp_pos _).le (Real.exp_pos _).le hDk (div_nonneg hZP hX.le) hC hW hGG hA
    (div_nonneg hRho hX.le) hGa (div_nonneg hZR hX.le) (div_nonneg hZR2 hX.le) hPG hQ1 hB (div_nonneg hZU hX.le) hE
    hI).trans (le_of_eq ?_)
  rw [gwDirE_div]
  rfl

/-- **`gwDirK` depends on the sequence through `L` only.** -/
lemma gwDirK_congr {S T : SeqDom} (h : S.L = T.L) (RW : ℕ) (δ BDk BZP BC BW BGG BA BRho BGa BZR BZR2 BPG BQ1 BB BZU BE BI BT : ℝ) :
    gwDirK S RW δ BDk BZP BC BW BGG BA BRho BGa BZR BZR2 BPG BQ1 BB BZU BE BI BT = gwDirK T RW δ BDk BZP BC BW BGG BA BRho BGa BZR BZR2 BPG BQ1 BB BZU BE BI BT := by
  unfold gwDirK gwDirE
  rw [CoreLean.SFBounds.c1_congr h, CoreLean.SFBounds.c1_congr h, CoreLean.SFBounds.c1_congr h, h]

end WalkFamilies
end CoreLean

end
