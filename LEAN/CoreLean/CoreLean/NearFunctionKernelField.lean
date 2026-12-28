module

public import CoreLean.NearFunctionKernel
public import CoreLean.NearFunctionArith2
public import CoreLean.NearFunctionArith4
public import CoreLean.NearFunctionSigma

@[expose] public section

/-! # The hypothesis (c) of `lem:near-cancellation` for the near function, with the constants of the lemma

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "(c): the torus kernel", "(c): the kernel on `ℤ⁴`",
"(c): the comparison": the kernel `K` on `ℤ⁴` has `‖K(z)‖ ⩽ K₀²Φ⁰e^{−δ|z|₁}` and the coefficient of `Φ_□` at two bonds
of `Q` is `K(x' − x) + ε(b, c)` with `|ε(b, c)| ⩽ ϑK₀²Φ⁰e^{−δ|x' − x|₁}`, for `K₀ = C₂₀/min{α₀, α₁}`,
`Φ⁰ = C_{nf}M^{p_{nf}}E₀`, `ϑ = C_{nf}M^{p_{nf}}(e^{−1/(16h)} + e^{−δℓ_r/(8a_j)})`.

`nf_kernel_field` takes, for the objects of `lem:near-function`: the comparison of `kernel_compare` (`hcmp`), the
coefficients `Π`, `Π^a` with their decay, isometries and moments (`prop:polarisation`, `lem:action-coefficient`), the
reference coefficient `β` (`|β − β(Π)| ⩽ C_*M⁶C₉e^{−ρℓ_r/(4a_j)}`), the bounds `|β| ⩽ C₉M⁶D_β`, `C₉ ⩽ c₉K₀²M⁴E₀`,
`Σ_iΦ⁰_i ⩽ e^{δR/4}Φ⁰`, `|Nβ|·1600(c₁₅min α)² ⩽ C_{nf}M^{10}E₀`, and a power `2^{k₃}` of the constants; and it gives the
kernel clause of `NCHyp`, by `torus_kernel_Z4`, `eta3_le`, `CK_H_le`, `E1_le`, `arith_kernel`, `nf_kernel_of`. -/

open Set Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages Polarisation RetainedNear
  VanishingMoments PairConcrete RetainedVariational StepCubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **The hypothesis (c) for the near function** (see the module documentation). -/
theorem nf_kernel_field {ι : Type*} [Fintype ι] (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {n : ℕ}
    (hnk : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hjn : j ≤ n)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT)
    (Wf : ι → (LBond (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) → G.lieCSubmodule hG) → ℂ)
    (P Pa : LBond (zoneT S Q univ j (hjn.trans hnk)) → LBond (zoneT S Q univ j (hjn.trans hnk)) → ℂ) (β : ℝ)
    {δ₆ δp δac Cs C₂₀K C₂₀ c₂₀ c₁₅K CS τ Cac Bd E₀ mn ℓr Cnf Sg C9 c9 Dβ : ℝ} {k₃ pnf : ℕ}
    (h₆ : 0 < δ₆) (hδp : 0 < δp) (hδac : 0 < δac) (hCs : 0 ≤ Cs) (hC₂₀K : 0 < C₂₀K) (hc₂₀ : 0 < c₂₀)
    (hKK : C₂₀K ≤ C₂₀) (hCS : 0 ≤ CS) (hτ : 0 ≤ τ) (hCac : 0 < Cac) (hBd : 0 ≤ Bd) (hE₀ : 0 < E₀) (hmn : 0 < mn)
    (hCnf1 : 1 ≤ Cnf) (hC9 : 0 ≤ C9) (hc9 : 0 ≤ c9) (hDβ : 0 ≤ Dβ) (hSg0 : 0 ≤ Sg)
    (hδM : 1 ≤ δ₆ * (S.L : ℝ) ^ S.mM) (hℓr : 32 * (ngR S n j * sp S.L S.k j) ≤ ℓr) (hℓrT : ℓr ≤ ellT S.L S.mT)
    (hPdec : ∀ b b' : LBond (zoneT S Q univ j (hjn.trans hnk)),
      ‖P b b'‖ ≤ C9 * Real.exp (-(min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4 * (dist b.val.2.1 b'.val.2.1 / sp S.L S.k j))))
    (hPadec : ∀ b b' : LBond (zoneT S Q univ j (hjn.trans hnk)),
      ‖Pa b b'‖ ≤ Cac * Real.exp (-(δac * ((∑ ν, dist (b.val.2.1 ν) (b'.val.2.1 ν)) / sp S.L S.k j))))
    (hPiso : ∀ (r : SignedPerm) {t : Site (SequenceAverages.N0 (zoneT S Q univ j (hjn.trans hnk)))}
      (ht : (zoneT S Q univ j (hjn.trans hnk)).ef t ∈ (zoneT S Q univ j (hjn.trans hnk)).TL j)
      (c c' : LBond (zoneT S Q univ j (hjn.trans hnk))),
      P (r.lbImg (zoneT S Q univ j (hjn.trans hnk)) (zone_isoData S Q (hjn.trans hnk) r ht) c)
        (r.lbImg (zoneT S Q univ j (hjn.trans hnk)) (zone_isoData S Q (hjn.trans hnk) r ht) c') =
        lbSign r (zoneT S Q univ j (hjn.trans hnk)) c * lbSign r (zoneT S Q univ j (hjn.trans hnk)) c' * P c c')
    (hPaiso : ∀ (r : SignedPerm) {t : Site (SequenceAverages.N0 (zoneT S Q univ j (hjn.trans hnk)))}
      (ht : (zoneT S Q univ j (hjn.trans hnk)).ef t ∈ (zoneT S Q univ j (hjn.trans hnk)).TL j)
      (c c' : LBond (zoneT S Q univ j (hjn.trans hnk))),
      Pa (r.lbImg (zoneT S Q univ j (hjn.trans hnk)) (zone_isoData S Q (hjn.trans hnk) r ht) c)
        (r.lbImg (zoneT S Q univ j (hjn.trans hnk)) (zone_isoData S Q (hjn.trans hnk) r ht) c') =
        lbSign r (zoneT S Q univ j (hjn.trans hnk)) c * lbSign r (zoneT S Q univ j (hjn.trans hnk)) c' * Pa c c')
    (hm0 : ∀ μ ν, ‖∑ x, polK S Q (hjn.trans hnk) P μ ν x‖ ≤
      6 * (51 * 5040 * (4 / (min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4)) ^ 7 *
        Real.exp (5 * (min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) / 2) * C9 *
        Real.exp (-((min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) * (nn (hS S) S.mT S.k j : ℕ) / 4))))
    (hm1 : ∀ μ ν κ, ‖∑ x, polK S Q (hjn.trans hnk) P μ ν x * (nc x κ : ℂ)‖ ≤
      6 * (51 * 5040 * (4 / (min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4)) ^ 7 *
        Real.exp (5 * (min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) / 2) * C9 *
        Real.exp (-((min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) * (nn (hS S) S.mT S.k j : ℕ) / 4))))
    (hm2 : ∀ μ ν κ l, ‖∑ x, polK S Q (hjn.trans hnk) P μ ν x * ((nc x κ : ℂ) * (nc x l : ℂ)) -
      (∑ x, polK S Q (hjn.trans hnk) P 1 2 x * ((nc x 1 : ℂ) * (nc x 2 : ℂ))) * (invTensor μ ν κ l : ℂ)‖ ≤
      6 * (51 * 5040 * (4 / (min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4)) ^ 7 *
        Real.exp (5 * (min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) / 2) * C9 *
        Real.exp (-((min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) * (nn (hS S) S.mT S.k j : ℕ) / 4))))
    (hPa0 : ∀ μ ν, ∑ x, polK S Q (hjn.trans hnk) Pa μ ν x = 0)
    (hPa1 : ∀ μ ν κ, ‖∑ x, polK S Q (hjn.trans hnk) Pa μ ν x * (nc x κ : ℂ)‖ ≤
      Cac * Real.exp (-(δac * (ellT S.L S.mT / (4 * sp S.L S.k j)))))
    (hPa2 : ∀ μ ν κ l, ‖∑ x, polK S Q (hjn.trans hnk) Pa μ ν x * ((nc x κ : ℂ) * (nc x l : ℂ)) - invTensor μ ν κ l‖ ≤
      Cac * Real.exp (-(δac * (ellT S.L S.mT / (4 * sp S.L S.k j)))))
    (hβP : ‖(β : ℂ) - ∑ x, polK S Q (hjn.trans hnk) P 1 2 x * ((nc x 1 : ℂ) * (nc x 2 : ℂ))‖ ≤
      Cs * ((S.L : ℝ) ^ S.mM) ^ 6 * C9 *
        Real.exp (-(min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) * (ℓr / (4 * sp S.L S.k j))))
    (hβle : |β| ≤ C9 * ((S.L : ℝ) ^ S.mM) ^ 6 * Dβ)
    (hC9le : C9 ≤ c9 * (C₂₀ / mn) ^ 2 * ((S.L : ℝ) ^ S.mM) ^ 4 * E₀)
    (hcmp : ∀ b b' : BondQ nq (ngR S n j), lpt b.1.1 ∈ RetainedNear.cube nq (ngR S n j) →
      ∃ ε : ℂ, (∀ X' Y' : G.lieCSubmodule hG,
        iteratedFDeriv ℂ 2 (Wsum Wf) 0
            ![Pi.single (nBond Q hnk k hjn hM b) X', Pi.single (nBond Q hnk k hjn hM b') Y'] =
          ((N : ℂ) * P (torusBond (nBond Q hnk k hjn hM b) rfl) (torusBond (nBond Q hnk k hjn hM b') rfl) -
            (((N : ℝ) * β : ℝ) : ℂ) * Pa (torusBond (nBond Q hnk k hjn hM b) rfl)
              (torusBond (nBond Q hnk k hjn hM b') rfl) + ε) * ntr ((X' : Mat) * (Y' : Mat))) ∧
        ‖ε‖ ≤ τ * ((C₂₀K / mn) ^ 2 * Sg * Real.exp (-δ₆ * ngR S n j) * (2 * CS + CS ^ 2) +
          (C₂₀K / mn) ^ 2 * Real.exp (3 / 2) * Bd *
            (2 / (1 - Real.exp (-(min δ₆ ((S.L : ℝ) ^ S.mM)⁻¹ / 4 / 4)))) ^ 4 * E₀ *
            (Real.exp (1 / 2) * Real.exp (-(min δ₆ ((S.L : ℝ) ^ S.mM)⁻¹ / 2) * (ngR S n j - 1))) +
          |(N : ℝ) * β| * (C₂₀K / mn) ^ 2 * (1600 * (c₁₅K * mn) ^ 2) * Real.exp (6 * δ₆) *
            Real.exp (-δ₆ * (ngR S n j - 1)) * (2 / (1 - Real.exp (-(δ₆ / 2 / 4)))) ^ 4))
    (hSgK : Sg ≤ Real.exp (nfRate δ₆ δp (δac / 4) ((S.L : ℝ) ^ S.mM) * ngR S n j / 4) *
      (Cnf * ((S.L : ℝ) ^ S.mM) ^ pnf * E₀))
    (hΦzK : |(N : ℝ) * β| * (1600 * (c₁₅K * mn) ^ 2) ≤ Cnf * ((S.L : ℝ) ^ S.mM) ^ 10 * E₀)
    (hk₃ : (N : ℝ) * (c9 + c9 * Dβ * Cac) +
        2 ^ 16 * 81 * Real.exp 1 *
          (4 * ((N : ℝ) * (6 * (51 * 5040 * (16 * (1 + 1 / δp)) ^ 7 * Real.exp (5 / 8) * c9) + c9 * Dβ * Cac +
            2 * (Cs * c9))) +
          32 * 5040 * (2 * (576 + 64 / δp + 1 / (δac / 4))) ^ 7 * Real.exp 1 * ((N : ℝ) * (c9 + c9 * Dβ * Cac))) +
        τ * (2 * CS + CS ^ 2) + τ * (Real.exp (5 / 2) * Bd * 34 ^ 4) +
        τ * (Real.exp (7 * δ₆) * (2 / (1 - Real.exp (-(δ₆ / 2 / 4)))) ^ 4) ≤ 2 ^ k₃)
    (hp : 20 + k₃ ≤ pnf) :
    ∃ K : Fin 4 → Fin 4 → Z4 → ℂ,
      (∀ μ ν z, ‖K μ ν z‖ ≤ (C₂₀ * c₂₀ / (c₂₀ * mn)) ^ 2 * (Cnf * ((S.L : ℝ) ^ S.mM) ^ pnf * E₀) *
        Real.exp (-nfRate δ₆ δp (δac / 4) ((S.L : ℝ) ^ S.mM) * n1 z)) ∧ (∀ μ ν, VanMom (K μ ν) 4) ∧
      ∃ ε : BondQ nq (ngR S n j) → BondQ nq (ngR S n j) → ℂ, ∀ b c : BondQ nq (ngR S n j),
        lpt b.1.1 ∈ RetainedNear.cube nq (ngR S n j) →
        (∀ X' Y' : G.lieCSubmodule hG, iteratedFDeriv ℂ 2 (Wsum Wf) 0
            ![Pi.single ((nearGraph k Q hnk hjn hM hℓ).bond b) X', Pi.single ((nearGraph k Q hnk hjn hM hℓ).bond c) Y'] =
          (K b.1.2 c.1.2 (c.1.1 - b.1.1) + ε b c) * ntr ((X' : Mat) * (Y' : Mat))) ∧
        ‖ε b c‖ ≤ Cnf * ((S.L : ℝ) ^ S.mM) ^ pnf * (Real.exp (-(1 / (16 * (sp S.L S.k j / sp S.L S.k n)))) +
            Real.exp (-(nfRate δ₆ δp (δac / 4) ((S.L : ℝ) ^ S.mM) * ℓr / (8 * sp S.L S.k j)))) *
          (C₂₀ * c₂₀ / (c₂₀ * mn)) ^ 2 * (Cnf * ((S.L : ℝ) ^ S.mM) ^ pnf * E₀) *
          Real.exp (-nfRate δ₆ δp (δac / 4) ((S.L : ℝ) ^ S.mM) * n1 (c.1.1 - b.1.1)) := by
  classical
  have hj : j ≤ S.k := hjn.trans hnk
  have hM54 := M_ge_54 hM
  have hM1 : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by linarith only [hM54]
  have hM2 : (2 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by linarith only [hM54]
  have hM0 : (0 : ℝ) < (S.L : ℝ) ^ S.mM := by linarith only [hM54]
  have hMi := inv_pos.2 hM0
  have hMR : (S.L : ℝ) ^ S.mM ≤ ngR S n j := by
    unfold ngR; exact pow_le_pow_right₀ (by exact_mod_cast S.Lpos) (by omega)
  have hR54 : 54 ≤ ngR S n j := hM54.trans hMR
  have hsp := sp_pos' (S := S) j
  have hnnR : ((nn (hS S) S.mT S.k j : ℕ) : ℝ) * sp S.L S.k j = ellT S.L S.mT := nn_mul_sp S hj
  have hn32 : 32 * ngR S n j ≤ ((nn (hS S) S.mT S.k j : ℕ) : ℝ) := by
    have h := hℓ
    rw [← hnnR] at h
    exact le_of_mul_le_mul_right (by linarith only [h]) hsp
  have hn4 : 4 ≤ nn (hS S) S.mT S.k j := by
    have : (4 : ℝ) ≤ ((nn (hS S) S.mT S.k j : ℕ) : ℝ) := by linarith only [hn32, hR54]
    exact_mod_cast this
  have hρ : 0 < min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4 := by have := lt_min hδp hMi; positivity
  -- the rate
  have hδ := nfRate_pos h₆ hδp (by positivity : 0 < δac / 4) hM0
  have hmin16 : nfRate δ₆ δp (δac / 4) ((S.L : ℝ) ^ S.mM) * 16 ≤ min δp ((S.L : ℝ) ^ S.mM)⁻¹ := by
    have h1 := nfRate_lep δ₆ δp (δac / 4) ((S.L : ℝ) ^ S.mM)
    have h2 := nfRate_leM δ₆ δp (δac / 4) ((S.L : ℝ) ^ S.mM)
    have e : 1 / (512 * (S.L : ℝ) ^ S.mM) = ((S.L : ℝ) ^ S.mM)⁻¹ / 512 := by ring
    rw [e] at h2
    exact le_min (by linarith only [h1, hδ]) (by linarith only [h2, hMi])
  have hδac4 := nfRate_leac δ₆ δp (δac / 4) ((S.L : ℝ) ^ S.mM)
  have hδK : nfRate δ₆ δp (δac / 4) ((S.L : ℝ) ^ S.mM) ≤ min (min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) δac / 4 := by
    have h4 : nfRate δ₆ δp (δac / 4) ((S.L : ℝ) ^ S.mM) * 4 ≤ min (min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) δac :=
      le_min (by linarith only [hmin16]) (by linarith only [hδac4, hδ])
    linarith only [h4]
  have hinv := inv_nfRate_le h₆ hδp (by positivity : (0 : ℝ) < δac / 4) hM1 hδM
  -- the kernel on `ℤ⁴`
  have he2 := (norm_nonneg _).trans (hm0 0 0)
  obtain ⟨K, hK0, hK1, hK2⟩ := torus_kernel_Z4 S Q (hjn.trans hnk) P Pa β hC9 hρ hCac.le hδac
    (eE := 6 * (51 * 5040 * (4 / (min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4)) ^ 7 *
        Real.exp (5 * (min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) / 2) * C9 *
        Real.exp (-((min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) * (nn (hS S) S.mT S.k j : ℕ) / 4))))
    (ea := Cac * Real.exp (-(δac * (ellT S.L S.mT / (4 * sp S.L S.k j)))))
    (er := Cs * ((S.L : ℝ) ^ S.mM) ^ 6 * C9 *
      Real.exp (-(min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) * (ℓr / (4 * sp S.L S.k j))))
    (le_trans (norm_nonneg _) (hm0 0 0)) (by positivity) (by positivity) hPdec hPadec hPiso hPaiso
    hm0 hm1 hm2 hPa0 hPa1 hPa2 hβP hn4
  -- `X = e^{−δℓ_r/(8a_j)}` and the exponentials of `η₃`
  have hℓr0 : 0 ≤ ℓr := le_trans (mul_nonneg (by norm_num) (mul_nonneg (by linarith only [hR54]) hsp.le)) hℓr
  have ht : ℓr / sp S.L S.k j ≤ ((nn (hS S) S.mT S.k j : ℕ) : ℝ) := by
    rw [div_le_iff₀ hsp, hnnR]; exact hℓrT
  have ht0 : 0 ≤ ℓr / sp S.L S.k j := div_nonneg hℓr0 hsp.le
  have hu0 : (0 : ℝ) ≤ ((nn (hS S) S.mT S.k j : ℕ) : ℝ) := Nat.cast_nonneg _
  have eX : nfRate δ₆ δp (δac / 4) ((S.L : ℝ) ^ S.mM) * ℓr / (8 * sp S.L S.k j) =
      nfRate δ₆ δp (δac / 4) ((S.L : ℝ) ^ S.mM) * (ℓr / sp S.L S.k j) / 8 := by
    field_simp
  have hX1 : Real.exp (-((min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) * ((nn (hS S) S.mT S.k j : ℕ) : ℝ) / 4)) ≤
      Real.exp (-(nfRate δ₆ δp (δac / 4) ((S.L : ℝ) ^ S.mM) * ℓr / (8 * sp S.L S.k j))) := by
    rw [eX]; apply Real.exp_le_exp.2
    nlinarith only [hmin16, ht, ht0, hu0, hδ]
  have hX2 : Real.exp (-(δac * (ellT S.L S.mT / (4 * sp S.L S.k j)))) ≤
      Real.exp (-(nfRate δ₆ δp (δac / 4) ((S.L : ℝ) ^ S.mM) * ℓr / (8 * sp S.L S.k j))) := by
    rw [eX, ← hnnR]; apply Real.exp_le_exp.2
    have e : ((nn (hS S) S.mT S.k j : ℕ) : ℝ) * sp S.L S.k j / (4 * sp S.L S.k j) =
        ((nn (hS S) S.mT S.k j : ℕ) : ℝ) / 4 := by field_simp
    rw [e]
    nlinarith only [hδac4, ht, ht0, hu0, hδ]
  have hX3 : Real.exp (-(min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) * (ℓr / (4 * sp S.L S.k j))) ≤
      Real.exp (-(nfRate δ₆ δp (δac / 4) ((S.L : ℝ) ^ S.mM) * ℓr / (8 * sp S.L S.k j))) := by
    rw [eX]; apply Real.exp_le_exp.2
    have e : ℓr / (4 * sp S.L S.k j) = ℓr / sp S.L S.k j / 4 := by field_simp
    rw [e]
    nlinarith only [hmin16, ht0, hδ]
  have hX4 : Real.exp (-(min (min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) δac / 4 * ((nn (hS S) S.mT S.k j : ℕ) : ℝ) / 4)) ≤
      Real.exp (-(nfRate δ₆ δp (δac / 4) ((S.L : ℝ) ^ S.mM) * ℓr / (8 * sp S.L S.k j))) := by
    rw [eX]; apply Real.exp_le_exp.2
    nlinarith only [hδK, ht, ht0, hu0, hδ]
  have hX0 : 0 ≤ Real.exp (-(nfRate δ₆ δp (δac / 4) ((S.L : ℝ) ^ S.mM) * ℓr / (8 * sp S.L S.k j))) :=
    (Real.exp_pos _).le
  have hX1' : Real.exp (-(nfRate δ₆ δp (δac / 4) ((S.L : ℝ) ^ S.mM) * ℓr / (8 * sp S.L S.k j))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by rw [eX]; have := mul_nonneg hδ.le ht0; linarith only [this])
  -- the rates of the kernel
  have hρ14 : min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4 ≤ 1 / 4 := by
    have := min_le_right δp ((S.L : ℝ) ^ S.mM)⁻¹
    have h1 : ((S.L : ℝ) ^ S.mM)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
    linarith only [this, h1]
  have hδK0 : 0 < min (min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) δac / 4 := lt_of_lt_of_le hδ hδK
  have hδK16 : min (min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) δac / 4 ≤ 1 / 16 := by
    have := min_le_left (min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) δac
    linarith only [this, hρ14]
  have h4ρ : 4 / (min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) ≤ 16 * (1 + 1 / δp) * (S.L : ℝ) ^ S.mM := by
    have hm := min_inv_ge hδp hM1
    have hb0 : 0 < 1 + 1 / δp := by positivity
    rw [div_le_iff₀ hρ]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < (1 + 1 / δp) * (S.L : ℝ) ^ S.mM)).1 hm
    nlinarith only [this]
  have h2δ : 2 / (min (min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) δac / 4) ≤
      2 * (576 + 64 / δp + 1 / (δac / 4)) * (S.L : ℝ) ^ S.mM := by
    calc 2 / (min (min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) δac / 4) ≤ 2 / nfRate δ₆ δp (δac / 4) ((S.L : ℝ) ^ S.mM) :=
          div_le_div_of_nonneg_left (by norm_num) hδ hδK
      _ = 2 * (1 / nfRate δ₆ δp (δac / 4) ((S.L : ℝ) ^ S.mM)) := by ring
      _ ≤ 2 * ((576 + 64 / δp + 1 / (δac / 4)) * (S.L : ℝ) ^ S.mM) := by linarith only [hinv]
      _ = _ := by ring
  have he12 : Real.exp (12 * (min (min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) δac / 4)) ≤ Real.exp 1 :=
    Real.exp_le_exp.2 (by linarith only [hδK16])
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hη := eta3_le (N := (N : ℝ)) (β := β) (M := (S.L : ℝ) ^ S.mM) hN0 hC9 hCac.le hCs
    hρ hρ14 hδK0 (by linarith only [hn32, hR54]) hX1 hX2 hX3 hX4
  have hCKH := CK_H_le hN0 hC9 hCac.le hCs hM1 hρ hδK0 hδK16 hc9 hE₀.le hDβ (by positivity) (by positivity)
    hC9le hβle h4ρ h2δ
  -- `E₁`
  have hΛF : 2 / (1 - Real.exp (-(min δ₆ ((S.L : ℝ) ^ S.mM)⁻¹ / 4 / 4))) ≤ 34 * (S.L : ℝ) ^ S.mM := by
    have hmin : min δ₆ ((S.L : ℝ) ^ S.mM)⁻¹ = ((S.L : ℝ) ^ S.mM)⁻¹ := by
      apply min_eq_right; rw [inv_eq_one_div, div_le_iff₀ hM0]; linarith only [hδM]
    rw [hmin]
    have e : (1 : ℝ) / (16 * (S.L : ℝ) ^ S.mM) = ((S.L : ℝ) ^ S.mM)⁻¹ / 4 / 4 := by ring
    have h := two_div_le_lin (B := 16) (x := ((S.L : ℝ) ^ S.mM)⁻¹ / 4 / 4) (by norm_num) hM1 e.le
    linarith only [h]
  have hΛF0 : 0 ≤ 2 / (1 - Real.exp (-(min δ₆ ((S.L : ℝ) ^ S.mM)⁻¹ / 4 / 4))) := by
    have hx : 0 < min δ₆ ((S.L : ℝ) ^ S.mM)⁻¹ / 4 / 4 := by
      have := lt_min h₆ hMi; positivity
    exact le_trans (div_nonneg (by norm_num) hx.le) (Cover.two_div_le_two_div_one_sub_exp hx)
  have hKK' : C₂₀K / mn ≤ C₂₀ / mn := div_le_div_of_nonneg_right hKK hmn.le
  have hE1 := E1_le (τ := τ) (Λa := 2 / (1 - Real.exp (-(δ₆ / 2 / 4)))) hτ (div_nonneg hC₂₀K.le hmn.le) hKK'
    hSg0 hSgK hM1 (by linarith only [hR54]) (nfRate_leM δ₆ δp (δac / 4) ((S.L : ℝ) ^ S.mM)) hδM hCS hBd hΛF0 hΛF
    hE₀.le (abs_nonneg _) (by positivity) hΦzK
  have hH0 : 0 ≤ 4 * ((N : ℝ) * (6 * (51 * 5040 * (4 / (min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4)) ^ 7 * Real.exp (5 / 8) *
      C9) + |β| * Cac + 2 * (Cs * ((S.L : ℝ) ^ S.mM) ^ 6 * C9))) +
      32 * 5040 * (2 / (min (min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) δac / 4)) ^ 7 *
        Real.exp (min (min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) δac / 4) *
        Real.exp (min (min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) δac / 4 / 2) * ((N : ℝ) * (C9 + |β| * Cac)) := by
    positivity
  have hAK := arith_kernel hM2 hE₀.le hCnf1 hX0 hX1' (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) hH0 hE1 hη hCKH.2 hCKH.1 he12 (Real.exp_pos _).le hk₃ hp
  have hKeq : C₂₀ * c₂₀ / (c₂₀ * mn) = C₂₀ / mn := by
    rw [mul_comm C₂₀ c₂₀, mul_div_mul_left _ _ hc₂₀.ne']
  obtain ⟨Kf, hKf, hKf0, εf, hεf⟩ := nf_kernel_of (Wf := Wf) S Q hnk k hjn hM hℓ P Pa β hPiso hPaiso
    (by positivity) hδ.le hδK hcmp K hK0 hK1 hK2 (Kb := (C₂₀ * c₂₀ / (c₂₀ * mn)) ^ 2 *
      (Cnf * ((S.L : ℝ) ^ S.mM) ^ pnf * E₀))
    (ϑb := Cnf * ((S.L : ℝ) ^ S.mM) ^ pnf * (Real.exp (-(1 / (16 * (sp S.L S.k j / sp S.L S.k n)))) +
          Real.exp (-(nfRate δ₆ δp (δac / 4) ((S.L : ℝ) ^ S.mM) * ℓr / (8 * sp S.L S.k j)))) *
      (C₂₀ * c₂₀ / (c₂₀ * mn)) ^ 2 * (Cnf * ((S.L : ℝ) ^ S.mM) ^ pnf * E₀))
    (by rw [hKeq]; exact hAK.1) (by positivity) (by rw [hKeq, ratio_h S hjn]; exact hAK.2)
  exact ⟨Kf, hKf, hKf0, εf, hεf⟩

end RetainedSmallField
end CoreLean

end
