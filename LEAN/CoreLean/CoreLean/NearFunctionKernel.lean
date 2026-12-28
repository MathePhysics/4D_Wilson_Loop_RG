module

public import CoreLean.NearKernelIdent
public import CoreLean.NearKernelTorusZ4

@[expose] public section

/-! # The hypothesis (c) of `lem:near-cancellation` for the near function

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, end of "(c): the comparison": "the coefficient of
`Φ_□` is `K_𝕋(x' − x) + ε₀(b, c)` … and `K_𝕋(x' − x) = K(x' − x) + Σ_γμ_γφ_γ(x' − x)` … This is
\eqref{eq:near-cancellation-kernel}".

`nf_kernel_of`: for a function `𝔚 = Σ_i𝔚_i` on the bonds of the layers of `𝐁_j(□₀)` whose second derivative at two
bonds `b`, `c` of `Q` with `x ∈ □` is `(NΠ(b̃, c̃) − NβΠ^a(b̃, c̃) + ε₀)ntr X'Y'`, `|ε₀| ⩽ E₁` (`kernel_compare`), and a
kernel `K` on `ℤ⁴` with vanishing moments which is the torus kernel `K_𝕋 = NΠ − NβΠ^a` at the representatives up to
`E₂e^{−δ_K|z|₁}` (`torus_kernel_Z4`): the coefficient is `K(x' − x) + ε(b, c)` with `|ε(b, c)| ⩽ ϑ_be^{−δ|x' − x|₁}`
whenever `E₁e^{20δR} + E₂ ⩽ ϑ_b` and `δ ⩽ δ_K`. The bonds `b̃`, `c̃` are those of the torus (`coeff_nBond`), and
`n(x' − x) = x' − x` since `|x' − x|_∞ ⩽ 5R` and `ℓ/a_j ⩾ 32R` (`nc_cast_small`).
* `nn_mul_sp`, `nc_cast_small`, `n1_sub_le`, `nf_kernel_of`. -/

open Set Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages Polarisation RetainedNear
  VanishingMoments PairConcrete RetainedVariational StepCubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `ℓ_𝕋 = n a_j` with `n` the number of the sites of `T^{(j)}` along a direction. -/
lemma nn_mul_sp (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) :
    ((nn (hS S) S.mT S.k j : ℕ) : ℝ) * sp S.L S.k j = ellT S.L S.mT := by
  rw [ell_eq_sp (S := S) hj]
  have e : nn (hS S) S.mT S.k j = 2 * S.L ^ (S.mT + S.k - j) := by
    rw [MultiscaleAverages.nn, ← L_eq]; congr 2; omega
  rw [e]; ring

/-- **The representative of a small difference is the difference.** -/
lemma nc_cast_small {n : ℕ} [NeZero n] (d : Fin 4 → ℤ) (hd : ∀ i, 2 * |(d i : ℝ)| < n) :
    nc (fun i => ((d i : ℤ) : ZMod n)) = d := by
  funext i
  unfold nc
  have h := hd i
  apply Blocks.valMinAbs_intCast
  · have : -(2 * |(d i : ℝ)|) ≤ 2 * (d i : ℝ) := by have := neg_abs_le (d i : ℝ); linarith
    have : (-(n : ℝ)) < 2 * (d i : ℝ) := by linarith
    exact_mod_cast this
  · have : 2 * (d i : ℝ) ≤ 2 * |(d i : ℝ)| := by have := le_abs_self (d i : ℝ); linarith
    have : 2 * (d i : ℝ) ≤ n := by linarith
    exact_mod_cast this

/-- `|c − b|₁ ⩽ 20R` and `|c − b|_∞ ⩽ 5R` for `b` in `□` and `c` in `Q`. -/
lemma n1_sub_le {R : ℝ} (b : BondQ nq R) (c : BondQ nq R) (hb : lpt b.1.1 ∈ RetainedNear.cube nq R) :
    (∀ i, |((c.1.1 - b.1.1) i : ℝ)| ≤ 5 * R) ∧ n1 (c.1.1 - b.1.1) ≤ 20 * R := by
  have hc := (inCube_bound c.2).1
  have hb' : ∀ i, |(b.1.1 i : ℝ) - 1 / 2| ≤ R := fun i => by simpa [lpt_apply, nq_apply] using hb i
  have hi : ∀ i, |((c.1.1 - b.1.1) i : ℝ)| ≤ 5 * R := fun i => by
    have e : ((c.1.1 - b.1.1) i : ℝ) = ((c.1.1 i : ℝ) - 1 / 2) - ((b.1.1 i : ℝ) - 1 / 2) := by
      simp only [Pi.sub_apply, Int.cast_sub]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith [hc i, hb' i]
  refine ⟨hi, ?_⟩
  unfold n1
  calc ∑ i, |((c.1.1 - b.1.1) i : ℝ)| ≤ ∑ _i : Fin 4, 5 * R := Finset.sum_le_sum fun i _ => hi i
    _ = 20 * R := by simp; ring

open Classical in
/-- **The hypothesis (c) of `lem:near-cancellation`** (see the module documentation). -/
theorem nf_kernel_of {ι : Type*} [Fintype ι] (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {n : ℕ}
    (hnk : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hjn : j ≤ n)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT)
    (Wf : ι → (LBond (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) → G.lieCSubmodule hG) → ℂ)
    (P Pa : LBond (zoneT S Q univ j (hjn.trans hnk)) → LBond (zoneT S Q univ j (hjn.trans hnk)) → ℂ) (β : ℝ)
    (hcE : ∀ (r : SignedPerm) {t : Site (SequenceAverages.N0 (zoneT S Q univ j (hjn.trans hnk)))}
      (ht : (zoneT S Q univ j (hjn.trans hnk)).ef t ∈ (zoneT S Q univ j (hjn.trans hnk)).TL j)
      (c c' : LBond (zoneT S Q univ j (hjn.trans hnk))),
      P (r.lbImg (zoneT S Q univ j (hjn.trans hnk)) (zone_isoData S Q (hjn.trans hnk) r ht) c)
        (r.lbImg (zoneT S Q univ j (hjn.trans hnk)) (zone_isoData S Q (hjn.trans hnk) r ht) c') =
        lbSign r (zoneT S Q univ j (hjn.trans hnk)) c * lbSign r (zoneT S Q univ j (hjn.trans hnk)) c' * P c c')
    (hca : ∀ (r : SignedPerm) {t : Site (SequenceAverages.N0 (zoneT S Q univ j (hjn.trans hnk)))}
      (ht : (zoneT S Q univ j (hjn.trans hnk)).ef t ∈ (zoneT S Q univ j (hjn.trans hnk)).TL j)
      (c c' : LBond (zoneT S Q univ j (hjn.trans hnk))),
      Pa (r.lbImg (zoneT S Q univ j (hjn.trans hnk)) (zone_isoData S Q (hjn.trans hnk) r ht) c)
        (r.lbImg (zoneT S Q univ j (hjn.trans hnk)) (zone_isoData S Q (hjn.trans hnk) r ht) c') =
        lbSign r (zoneT S Q univ j (hjn.trans hnk)) c * lbSign r (zoneT S Q univ j (hjn.trans hnk)) c' * Pa c c')
    {E₁ E₂ E₃ δ δK Kb ϑb : ℝ} (hE₁ : 0 ≤ E₁) (hδ : 0 ≤ δ) (hδK : δ ≤ δK)
    (hcmp : ∀ b b' : BondQ nq (ngR S n j), lpt b.1.1 ∈ RetainedNear.cube nq (ngR S n j) →
      ∃ ε : ℂ, (∀ X' Y' : G.lieCSubmodule hG,
        iteratedFDeriv ℂ 2 (Wsum Wf) 0
            ![Pi.single (nBond Q hnk k hjn hM b) X', Pi.single (nBond Q hnk k hjn hM b') Y'] =
          ((N : ℂ) * P (torusBond (nBond Q hnk k hjn hM b) rfl) (torusBond (nBond Q hnk k hjn hM b') rfl) -
            (((N : ℝ) * β : ℝ) : ℂ) * Pa (torusBond (nBond Q hnk k hjn hM b) rfl)
              (torusBond (nBond Q hnk k hjn hM b') rfl) + ε) * ntr ((X' : Mat) * (Y' : Mat))) ∧ ‖ε‖ ≤ E₁)
    (K : Fin 4 → Fin 4 → Z4 → ℂ) (hK0 : ∀ μ ν, VanMom (K μ ν) 4)
    (hK1 : ∀ μ ν z, ‖K μ ν z - ktilde (torusK S Q (hjn.trans hnk) P Pa β μ ν) z‖ ≤ E₂ * Real.exp (-δK * n1 z))
    (hK2 : ∀ μ ν z, ‖K μ ν z‖ ≤ E₃ * Real.exp (-δK * n1 z))
    (hE₃ : E₃ ≤ Kb) (hE₂ : 0 ≤ E₂) (hE : E₁ * Real.exp (δ * (20 * ngR S n j)) + E₂ ≤ ϑb) :
    ∃ K' : Fin 4 → Fin 4 → Z4 → ℂ, (∀ μ ν z, ‖K' μ ν z‖ ≤ Kb * Real.exp (-δ * n1 z)) ∧
      (∀ μ ν, VanMom (K' μ ν) 4) ∧
      ∃ ε : BondQ nq (ngR S n j) → BondQ nq (ngR S n j) → ℂ, ∀ b c : BondQ nq (ngR S n j),
        lpt b.1.1 ∈ RetainedNear.cube nq (ngR S n j) →
        (∀ X' Y' : G.lieCSubmodule hG, iteratedFDeriv ℂ 2 (Wsum Wf) 0
            ![Pi.single ((nearGraph k Q hnk hjn hM hℓ).bond b) X', Pi.single ((nearGraph k Q hnk hjn hM hℓ).bond c) Y'] =
          (K' b.1.2 c.1.2 (c.1.1 - b.1.1) + ε b c) * ntr ((X' : Mat) * (Y' : Mat))) ∧
        ‖ε b c‖ ≤ ϑb * Real.exp (-δ * n1 (c.1.1 - b.1.1)) := by
  classical
  have hj := hjn.trans hnk
  have hsp := sp_pos' (S := S) j
  have hR := ngR_ge_one S n j
  have hn32 : 32 * ngR S n j ≤ ((nn (hS S) S.mT S.k j : ℕ) : ℝ) := by
    rw [← nn_mul_sp S hj] at hℓ
    nlinarith
  have hexpK : ∀ z, Real.exp (-δK * n1 z) ≤ Real.exp (-δ * n1 z) := fun z =>
    Real.exp_le_exp.2 (by nlinarith [n1_nonneg z])
  have hE3 : 0 ≤ E₃ := by
    have h := (norm_nonneg _).trans (hK2 0 0 0)
    exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)
  refine ⟨K, fun μ ν z => (hK2 μ ν z).trans (mul_le_mul hE₃ (hexpK z) (Real.exp_pos _).le (hE3.trans hE₃)), hK0,
    fun b c => if h : lpt b.1.1 ∈ RetainedNear.cube nq (ngR S n j) then Classical.choose (hcmp b c h) +
      (ktilde (torusK S Q hj P Pa β b.1.2 c.1.2) (c.1.1 - b.1.1) - K b.1.2 c.1.2 (c.1.1 - b.1.1)) else 0,
    fun b c hb => ?_⟩
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hb)]
  obtain ⟨hid, hε⟩ := Classical.choose_spec (hcmp b c hb)
  generalize Classical.choose (hcmp b c hb) = ε₀ at hid hε ⊢
  have hnc : nc (fun i => ((c.1.1 i - b.1.1 i : ℤ) : ZMod (nn (hS S) S.mT S.k j))) = c.1.1 - b.1.1 :=
    nc_cast_small (c.1.1 - b.1.1) fun i => by have := (n1_sub_le b c hb).1 i; linarith
  have hkt : ktilde (torusK S Q hj P Pa β b.1.2 c.1.2) (c.1.1 - b.1.1) =
      torusK S Q hj P Pa β b.1.2 c.1.2 (fun i => ((c.1.1 i - b.1.1 i : ℤ) : ZMod (nn (hS S) S.mT S.k j))) := by
    have h := ktilde_nc (torusK S Q hj P Pa β b.1.2 c.1.2)
      (fun i => ((c.1.1 i - b.1.1 i : ℤ) : ZMod (nn (hS S) S.mT S.k j)))
    rw [hnc] at h; exact h
  have hcoef : (N : ℂ) * P (torusBond (nBond Q hnk k hjn hM b) rfl) (torusBond (nBond Q hnk k hjn hM c) rfl) -
      (((N : ℝ) * β : ℝ) : ℂ) * Pa (torusBond (nBond Q hnk k hjn hM b) rfl) (torusBond (nBond Q hnk k hjn hM c) rfl) =
      torusK S Q hj P Pa β b.1.2 c.1.2 (fun i => ((c.1.1 i - b.1.1 i : ℤ) : ZMod (nn (hS S) S.mT S.k j))) := by
    unfold torusK
    rw [coeff_nBond k Q hnk hjn hM P hcE b c, coeff_nBond k Q hnk hjn hM Pa hca b c]
    push_cast; ring
  refine ⟨fun X' Y' => ?_, ?_⟩
  · show iteratedFDeriv ℂ 2 (Wsum Wf) 0
        ![Pi.single (nBond Q hnk k hjn hM b) X', Pi.single (nBond Q hnk k hjn hM c) Y'] = _
    rw [hid X' Y', hcoef, ← hkt]
    ring
  · have hn1 := (n1_sub_le b c hb).2
    have h1 : E₁ ≤ E₁ * Real.exp (δ * (20 * ngR S n j)) * Real.exp (-δ * n1 (c.1.1 - b.1.1)) := by
      rw [mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_right hE₁ (Real.one_le_exp (by nlinarith))
    calc ‖ε₀ +
          (ktilde (torusK S Q hj P Pa β b.1.2 c.1.2) (c.1.1 - b.1.1) - K b.1.2 c.1.2 (c.1.1 - b.1.1))‖
        ≤ ‖ε₀‖ +
          ‖K b.1.2 c.1.2 (c.1.1 - b.1.1) - ktilde (torusK S Q hj P Pa β b.1.2 c.1.2) (c.1.1 - b.1.1)‖ := by
          rw [norm_sub_rev (K b.1.2 c.1.2 (c.1.1 - b.1.1))]; exact norm_add_le _ _
      _ ≤ E₁ * Real.exp (δ * (20 * ngR S n j)) * Real.exp (-δ * n1 (c.1.1 - b.1.1)) +
          E₂ * Real.exp (-δ * n1 (c.1.1 - b.1.1)) :=
          add_le_add (hε.trans h1) ((hK1 _ _ _).trans (mul_le_mul_of_nonneg_left (hexpK _) hE₂))
      _ = (E₁ * Real.exp (δ * (20 * ngR S n j)) + E₂) * Real.exp (-δ * n1 (c.1.1 - b.1.1)) := by ring
      _ ≤ ϑb * Real.exp (-δ * n1 (c.1.1 - b.1.1)) := mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le

end RetainedSmallField
end CoreLean

end
