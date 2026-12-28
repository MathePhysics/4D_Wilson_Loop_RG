module

public import CoreLean.NearPartBound
public import CoreLean.NearPartRaw

@[expose] public section

/-! # `lem:near-part-space`: the bound at one point

BALABAN_CORE.tex (`959793639893`), proof of `lem:near-part-space`, "Conclusion": "the three parts are at most
`C(1 + K₀)⁶M^{2p_nf+7}E₀α'₂h^{β_d}` for every `t ∈ [0, 1]`", with the exponent `2p_nf + 39` of FINDINGS F590.

`near_part_t`: `near_part_raw` with the bounds `jet_arith`, `rem_arith`, `far_arith`, `sum_Φx_le`, for the data
`B = B(t)`, `δB = δB(t)` of the numbers `C_d(α₂ + γ)` and `C_dα'₂` and the sizes `‖B‖ ⩽ K_s(α₂ + γ) ⩽ 1`,
`‖δB‖ ⩽ K_sα'₂`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet RetainedNear

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hG : G.LieInput}

omit [NeZero N] in
lemma norm_restrQ_le {q : P} {R : ℝ} {Ed : Type*} [Fintype Ed] (Γ : NCGraph q R Ed) (B : V hG Ed) :
    ‖restrQ Γ B‖ ≤ ‖B‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => by
    unfold restrQ; split_ifs
    · exact norm_le_pi_norm B c
    · rw [norm_zero]; exact norm_nonneg _

omit [NeZero N] in
lemma norm_sub_restrQ_le {q : P} {R : ℝ} {Ed : Type*} [Fintype Ed] (Γ : NCGraph q R Ed) (B : V hG Ed) :
    ‖B - restrQ Γ B‖ ≤ ‖B‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => by
    rw [Pi.sub_apply]
    unfold restrQ; split_ifs
    · rw [sub_self, norm_zero]; exact norm_nonneg _
    · rw [sub_zero]; exact norm_le_pi_norm B c

omit [NeZero N] in
/-- The norm of the lift of a function with values in `𝔤^c`. -/
lemma norm_liftGc_le {E : Type*} [Fintype E] (F : E → Mat) (hF : ∀ c, F c ∈ G.lieC) :
    ‖liftGc hG F‖ ≤ ‖F‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => by
    rw [← Submodule.norm_coe, liftGc_val hG (hF c)]; exact norm_le_pi_norm F c

/-- The sets of the terms lie in the cube of the side `16R` about `q`. -/
lemma nfX_sub_cube8 {n : ℕ} (hnk : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hjn : j ≤ n)
    (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT) (i : NFIdx S (hjn.trans hnk) n k) :
    nfX k i ⊆ RetainedNear.cube nq (8 * ngR S n j) := by
  rcases i with ⟨p, hp⟩ | ⟨z, hz⟩
  · rintro _ ⟨w, -, rfl⟩; exact npt_mem_cube8 k hℓ w
  · rintro _ ⟨w, -, rfl⟩; exact npt_mem_cube8 k hℓ w

open Classical in
/-- **The bound at one point** (see the module documentation). -/
theorem near_part_t (Q : PairSetting hG S) {n : ℕ} (hnk : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ}
    (hjn : j ≤ n) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT)
    (Wf : NFIdx S (hjn.trans hnk) n k → (LBond (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) → gc hG) → ℂ)
    (Φx : NFIdx S (hjn.trans hnk) n k → ℝ) (pnf : ℕ)
    {δ Cnc r CΦ Φ0 ϑ c₂₀ mm C₂₀ C₂₀' ρ δ₆ β Cd Ks Cnf A D E₀ M h α₂ α₂' γ : ℝ}
    (hNC : NCHyp hG (nearGraph (k := k) Q hnk hjn hM hℓ) δ r CΦ Φ0 ϑ (nfX k) Wf Φx)
    (hJ : JetCancellationBound.{0, 0} δ Cnc)
    (H4 : ∀ i, (∀ B, ‖restrictBonds (nearBonds (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) (nfXt S i)
          (gridSide S (S.L ^ S.mM) n / 2)) B‖ < 2 * c₂₀ * mm → ‖B‖ < 2 * ρ →
        AnalyticAt ℂ (Wf i) B ∧ ‖Wf i B‖ ≤ Φx i) ∧
      ∀ m, 1 ≤ m → m ≤ 5 → ∀ B,
        ‖restrictBonds (nearBonds (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) (nfXt S i)
          (gridSide S (S.L ^ S.mM) n / 2)) B‖ ≤ c₂₀ * mm → ‖B‖ ≤ ρ →
        ∀ (v : Fin m → LBond (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) → gc hG) (i₀ : Fin m),
          ‖iteratedFDeriv ℂ m (Wf i) B v‖ ≤ (C₂₀ / mm) ^ m * Φx i *
            Real.exp (-δ₆ * supportDist (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) (nfXt S i) j (v i₀)) *
            ∏ l, ‖v l‖)
    -- the numbers
    (hr : r = c₂₀ * mm) (hCΦ : CΦ = C₂₀' * c₂₀) (hc₂₀ : 0 < c₂₀) (hmm : 0 < mm) (hr1 : r ≤ 1) (hCΦ1 : 1 ≤ CΦ)
    (hC₂₀ : 0 < C₂₀) (hC₂₀' : C₂₀ ≤ C₂₀') (hρ : 0 < ρ) (hδ₆ : 0 < δ₆) (hδ0 : 0 < δ) (hδ₆δ : δ ≤ δ₆ / 64)
    (hM1 : 1 ≤ M) (hRh : ngR S n j * h = M) (hh0 : 0 < h) (hh1 : h ≤ 1) (hδ₆M : 1 ≤ δ₆ * M)
    (hCnc0 : 0 ≤ Cnc) (hCnc : Cnc ≤ A * (D * M) ^ 32) (hA : 0 ≤ A)
    (hΦ0 : Φ0 = Cnf * M ^ pnf * E₀) (hCnf : 0 < Cnf) (hE₀ : 0 < E₀) (hϑ0 : 0 ≤ ϑ)
    (hϑ : ϑ ≤ 2 * Cnf * M ^ pnf * Real.exp (-(1 / 32768 / h)))
    (he₁ : Real.exp (-δ * ngR S n j / 64) ≤ Real.exp (-(1 / 32768 / h)))
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hCd : 0 < Cd) (hKs : 0 ≤ Ks)
    -- the data
    (B dB : LBond (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) → gc hG)
    (hBQ : DataBounds (nearGraph (k := k) Q hnk hjn hM hℓ) h (Cd * (α₂ + γ)) β
      (restrQ (nearGraph (k := k) Q hnk hjn hM hℓ) B))
    (hdQ : DataBounds (nearGraph (k := k) Q hnk hjn hM hℓ) h (Cd * α₂') β
      (restrQ (nearGraph (k := k) Q hnk hjn hM hℓ) dB))
    (hvan : ∀ b : BondQ nq (ngR S n j), lpt b.1.1 ∉ RetainedNear.cube nq (ngR S n j) →
      restrQ (nearGraph (k := k) Q hnk hjn hM hℓ) dB ((nearGraph (k := k) Q hnk hjn hM hℓ).bond b) = 0)
    (hBn : ‖B‖ ≤ Ks * (α₂ + γ)) (hdBn : ‖dB‖ ≤ Ks * α₂') (hα₂' : 0 < α₂') (hα₂'α₂ : α₂' ≤ α₂) (hγ : 0 ≤ γ)
    (hs1 : Cd * (α₂ + γ) ≤ 1) (hs2 : Ks * (α₂ + γ) ≤ 1) (hs3 : Ks * (α₂ + γ) ≤ ρ)
    (hhα : h * (Cd * (α₂ + γ)) ≤ r / 2) :
    AnalyticAt ℂ (Wsum Wf) B ∧
      ‖fderiv ℂ (Wsum Wf) B dB‖ ≤
        (Cd * (41 * 2 ^ 24 * (A * D ^ 32 * Cnf * (1 + (2 * Cnf + 1) * (24 * 32768 ^ 4)) + Cnf)) +
          Cd * (2 ^ 13 * Cnf) + 4 * Real.exp (4 * δ₆) * Ks * Cnf) *
          (1 + C₂₀' / mm) ^ 6 * M ^ (2 * pnf + 39) * E₀ * α₂' * h ^ β := by
  have hr0 : 0 < r := by rw [hr]; positivity
  have hα0 : 0 < Cd * (α₂ + γ) := by have : 0 < α₂ := hα₂'.trans_le hα₂'α₂; positivity
  have hα'1 : Cd * α₂' ≤ 1 := by
    have : Cd * α₂' ≤ Cd * (α₂ + γ) := mul_le_mul_of_nonneg_left (by linarith) hCd.le
    linarith
  have hΦ0p : 0 < Φ0 := by rw [hΦ0]; positivity
  have hK : 0 ≤ C₂₀ / mm := by positivity
  have hrc : r ≤ c₂₀ * mm := hr.le
  have hBρ : ‖B‖ ≤ ρ := hBn.trans hs3
  obtain ⟨hanB, hraw⟩ := near_part_raw Q hnk k hjn hM hℓ Wf Φx hNC hJ hh0 hh1 hr0 hr1 hCΦ1 hΦ0p hϑ0 hα0 hs1
    (by positivity) hα'1 hβ0 hβ1 hhα (by positivity) hrc hρ hK hδ₆.le H4 B dB hBQ hdQ hvan hBρ
  refine ⟨hanB, hraw.trans ?_⟩
  -- `C_Φ/r = C'₂₀/m`
  have hu : CΦ / r = C₂₀' / mm := by rw [hCΦ, hr]; field_simp
  have hR0 : 0 ≤ ngR S n j := by linarith [ngR_ge_one S n j]
  have hCe : (0 : ℝ) ≤ 24 * 32768 ^ 4 := by positivity
  have hE : Real.exp (-(1 / 32768 / h)) ≤ 24 * 32768 ^ 4 * h ^ 4 := by
    have := NearPartBound.exp_neg_le_pow4 (c := 1 / 32768) (h := h) (by norm_num) hh0
    calc Real.exp (-(1 / 32768 / h)) ≤ 24 * (h / (1 / 32768)) ^ 4 := this
      _ = 24 * 32768 ^ 4 * h ^ 4 := by field_simp
  -- the jet
  have hJ1 := NearPartBound.jet_arith (M := M) (h := h) (R := ngR S n j) (α := Cd * (α₂ + γ)) (α' := Cd * α₂')
    (β := β) (r := r) (CΦ := CΦ) pnf (Cnc := Cnc) (Φ0 := Φ0) (ϑ := ϑ) (e₁ := Real.exp (-δ * ngR S n j / 64))
    (A := A) (D := D) (Cnf := Cnf) (E₀ := E₀) (E := Real.exp (-(1 / 32768 / h))) (Ce := 24 * 32768 ^ 4)
    hh0 hh1 hβ1 hM1 hRh hR0 hr0 hr1 hCΦ1 hα0 hs1 (by positivity) hCnc0 hCnc hA hΦ0 hCnf hE₀ hϑ0 hϑ
    (Real.exp_pos _).le he₁ hCe hE
  -- the remainder
  have hJ2 := NearPartBound.rem_arith (M := M) (h := h) (R := ngR S n j) (α := Cd * (α₂ + γ)) (α' := Cd * α₂')
    (β := β) (r := r) (CΦ := CΦ) pnf (Φ0 := Φ0) (Cnf := Cnf) (E₀ := E₀) hh0 hh1 hβ1 hM1 hRh hr0 hr1 hCΦ1 hα0.le hs1
    (by positivity) hΦ0 hCnf hE₀
  -- the far terms
  have hSΦ := NearPartBound.sum_Φx_le (R := ngR S n j) (δ := δ) (Φ0 := Φ0) hR0 hδ0.le (nfX k) Φx hNC.Φx_nonneg
    hNC.X_ne (nfX_sub_cube8 hnk k hjn hℓ) (hNC.sum1 nq (fun i => by simp [nq_apply]; positivity))
  have hdO : ‖dB - restrQ (nearGraph (k := k) Q hnk hjn hM hℓ) dB‖ ≤ Ks * α₂' :=
    (norm_sub_restrQ_le _ dB).trans hdBn
  have hbo : ‖B - restrQ (nearGraph (k := k) Q hnk hjn hM hℓ) B‖ ≤ 1 :=
    ((norm_sub_restrQ_le _ B).trans hBn).trans hs2
  have hdQn : ‖restrQ (nearGraph (k := k) Q hnk hjn hM hℓ) dB‖ ≤ Ks * α₂' := (norm_restrQ_le _ dB).trans hdBn
  have hKle : C₂₀ / mm ≤ CΦ / r := by rw [hu]; exact div_le_div_of_nonneg_right hC₂₀' hmm.le
  have hJ3 := NearPartBound.far_arith (M := M) (h := h) (R := ngR S n j) (α' := α₂') (β := β) (r := r) (CΦ := CΦ)
    pnf (Φ0 := Φ0) (Cnf := Cnf) (E₀ := E₀) (δ := δ) (δ₆ := δ₆) (K := C₂₀ / mm) (Ks := Ks)
    (a := ‖dB - restrQ (nearGraph (k := k) Q hnk hjn hM hℓ) dB‖)
    (b := ‖B - restrQ (nearGraph (k := k) Q hnk hjn hM hℓ) B‖)
    (c := ‖restrQ (nearGraph (k := k) Q hnk hjn hM hℓ) dB‖) (SΦ := ∑ i, Φx i)
    hh0 hh1 hβ1 hM1 hRh hr0 hr1 hCΦ1 hΦ0 hCnf hE₀ hδ0.le hδ₆δ hδ₆M hK hKle hKs hα₂'.le (norm_nonneg _) hdO
    (norm_nonneg _) hbo (norm_nonneg _) hdQn hSΦ hR0
  have e1 : Cd * (41 * 2 ^ 24 * (A * D ^ 32 * Cnf * (1 + (2 * Cnf + 1) * (24 * 32768 ^ 4)) + Cnf)) *
      (1 + C₂₀' / mm) ^ 6 * M ^ (2 * pnf + 39) * E₀ * α₂' * h ^ β =
      41 * 2 ^ 24 * (A * D ^ 32 * Cnf * (1 + (2 * Cnf + 1) * (24 * 32768 ^ 4)) + Cnf) * (1 + C₂₀' / mm) ^ 6 *
        M ^ (2 * pnf + 39) * E₀ * (Cd * α₂') * h ^ β := by ring
  have e2 : Cd * (2 ^ 13 * Cnf) * (1 + C₂₀' / mm) ^ 6 * M ^ (2 * pnf + 39) * E₀ * α₂' * h ^ β =
      2 ^ 13 * Cnf * (1 + C₂₀' / mm) ^ 6 * M ^ (2 * pnf + 39) * E₀ * (Cd * α₂') * h ^ β := by ring
  have e3 : (Cd * (41 * 2 ^ 24 * (A * D ^ 32 * Cnf * (1 + (2 * Cnf + 1) * (24 * 32768 ^ 4)) + Cnf)) +
      Cd * (2 ^ 13 * Cnf) + 4 * Real.exp (4 * δ₆) * Ks * Cnf) *
      (1 + C₂₀' / mm) ^ 6 * M ^ (2 * pnf + 39) * E₀ * α₂' * h ^ β =
      Cd * (41 * 2 ^ 24 * (A * D ^ 32 * Cnf * (1 + (2 * Cnf + 1) * (24 * 32768 ^ 4)) + Cnf)) *
        (1 + C₂₀' / mm) ^ 6 * M ^ (2 * pnf + 39) * E₀ * α₂' * h ^ β +
      Cd * (2 ^ 13 * Cnf) * (1 + C₂₀' / mm) ^ 6 * M ^ (2 * pnf + 39) * E₀ * α₂' * h ^ β +
      4 * Real.exp (4 * δ₆) * Ks * Cnf * (1 + C₂₀' / mm) ^ 6 * M ^ (2 * pnf + 39) * E₀ * α₂' * h ^ β := by ring
  rw [e3, e1, e2, ← hu]
  linarith [hJ1, hJ2, hJ3]

end RetainedSmallField
end CoreLean

end
