import CoreLean.NearFunctionArith2
import CoreLean.NearFunctionSigma
import CoreLean.NearFunctionFields
import CoreLean.NearKernelCompare
import CoreLean.ActionCoefficient3
import CoreLean.NearFunctionA
import CoreLean.NearFunctionBnd
import CoreLean.NearFnSum2
import CoreLean.CoverConstants

/-! # `lem:near-function`

BALABAN_CORE.tex (`4ce7812bd99d`), `lem:near-function` and its proof.

The statement is that of the core for the coefficient `β` of `def:reference-coefficient`, which is defined for the
numbers `a₆`, `C₂₀`, `δ`, `C_t` of `prop:polarisation` and the number `C_*` (`IsRefCoefficient`); these numbers are
parameters of the statement, with the property `PolarisationProperty` that `prop_polarisation` gives them. With the
normalisation of `lem:action-coefficient` (`ntr`) the near function of the core is `nfW c 𝐄 (Nβ)` (F588). The rate is
`δ = min{δ₆/64, δ/64, 1/(512M), δ_ac}`, with `δ₆ = P₀.δ/2` and the rate `δ` of `prop:polarisation` (which is `δ₆` in the
core). The hypothesis `δ₆M ⩾ 1` is that of `def:block-size`, which the core's proof uses ("Since `δ₆M ⩾ 1` by
Definition `def:block-size`"). -/

open Set Metric Filter Topology
open scoped Matrix.Norms.L2Operator Nat

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages BlockFormDirichlet WalkLocal StepCubes RetainedNear
  VanishingMoments Polarisation

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`lem:near-function`**, the hypotheses (a), (b), (c) of `lem:near-cancellation` for `Φ_□`. -/
theorem near_function_hyp (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (hsimple : SimpleLie hG) {a₆p C₂₀p δp Ct Cs : ℝ} (ha₆p : 0 < a₆p) (hC₂₀p : 0 < C₂₀p) (hδp : 0 < δp)
    (hCt : 0 < Ct) (hCs : 1 ≤ Cs) (hPol : Cover.PolarisationProperty G hG R₀ P₀ a₆p C₂₀p δp Ct) :
    ∃ (Cnf : ℝ) (pnf : ℕ) (a₆ c₂₀ C₂₀ δac : ℝ), 0 < Cnf ∧ 0 < a₆ ∧ 0 < c₂₀ ∧ 0 < C₂₀ ∧ 0 < δac ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
    ∀ (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM), Q.βd ≤ Q.P.βb →
    ∀ {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ n)
      (c : ZoneChart S Q (cube0 S n k) j (hjn.trans (by omega)))
      (c_u : ZoneChart S Q univ j (hjn.trans (by omega))),
      1 ≤ P₀.δ / 2 * (S.L : ℝ) ^ S.mM →
    ∀ (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT),
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ → 0 < E₀ →
      2 ^ 9 * (6 * Real.log 2 + 1) + 3 ≤ κ →
    ∀ (T : RegularTerms (S := S) Q j α₀ α₁ E₀ κ) (β ℓr : ℝ),
      Cover.IsRefCoefficient a₆p C₂₀p δp Ct Cs S Q (hjn.trans (by omega)) c_u T β ℓr →
      32 * (ngR S n j * sp S.L S.k j) ≤ ℓr →
      NCHyp hG (nearGraph k Q (by omega) hjn hM hℓ)
        (nfRate (P₀.δ / 2) δp δac ((S.L : ℝ) ^ S.mM)) (c₂₀ * min α₀ α₁) (C₂₀ * c₂₀)
        (Cnf * ((S.L : ℝ) ^ S.mM) ^ pnf * E₀)
        (Cnf * ((S.L : ℝ) ^ S.mM) ^ pnf * (Real.exp (-(1 / (16 * (sp S.L S.k j / sp S.L S.k n)))) +
          Real.exp (-(nfRate (P₀.δ / 2) δp δac ((S.L : ℝ) ^ S.mM) * ℓr / (8 * sp S.L S.k j)))))
        (nfX k) (nfW c T.E ((N : ℝ) * β)) (nfPhi E₀ κ (Cnf * ((S.L : ℝ) ^ S.mM) ^ 10 * E₀)) := by
  classical
  obtain ⟨a₆K, c₁₅K, c₂₀K, C₂₀K, CS, τ, ha₆K, hc₁₅K, hc₂₀K, hC₂₀K, hCS, hτ, hKC⟩ :=
    kernel_compare G hG hGc hconn R₀ P₀ hP₀ hsimple
  obtain ⟨a₁, c₁, c₂₀₁, C₁, ha₁, hc₁, hc₂₀₁, hC₁, hNT⟩ := nf_terms G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₂, c₂, ci, ha₂, hc₂, hci, hINV⟩ := nf_inv G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨Cac, δac, hCac, hδac, hδac1, hAC⟩ := action_coefficient G hG hGc hconn R₀ P₀ hP₀ hsimple
  have hP₀δ : 0 < P₀.δ := P₀.δ_pos
  -- the constants
  obtain ⟨c₁₅, hc₁₅d⟩ : ∃ x : ℝ, x = max c₁₅K (max c₁ c₂) := ⟨_, rfl⟩
  have hc₁₅ : 0 < c₁₅ := by rw [hc₁₅d]; exact lt_max_of_lt_left hc₁₅K
  generalize hBdd : ((2 : ℝ) ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) = Bd at hKC
  have hBd : (0 : ℝ) ≤ Bd := by rw [← hBdd]; positivity
  -- the numbers of the arithmetic, which depend on `L`, `G`, `β_d` (and the parameters of `prop:polarisation`)
  have hb0 : 0 < 1 + 1 / δp := by positivity
  have hP₀δ' : 0 < P₀.δ / 2 := by positivity
  have hΛa0 : 0 ≤ (2 / (1 - Real.exp (-(P₀.δ / 2 / 2 / 4)))) ^ 4 := by positivity
  obtain ⟨k₁, hk₁⟩ := exists_pow_two_ge
    (9 ^ 16 * (16 ! : ℝ) * Real.exp 5 * Bd *
        (2 + 2 * (256 * (576 + 64 / δp + 1 / (δac / 4)))) ^ 4 +
      44 ^ 16 * Real.exp 1 * (2 + 2 * (256 * (576 + 64 / δp + 1 / (δac / 4)))) ^ 4)
  obtain ⟨k₂, hk₂⟩ := exists_pow_two_ge
    (Real.exp 2 * (9 ^ 16 * (16 ! : ℝ) * Real.exp 5 * Bd *
        (2 + 2 * (256 * (576 + 64 / δp + 1 / (δac / 4)))) ^ 4))
  obtain ⟨k₃, hk₃⟩ := exists_pow_two_ge
    ((N : ℝ) * (Ct * Real.exp (3 / 2) * Bd * (2 + 2 * (8 * (1 + 1 / δp))) ^ 4 +
          Ct * Real.exp (3 / 2) * Bd * (2 + 2 * (8 * (1 + 1 / δp))) ^ 4 *
            (Cs + (16 * (1 + 1 / δp)) ^ 2 * (2 + 2 * (32 * (1 + 1 / δp))) ^ 4) * Cac) +
        2 ^ 16 * 81 * Real.exp 1 *
          (4 * ((N : ℝ) * (6 * (51 * 5040 * (16 * (1 + 1 / δp)) ^ 7 * Real.exp (5 / 8) *
              (Ct * Real.exp (3 / 2) * Bd * (2 + 2 * (8 * (1 + 1 / δp))) ^ 4)) +
            Ct * Real.exp (3 / 2) * Bd * (2 + 2 * (8 * (1 + 1 / δp))) ^ 4 *
              (Cs + (16 * (1 + 1 / δp)) ^ 2 * (2 + 2 * (32 * (1 + 1 / δp))) ^ 4) * Cac +
            2 * (Cs * (Ct * Real.exp (3 / 2) * Bd * (2 + 2 * (8 * (1 + 1 / δp))) ^ 4)))) +
          32 * 5040 * (2 * (576 + 64 / δp + 1 / (δac / 4))) ^ 7 * Real.exp 1 *
            ((N : ℝ) * (Ct * Real.exp (3 / 2) * Bd * (2 + 2 * (8 * (1 + 1 / δp))) ^ 4 +
              Ct * Real.exp (3 / 2) * Bd * (2 + 2 * (8 * (1 + 1 / δp))) ^ 4 *
                (Cs + (16 * (1 + 1 / δp)) ^ 2 * (2 + 2 * (32 * (1 + 1 / δp))) ^ 4) * Cac))) +
        τ * (2 * CS + CS ^ 2) + τ * (Real.exp (5 / 2) * Bd * 34 ^ 4) +
        τ * (Real.exp (7 * (P₀.δ / 2)) * (2 / (1 - Real.exp (-(P₀.δ / 2 / 2 / 4)))) ^ 4))
  have hpow : ∀ {D : ℝ} {kk : ℕ}, D ≤ 2 ^ kk → kk ≤ k₁ + k₂ + k₃ → D ≤ 2 ^ (k₁ + k₂ + k₃) := fun hD hkk =>
    hD.trans (pow_le_pow_right₀ (by norm_num) hkk)
  obtain ⟨Cnf, hCnfd⟩ : ∃ x : ℝ, x = max 1 ((N : ℝ) * Ct * C₂₀p ^ 2 * Real.exp (3 / 2) *
      Bd * (2 + 2 * (8 * (1 + 1 / δp))) ^ 4 *
      (Cs + (16 * (1 + 1 / δp)) ^ 2 * (2 + 2 * (32 * (1 + 1 / δp))) ^ 4) * 1600 * c₁₅ ^ 2) := ⟨_, rfl⟩
  have hCnf1 : 1 ≤ Cnf := by rw [hCnfd]; exact le_max_left _ _
  have hCnfβ : (N : ℝ) * Ct * C₂₀p ^ 2 * Real.exp (3 / 2) *
      Bd * (2 + 2 * (8 * (1 + 1 / δp))) ^ 4 *
      (Cs + (16 * (1 + 1 / δp)) ^ 2 * (2 + 2 * (32 * (1 + 1 / δp))) ^ 4) * 1600 * c₁₅ ^ 2 ≤ Cnf := by
    rw [hCnfd]; exact le_max_right _ _
  obtain ⟨pnf, hpnf⟩ : ∃ p : ℕ, p = 40 + (k₁ + k₂ + k₃) := ⟨_, rfl⟩
  obtain ⟨c₂₀, hc₂₀d⟩ : ∃ x : ℝ, x = min c₂₀₁ (32 * ci) := ⟨_, rfl⟩
  obtain ⟨C₂₀, hC₂₀d⟩ : ∃ x : ℝ, x = max (max C₂₀K C₁) C₂₀p := ⟨_, rfl⟩
  have hc₂₀ : 0 < c₂₀ := by rw [hc₂₀d]; exact lt_min hc₂₀₁ (by positivity)
  have hC₂₀ : 0 < C₂₀ := by rw [hC₂₀d]; exact lt_max_of_lt_right hC₂₀p
  refine ⟨Cnf, pnf, min (min (min a₆K a₁) (min a₂ a₆p)) (1 / (32 * c₁₅)), c₂₀, C₂₀, δac / 4, by linarith,
    lt_min (lt_min (lt_min ha₆K ha₁) (lt_min ha₂ ha₆p)) (by positivity), hc₂₀, hC₂₀, by positivity, ?_⟩
  intro S Q hSL hSame hϱ hM hβd n hn k j hj1 hjn c c_u hδM hℓ α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a hE₀ hκ T β ℓr hRef hℓr
  have hnk : n ≤ S.k := by omega
  have hj : j ≤ S.k := hjn.trans hnk
  -- the numbers of the setting
  have hM54 := M_ge_54 hM
  have hMR : (S.L : ℝ) ^ S.mM ≤ ngR S n j := by
    unfold ngR; exact pow_le_pow_right₀ (by exact_mod_cast S.Lpos) (by omega)
  have hR54 : 54 ≤ ngR S n j := hM54.trans hMR
  have hsp := sp_pos' (S := S) j
  set mn := min α₀ α₁ with hmn
  have hmn0 : 0 < mn := lt_min hα₀ hα₁
  have hA : ∀ x, x ≤ min (min (min a₆K a₁) (min a₂ a₆p)) (1 / (32 * c₁₅)) →
      x ≤ a₆K ∧ x ≤ a₁ ∧ x ≤ a₂ ∧ x ≤ a₆p ∧ x ≤ 1 / (32 * c₁₅) := fun x hx =>
    ⟨hx.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
      hx.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))),
      hx.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      hx.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))),
      hx.trans (min_le_right _ _)⟩
  obtain ⟨hα₀K, hα₀1, hα₀2, hα₀p, hα₀c⟩ := hA α₀ hα₀a
  obtain ⟨hα₁K, hα₁1, hα₁2, hα₁p, hα₁c⟩ := hA α₁ hα₁a
  have hc32 : c₁₅ * mn ≤ 1 / 32 := by
    have h := (min_le_left α₀ α₁).trans hα₀c
    rw [le_div_iff₀ (by positivity)] at h
    have e : c₁₅ * mn = mn * (32 * c₁₅) / 32 := by ring
    rw [e]; linarith only [h]
  have h32 : ∀ c', c' ≤ c₁₅ → c' * mn ≤ 1 / 32 := fun c' hc' =>
    (mul_le_mul_of_nonneg_right hc' hmn0.le).trans hc32
  have hc1m : c₁ ≤ c₁₅ := by rw [hc₁₅d]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hc2m : c₂ ≤ c₁₅ := by rw [hc₁₅d]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hcKm : c₁₅K ≤ c₁₅ := by rw [hc₁₅d]; exact le_max_left _ _
  -- the polarisation and the action coefficient of the torus
  obtain ⟨P, hPexp, -, hPdec, -, hPiso, -, hPmom⟩ := hPol S Q hSL hSame hϱ hM hβd hj1 hj c_u hα₀ hα₁ hE₀
    (by linarith) T
  rw [hBdd] at hPdec hPmom
  obtain ⟨-, Pa, hPaexp, -, -, -, hPaiso, hPadec, hPa0, hPa1, hPa2, -⟩ := hAC S Q hSL hSame hϱ hM hβd hj1 hj c_u
  have hmp : min (min α₀ a₆p) (min α₁ a₆p) = mn := by rw [min_eq_left hα₀p, min_eq_left hα₁p]
  have hM1 : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by linarith
  have hρ : 0 < min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4 := by
    have := lt_min hδp (inv_pos.2 (by linarith : (0 : ℝ) < (S.L : ℝ) ^ S.mM)); positivity
  -- `C₉` and `|β|`
  have hC9 : 0 ≤ Ct * ((C₂₀p / min (min α₀ a₆p) (min α₁ a₆p)) ^ 2 * Real.exp (3 / 2) *
      Bd *
      (2 / (1 - Real.exp (-(min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 2 / 4)))) ^ 4 * E₀) := by
    have h := (norm_nonneg _).trans (hPdec (zoneBond S Q hj 0 0) (zoneBond S Q hj 0 0))
    exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)
  have hβP := (hRef.2 P hPexp)
  unfold Cover.polC9 at hβP
  rw [hBdd] at hβP
  have hpb := polBeta_le S Q hj P hC9 hρ fun b b' => by rw [← neg_mul]; exact hPdec b b'
  have hβle := beta_le_poly hC9 (by linarith) hδp hM1
    (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hρ.le)
      (div_nonneg (le_trans (mul_nonneg (by norm_num) (mul_nonneg (by linarith only [hR54]) hsp.le)) hℓr)
        (by positivity)))) hβP hpb
  have hC9le := C9_le (Kp := C₂₀p / min (min α₀ a₆p) (min α₁ a₆p)) hCt.le hE₀.le hBd hδp hM1
  rw [hmp] at hC9le hβle hC9
  -- the kernel of the torus and the kernel on `ℤ⁴`
  have hn32 : 32 * ngR S n j ≤ ((nn (hS S) S.mT S.k j : ℕ) : ℝ) := by
    have h := hℓ
    rw [← nn_mul_sp S hj] at h
    exact le_of_mul_le_mul_right (by linarith only [h]) hsp
  have hn4 : 4 ≤ nn (hS S) S.mT S.k j := by
    have : (4 : ℝ) ≤ ((nn (hS S) S.mT S.k j : ℕ) : ℝ) := by linarith only [hn32, hR54]
    exact_mod_cast this
  obtain ⟨hm0, hm1, hm2⟩ := hPmom
  rw [hmp] at hm0 hm1 hm2 hβP
  have he2 := (norm_nonneg _).trans (hm0 0 0)
  have h26 : ∀ x : ℝ, 0 ≤ 2 * x → 2 * x ≤ 6 * x := fun x hx => by linarith
  obtain ⟨K, hK0, hK1, hK2⟩ := torus_kernel_Z4 S Q hj P Pa β hC9 hρ hCac.le hδac
    (eE := 6 * (51 * 5040 * (4 / (min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4)) ^ 7 *
            Real.exp (5 * (min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) / 2) *
            (Ct * ((C₂₀p / mn) ^ 2 * Real.exp (3 / 2) *
              Bd *
              (2 / (1 - Real.exp (-(min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 2 / 4)))) ^ 4 * E₀)) *
            Real.exp (-((min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) * (nn (hS S) S.mT S.k j : ℕ) / 4))))
    (ea := Cac * Real.exp (-(δac * (ellT S.L S.mT / (4 * sp S.L S.k j)))))
    (er := Cs * ((S.L : ℝ) ^ S.mM) ^ 6 * (Ct * ((C₂₀p / mn) ^ 2 * Real.exp (3 / 2) *
              Bd *
              (2 / (1 - Real.exp (-(min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 2 / 4)))) ^ 4 * E₀)) *
            Real.exp (-(min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) * (ℓr / (4 * sp S.L S.k j))))
    (by positivity) (by positivity) (by positivity)
    (fun b b' => by rw [← hmp]; rw [← neg_mul]; exact hPdec b b') hPadec hPiso hPaiso
    (fun μ ν => (hm0 μ ν).trans (h26 _ he2))
    (fun μ ν κ' => (hm1 μ ν κ').trans (h26 _ he2))
    (fun μ ν κ' l => (hm2 μ ν κ' l)) hPa0 hPa1 hPa2 hβP hn4
  -- the comparison of the coefficients
  have hcmp := hKC S Q hSL hSame hϱ hM hβd hn k hj1 hjn hj c c_u (by linarith only [hR54]) hα₀ hα₁ hα₀K hα₁K
    (h32 c₁₅K hcKm) hE₀ hκ T ((N : ℝ) * β) P Pa hPexp hPaexp
  -- the rate
  have hδ₆ : 0 < P₀.δ / 2 := by positivity
  have hδ := nfRate_pos hδ₆ hδp (by positivity : 0 < δac / 4) (by linarith only [hM54] : (0 : ℝ) < (S.L : ℝ) ^ S.mM)
  have hδK : nfRate (P₀.δ / 2) δp (δac / 4) ((S.L : ℝ) ^ S.mM) ≤ min (min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) δac / 4 := by
    have h1 := nfRate_lep (P₀.δ / 2) δp (δac / 4) ((S.L : ℝ) ^ S.mM)
    have h2 := nfRate_leM (P₀.δ / 2) δp (δac / 4) ((S.L : ℝ) ^ S.mM)
    have h3 := nfRate_leac (P₀.δ / 2) δp (δac / 4) ((S.L : ℝ) ^ S.mM)
    have e : 1 / (512 * (S.L : ℝ) ^ S.mM) = ((S.L : ℝ) ^ S.mM)⁻¹ / 512 := by field_simp
    rw [e] at h2
    have hMi := inv_pos.2 (by linarith only [hM54] : (0 : ℝ) < (S.L : ℝ) ^ S.mM)
    have hmin : nfRate (P₀.δ / 2) δp (δac / 4) ((S.L : ℝ) ^ S.mM) * 16 ≤ min δp ((S.L : ℝ) ^ S.mM)⁻¹ :=
      le_min (by linarith only [h1, hδ]) (by linarith only [h2, hMi])
    have h4 : nfRate (P₀.δ / 2) δp (δac / 4) ((S.L : ℝ) ^ S.mM) * 4 ≤ min (min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) δac :=
      le_min (by linarith only [hmin]) (by linarith only [h3, hδ])
    linarith only [h4]
  -- the numbers of the action terms
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hDβ : 0 ≤ Cs + (16 * (1 + 1 / δp)) ^ 2 * (2 + 2 * (32 * (1 + 1 / δp))) ^ 4 := by positivity
  have hΦz : |(N : ℝ) * β| * (1600 * (c₁₅ * mn) ^ 2) ≤ Cnf * ((S.L : ℝ) ^ S.mM) ^ 10 * E₀ :=
    arith_phiz hN0 hmn0 hDβ hE₀.le hβle hC9le hCnfβ
  have hΦz' : ∀ c' : ℝ, 0 ≤ c' → c' ≤ c₁₅ →
      |(N : ℝ) * β| * (1600 * (c' * mn) ^ 2) ≤ Cnf * ((S.L : ℝ) ^ S.mM) ^ 10 * E₀ := fun c' h0 h1 =>
    le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h1 hmn0.le) 2) (by norm_num)) (abs_nonneg _)) hΦz
  -- the facts of the arithmetic of the kernel
  have hR6 : 6 ≤ ngR S n j := by linarith only [hR54]
  have hM2 : (2 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by linarith only [hM54]
  have hM0 : (0 : ℝ) < (S.L : ℝ) ^ S.mM := by linarith only [hM54]
  have hKeq : C₂₀ * c₂₀ / (c₂₀ * min α₀ α₁) = C₂₀ / mn := by
    rw [mul_comm C₂₀ c₂₀, mul_div_mul_left _ _ hc₂₀.ne']
  have hKK : C₂₀K / mn ≤ C₂₀ / mn :=
    div_le_div_of_nonneg_right (by rw [hC₂₀d]; exact (le_max_left _ _).trans (le_max_left _ _)) hmn0.le
  have hKp : C₂₀p / mn ≤ C₂₀ / mn := div_le_div_of_nonneg_right (by rw [hC₂₀d]; exact le_max_right _ _) hmn0.le
  have hδM' : nfRate (P₀.δ / 2) δp (δac / 4) ((S.L : ℝ) ^ S.mM) * (S.L : ℝ) ^ S.mM ≤ 1 / 512 := by
    have h := nfRate_leM (P₀.δ / 2) δp (δac / 4) ((S.L : ℝ) ^ S.mM)
    rw [le_div_iff₀ (by linarith only [hM54])] at h
    linarith only [h]
  have hδ1 : nfRate (P₀.δ / 2) δp (δac / 4) ((S.L : ℝ) ^ S.mM) ≤ 1 / 512 := by
    nlinarith only [hδM', hM54, hδ]
  have hinv := inv_nfRate_le hδ₆ hδp (by positivity : (0 : ℝ) < δac / 4) hM1 hδM
  have hΛδ : 2 / (1 - Real.exp (-(nfRate (P₀.δ / 2) δp (δac / 4) ((S.L : ℝ) ^ S.mM) / 64 / 4))) ≤
      (2 + 2 * (256 * (576 + 64 / δp + 1 / (δac / 4)))) * (S.L : ℝ) ^ S.mM := by
    refine two_div_le_lin (by positivity) hM1 ?_
    rw [div_le_iff₀ (by positivity)]
    have h := (div_le_iff₀ hδ).1 hinv
    linarith only [h]
  have hΛδ0 : 0 ≤ 2 / (1 - Real.exp (-(nfRate (P₀.δ / 2) δp (δac / 4) ((S.L : ℝ) ^ S.mM) / 64 / 4))) := by
    have hx : 0 < nfRate (P₀.δ / 2) δp (δac / 4) ((S.L : ℝ) ^ S.mM) / 64 / 4 := by positivity
    exact le_trans (div_nonneg (by norm_num) hx.le) (Cover.two_div_le_two_div_one_sub_exp hx)
  have hp1 : 20 + (k₁ + k₂ + k₃) ≤ pnf := by omega
  have hnq : nq ∈ RetainedNear.cube nq (4 * ngR S n j) := fun i => by
    rw [sub_self, abs_zero]; linarith only [hR54]
  -- `Σ_iΦ⁰_i` with the numbers of `kernel_compare`
  have hSgK : ∑ i : NFIdx S hj n k, nfPhi (S := S) E₀ κ (|(N : ℝ) * β| * (1600 * (c₁₅K * mn) ^ 2)) i ≤
      Real.exp (nfRate (P₀.δ / 2) δp (δac / 4) ((S.L : ℝ) ^ S.mM) * ngR S n j / 4) *
        (Cnf * ((S.L : ℝ) ^ S.mM) ^ pnf * E₀) := by
    refine (nfPhi_sum_le k hℓ hE₀.le (by positivity) hδ.le).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    refine (nf_sum1_of k hnk hjn hℓ hR6 hnq hE₀.le (by linarith only [hκ]) hδ hδM' hδ1 (by positivity)).trans ?_
    rw [hBdd]
    exact arith_sum1 hM2 hE₀.le hΛδ0 hΛδ (by positivity) (Real.exp_pos _).le hBd (hΦz' c₁₅K hc₁₅K.le hcKm) hCnf1
      (hpow hk₁ (by omega)) hp1
  -- the exponentials of `η₃` against `X = e^{−δℓ_r/(8a_j)}`
  have hℓr0 : 0 ≤ ℓr := le_trans (mul_nonneg (by norm_num) (mul_nonneg (by linarith only [hR54]) hsp.le)) hℓr
  have hnnR : ((nn (hS S) S.mT S.k j : ℕ) : ℝ) * sp S.L S.k j = ellT S.L S.mT := nn_mul_sp S hj
  have ht : ℓr / sp S.L S.k j ≤ ((nn (hS S) S.mT S.k j : ℕ) : ℝ) := by
    rw [div_le_iff₀ hsp, hnnR]; exact hRef.1
  have ht0 : 0 ≤ ℓr / sp S.L S.k j := div_nonneg hℓr0 hsp.le
  have hu0 : (0 : ℝ) ≤ ((nn (hS S) S.mT S.k j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hMi := inv_pos.2 hM0
  have hmin16 : nfRate (P₀.δ / 2) δp (δac / 4) ((S.L : ℝ) ^ S.mM) * 16 ≤ min δp ((S.L : ℝ) ^ S.mM)⁻¹ := by
    have h1 := nfRate_lep (P₀.δ / 2) δp (δac / 4) ((S.L : ℝ) ^ S.mM)
    have h2 := nfRate_leM (P₀.δ / 2) δp (δac / 4) ((S.L : ℝ) ^ S.mM)
    have e : 1 / (512 * (S.L : ℝ) ^ S.mM) = ((S.L : ℝ) ^ S.mM)⁻¹ / 512 := by field_simp
    rw [e] at h2
    exact le_min (by linarith only [h1, hδ]) (by linarith only [h2, hMi])
  have hδac4 := nfRate_leac (P₀.δ / 2) δp (δac / 4) ((S.L : ℝ) ^ S.mM)
  have eX : nfRate (P₀.δ / 2) δp (δac / 4) ((S.L : ℝ) ^ S.mM) * ℓr / (8 * sp S.L S.k j) =
      nfRate (P₀.δ / 2) δp (δac / 4) ((S.L : ℝ) ^ S.mM) * (ℓr / sp S.L S.k j) / 8 := by
    field_simp
  have hX1 : Real.exp (-((min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) * ((nn (hS S) S.mT S.k j : ℕ) : ℝ) / 4)) ≤
      Real.exp (-(nfRate (P₀.δ / 2) δp (δac / 4) ((S.L : ℝ) ^ S.mM) * ℓr / (8 * sp S.L S.k j))) := by
    rw [eX]; apply Real.exp_le_exp.2
    nlinarith only [hmin16, ht, ht0, hu0, hδ]
  have hX2 : Real.exp (-(δac * (ellT S.L S.mT / (4 * sp S.L S.k j)))) ≤
      Real.exp (-(nfRate (P₀.δ / 2) δp (δac / 4) ((S.L : ℝ) ^ S.mM) * ℓr / (8 * sp S.L S.k j))) := by
    rw [eX, ← hnnR]; apply Real.exp_le_exp.2
    have e : ((nn (hS S) S.mT S.k j : ℕ) : ℝ) * sp S.L S.k j / (4 * sp S.L S.k j) =
        ((nn (hS S) S.mT S.k j : ℕ) : ℝ) / 4 := by field_simp
    rw [e]
    nlinarith only [hδac4, ht, ht0, hu0, hδ]
  have hX3 : Real.exp (-(min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) * (ℓr / (4 * sp S.L S.k j))) ≤
      Real.exp (-(nfRate (P₀.δ / 2) δp (δac / 4) ((S.L : ℝ) ^ S.mM) * ℓr / (8 * sp S.L S.k j))) := by
    rw [eX]; apply Real.exp_le_exp.2
    have e : ℓr / (4 * sp S.L S.k j) = ℓr / sp S.L S.k j / 4 := by field_simp
    rw [e]
    nlinarith only [hmin16, ht0, hδ]
  have hX4 : Real.exp (-(min (min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) δac / 4 * ((nn (hS S) S.mT S.k j : ℕ) : ℝ) / 4)) ≤
      Real.exp (-(nfRate (P₀.δ / 2) δp (δac / 4) ((S.L : ℝ) ^ S.mM) * ℓr / (8 * sp S.L S.k j))) := by
    rw [eX]; apply Real.exp_le_exp.2
    nlinarith only [hδK, ht, ht0, hu0, hδ]
  have hX0 : 0 ≤ Real.exp (-(nfRate (P₀.δ / 2) δp (δac / 4) ((S.L : ℝ) ^ S.mM) * ℓr / (8 * sp S.L S.k j))) :=
    (Real.exp_pos _).le
  have hX1' : Real.exp (-(nfRate (P₀.δ / 2) δp (δac / 4) ((S.L : ℝ) ^ S.mM) * ℓr / (8 * sp S.L S.k j))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by rw [eX]; have := mul_nonneg hδ.le ht0; linarith only [this])
  -- the rates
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
    rw [div_le_iff₀ hρ]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < (1 + 1 / δp) * (S.L : ℝ) ^ S.mM)).1 hm
    nlinarith only [this]
  have h2δ : 2 / (min (min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) δac / 4) ≤
      2 * (576 + 64 / δp + 1 / (δac / 4)) * (S.L : ℝ) ^ S.mM := by
    calc 2 / (min (min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) δac / 4) ≤ 2 / nfRate (P₀.δ / 2) δp (δac / 4) ((S.L : ℝ) ^ S.mM) :=
          div_le_div_of_nonneg_left (by norm_num) hδ hδK
      _ = 2 * (1 / nfRate (P₀.δ / 2) δp (δac / 4) ((S.L : ℝ) ^ S.mM)) := by ring
      _ ≤ 2 * ((576 + 64 / δp + 1 / (δac / 4)) * (S.L : ℝ) ^ S.mM) := by linarith only [hinv]
      _ = _ := by ring
  have he12 : Real.exp (12 * (min (min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) δac / 4)) ≤ Real.exp 1 :=
    Real.exp_le_exp.2 (by linarith only [hδK16])
  -- `C₉ ⩽ c₉K²M⁴E₀`
  have hC9' : Ct * ((C₂₀p / mn) ^ 2 * Real.exp (3 / 2) * Bd *
      (2 / (1 - Real.exp (-(min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 2 / 4)))) ^ 4 * E₀) ≤
      Ct * Real.exp (3 / 2) * Bd * (2 + 2 * (8 * (1 + 1 / δp))) ^ 4 *
        (C₂₀ / mn) ^ 2 * ((S.L : ℝ) ^ S.mM) ^ 4 * E₀ := by
    refine hC9le.trans ?_
    have hK2 : (C₂₀p / mn) ^ 2 ≤ (C₂₀ / mn) ^ 2 := pow_le_pow_left₀ (by positivity) hKp 2
    calc Ct * ((C₂₀p / mn) ^ 2 * Real.exp (3 / 2) * Bd * ((2 + 2 * (8 * (1 + 1 / δp))) * (S.L : ℝ) ^ S.mM) ^ 4 * E₀)
        ≤ Ct * ((C₂₀ / mn) ^ 2 * Real.exp (3 / 2) * Bd * ((2 + 2 * (8 * (1 + 1 / δp))) * (S.L : ℝ) ^ S.mM) ^ 4 * E₀) := by
          gcongr
      _ = _ := by ring
  have hη := eta3_le (N := (N : ℝ)) (β := β) (M := (S.L : ℝ) ^ S.mM) hN0 hC9 hCac.le (by linarith only [hCs])
    hρ hρ14 hδK0 (by linarith only [hn32, hR54]) hX1 hX2 hX3 hX4
  have hCKH := CK_H_le hN0 hC9 hCac.le (by linarith only [hCs]) hM1 hρ hδK0 hδK16 (by positivity) hE₀.le hDβ
    hb0.le (by positivity) hC9' hβle h4ρ h2δ
  -- `E₁`
  have hΛF : 2 / (1 - Real.exp (-(min (P₀.δ / 2) ((S.L : ℝ) ^ S.mM)⁻¹ / 4 / 4))) ≤ 34 * (S.L : ℝ) ^ S.mM := by
    have hmin : min (P₀.δ / 2) ((S.L : ℝ) ^ S.mM)⁻¹ = ((S.L : ℝ) ^ S.mM)⁻¹ := by
      apply min_eq_right; rw [inv_eq_one_div, div_le_iff₀ hM0]; linarith only [hδM]
    rw [hmin]
    have e : (1 : ℝ) / (16 * (S.L : ℝ) ^ S.mM) = ((S.L : ℝ) ^ S.mM)⁻¹ / 4 / 4 := by ring
    have h := two_div_le_lin (B := 16) (x := ((S.L : ℝ) ^ S.mM)⁻¹ / 4 / 4) (by norm_num) hM1 e.le
    linarith only [h]
  have hΛF0 : 0 ≤ 2 / (1 - Real.exp (-(min (P₀.δ / 2) ((S.L : ℝ) ^ S.mM)⁻¹ / 4 / 4))) := by
    have hx : 0 < min (P₀.δ / 2) ((S.L : ℝ) ^ S.mM)⁻¹ / 4 / 4 := by
      have := lt_min hδ₆ hMi; positivity
    have h := Cover.two_div_le_two_div_one_sub_exp hx
    exact le_trans (div_nonneg (by norm_num) hx.le) h
  have hSg0 : 0 ≤ ∑ i : NFIdx S hj n k, nfPhi (S := S) E₀ κ (|(N : ℝ) * β| * (1600 * (c₁₅K * mn) ^ 2)) i :=
    Finset.sum_nonneg fun i _ => by rcases i with i | i <;> simp only [nfPhi] <;> positivity
  have hE1 := E1_le (τ := τ) (Λa := 2 / (1 - Real.exp (-(P₀.δ / 2 / 2 / 4)))) hτ (div_nonneg hC₂₀K.le hmn0.le) hKK hSg0 hSgK hM1 (by linarith only [hR54])
    (nfRate_leM (P₀.δ / 2) δp (δac / 4) ((S.L : ℝ) ^ S.mM)) hδM hCS hBd hΛF0 hΛF hE₀.le (abs_nonneg _)
    (by positivity) (hΦz' c₁₅K hc₁₅K.le hcKm)
  have hH0 : 0 ≤ 4 * ((N : ℝ) * (6 * (51 * 5040 * (4 / (min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4)) ^ 7 * Real.exp (5 / 8) *
      (Ct * ((C₂₀p / mn) ^ 2 * Real.exp (3 / 2) * Bd *
        (2 / (1 - Real.exp (-(min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 2 / 4)))) ^ 4 * E₀))) + |β| * Cac +
      2 * (Cs * ((S.L : ℝ) ^ S.mM) ^ 6 * (Ct * ((C₂₀p / mn) ^ 2 * Real.exp (3 / 2) * Bd *
        (2 / (1 - Real.exp (-(min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 2 / 4)))) ^ 4 * E₀))))) +
      32 * 5040 * (2 / (min (min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) δac / 4)) ^ 7 *
        Real.exp (min (min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) δac / 4) *
        Real.exp (min (min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 4) δac / 4 / 2) *
        ((N : ℝ) * (Ct * ((C₂₀p / mn) ^ 2 * Real.exp (3 / 2) * Bd *
          (2 / (1 - Real.exp (-(min δp ((S.L : ℝ) ^ S.mM)⁻¹ / 2 / 4)))) ^ 4 * E₀) + |β| * Cac)) := by
    clear hk₁ hk₂ hk₃ hpow hKC hNT hINV hAC hcmp hK1 hK2 hη hCKH hE1 hSgK hPol hRef hCnfd hCnfβ
    have := hCs; positivity
  have hT1 : 0 ≤ τ * (2 * CS + CS ^ 2) := by clear hk₁ hk₂ hk₃ hpow hKC hNT hINV hAC hcmp hK1 hK2 hη hCKH hE1 hSgK hPol hRef hCnfd hCnfβ; positivity
  have hT2 : 0 ≤ τ * (Real.exp (5 / 2) * Bd * 34 ^ 4) := by clear hk₁ hk₂ hk₃ hpow hKC hNT hINV hAC hcmp hK1 hK2 hη hCKH hE1 hSgK hPol hRef hCnfd hCnfβ; positivity
  have hT3 : 0 ≤ τ * (Real.exp (7 * (P₀.δ / 2)) * (2 / (1 - Real.exp (-(P₀.δ / 2 / 2 / 4)))) ^ 4) := by
    clear hk₁ hk₂ hk₃ hpow hKC hNT hINV hAC hcmp hK1 hK2 hη hCKH hE1 hSgK hPol hRef hCnfd hCnfβ; positivity
  have hc90 : 0 ≤ Ct * Real.exp (3 / 2) * Bd * (2 + 2 * (8 * (1 + 1 / δp))) ^ 4 := by clear hk₁ hk₂ hk₃ hpow hKC hNT hINV hAC hcmp hK1 hK2 hη hCKH hE1 hSgK hPol hRef hCnfd hCnfβ; positivity
  have hDC0 : 0 ≤ (N : ℝ) * (Ct * Real.exp (3 / 2) * Bd * (2 + 2 * (8 * (1 + 1 / δp))) ^ 4 +
      Ct * Real.exp (3 / 2) * Bd * (2 + 2 * (8 * (1 + 1 / δp))) ^ 4 *
        (Cs + (16 * (1 + 1 / δp)) ^ 2 * (2 + 2 * (32 * (1 + 1 / δp))) ^ 4) * Cac) := by clear hk₁ hk₂ hk₃ hpow hKC hNT hINV hAC hcmp hK1 hK2 hη hCKH hE1 hSgK hPol hRef hCnfd hCnfβ; positivity
  have hDH0 : 0 ≤ 4 * ((N : ℝ) * (6 * (51 * 5040 * (16 * (1 + 1 / δp)) ^ 7 * Real.exp (5 / 8) *
        (Ct * Real.exp (3 / 2) * Bd * (2 + 2 * (8 * (1 + 1 / δp))) ^ 4)) +
      Ct * Real.exp (3 / 2) * Bd * (2 + 2 * (8 * (1 + 1 / δp))) ^ 4 *
        (Cs + (16 * (1 + 1 / δp)) ^ 2 * (2 + 2 * (32 * (1 + 1 / δp))) ^ 4) * Cac +
      2 * (Cs * (Ct * Real.exp (3 / 2) * Bd * (2 + 2 * (8 * (1 + 1 / δp))) ^ 4)))) +
    32 * 5040 * (2 * (576 + 64 / δp + 1 / (δac / 4))) ^ 7 * Real.exp 1 *
      ((N : ℝ) * (Ct * Real.exp (3 / 2) * Bd * (2 + 2 * (8 * (1 + 1 / δp))) ^ 4 +
        Ct * Real.exp (3 / 2) * Bd * (2 + 2 * (8 * (1 + 1 / δp))) ^ 4 *
          (Cs + (16 * (1 + 1 / δp)) ^ 2 * (2 + 2 * (32 * (1 + 1 / δp))) ^ 4) * Cac)) := by
    clear hk₁ hk₂ hk₃ hpow hKC hNT hINV hAC hcmp hK1 hK2 hη hCKH hE1 hSgK hPol hRef hCnfd hCnfβ; have := hCs; positivity
  have hAK := arith_kernel hM2 hE₀.le hCnf1 hX0 hX1' hT1 hT2 hT3 hDH0 hDC0 hH0 hE1 hη hCKH.2 hCKH.1 he12 (Real.exp_pos _).le (hpow hk₃ (by omega)) hp1
  have hE1nn : 0 ≤ τ * ((C₂₀K / min α₀ α₁) ^ 2 * (∑ i : NFIdx S hj n k,
      nfPhi (S := S) E₀ κ (|(N : ℝ) * β| * (1600 * (c₁₅K * min α₀ α₁) ^ 2)) i) *
      Real.exp (-(P₀.δ / 2) * ngR S n j) * (2 * CS + CS ^ 2) +
    (C₂₀K / min α₀ α₁) ^ 2 * Real.exp (3 / 2) * Bd *
      (2 / (1 - Real.exp (-(min (P₀.δ / 2) ((S.L : ℝ) ^ S.mM)⁻¹ / 4 / 4)))) ^ 4 * E₀ *
      (Real.exp (1 / 2) * Real.exp (-(min (P₀.δ / 2) ((S.L : ℝ) ^ S.mM)⁻¹ / 2) * (ngR S n j - 1))) +
    |(N : ℝ) * β| * (C₂₀K / min α₀ α₁) ^ 2 * (1600 * (c₁₅K * min α₀ α₁) ^ 2) * Real.exp (6 * (P₀.δ / 2)) *
      Real.exp (-(P₀.δ / 2) * (ngR S n j - 1)) * (2 / (1 - Real.exp (-(P₀.δ / 2 / 2 / 4)))) ^ 4) := by
    have h0 := hSg0
    generalize (∑ i : NFIdx S hj n k, nfPhi (S := S) E₀ κ (|(N : ℝ) * β| * (1600 * (c₁₅K * mn) ^ 2)) i) = sg at h0 ⊢
    positivity
  obtain ⟨Kf, hKf, hKf0, εf, hεf⟩ := nf_kernel_of (Wf := nfW c T.E ((N : ℝ) * β)) S Q hnk k hjn hM hℓ P Pa β
    hPiso hPaiso hE1nn hδ.le hδK hcmp K hK0 hK1 hK2 (Kb := (C₂₀ * c₂₀ / (c₂₀ * min α₀ α₁)) ^ 2 *
      (Cnf * ((S.L : ℝ) ^ S.mM) ^ pnf * E₀))
    (ϑb := Cnf * ((S.L : ℝ) ^ S.mM) ^ pnf * (Real.exp (-(1 / (16 * (sp S.L S.k j / sp S.L S.k n)))) +
          Real.exp (-(nfRate (P₀.δ / 2) δp (δac / 4) ((S.L : ℝ) ^ S.mM) * ℓr / (8 * sp S.L S.k j)))) *
      (C₂₀ * c₂₀ / (c₂₀ * min α₀ α₁)) ^ 2 * (Cnf * ((S.L : ℝ) ^ S.mM) ^ pnf * E₀))
    (by rw [hKeq]; exact hAK.1) (by positivity) (by rw [hKeq, ratio_h S hjn]; exact hAK.2)
  -- the terms: holomorphy, invariance, decay
  have hNTi := fun i => hNT S Q hSL hSame hϱ hM hβd hn k hj1 hjn hj c (by linarith only [hR54]) hα₀ hα₁ hα₀1 hα₁1
    (h32 c₁ hc1m) T ((N : ℝ) * β) i
  have hcc : c₂₀ ≤ c₂₀₁ := by rw [hc₂₀d]; exact min_le_left _ _
  have hcc' : c₂₀ ≤ 32 * ci := by rw [hc₂₀d]; exact min_le_right _ _
  have hAnW : ∀ B, ‖B‖ < 2 * c₂₀₁ * mn → AnalyticAt ℂ (Wsum (nfW c T.E ((N : ℝ) * β))) B := fun B hB => by
    show AnalyticAt ℂ (fun B => ∑ i, nfW c T.E ((N : ℝ) * β) i B) B
    exact Finset.analyticAt_fun_sum _ fun i _ => ((hNTi i).2.1 B hB).1
  obtain ⟨hinv, hd1, hd2⟩ := nf_a hGc hsimple (nearGraph k Q hnk hjn hM hℓ) (npt S n k j) (fun _ => rfl)
    (fun _ => rfl) (Wsum (nfW c T.E ((N : ℝ) * β))) (ρ₀ := 2 * c₂₀₁ * mn) (s := ci * mn) (r := c₂₀ * mn)
    (by positivity) (by positivity) (by positivity)
    (by have := mul_le_mul_of_nonneg_right hcc' hmn0.le; linarith only [this]) hAnW
    (fun lam B hl hB W hW => by
      show ∑ i, nfW c T.E ((N : ℝ) * β) i W = ∑ i, nfW c T.E ((N : ℝ) * β) i B
      exact Finset.sum_congr rfl fun i _ => hINV S Q hSL hSame hϱ hM hβd hn k hj1 hjn hj c (by linarith only [hR54])
        hα₀ hα₁ hα₀2 hα₁2 (h32 c₂ hc2m) T ((N : ℝ) * β) i lam B hl hB W hW)
  have hΦ1 : ∀ i : NFIdx S hj n k, 0 ≤ nfPhi E₀ κ (|(N : ℝ) * β| * (1600 * (c₁ * mn) ^ 2)) i := fun i => by
    rcases i with i | i <;> simp only [nfPhi] <;> positivity
  have hΦmono : ∀ i : NFIdx S hj n k, nfPhi E₀ κ (|(N : ℝ) * β| * (1600 * (c₁ * mn) ^ 2)) i ≤
      nfPhi E₀ κ (Cnf * ((S.L : ℝ) ^ S.mM) ^ 10 * E₀) i := fun i => by
    rcases i with i | i
    · exact le_rfl
    · exact hΦz' c₁ hc₁.le hc1m
  have hCr : C₁ / mn ≤ C₂₀ * c₂₀ / (c₂₀ * min α₀ α₁) := by
    rw [mul_comm C₂₀ c₂₀, mul_div_mul_left _ _ hc₂₀.ne']
    exact div_le_div_of_nonneg_right (by rw [hC₂₀d]; exact (le_max_right _ _).trans (le_max_left _ _)) hmn0.le
  have h7 : 7 * nfRate (P₀.δ / 2) δp (δac / 4) ((S.L : ℝ) ^ S.mM) ≤ P₀.δ / 2 := by
    have := nfRate_le₆ (P₀.δ / 2) δp (δac / 4) ((S.L : ℝ) ^ S.mM); linarith only [this, hδ₆]
  exact {
    X_ne := fun i => nfX_nonempty k i
    X_bdd := fun i => nfX_bounded k hℓ i
    anal := fun i B hB => ((hNTi i).2.1 B (lt_of_lt_of_le (mem_ball_zero_iff.1 hB)
      (by have := mul_le_mul_of_nonneg_right hcc hmn0.le; linarith only [this]))).1
    inv := hinv
    d1 := hd1
    d2 := hd2
    bnd := fun i m hm1 hm4 B hB Bs i' D hD =>
      nf_bnd_of k hnk hjn hℓ hR6 i (nfW c T.E ((N : ℝ) * β) i)
        (Φ₁ := nfPhi E₀ κ (|(N : ℝ) * β| * (1600 * (c₁ * mn) ^ 2)) i) (Cr₁ := C₁ / mn) (r₁ := c₂₀₁ * mn)
        (Φ := nfPhi E₀ κ (Cnf * ((S.L : ℝ) ^ S.mM) ^ 10 * E₀) i) (Cr := C₂₀ * c₂₀ / (c₂₀ * min α₀ α₁))
        (δ := nfRate (P₀.δ / 2) δp (δac / 4) ((S.L : ℝ) ^ S.mM)) (δ₆ := P₀.δ / 2) (r := c₂₀ * min α₀ α₁)
        (hΦ1 i) (by positivity) (hΦmono i) hCr (mul_le_mul_of_nonneg_right hcc hmn0.le) hδ.le h7
        (hNTi i).2.2 m hm1 hm4 B hB Bs i' D (fun c hc => (hD c hc).1)
    Φx_nonneg := fun i => by rcases i with i | i <;> simp only [nfPhi] <;> positivity
    sum1 := fun x hx => (nf_sum1_of k hnk hjn hℓ hR6 hx hE₀.le (by linarith only [hκ]) hδ hδM' hδ1
      (by positivity)).trans (by
        rw [hBdd]
        exact arith_sum1 hM2 hE₀.le hΛδ0 hΛδ (by positivity) (Real.exp_pos _).le hBd le_rfl hCnf1
          (hpow hk₁ (by omega)) hp1)
    sum2 := fun x hx => (nf_sum2_of k hnk hjn hℓ (by linarith only [hR54]) hx hE₀.le hκ hδ hδM').trans (by
      rw [ratio_h S hjn, hBdd]
      exact arith_sum2 hM2 hE₀.le hΛδ0 hΛδ (by positivity) (Real.exp_pos _).le hBd (by linarith only [hR54])
        (Real.exp_pos _).le hCnf1 (hpow hk₂ (by omega)) hp1)
    kernel := ⟨Kf, hKf, hKf0, εf, hεf⟩ }

end RetainedSmallField
end CoreLean

end
