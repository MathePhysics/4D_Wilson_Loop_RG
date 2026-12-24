module

public import CoreLean.RetainedUnitPairBox

@[expose] public section

/-! # `thm:unit-lattice`(i), step 4 (4a): the gauge on the box `R(p')`

`R(p')` is the box of the fine points of the cells of the corners of a plaquette `p' = p_{μν}(y)` of `T^{(n)}`: the
offsets from `L^ny` lie in `[−H, 3H + 1]` in the directions `μ, ν` and in `[−H, H]` otherwise, `H = (L^n − 1)/2`
(`RegularAverages.InR` at the level `0`). `lem:axial-box` gives the axial transports from `L^ny` on it, with
`U^u = e^{iX}` on the bonds of `R(p')`, `X ∈ 𝔤`, `‖X(b)‖ ≤ (π/2)√N(8H + 2)α` if the plaquettes with corners in
`R(p')` are at most `α`. -/

open Matrix NormedSpace Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths LatticeKappa RegularAverages BlockPaths AverageHolo AxialReference RelativeAverage
  StraightExtension AxialBox

variable {N : ℕ} {n : ℕ} [NeZero n]

/-- The lower offsets of `R(p')`. -/
def loR (H : ℕ) : Fin 4 → ℤ := fun _ => -(H : ℤ)

/-- The upper offsets of `R(p')` for a plaquette of the plane `(μ, ν)`. -/
def hiR (H : ℕ) (μ ν : Fin 4) : Fin 4 → ℤ := fun σ => if σ = μ ∨ σ = ν then 3 * H + 1 else (H : ℤ)

/-- The box `R(p')` around `y₀`. -/
def InRp (y₀ : Site n) (H : ℕ) (μ ν : Fin 4) (z : Site n) : Prop :=
  LatticePaths.InBox (loR H) (hiR H μ ν) (rep y₀ H z)

/-- The axial transports from `y₀` on `R(p')`. -/
def axialUR (V : Config N n) (y₀ : Site n) (H : ℕ) : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  fun z => V.hol (stair y₀ (rep y₀ H z) [0, 1, 2, 3] 0)

lemma rep_add_unit_R {H : ℕ} (hn : 4 * H + 4 ≤ n) {y z : Site n} {μ ν ρ : Fin 4} (hz : InRp y H μ ν z) :
    rep y H (z + unit n ρ) = rep y H z + Pi.single ρ 1 := by
  funext σ
  by_cases hσ : σ = ρ
  · subst hσ
    simp only [Pi.add_apply, Pi.single_eq_same]
    have hb := hz σ
    simp only [loR, hiR] at hb
    have hb2 : rep y H z σ ≤ 3 * H + 1 := by split_ifs at hb <;> linarith [hb.2]
    have hn' : (4 * H + 4 : ℤ) ≤ n := by exact_mod_cast hn
    refine (rep_unique y H (a := rep y H z σ + 1) (by linarith [hb.1]) (by linarith) ?_).symm
    push_cast
    rw [rep_cast]
    simp only [unit, Pi.add_apply, Pi.single_eq_same]
    ring
  · simp only [Pi.add_apply, Pi.single_eq_of_ne hσ, add_zero]
    exact rep_add_unit_ne y H hσ

lemma sum_natAbs_R_le {H : ℕ} {μ ν : Fin 4} {v : Fin 4 → ℤ} (hv : LatticePaths.InBox (loR H) (hiR H μ ν) v) :
    ((Finset.univ.sum fun σ => (v σ).natAbs : ℕ) : ℝ) ≤ 8 * H + 2 := by
  have hb : ∀ σ, (v σ).natAbs ≤ if σ = μ ∨ σ = ν then 3 * H + 1 else H := fun σ => by
    have := hv σ
    simp only [loR, hiR] at this
    have hz : ((v σ).natAbs : ℤ) ≤ (if σ = μ ∨ σ = ν then 3 * H + 1 else H : ℕ) := by
      rw [Int.natCast_natAbs, abs_le]
      split_ifs at this ⊢ with hσ <;> push_cast <;> constructor <;> linarith [this.1, this.2]
    exact_mod_cast hz
  have hs : (Finset.univ.sum fun σ => (v σ).natAbs) ≤ 8 * H + 2 := by
    rw [Fin.sum_univ_four]
    have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
    fin_cases μ <;> fin_cases ν <;> simp at h0 h1 h2 h3 <;> omega
  exact_mod_cast hs

/-- **The gauge on `R(p')`** (`lem:axial-box` at `y₀ = L^ny`, `m = 8H + 2`). -/
theorem plaq_axial_gauge (G : GaugeGroup N) (hGc : IsClosed G.mats) :
    ∃ rA : ℝ, 0 < rA ∧ ∀ {n : ℕ} [NeZero n] (V : Config N n), IsGField G V → ∀ (y₀ : Site n) (H : ℕ)
      (μ ν : Fin 4) (α : ℝ), 4 * H + 4 ≤ n → 0 ≤ α →
      (∀ μ' ν' x, PlaqIn (boxR y₀ (loR H) (hiR H μ ν)) μ' ν' x →
        hs (((plaq V μ' ν' x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ α) →
      Real.sqrt N * (8 * H + 2) * α ≤ rA →
      ∃ A : Form1 N n,
        (∀ ρ z, InRp y₀ H μ ν z → InRp y₀ H μ ν (z + unit n ρ) →
          A ρ z ∈ G.lie ∧ ‖A ρ z‖ ≤ Real.pi / 2 * (Real.sqrt N * (8 * H + 2) * α) ∧
          (V.gauge (axialUR V y₀ H)) ρ z = expU (Complex.I • A ρ z)) ∧
        (∀ z, axialUR V y₀ H z ∈ G.carrier) ∧ axialUR V y₀ H y₀ = 1 := by
  obtain ⟨rA, hrA, hax⟩ := axial_box G hGc
  refine ⟨rA, hrA, fun {n} _ V hV y₀ H μ ν α hn hα hP hr => ?_⟩
  have h0 : LatticePaths.InBox (loR H) (hiR H μ ν) 0 := fun σ => by
    simp only [loR, hiR, Pi.zero_apply]; split_ifs <;> constructor <;> omega
  have hm : ∀ v, LatticePaths.InBox (loR H) (hiR H μ ν) v →
      ((Finset.univ.sum fun σ => (v σ).natAbs : ℕ) : ℝ) ≤ 8 * H + 2 := fun v hv => sum_natAbs_R_le hv
  obtain ⟨-, h2, h3, -⟩ := hax V hV y₀ (loR H) (hiR H μ ν) h0 (8 * H + 2) α hm hα hP hr
  choose! Af hAf using h3
  refine ⟨fun ρ z => Af (rep y₀ H z) ρ, fun ρ z hz hz' => ?_, fun z => hV.hol_mem _, ?_⟩
  · have he := rep_add_unit_R (ρ := ρ) hn hz
    have hv' : LatticePaths.InBox (loR H) (hiR H μ ν) (rep y₀ H z + Pi.single ρ 1) := he ▸ hz'
    obtain ⟨hA1, hA2, hA3⟩ := hAf (rep y₀ H z) ρ hz hv'
    refine ⟨hA1, hA3, ?_⟩
    rw [← hA2]
    simp only [Config.gauge, axialUR, he]
    congr 2
    simp only [Config.val, if_true, ofs_rep]
  · have hr0 : rep y₀ H y₀ = 0 := by
      have := rep_ofs (n := n) y₀ H (v := 0) fun σ => by
        simp only [Pi.zero_apply]; constructor <;> omega
      rwa [show ofs y₀ (0 : Fin 4 → ℤ) = y₀ by funext σ; simp [ofs]] at this
    simp only [axialUR, hr0]
    exact h2

/-! ### (4f) The covariant and the flat circulation at a plaquette where the field is `e^{iX}` -/

/-- `‖aD_{V'}A(p) − ∂A(p)‖ ≤ 6‖X_μ‖‖A_ν(x + e_μ)‖ + 6‖X_ν‖‖A_μ(x + e_ν)‖` if `V' = e^{iX}` on the two bonds from
the base point (`eq:adjoint-lipschitz`). -/
theorem circ_D1_compare (a : ℂ) (ha : a ≠ 0) (V' : Config N n) (A : Form1 N n) (μ ν : Fin 4) (x : Site n)
    {Xμ Xν : Matrix (Fin N) (Fin N) ℂ} (h1 : V' μ x = expU (Complex.I • Xμ)) (h2 : V' ν x = expU (Complex.I • Xν))
    (hX1 : ‖Xμ‖ ≤ 1 / 32) (hX2 : ‖Xν‖ ≤ 1 / 32) :
    ‖a • D1 a V' A μ ν x - circ A μ ν x‖ ≤ 6 * ‖Xμ‖ * ‖A ν (x + unit n μ)‖ + 6 * ‖Xν‖ * ‖A μ (x + unit n ν)‖ := by
  have e : a • D1 a V' A μ ν x - circ A μ ν x =
      (Ad (expU (Complex.I • Xμ)) (A ν (x + unit n μ)) - A ν (x + unit n μ)) -
        (Ad (expU (Complex.I • Xν)) (A μ (x + unit n ν)) - A μ (x + unit n ν)) := by
    simp only [D1, Dfw, h1, h2, circ, smul_sub, smul_smul, mul_inv_cancel₀ ha, one_smul]
    abel
  rw [e]
  exact (norm_sub_le _ _).trans (add_le_add (norm_Ad_exp_sub_le hX1 _) (norm_Ad_exp_sub_le hX2 _))

/-! ### The circulations: the diagonal planes and the covariance -/

lemma plaq_self (V : Config N n) (μ : Fin 4) (z : Site n) : plaq V μ μ z = 1 := by
  rw [plaq_eq]; group

lemma circV_self (V : Config N n) (μ : Fin 4) (z : Site n) : circV V μ μ z = 0 := by
  have e : pFun V μ μ z = fun _ => 0 := by
    funext B
    simp only [pFun, plaq_self, mul_inv_cancel, Units.val_one, LogM_one, smul_zero]
  unfold circV
  rw [e]
  exact fderiv_const_apply _

lemma pFun_cov (V : Config N n) (w : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) (μ ν : Fin 4) (z : Site n)
    (B : Form1 N n) : pFun (V.gauge w) μ ν z (AdF w B) = Ad (w z) (pFun V μ ν z B) := by
  unfold pFun
  rw [moveC_gauge, plaq_gauge, plaq_gauge]
  have eU : (w z * plaq (moveC V B) μ ν z * (w z)⁻¹ * (w z * plaq V μ ν z * (w z)⁻¹)⁻¹ :
      (Matrix (Fin N) (Fin N) ℂ)ˣ) = w z * (plaq (moveC V B) μ ν z * (plaq V μ ν z)⁻¹) * (w z)⁻¹ := by group
  rw [eU, show ((w z * (plaq (moveC V B) μ ν z * (plaq V μ ν z)⁻¹) * (w z)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ) = Ad (w z) (((plaq (moveC V B) μ ν z * (plaq V μ ν z)⁻¹ :
        (Matrix (Fin N) (Fin N) ℂ)ˣ)) : Matrix (Fin N) (Fin N) ℂ) by simp only [Ad, Units.val_mul],
    CoreLean.LogM_Ad, Ad_smul]

lemma AdF_inv_AdF (w : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) (B : Form1 N n) :
    AdF (fun z => (w z)⁻¹) (AdF w B) = B := by
  funext μ z; simp only [AdF, Ad_inv_Ad]

/-- **The covariance of the circulations**: `∂_{V^w}(Ad_wB)(p) = Ad_{w(z)}∂_VB(p)`. -/
theorem circV_cov (V : Config N n) (w : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) (μ ν : Fin 4) (z : Site n)
    (B : Form1 N n) : circV (V.gauge w) μ ν z (AdF w B) = Ad (w z) (circV V μ ν z B) := by
  have e1 : pFun (V.gauge w) μ ν z = fun B' => AdL (w z) (pFun V μ ν z (AdFL (fun z => (w z)⁻¹) B')) := by
    funext B'
    have := pFun_cov V w μ ν z (AdF (fun z => (w z)⁻¹) B')
    have hB : AdF w (AdF (fun z => (w z)⁻¹) B') = B' := by
      funext μ' z'; simp only [AdF]; rw [Ad_Ad_inv']
    rw [hB] at this
    rw [this]; rfl
  by_cases hd : DifferentiableAt ℂ (pFun V μ ν z) 0
  · have hd' : DifferentiableAt ℂ (pFun V μ ν z) (AdFL (fun z => (w z)⁻¹) 0) := by rw [map_zero]; exact hd
    have hc := (AdL (w z)).hasFDerivAt.comp (0 : Form1 N n)
      (hd'.hasFDerivAt.comp (0 : Form1 N n) (AdFL (fun z => (w z)⁻¹)).hasFDerivAt)
    unfold circV
    rw [e1, show (fun B' => AdL (w z) (pFun V μ ν z (AdFL (fun z => (w z)⁻¹) B'))) =
      ⇑(AdL (w z)) ∘ (pFun V μ ν z) ∘ ⇑(AdFL (fun z => (w z)⁻¹)) from rfl, hc.fderiv]
    have hz : AdF (fun z => (w z)⁻¹) (0 : Form1 N n) = 0 := by funext μ z; simp [AdF, Ad]
    simp [AdFL_apply, AdF_inv_AdF, hz]
  · have hd2 : ¬ DifferentiableAt ℂ (pFun (V.gauge w) μ ν z) 0 := by
      intro hg
      apply hd
      have e2 : pFun V μ ν z = fun B' => AdL (w z)⁻¹ (pFun (V.gauge w) μ ν z (AdFL w B')) := by
        funext B'
        simp only [AdL_apply, AdFL_apply, pFun_cov, Ad_inv_Ad]
      rw [e2]
      have hg' : DifferentiableAt ℂ (pFun (V.gauge w) μ ν z) (AdFL w 0) := by rw [map_zero]; exact hg
      exact (AdL (w z)⁻¹).differentiableAt.comp (0 : Form1 N n) (hg'.comp (0 : Form1 N n) (AdFL w).differentiableAt)
    unfold circV
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hd2]
    simp [Ad]

end RetainedUnit
end CoreLean
