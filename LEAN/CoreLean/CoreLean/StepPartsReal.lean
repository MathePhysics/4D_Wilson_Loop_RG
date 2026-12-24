module

public import CoreLean.CloseTransports
public import CoreLean.RemGauge
public import CoreLean.RemP
public import CoreLean.RemJac2
public import CoreLean.RetainedCentralJacobian
public import CoreLean.RetainedHaarHolo
public import CoreLean.ChartLocal
public import CoreLean.SA2d
public import CoreLean.CubeCovGc

@[expose] public section

/-! # The parts of the exponent of the fluctuation integral are real

BALABAN_CORE.tex, proof of `thm:small-field-step`(i), "The reality". At a `𝔤`-valued `B'` and a configuration `V` with values in
`G`, the gauge-fixing function, the determinants of the central bonds, and the densities of the Haar measure are real.
* `meanV_herm`, `trans_unitary`: the mean transports of a unitary field are unitary where the mean is defined;
* `gaugeFix_im`, `Jc_im`, `log_detC_im`. -/

open Matrix NormedSpace
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices LatticePaths LatticeKappa RegularAverages RelativeAverage BlockPaths AverageHolo MeanTransports SeqDom SequenceAverages
  SequenceIndex MultiscaleAverages RetainedGauge WalkLocal

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- `e^{iA}` is unitary for a Hermitean `A`. -/
theorem expU_unitary {A : Mat} (hA : Aᴴ = A) : ((expU (Complex.I • A) : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ := by
  rw [mem_unitaryGroup_iff', expU_val, star_eq_conjTranspose, ← exp_conjTranspose, conjTranspose_smul, hA, Complex.star_def,
    Complex.conj_I, neg_smul]
  exact BakerCampbellHausdorff.exp_neg_mul_exp ℂ _

/-- **The adjoint of the product function**: `Ψ(X, Y)^* = Ψ(X, Y)` for Hermitean `X`, `Y^* = Y'` in the form
`Ψ(X, Y)^* = Ψ(X, Y^*)`. -/
theorem psi_star {X Y : Mat} (hX : Xᴴ = X) (h1 : ‖X‖ ≤ 1 / 512) (h2 : ‖Y‖ ≤ 1 / 256) : (psi X Y)ᴴ = psi X Yᴴ := by
  have hl : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  have hYn : ‖Yᴴ‖ = ‖Y‖ := l2_opNorm_conjTranspose Y
  have hb : ∀ Z : Mat, ‖Z‖ ≤ 1 / 256 → ‖psi X Z‖ < 1 / 4 := fun Z hZ => by
    have h := norm_psi_le' (h1.trans (by norm_num)) (hZ.trans (by norm_num))
    have h3 : ‖X‖ * ‖Z‖ ≤ 1 / 512 * (1 / 256) := mul_le_mul h1 hZ (norm_nonneg _) (by norm_num)
    linarith only [h, h3, h1, hZ]
  have e1 : exp (Complex.I • psi X Y) = exp (Complex.I • X) * exp (Complex.I • Y) := exp_I_psi (by linarith only [h1, h2, hl])
  have e2 : exp (Complex.I • psi X Yᴴ) = exp (Complex.I • X) * exp (Complex.I • Yᴴ) :=
    exp_I_psi (by rw [hYn]; linarith only [h1, h2, hl])
  have hst : ∀ Z : Mat, (exp (Complex.I • Z))ᴴ = exp (-(Complex.I • Zᴴ)) := fun Z => by
    rw [← exp_conjTranspose, conjTranspose_smul, Complex.star_def, Complex.conj_I, neg_smul]
  have e3 : exp (-(Complex.I • (psi X Y)ᴴ)) = exp (-(Complex.I • Yᴴ)) * exp (-(Complex.I • X)) := by
    rw [← hst, e1, conjTranspose_mul, hst, hst, hX]
  have hinv : ∀ Z : Mat, exp (-Z) * exp Z = 1 := fun Z => BakerCampbellHausdorff.exp_neg_mul_exp ℂ Z
  have hinv' : ∀ Z : Mat, exp Z * exp (-Z) = 1 := fun Z => by
    have h := hinv (-Z); rwa [neg_neg] at h
  have e4 : exp (Complex.I • (psi X Y)ᴴ) = exp (Complex.I • psi X Yᴴ) := by
    refine left_inv_eq_right_inv (a := exp (-(Complex.I • (psi X Y)ᴴ))) (hinv' _) ?_
    rw [e3, e2]
    calc exp (-(Complex.I • Yᴴ)) * exp (-(Complex.I • X)) * (exp (Complex.I • X) * exp (Complex.I • Yᴴ)) =
          exp (-(Complex.I • Yᴴ)) * (exp (-(Complex.I • X)) * exp (Complex.I • X)) * exp (Complex.I • Yᴴ) := by
            simp only [mul_assoc]
      _ = 1 := by rw [hinv, mul_one, hinv]
  have e5 := BakerCampbellHausdorff.exp_injOn ℂ
    (mem_ball_zero_iff.mpr (by rw [CoreLean.norm_I_smul, l2_opNorm_conjTranspose]; exact hb Y h2))
    (mem_ball_zero_iff.mpr (by rw [CoreLean.norm_I_smul]; exact hb _ (hYn.trans_le h2))) e4
  exact smul_right_injective Mat Complex.I_ne_zero e5

/-- **The exponent of the mean of Hermitean exponents is Hermitean.** -/
theorem meanV_herm {n : ℕ} (hn : 0 < n) {X : Fin n → Mat} (hX : ∀ i, ‖X i‖ ≤ 1 / 512) (hh : ∀ i, (X i)ᴴ = X i) :
    (meanV X)ᴴ = meanV X := by
  obtain ⟨h1, h2⟩ := meanV_spec hn hX
  refine meanV_unique hn hX (by rw [l2_opNorm_conjTranspose]; exact h1) ?_
  have h3 := congrArg conjTranspose h2
  rw [conjTranspose_sum, conjTranspose_zero] at h3
  rw [← h3]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [psi_star (hh i) (hX i) (by rw [norm_neg]; exact h1), conjTranspose_neg]

/-- **The mean transports of a field with values in `G` are unitary** where the mean is defined. -/
theorem trans_unitary {G : GaugeGroup N} {n : ℕ} [NeZero n] {V : Config N n} (hV : ∀ μ x, V μ x ∈ G.carrier) {y : Site n} {h : ℕ}
    (hg : GoodAt V y h) (x : Pts h) : ((trans V y h x : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ := by
  have hol : ∀ Γ, holG V y h x Γ ∈ G.carrier := fun Γ => (show IsGField G V from hV).hol_mem _
  have hq : ∀ i, ((quotG V y h x i : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ := fun i =>
    G.unitary _ (G.carrier.mul_mem (hol _) (G.carrier.inv_mem (hol _)))
  have hn : ∀ i, ‖expsG V y h x i‖ < 1 / 1024 := fun i => (norm_le_pi_norm (expsG V y h x) i).trans_lt (hg.2 x)
  have he : ∀ i, expsG V y h x i = -(Complex.I • LogM ((quotG V y h x i : GLN) : Mat)) := fun i => by
    show (1 / Complex.I : ℂ) • _ = _
    rw [one_div, Complex.inv_I, neg_smul]
    rfl
  have hh : ∀ i, (expsG V y h x i)ᴴ = expsG V y h x i := fun i => by
    rw [he]
    refine conjTranspose_neg_I_smul_LogM (hq i) (hg.1 x i) ?_
    have h1 := hn i
    rw [he, norm_neg, CoreLean.norm_I_smul] at h1
    linarith only [h1]
  show ((expU (Complex.I • meanV (expsG V y h x)) * holG V y h x (firstG h x) : GLN) : Mat) ∈ _
  rw [Units.val_mul]
  exact Submonoid.mul_mem _
    (expU_unitary (meanV_herm (card_ords_pos _) (fun i => (hn i).le.trans (by norm_num)) hh)) (G.unitary _ (hol _))

variable [NeZero N]

omit [NeZero N] in
/-- **The gauge-fixing function is real** at the configurations with values in `G` where the transports are good. -/
theorem gaugeFix_im {G : GaugeGroup N} {S : SeqDom} {n : ℕ} {V : Config N (nn (hS S) S.mT S.k n)}
    {B : Form1 N (nn (hS S) S.mT S.k n)} (hV : ∀ μ x, V μ x ∈ G.carrier) (hB : ∀ μ x, B μ x ∈ G.lie)
    (hg : ∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) →
      GoodAt V (up (hS S) S.mT S.k n y) (hS S) ∧ GoodAt (moveC V B) (up (hS S) S.mT S.k n y) (hS S)) :
    (gaugeFix S n V B).im = 0 := by
  have hW : ∀ μ x, moveC V B μ x ∈ G.carrier := fun μ x =>
    G.carrier.mul_mem (RetainedSmallField.expU_mem_of_lie (hB μ x)) (hV μ x)
  unfold gaugeFix gaugeTerm
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun y hy => ?_
  obtain ⟨h1, h2⟩ := hg y (Finset.mem_filter.1 hy).2
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  split_ifs
  · rw [aTerm, ntr_reW_of_unitary _ ?_, Complex.sub_im, Complex.one_im, Complex.ofReal_im, sub_zero]
    have h3 := trans_unitary hV h1 x
    have h4 := trans_unitary hW h2 x
    have e : (((trans V (up (hS S) S.mT S.k n y) (hS S) x)⁻¹ : GLN) : Mat) =
        star ((trans V (up (hS S) S.mT S.k n y) (hS S) x : GLN) : Mat) := by
      have h5 := mem_unitaryGroup_iff.1 h3
      exact Units.inv_eq_of_mul_eq_one_right h5
    rw [Units.val_mul, e]
    exact Submonoid.mul_mem _ h4 (Unitary.star_mem h3)
  · rfl

/-- **The density of the Haar measure at a small element of `𝔤` has a real logarithm.** -/
theorem log_detC_im {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats) :
    ∃ r : ℝ, 0 < r ∧ ∀ Z ∈ G.lie, ‖Z‖ < r → (Complex.log (detC hG Z)).im = 0 := by
  haveI := compactSpace_carrier G hGc
  obtain ⟨-, r, hr, H⟩ := haarDensity_holomorphic hG hGc
  refine ⟨r, hr, fun Z hZ hZn => ?_⟩
  obtain ⟨d, hd, h1, -⟩ := H ⟨Z, hZ⟩ hZn
  rw [show detC hG Z = (d : ℂ) from h1, ← Complex.ofReal_log hd.le, Complex.ofReal_im]

variable {h m k j : ℕ} {rM : ℝ} {G : GaugeGroup N}

/-- **`J_c(B)` is real** at a `𝔤`-valued `B` in a real setting. -/
theorem Jc_im (σ : CoordSetting G (r0 h rM) h m k j) (hh : 1 ≤ h) (hm : 1 ≤ m) (hj : j < k) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hreal : σ.IsReal) {r : ℝ}
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr h)) {c : Fin 4 × CoarseL h m k j} (hc : c ∈ σ.cset)
    {B : Form1 N (nn h m k j)} (hBg : ∀ ν z, B ν z ∈ G.lie) (hB : ‖B‖ ≤ a7 h rM / 2) : (Jc σ hG B c).im = 0 := by
  obtain ⟨-, -, hK, hqi, hpos, -, -⟩ := central_det σ hh hm hj hG hGc hreal hLog hrM hrMG hc hBg hB
  have hS : ∀ Z ∈ G.lie, (ContinuousLinearMap.id ℂ Mat - (σ.qinv c).comp (Kc σ B c)) Z ∈ G.lie := fun Z hZ => by
    show Z - σ.qinv c (Kc σ B c Z) ∈ G.lie
    rw [sub_eq_add_neg]
    exact hG.add_mem _ hZ _ (G.neg_mem_lie (hqi _ (hK _ hZ)))
  have e : restrictLie hG (ContinuousLinearMap.id ℂ Mat - (σ.qinv c).comp (Kc σ B c)) hS =
      1 - restrictLie hG (σ.qinv c) hqi ∘ₗ restrictLie hG (Kc σ B c) hK := by
    ext Z; rfl
  rw [Jc, detLie_lie hG _ hS, e, ← Complex.ofReal_log hpos.le, Complex.ofReal_im]

end RetainedUnit
end CoreLean

end

end
