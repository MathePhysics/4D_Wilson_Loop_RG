import CoreLean.LevelsBridge
import CoreLean.RelativeAverageTrivial
import CoreLean.UnitLatticeIVIso
import CoreLean.PairConcrete
import CoreLean.ChartLog
import CoreLean.RetainedUnitForm

/-! # The averages of a configuration in the axial gauge of the trivial configuration

BALABAN_CORE.tex (`7b1bc7ee4571`), `eq:average-of-product`: "`M(e^{iB}𝐔)(c) = v(c₋)𝓜_𝐔(A)(c)M(𝐔)(c)v(c₊)⁻¹`", with the
site factors `v` the means of the logarithms of the transports. If the transports of the averaged configurations
`M^l(e^{iB₀})` are trivial at every level below `J` (the configuration is in the axial gauge of `id`), the site factors
are `id`, and the averages are the exponentials of the relative averages: `M^l(e^{iB₀}) = e^{iB^{(l)}}` with
`B^{(l+1)} = i⁻¹log𝓜_{id}(B^{(l)})` (`PairConcrete.Bseq`), as long as the relative averages lie in the ball of the
logarithm (the averages near `id`; `Mpow_moveC_axial`).
* `cPlus_up`, `siteFactor_oneC_axial`, `Mpow_moveC_axial`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace ActionAxial

open MultiscaleAverages RelativeAverage AverageHolo LatticePaths PairConcrete BlockPaths

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable (h m k : ℕ)

lemma cPlus_up (j : ℕ) (hj : j < k) (y : Site (nn h m k (j + 1))) (κ : Fin 4) :
    cPlus (up h m k j y) κ h = up h m k j (y + unit _ κ) := by
  rw [LevelsBridge.up_add h m k j hj, RetainedUnit.up_unit]
  unfold cPlus ofs
  funext ν
  simp [Pi.single_apply, unit]

omit [NeZero N] in
/-- **The site factor is `id` where the transports are trivial.** -/
lemma siteFactor_oneC_axial {n : ℕ} [NeZero n] (B : Fin 4 → Site n → Mat) (y : Site n)
    (htr : ∀ x : Pts h, trans (moveC (oneC (N := N)) B) y h x = 1) : siteFactor oneC B y h = 1 := by
  unfold siteFactor
  have h1 : ∀ x : Pts h, trans (oneC (N := N) (n := n)) y h x = 1 := fun x => by
    have := trans_oneC_zero (N := N) (n := n) y h x
    rwa [RelativeAverage.moveC_zero] at this
  have hL : LogM (1 : Mat) = 0 := by simp [LogM]
  simp only [htr, h1, _root_.inv_one, mul_one, Units.val_one, hL, Finset.sum_const_zero, smul_zero]
  ext1
  simp

omit [NeZero N] in
/-- **One level**: if `M^l(e^{iB₀}) = e^{iB^{(l)}}` and the transports of `M^l(e^{iB₀})` are trivial, then
`M^{l+1}(e^{iB₀}) = 𝓜_{id}(B^{(l)})`. -/
lemma Mpow_succ_relAvg (B0 : Form1 N (nn h m k 0)) (l : ℕ) (hl : l < k)
    (IH : Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) (moveC oneC B0) l =
      moveC oneC (Bseq h m k (fun _ => True) (fun W => LogM (W : Mat)) oneC B0 l))
    (hax : ∀ (z : Site (nn h m k (l + 1))) (x : Pts h),
      trans (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) (moveC oneC B0) l) (up h m k l z) h x = 1)
    (κ : Fin 4) (z : Site (nn h m k (l + 1))) :
    Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) (moveC oneC B0) (l + 1) κ z =
      relAvg (oneC (N := N)) (Bseq h m k (fun _ => True) (fun W => LogM (W : Mat)) oneC B0 l) (up h m k l z) κ h := by
  have h1 : Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) (moveC oneC B0) (l + 1) κ z =
      avgM (moveC (oneC (N := N)) (Bseq h m k (fun _ => True) (fun W => LogM (W : Mat)) oneC B0 l))
        (up h m k l z) κ h := by
    show Mcfg h m k _ _ l (Mpow h m k _ _ (moveC oneC B0) l) κ z = _
    rw [IH, RetainedSmallField.SignedPerm.avgM_eq_avgG]
    rfl
  have htr : ∀ w : Site (nn h m k (l + 1)), ∀ x : Pts h,
      trans (moveC (oneC (N := N)) (Bseq h m k (fun _ => True) (fun W => LogM (W : Mat)) oneC B0 l))
        (up h m k l w) h x = 1 := fun w x => by
    rw [← IH]; exact hax w x
  have hvm := siteFactor_oneC_axial h _ (up h m k l z) (htr z)
  have hvp : siteFactor oneC (Bseq h m k (fun _ => True) (fun W => LogM (W : Mat)) oneC B0 l)
      (cPlus (up h m k l z) κ h) h = 1 := by
    rw [cPlus_up h m k l hl]
    exact siteFactor_oneC_axial h _ _ (htr _)
  rw [h1, average_of_product, hvm, hvp, avgM_oneC]
  simp only [one_mul, mul_one, _root_.inv_one]

omit [NeZero N] in
/-- **The averages in the axial gauge of `id`** (see the module documentation). -/
theorem Mpow_moveC_axial (B0 : Form1 N (nn h m k 0)) (J : ℕ) (hJ : J ≤ k)
    (hax : ∀ l < J, ∀ (z : Site (nn h m k (l + 1))) (x : Pts h),
      trans (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) (moveC oneC B0) l) (up h m k l z) h x = 1)
    (hsm : ∀ l < J, ∀ (κ : Fin 4) (z : Site (nn h m k (l + 1))),
      ‖((Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) (moveC oneC B0) (l + 1) κ z : GLN) : Mat) - 1‖ < 1) :
    ∀ l ≤ J, Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) (moveC oneC B0) l =
      moveC oneC (Bseq h m k (fun _ => True) (fun W => LogM (W : Mat)) oneC B0 l) := by
  intro l
  induction l with
  | zero => intro _; rfl
  | succ l ih =>
    intro hl
    have hlJ : l < J := by omega
    have IH := ih (by omega)
    funext κ z
    -- the average of the moved configuration
    have h1 : Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) (moveC oneC B0) (l + 1) κ z =
        avgM (moveC (oneC (N := N)) (Bseq h m k (fun _ => True) (fun W => LogM (W : Mat)) oneC B0 l))
          (up h m k l z) κ h := by
      show Mcfg h m k _ _ l (Mpow h m k _ _ (moveC oneC B0) l) κ z = _
      rw [IH, RetainedSmallField.SignedPerm.avgM_eq_avgG]
      rfl
    -- the site factors are trivial
    have htr : ∀ w : Site (nn h m k (l + 1)), ∀ x : Pts h,
        trans (moveC (oneC (N := N)) (Bseq h m k (fun _ => True) (fun W => LogM (W : Mat)) oneC B0 l))
          (up h m k l w) h x = 1 := fun w x => by
      rw [← IH]; exact hax l hlJ w x
    have hvm := siteFactor_oneC_axial h _ (up h m k l z) (htr z)
    have hvp : siteFactor oneC (Bseq h m k (fun _ => True) (fun W => LogM (W : Mat)) oneC B0 l)
        (cPlus (up h m k l z) κ h) h = 1 := by
      rw [cPlus_up h m k l (by omega)]
      exact siteFactor_oneC_axial h _ _ (htr _)
    have hR : Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) (moveC oneC B0) (l + 1) κ z =
        relAvg (oneC (N := N)) (Bseq h m k (fun _ => True) (fun W => LogM (W : Mat)) oneC B0 l) (up h m k l z) κ h := by
      rw [h1, average_of_product, hvm, hvp, avgM_oneC]
      simp only [one_mul, mul_one, _root_.inv_one]
    have hsm' := hsm l hlJ κ z
    rw [hR] at hsm' ⊢
    -- the relative average is the exponential of its logarithm
    show _ = expU (Complex.I • Bseq h m k (fun _ => True) (fun W => LogM (W : Mat)) oneC B0 (l + 1) κ z) *
      oneC κ z
    simp only [Bseq, LevelsBridge.mpow_oneC, relLog]
    ext1
    rw [Units.val_mul, expU_val, smul_smul]
    simp only [one_div, mul_inv_cancel₀ Complex.I_ne_zero, one_smul]
    rw [exp_LogM hsm']
    simp [oneC]

omit [NeZero N] in
/-- **The relative averages are the logarithms of the averages** in the axial gauge of `id`. -/
theorem Bseq_eq_log (B0 : Form1 N (nn h m k 0)) (J : ℕ) (hJ : J ≤ k)
    (hax : ∀ l < J, ∀ (z : Site (nn h m k (l + 1))) (x : Pts h),
      trans (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) (moveC oneC B0) l) (up h m k l z) h x = 1)
    (hsm : ∀ l < J, ∀ (κ : Fin 4) (z : Site (nn h m k (l + 1))),
      ‖((Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) (moveC oneC B0) (l + 1) κ z : GLN) : Mat) - 1‖ < 1) :
    ∀ l < J, ∀ (κ : Fin 4) (z : Site (nn h m k (l + 1))),
      Bseq h m k (fun _ => True) (fun W => LogM (W : Mat)) oneC B0 (l + 1) κ z =
        (1 / Complex.I) • LogM ((Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) (moveC oneC B0) (l + 1) κ z :
          GLN) : Mat) := by
  intro l hl κ z
  have IH := Mpow_moveC_axial h m k B0 J hJ hax hsm l hl.le
  rw [Mpow_succ_relAvg h m k B0 l (by omega) IH (hax l hl) κ z]
  simp only [Bseq, LevelsBridge.mpow_oneC, relLog]

end ActionAxial
end CoreLean

end
