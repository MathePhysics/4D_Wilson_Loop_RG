module

public import CoreLean.ActionAxialData
public import CoreLean.SFCovariance
public import CoreLean.RetainedUnitCircSum
public import CoreLean.RelativeAverageG

@[expose] public section

/-! # The averages of `e^{iB₀}` up to gauge transformations

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:action-coefficient`(i), the upper bound, with
`eq:average-of-product-order` at `𝐔 = id`: the averaged configurations of `e^{iB₀}` are gauge transforms of the
exponentials of the relative averages, `M^l(e^{iB₀}) = (e^{iB^{(l)}})^{w_l}`, where `w₀ = id` and
`w_{l+1}(z) = w_l(Lz)v_l(Lz)` with the site factors `v_l` of `B^{(l)}` at `id` (`Mpow_moveC_gauge`), as long as the
relative averages lie in the ball of the logarithm. The gauge transformation `u` of `T^{(0)}` with `u(L^Jz) = w_J(z)⁻¹`
(`wfix`) removes the factors: `M^J((e^{iB₀})^u) = e^{iB^{(J)}}` (`Mpow_gauge_fix`). For real `B₀` whose relative
averages are small at every level, the relative averages are real, the factors lie in `G`, and the relative averages
lie in the ball of the logarithm (`gauge_data_real`, from `relAvg_mem_UX`, `relLog_mem_lie_UX`, `uniform_relAvg_near`
at `X = 0`).
* `wseq`, `Mpow_moveC_gauge`, `wfix`, `wfix_ups`, `Mpow_gauge_fix`, `gauge_data_real`. -/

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

/-- The accumulated site factors `w_l` of `e^{iB₀}` at `id`. -/
def wseq (B0 : Form1 N (nn h m k 0)) : ∀ l, Site (nn h m k l) → GLN
  | 0 => fun _ => 1
  | l + 1 => fun z => wseq B0 l (up h m k l z) *
      siteFactor oneC (Bseq h m k (fun _ => True) (fun W => LogM (W : Mat)) oneC B0 l) (up h m k l z) h

omit [NeZero N] in
/-- **`M^l(e^{iB₀}) = (e^{iB^{(l)}})^{w_l}`** (see the module documentation). -/
theorem Mpow_moveC_gauge (B0 : Form1 N (nn h m k 0)) (J : ℕ) (hJ : J ≤ k)
    (hsm : ∀ l < J, ∀ (κ : Fin 4) (z : Site (nn h m k (l + 1))),
      ‖((relAvg (oneC (N := N)) (Bseq h m k (fun _ => True) (fun W => LogM (W : Mat)) oneC B0 l)
        (up h m k l z) κ h : GLN) : Mat) - 1‖ < 1) :
    ∀ l ≤ J, Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) (moveC oneC B0) l =
      (moveC oneC (Bseq h m k (fun _ => True) (fun W => LogM (W : Mat)) oneC B0 l)).gauge (wseq h m k B0 l) := by
  intro l
  induction l with
  | zero =>
    intro _
    funext μ x
    show moveC oneC B0 μ x = 1 * moveC oneC B0 μ x * (1 : GLN)⁻¹
    rw [one_mul, _root_.inv_one, mul_one]
  | succ l ih =>
    intro hl
    have hlJ : l < J := by omega
    have hlk : l < k := by omega
    have IH := ih (by omega)
    have e1 : Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) (moveC oneC B0) (l + 1) =
        (Mcfg h m k (fun _ => True) (fun W => LogM (W : Mat)) l
          (moveC oneC (Bseq h m k (fun _ => True) (fun W => LogM (W : Mat)) oneC B0 l))).gauge
          (wseq h m k B0 l ∘ up h m k l) := by
      show Mcfg h m k _ _ l (Mpow h m k _ _ (moveC oneC B0) l) = _
      rw [IH, SFCov.Mcfg_gauge h m k l hlk]
    rw [e1]
    funext κ z
    have h1 : Mcfg h m k (fun _ => True) (fun W => LogM (W : Mat)) l
        (moveC oneC (Bseq h m k (fun _ => True) (fun W => LogM (W : Mat)) oneC B0 l)) κ z =
        avgM (moveC (oneC (N := N)) (Bseq h m k (fun _ => True) (fun W => LogM (W : Mat)) oneC B0 l))
          (up h m k l z) κ h := by
      rw [RetainedSmallField.SignedPerm.avgM_eq_avgG]; rfl
    have hR : relAvg (oneC (N := N)) (Bseq h m k (fun _ => True) (fun W => LogM (W : Mat)) oneC B0 l)
        (up h m k l z) κ h =
        expU (Complex.I • Bseq h m k (fun _ => True) (fun W => LogM (W : Mat)) oneC B0 (l + 1) κ z) := by
      have hs := hsm l hlJ κ z
      simp only [Bseq, LevelsBridge.mpow_oneC, relLog]
      ext1
      rw [expU_val, smul_smul]
      simp only [one_div, mul_inv_cancel₀ Complex.I_ne_zero, one_smul]
      rw [exp_LogM hs]
    simp only [Config.gauge, Function.comp_apply, h1, average_of_product, avgM_oneC, CoreLean.RetainedUnit.cPlus_up h m k l hlk, hR, wseq,
      moveC, oneC, mul_one]
    group

/-- A gauge transformation of `T^{(0)}` with `u(L^Jz) = w_J(z)⁻¹`. -/
def wfix (B0 : Form1 N (nn h m k 0)) (J : ℕ) : Site (nn h m k 0) → GLN := by
  classical
  exact fun x => if hx : ∃ z, SFCov.ups h m k J z = x then (wseq h m k B0 J hx.choose)⁻¹ else 1

omit [NeZero N] in
lemma wfix_ups (B0 : Form1 N (nn h m k 0)) {J : ℕ} (hJ : J ≤ k) (z : Site (nn h m k J)) :
    wfix h m k B0 J (SFCov.ups h m k J z) = (wseq h m k B0 J z)⁻¹ := by
  have hx : ∃ z', SFCov.ups h m k J z' = SFCov.ups h m k J z := ⟨z, rfl⟩
  unfold wfix
  rw [dite_eq_left hx, RetainedUnit.ups_injective' h m k J hJ hx.choose_spec]

omit [NeZero N] in
/-- **`M^J((e^{iB₀})^u) = e^{iB^{(J)}}`.** -/
theorem Mpow_gauge_fix (B0 : Form1 N (nn h m k 0)) (J : ℕ) (hJ : J ≤ k)
    (hsm : ∀ l < J, ∀ (κ : Fin 4) (z : Site (nn h m k (l + 1))),
      ‖((relAvg (oneC (N := N)) (Bseq h m k (fun _ => True) (fun W => LogM (W : Mat)) oneC B0 l)
        (up h m k l z) κ h : GLN) : Mat) - 1‖ < 1) :
    Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) ((moveC oneC B0).gauge (wfix h m k B0 J)) J =
      moveC oneC (Bseq h m k (fun _ => True) (fun W => LogM (W : Mat)) oneC B0 J) := by
  rw [SFCov.Mpow_gauge h m k _ _ J hJ, Mpow_moveC_gauge h m k B0 J hJ hsm J le_rfl]
  funext μ x
  simp only [Config.gauge, Function.comp_apply, wfix_ups h m k B0 hJ]
  group

omit [NeZero N] in
/-- **The real case** (see the module documentation). -/
theorem gauge_data_real (G : GaugeGroup N) (hGc : IsClosed G.mats) :
    ∃ c : ℝ, 0 < c ∧ ∀ (B0 : Form1 N (nn h m k 0)) (J : ℕ), J ≤ k → (∀ μ x, B0 μ x ∈ G.lie) →
      (∀ l ≤ J, ‖Bseq h m k (fun _ => True) (fun W => LogM (W : Mat)) oneC B0 l‖ < c) →
      (∀ l ≤ J, ∀ μ x, Bseq h m k (fun _ => True) (fun W => LogM (W : Mat)) oneC B0 l μ x ∈ G.lie) ∧
      (∀ l ≤ J, ∀ z, wseq h m k B0 l z ∈ G.carrier) ∧
      (∀ l < J, ∀ (κ : Fin 4) (z : Site (nn h m k (l + 1))),
        ‖((relAvg (oneC (N := N)) (Bseq h m k (fun _ => True) (fun W => LogM (W : Mat)) oneC B0 l)
          (up h m k l z) κ h : GLN) : Mat) - 1‖ < 1) := by
  have hM := fun μ : Fin 4 => relAvg_mem_UX (N := N) G hGc h μ
  have hL := fun μ : Fin 4 => relLog_mem_lie_UX (N := N) G hGc h μ
  have hR := fun μ : Fin 4 => uniform_relAvg_near (N := N) (ρ := 1 / 2) (by norm_num) h μ
  choose cM hcM HM using hM
  choose cL hcL HL using hL
  choose cR hcR HR using hR
  let c : ℝ := Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ (fun μ => min (cM μ) (min (cL μ) (cR μ)))
  have hc : 0 < c := (Finset.lt_inf'_iff _).2 fun μ _ => lt_min (hcM μ) (lt_min (hcL μ) (hcR μ))
  have hcμ : ∀ μ, c ≤ cM μ ∧ c ≤ cL μ ∧ c ≤ cR μ := fun μ => by
    have := Finset.inf'_le (fun μ => min (cM μ) (min (cL μ) (cR μ))) (Finset.mem_univ μ)
    exact ⟨this.trans (min_le_left _ _), this.trans ((min_le_right _ _).trans (min_le_left _ _)),
      this.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨c, hc, fun B0 J hJ hB0 hsmall => ?_⟩
  have hX0 : ∀ {n : ℕ} [NeZero n] (μ : Fin 4) (z : Site n), (0 : Fin 4 → Site n → Mat) μ z ∈ G.lie :=
    fun _ _ => G.zero_mem_lie
  -- the relative averages are real
  have hreal : ∀ l ≤ J, ∀ μ x, Bseq h m k (fun _ => True) (fun W => LogM (W : Mat)) oneC B0 l μ x ∈ G.lie := by
    intro l
    induction l with
    | zero => intro _; exact hB0
    | succ l ih =>
      intro hl κ z
      have hB := hsmall l (by omega)
      have e : Bseq h m k (fun _ => True) (fun W => LogM (W : Mat)) oneC B0 (l + 1) κ z =
          relLog (UX (N := N) (0 : Fin 4 → Site (nn h m k l) → Mat))
            (Bseq h m k (fun _ => True) (fun W => LogM (W : Mat)) oneC B0 l) (up h m k l z) κ h := by
        simp only [Bseq, LevelsBridge.mpow_oneC, UX, RelativeAverage.moveC_zero]
      rw [e]
      exact HL κ (up h m k l z) 0 _ hX0 (ih (by omega)) (by rw [norm_zero]; exact hcL κ)
        (hB.trans_le (hcμ κ).2.1)
  refine ⟨hreal, ?_, ?_⟩
  · intro l
    induction l with
    | zero => intro _ _; exact G.carrier.one_mem
    | succ l ih =>
      intro hl z
      have hB := hsmall l (by omega)
      have hv := (HM 0 (up h m k l z) 0 _ hX0 (hreal l (by omega)) (by rw [norm_zero]; exact hcM 0)
        (hB.trans_le (hcμ 0).1)).1
      have e : UX (N := N) (0 : Fin 4 → Site (nn h m k l) → Mat) = oneC := RelativeAverage.moveC_zero _
      rw [e] at hv
      exact G.carrier.mul_mem (ih (by omega) _) hv
  · intro l hl κ z
    have hB := hsmall l (by omega)
    have hr := HR κ (up h m k l z) 0 _ (by rw [norm_zero]; exact hcR κ) (hB.trans_le (hcμ κ).2.2)
    have e : UX (N := N) (0 : Fin 4 → Site (nn h m k l) → Mat) = oneC := RelativeAverage.moveC_zero _
    rw [e] at hr
    linarith only [hr]

end ActionAxial
end CoreLean

end
