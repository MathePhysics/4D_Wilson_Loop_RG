module

public import CoreLean.BlockInverseParam

@[expose] public section

/-! # `lem:block-inverse-walks`(ii): the inverse on a set of bonds as a function of the operator

For a set `T` of bonds and an operator `F` on the data, `gamOf T F = (F + 1 − 1_T)^{-1} − (1 − 1_T)` (`Ring.inverse`,
`0` at a non-invertible operator). If `F = 1_TF1_T` has an inverse `Γ₀` on the functions on `T`, then `F + 1 − 1_T` is
invertible with the inverse `Γ₀ + 1 − 1_T`, and `gamOf T F = Γ₀` (`gamOf_eq`). As a function of `F`, `gamOf T` is
holomorphic at the invertible points (`analyticAt_inverse`; `gamOf_analyticAt`), and it is defined at every quadruple,
so that the families of `lem:block-inverse-walks`(ii) depend on the quadruple through `F` only. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SequenceIndex
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Dat" => (LBond S → Mat) →L[ℂ] (LBond S → Mat)

/-- `1 − 1_T`. -/
def compRestr (T : Set (LBond S)) : Dat := ContinuousLinearMap.id ℂ _ - restrBonds T

/-- **The inverse on `T` as a function of the operator**: `(F + 1 − 1_T)^{-1} − (1 − 1_T)`. -/
def gamOf (T : Set (LBond S)) (F : Dat) : Dat := Ring.inverse (F + compRestr T) - compRestr T

lemma restr_idem (T : Set (LBond S)) : (restrBonds (N := N) T).comp (restrBonds T) = restrBonds T := by
  ext1 f
  funext c
  simp only [ContinuousLinearMap.comp_apply, restr_apply]
  split_ifs <;> rfl

lemma restr_compRestr (T : Set (LBond S)) : (restrBonds (N := N) T).comp (compRestr T) = 0 := by
  rw [compRestr, ContinuousLinearMap.comp_sub, restr_idem, ContinuousLinearMap.comp_id, sub_self]

lemma compRestr_restr (T : Set (LBond S)) : (compRestr (N := N) T).comp (restrBonds T) = 0 := by
  rw [compRestr, ContinuousLinearMap.sub_comp, restr_idem, ContinuousLinearMap.id_comp, sub_self]

lemma compRestr_idem (T : Set (LBond S)) : (compRestr (N := N) T).comp (compRestr T) = compRestr T := by
  rw [compRestr, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_sub,
    restr_idem, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  abel

/-- **`gamOf` is the inverse on `T`** when there is one. -/
theorem gamOf_eq (T : Set (LBond S)) (F Γ₀ : Dat) (hFl : (restrBonds T).comp F = F)
    (hFr : F.comp (restrBonds T) = F) (h1 : F.comp Γ₀ = restrBonds T) (h2 : Γ₀.comp F = restrBonds T)
    (h3 : Γ₀.comp (restrBonds T) = Γ₀) (h4 : (restrBonds T).comp Γ₀ = Γ₀) :
    IsUnit (F + compRestr T) ∧ gamOf T F = Γ₀ := by
  have hFc : F.comp (compRestr T) = 0 := by rw [← hFr, ContinuousLinearMap.comp_assoc, restr_compRestr,
    ContinuousLinearMap.comp_zero]
  have hcF : (compRestr T).comp F = 0 := by rw [← hFl, ← ContinuousLinearMap.comp_assoc, compRestr_restr,
    ContinuousLinearMap.zero_comp]
  have hΓc : Γ₀.comp (compRestr T) = 0 := by rw [← h3, ContinuousLinearMap.comp_assoc, restr_compRestr,
    ContinuousLinearMap.comp_zero]
  have hcΓ : (compRestr T).comp Γ₀ = 0 := by rw [← h4, ← ContinuousLinearMap.comp_assoc, compRestr_restr,
    ContinuousLinearMap.zero_comp]
  have hsum : restrBonds T + compRestr T = (1 : Dat) := by rw [compRestr]; abel_nf; rfl
  have hr : (F + compRestr T) * (Γ₀ + compRestr T) = 1 := by
    show (F + compRestr T).comp (Γ₀ + compRestr T) = 1
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add, h1, hFc, hcΓ,
      compRestr_idem, add_zero, zero_add, hsum]
  have hl : (Γ₀ + compRestr T) * (F + compRestr T) = 1 := by
    show (Γ₀ + compRestr T).comp (F + compRestr T) = 1
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add, h2, hΓc, hcF,
      compRestr_idem, add_zero, zero_add, hsum]
  let u : Datˣ := ⟨F + compRestr T, Γ₀ + compRestr T, hr, hl⟩
  refine ⟨⟨u, rfl⟩, ?_⟩
  rw [gamOf, show F + compRestr T = (u : Dat) from rfl, Ring.inverse_unit]
  show Γ₀ + compRestr T - compRestr T = Γ₀
  abel

/-- **`gamOf` is holomorphic** along a holomorphic family of operators at an invertible point. -/
theorem gamOf_analyticAt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] (T : Set (LBond S)) {F : W → Dat}
    {w₀ : W} (hF : AnalyticAt ℂ F w₀) (hu : IsUnit (F w₀ + compRestr T)) :
    AnalyticAt ℂ (fun w => gamOf T (F w)) w₀ := by
  have h1 : AnalyticAt ℂ (fun w => F w + compRestr T) w₀ := hF.add analyticAt_const
  have h2 : AnalyticAt ℂ (fun w => Ring.inverse (F w + compRestr T)) w₀ :=
    (analyticAt_inverse (𝕜 := ℂ) (A := Dat) hu.unit).comp_of_eq h1 (by rw [IsUnit.unit_spec])
  exact h2.sub analyticAt_const

end WalkFamilies
end CoreLean

end
