module

public import CoreLean.CompressedInverse

@[expose] public section

/-! The right resolvent identity on a retained fine space. -/

namespace CoreLean.WalkLocal

open CompressedInverse

/-- Put the uncorrected Green response next to the source, so the first
correction can be evaluated on its weaker rough-input size. -/
theorem retained_landau_right_resolvent {E : Type*} [AddCommGroup E] [Module ℂ E]
    (P T C : Module.End ℂ E) (hP : ∀ x, P (P x) = P x)
    (hT : IsUnit (ckern P T)) (hF : IsUnit (ckern P (T - C))) :
    let G := cinv P T
    let F := cinv P (T - C)
    F = G + F ∘ₗ C ∘ₗ G := by
  intro G F
  apply LinearMap.ext
  intro A
  change F A = G A + F (C (G A))
  have hPG : P (G A) = G A := P_cinv (T := T) hP A
  have hFP (x : E) : F (P x) = F x := cinv_P (T := T - C) hP x
  have hTG : P (T (G A)) = P A := P_T_cinv hP hT A
  have hFT : F (T (G A)) = F A := by rw [← hFP (T (G A)), hTG, hFP A]
  have hSolve : F ((T - C) (G A)) = G A := by
    have hh := cinv_T_P hP hF (G A)
    rw [hPG] at hh
    exact hh
  rw [LinearMap.sub_apply, map_sub, hFT] at hSolve
  exact sub_eq_iff_eq_add.mp hSolve

/-- A correction evaluated on the rough uncorrected response controls
the difference of the two Green responses in the full weighted size. -/
theorem retained_landau_rough_correction_difference {E : Type*} [AddCommGroup E] [Module ℂ E]
    (P T C : Module.End ℂ E) (hP : ∀ x, P (P x) = P x)
    (hT : IsUnit (ckern P T)) (hF : IsUnit (ckern P (T - C))) (size : E → ℝ) :
    let G := cinv P T
    let F := cinv P (T - C)
    (∀ A, size (F A) ≤ 2 * size (G A)) →
    ∀ A, size (F A - G A) ≤ 2 * size (G (C (G A))) := by
  intro G F hRelative A
  have h := LinearMap.congr_fun (retained_landau_right_resolvent P T C hP hT hF) A
  change F A = G A + F (C (G A)) at h
  have hDiff : F A - G A = F (C (G A)) := by rw [h, add_sub_cancel_left]
  rw [hDiff]
  exact hRelative _

end CoreLean.WalkLocal
