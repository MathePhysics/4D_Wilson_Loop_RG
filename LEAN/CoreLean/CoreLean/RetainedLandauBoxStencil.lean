module

public import CoreLean.RetainedLandauBoxExtension

@[expose] public section

/-! The fine difference and current stencils commute with reduction of the cover. -/

namespace CoreLean.RetainedGauge

open Lattices SequenceAverages LatticePaths RelativeAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

local notation "Mat[" N "]" => Matrix (Fin N) (Fin N) ℂ

theorem reduceCover_sub (n : ℕ) (x y : CoverSite) :
    reduceCover n (x - y) = reduceCover n x - reduceCover n y := by
  funext μ
  exact Int.cast_sub (x μ) (y μ)

theorem reduceCover_zero (n : ℕ) : reduceCover n 0 = 0 := by
  funext μ
  exact Int.cast_zero

/-- Sampling a stencil recovers every offset used by a fine second difference. -/
theorem coverStencil_small_offset {E : Type*} (F : Fin 4 → CoverSite → E) (x d : CoverSite)
    (h : ∀ ν, |d ν| ≤ 2) (μ : Fin 4) : coverStencil F x μ (reduceCover 8 d) = F μ (x + d) := by
  unfold coverStencil
  congr 1
  funext ν
  have hν := abs_le.mp (h ν)
  have hv : ((reduceCover 8 d ν).val : ℤ) = d ν % 8 := ZMod.val_intCast (d ν)
  change x ν + (if (reduceCover 8 d ν).val < 4 then ((reduceCover 8 d ν).val : ℤ)
    else ((reduceCover 8 d ν).val : ℤ) - 8) = x ν + d ν
  split_ifs <;> omega

theorem coverStencil_minus_unit {E : Type*} (F : Fin 4 → CoverSite → E) (x : CoverSite)
    (μ ν : Fin 4) : coverStencil F x μ (-unit 8 ν) = F μ (x - coverUnit ν) := by
  rw [← zero_sub (unit 8 ν)]
  rw [← reduceCover_unit, ← reduceCover_zero, ← reduceCover_sub,
    coverStencil_small_offset F x _ (by intro i; by_cases h : i = ν <;> simp [coverUnit, h]),
    add_zero_sub]

theorem coverStencil_minus_add {E : Type*} (F : Fin 4 → CoverSite → E) (x : CoverSite)
    (μ ν κ : Fin 4) : coverStencil F x μ (-unit 8 ν + unit 8 κ) =
      F μ (x - coverUnit ν + coverUnit κ) := by
  have hAbs (i : Fin 4) : |(0 - coverUnit ν + coverUnit κ) i| ≤ 2 := by
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, coverUnit, Pi.single_apply]
    split_ifs <;> norm_num
  rw [← zero_sub (unit 8 ν)]
  rw [← reduceCover_unit, ← reduceCover_unit, ← reduceCover_zero, ← reduceCover_sub,
    ← reduceCover_add, coverStencil_small_offset F x _ hAbs]
  congr 1
  abel

/-- The cover current is the torus current whenever its six plaquettes lie inside
the embedded region. -/
theorem coverFieldOnTorus_current {N n : ℕ} [NeZero n] {G : GaugeGroup N}
    (hG : G.LieInput) (a : ℝ) (P : Set CoverSite) (U : Fin 4 → CoverSite → (Mat[N])ˣ)
    (hP : Set.InjOn (reduceCover n) P) (μ : Fin 4) (x : CoverSite)
    (hSix : ∀ ν, ν ≠ μ → CoverPlaqIn P ν μ x ∧ CoverPlaqIn P ν μ (x - coverUnit ν)) :
    current (a : ℂ) hG (coverFieldOnTorus n P U) μ (reduceCover n x) = coverCurrent hG a U μ x := by
  unfold coverCurrent current Ds2
  refine Finset.sum_congr rfl fun ν _ => ?_
  split_ifs with hν
  · obtain ⟨h₁, h₂⟩ := hSix ν hν
    have hB : x - coverUnit ν + coverUnit ν ∈ P := by simpa only [sub_add_cancel] using h₁.1
    have hRed : reduceCover n (x - coverUnit ν) = reduceCover n x - unit n ν := by
      rw [reduceCover_sub, reduceCover_unit]
    have hPlaq : coverPlaquette U ν μ (x - coverUnit ν) =
        plaq (coverStencil U x) ν μ (-unit 8 ν) := by
      simp [coverPlaquette, plaq_eq, coverStencil_zero, coverStencil_unit,
        coverStencil_minus_unit, coverStencil_minus_add, sub_add_cancel]
    rw [Dbw, Dbw]
    simp only [Config.val, Bool.false_eq_true, ite_false, curv, ← hRed, zero_sub,
      coverFieldOnTorus_inside P U hP ν h₂.1 hB, coverStencil_minus_unit,
      coverFieldOnTorus_plaquette P U hP ν μ h₁, coverFieldOnTorus_plaquette P U hP ν μ h₂, hPlaq]
    rfl
  · rfl

/-- The four cover estimates use exactly the torus difference stencils at the reduced point. -/
theorem coverGaugeBounds_pullback {N n : ℕ} [NeZero n] (P : Set CoverSite) (a₀ a K : ℝ)
    (A : Form1 N n)
    (h : ∀ μ x, x ∈ P →
      let y := reduceCover n x
      a * ‖A μ y‖ ≤ K ∧
      (∀ ν : Fin 4, a ^ 2 * ‖Dfw (a₀ : ℂ) oneC ν (A μ) y‖ ≤ K) ∧
      a ^ 3 * ‖Ds2 (a₀ : ℂ) oneC (D1 (a₀ : ℂ) oneC A) μ y‖ ≤ K ∧
      a ^ 3 * ‖Lap (a₀ : ℂ) oneC (A μ) y‖ ≤ K) :
    CoverGaugeBounds P a₀ a K (fun μ x => A μ (reduceCover n x)) := by
  intro μ x hx
  let F : Fin 4 → CoverSite → Mat[N] := fun ν z => A ν (reduceCover n z)
  let y := reduceCover n x
  let X := coverStencil F x
  have hz (ν) : X ν 0 = A ν y := coverStencil_zero F x ν
  have hp (ν κ) : X ν (unit 8 κ) = A ν (y + unit n κ) :=
    (coverStencil_unit F x ν κ).trans (congrArg (A ν) (reduceCover_step n x κ))
  have hm (ν κ) : X ν (-unit 8 κ) = A ν (y - unit n κ) := by
    rw [show X ν (-unit 8 κ) = F ν (x - coverUnit κ) from coverStencil_minus_unit F x ν κ]
    simp only [F, y, reduceCover_sub, reduceCover_unit]
  have hmix (ν κ d) : X ν (-unit 8 κ + unit 8 d) = A ν (y - unit n κ + unit n d) := by
    rw [show X ν (-unit 8 κ + unit 8 d) = F ν (x - coverUnit κ + coverUnit d) from
      coverStencil_minus_add F x ν κ d]
    simp only [F, y, reduceCover_step, reduceCover_sub, reduceCover_unit]
  have hFW (ν) : Dfw (a₀ : ℂ) oneC ν (X μ) 0 = Dfw (a₀ : ℂ) oneC ν (A μ) y := by
    simp [Dfw, oneC, hz, hp]
  have hSecond : Ds2 (a₀ : ℂ) oneC (D1 (a₀ : ℂ) oneC X) μ 0 =
      Ds2 (a₀ : ℂ) oneC (D1 (a₀ : ℂ) oneC A) μ y := by
    unfold Ds2
    refine Finset.sum_congr rfl fun ν _ => ?_
    split_ifs
    · simp [Dbw, Config.val, oneC, D1, Dfw, hz, hp, hm, hmix, sub_add_cancel]
    · rfl
  have hLap : Lap (a₀ : ℂ) oneC (X μ) 0 = Lap (a₀ : ℂ) oneC (A μ) y := by
    unfold Lap
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp [Dbw, Config.val, oneC, Dfw, hp, hz, hm, sub_add_cancel]
  obtain ⟨hValue, hForward, hCurl, hLaplace⟩ := h μ x hx
  exact ⟨hValue, fun ν => by rw [hFW]; exact hForward ν, by rw [hSecond]; exact hCurl,
    by rw [hLap]; exact hLaplace⟩

end

end CoreLean.RetainedGauge
