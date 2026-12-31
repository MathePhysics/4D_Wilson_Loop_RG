module

public import CoreLean.WilsonLoop.Core.AverageOrderMoved
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.UnitsConj

/-!
# The fixed gauge in the transition

Core `eq:third-pair-gauge`. The second link is compared with a fixed
reference. The outer representative over the centre uses the full gauge
at zero. Taking the quotient cancels the reference, leaving two small
factors at each of the two parameters.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N m : ℕ} {G : GaugeGroup N}

/-- Put the real gauge at zero into the factorisation of
`ZoneSetup.inputs_of_currentMove`. The hypotheses are the factorisations
of `exists_family_thirdExcess` and `exists_gauge_eq_expU_mul`, with the
same reference on the segment (Core `prop:third-pair`(iii)). -/
theorem thirdCentreTransition {E : Finset (Site m)}
    {w k : ℂ → Site m → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {g u : Site m → (Matrix (Fin N) (Fin N) ℂ)ˣ} {b d q : Site m → ℝ}
    (hg : ∀ x ∈ E, g x = w 0 x)
    (hw : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ E, ∃ p ∈ G.complexified,
      ‖(p : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ b x ∧ w (y * Complex.I) x = p * k (y * Complex.I) x)
    (hk : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ E, ∃ l ∈ G.lieC,
      ‖l‖ ≤ d x ∧ k (y * Complex.I) x = expU (Complex.I • l) * u x)
    (hs : ∀ x ∈ E, let a := (1 + b x) * (1 + 2 * d x) - 1
      d x ≤ 1 ∧ a < 1 ∧ (a + a) / (1 - a) ≤ q x) :
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ E, ∃ p ∈ G.complexified,
      ‖(p : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ q x ∧ w (y * Complex.I) x = p * g x := by
  intro y hy x hx
  let a := (1 + b x) * (1 + 2 * d x) - 1
  obtain ⟨hd,ha,hq⟩ := hs x hx
  have part (v) (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
      ∃ r ∈ G.complexified, ‖(r : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a ∧
        w (v * Complex.I) x = r * u x := by
    obtain ⟨p,hp,hpb,ep⟩ := hw v hv x hx
    obtain ⟨l,hl,hld,el⟩ := hk v hv x hx
    refine ⟨p * expU (Complex.I • l), mul_mem hp (Subgroup.subset_closure ⟨_,hl,rfl⟩),
      ?_, by rw [ep, el, mul_assoc]⟩
    have he := (norm_expU_I_smul_sub_one_le_two_mul (hld.trans hd)).trans
      (mul_le_mul_of_nonneg_left hld (by norm_num))
    have hz : ‖(1 : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 0 := by simp
    simpa only [Units.val_mul, mul_one, add_zero, a] using norm_mul_mul_sub_one_le hpb he hz
  obtain ⟨r,hr,hrb,er⟩ := part y hy
  obtain ⟨r₀,hr₀,hr₀b,er₀⟩ := part 0 ⟨by norm_num, by norm_num⟩
  rw [Complex.ofReal_zero, zero_mul] at er₀
  refine ⟨r * r₀⁻¹, mul_mem hr (inv_mem hr₀), ?_, ?_⟩
  · rw [Units.val_mul]
    exact (Units.norm_mul_inv_sub_one_le _ _ hrb hr₀b ha).trans hq
  · rw [hg x hx, er₀, er, ← mul_assoc, inv_mul_cancel_right]

end CoreLean.WilsonLoop
