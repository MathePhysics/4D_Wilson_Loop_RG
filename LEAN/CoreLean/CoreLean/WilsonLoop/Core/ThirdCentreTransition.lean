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

/-- Put the real gauge `g` of the centre into the factorisation of
`ZoneSetup.inputs_of_currentMove`. The centre is the third configuration of the gauge field itself, not a member of the family;
its gauge has the factorisation of the members. The hypotheses are the factorisations
of `exists_family_thirdExcess` and `exists_gauge_eq_expU_mul`, with the
same reference on the segment (Core `prop:third-pair`(iii)). -/
theorem thirdCentreTransition {E : Finset (Site m)}
    {w k : ℂ → Site m → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {g u : Site m → (Matrix (Fin N) (Fin N) ℂ)ˣ} {b d q : Site m → ℝ}
    (hg₀ : ∀ x ∈ E, ∃ a ∈ G.complexified, ∃ l ∈ G.lieC, ‖(a : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ b x ∧ ‖l‖ ≤ d x ∧ g x = a * expU (Complex.I • l) * u x)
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
  have part {p : (Matrix (Fin N) (Fin N) ℂ)ˣ} {l : Matrix (Fin N) (Fin N) ℂ} (hp : p ∈ G.complexified) (hl : l ∈ G.lieC)
      (hpb : ‖(p : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ b x) (hld : ‖l‖ ≤ d x) :
      p * expU (Complex.I • l) ∈ G.complexified ∧ ‖((p * expU (Complex.I • l) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a := by
    refine ⟨mul_mem hp (Subgroup.subset_closure ⟨_,hl,rfl⟩), ?_⟩
    have he := (norm_expU_I_smul_sub_one_le_two_mul (hld.trans hd)).trans
      (mul_le_mul_of_nonneg_left hld (by norm_num))
    have hz : ‖(1 : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 0 := by simp
    simpa only [Units.val_mul, mul_one, add_zero, a] using norm_mul_mul_sub_one_le hpb he hz
  obtain ⟨p,hp,hpb,ep⟩ := hw y hy x hx
  obtain ⟨l,hl,hld,el⟩ := hk y hy x hx
  obtain ⟨p₀,hp₀,l₀,hl₀,hpb₀,hld₀,eg⟩ := hg₀ x hx
  obtain ⟨hr,hrb⟩ := part hp hl hpb hld
  obtain ⟨hr₀,hr₀b⟩ := part hp₀ hl₀ hpb₀ hld₀
  refine ⟨p * expU (Complex.I • l) * (p₀ * expU (Complex.I • l₀))⁻¹, mul_mem hr (inv_mem hr₀), ?_, ?_⟩
  · rw [Units.val_mul]
    exact (Units.norm_mul_inv_sub_one_le _ _ hrb hr₀b ha).trans hq
  · rw [eg, ep, el, ← mul_assoc _ _ (u x), ← mul_assoc _ _ (u x), inv_mul_cancel_right]

end CoreLean.WilsonLoop
