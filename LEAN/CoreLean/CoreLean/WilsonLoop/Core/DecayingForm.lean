module

public import CoreLean.WilsonLoop.Core.LocalisedSetting
public import CoreLean.WilsonLoop.Core.RegularFields
public import CoreLean.WilsonLoop.Core.SequenceSiteDistance

/-!
# Forms which decay in the weighted distance from a set

Core, `lem:kept-anchors`(i) and `lem:chain-far`, "The recursion": the fields of a chain decay in the weighted distance from the treated components.

## Main definitions

* `DomainSeq.IsDecayingForm`: a form with values in `𝔤^c` which decays from a set.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

/-- **A form which decays from a set** (Core, `lem:chain-far`, "The recursion", the bound of `N(𝐇_i; z)`), with values in `𝔤^c`, in the units of the sequence `D`. -/
def DomainSeq.IsDecayingForm (G : GaugeGroup N) {S : Scales} {e e₀ R R₀ : ℕ} {he : e ≤ S.mT} {he₀ : e₀ ≤ S.mT} [NeZero R₀] (D : DomainSeq S e he R) (D₀ : DomainSeq S e₀ he₀ R₀) (E T : Finset (Site S.size)) (A γ : ℝ) (H : Form1 N S.size) : Prop :=
  ∀ b ∈ bondsIn E, H b.1 b.2 ∈ G.lieC ∧ ∀ r : ℝ, (∀ v ∈ T, r ≤ D₀.siteDist b.2 v) → D.spacingAt b.2 * ‖H b.1 b.2‖ ≤ A * Real.exp (-(γ * r))

/-- A decaying form on a smaller set, with a larger number and a smaller rate. -/
theorem DomainSeq.IsDecayingForm.mono {G : GaugeGroup N} {S : Scales} {e e₀ R R₀ : ℕ} {he : e ≤ S.mT} {he₀ : e₀ ≤ S.mT} [NeZero R₀] {D : DomainSeq S e he R} {D₀ : DomainSeq S e₀ he₀ R₀} {E E' T : Finset (Site S.size)} {A A' γ γ' : ℝ} {H : Form1 N S.size} (h : D.IsDecayingForm G D₀ E T A γ H) (hE : E' ⊆ E) (hA : 0 ≤ A) (hA' : A ≤ A') (hγ : 0 ≤ γ') (hγ' : γ' ≤ γ) :
    D.IsDecayingForm G D₀ E' T A' γ' H := by
  intro b hb
  obtain ⟨h₁, h₂⟩ := h b (bondsIn_mono hE hb)
  refine ⟨h₁, fun r hr ↦ (h₂ (max r 0) fun v hv ↦ max_le (hr v hv) (D₀.siteDist_nonneg b.2 v)).trans (mul_le_mul hA' (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le (hA.trans hA'))⟩
  exact (mul_le_mul_of_nonneg_left (le_max_left r 0) hγ).trans (mul_le_mul_of_nonneg_right hγ' (le_max_right r 0))

/-- A decaying form is bounded by its number. -/
theorem DomainSeq.IsDecayingForm.le {G : GaugeGroup N} {S : Scales} {e e₀ R R₀ : ℕ} {he : e ≤ S.mT} {he₀ : e₀ ≤ S.mT} [NeZero R₀] {D : DomainSeq S e he R} {D₀ : DomainSeq S e₀ he₀ R₀} {E T : Finset (Site S.size)} {A γ : ℝ} {H : Form1 N S.size} (h : D.IsDecayingForm G D₀ E T A γ H) {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn E) :
    D.spacingAt b.2 * ‖H b.1 b.2‖ ≤ A := by
  have h₁ : D.spacingAt b.2 * ‖H b.1 b.2‖ ≤ A * Real.exp (-(γ * 0)) := (h b hb).2 0 fun v _ ↦ D₀.siteDist_nonneg b.2 v
  rwa [mul_zero, neg_zero, Real.exp_zero, mul_one] at h₁

end CoreLean.WilsonLoop

end
