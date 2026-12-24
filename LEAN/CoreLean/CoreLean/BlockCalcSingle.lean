/-
A block bound from the bounds on the sources supported in one block (BALABAN_CORE.tex, `def:block-bounds`: the block
bounds of the factors are proved for a source supported in one block, `Δ(y')`, and extended by the decomposition
`f = Σ_{y'}f_{y'}` into the restrictions to the blocks), in abstract form: an additive map `T`, a decomposition of the
inputs into parts `P y' f` whose block norms vanish off `y'` and are at most `[f]_{y'}` at `y'`, and a subadditive
output norm.

* `BB_of_single`;
* `chain_sum` (`eq:chain-summation` with a spacing factor, from `BB_comp` for two kernel operators on scalar functions);
* `BB_apply_growth`: a block bound applied to a source which grows at most like `e^{γd(y, ·)}` from the output point.
-/
module

public import CoreLean.BlockCalc

@[expose] public section

open Finset

noncomputable section

namespace CoreLean
namespace BlockCalc

variable {β : Type*} [Fintype β] [DecidableEq β] {V₁ V₂ : Type*} [AddCommMonoid V₁] [AddCommMonoid V₂]

/-- **The block bound of an additive map from the bounds on the single-block sources.** -/
theorem BB_of_single {a : β → ℝ} {d : β → β → ℝ} {nrm₁ : V₁ → β → ℝ} {nrm₂ : V₂ → β → ℝ} (T : V₁ →+ V₂)
    (P : β → V₁ → V₁) (hP : ∀ f, ∑ y', P y' f = f) (hP1 : ∀ f y', nrm₁ (P y' f) y' ≤ nrm₁ f y')
    (hn₂ : ∀ v y, 0 ≤ nrm₂ v y) (hsub : ∀ (s : Finset β) (g : β → V₂) y, nrm₂ (∑ i ∈ s, g i) y ≤ ∑ i ∈ s, nrm₂ (g i) y)
    {Xo : Finset β} {b δ : ℝ} {p : ℤ} (hba : ∀ y, 0 ≤ b * a y ^ p)
    (hsing : ∀ f (y' y : β), nrm₂ (T (P y' f)) y ≤
      if y ∈ Xo then b * a y ^ p * (Real.exp (-(δ * d y y')) * nrm₁ (P y' f) y') else 0) :
    BB a d T nrm₁ nrm₂ Xo Finset.univ b p δ := by
  intro f y
  have hdec : nrm₂ (T f) y ≤ ∑ y', nrm₂ (T (P y' f)) y := by
    conv_lhs => rw [← hP f, map_sum]
    exact hsub _ _ y
  refine ⟨fun hy => le_antisymm (hdec.trans ?_) (hn₂ _ _), fun hy => hdec.trans ?_⟩
  · refine (Finset.sum_le_sum fun y' _ => hsing f y' y).trans (le_of_eq ?_)
    simp [hy]
  · refine (Finset.sum_le_sum fun y' _ => (hsing f y' y).trans (le_of_eq (if_pos hy))).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y' _ => ?_) (hba y)
    exact mul_le_mul_of_nonneg_left (hP1 f y') (Real.exp_pos _).le

/-- **The chain summation with a spacing factor**:
`Σ_ze^{-δd(y, z)}a(z)^pe^{-δd(z, y')} ≤ cL^{|p|}a(y)^pe^{-(1 - α)δd(y, y')}`. -/
theorem chain_sum {a : β → ℝ} {d : β → β → ℝ} (ha : ∀ y, 0 < a y) (hd : ∀ y z, 0 ≤ d y z)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) {L ε : ℝ} (hL : 1 ≤ L) (hε : 0 ≤ ε)
    (hup : ∀ y z, a z ≤ L * a y * Real.exp (ε * d y z))
    (hdn : ∀ y z, (a z)⁻¹ ≤ L * (a y)⁻¹ * Real.exp (ε * d y z)) {δ α c : ℝ} {p : ℤ}
    (hδ : 0 ≤ δ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hεp : p.natAbs * ε ≤ α * δ / 2)
    (hsum : ∀ y, ∑ z, Real.exp (-(α * δ / 2 * d y z)) ≤ c) (y y' : β) :
    ∑ z, Real.exp (-(δ * d y z)) * (a z ^ p * Real.exp (-(δ * d z y'))) ≤
      c * L ^ p.natAbs * (1 * 1) * a y ^ p * Real.exp (-((1 - α) * δ * d y y')) := by
  classical
  let T₁ : (β → ℝ) → (β → ℝ) := fun f y => ∑ z, Real.exp (-(δ * d y z)) * f z
  let T₂ : (β → ℝ) → (β → ℝ) := fun f z => a z ^ p * ∑ y'', Real.exp (-(δ * d z y'')) * f y''
  let nrm : (β → ℝ) → β → ℝ := fun f y => |f y|
  have h₁ : BB a d T₁ nrm nrm Finset.univ Finset.univ 1 0 δ := fun f y =>
    ⟨fun hy => absurd (Finset.mem_univ y) hy, fun _ => by
      show |∑ z, Real.exp (-(δ * d y z)) * f z| ≤ 1 * a y ^ (0 : ℤ) * ∑ z ∈ Finset.univ, Real.exp (-(δ * d y z)) * |f z|
      rw [zpow_zero, mul_one, one_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_))
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]⟩
  have h₂ : BB a d T₂ nrm nrm Finset.univ Finset.univ 1 p δ := fun f y =>
    ⟨fun hy => absurd (Finset.mem_univ y) hy, fun _ => by
      show |a y ^ p * ∑ y'', Real.exp (-(δ * d y y'')) * f y''| ≤
        1 * a y ^ p * ∑ z ∈ Finset.univ, Real.exp (-(δ * d y z)) * |f z|
      rw [one_mul, abs_mul, abs_of_pos (zpow_pos (ha y) p)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (le_of_eq (Finset.sum_congr rfl fun z _ => ?_))) (zpow_pos (ha y) p).le
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]⟩
  have hc := BB_comp (V₁ := β → ℝ) (V₂ := β → ℝ) (V₃ := β → ℝ) (nrm₁ := nrm) (nrm₂ := nrm) (nrm₃ := nrm)
    (T₁ := T₁) (T₂ := T₂) (X₁ := Finset.univ) (Y₁ := Finset.univ) (X₂ := Finset.univ) (Y₂ := Finset.univ)
    (b₁ := 1) (b₂ := 1) (p₁ := 0) (p₂ := p) ha hd hd_tri hL hε hup hdn (fun f y => abs_nonneg (f y))
    (fun f y => abs_nonneg (f y)) zero_le_one zero_le_one hδ hα0 hα1 hεp hsum h₁ h₂
  set f : β → ℝ := fun y'' => if y'' = y' then 1 else 0 with hf
  have hT₂ : T₂ f = fun z => a z ^ p * Real.exp (-(δ * d z y')) := by
    funext z
    show a z ^ p * ∑ y'', Real.exp (-(δ * d z y'')) * f y'' = _
    rw [Finset.sum_eq_single y' (fun b _ hb => by simp [hf, hb]) (fun h => absurd (Finset.mem_univ _) h)]
    simp [hf]
  have key := (hc f y).2 (Finset.mem_univ y)
  have hlhs : nrm ((T₁ ∘ T₂) f) y = ∑ z, Real.exp (-(δ * d y z)) * (a z ^ p * Real.exp (-(δ * d z y'))) := by
    show |T₁ (T₂ f) y| = _
    rw [hT₂]
    exact abs_of_nonneg (Finset.sum_nonneg fun z _ =>
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (zpow_pos (ha z) p).le (Real.exp_pos _).le))
  rw [hlhs] at key
  refine key.trans (le_of_eq ?_)
  rw [Finset.sum_eq_single y' (fun b _ hb => by simp [nrm, hf, hb]) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [nrm, hf, abs_one, mul_one, zero_add, if_true]

/-- **A block bound applied to a source growing from the output point**: if `[f]_z ≤ Ke^{γd(y, z)}a(z)^se^{-κd(z, y')}`
with `γ ≤ ρ/2 ≤ κ`, then `[Tf]_y ≤ bKcL^{|s|}a(y)^{p+s}e^{-(1 - α)(ρ/2)d(y, y')}`. -/
theorem BB_apply_growth {V₁ V₂ : Type*} {a : β → ℝ} {d : β → β → ℝ} (ha : ∀ y, 0 < a y) (hd : ∀ y z, 0 ≤ d y z)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) {L ε : ℝ} (hL : 1 ≤ L) (hε : 0 ≤ ε)
    (hup : ∀ y z, a z ≤ L * a y * Real.exp (ε * d y z))
    (hdn : ∀ y z, (a z)⁻¹ ≤ L * (a y)⁻¹ * Real.exp (ε * d y z)) {nrm₁ : V₁ → β → ℝ} {nrm₂ : V₂ → β → ℝ}
    {T : V₁ → V₂} {b ρ α c K γ κ : ℝ} {p s : ℤ} (hb : 0 ≤ b) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hγ : γ ≤ ρ / 2) (hκ : ρ / 2 ≤ κ) (hεs : s.natAbs * ε ≤ α * (ρ / 2) / 2)
    (hsum : ∀ y, ∑ z, Real.exp (-(α * (ρ / 2) / 2 * d y z)) ≤ c)
    (hT : BB a d T nrm₁ nrm₂ Finset.univ Finset.univ b p ρ) (f : V₁) (y y' : β)
    (hf : ∀ z, nrm₁ f z ≤ K * Real.exp (γ * d y z) * (a z ^ s * Real.exp (-(κ * d z y')))) :
    nrm₂ (T f) y ≤ b * a y ^ p * (K * (c * L ^ s.natAbs * (1 * 1) * a y ^ s *
      Real.exp (-((1 - α) * (ρ / 2) * d y y')))) := by
  have hba : 0 ≤ b * a y ^ p := mul_nonneg hb (zpow_pos (ha y) p).le
  refine ((hT f y).2 (Finset.mem_univ y)).trans (mul_le_mul_of_nonneg_left ?_ hba)
  have hchain := chain_sum ha hd hd_tri hL hε hup hdn (δ := ρ / 2) (by positivity) hα0 hα1 hεs hsum y y'
  calc ∑ z ∈ Finset.univ, Real.exp (-(ρ * d y z)) * nrm₁ f z
      ≤ ∑ z, K * (Real.exp (-(ρ / 2 * d y z)) * (a z ^ s * Real.exp (-(ρ / 2 * d z y')))) := by
        refine Finset.sum_le_sum fun z _ => ?_
        have hE : Real.exp (-(ρ * d y z)) * Real.exp (γ * d y z) ≤ Real.exp (-(ρ / 2 * d y z)) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_; nlinarith [hd y z]
        have hE2 : Real.exp (-(κ * d z y')) ≤ Real.exp (-(ρ / 2 * d z y')) :=
          Real.exp_le_exp.2 (by nlinarith [hd z y'])
        have haz := (zpow_pos (ha z) s).le
        calc Real.exp (-(ρ * d y z)) * nrm₁ f z
            ≤ Real.exp (-(ρ * d y z)) * (K * Real.exp (γ * d y z) * (a z ^ s * Real.exp (-(κ * d z y')))) :=
              mul_le_mul_of_nonneg_left (hf z) (Real.exp_pos _).le
          _ = K * ((Real.exp (-(ρ * d y z)) * Real.exp (γ * d y z)) * (a z ^ s * Real.exp (-(κ * d z y')))) := by ring
          _ ≤ K * (Real.exp (-(ρ / 2 * d y z)) * (a z ^ s * Real.exp (-(ρ / 2 * d z y')))) := by
              gcongr
    _ = K * ∑ z, Real.exp (-(ρ / 2 * d y z)) * (a z ^ s * Real.exp (-(ρ / 2 * d z y'))) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hchain hK

end BlockCalc
end CoreLean

end
