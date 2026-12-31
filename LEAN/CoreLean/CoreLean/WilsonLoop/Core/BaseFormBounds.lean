module

public import CoreLean.WilsonLoop.Core.DeepMembership
public import CoreLean.WilsonLoop.Core.LayerRegular
public import CoreLean.WilsonLoop.Core.PairMove

/-!
# The form of the base of a pair

Core, `def:evaluation-pairs`, `eq:base`, `eq:through-product`: the base `W = e^{ia₀𝐒}U` of a pair over the gauge field `U` with the bounds of the form `𝐒` in the layers of the pair: the values, the first differences, and a Hölder bound of the first differences with the exponent `(1 + β_d)/2`.  The bounds carry the
factors of the explicit conditions for the scale and the size of the pair, so that the contributions of the chains of decreasing orders in a formation can be added.

## Main statements

* `HasHolderBound`: the Hölder bound of the first differences.
* `IsBaseForm`: the condition, with `IsBaseForm.restrict`, its passage to a smaller label.
* `Root.HasBaseForm`: the form of the base of a pair with its root, and the regularity of the gauge field, with `Root.hasBaseForm_zero` and the passages to a lower scale (`scale`, `lower`), to a larger size (`large`) and to a deep domain (`deep`).
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths SpaceStability MovedPlaquette RetainedSmallField

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

/-- **The Hölder bound of the first differences of a form in the layers**, with the exponent `β` and the number `t_i` at the sites of the layer `i`, in the unit `a_i`, for the distances up to `a_i`, if the plaquettes at the sites between the two sites lie in `X`: at all sites `y` with `|y - x|₁ ≤ |x' - x|₁`. -/
def HasHolderBound (S : SeqDom) (β : ℝ) (Ω : ℕ → Set (Tor (ellT S.L S.mT))) (j : ℕ) (X : Set (Tor (ellT S.L S.mT))) (t : ℕ → ℝ) (U : Config N (SequenceAverages.N0 S)) (B : Form1 N (SequenceAverages.N0 S)) : Prop :=
  ∀ i x, InLayer S Ω j i x → ∀ μ ν x' γ, (∀ y, Blocks.d1 x y ≤ Blocks.d1 x x' → ∀ κ l, PlaqIn (fineSet S X) κ l y) → x ≠ x' → Blocks.d1 x x' ≤ S.L ^ i → Transports.IsShortest x x' γ →
    sp S.L S.k i ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ i) ^ (-β) * ‖Ad (U.hol γ) (Transports.gradU (aC S) U B (μ, ν) x') - Transports.gradU (aC S) U B (μ, ν) x‖) ≤ t i

/-- **The form of a base with its bounds in the layers**: `W = e^{ia₀𝐒}U` on the bonds of `X`, with values of `𝐒` in `𝔤^c`, and at a site of the layer `i` the number `t_i` bounds the values, the first differences and the Hölder quotient of the first differences with the exponent `β`, in the unit `a_i`. -/
structure IsBaseForm (G : GaugeGroup N) (β : ℝ) (Ω : ℕ → Set (Tor (ellT S.L S.mT))) (j : ℕ) (X : Set (Tor (ellT S.L S.mT))) (t : ℕ → ℝ) (W U : Config N (SequenceAverages.N0 S)) (B : Form1 N (SequenceAverages.N0 S)) : Prop where
  rep : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → W μ x = expMul (aC S) B U μ x
  form_mem : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → B μ x ∈ G.lieC
  form_sup : ∀ i x, InLayer S Ω j i x → ∀ μ, x ∈ bondsOf (fineSet S X) μ → sp S.L S.k i * ‖B μ x‖ ≤ t i
  form_grad : ∀ i x, InLayer S Ω j i x → ∀ μ ν, PlaqIn (fineSet S X) μ ν x → sp S.L S.k i ^ 2 * ‖Transports.gradU (aC S) U B (μ, ν) x‖ ≤ t i
  form_holder : HasHolderBound S β Ω j X t U B

namespace IsBaseForm

variable {β : ℝ} {Ω Ω' : ℕ → Set (Tor (ellT S.L S.mT))} {j g : ℕ} {X X' : Set (Tor (ellT S.L S.mT))} {t t' : ℕ → ℝ} {W U : Config N (SequenceAverages.N0 S)} {B : Form1 N (SequenceAverages.N0 S)}

/-- **The bounds pass to a smaller set and a smaller label**, if the numbers of the layers compare. -/
theorem restrict (h : IsBaseForm G β Ω' g X' t' W U B) (hβ : 0 ≤ β) (h0 : Ω' 0 = univ) (hX : X ⊆ X') (hle : LayerLe Ω' Ω g j X t' t) : IsBaseForm G β Ω j X t W U B := by
  have hfin : fineSet S X ⊆ fineSet S X' := preimage_mono hX
  have hbd : ∀ {μ x}, x ∈ bondsOf (fineSet S X) μ → x ∈ bondsOf (fineSet S X') μ := fun h => ⟨hfin h.1, hfin h.2⟩
  have hpl : ∀ {μ ν x}, PlaqIn (fineSet S X) μ ν x → PlaqIn (fineSet S X') μ ν x := fun h => ⟨hfin h.1, hfin h.2.1, hfin h.2.2.1, hfin h.2.2.2⟩
  refine ⟨fun μ x hx => h.rep μ x (hbd hx), fun μ x hx => h.form_mem μ x (hbd hx), fun i x hi μ hx => ?_, fun i x hi μ ν hx => ?_, fun i x hi μ ν x' γ hx hne hd hγ => ?_⟩
  all_goals obtain ⟨m, hm, -⟩ := exists_inLayer h0 g x
  · have h₁ := (hle x hx.1 i m hi hm).2 1 le_rfl _ (norm_nonneg (B μ x)) (by rw [pow_one]; exact h.form_sup m x hm μ (hbd hx))
    rwa [pow_one] at h₁
  · exact (hle x hx.1 i m hi hm).2 2 (by norm_num) _ (norm_nonneg _) (h.form_grad m x hm μ ν (hpl hx))
  · obtain ⟨him, h₁⟩ := hle x (hx x (by rw [Transports.d1_self]; exact Nat.zero_le _) 0 0).1 i m hi hm
    have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have hd₀ : (0 : ℝ) < Blocks.d1 x x' := by exact_mod_cast Transports.d1_pos hne
    have hLm (l : ℕ) : (0 : ℝ) < (S.L : ℝ) ^ l := pow_pos (by linarith only [hL]) l
    refine h₁ 2 (by norm_num) _ (mul_nonneg (Real.rpow_nonneg (div_pos hd₀ (hLm i)).le _) (norm_nonneg _)) ((mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)).trans
      (h.form_holder m x hm μ ν x' γ (fun y hy κ l => hpl (hx y hy κ l)) hne (hd.trans (Nat.pow_le_pow_right S.Lpos him)) hγ))
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (div_pos hd₀ (hLm m)) (div_le_div_of_nonneg_left hd₀.le (hLm i) (pow_le_pow_right₀ hL him)) (neg_nonpos.2 hβ)) (norm_nonneg _)

/-- The gauge field is its own base with the form `0`. -/
theorem zero (hW : W = U) (ht : ∀ i ≤ j, 0 ≤ t i) : IsBaseForm G β Ω j X t W U 0 := by
  have hg (q : Fin 4 × Fin 4) (x) : Transports.gradU (aC S) U (0 : Form1 N (SequenceAverages.N0 S)) q x = 0 := by
    have hA (V : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Ad V (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := map_zero (RelativeAverage.AdL V)
    simp [Transports.gradU, Dfw, hA]
  have hA (V : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Ad V (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := map_zero (RelativeAverage.AdL V)
  refine ⟨fun μ x _ => by rw [hW, expMul_zero'], fun _ _ _ => G.lie_subset_lieC G.zero_mem_lie, fun i x hi μ _ => ?_, fun i x hi μ ν _ => ?_, fun i x hi μ ν x' γ _ _ _ _ => ?_⟩
  · rw [Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero]
    exact ht i hi.le
  · rw [hg, norm_zero, mul_zero]
    exact ht i hi.le
  · rw [hg, hg, hA, sub_self, norm_zero, mul_zero, mul_zero]
    exact ht i hi.le

end IsBaseForm

/-! ### The form of the base of a root -/

/-- **The base of a pair** (`def:evaluation-pairs`): the base of the root `r` is `e^{ia₀𝐒}U` on the bonds of the domain of the pair, with the form `𝐒` which the pair carries, and `𝐒` has the bounds of the first form of the explicit conditions for the size `s`, with the Hölder bound of the exponent `(1 + β_d)/2`; and the gauge field `U` is regular in the layers of the label, with the numbers `reg` of the radii and the same factors.  Over a chain both add to the bounds of its argument. -/
structure Root.HasBaseForm (βd : ℝ) (ρ : StepRadii) (s : PairSize) (r : Root S N) (hG : G.LieInput) (p : PairData S N × BaseForms N S) : Prop where
  form : IsBaseForm G ((1 + βd) / 2) p.1.Ω p.1.j p.1.X (fun i => ρ.factor s p.1.j i * ρ.ρ₁ i) r.W p.1.U p.2.base
  regular : IsLayerRegular hG S ρ.Kreg (fun i => ρ.factor s p.1.j i * ρ.reg i) p.1

variable {hG : G.LieInput} {βd : ℝ} {ρ : StepRadii} {s : PairSize} {r r' : Root S N} {p p' : PairData S N × BaseForms N S}

/-- A root whose base is the gauge field has the form zero.  Its gauge field has to be regular with room for the smallest factor. -/
theorem Root.hasBaseForm_zero (hρ : ρ.IsValid N S.L) (hW : r.W = p.1.U) (hB : p.2.base = 0) (hreg : IsLayerRegular hG S ρ.Kreg (fun i => 1 / 16 * ρ.reg i) p.1) : r.HasBaseForm βd ρ s hG p := by
  refine ⟨?_, hreg.mono fun i hi => mul_le_mul_of_nonneg_right (hρ.factor_mem s hi).1 (hρ.reg_nonneg i)⟩
  rw [hB]
  exact .zero hW fun i hi => hρ.factor_mul_nonneg s hi (hρ.ρ₁_nonneg i)

/-- **The base for a lower scale**, with the size of the lower scale, and a root with the same base. -/
theorem Root.HasBaseForm.scale (h : r.HasBaseForm βd ρ s hG p) (hβd : 0 ≤ βd) (hL : 28 ≤ S.L) (hρ : ρ.IsValid N S.L) (h0 : p.1.Ω 0 = univ) (hanti : ∀ i < p.1.j, p.1.Ω (i + 1) ⊆ p.1.Ω i) (hj : p'.1.j ≤ p.1.j)
    (hΩ : ∀ i ≤ p'.1.j, p'.1.Ω i ⊆ p.1.Ω i) (hX : p'.1.X ⊆ p.1.X) (hW : r'.W = r.W) (hU : p'.1.U = p.1.U) (hB : p'.2.base = p.2.base) : r'.HasBaseForm βd ρ (lowerSize p.1.j p'.1.j s) hG p' := by
  refine ⟨?_, h.regular.below hj hΩ hX hU fun i hi => mul_le_mul_of_nonneg_right (hρ.factor_le_lower s hj hi) (hρ.reg_nonneg i)⟩
  rw [hW, hU, hB]
  exact h.form.restrict (by linarith only [hβd]) h0 hX (layerLe_factor hL hρ s hj h0 hanti hΩ _ hρ.ρ₁_nonneg hρ.growth₁)

/-- The base for a strictly lower scale has the numbers of the smaller set. -/
theorem Root.HasBaseForm.lower (h : r.HasBaseForm βd ρ s hG p) (hβd : 0 ≤ βd) (hL : 28 ≤ S.L) (hρ : ρ.IsValid N S.L) (h0 : p.1.Ω 0 = univ) (hanti : ∀ i < p.1.j, p.1.Ω (i + 1) ⊆ p.1.Ω i) (hj : p'.1.j < p.1.j)
    (hΩ : ∀ i ≤ p'.1.j, p'.1.Ω i ⊆ p.1.Ω i) (hX : p'.1.X ⊆ p.1.X) (hW : r'.W = r.W) (hU : p'.1.U = p.1.U) (hB : p'.2.base = p.2.base) : r'.HasBaseForm βd ρ .strict hG p' := by
  have h₁ := h.scale hβd hL hρ h0 hanti hj.le hΩ hX hW hU hB
  rwa [lowerSize, ite_eq_left hj] at h₁

/-- The base with the numbers of the larger set. -/
theorem Root.HasBaseForm.large (h : r.HasBaseForm βd ρ s hG p) (hβd : 0 ≤ βd) (hρ : ρ.IsValid N S.L) (h0 : p.1.Ω 0 = univ) (hanti : ∀ i < p.1.j, p.1.Ω (i + 1) ⊆ p.1.Ω i) : r.HasBaseForm βd ρ .large hG p := by
  refine ⟨h.form.restrict (by linarith only [hβd]) h0 subset_rfl fun x _ l m hl hm => ?_, h.regular.mono fun i _ => mul_le_mul_of_nonneg_right (hρ.le_large s _ _) (hρ.reg_nonneg i)⟩
  obtain rfl := (inLayer_le le_rfl hanti (fun _ _ => subset_rfl) hl hm).antisymm (inLayer_le le_rfl hanti (fun _ _ => subset_rfl) hm hl)
  exact ⟨le_rfl, fun _ _ _ _ hT => hT.trans (mul_le_mul_of_nonneg_right (hρ.le_large s _ _) (hρ.ρ₁_nonneg _))⟩

/-- **The base on a deep domain** (`lem:deep-restriction`): the radii `r₁` of the scale `m` become the radii `θρ₁` of a scale `j` with `j + D ≤ m`.  The numbers of the regularity are those of `ρ` at both scales. -/
theorem Root.HasBaseForm.deep {r₀ r₁ c : ℝ} {D j₀ j : ℕ} {X : Set (Tor (ellT S.L S.mT))} (h : r.HasBaseForm βd (ρ.const r₀ r₁ c) .large hG p) (hβd : 0 ≤ βd) (hρ : ρ.IsValid N S.L) (hD : IsDeepRadii S ρ r₀ r₁ c D j₀) (h0 : p.1.Ω 0 = univ)
    (hanti : ∀ i < p.1.j, p.1.Ω (i + 1) ⊆ p.1.Ω i) (hint : p.1.IsInterior) (hX : X ⊆ p.1.X) (hj : j₀ ≤ j) (hjD : j + D ≤ p.1.j) (hW : r'.W = r.W) : r'.HasBaseForm βd ρ .strict hG (p.1.restrict j p.1.Ω X, p.2) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hθ : 0 ≤ ρ.θ := by linarith only [hρ.half_le]
  have hjm : j < p.1.j := by have := hD.one_le; omega
  have hβ : 0 ≤ (1 + βd) / 2 := by linarith only [hβd]
  have h₁ : r₁ / (S.L : ℝ) ^ (p.1.j - j) ≤ ρ.θ * ρ.ρ₁ j := (div_le_div_of_nonneg_left hD.r₁_nonneg (by positivity) (pow_le_pow_right₀ hL1 (by omega))).trans (hD.le₁.trans (mul_le_mul_of_nonneg_left (hD.mono₁ hj) hθ))
  have h₂ := h.form.restrict hβ h0 subset_rfl (layerLe_const (P := p.1) (r₀ := r₀) (c := c) hρ hanti hint hD.r₁_nonneg)
  have h₃ := h₂.restrict hβ rfl hX (layerLe_deep hjm (fun i hi => hanti i (hi.trans hjm)) (hX.trans (hint.subset_Ω hanti hjm.le)) hD.r₁_nonneg h₁ rfl)
  refine ⟨?_, h.regular.below hjm.le (fun _ _ => subset_rfl) hX rfl fun i hi => mul_le_mul_of_nonneg_right ?_ (hρ.reg_nonneg i)⟩
  · rw [hW]
    exact h₃
  · have h₄ := hρ.factor_le_lower .large hjm.le hi
    rwa [lowerSize, ite_eq_left hjm] at h₄

end CoreLean.WilsonLoop

end
