module

public import CoreLean.WilsonLoop.Core.ExplicitRestrict

/-!
# Radii which leave a part of the room

Core, `eq:layer-factor-plus`: the factors `c⁺_{j,i} = θc_{j,i} + ϰ2^{-(j-i)}` exceed the factors `θc_{j,i}` by a room, in which the excess of a chain is absorbed. If a pair is afterwards read over another
gauge field, the change of the field needs a part of the same room. A statement which holds for all radii gives this without a second proof: for `0 < σ ≤ 1` the radii `cρ` with `c = θ + σϰ/(1-β)` and
the number `θ/c` in the place of `θ` have the same smaller factors, `c(θ/c)c_{j,i} = θc_{j,i}`, and their larger factors are `θc_{j,i} + σϰ2^{-(j-i)}`.

* `StepRadii.room`, `StepRadii.narrow`: the number `ϰ` and the radii.
* `StepRadii.IsValid.narrow`: they are valid.
* `StepRadii.IsValid.narrow_strict`, `.narrow_room`, `.narrow_large`: the factors.
* `ExplicitConditions.mono_products`: the explicit conditions depend on the products of the factors and the radii.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages PairConcrete RetainedSmallField

/-- The number `ϰ` of `eq:layer-factor-plus`. -/
def StepRadii.room (ρ : StepRadii) : ℝ := min (ρ.β * ρ.θ / 2) ((1 - ρ.θ) * (1 - ρ.β))

/-- The number `c = θ + σϰ/(1-β)`. -/
def StepRadii.narrowScale (ρ : StepRadii) (σ : ℝ) : ℝ := ρ.θ + σ * ρ.room / (1 - ρ.β)

/-- **The radii whose larger factors leave the part `1 - σ` of the room** (`eq:layer-factor-plus`). -/
def StepRadii.narrow (ρ : StepRadii) (σ : ℝ) : StepRadii :=
  { ρ with θ := ρ.θ / ρ.narrowScale σ, ρ₀ := fun i => ρ.narrowScale σ * ρ.ρ₀ i, ρ₁ := fun i => ρ.narrowScale σ * ρ.ρ₁ i }

namespace StepRadii.IsValid

variable {ρ : StepRadii} {N L : ℕ} {σ : ℝ}

theorem room_nonneg (hρ : ρ.IsValid N L) : 0 ≤ ρ.room :=
  le_min (div_nonneg (mul_nonneg hρ.β_nonneg (by linarith only [hρ.half_le])) (by norm_num)) (mul_nonneg (by linarith only [hρ.lt_one]) (by linarith only [hρ.β_le]))

theorem room_pos (hρ : ρ.IsValid N L) (hβ : 0 < ρ.β) : 0 < ρ.room :=
  lt_min (div_pos (mul_pos hβ (by linarith only [hρ.half_le])) (by norm_num)) (mul_pos (by linarith only [hρ.lt_one]) (by linarith only [hρ.β_le]))

/-- `θ < c ≤ 1`. -/
theorem narrowScale_mem (hρ : ρ.IsValid N L) (hβ : 0 < ρ.β) (hσ : 0 < σ) (hσ₁ : σ ≤ 1) : ρ.θ < ρ.narrowScale σ ∧ ρ.narrowScale σ ≤ 1 := by
  have h₁ : 0 < 1 - ρ.β := by linarith only [hρ.β_le]
  refine ⟨lt_add_of_pos_right _ (div_pos (mul_pos hσ (hρ.room_pos hβ)) h₁), ?_⟩
  have h₂ : σ * ρ.room ≤ (1 - ρ.θ) * (1 - ρ.β) := (mul_le_of_le_one_left hρ.room_nonneg hσ₁).trans (min_le_right _ _)
  have h₃ : σ * ρ.room / (1 - ρ.β) ≤ 1 - ρ.θ := (div_le_iff₀ h₁).2 h₂
  unfold StepRadii.narrowScale
  linarith only [h₃]

/-- The radii are valid. -/
theorem narrow (hρ : ρ.IsValid N L) (hβ : 0 < ρ.β) (hσ : 0 < σ) (hσ₁ : σ ≤ 1) : (ρ.narrow σ).IsValid N L := by
  obtain ⟨h₁, h₂⟩ := hρ.narrowScale_mem hβ hσ hσ₁
  have hθ : 0 < ρ.θ := by linarith only [hρ.half_le]
  have hc : 0 < ρ.narrowScale σ := hθ.trans h₁
  have h₃ : ρ.θ ≤ ρ.θ / ρ.narrowScale σ := (le_div_iff₀ hc).2 (mul_le_of_le_one_right hθ.le h₂)
  have hg : ∀ {r : ℕ → ℝ}, RadiusGrowth r → RadiusGrowth fun i => ρ.narrowScale σ * r i := fun {r} hr i g hig => by
    have h := mul_le_mul_of_nonneg_left (hr i g hig) hc.le
    calc ρ.narrowScale σ * r g ≤ ρ.narrowScale σ * (3 / 4 * 2 ^ (g - i) * r i) := h
      _ = 3 / 4 * 2 ^ (g - i) * (ρ.narrowScale σ * r i) := by ring
  exact {
    half_le := hρ.half_le.trans h₃
    lt_one := (div_lt_one hc).2 h₁
    β_nonneg := hρ.β_nonneg
    β_le := hρ.β_le
    one_le_CJ := hρ.one_le_CJ
    one_le_Cα := hρ.one_le_Cα
    c_nonneg := hρ.c_nonneg
    ρ₀_nonneg := fun i => mul_nonneg hc.le (hρ.ρ₀_nonneg i)
    ρ₁_nonneg := fun i => mul_nonneg hc.le (hρ.ρ₁_nonneg i)
    reg_nonneg := hρ.reg_nonneg
    one_le_Kreg := hρ.one_le_Kreg
    growth₀ := hg hρ.growth₀
    growth₁ := hg hρ.growth₁
    ρ₀_le := fun i => by
      have h := mul_le_mul_of_nonneg_left (hρ.ρ₀_le i) hc.le
      calc ρ.narrowScale σ * ρ.ρ₀ i ≤ ρ.narrowScale σ * (ρ.Cα * ρ.ρ₁ i) := h
        _ = ρ.Cα * (ρ.narrowScale σ * ρ.ρ₁ i) := by ring
    step := hρ.step.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ hρ.β_nonneg) (by norm_num))
    small := fun i => by
      have h : ρ.narrowScale σ * ρ.ρ₀ i + ρ.narrowScale σ * ρ.ρ₁ i ≤ ρ.ρ₀ i + ρ.ρ₁ i := add_le_add (mul_le_of_le_one_left (hρ.ρ₀_nonneg i) h₂) (mul_le_of_le_one_left (hρ.ρ₁_nonneg i) h₂)
      exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans (hρ.small i) }

/-- The smaller factors with the radii are unchanged. -/
theorem narrow_strict (hρ : ρ.IsValid N L) (hβ : 0 < ρ.β) (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (n i : ℕ) (r : ℝ) :
    (ρ.narrow σ).θ * layerFactor (ρ.narrow σ).β n i * (ρ.narrowScale σ * r) = ρ.θ * layerFactor ρ.β n i * r := by
  have hc : ρ.narrowScale σ ≠ 0 := (lt_trans (by linarith only [hρ.half_le]) (hρ.narrowScale_mem hβ hσ hσ₁).1).ne'
  change ρ.θ / ρ.narrowScale σ * layerFactor ρ.β n i * (ρ.narrowScale σ * r) = _
  field_simp

/-- The room of the radii is the part `σ` of the room. -/
theorem narrow_room (hρ : ρ.IsValid N L) (hβ : 0 < ρ.β) (hσ : 0 < σ) (hσ₁ : σ ≤ 1) : ρ.narrowScale σ * (ρ.narrow σ).room = σ * ρ.room := by
  have hc : 0 < ρ.narrowScale σ := lt_trans (by linarith only [hρ.half_le]) (hρ.narrowScale_mem hβ hσ hσ₁).1
  have h₁ : 1 - ρ.β ≠ 0 := (show 0 < 1 - ρ.β by linarith only [hρ.β_le]).ne'
  have e₁ : ρ.narrowScale σ * (ρ.β * (ρ.θ / ρ.narrowScale σ) / 2) = ρ.β * ρ.θ / 2 := by field_simp
  have e₂ : ρ.narrowScale σ * ((1 - ρ.θ / ρ.narrowScale σ) * (1 - ρ.β)) = σ * ρ.room := by
    have h₂ : ρ.narrowScale σ * ((1 - ρ.θ / ρ.narrowScale σ) * (1 - ρ.β)) = (ρ.narrowScale σ - ρ.θ) * (1 - ρ.β) := by field_simp
    rw [h₂, StepRadii.narrowScale, add_sub_cancel_left, div_mul_cancel₀ _ h₁]
  change ρ.narrowScale σ * min (ρ.β * (ρ.θ / ρ.narrowScale σ) / 2) ((1 - ρ.θ / ρ.narrowScale σ) * (1 - ρ.β)) = _
  rw [mul_min_of_nonneg _ _ hc.le, e₁, e₂]
  exact min_eq_right ((mul_le_of_le_one_left hρ.room_nonneg hσ₁).trans (min_le_left _ _))

/-- **The larger factors with the radii**: `θc_{n,i} + σϰ2^{-(n-i)}`. -/
theorem narrow_large (hρ : ρ.IsValid N L) (hβ : 0 < ρ.β) (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (n i : ℕ) (r : ℝ) :
    (ρ.narrow σ).factor .large n i * (ρ.narrowScale σ * r) = ρ.factor .large n i * r - (1 - σ) * ρ.room * 2⁻¹ ^ (n - i) * r := by
  have h₁ := hρ.narrow_strict hβ hσ hσ₁ n i r
  have h₂ := hρ.narrow_room hβ hσ hσ₁
  have e₁ : (ρ.narrow σ).factor .large n i = (ρ.narrow σ).θ * layerFactor (ρ.narrow σ).β n i + (ρ.narrow σ).room * 2⁻¹ ^ (n - i) := rfl
  have e₂ : ρ.factor .large n i = ρ.θ * layerFactor ρ.β n i + ρ.room * 2⁻¹ ^ (n - i) := rfl
  rw [e₁, e₂, add_mul, h₁]
  linear_combination (2⁻¹ ^ (n - i) * r) * h₂

end StepRadii.IsValid

/-- **The explicit conditions depend on the products of the factors and the radii only**, and they are monotone in them and in the set. -/
theorem ExplicitConditions.mono_products {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {βd : ℝ} (hβ0 : 0 ≤ βd) {Ω : ℕ → Set (Tor (ellT S.L S.mT))} (h0 : Ω 0 = Set.univ) {j : ℕ}
    (hanti : ∀ i < j, Ω (i + 1) ⊆ Ω i) {X' X : Set (Tor (ellT S.L S.mT))} (hX : X ⊆ X') {d' d ρ₀' ρ₀ ρ₁' ρ₁ : ℕ → ℝ} (h₀ : ∀ i ≤ j, d' i * ρ₀' i ≤ d i * ρ₀ i) (h₁ : ∀ i ≤ j, d' i * ρ₁' i ≤ d i * ρ₁ i)
    {CJ : ℝ} (hCJ : 0 ≤ CJ) {Ub : Config N (SequenceAverages.N0 S)} {J : Form1 N (SequenceAverages.N0 S)} {U : Config N (SequenceAverages.N0 S)} {A' : Form1 N (SequenceAverages.N0 S)}
    {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)} {p : Form1 N (SequenceAverages.N0 S)}
    (hq : ExplicitConditions S G βd Ω j X' d' ρ₀' ρ₁' CJ Ub J U A' K ψ p) : ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ Ub J U A' K ψ p := by
  have key : ∀ {s t : ℕ → ℝ}, (∀ i ≤ j, s i ≤ t i) → LayerLe Ω Ω j j X s t := fun {s t} ht x _ l m hl hm => by
    obtain rfl := (inLayer_le le_rfl hanti (fun _ _ => subset_rfl) hl hm).antisymm (inLayer_le le_rfl hanti (fun _ _ => subset_rfl) hm hl)
    exact ⟨le_rfl, fun k _ T _ hT => hT.trans (ht l hl.le)⟩
  refine hq.restrict hβ0 h0 hX (key h₀) (key h₁) (key (s := fun i => d' i * (ρ₀' i / CJ)) (t := fun i => d i * (ρ₀ i / CJ)) fun i hi => ?_)
  rw [← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h₀ i hi) hCJ

end CoreLean.WilsonLoop

end
