module

public import CoreLean.WilsonLoop.Core.DivergenceForm
public import CoreLean.WilsonLoop.Core.ExplicitConditions

/-!
# The explicit conditions of a pair with an excess

Core, `prop:membership-chain`, "The quantities and their excesses": a pair over the same gauge field, whose plaquettes, field and forms of the second entry differ from those of a given pair by
an excess which may depend on the site, satisfies the explicit conditions with the factors increased by the excess.  For a move with one number for all sites this is a part of `explicitConditions_step`
(`Core/ExplicitStep.lean`).

## Main statements

* `layerFactor_mul_add_le`: the layer factors.
* `ExplicitConditions.add_excess`: the explicit conditions with an excess.

## References

* Core `prop:membership-chain`, `eq:excess-hypothesis`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths SpaceStability MovedPlaquette RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {Ω Ω' : ℕ → Set (Tor (ellT S.L S.mT))} {n j : ℕ} {X Y : Set (Tor (ellT S.L S.mT))} {βd CJ : ℝ} {d₁ d ρ₀ ρ₁ : ℕ → ℝ}
  {Ub V U : Config N (SequenceAverages.N0 S)} {J J' A' A'' p p₁ : Form1 N (SequenceAverages.N0 S)} {K K₁ : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)}

/-- A quantity which is formed with a power of the unit `a_m`, formed with the smaller unit `a_i`. -/
theorem sp_pow_mul_le_of_le {i m k : ℕ} (him : i ≤ m) (hk : k ≠ 0) {T c : ℝ} (hT : 0 ≤ T) (h : sp S.L S.k m ^ k * T ≤ c) : sp S.L S.k i ^ k * T ≤ sp S.L S.k i / sp S.L S.k m * c := by
  have hi := Lattices.sp_pos (k := S.k) S.Lpos i
  have hm := Lattices.sp_pos (k := S.k) S.Lpos m
  have hq : sp S.L S.k i / sp S.L S.k m ≤ 1 := (div_le_one hm).2 (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast S.Lpos) him) (eta_pos S.Lpos).le)
  have hq₀ : 0 ≤ sp S.L S.k i / sp S.L S.k m := (div_pos hi hm).le
  have e : sp S.L S.k i ^ k * T = (sp S.L S.k i / sp S.L S.k m) ^ k * (sp S.L S.k m ^ k * T) := by
    rw [div_pow]
    field_simp
  rw [e]
  exact mul_le_mul (pow_le_of_le_one hq₀ hq hk) h (by positivity) hq₀

/-- **The layer factors** (Core, `prop:membership-chain`): a bound with the factor `θc_{n,m}` in the unit `a_m`, formed with the unit `a_i` of a layer `i ≤ m`, together with an excess `t`, is a bound with the
factor of the scale `j ≤ n`: `θc_{j,i}` if `j < n`, and `c⁺_{n,i}` if `j = n`.  The excess is at most `ϰ2^{-(n-m)}r_m` if `i = m`, and at most `ϰr_i` if `i < m`, for the number `ϰ` of `layerFactorPlus`. -/
theorem layerFactor_mul_add_le (hL : 28 ≤ S.L) {θ β : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hβ₀ : 0 ≤ β) (hβ : β ≤ 1 / 4) {i m : ℕ} (hij : i ≤ j) (hjn : j ≤ n) (him : i ≤ m) {r : ℕ → ℝ} (hr : ∀ i, 0 ≤ r i) (hgr : RadiusGrowth r) {t : ℝ}
    (ht : i = m → t ≤ min (β * θ / 2) ((1 - θ) * (1 - β)) * 2⁻¹ ^ (n - m) * r m) (ht' : i < m → t ≤ min (β * θ / 2) ((1 - θ) * (1 - β)) * r i) :
    sp S.L S.k i / sp S.L S.k m * (θ * layerFactor β n m * r m) + t ≤ (if j < n then θ * layerFactor β j i else layerFactorPlus θ β n i) * r i := by
  have hi := Lattices.sp_pos (k := S.k) S.Lpos i
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min (β * θ / 2) ((1 - θ) * (1 - β)) := ⟨_, rfl⟩
  have hκ₁ : κ ≤ β * θ / 2 := hκ ▸ min_le_left _ _
  have hβθ : 0 ≤ β * θ := mul_nonneg hβ₀ hθ
  rw [← hκ] at ht ht'
  obtain rfl | hlt := him.eq_or_lt
  · have h₁ := ht rfl
    rw [div_self hi.ne', one_mul]
    split_ifs with hj
    · -- the room between the factors of the scales `j` and `n`
      have hp : (2 : ℝ)⁻¹ ^ (n - i) ≤ 2⁻¹ * 2⁻¹ ^ (j - i) := by
        rw [← pow_succ']
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hp₀ : (0 : ℝ) ≤ 2⁻¹ ^ (n - i) := by positivity
      have h₂ : κ * 2⁻¹ ^ (n - i) ≤ θ * layerFactor β j i - θ * layerFactor β n i := by
        have h₃ := mul_le_mul_of_nonneg_right hκ₁ hp₀
        have h₄ := mul_le_mul_of_nonneg_left hp hβθ
        have h₅ := mul_nonneg hβθ hp₀
        simp only [layerFactor]
        linarith only [h₃, h₄, h₅]
      have h₃ := mul_le_mul_of_nonneg_right h₂ (hr i)
      linarith only [h₁, h₃]
    · rw [layerFactorPlus, ← hκ]
      linarith only [h₁]
  · have h₁ := ht' hlt
    -- the change of the unit against the growth of the radii
    obtain ⟨s, hs⟩ : ∃ s, m = i + (s + 1) := ⟨m - i - 1, by omega⟩
    have hL' : (28 : ℝ) ≤ S.L := by exact_mod_cast hL
    have esp : sp S.L S.k m = sp S.L S.k i * (S.L : ℝ) ^ (s + 1) := by
      rw [hs]; simp only [sp]; rw [pow_add]; ring
    have h₂ := hgr i m hlt
    rw [show m - i = s + 1 by omega] at h₂
    have hq₀ : (0 : ℝ) < (S.L : ℝ) ^ (s + 1) := by positivity
    have h₃ : 2 * (2 : ℝ) ^ (s + 1) ≤ (S.L : ℝ) ^ (s + 1) := by
      have a₁ : (14 : ℝ) ^ (s + 1) * 2 ^ (s + 1) ≤ (S.L : ℝ) ^ (s + 1) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by linarith only [hL']) _
      have a₂ : (2 : ℝ) ≤ 14 ^ (s + 1) := le_trans (by norm_num) (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 14) (by omega))
      exact (mul_le_mul_of_nonneg_right a₂ (by positivity)).trans a₁
    have h₄ : sp S.L S.k i / sp S.L S.k m * r m ≤ 1 / 2 * r i := by
      rw [esp, div_mul_cancel_left₀ hi.ne', inv_mul_le_iff₀ hq₀]
      have h₅ := mul_le_mul_of_nonneg_right h₃ (hr i)
      have h₆ : 0 ≤ (2 : ℝ) ^ (s + 1) * r i := mul_nonneg (by positivity) (hr i)
      linarith only [h₂, h₅, h₆]
    have hc₁ := layerFactor_le_one hβ₀ n m
    have hc₀ : 3 / 4 ≤ layerFactor β j i := by
      have : 0 ≤ β * 2⁻¹ ^ (j - i) := by positivity
      simp only [layerFactor]
      linarith only [this, hβ]
    have hq : 0 ≤ sp S.L S.k i / sp S.L S.k m * r m := mul_nonneg (div_pos hi (Lattices.sp_pos (k := S.k) S.Lpos m)).le (hr m)
    have h₅ : sp S.L S.k i / sp S.L S.k m * (θ * layerFactor β n m * r m) ≤ θ * (1 / 2 * r i) := by
      calc _ = θ * (layerFactor β n m * (sp S.L S.k i / sp S.L S.k m * r m)) := by ring
        _ ≤ θ * (1 * (sp S.L S.k i / sp S.L S.k m * r m)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc₁ hq) hθ
        _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left h₄ hθ
    have h₆ : κ * r i ≤ 1 / 8 * θ * r i := mul_le_mul_of_nonneg_right (hκ₁.trans (by linarith only [mul_le_mul_of_nonneg_right hβ hθ])) (hr i)
    have h₇ : 3 / 4 * θ * r i ≤ θ * layerFactor β j i * r i := mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left hc₀ hθ]) (hr i)
    have h₈ : 0 ≤ θ * r i := mul_nonneg hθ (hr i)
    split_ifs with hj
    · linarith only [h₁, h₅, h₆, h₇, h₈]
    · obtain rfl : j = n := le_antisymm hjn (not_lt.1 hj)
      have h₉ : 0 ≤ κ * 2⁻¹ ^ (j - i) * r i := mul_nonneg (mul_nonneg (hκ ▸ le_min (by positivity) (mul_nonneg (by linarith only [hθ₁]) (by linarith only [hβ]))) (by positivity)) (hr i)
      rw [layerFactorPlus, ← hκ]
      linarith only [h₁, h₅, h₆, h₇, h₈, h₉]

/-- **The layer factors with a room** (Core, `prop:membership-chain`): in `layerFactor_mul_add_le` for a scale `j < n` the factor can be taken `θc_{j,i} - ⅛θβ2^{-(n-i)}`. -/
theorem layerFactor_mul_add_le_room (hL : 28 ≤ S.L) {θ β : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hβ₀ : 0 ≤ β) (hβ : β ≤ 1 / 4) {i m : ℕ} (hij : i ≤ j) (hjn : j < n) (him : i ≤ m) {r : ℕ → ℝ} (hr : ∀ i, 0 ≤ r i) (hgr : RadiusGrowth r) {t : ℝ}
    (ht : i = m → t ≤ min (β * θ / 2) ((1 - θ) * (1 - β)) * 2⁻¹ ^ (n - m) * r m) (ht' : i < m → t ≤ min (β * θ / 2) ((1 - θ) * (1 - β)) * r i) :
    sp S.L S.k i / sp S.L S.k m * (θ * layerFactor β n m * r m) + t ≤ (θ * layerFactor β j i - θ * β / 8 * 2⁻¹ ^ (n - i)) * r i := by
  have hi := Lattices.sp_pos (k := S.k) S.Lpos i
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min (β * θ / 2) ((1 - θ) * (1 - β)) := ⟨_, rfl⟩
  have hκ₁ : κ ≤ β * θ / 2 := hκ ▸ min_le_left _ _
  have hβθ : 0 ≤ β * θ := mul_nonneg hβ₀ hθ
  rw [← hκ] at ht ht'
  have hp₀ : (0 : ℝ) ≤ 2⁻¹ ^ (n - i) := by positivity
  obtain rfl | hlt := him.eq_or_lt
  · have h₁ := ht rfl
    rw [div_self hi.ne', one_mul]
    have hp : (2 : ℝ)⁻¹ ^ (n - i) ≤ 2⁻¹ * 2⁻¹ ^ (j - i) := by
      rw [← pow_succ']
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h₂ : κ * 2⁻¹ ^ (n - i) ≤ θ * layerFactor β j i - θ * β / 8 * 2⁻¹ ^ (n - i) - θ * layerFactor β n i := by
      have h₃ := mul_le_mul_of_nonneg_right hκ₁ hp₀
      have h₄ := mul_le_mul_of_nonneg_left hp hβθ
      have h₅ := mul_nonneg hβθ hp₀
      simp only [layerFactor]
      linarith only [h₃, h₄, h₅]
    have h₃ := mul_le_mul_of_nonneg_right h₂ (hr i)
    linarith only [h₁, h₃]
  · have h₁ := ht' hlt
    -- the change of the unit against the growth of the radii
    obtain ⟨s, hs⟩ : ∃ s, m = i + (s + 1) := ⟨m - i - 1, by omega⟩
    have hL' : (28 : ℝ) ≤ S.L := by exact_mod_cast hL
    have h₄ : sp S.L S.k i / sp S.L S.k m * r m ≤ 1 / 2 * r i := by
      have esp : sp S.L S.k m = sp S.L S.k i * (S.L : ℝ) ^ (s + 1) := by
        rw [hs]; simp only [sp]; rw [pow_add]; ring
      have h₂ := hgr i m hlt
      rw [show m - i = s + 1 by omega] at h₂
      have h₃ : 2 * (2 : ℝ) ^ (s + 1) ≤ (S.L : ℝ) ^ (s + 1) := by
        have a₁ : (14 : ℝ) ^ (s + 1) * 2 ^ (s + 1) ≤ (S.L : ℝ) ^ (s + 1) := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by linarith only [hL']) _
        have a₂ : (2 : ℝ) ≤ 14 ^ (s + 1) := le_trans (by norm_num) (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 14) (by omega))
        exact (mul_le_mul_of_nonneg_right a₂ (by positivity)).trans a₁
      rw [esp, div_mul_cancel_left₀ hi.ne', inv_mul_le_iff₀ (by positivity)]
      have h₅ := mul_le_mul_of_nonneg_right h₃ (hr i)
      have h₆ : 0 ≤ (2 : ℝ) ^ (s + 1) * r i := mul_nonneg (by positivity) (hr i)
      linarith only [h₂, h₅, h₆]
    have hq : 0 ≤ sp S.L S.k i / sp S.L S.k m * r m := mul_nonneg (div_pos hi (Lattices.sp_pos S.Lpos m)).le (hr m)
    have hc₁ : θ * layerFactor β n m ≤ θ := mul_le_of_le_one_right hθ (layerFactor_le_one hβ₀ n m)
    have hc₀ : 3 / 4 ≤ layerFactor β j i := by
      have : 0 ≤ β * 2⁻¹ ^ (j - i) := by positivity
      simp only [layerFactor]
      linarith only [this, hβ]
    have h₅ : sp S.L S.k i / sp S.L S.k m * (θ * layerFactor β n m * r m) ≤ θ * (1 / 2 * r i) := by
      calc _ = θ * layerFactor β n m * (sp S.L S.k i / sp S.L S.k m * r m) := by ring
        _ ≤ θ * (sp S.L S.k i / sp S.L S.k m * r m) := mul_le_mul_of_nonneg_right hc₁ hq
        _ ≤ _ := mul_le_mul_of_nonneg_left h₄ hθ
    have h₆ : κ ≤ θ * (1 / 8) := hκ₁.trans (by linarith only [mul_le_mul_of_nonneg_right hβ hθ])
    have h₇ : θ * β / 8 * 2⁻¹ ^ (n - i) ≤ θ * (1 / 32) := by
      have h₈ : θ * β / 8 * 2⁻¹ ^ (n - i) ≤ θ * β / 8 := mul_le_of_le_one_right (by linarith only [hβθ]) (pow_le_one₀ (by norm_num) (by norm_num))
      exact h₈.trans (by linarith only [mul_le_mul_of_nonneg_left hβ hθ])
    have h₈ : θ * (1 / 2) + κ ≤ θ * layerFactor β j i - θ * β / 8 * 2⁻¹ ^ (n - i) := by linarith only [h₆, h₇, mul_le_mul_of_nonneg_left hc₀ hθ, hθ]
    have h₉ := mul_le_mul_of_nonneg_right h₈ (hr i)
    linarith only [h₁, h₅, h₉]

/-- **The explicit conditions with an excess** (Core, `prop:membership-chain`, "The layer factors" and "The quantities and their excesses").  Let the pair `(𝐔, 𝐉)` satisfy the explicit conditions for the scale
`n` on `Y`, for the domains `Ω`, with the factors `d₁`.  Let `X ⊆ Y`, and let `Ω'` be domains with the scale `j` whose layer index `i` at a site of `X` is at most the layer index `m` for `Ω`.  Let `V = e^{ia₀A''}U`
over the same gauge field `U`, let its plaquettes differ from those of `𝐔` by at most `E₀(i, x)(a₀/a_i)²`, let `A''` with its first differences differ from `A'` by at most `E₁(i, x)` in the unit `a_i`, and let
`𝐉' = 𝐉 + D^*_U K₁ + p₁`, where the numbers of `K₁` and `p₁` are at most `E_J(i, x)`.  If `(a_i/a_m)d₁(m)r_m` and the excess together are at most `d(i)r_i` for each of the three radii `r`, then `(V, 𝐉')` satisfies the
explicit conditions for the scale `j` on `X`, for the domains `Ω'`, with the factors `d`. -/
theorem ExplicitConditions.add_excess (hG : G.LieInput) (hN : 4 < SequenceAverages.N0 S) (h : ExplicitConditions S G βd Ω n Y d₁ ρ₀ ρ₁ CJ Ub J U A' K ψ p) (hΩ : Ω 0 = Set.univ) (hXY : X ⊆ Y) (hβ : 0 ≤ βd)
    {E₀ E₁ EJ : ℕ → Site (SequenceAverages.N0 S) → ℝ} (hE₀₀ : ∀ i x, 0 ≤ E₀ i x) (hEJ₀ : ∀ i x, 0 ≤ EJ i x) (hd₀ : ∀ m, 0 ≤ d₁ m * ρ₀ m)
    (hlay : ∀ i m x, InLayer S Ω' j i x → InLayer S Ω n m x → x ∈ fineSet S X → i ≤ m ∧ sp S.L S.k i / sp S.L S.k m * (d₁ m * ρ₀ m) + E₀ i x ≤ d i * ρ₀ i ∧
      sp S.L S.k i / sp S.L S.k m * (d₁ m * ρ₁ m) + E₁ i x ≤ d i * ρ₁ i ∧ sp S.L S.k i / sp S.L S.k m * (d₁ m * (ρ₀ m / CJ)) + EJ i x ≤ d i * (ρ₀ i / CJ))
    (hrep : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → V μ x = expU ((Complex.I * aC S) • A'' μ x) * U μ x) (hV : ∀ μ x, V μ x ∈ G.complexified) (hA : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → A'' μ x ∈ G.lieC)
    (hplaq : ∀ i x, InLayer S Ω' j i x → ∀ μ ν, μ ≠ ν → PlaqIn (fineSet S X) μ ν x →
      hs ((plaq V μ ν x : Matrix (Fin N) (Fin N) ℂ) - (plaq Ub μ ν x : Matrix (Fin N) (Fin N) ℂ)) ≤ E₀ i x * (a0 S / sp S.L S.k i) ^ 2)
    (hsup : ∀ i x, InLayer S Ω' j i x → ∀ μ, x ∈ bondsOf (fineSet S X) μ → sp S.L S.k i * ‖A'' μ x - A' μ x‖ ≤ E₁ i x)
    (hgrad : ∀ i x, InLayer S Ω' j i x → ∀ μ ν, PlaqIn (fineSet S X) μ ν x → sp S.L S.k i ^ 2 * ‖Transports.gradU (aC S) U A'' (μ, ν) x - Transports.gradU (aC S) U A' (μ, ν) x‖ ≤ E₁ i x)
    (hKm : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → K₁ μ ν x ∈ G.lieC) (hKs : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → K₁ ν μ x = -K₁ μ ν x)
    (hKn : ∀ i x, InLayer S Ω' j i x → ∀ μ ν, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → sp S.L S.k i ^ 2 * ‖K₁ μ ν x‖ ≤ EJ i x)
    (hKh : ∀ i x, InLayer S Ω' j i x → ∀ μ ν x' γ, μ ≠ ν → pairBox S (squareOffsets μ ν) (squareOffsets_nonempty μ ν) x x' ⊆ X → x ≠ x' → Blocks.d1 x x' ≤ S.L ^ i → Transports.IsShortest x x' γ →
      sp S.L S.k i ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ i) ^ (-βd) * ‖Ad (U.hol γ) (K₁ μ ν x') - K₁ μ ν x‖) ≤ EJ i x)
    (hpm : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → p₁ μ x ∈ G.lieC) (hpn : ∀ i x, InLayer S Ω' j i x → ∀ μ, IsInteriorBond S (fineSet S X) μ x → sp S.L S.k i ^ 3 * ‖p₁ μ x‖ ≤ EJ i x)
    (hsec : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → J' μ x = J μ x + Ds2 (aC S) U K₁ μ x + p₁ μ x) :
    ExplicitConditions S G βd Ω' j X d ρ₀ ρ₁ CJ V J' U A'' (K + K₁) ψ (p + p₁) := by
  have hfin : fineSet S X ⊆ fineSet S Y := fun x hx ↦ hXY hx
  have hbd {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : x ∈ bondsOf (fineSet S X) μ) : x ∈ bondsOf (fineSet S Y) μ := ⟨hfin hx.1, hfin hx.2⟩
  have hint {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : IsInteriorBond S (fineSet S X) μ x) : IsInteriorBond S (fineSet S Y) μ x :=
    ⟨hbd hx.1, fun ν hν ↦ ⟨plaqIn_mono S hfin (hx.2 ν hν).1, plaqIn_mono S hfin (hx.2 ν hν).2⟩⟩
  -- a site of a pair box, and the weights of the Hölder numbers
  have hcor {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty) (h₀ : (0 : Fin 4 → ℤ) ∈ O) {x x' : Site (SequenceAverages.N0 S)} (hb : pairBox S O hO x x' ⊆ X) : x ∈ fineSet S X := by
    have h₁ := hb (corner_mem_pairBox_left S hO h₀ (fun κ ↦ by simp) hN x x')
    rwa [offSite_zero] at h₁
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hw {x x' : Site (SequenceAverages.N0 S)} (hxx : x ≠ x') {i m : ℕ} (him : i ≤ m) {T : ℝ} (hT : 0 ≤ T) :
      ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ i) ^ (-βd) * T ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ m) ^ (-βd) * T := by
    have hd : (0 : ℝ) < Blocks.d1 x x' := by exact_mod_cast Transports.d1_pos hxx
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity) (div_le_div_of_nonneg_left hd.le (by positivity) (pow_le_pow_right₀ hL him)) (neg_nonpos.2 hβ)) hT
  have hw₀ (x x' : Site (SequenceAverages.N0 S)) (i : ℕ) : (0 : ℝ) ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ i) ^ (-βd) := Real.rpow_nonneg (by positivity) _
  have hdist {x x' : Site (SequenceAverages.N0 S)} {i m : ℕ} (him : i ≤ m) (hd : Blocks.d1 x x' ≤ S.L ^ i) : Blocks.d1 x x' ≤ S.L ^ m := hd.trans (Nat.pow_le_pow_right S.Lpos him)
  -- the change of the unit for the plaquettes
  have hpl {i m : ℕ} (him : i ≤ m) {t : ℝ} (ht : 0 ≤ t) : t * (a0 S / sp S.L S.k m) ^ 2 ≤ sp S.L S.k i / sp S.L S.k m * t * (a0 S / sp S.L S.k i) ^ 2 := by
    have hi := Lattices.sp_pos (k := S.k) S.Lpos i
    have hm := Lattices.sp_pos (k := S.k) S.Lpos m
    have h₁ := sp_pow_mul_le_of_le (S := S) him two_ne_zero (T := t * (a0 S / sp S.L S.k m) ^ 2) (c := t * a0 S ^ 2) (by positivity) (le_of_eq (by field_simp))
    calc _ = sp S.L S.k i ^ 2 * (t * (a0 S / sp S.L S.k m) ^ 2) / sp S.L S.k i ^ 2 := by field_simp
      _ ≤ sp S.L S.k i / sp S.L S.k m * (t * a0 S ^ 2) / sp S.L S.k i ^ 2 := div_le_div_of_nonneg_right h₁ (by positivity)
      _ = _ := by field_simp
  have hex (x : Site (SequenceAverages.N0 S)) : ∃ m, InLayer S Ω n m x := (exists_inLayer hΩ n x).imp fun _ h ↦ h.1
  refine
    { rep := hrep
      real_mem := h.real_mem
      pair_mem := hV
      form_mem := hA
      plaq_real := fun i x hx μ ν hne hP ↦ ?_
      plaq_pair := fun i x hx μ ν hne hP ↦ ?_
      form_sup := fun i x hx μ hb ↦ ?_
      form_grad := fun i x hx μ ν hP ↦ ?_
      K_mem := fun μ ν x hne hP ↦ (G.lieCSubmodule hG).add_mem (h.K_mem μ ν x hne (plaqIn_mono S hfin hP)) (hKm μ ν x hne hP)
      ψ_mem := fun x hx ↦ h.ψ_mem x (hfin hx)
      p_mem := fun μ x hI ↦ (G.lieCSubmodule hG).add_mem (h.p_mem μ x (hint hI)) (hpm μ x hI)
      K_skew := fun μ ν x hne hP ↦ ?_
      second := fun μ x hI ↦ ?_
      K_sup := fun i x hx μ ν hne hP ↦ ?_
      K_holder := fun i x hx μ ν x' γ hne hb hxx hd hγ ↦ ?_
      ψ_sup := fun i x hx hxX ↦ ?_
      ψ_holder := fun i x hx x' γ hb hxx hd hγ ↦ ?_
      p_sup := fun i x hx μ hI ↦ ?_ }
  · obtain ⟨m, hm⟩ := hex x
    obtain ⟨him, h₀, -⟩ := hlay i m x hx hm hP.1
    exact ((h.plaq_real m x hm μ ν hne (plaqIn_mono S hfin hP)).trans (hpl him (hd₀ m))).trans (mul_le_mul_of_nonneg_right (by linarith only [h₀, hE₀₀ i x]) (sq_nonneg _))
  · obtain ⟨m, hm⟩ := hex x
    obtain ⟨him, h₀, -⟩ := hlay i m x hx hm hP.1
    have h₁ := hs_add_le ((plaq V μ ν x : Matrix (Fin N) (Fin N) ℂ) - (plaq Ub μ ν x : Matrix (Fin N) (Fin N) ℂ)) ((plaq Ub μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1)
    rw [sub_add_sub_cancel] at h₁
    refine h₁.trans ((add_le_add (hplaq i x hx μ ν hne hP) ((h.plaq_pair m x hm μ ν hne (plaqIn_mono S hfin hP)).trans (hpl him (hd₀ m)))).trans ?_)
    rw [← add_mul, add_comm]
    exact mul_le_mul_of_nonneg_right h₀ (sq_nonneg _)
  · obtain ⟨m, hm⟩ := hex x
    obtain ⟨him, -, h₀, -⟩ := hlay i m x hx hm hb.1
    have h₁ := mul_le_mul_of_nonneg_left (norm_le_insert' (A'' μ x) (A' μ x)) (Lattices.sp_pos (k := S.k) S.Lpos i).le
    have h₂ := sp_pow_mul_le_of_le him one_ne_zero (norm_nonneg _) ((pow_one (sp S.L S.k m)).symm ▸ h.form_sup m x hm μ (hbd hb))
    rw [pow_one] at h₂
    linarith only [h₁, h₂, h₀, hsup i x hx μ hb]
  · obtain ⟨m, hm⟩ := hex x
    obtain ⟨him, -, h₀, -⟩ := hlay i m x hx hm hP.1
    have h₁ := mul_le_mul_of_nonneg_left (norm_le_insert' (Transports.gradU (aC S) U A'' (μ, ν) x) (Transports.gradU (aC S) U A' (μ, ν) x)) (sq_nonneg (sp S.L S.k i))
    have h₂ := sp_pow_mul_le_of_le him two_ne_zero (norm_nonneg _) (h.form_grad m x hm μ ν (plaqIn_mono S hfin hP))
    linarith only [h₁, h₂, h₀, hgrad i x hx μ ν hP]
  · simp only [Pi.add_apply, h.K_skew μ ν x hne (plaqIn_mono S hfin hP), hKs μ ν x hne hP, neg_add]
  · rw [hsec μ x hI, h.second μ x (hint hI), Ds2_add]
    simp only [Pi.add_apply]
    abel
  · obtain ⟨m, hm⟩ := hex x
    obtain ⟨him, -, -, h₀⟩ := hlay i m x hx hm hP.1
    have h₁ := mul_le_mul_of_nonneg_left (norm_add_le (K μ ν x) (K₁ μ ν x)) (sq_nonneg (sp S.L S.k i))
    have h₂ := sp_pow_mul_le_of_le him two_ne_zero (norm_nonneg _) (h.K_sup m x hm μ ν hne (plaqIn_mono S hfin hP))
    simp only [Pi.add_apply]
    linarith only [h₁, h₂, h₀, hKn i x hx μ ν hne hP]
  · obtain ⟨m, hm⟩ := hex x
    obtain ⟨him, -, -, h₀⟩ := hlay i m x hx hm (hcor _ (by simp [squareOffsets]) hb)
    have e : Ad (U.hol γ) ((K + K₁) μ ν x') - (K + K₁) μ ν x = (Ad (U.hol γ) (K μ ν x') - K μ ν x) + (Ad (U.hol γ) (K₁ μ ν x') - K₁ μ ν x) := by
      simp only [Pi.add_apply, Ad_add]
      abel
    have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_add_le (Ad (U.hol γ) (K μ ν x') - K μ ν x) (Ad (U.hol γ) (K₁ μ ν x') - K₁ μ ν x)) (hw₀ x x' i)) (sq_nonneg (sp S.L S.k i))
    have h₂ := sp_pow_mul_le_of_le him two_ne_zero (mul_nonneg (hw₀ x x' m) (norm_nonneg _)) (h.K_holder m x hm μ ν x' γ hne (hb.trans hXY) hxx (hdist him hd) hγ)
    have h₃ := mul_le_mul_of_nonneg_left (hw hxx him (norm_nonneg (Ad (U.hol γ) (K μ ν x') - K μ ν x))) (sq_nonneg (sp S.L S.k i))
    rw [e]
    linarith only [h₁, h₂, h₃, h₀, hKh i x hx μ ν x' γ hne hb hxx hd hγ]
  · obtain ⟨m, hm⟩ := hex x
    obtain ⟨him, -, -, h₀⟩ := hlay i m x hx hm hxX
    have h₂ := sp_pow_mul_le_of_le him two_ne_zero (norm_nonneg _) (h.ψ_sup m x hm (hfin hxX))
    linarith only [h₂, h₀, hEJ₀ i x]
  · obtain ⟨m, hm⟩ := hex x
    obtain ⟨him, -, -, h₀⟩ := hlay i m x hx hm (hcor _ (by simp [siteOffsets]) hb)
    have h₂ := sp_pow_mul_le_of_le him two_ne_zero (mul_nonneg (hw₀ x x' m) (norm_nonneg _)) (h.ψ_holder m x hm x' γ (hb.trans hXY) hxx (hdist him hd) hγ)
    have h₃ := mul_le_mul_of_nonneg_left (hw hxx him (norm_nonneg (Ad (U.hol γ) (ψ x') - ψ x))) (sq_nonneg (sp S.L S.k i))
    linarith only [h₂, h₃, h₀, hEJ₀ i x]
  · obtain ⟨m, hm⟩ := hex x
    obtain ⟨him, -, -, h₀⟩ := hlay i m x hx hm hI.1.1
    have h₁ := mul_le_mul_of_nonneg_left (norm_add_le (p μ x) (p₁ μ x)) (pow_pos (Lattices.sp_pos (k := S.k) S.Lpos i) 3).le
    have h₂ := sp_pow_mul_le_of_le him three_ne_zero (norm_nonneg _) (h.p_sup m x hm μ (hint hI))
    simp only [Pi.add_apply]
    linarith only [h₁, h₂, h₀, hpn i x hx μ hI]

end CoreLean.WilsonLoop
