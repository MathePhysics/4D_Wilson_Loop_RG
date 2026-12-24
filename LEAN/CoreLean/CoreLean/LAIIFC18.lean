module

public import CoreLean.DPA1

@[expose] public section

/-! # The transports of a moved configuration stay below `2` near a form with room

BALABAN_CORE.tex, `lem:domain-pair-admissible` and the proof of `prop:localised-action`, "(ii): holomorphy": the transports
of `e^{iB}U₀`, `U₀` a gauge field, along a path of `m` bonds are bounded by `e^{2δm}` if `‖B‖ ⩽ δ` at the bonds of the
path (`norm_Ad_hol_moved_le`); at the critical pair `2δm ⩽ 1/4`, which leaves room: for every `B` within
`1/(8(m + 1))` of `B₀` the exponent is at most `1/2`, and `e^{1/2} < 2` (`moved_hol_two_near`).
* `exp_half_lt_two`, `moved_hol_two_near`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `e^{1/2} < 2`. -/
lemma exp_half_lt_two : Real.exp (1 / 2) < 2 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  by_contra hc
  push Not at hc
  have h4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hc 2
  rw [h2] at h4
  norm_num at h4
  linarith only [h1, h4]

/-- **The transports of a moved configuration stay below `2` near a form with room** (see the module documentation). -/
theorem moved_hol_two_near {n : ℕ} [NeZero n] (U0 : Config N n)
    (hU0 : ∀ μ x, ((U0 μ x : Matˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) (m : ℕ) (P : Bond n → Prop)
    (B₀ : Fin 4 → Site n → Mat) {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀) (hδm : 2 * δ₀ * m ≤ 1 / 4)
    (hB₀ : ∀ b, P b → ‖B₀ b.dir (if b.pos then b.site else b.site - unit n b.dir)‖ ≤ δ₀) :
    ∀ B : Fin 4 → Site n → Mat, ‖B - B₀‖ < 1 / (8 * ((m : ℝ) + 1)) → ∀ γ : List (Bond n), (∀ b ∈ γ, P b) →
      γ.length ≤ m → ∀ Z : Mat, ‖Ad ((AverageHolo.moveC U0 B).hol γ) Z‖ ≤ 2 * ‖Z‖ := by
  intro B hB γ hγ hlen Z
  set ρ := 1 / (8 * ((m : ℝ) + 1)) with hρ
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hρ0 : 0 < ρ := by positivity
  -- the bonds of the path: `‖B‖ ⩽ δ₀ + ρ`
  have hδb : ∀ b ∈ γ, ‖B b.dir (if b.pos then b.site else b.site - unit n b.dir)‖ ≤ δ₀ + ρ := fun b hb => by
    have h1 : ‖(B - B₀) b.dir (if b.pos then b.site else b.site - unit n b.dir)‖ ≤ ‖B - B₀‖ :=
      (norm_le_pi_norm ((B - B₀) b.dir) _).trans (norm_le_pi_norm (B - B₀) b.dir)
    have h2 := hB₀ b (hγ b hb)
    have h3 := norm_le_insert' (B b.dir (if b.pos then b.site else b.site - unit n b.dir))
      (B₀ b.dir (if b.pos then b.site else b.site - unit n b.dir))
    have e : B b.dir (if b.pos then b.site else b.site - unit n b.dir) -
        B₀ b.dir (if b.pos then b.site else b.site - unit n b.dir) =
        (B - B₀) b.dir (if b.pos then b.site else b.site - unit n b.dir) := rfl
    rw [e] at h3
    linarith only [h1, h2, h3, hB]
  have hmain := WalkLocal.norm_Ad_hol_moved_le U0 hU0 B γ hδb Z
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg Z))
  -- `2(δ₀ + ρ)|γ| ⩽ 2δ₀m + 2ρm ⩽ 1/4 + 1/4`
  have hlen' : (γ.length : ℝ) ≤ m := by exact_mod_cast hlen
  have hρm : 2 * ρ * m ≤ 1 / 4 := by
    have e : 2 * ρ * (m : ℝ) = m / (4 * (m + 1)) := by rw [hρ]; field_simp; ring
    rw [e, div_le_iff₀ (by positivity)]
    linarith only [hm0]
  have hδρ : 0 ≤ δ₀ + ρ := by linarith only [hδ₀, hρ0]
  have h1 : 2 * (δ₀ + ρ) * γ.length ≤ 2 * (δ₀ + ρ) * m :=
    mul_le_mul_of_nonneg_left hlen' (by linarith only [hδρ])
  have h2 : 2 * (δ₀ + ρ) * γ.length ≤ 1 / 2 := by
    have e : 2 * (δ₀ + ρ) * (m : ℝ) = 2 * δ₀ * m + 2 * ρ * m := by ring
    linarith only [h1, e, hδm, hρm]
  exact (Real.exp_le_exp.2 h2).trans exp_half_lt_two.le

end RetainedSmallField
end CoreLean
