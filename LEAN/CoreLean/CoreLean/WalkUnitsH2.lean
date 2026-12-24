/-
`lem:walk-cube`(vi) of BALABAN_CORE.tex in the frame (`eq:unit-holder` with the trivial transports): for a real function
`φ` supported in `Δ̃(y)` with `|φ| ≤ Φ_∞` and the modulus `Φ_β` at the scale `j`, and a form `f` with `‖f‖ ≤ t` and
`‖f(b⁺) - f(b⁻)‖ ≤ t/a_j` on the bonds of the cube of the radius `2a_j` about `y`,
`‖φf‖^{(j)}_β ≤ (Φ_∞ + Φ_β)t`: the shortest paths of the pairs which enter run in this cube (`between_of_shortest`), the
difference along the path is the sum of the differences along its bonds (`telescope_le`), and
`d₁/a_j ≤ (d₁/a_j)^β`.

* `holder_vi_triv`.
-/
module

public import CoreLean.WalkUnitsH
public import CoreLean.HolderTelescope

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Transports

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
/-- **`eq:unit-holder` with the trivial transports.** -/
theorem holder_vi_triv {n : ℕ} [NeZero n] {L j : ℕ} (hL : 0 < L) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (y : Site n) (φ : Site n → ℝ) (f : Site n → Mat) {Φi Φb t : ℝ} (hΦi : 0 ≤ Φi) (hΦb : 0 ≤ Φb) (ht : 0 ≤ t)
    (hφs : ∀ x, (L : ℝ) ^ j ≤ (Blocks.dinf x y : ℝ) → φ x = 0) (hφb : ∀ x, |φ x| ≤ Φi)
    (hφm : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ (L : ℝ) ^ j →
      |φ x - φ x'| ≤ Φb * ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ j) ^ β)
    (hft : ∀ z, (Blocks.dinf z y : ℝ) < 2 * (L : ℝ) ^ j → ‖f z‖ ≤ t)
    (hfd : ∀ b : Bond n, (Blocks.dinf b.site y : ℝ) < 2 * (L : ℝ) ^ j → (Blocks.dinf b.plus y : ℝ) < 2 * (L : ℝ) ^ j →
      ‖f b.plus - f b.site‖ ≤ t / (L : ℝ) ^ j) :
    holderNorm L j (SmallPlaquettes.triv : Config N n) β (fun (_ : Unit) x => ((φ x : ℝ) : ℂ) • f x) ≤
      (Φi + Φb) * t := by
  have hLp : (0 : ℝ) < (L : ℝ) ^ j := by positivity
  refine (holderNorm_le_iff (by positivity)).2 fun c x x' γ hne hd hγ => ?_
  rw [term_le_iff hne hL]
  rw [SFBounds.hol_triv, Ad_one]
  set r := ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ j)
  have hr0 : 0 < r := by have := d1_pos hne; positivity
  have hr1 : r ≤ 1 := by rw [div_le_one hLp]; exact_mod_cast hd
  have hrβ : r ≤ r ^ β := LocalLaplacian.rpow_ge_self hr0.le hr1 hβ0 hβ1
  by_cases h0 : φ x = 0 ∧ φ x' = 0
  · rw [h0.1, h0.2]; simp only [Complex.ofReal_zero, zero_smul, sub_self, norm_zero]
    positivity
  -- one end lies in `Δ̃(y)`, so the path runs in the cube of the radius `2a_j`
  have hd' : (Blocks.d1 x x' : ℝ) ≤ (L : ℝ) ^ j := by exact_mod_cast hd
  have hin : (Blocks.dinf x y : ℝ) < (L : ℝ) ^ j ∨ (Blocks.dinf x' y : ℝ) < (L : ℝ) ^ j := by
    by_contra hc
    push_neg at hc
    exact h0 ⟨hφs x hc.1, hφs x' hc.2⟩
  have hreg : ∀ p, Blocks.d1 x p + Blocks.d1 p x' = Blocks.d1 x x' → (Blocks.dinf p y : ℝ) < 2 * (L : ℝ) ^ j := by
    intro p hp
    have h1 : (Blocks.d1 x p : ℝ) ≤ (L : ℝ) ^ j := by
      have : (Blocks.d1 x p : ℝ) ≤ Blocks.d1 x x' := by exact_mod_cast (show Blocks.d1 x p ≤ Blocks.d1 x x' by omega)
      linarith
    have h2 : (Blocks.d1 p x' : ℝ) ≤ (L : ℝ) ^ j := by
      have : (Blocks.d1 p x' : ℝ) ≤ Blocks.d1 x x' := by exact_mod_cast (show Blocks.d1 p x' ≤ Blocks.d1 x x' by omega)
      linarith
    rcases hin with hx | hx
    · have t1 := Blocks.dinf_triangle p x y
      have t2 : (Blocks.dinf p x : ℝ) ≤ Blocks.d1 p x := by exact_mod_cast Blocks.dinf_le_d1 p x
      rw [d1_comm] at t2
      have : (Blocks.dinf p y : ℝ) ≤ Blocks.dinf p x + Blocks.dinf x y := by exact_mod_cast t1
      linarith
    · have t1 := Blocks.dinf_triangle p x' y
      have t2 : (Blocks.dinf p x' : ℝ) ≤ Blocks.d1 p x' := by exact_mod_cast Blocks.dinf_le_d1 p x'
      have : (Blocks.dinf p y : ℝ) ≤ Blocks.dinf p x' + Blocks.dinf x' y := by exact_mod_cast t1
      linarith
  have hxr : (Blocks.dinf x y : ℝ) < 2 * (L : ℝ) ^ j := hreg x (by rw [d1_self]; simp)
  have hx'r : (Blocks.dinf x' y : ℝ) < 2 * (L : ℝ) ^ j := hreg x' (by rw [d1_self]; simp)
  -- the difference along the path
  have hbtw := between_of_shortest hγ
  obtain ⟨hpath, hend, hlen⟩ := hγ
  have htel := telescope_le (SmallPlaquettes.triv : Config N n) f γ x 1 hpath (C := 1) fun π _ Z => by
    rw [SFBounds.hol_triv, Ad_one, Ad_one, one_mul]
  rw [hend, Ad_one, SFBounds.hol_triv, Ad_one, one_mul] at htel
  have hbd : ∀ b ∈ γ, ‖bondDiff (SmallPlaquettes.triv : Config N n) f b‖ ≤ t / (L : ℝ) ^ j := fun b hb => by
    have hv : (SmallPlaquettes.triv : Config N n).val b = 1 := by
      unfold Config.val; split_ifs <;> simp [SmallPlaquettes.triv]
    simp only [bondDiff, hv, Ad_one]
    exact hfd b (hreg _ (hbtw b hb).1) (hreg _ (hbtw b hb).2)
  have hsum : (γ.map fun b => ‖bondDiff (SmallPlaquettes.triv : Config N n) f b‖).sum ≤ γ.length * (t / (L : ℝ) ^ j) := by
    have := List.sum_le_card_nsmul (γ.map fun b => ‖bondDiff (SmallPlaquettes.triv : Config N n) f b‖)
      (t / (L : ℝ) ^ j) (fun a ha => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
        exact hbd b hb)
    simpa [List.length_map, nsmul_eq_mul] using this
  have hdiff : ‖f x' - f x‖ ≤ r ^ β * t := by
    refine htel.trans (hsum.trans ?_)
    rw [hlen]
    calc (Blocks.d1 x x' : ℝ) * (t / (L : ℝ) ^ j) = r * t := by simp only [r]; ring
      _ ≤ r ^ β * t := mul_le_mul_of_nonneg_right hrβ ht
  -- the product
  have e : ((φ x' : ℝ) : ℂ) • f x' - ((φ x : ℝ) : ℂ) • f x =
      ((φ x' : ℝ) : ℂ) • (f x' - f x) + (((φ x' - φ x : ℝ)) : ℂ) • f x := by push_cast; module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have t1 : |φ x'| * ‖f x' - f x‖ ≤ Φi * (r ^ β * t) := mul_le_mul (hφb x') hdiff (norm_nonneg _) hΦi
  have t2 : |φ x' - φ x| * ‖f x‖ ≤ Φb * r ^ β * t := by
    rw [abs_sub_comm]
    exact mul_le_mul (hφm x x' hd') (hft x hxr) (norm_nonneg _) (by positivity)
  calc |φ x'| * ‖f x' - f x‖ + |φ x' - φ x| * ‖f x‖ ≤ Φi * (r ^ β * t) + Φb * r ^ β * t := add_le_add t1 t2
    _ = r ^ β * ((Φi + Φb) * t) := by ring

end WalkLocal
end CoreLean

end
