module

public import CoreLean.LocalUnitsProof
public import CoreLean.LocalUnitsEnvelopes
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:vertex-walks`, terms (e): local tools

BALABAN_CORE.tex, proof of `lem:vertex-walks`, terms of one cube (e) (l. 10195–10199). The bounds
`eq:vertex-weights` of the local parts `ℒ^{0/μ, A/λ}_□` use, at a site `x`:
* the field norm of a component `A_ν` of a `1`-form, which is at most that of `A` (`field_comp_le`);
* the curvature factors `D_μD_νλ − D_νD_μλ` and `κ_{μν}` with the plaquette at `x`, respectively at `x − e_μ − e_ν`,
  and the transports of its two links only: `a^{-2}·16δ` times the value of `λ` at the opposite corner if
  `‖𝐔(∂p) − 1‖ ≤ δ ≤ 1/4` (`curv_D1`, `curv_kappa`);
* the Laplacian of `hλ` for a real function `h`: `Δ_𝐔(hλ)(x) − h(x)Δ_𝐔λ(x)` is a combination of the first
  differences of `h` times `D_μλ(x)`, `D^*_μλ(x)` and of its second differences times `λ(x)` (`lap_hmul_eq`,
  `lap_hmul_le`).
* `field_comp_le`, `curv_D1`, `curv_kappa`, `lap_hmul_eq`, `lap_hmul_le`. -/

open scoped Matrix.Norms.L2Operator
open Complex

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SFBounds SmallFieldBlocks
  Transports

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The field norm of a component** of a `1`-form is at most the field norm of the `1`-form:
`N_y(A_ν) ≤ N_y(A)` (both suprema are over the same sites and pairs, with fewer components). -/
lemma field_comp_le (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (A : Form1 N (SequenceAverages.N0 S))
    (ν : Fin 4) (y : Bp S) :
    retainedBlockNorm U β (.field 1) (fun _ => A ν) y ≤ retainedBlockNorm U β (.field 4) A y := by
  dsimp only [retainedBlockNorm]
  apply add_le_add
  · refine Real.sSup_le ?_ (Real.sSup_nonneg ?_)
    · rintro t ⟨x, hx, rfl⟩
      refine le_trans ?_ (le_csSup (blk_finite y fun x => (SequenceAverages.a0 S * aB S y)⁻¹ * ‖fun i => A i x‖ +
        ‖fun j : Fin 4 × Fin 4 => Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U j.2 (A j.1) x‖).bddAbove ⟨x, hx, rfl⟩)
      have h1 : ‖fun _ : Fin 1 => A ν x‖ ≤ ‖fun i => A i x‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ => norm_le_pi_norm (fun i => A i x) ν
      have h2 : ‖fun j : Fin 1 × Fin 4 => Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U j.2 ((fun _ => A ν) j.1) x‖ ≤
          ‖fun j : Fin 4 × Fin 4 => Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U j.2 (A j.1) x‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j =>
          norm_le_pi_norm (fun j : Fin 4 × Fin 4 => Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U j.2 (A j.1) x) (ν, j.2)
      have h3 : 0 ≤ (SequenceAverages.a0 S * aB S y)⁻¹ :=
        inv_nonneg.2 (mul_nonneg (SequenceAverages.a0_pos S).le (aB_pos S y).le)
      exact add_le_add (mul_le_mul_of_nonneg_left h1 h3) h2
    · rintro t ⟨x, -, rfl⟩
      exact add_nonneg (mul_nonneg (inv_nonneg.2 (mul_nonneg (SequenceAverages.a0_pos S).le (aB_pos S y).le))
        (norm_nonneg _)) (norm_nonneg _)
  · refine Real.sSup_le ?_ (Real.sSup_nonneg ?_)
    · rintro t ⟨j, x, x', γ, hx, hx', hne, hγ, rfl⟩
      exact le_csSup (localHolder_set_finite U β
        (fun j : Fin 4 × Fin 4 => Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U j.2 (A j.1)) y).bddAbove
        ⟨(ν, j.2), x, x', γ, hx, hx', hne, hγ, rfl⟩
    · rintro t ⟨j, x, x', γ, -, -, -, -, rfl⟩
      exact mul_nonneg (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (aB_pos S y).le) _) (norm_nonneg _)

section Curvature

variable {n : ℕ} [NeZero n]

/-- **The curvature factor at the plaquette at `x`**: `‖(D_μD_ν − D_νD_μ)λ(x)‖ ≤ |a|^{-2}·16δ‖λ(x + e_μ + e_ν)‖` if
`‖𝐔(∂p_{μν}(x)) − 1‖ ≤ δ ≤ 1/4` and the transports of `𝐔(x, x + e_ν)` and `𝐔(x + e_ν, x + e_ν + e_μ)` at most double
norms. -/
lemma curv_D1 (a : ℂ) (U : Config N n) (μ ν : Fin 4) (x : Site n) {δ : ℝ}
    (hP : ‖((plaq U μ ν x : GLN) : Mat) - 1‖ ≤ δ) (hδ : δ ≤ 1 / 4)
    (h1 : ∀ Z : Mat, ‖Ad (U ν x) Z‖ ≤ 2 * ‖Z‖) (h2 : ∀ Z : Mat, ‖Ad (U μ (x + unit n ν)) Z‖ ≤ 2 * ‖Z‖)
    (f : Form0 N n) :
    ‖D1 a U (D0 a U f) μ ν x‖ ≤ (‖a‖ ^ 2)⁻¹ * (16 * δ * ‖f (x + unit n μ + unit n ν)‖) := by
  set Z := f (x + unit n μ + unit n ν)
  set T := Ad (U ν x * U μ (x + unit n ν)) Z
  have hT : ‖T‖ ≤ 4 * ‖Z‖ := by
    change ‖Ad (U ν x * U μ (x + unit n ν)) Z‖ ≤ _
    rw [Ad_mul]
    have := (h1 _).trans (mul_le_mul_of_nonneg_left (h2 Z) (by norm_num))
    linarith
  have hAd := VecCommutatorIII.Ad_near_one (plaq U μ ν x) (hP.trans (by linarith)) T
  rw [D1_D0, norm_smul, norm_inv, norm_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc ‖Ad (plaq U μ ν x) T - T‖ ≤ 4 * ‖((plaq U μ ν x : GLN) : Mat) - 1‖ * ‖T‖ := hAd
    _ ≤ 4 * δ * (4 * ‖Z‖) := by
        have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hP
        exact mul_le_mul (mul_le_mul_of_nonneg_left hP (by norm_num)) hT (norm_nonneg _) (by positivity)
    _ = 16 * δ * ‖Z‖ := by ring

/-- **The transposed curvature factor at the plaquette at `x − e_μ − e_ν`**: `‖κ_{μν}(λ)(x)‖ ≤
|a|^{-2}·16δ‖λ(x − e_μ − e_ν)‖` if that plaquette has `‖𝐔(∂p) − 1‖ ≤ δ ≤ 1/4` and the inverse transports of its links
`𝐔(z, z + e_ν)`, `𝐔(z + e_ν, z + e_ν + e_μ)`, `z = x − e_μ − e_ν`, at most double norms. -/
lemma curv_kappa (a : ℂ) (U : Config N n) (μ ν : Fin 4) (x : Site n) {δ : ℝ}
    (hP : ‖((plaq U μ ν (x - unit n μ - unit n ν) : GLN) : Mat) - 1‖ ≤ δ) (hδ : δ ≤ 1 / 4)
    (h1 : ∀ Z : Mat, ‖Ad (U ν (x - unit n μ - unit n ν))⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (h2 : ∀ Z : Mat, ‖Ad (U μ (x - unit n μ - unit n ν + unit n ν))⁻¹ Z‖ ≤ 2 * ‖Z‖) (f : Form0 N n) :
    ‖kappaT a U μ ν f x‖ ≤ (‖a‖ ^ 2)⁻¹ * (16 * δ * ‖f (x - unit n μ - unit n ν)‖) := by
  set z := x - unit n μ - unit n ν
  set Z := f z
  set T := Ad (plaq U μ ν z)⁻¹ Z - Z
  have hAd : ‖T‖ ≤ 4 * ‖((plaq U μ ν z : GLN) : Mat) - 1‖ * ‖Z‖ :=
    landau_Ad_inv_near_one (plaq U μ ν z) (hP.trans (by linarith)) Z
  have hW : ‖Ad (U ν z * U μ (z + unit n ν))⁻¹ T‖ ≤ 4 * ‖T‖ := by
    rw [_root_.mul_inv_rev, Ad_mul]
    have := (h2 _).trans (mul_le_mul_of_nonneg_left (h1 T) (by norm_num))
    linarith
  change ‖(a ^ 2)⁻¹ • Ad (U ν z * U μ (z + unit n ν))⁻¹ T‖ ≤ _
  rw [norm_smul, norm_inv, norm_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc ‖Ad (U ν z * U μ (z + unit n ν))⁻¹ T‖ ≤ 4 * ‖T‖ := hW
    _ ≤ 4 * (4 * δ * ‖Z‖) := by
        gcongr
        exact hAd.trans (by gcongr)
    _ = 16 * δ * ‖Z‖ := by ring

/-- **The Laplacian of a product with a real function**:
`D^*_μD_μ(hλ)(x) − h(x)D^*_μD_μλ(x) = −a⁻¹(h(x + e_μ) − h(x))D_μλ(x) − a⁻¹(h(x − e_μ) − h(x))D^*_μλ(x)
− a^{-2}(h(x + e_μ) + h(x − e_μ) − 2h(x))λ(x)`. -/
lemma lap_hmul_eq (a : ℂ) (U : Config N n) (h : Site n → ℝ) (g : Form0 N n) (x : Site n) (μ : Fin 4) :
    Dbw a U μ (Dfw a U μ (hmul h g)) x - ((h x : ℝ) : ℂ) • Dbw a U μ (Dfw a U μ g) x =
      -(a⁻¹ • (((h (x + unit n μ) - h x : ℝ) : ℂ) • Dfw a U μ g x)) -
        a⁻¹ • (((h (x - unit n μ) - h x : ℝ) : ℂ) • Dbw a U μ g x) -
        (a ^ 2)⁻¹ • (((h (x + unit n μ) + h (x - unit n μ) - 2 * h x : ℝ) : ℂ) • g x) := by
  have hv : U.val ⟨x, μ, false⟩ = (U μ (x - unit n μ))⁻¹ := by simp [Config.val]
  simp only [Dbw, Dfw, hmul]
  rw [hv]
  simp only [sub_add_cancel, Ad_smul, Ad_sub, Ad_inv_Ad]
  push_cast
  generalize Ad (U μ x) (g (x + unit n μ)) = P
  generalize Ad (U μ (x - unit n μ))⁻¹ (g (x - unit n μ)) = Q
  generalize g x = R
  generalize ((h (x + unit n μ) : ℝ) : ℂ) = hp
  generalize ((h (x - unit n μ) : ℝ) : ℂ) = hm
  generalize ((h x : ℝ) : ℂ) = h0
  module

/-- **The bound of the Laplacian of a product**: `‖Δ_𝐔(hλ)(x) − h(x)Δ_𝐔λ(x)‖ ≤ Σ_μ (|a|⁻¹|h(x + e_μ) − h(x)|‖D_μλ(x)‖
+ |a|⁻¹|h(x − e_μ) − h(x)|‖D^*_μλ(x)‖ + |a|^{-2}|h(x + e_μ) + h(x − e_μ) − 2h(x)|‖λ(x)‖)`. -/
lemma lap_hmul_le (a : ℂ) (U : Config N n) (h : Site n → ℝ) (g : Form0 N n) (x : Site n) :
    ‖Lap a U (hmul h g) x - ((h x : ℝ) : ℂ) • Lap a U g x‖ ≤
      ∑ μ : Fin 4, (‖a‖⁻¹ * |h (x + unit n μ) - h x| * ‖Dfw a U μ g x‖ +
        ‖a‖⁻¹ * |h (x - unit n μ) - h x| * ‖Dbw a U μ g x‖ +
        (‖a‖ ^ 2)⁻¹ * |h (x + unit n μ) + h (x - unit n μ) - 2 * h x| * ‖g x‖) := by
  have e : Lap a U (hmul h g) x - ((h x : ℝ) : ℂ) • Lap a U g x =
      ∑ μ : Fin 4, (Dbw a U μ (Dfw a U μ (hmul h g)) x - ((h x : ℝ) : ℂ) • Dbw a U μ (Dfw a U μ g) x) := by
    simp only [Lap, Finset.smul_sum, Finset.sum_sub_distrib]
  rw [e]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  rw [lap_hmul_eq]
  have hn : ∀ (c : ℂ) (r : ℝ) (v : Mat), ‖c • ((r : ℂ) • v)‖ = ‖c‖ * |r| * ‖v‖ := fun c r v => by
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  have h1 := hn a⁻¹ (h (x + unit n μ) - h x) (Dfw a U μ g x)
  have h2 := hn a⁻¹ (h (x - unit n μ) - h x) (Dbw a U μ g x)
  have h3 := hn (a ^ 2)⁻¹ (h (x + unit n μ) + h (x - unit n μ) - 2 * h x) (g x)
  rw [norm_inv] at h1 h2 h3
  rw [norm_pow] at h3
  have t1 := norm_sub_le (-(a⁻¹ • (((h (x + unit n μ) - h x : ℝ) : ℂ) • Dfw a U μ g x)) -
      a⁻¹ • (((h (x - unit n μ) - h x : ℝ) : ℂ) • Dbw a U μ g x))
    ((a ^ 2)⁻¹ • (((h (x + unit n μ) + h (x - unit n μ) - 2 * h x : ℝ) : ℂ) • g x))
  have t2 := norm_sub_le (-(a⁻¹ • (((h (x + unit n μ) - h x : ℝ) : ℂ) • Dfw a U μ g x)))
    (a⁻¹ • (((h (x - unit n μ) - h x : ℝ) : ℂ) • Dbw a U μ g x))
  rw [norm_neg] at t2
  linarith

end Curvature

end WalkFamilies
end CoreLean

end
