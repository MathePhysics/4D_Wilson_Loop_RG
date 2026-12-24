/-
`prop:sf-bounds`, the Hölder bounds (v): the product inequality `eq:sf-holder-product` on the fine lattice
(`a_j = Lʲ`), with the Hölder norms of `HolderNorm.lean` formed with the transports of the trivial gauge field:
for `ζ` supported in `Δ̃(y)` with `|ζ| ≤ Z_∞` and the modulus `Z_β` at the scale `j`, and `v` with `|v| ≤ S_v` and the
modulus `Υ_v` at the scale `j` on the cube of the radius `2a_j` about `y`,
`‖ζv‖^{(k)}_β ≤ (a_k/a_j)^β(Z_β + Z_∞)(2S_v + Υ_v)`.
-/
module

public import CoreLean.SFSecond
public import CoreLean.HolderNorm

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Transports Blocks

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

lemma hol_triv (γ : List (Bond n)) : (SmallPlaquettes.triv : Config N n).hol γ = 1 := by
  induction γ with
  | nil => simp [Config.hol]
  | cons b γ ih =>
    simp only [Config.hol, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, mul_one]
    unfold Config.val SmallPlaquettes.triv
    split_ifs <;> simp

/-- **`eq:sf-holder-product`.** -/
theorem holder_product {L : ℕ} (hL : 1 ≤ L) {j k : ℕ} (hjk : j ≤ k) {β : ℝ} (hβ0 : 0 ≤ β)
    (ζ : Site n → ℝ) (v : Site n → Mat) {y : Site n} {Zβ Zi Sv Υv : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hSv : 0 ≤ Sv) (hΥv : 0 ≤ Υv)
    (hζs : ∀ x, (L : ℝ) ^ j ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (L : ℝ) ^ j → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (L : ℝ) ^ j) ^ β)
    (hS : ∀ z, (dinf z y : ℝ) < 2 * (L : ℝ) ^ j → ‖v z‖ ≤ Sv)
    (hΥ : ∀ z z', (dinf z y : ℝ) < 2 * (L : ℝ) ^ j → (dinf z' y : ℝ) < 2 * (L : ℝ) ^ j →
      (d1 z z' : ℝ) < (L : ℝ) ^ j → ‖v z - v z'‖ ≤ Υv * ((d1 z z' : ℝ) / (L : ℝ) ^ j) ^ β) :
    holderNorm L k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • v x) ≤
      ((L : ℝ) ^ k / (L : ℝ) ^ j) ^ β * ((Zβ + Zi) * (2 * Sv + Υv)) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hLj : (0 : ℝ) < (L : ℝ) ^ j := by positivity
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := by positivity
  have hC : 0 ≤ ((L : ℝ) ^ k / (L : ℝ) ^ j) ^ β * ((Zβ + Zi) * (2 * Sv + Υv)) := by positivity
  rw [holderNorm_le_iff hC]
  intro _ x x' γ hne hd hγ
  rw [term_le_iff hne (by omega), hol_triv, Ad_one]
  have hd1 : (0 : ℝ) < d1 x x' := by exact_mod_cast d1_pos hne
  -- `(d/a_j)^β = (d/a_k)^β(a_k/a_j)^β`
  have hsplit : ((d1 x x' : ℝ) / (L : ℝ) ^ j) ^ β =
      ((d1 x x' : ℝ) / (L : ℝ) ^ k) ^ β * ((L : ℝ) ^ k / (L : ℝ) ^ j) ^ β := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; field_simp
  suffices h : ‖((ζ x' : ℝ) : ℂ) • v x' - ((ζ x : ℝ) : ℂ) • v x‖ ≤
      ((d1 x x' : ℝ) / (L : ℝ) ^ j) ^ β * ((Zβ + Zi) * (2 * Sv + Υv)) by
    rw [hsplit] at h; linarith
  have hr0 : 0 ≤ ((d1 x x' : ℝ) / (L : ℝ) ^ j) ^ β := by positivity
  by_cases hsupp : (L : ℝ) ^ j ≤ (dinf x y : ℝ) ∧ (L : ℝ) ^ j ≤ (dinf x' y : ℝ)
  · rw [hζs x hsupp.1, hζs x' hsupp.2]; simp; positivity
  have hnorm : ∀ (r : ℝ) (Z : Mat), ‖((r : ℝ) : ℂ) • Z‖ = |r| * ‖Z‖ := fun r Z => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  -- one end in `Δ̃(y)`
  have hnear : ∀ z, ζ z ≠ 0 → (dinf z y : ℝ) < (L : ℝ) ^ j := fun z hz => by
    by_contra h; exact hz (hζs z (not_lt.1 h))
  have hdist : (dinf x x' : ℝ) ≤ d1 x x' := by exact_mod_cast dinf_le_d1 x x'
  by_cases hclose : (d1 x x' : ℝ) < (L : ℝ) ^ j
  · -- both ends in the cube of the radius `2a_j`
    have hxy : (dinf x y : ℝ) < 2 * (L : ℝ) ^ j ∧ (dinf x' y : ℝ) < 2 * (L : ℝ) ^ j := by
      push Not at hsupp
      have t1 := dinf_triangle x x' y
      have t2 := dinf_triangle x' x y
      have t1' : (dinf x y : ℝ) ≤ dinf x x' + dinf x' y := by exact_mod_cast t1
      have t2' : (dinf x' y : ℝ) ≤ dinf x' x + dinf x y := by exact_mod_cast t2
      rw [dinf_comm x' x] at t2'
      by_cases hx : (L : ℝ) ^ j ≤ (dinf x y : ℝ)
      · have := hsupp hx; constructor <;> linarith
      · push Not at hx; constructor <;> linarith
    have e : ((ζ x' : ℝ) : ℂ) • v x' - ((ζ x : ℝ) : ℂ) • v x =
        ((ζ x' : ℝ) : ℂ) • (v x' - v x) + (((ζ x' - ζ x : ℝ)) : ℂ) • v x := by
      push_cast; module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [hnorm, hnorm]
    have h1 : |ζ x'| * ‖v x' - v x‖ ≤ Zi * (Υv * ((d1 x x' : ℝ) / (L : ℝ) ^ j) ^ β) := by
      refine mul_le_mul (hζb x') ?_ (norm_nonneg _) hZi
      have := hΥ x' x hxy.2 hxy.1 (by rw [d1_comm]; exact hclose)
      rwa [d1_comm] at this
    have h2 : |ζ x' - ζ x| * ‖v x‖ ≤ Zβ * ((d1 x x' : ℝ) / (L : ℝ) ^ j) ^ β * Sv := by
      refine mul_le_mul ?_ (hS x hxy.1) (norm_nonneg _) (by positivity)
      have := hζm x' x (by rw [d1_comm]; exact hclose.le)
      rwa [d1_comm] at this
    have : Zi * (Υv * ((d1 x x' : ℝ) / (L : ℝ) ^ j) ^ β) + Zβ * ((d1 x x' : ℝ) / (L : ℝ) ^ j) ^ β * Sv ≤
        ((d1 x x' : ℝ) / (L : ℝ) ^ j) ^ β * ((Zβ + Zi) * (2 * Sv + Υv)) := by
      nlinarith [mul_nonneg hr0 (mul_nonneg hZβ hSv), mul_nonneg hr0 (mul_nonneg hZi hSv),
        mul_nonneg hr0 (mul_nonneg hZβ hΥv), mul_nonneg hr0 (mul_nonneg hZi hΥv)]
    linarith
  · -- far ends: `(d/a_j)^β ≥ 1`
    push Not at hclose
    have hr1 : 1 ≤ ((d1 x x' : ℝ) / (L : ℝ) ^ j) ^ β :=
      Real.one_le_rpow (by rw [le_div_iff₀ hLj, one_mul]; exact hclose) hβ0
    have hterm : ∀ z, |ζ z| * ‖v z‖ ≤ Zi * Sv := fun z => by
      by_cases hz : ζ z = 0
      · rw [hz, abs_zero, zero_mul]; positivity
      · exact mul_le_mul (hζb z) (hS z (by linarith [hnear z hz])) (norm_nonneg _) hZi
    have h1 : ‖((ζ x' : ℝ) : ℂ) • v x' - ((ζ x : ℝ) : ℂ) • v x‖ ≤ 2 * (Zi * Sv) := by
      refine (norm_sub_le _ _).trans ?_
      rw [hnorm, hnorm]; linarith [hterm x, hterm x']
    have : 2 * (Zi * Sv) ≤ ((d1 x x' : ℝ) / (L : ℝ) ^ j) ^ β * ((Zβ + Zi) * (2 * Sv + Υv)) := by
      have h0 : 2 * (Zi * Sv) ≤ (Zβ + Zi) * (2 * Sv + Υv) := by
        nlinarith [mul_nonneg hZβ hSv, mul_nonneg hZi hΥv, mul_nonneg hZβ hΥv]
      nlinarith [mul_nonneg hZi hSv]
    linarith

end SFBounds
end CoreLean

end
