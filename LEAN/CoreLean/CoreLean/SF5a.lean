module

public import CoreLean.ShortestPaths
public import CoreLean.ProductExp
public import CoreLean.SupportContinuation
public import CoreLean.LatticePaths
public import CoreLean.BlockHolonomies

@[expose] public section

/-! # `lem:step-field`, SF5a: two path lemmas

For a gauge field `U` (unitary values) and a path `γ` from `x` whose bonds have their ends in `X`:
* (`path_cov_sum`) `‖Ad_{U(γ)}φ(γ₊) − φ(x)‖ ≤ |γ|c` when `‖Ad_{U(y,μ)}φ(y + e_μ) − φ(y)‖ ≤ c` at the bonds of `X`: the sum of
  the covariant differences along `γ` (the proof of `lem:step-field`(iii), "summing covariant differences along `γ`");
* (`path_transport_diff`) for `𝐔 = e^{iηA'}U` on the bonds of `X` with `η‖A'‖ ≤ 1/32` there and
  `‖Ad_{𝐔(γ')}Z‖ ≤ 2‖Z‖` for the paths `γ'` in `X` not longer than `γ`,
  `‖Ad_{𝐔(γ)}Y − Ad_{U(γ)}Y‖ ≤ |γ|·2·6η sup‖A'‖·‖Y‖` ("replacing the factors `Ad_{e^{ia₀A'(b')}}` of `𝐓` by `1` one bond at
  a time").
* `path_cov_sum`, `path_transport_diff`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace Transports

open LatticePaths

variable {N n : ℕ} [NeZero n]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

lemma norm_Ad_val_eq {U : Config N n} (hU : U.IsGaugeField) (b : Bond n) (Z : Mat) : ‖Ad (U.val b) Z‖ = ‖Z‖ :=
  SupportCont.opNorm_Ad_unitary (val_isU hU b) Z

/-- **The sum of the covariant differences along a path.** -/
lemma path_cov_sum {U : Config N n} (hU : U.IsGaugeField) (φ : Site n → Mat) {X : Set (Site n)} {c : ℝ}
    (hstep : ∀ μ y, y ∈ X → y + unit n μ ∈ X → ‖Ad (U μ y) (φ (y + unit n μ)) - φ y‖ ≤ c) :
    ∀ {x : Site n} {γ : List (Bond n)}, IsPath x γ → (∀ b ∈ γ, b.site ∈ X ∧ b.plus ∈ X) →
      ‖Ad (U.hol γ) (φ (pend x γ)) - φ x‖ ≤ γ.length * c := by
  intro x γ
  induction γ generalizing x with
  | nil => intro _ _; simp [Config.hol, pend, Ad]
  | cons b γ ih =>
    intro hP hX
    obtain ⟨hb, hP'⟩ := hP
    have hX' : ∀ b' ∈ γ, b'.site ∈ X ∧ b'.plus ∈ X := fun b' hb' => hX b' (List.mem_cons_of_mem _ hb')
    have hbX := hX b (by simp)
    have h1 := ih hP' hX'
    -- the step along `b`
    have hstepb : ‖Ad (U.val b) (φ b.plus) - φ b.site‖ ≤ c := by
      obtain ⟨y, μ, s⟩ := b
      cases s
      · -- a negative bond: `U(b) = U(y − e_μ, μ)⁻¹`, `b₊ = y − e_μ`
        have hplus : (⟨y, μ, false⟩ : Bond n).plus = y - unit n μ := by simp [Bond.plus]
        simp only [Config.val, Bool.false_eq_true, ↓reduceIte] at hbX ⊢
        rw [hplus] at hbX ⊢
        have hs := hstep μ (y - unit n μ) hbX.2 (by rw [sub_add_cancel]; exact hbX.1)
        rw [sub_add_cancel] at hs
        have e : Ad (U μ (y - unit n μ))⁻¹ (φ (y - unit n μ)) - φ y =
            -Ad (U μ (y - unit n μ))⁻¹ (Ad (U μ (y - unit n μ)) (φ y) - φ (y - unit n μ)) := by
          rw [Ad_sub, ← Ad_mul, inv_mul_cancel, Ad_one]; abel
        rw [e, norm_neg, SupportCont.opNorm_Ad_unitary (SupportCont.unitary_inv (hU μ _))]
        exact hs
      · have hplus : (⟨y, μ, true⟩ : Bond n).plus = y + unit n μ := by simp [Bond.plus]
        simp only [Config.val, ↓reduceIte] at hbX ⊢
        rw [hplus] at hbX ⊢
        exact hstep μ y hbX.1 hbX.2
    have e : Ad (U.hol (b :: γ)) (φ (pend x (b :: γ))) - φ x =
        Ad (U.val b) (Ad (U.hol γ) (φ (pend b.plus γ)) - φ b.plus) + (Ad (U.val b) (φ b.plus) - φ b.site) := by
      rw [LatticePaths.hol_cons, Ad_mul, Ad_sub, hb]
      simp only [pend]
      abel
    rw [e]
    calc _ ≤ ‖Ad (U.val b) (Ad (U.hol γ) (φ (pend b.plus γ)) - φ b.plus)‖ + ‖Ad (U.val b) (φ b.plus) - φ b.site‖ :=
          norm_add_le _ _
      _ ≤ γ.length * c + c := by rw [norm_Ad_val_eq hU]; exact add_le_add h1 hstepb
      _ = (b :: γ).length * c := by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

/-- **Replacing the moved transports by those of the gauge field along a path** (see the module documentation). -/
lemma path_transport_diff {U Ub : Config N n} (hU : U.IsGaugeField) (A' : Form1 N n) {X : Set (Site n)} {η c : ℝ}
    (hη : 0 ≤ η) (hc0 : 0 ≤ c) (hc : c ≤ 1 / 32)
    (hmove : ∀ μ y, y ∈ X → y + unit n μ ∈ X → Ub μ y = expU (Complex.I • ((η : ℂ) • A' μ y)) * U μ y)
    (hA : ∀ μ y, y ∈ X → y + unit n μ ∈ X → η * ‖A' μ y‖ ≤ c) :
    ∀ (γ : List (Bond n)) {x : Site n}, IsPath x γ → (∀ b ∈ γ, b.site ∈ X ∧ b.plus ∈ X) →
      (∀ γ' : List (Bond n), (∀ b ∈ γ', b.site ∈ X ∧ b.plus ∈ X) → γ'.length ≤ γ.length →
        ∀ Z : Mat, ‖Ad (Ub.hol γ') Z‖ ≤ 2 * ‖Z‖) →
      ∀ Y : Mat, ‖Ad (Ub.hol γ) Y - Ad (U.hol γ) Y‖ ≤ γ.length * (12 * c) * ‖Y‖ := by
  intro γ
  induction γ with
  | nil => intro _ _ _ _ Y; simp [Config.hol]
  | cons b γ ih =>
    intro x hP hX hT Y
    obtain ⟨hb, hP'⟩ := hP
    have hX' : ∀ b' ∈ γ, b'.site ∈ X ∧ b'.plus ∈ X := fun b' hb' => hX b' (List.mem_cons_of_mem _ hb')
    have hT' : ∀ γ' : List (Bond n), (∀ b ∈ γ', b.site ∈ X ∧ b.plus ∈ X) → γ'.length ≤ γ.length →
        ∀ Z : Mat, ‖Ad (Ub.hol γ') Z‖ ≤ 2 * ‖Z‖ :=
      fun γ' h1 h2 => hT γ' h1 (by simp only [List.length_cons]; omega)
    have h1 := ih hP' hX' hT' Y
    set W := Ad (Ub.hol γ) Y
    have hW : ‖W‖ ≤ 2 * ‖Y‖ := hT γ hX' (by simp) Y
    have hbX := hX b (by simp)
    -- the bond
    have hXA : ∀ μ y, y ∈ X → y + unit n μ ∈ X → ‖(η : ℂ) • A' μ y‖ ≤ c := fun μ y h1 h2 => by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη]; exact hA μ y h1 h2
    have hbond : ‖Ad (Ub.val b) W - Ad (U.val b) W‖ ≤ 6 * c * ‖W‖ := by
      obtain ⟨y, μ, sg⟩ := b
      cases sg
      · have hplus : (⟨y, μ, false⟩ : Bond n).plus = y - unit n μ := by simp [Bond.plus]
        simp only [Config.val, Bool.false_eq_true, ↓reduceIte] at hbX ⊢
        rw [hplus] at hbX
        have hy : y - unit n μ + unit n μ ∈ X := by rw [sub_add_cancel]; exact hbX.1
        have hXn := hXA μ _ hbX.2 hy
        rw [hmove μ _ hbX.2 hy, mul_inv_rev, BlockHolonomies.expU_inv', Ad_mul, ← Ad_sub,
          SupportCont.opNorm_Ad_unitary (SupportCont.unitary_inv (hU μ _)), ← smul_neg]
        have h := norm_Ad_exp_sub_le (X := -((η : ℂ) • A' μ (y - unit n μ))) (by rw [norm_neg]; linarith) W
        rw [norm_neg] at h
        exact h.trans (by gcongr)
      · have hplus : (⟨y, μ, true⟩ : Bond n).plus = y + unit n μ := by simp [Bond.plus]
        simp only [Config.val, ↓reduceIte] at hbX ⊢
        rw [hplus] at hbX
        have hXn := hXA μ _ hbX.1 hbX.2
        rw [hmove μ _ hbX.1 hbX.2, Ad_mul]
        have h := norm_Ad_exp_sub_le (X := (η : ℂ) • A' μ y) (by linarith) (Ad (U μ y) W)
        rw [SupportCont.opNorm_Ad_unitary (hU μ y)] at h
        exact h.trans (by gcongr)
    have e : Ad (Ub.hol (b :: γ)) Y - Ad (U.hol (b :: γ)) Y =
        (Ad (Ub.val b) W - Ad (U.val b) W) + Ad (U.val b) (W - Ad (U.hol γ) Y) := by
      rw [LatticePaths.hol_cons, LatticePaths.hol_cons, Ad_mul, Ad_mul, Ad_sub]; abel
    rw [e]
    calc _ ≤ ‖Ad (Ub.val b) W - Ad (U.val b) W‖ + ‖Ad (U.val b) (W - Ad (U.hol γ) Y)‖ := norm_add_le _ _
      _ ≤ 6 * c * (2 * ‖Y‖) + γ.length * (12 * c) * ‖Y‖ := by
          rw [norm_Ad_val_eq hU]
          exact add_le_add (hbond.trans (mul_le_mul_of_nonneg_left hW (by positivity))) h1
      _ = (b :: γ).length * (12 * c) * ‖Y‖ := by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

end Transports
end CoreLean
