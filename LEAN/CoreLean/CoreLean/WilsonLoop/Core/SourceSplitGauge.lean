module

public import CoreLean.WilsonLoop.Core.TwoRunWalkSetting
public import CoreLean.WilsonLoop.Core.TorusDoubleMean
import CoreLean.CubicNorms
import CoreLean.ProductExp
import CoreLean.WilsonLoop.Core.AverageOrderMoved
import CoreLean.WilsonLoop.Core.LinfDist
import CoreLean.WilsonLoop.GaugeGroup.AdUnitary
import CoreLean.WilsonLoop.Lattice.ConfigHol

/-!
# The double mean of a Hölder function in the gauge of a cube

Near a cube a gauge field is near the identity in a suitable gauge.  There a component of a source
of run B is a Hölder function, and this file bounds its difference from its double mean of radius
`ρ ≈ θ^s a_n`, `θ = a₀/a_n`, and the covariant differences of the mean.

## Main definitions

* `IsSplitRadius`: the properties of the radius of the means in lattice units.
* `IsNearOne`: a unitary configuration near the identity on a set, with its first differences.
* `IsHolderOn`: the values and the Hölder bound of a function on a set.

## Main statements

* `exists_isSplitRadius`: the radius exists.
* `exists_gauge_isNearOne`: the gauge of a cube.
* `IsNearOne.norm_Ad_hol_sub_le`: the transport along a shortest path.
* `IsHolderOn.norm_sub_mean_le`, `IsHolderOn.norm_Ad_doubleMean_sub_le`,
  `IsHolderOn.norm_Ad_Ad_doubleMean_sub_le`: Supplement `eq:split-bounds` in the gauge.

## Implementation notes

* Lengths are in units of the fine spacing `a₋₁` of run B, with `Λ = a_n/a₋₁`.
* The change of a covariant difference over one bond also reads the first differences of the bond
  variables (`IsNearOne.diff`).

## References

Supplement `lem:two-run-one-cube`(ii), `eq:split-scale`, `eq:split-means`, `eq:split-bounds`; Core
`def:walk-cubes`(iv), `lem:cube-small-field`(i).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal WalkFamilies Transports LatticePaths

/-! ### The radius of the means -/

/-- **The radius `k` of the means** in lattice units (Supplement `eq:split-scale`): `k = ρ/a₋₁` and
`Λ = a_n/a₋₁`, with the powers of `θ = a₀/a_n` which the bounds of the two parts need. -/
structure IsSplitRadius (β θ Λ : ℝ) (k : ℕ) : Prop where
  /-- `ρ ≤ 2 a_n`. -/
  le : (k : ℝ) ≤ 2 * Λ
  /-- The gain of the Hölder quotients below the scale. -/
  holder : (k / Λ) ^ (upperExp β - β) ≤ 2 * θ ^ oneCubeExp β
  /-- The gain of the values below the scale. -/
  value : (k / Λ) ^ upperExp β ≤ 2 * θ ^ oneCubeExp β
  /-- The first differences above the scale. -/
  first : 2 / (2 * k + 1) * ((2 * k + 1) / Λ) ^ upperExp β ≤ 3 * (Λ⁻¹ * θ ^ (-oneCubeExp β))
  /-- The second differences above the scale. -/
  second : (2 / (2 * k + 1)) ^ 2 * ((2 * k + 2) / Λ) ^ upperExp β ≤ 4 * (Λ⁻¹ * θ ^ (2 / 3 : ℝ))

section Exponents

variable {β θ Λ : ℝ}

theorem oneCubeExp_nonneg (hβ : 0 < β) (hβ' : β < 1) : 0 ≤ oneCubeExp β := by
  have h : 0 ≤ upperExp β - β := by unfold upperExp; linarith
  have h' : 0 < upperExp β := by unfold upperExp; linarith
  unfold oneCubeExp
  positivity

/-- **The radius of the means exists** (Supplement `eq:split-scale`): `k = ⌈θ^s Λ⌉`. -/
theorem exists_isSplitRadius (hβ : 0 < β) (hβ' : β < 1) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hΛ : 1 ≤ θ * Λ) : ∃ k : ℕ, IsSplitRadius β θ Λ k := by
  obtain ⟨hs, hsβ, hs1, hη, hsη, -⟩ := Real.split_scale_exponents (β₀ := upperExp β)
    (s := upperExp β / (2 * (1 + upperExp β))) (γ := oneCubeExp β) hβ.le hβ'.le rfl rfl rfl
  have hb : 0 < upperExp β := by unfold upperExp; linarith
  have hb1 : upperExp β ≤ 1 := by unfold upperExp; linarith
  have hbβ : 0 ≤ upperExp β - β := by unfold upperExp; linarith
  set b := upperExp β
  set η := oneCubeExp β
  set s := b / (2 * (1 + b))
  have hs0 : 0 ≤ s := by positivity
  have hη0 : 0 ≤ η := oneCubeExp_nonneg hβ hβ'
  have hΛ0 : 0 < Λ := pos_of_mul_pos_right (by linarith) hθ.le
  have hΛθ : Λ⁻¹ ≤ θ := (inv_le_iff_one_le_mul₀ hΛ0).2 hΛ
  have hθs : θ ≤ θ ^ s := (Real.rpow_one θ).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge hθ hθ' (by linarith))
  have hx1 : 1 ≤ θ ^ s * Λ := hΛ.trans (by gcongr)
  set k := ⌈θ ^ s * Λ⌉₊ with hk
  have hk1 : (1 : ℝ) ≤ k := hx1.trans (Nat.le_ceil _)
  have hlo : θ ^ s ≤ k / Λ := (le_div_iff₀ hΛ0).2 (Nat.le_ceil _)
  have hup : (k : ℝ) / Λ ≤ 2 * θ ^ s := (div_le_iff₀ hΛ0).2 (by
    have := Nat.ceil_lt_add_one (a := θ ^ s * Λ) (by positivity)
    linarith)
  have hθs1 : θ ^ s ≤ 1 := Real.rpow_le_one hθ.le hθ' hs0
  have hkΛ : 0 < (k : ℝ) / Λ := by positivity
  -- a power of `k / Λ` with an exponent in `[0, 1]`, from above
  have hpow {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) : (k / Λ) ^ t ≤ 2 * θ ^ (s * t) := by
    refine (Real.rpow_le_rpow hkΛ.le hup ht).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hθ.le]
    gcongr
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two ht1).trans_eq (Real.rpow_one 2)
  -- a power with a nonpositive exponent
  have hneg {t : ℝ} (ht : t ≤ 0) : (k / Λ) ^ t ≤ θ ^ (s * t) := by
    rw [Real.rpow_mul hθ.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hlo ht
  have hface : 2 / (2 * (k : ℝ) + 1) ≤ (k : ℝ)⁻¹ := by
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  have hscale {c : ℝ} (hc : 1 ≤ c) {x : ℝ} (hx : 0 ≤ x) (hxk : x ≤ c * k) :
      (x / Λ) ^ b ≤ c * (k / Λ) ^ b := by
    refine (Real.rpow_le_rpow (by positivity) (y := c * (k / Λ)) ?_ hb.le).trans ?_
    · rw [← mul_div_assoc]; gcongr
    · rw [Real.mul_rpow (by linarith) hkΛ.le]
      gcongr
      exact (Real.rpow_le_rpow_of_exponent_le hc hb1).trans_eq (Real.rpow_one c)
  have hinv : (k : ℝ)⁻¹ = Λ⁻¹ * (k / Λ) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]; field_simp
  refine ⟨k, ?_, ?_, ?_, ?_, ?_⟩
  · have := (div_le_iff₀ hΛ0).1 hup
    nlinarith
  · change (k / Λ) ^ (b - β) ≤ 2 * θ ^ η
    rw [← hsβ]
    exact hpow hbβ (by linarith)
  · refine (hpow hb.le hb1).trans ?_
    gcongr 2 * ?_
    refine Real.rpow_le_rpow_of_exponent_ge hθ hθ' ?_
    change η ≤ s * b
    rw [← hsβ]
    exact mul_le_mul_of_nonneg_left (by linarith) hs0
  · calc 2 / (2 * (k : ℝ) + 1) * ((2 * k + 1) / Λ) ^ b
        ≤ (k : ℝ)⁻¹ * (3 * (k / Λ) ^ b) := by
          gcongr
          exact hscale (by norm_num) (by positivity) (by linarith)
      _ = 3 * (Λ⁻¹ * (k / Λ) ^ (-1 + b)) := by
          rw [hinv, Real.rpow_add hkΛ]; ring
      _ ≤ _ := by
          gcongr
          refine (hneg (by linarith)).trans_eq (congrArg (θ ^ ·) ?_)
          change s * (-1 + b) = -η
          rw [← hs1]; ring
  · calc (2 / (2 * (k : ℝ) + 1)) ^ 2 * ((2 * k + 2) / Λ) ^ b
        ≤ (k : ℝ)⁻¹ ^ 2 * (4 * (k / Λ) ^ b) := by
          gcongr
          exact hscale (by norm_num) (by positivity) (by linarith)
      _ = 4 * (Λ⁻¹ * (Λ⁻¹ * (k / Λ) ^ (-1 + (-1 + b)))) := by
          rw [hinv, Real.rpow_add hkΛ, Real.rpow_add hkΛ]; ring
      _ ≤ 4 * (Λ⁻¹ * (θ * θ ^ (s * (-1 + (-1 + b))))) := by
          gcongr
          exact hneg (by linarith)
      _ ≤ _ := by
          gcongr
          nth_rw 1 [← Real.rpow_one θ]
          rw [← Real.rpow_add hθ]
          refine Real.rpow_le_rpow_of_exponent_ge hθ hθ' ?_
          nlinarith

/-- The remaining powers of the smooth part: `Λ⁻¹ θ^{-η} ≤ θ^{2/3}`. -/
theorem inv_mul_rpow_neg_oneCubeExp_le (hβ : 0 < β) (hβ' : β < 1) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hΛ : 1 ≤ θ * Λ) : Λ⁻¹ * θ ^ (-oneCubeExp β) ≤ θ ^ (2 / 3 : ℝ) := by
  obtain ⟨-, -, -, hη, -, -⟩ := Real.split_scale_exponents (β₀ := upperExp β)
    (s := upperExp β / (2 * (1 + upperExp β))) (γ := oneCubeExp β) hβ.le hβ'.le rfl rfl rfl
  have hΛ0 : 0 < Λ := pos_of_mul_pos_right (by linarith) hθ.le
  have hΛθ : Λ⁻¹ ≤ θ := (inv_le_iff_one_le_mul₀ hΛ0).2 hΛ
  calc Λ⁻¹ * θ ^ (-oneCubeExp β) ≤ θ * θ ^ (-oneCubeExp β) := by gcongr
    _ = θ ^ (1 + -oneCubeExp β) := by rw [Real.rpow_add hθ, Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hθ hθ' (by linarith)

end Exponents

/-! ### The gauge of the cube -/

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **A unitary configuration near the identity on the bonds of `Q`**, with its first differences
(Supplement `lem:two-run-one-cube`(ii): the gauge of the cube, `δ = a₋₁/a_n`). -/
structure IsNearOne {n : ℕ} (V : Config N n) (Q : Set (Site n)) (δ : ℝ) : Prop where
  /-- The values are unitary. -/
  isU : V.IsGaugeField
  /-- The values on the bonds of `Q`. -/
  near : ∀ μ x, x ∈ Q → x + unit n μ ∈ Q → ‖(V μ x : Mat) - 1‖ ≤ δ
  /-- The first differences on the plaquettes of `Q`. -/
  diff : ∀ μ ν x, PlaqIn Q μ ν x → ‖(V ν (x + unit n μ) : Mat) - V ν x‖ ≤ δ ^ 2

/-- **The gauge of a cube** (Core `def:walk-cubes`(iv), `lem:cube-small-field`(i)): a gauge field
which is small on `Q` at the scale `j` is near the identity there in a suitable gauge. -/
theorem exists_gauge_isNearOne [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {j : ℕ}
    {Q : Set (Site (SequenceAverages.N0 S))} {U : Config N (SequenceAverages.N0 S)} {α α₁ : ℝ}
    (hα : 0 ≤ α) (hα₁ : 0 ≤ α₁) (hsum : α + α₁ ≤ 1 / 320) (hU : LatticeKappa.IsGField G U)
    (hS : SmallOn G S j Q U α α₁) :
    ∃ u : Site (SequenceAverages.N0 S) → GLN, (∀ x, u x ∈ G.carrier) ∧
      IsNearOne (U.gauge u) Q ((S.L : ℝ) ^ j)⁻¹ := by
  obtain ⟨B, w, hw, -, hUB, hB, hdB⟩ := small_field_B G hG hα hα₁ (by linarith) hS
  have hΛ : 1 ≤ (S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hΛ0 : 0 < (S.L : ℝ) ^ j := by positivity
  have hval (μ x) (hx : x ∈ Q) (hx' : x + unit _ μ ∈ Q) :
      U.gauge (fun z ↦ (w z)⁻¹) μ x = expU (Complex.I • B μ x) := by
    have h := hUB μ x hx hx'
    simp only [Config.gauge, SFBox.cfgX] at h ⊢
    rw [h]
    group
  have hBΛ (μ x) (hx : x ∈ Q) (hx' : x + unit _ μ ∈ Q) :
      ‖B μ x‖ ≤ 1 / 32 * ((S.L : ℝ) ^ j)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀' hΛ0]
    exact (hB μ x hx hx').trans (by linarith)
  have hB1 (μ x) (hx : x ∈ Q) (hx' : x + unit _ μ ∈ Q) : ‖B μ x‖ ≤ 1 / 32 :=
    (hBΛ μ x hx hx').trans (mul_le_of_le_one_right (by norm_num) (inv_le_one_of_one_le₀ hΛ))
  refine ⟨fun z ↦ (w z)⁻¹, fun z ↦ G.carrier.inv_mem (hw z), fun μ x ↦ ?_, fun μ x hx hx' ↦ ?_,
    fun μ ν x hx ↦ ?_⟩
  · refine G.unitary _ (mul_mem (mul_mem (inv_mem (hw x)) (hU μ x)) (inv_mem (inv_mem (hw _))))
  · rw [hval μ x hx hx']
    refine (norm_expU_I_smul_sub_one_le_two_mul ((hB1 μ x hx hx').trans (by norm_num))).trans ?_
    have := hBΛ μ x hx hx'
    have : 0 ≤ ((S.L : ℝ) ^ j)⁻¹ := by positivity
    linarith
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hx
    rw [hval ν _ h₂ h₄, hval ν x h₁ h₃, expU_val, expU_val]
    have hI (Z : Mat) : ‖Complex.I • Z‖ = ‖Z‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    refine (norm_exp_sub_exp_le opNorm_one_le ((hI _).trans_le (hB1 ν _ h₂ h₄))
      ((hI _).trans_le (hB1 ν x h₁ h₃))).trans ?_
    rw [← smul_sub, hI, inv_pow, ← one_div, le_div_iff₀' (by positivity)]
    have hd := hdB μ ν x h₁ h₃ h₂ h₄
    have he : Real.exp (1 / 32) ≤ 3 :=
      (Real.exp_le_exp.2 (by norm_num)).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
    calc ((S.L : ℝ) ^ j) ^ 2 * (Real.exp (1 / 32) * ‖B ν (x + unit _ μ) - B ν x‖)
        = Real.exp (1 / 32) * (((S.L : ℝ) ^ j) ^ 2 * ‖B ν (x + unit _ μ) - B ν x‖) := by ring
      _ ≤ 3 * (18 * (α + α₁)) := by gcongr
      _ ≤ 1 := by linarith

namespace IsNearOne

variable {n : ℕ} {V : Config N n} {Q : Set (Site n)} {δ : ℝ}

/-- A configuration near the identity on `Q` is so on every subset. -/
theorem mono {Q' : Set (Site n)}
    (hV : IsNearOne V Q δ) (h : Q' ⊆ Q) : IsNearOne V Q' δ :=
  ⟨hV.isU, fun μ x hx hx' ↦ hV.near μ x (h hx) (h hx'), fun μ ν x hx ↦ hV.diff μ ν x (hx.mono h)⟩

/-- The adjoint action of a bond of `Q` is near the identity. -/
theorem norm_Ad_sub_le (hV : IsNearOne V Q δ) {μ : Fin 4} {x : Site n} (hx : x ∈ Q)
    (hx' : x + unit n μ ∈ Q) (Z : Mat) : ‖Ad (V μ x) Z - Z‖ ≤ 2 * δ * ‖Z‖ := by
  have h := norm_Ad_sub_Ad_le (hV.isU μ x) IsU.one Z
  rw [Ad_one, Units.val_one] at h
  refine h.trans ?_
  gcongr
  exact hV.near μ x hx hx'

/-- The adjoint actions of two opposite bonds of a plaquette of `Q`. -/
theorem norm_Ad_sub_Ad_le (hV : IsNearOne V Q δ) {μ ν : Fin 4} {x : Site n} (hx : PlaqIn Q μ ν x)
    (Z : Mat) : ‖Ad (V ν (x + unit n μ)) Z - Ad (V ν x) Z‖ ≤ 2 * δ ^ 2 * ‖Z‖ := by
  refine (CoreLean.norm_Ad_sub_Ad_le (hV.isU _ _) (hV.isU _ _) Z).trans ?_
  gcongr
  exact hV.diff μ ν x hx

/-- **The transport along a shortest path** of length `r` differs from the identity by at most
`2 r δ` (Supplement `lem:two-run-one-cube`(ii)). -/
theorem norm_Ad_hol_sub_le [NeZero n] [NeZero N] (hV : IsNearOne V Q δ) {x x' : Site n}
    {γ : List (Bond n)} (hγ : IsShortest x x' γ)
    (hQ : ∀ z, Blocks.dinf z x ≤ Blocks.d1 x x' → z ∈ Q) (Z : Mat) :
    ‖Ad (V.hol γ) Z - Z‖ ≤ 2 * (Blocks.d1 x x' * δ) * ‖Z‖ := by
  have hmem (z : Site n) (hz : Blocks.d1 x z ≤ Blocks.d1 x x') : z ∈ Q := hQ z (by
    rw [Blocks.dinf_comm]
    exact (Blocks.dinf_le_d1 x z).trans hz)
  have hb (b : Bond n) (hb : b ∈ γ) : b.site ∈ Q ∧ b.plus ∈ Q := by
    obtain ⟨h₁, h₂⟩ := between_of_shortest hγ b hb
    exact ⟨hmem _ (by omega), hmem _ (by omega)⟩
  have hval (b : Bond n) (h : b ∈ γ) : ‖((V.val b : GLN) : Mat) - 1‖ ≤ δ := by
    refine Config.norm_val_sub_one_le (S := (· ∈ Q)) (fun σ w hw hw' ↦ ⟨hV.near σ w hw hw', ?_⟩)
      (hb b h)
    have e : (((V σ w)⁻¹ : GLN) : Mat) - 1 = (((V σ w)⁻¹ : GLN) : Mat) * (1 - (V σ w : Mat)) := by
      rw [mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [e, CStarRing.norm_mem_unitary_mul _ (IsU.inv (hV.isU σ w)), norm_sub_rev]
    exact hV.near σ w hw hw'
  have h1 (b : Bond n) : Config.val (N := N) (fun _ _ ↦ 1) b = 1 := by
    simp [Config.val]
  have hone : Config.hol (N := N) (fun _ _ ↦ 1) γ = 1 := by
    refine List.prod_eq_one fun W hW ↦ ?_
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hW
    exact h1 b
  have hhol := Config.norm_hol_sub_hol_le (U := fun _ _ ↦ 1) (U' := V) (t := δ) (γ := γ)
    (fun b _ ↦ by rw [h1]; exact IsU.one.norm_le_one) (fun b _ ↦ (val_isU hV.isU b).norm_le_one)
    fun b h ↦ by rw [h1]; exact hval b h
  rw [hone, hγ.2.2] at hhol
  have h := CoreLean.norm_Ad_sub_Ad_le (hol_isU hV.isU γ) IsU.one Z
  rw [Ad_one] at h
  refine h.trans ?_
  gcongr

end IsNearOne

/-! ### One component in the gauge of the cube -/

/-- **A function with the values and the Hölder bound of a source component on `Q`** (Supplement
`lem:two-run-one-cube`(ii), the bounds of the parts), in lattice units: `‖X‖ ≤ A`, and
`‖X(z) - X(z')‖ ≤ 12 A (|z - z'|_∞/Λ)^b`. -/
structure IsHolderOn {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (X : Site n → E) (Q : Set (Site n)) (Λ A b : ℝ) : Prop where
  /-- The values. -/
  value : ∀ z ∈ Q, ‖X z‖ ≤ A
  /-- The Hölder bound. -/
  holder : ∀ z ∈ Q, ∀ z' ∈ Q, ‖X z - X z'‖ ≤ 12 * A * (Blocks.dinf z z' / Λ) ^ b

namespace IsHolderOn

variable {n k : ℕ} [NeZero n] {Q : Set (Site n)} {Λ A β θ : ℝ} {x : Site n}

section Values

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {X : Site n → E}

omit [NeZero n] [NormedSpace ℝ E] in
private theorem nonneg {r : ℕ} (hX : IsHolderOn X Q Λ A (upperExp β))
    (hx : ∀ z, Blocks.dinf z x ≤ r → z ∈ Q) : 0 ≤ A :=
  (norm_nonneg _).trans (hX.value x (hx x (by rw [Blocks.dinf_self]; exact Nat.zero_le _)))

omit [NeZero n] [NormedSpace ℝ E] in
/-- The oscillation within the distance `r`. -/
theorem osc_le (hX : IsHolderOn X Q Λ A (upperExp β)) (hβ : 0 < β) (hΛ : 0 < Λ) {r : ℕ}
    (hx : ∀ z, Blocks.dinf z x ≤ r → z ∈ Q) {z : Site n} (hz : Blocks.dinf z x ≤ r) :
    ‖X z - X x‖ ≤ 12 * A * (r / Λ) ^ upperExp β := by
  have hxQ : x ∈ Q := hx x (by rw [Blocks.dinf_self]; exact Nat.zero_le _)
  have hA : 0 ≤ A := (norm_nonneg _).trans (hX.value x hxQ)
  refine (hX.holder z (hx z hz) x hxQ).trans ?_
  have hz' : (Blocks.dinf z x : ℝ) ≤ r := by exact_mod_cast hz
  have hb : 0 ≤ upperExp β := by unfold upperExp; linarith
  gcongr

/-- **The values below the scale** (Supplement `eq:split-bounds`). -/
theorem norm_sub_mean_le (hX : IsHolderOn X Q Λ A (upperExp β)) (hβ : 0 < β) (hβ' : β < 1)
    (hΛ : 0 < Λ) (hk : IsSplitRadius β θ Λ k) (hx : ∀ z, Blocks.dinf z x ≤ 2 * k → z ∈ Q) :
    ‖X x - doubleMean k X x‖ ≤ 48 * (A * θ ^ oneCubeExp β) := by
  have hA : 0 ≤ A := hX.nonneg (x := x) hx
  have hb : 0 ≤ upperExp β := by unfold upperExp; linarith
  have h2 : (2 : ℝ) ^ upperExp β ≤ 2 := (Real.rpow_le_rpow_of_exponent_le one_le_two
    (by unfold upperExp; linarith)).trans_eq (Real.rpow_one 2)
  have h (z : Site n) (hz : Blocks.dinf z x ≤ 2 * k) := hX.osc_le hβ hΛ hx hz
  refine (norm_sub_doubleMean_le h).trans ?_
  calc 12 * A * (((2 * k : ℕ) : ℝ) / Λ) ^ upperExp β
      = 12 * A * (2 ^ upperExp β * (k / Λ) ^ upperExp β) := by
        rw [← Real.mul_rpow (by norm_num) (by positivity)]
        push_cast
        rw [mul_div_assoc]
    _ ≤ 12 * A * (2 * (2 * θ ^ oneCubeExp β)) := by gcongr; exact hk.value
    _ = _ := by ring

/-- **The first differences above the scale** (Supplement `eq:split-bounds`). -/
theorem norm_mean_add_unit_sub_le (hX : IsHolderOn X Q Λ A (upperExp β)) (hβ : 0 < β)
    (hΛ : 0 < Λ) (hk : IsSplitRadius β θ Λ k) (μ : Fin 4)
    (hx : ∀ z, Blocks.dinf z x ≤ 2 * k + 1 → z ∈ Q) :
    ‖doubleMean k X (x + unit n μ) - doubleMean k X x‖ ≤
      36 * (A * (Λ⁻¹ * θ ^ (-oneCubeExp β))) := by
  have hA : 0 ≤ A := hX.nonneg (x := x) hx
  have h (z : Site n) (hz : Blocks.dinf z x ≤ 2 * k + 1) := hX.osc_le hβ hΛ hx hz
  refine (norm_doubleMean_add_unit_sub_le μ h).trans ?_
  have := mul_le_mul_of_nonneg_left hk.first hA
  push_cast
  linarith

/-- **The second differences above the scale** (Supplement `eq:split-bounds`). -/
theorem norm_mean_second_diff_le (hX : IsHolderOn X Q Λ A (upperExp β)) (hβ : 0 < β)
    (hΛ : 0 < Λ) (hk : IsSplitRadius β θ Λ k) (μ ν : Fin 4)
    (hx : ∀ z, Blocks.dinf z x ≤ 2 * k + 2 → z ∈ Q) :
    ‖(doubleMean k X (x + unit n ν + unit n μ) - doubleMean k X (x + unit n ν)) -
      (doubleMean k X (x + unit n μ) - doubleMean k X x)‖ ≤
      48 * (A * (Λ⁻¹ * θ ^ (2 / 3 : ℝ))) := by
  have hA : 0 ≤ A := hX.nonneg (x := x) hx
  have h (z : Site n) (hz : Blocks.dinf z x ≤ 2 * k + 2) := hX.osc_le hβ hΛ hx hz
  refine (norm_doubleMean_second_diff_le μ ν h).trans ?_
  have := mul_le_mul_of_nonneg_left hk.second hA
  push_cast
  linarith

end Values

variable {V : Config N n} {X : Site n → Matrix (Fin N) (Fin N) ℂ}

/-- A ball about a neighbour lies in the ball with the radius increased by one. -/
private theorem ball_add_unit {r : ℕ} (hx : ∀ z, Blocks.dinf z x ≤ r + 1 → z ∈ Q) (μ : Fin 4) :
    ∀ z, Blocks.dinf z (x + unit n μ) ≤ r → z ∈ Q := fun z hz ↦ hx z
  ((Blocks.dinf_triangle _ _ _).trans (add_le_add hz (dinf_add_unit x μ)))

/-- **The covariant first differences above the scale** in the gauge of the cube (Supplement
`lem:two-run-one-cube`(ii)): the transport along one bond costs `2 Λ⁻¹ A`. -/
theorem norm_Ad_doubleMean_sub_le (hX : IsHolderOn X Q Λ A (upperExp β)) (hβ : 0 < β)
    (hβ' : β < 1) (hΛ : 0 < Λ) (hθ : 0 < θ) (hθ' : θ ≤ 1) (hk : IsSplitRadius β θ Λ k)
    (hV : IsNearOne V Q Λ⁻¹) (μ : Fin 4) (hx : ∀ z, Blocks.dinf z x ≤ 2 * k + 1 → z ∈ Q) :
    ‖Ad (V μ x) (doubleMean k X (x + unit n μ)) - doubleMean k X x‖ ≤
      38 * (A * (Λ⁻¹ * θ ^ (-oneCubeExp β))) := by
  have hxQ : x ∈ Q := hx x (by rw [Blocks.dinf_self]; exact Nat.zero_le _)
  have hA : 0 ≤ A := (norm_nonneg _).trans (hX.value x hxQ)
  have hD : ‖doubleMean k X (x + unit n μ)‖ ≤ A :=
    norm_doubleMean_le fun z hz ↦ hX.value z (ball_add_unit hx μ z hz)
  have h1 := hV.norm_Ad_sub_le hxQ
    (hx _ ((dinf_add_unit x μ).trans (by omega))) (doubleMean k X (x + unit n μ))
  have h2 := hX.norm_mean_add_unit_sub_le hβ hΛ hk μ hx
  have hθ1 : 1 ≤ θ ^ (-oneCubeExp β) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hθ hθ' (by linarith [oneCubeExp_nonneg hβ hβ'])
  have h3 : Λ⁻¹ * ‖doubleMean k X (x + unit n μ)‖ ≤ A * (Λ⁻¹ * θ ^ (-oneCubeExp β)) := by
    rw [mul_left_comm]
    gcongr
    exact hD.trans (le_mul_of_one_le_right hA hθ1)
  rw [← sub_add_sub_cancel _ (doubleMean k X (x + unit n μ))]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- **The change of a covariant first difference over one bond** in the gauge of the cube
(Supplement `lem:two-run-one-cube`(ii), the bound of `∂w` in the step on the mismatch). -/
theorem norm_Ad_Ad_doubleMean_sub_le (hX : IsHolderOn X Q Λ A (upperExp β)) (hβ : 0 < β)
    (hβ' : β < 1) (hθ : 0 < θ) (hθ' : θ ≤ 1) (hΛ : 1 ≤ θ * Λ) (hk : IsSplitRadius β θ Λ k)
    (hV : IsNearOne V Q Λ⁻¹) (κ l : Fin 4) (hx : ∀ z, Blocks.dinf z x ≤ 2 * k + 2 → z ∈ Q) :
    ‖Ad (V l x) (Ad (V κ (x + unit n l)) (doubleMean k X (x + unit n l + unit n κ)) -
        doubleMean k X (x + unit n l)) -
      (Ad (V κ x) (doubleMean k X (x + unit n κ)) - doubleMean k X x)‖ ≤
      200 * (A * (Λ⁻¹ * θ ^ (2 / 3 : ℝ))) := by
  have hΛ0 : 0 < Λ := pos_of_mul_pos_right (by linarith) hθ.le
  have hΛθ : Λ⁻¹ ≤ θ := (inv_le_iff_one_le_mul₀ hΛ0).2 hΛ
  have hx1 (μ : Fin 4) := ball_add_unit (r := 2 * k + 1) hx μ
  have hxQ : x ∈ Q := hx x (by rw [Blocks.dinf_self]; omega)
  have hxμ (μ : Fin 4) : x + unit n μ ∈ Q := hx1 μ _ (by rw [Blocks.dinf_self]; omega)
  have hxμν (μ ν : Fin 4) : x + unit n μ + unit n ν ∈ Q :=
    hx1 μ _ ((dinf_add_unit _ ν).trans (by omega))
  have hA : 0 ≤ A := (norm_nonneg _).trans (hX.value x hxQ)
  set D := doubleMean k X
  set T := A * (Λ⁻¹ * θ ^ (2 / 3 : ℝ)) with hT
  set E := A * (Λ⁻¹ * θ ^ (-oneCubeExp β)) with hE
  have hθ1 : θ ≤ θ ^ (2 / 3 : ℝ) := (Real.rpow_one θ).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge hθ hθ' (by norm_num))
  -- the two small remainders
  have hET : Λ⁻¹ * E ≤ T := by
    have := inv_mul_rpow_neg_oneCubeExp_le hβ hβ' hθ hθ' hΛ
    calc Λ⁻¹ * E = A * (Λ⁻¹ * (Λ⁻¹ * θ ^ (-oneCubeExp β))) := by rw [hE]; ring
      _ ≤ T := by rw [hT]; gcongr
  have hAT : Λ⁻¹ ^ 2 * A ≤ T := by
    calc Λ⁻¹ ^ 2 * A = A * (Λ⁻¹ * Λ⁻¹) := by ring
      _ ≤ T := by rw [hT]; gcongr; exact hΛθ.trans hθ1
  have h1 := hX.norm_mean_second_diff_le hβ hΛ0 hk κ l hx
  have h2 : ‖Ad (V l x) (Ad (V κ (x + unit n l)) (D (x + unit n l + unit n κ)) -
        D (x + unit n l)) - (Ad (V κ (x + unit n l)) (D (x + unit n l + unit n κ)) -
        D (x + unit n l))‖ ≤ 76 * T := by
    refine (hV.norm_Ad_sub_le hxQ (hxμ l) _).trans ?_
    have := mul_le_mul_of_nonneg_left (hX.norm_Ad_doubleMean_sub_le hβ hβ' hΛ0 hθ hθ' hk hV κ
      (hx1 l)) (show 0 ≤ 2 * Λ⁻¹ by positivity)
    linarith
  have h3 : ‖Ad (V κ (x + unit n l)) (D (x + unit n l + unit n κ)) -
      Ad (V κ x) (D (x + unit n l + unit n κ))‖ ≤ 2 * T := by
    refine (hV.norm_Ad_sub_Ad_le ⟨hxQ, hxμ l, hxμ κ, hxμν l κ⟩ _).trans ?_
    have hD : ‖D (x + unit n l + unit n κ)‖ ≤ A := norm_doubleMean_le fun z hz ↦
      hX.value z (ball_add_unit (hx1 l) κ z hz)
    have := mul_le_mul_of_nonneg_left hD (show 0 ≤ Λ⁻¹ ^ 2 by positivity)
    linarith
  have h4 : ‖Ad (V κ x) (D (x + unit n l + unit n κ) - D (x + unit n κ)) -
      (D (x + unit n l + unit n κ) - D (x + unit n κ))‖ ≤ 72 * T := by
    refine (hV.norm_Ad_sub_le hxQ (hxμ κ) _).trans ?_
    have h := hX.norm_mean_add_unit_sub_le hβ hΛ0 hk l (hx1 κ)
    rw [add_right_comm] at h
    have := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * Λ⁻¹ by positivity)
    linarith
  rw [Ad_sub (V κ x)] at h4
  have e : Ad (V l x) (Ad (V κ (x + unit n l)) (D (x + unit n l + unit n κ)) -
        D (x + unit n l)) - (Ad (V κ x) (D (x + unit n κ)) - D x) =
      (Ad (V l x) (Ad (V κ (x + unit n l)) (D (x + unit n l + unit n κ)) - D (x + unit n l)) -
        (Ad (V κ (x + unit n l)) (D (x + unit n l + unit n κ)) - D (x + unit n l))) +
      (Ad (V κ (x + unit n l)) (D (x + unit n l + unit n κ)) -
        Ad (V κ x) (D (x + unit n l + unit n κ))) +
      (Ad (V κ x) (D (x + unit n l + unit n κ)) - Ad (V κ x) (D (x + unit n κ)) -
        (D (x + unit n l + unit n κ) - D (x + unit n κ))) +
      ((D (x + unit n l + unit n κ) - D (x + unit n l)) - (D (x + unit n κ) - D x)) := by
    abel
  rw [e]
  refine (norm_add₄_le).trans ?_
  have hT0 : 0 ≤ T := by positivity
  linarith

end IsHolderOn

end CoreLean.WilsonLoop
