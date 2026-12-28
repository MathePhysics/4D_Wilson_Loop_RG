module

public import CoreLean.SmallPlaquettes
public import CoreLean.SupportContinuation
public import CoreLean.WilsonLoop.Core.BoxShellWeight
public import CoreLean.WilsonLoop.Core.PointCutoff
public import CoreLean.WilsonLoop.Core.RegularFields
public import CoreLean.WilsonLoop.GaugeGroup.AdUnitary

/-!
# The covariant extension of the value at a site

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `lem:twist-interpolation`: if the
gauge field `U` has a small gauge `v` on the set `S_y` of the sites with `|x - y|_∞ ≤ a_m / 3`, then
the function `χ_y(x) Ad_{v(x)⁻¹ v(y)} Y` extends the value `Y` at the site `y`, it vanishes outside
`S_y`, and its first and second covariant differences are bounded by `‖Y‖` in the unit `a_m`, also
across the boundary of `S_y`.

## Main definitions

* `pointBall ℓ y`: the set `S_y`, of the sites with `3 |x - y|_∞ ≤ ℓ`, in units of the fine spacing.
* `IsSmallGaugeOn G a U X s r v`: in the gauge `v` the gauge field `U` is `e^{iaA}` on the bonds of
  `X`, with `A` in `𝔤`, `s ‖A‖ ≤ r` and `s² ‖∇A‖ ≤ r`.
* `pointTwist ℓ v y Y`: the function `χ_y Ad_{v⁻¹ v(y)} Y`, linear in `Y`.

## Main statements

* `norm_Ad_pointTwist_sub_le`: the first differences are at most `27 ‖Y‖` in the unit `ℓ`.
* `norm_pointTwist_second_le`: the second differences are at most `2⁷ ‖Y‖` in the unit `ℓ`, in
  distinct directions and in a repeated one.

## Implementation notes

The differences are stated in units of the fine spacing, without the division by it, and
`ℓ = a_m / a₀`.  Inside of the ball the constants are `13/2` and `78`.

## References

* Core, `lem:twist-interpolation`.
-/

@[expose] public section

open Finset Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices LatticePaths

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The ball about a point and the small gauge on it -/

/-- **The set `S_y`** of the sites `x` with `|x - y|_∞ ≤ ℓ / 3`, in units of the fine spacing (Core
`lem:twist-interpolation`, with `ℓ = a_m / a₀`). -/
def pointBall (ℓ : ℕ) (y : Site n) : Finset (Site n) := univ.filter fun x ↦ 3 * dinf x y ≤ ℓ

@[simp]
theorem mem_pointBall {ℓ : ℕ} {x y : Site n} : x ∈ pointBall ℓ y ↔ 3 * dinf x y ≤ ℓ := by
  simp [pointBall]

/-- **A small gauge on a set `X` of sites**: `U^v = e^{iaA}` on the bonds of `X` with a `1`-form `A`
with values in `𝔤`, `s ‖A‖ ≤ r` and `s² ‖∇_1 A‖ ≤ r` (Core `lem:twist-interpolation`, the hypothesis
on `v_y`; the torus form of `HasGaugeOn`, with the gauge named). -/
def IsSmallGaugeOn (G : GaugeGroup N) (a : ℝ) (U : Config N n) (X : Finset (Site n)) (s r : ℝ)
    (v : Site n → G.carrier) : Prop :=
  ∃ A : Form1 N n,
    (∀ b ∈ bondsIn X, A b.1 b.2 ∈ G.lie ∧
      (v b.2 : GLN) * U b.1 b.2 * ((v (b.2 + unit n b.1) : GLN))⁻¹ =
        expU ((I * a) • A b.1 b.2) ∧ s * ‖A b.1 b.2‖ ≤ r) ∧
    ∀ x μ ν, plaqCorners x μ ν ⊆ X →
      s ^ 2 * ‖(a : ℂ)⁻¹ • (A ν (x + unit n μ) - A ν x)‖ ≤ r

/-- A small gauge in the unit of the lattice: `U^v = e^{iB}` with `B` self-adjoint, `‖B‖ ≤ 1 / ℓ`
and differences at most `1 / ℓ²`, for `s = ℓ a` and `r = 1`. -/
theorem IsSmallGaugeOn.exists_form {a : ℝ} (ha : 0 < a) {ℓ : ℕ} (hℓ : 0 < ℓ) {U : Config N n}
    {X : Finset (Site n)} {v : Site n → G.carrier} (h : IsSmallGaugeOn G a U X (ℓ * a) 1 v) :
    ∃ B : Form1 N n,
      (∀ x μ, x ∈ X → x + unit n μ ∈ X → IsSelfAdjoint (B μ x) ∧
        (v x : GLN) * U μ x = expU (I • B μ x) * v (x + unit n μ) ∧ ‖B μ x‖ ≤ (ℓ : ℝ)⁻¹) ∧
      ∀ x μ ν, plaqCorners x μ ν ⊆ X → ‖B ν (x + unit n μ) - B ν x‖ ≤ ((ℓ : ℝ)⁻¹) ^ 2 := by
  obtain ⟨A, hA, hA'⟩ := h
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  refine ⟨fun μ x ↦ (a : ℂ) • A μ x, fun x μ hx hx' ↦ ?_, fun x μ ν hx ↦ ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hA (μ, x) (mem_bondsIn.2 ⟨hx, hx'⟩)
    refine ⟨(G.smul_mem_lie h1 a).1, ?_, ?_⟩
    · rw [smul_smul, ← h2, inv_mul_cancel_right]
    · rw [norm_smul, norm_real, Real.norm_of_nonneg ha.le, ← one_div, le_div_iff₀ hℓ']
      linarith
  · have h1 := hA' x μ ν hx
    rw [norm_smul, norm_inv, norm_real, Real.norm_of_nonneg ha.le] at h1
    rw [← smul_sub, norm_smul, norm_real, Real.norm_of_nonneg ha.le, inv_pow,
      ← one_div, le_div_iff₀ (by positivity)]
    calc _ = (ℓ * a) ^ 2 * (a⁻¹ * ‖A ν (x + unit n μ) - A ν x‖) := by field_simp
      _ ≤ 1 := h1

/-! ### The form of one point -/

/-- **The summand of one point** `y` of `λ_σ`: `χ_y(x) Ad_{v(x)⁻¹ v(y)} Y` (Core, the proof of
`lem:twist-interpolation`). -/
def pointTwist (ℓ : ℕ) (v : Site n → G.carrier) (y : Site n) : Mat →ₗ[ℂ] Form0 N n where
  toFun Y x := (pointCutoff ℓ y x : ℂ) • Ad ((v x : GLN)⁻¹ * (v y : GLN)) Y
  map_add' Y Z := funext fun x ↦ by simp [Ad_add]
  map_smul' c Y := funext fun x ↦ by simp [Ad_smul, smul_comm c]

omit [NeZero n] in
theorem pointTwist_apply (ℓ : ℕ) (v : Site n → G.carrier) (y : Site n) (Y : Mat) (x : Site n) :
    pointTwist ℓ v y Y x = (pointCutoff ℓ y x : ℂ) • Ad ((v x : GLN)⁻¹ * (v y : GLN)) Y := rfl

/-- The value at the point. -/
@[simp]
theorem pointTwist_self (ℓ : ℕ) (v : Site n → G.carrier) (y : Site n) (Y : Mat) :
    pointTwist ℓ v y Y y = Y := by
  rw [pointTwist_apply, pointCutoff_self, ofReal_one, one_smul, inv_mul_cancel, Ad_one]

omit [NeZero n] in
/-- The norm is `χ_y(x) ‖Y‖`. -/
theorem norm_pointTwist (ℓ : ℕ) (v : Site n → G.carrier) (y : Site n) (Y : Mat) (x : Site n) :
    ‖pointTwist ℓ v y Y x‖ = pointCutoff ℓ y x * ‖Y‖ := by
  rw [pointTwist_apply, norm_smul, norm_real, Real.norm_of_nonneg (pointCutoff_nonneg _ _ _),
    SmallPlaquettes.norm_Ad_unitary G (G.carrier.mul_mem (G.carrier.inv_mem (v x).2) (v y).2)]

theorem pointTwist_eq_zero {ℓ : ℕ} (hℓ : 0 < ℓ) (v : Site n → G.carrier) {y x : Site n} (Y : Mat)
    (hx : x ∉ pointBall ℓ y) : pointTwist ℓ v y Y x = 0 := by
  rw [pointTwist_apply, pointCutoff_eq_zero hℓ (not_le.1 (mt mem_pointBall.2 hx)).le,
    ofReal_zero, zero_smul]

omit [NeZero n] in
/-- In the gauge `v` the summand is the cut-off times the constant `Ad_{v(y)} Y`. -/
theorem Ad_pointTwist (ℓ : ℕ) (v : Site n → G.carrier) (y : Site n) (Y : Mat) (x : Site n) :
    Ad (v x : GLN) (pointTwist ℓ v y Y x) = (pointCutoff ℓ y x : ℂ) • Ad (v y : GLN) Y := by
  rw [pointTwist_apply, Ad_smul, ← Ad_mul, mul_inv_cancel_left]

section Bounds

variable {a : ℝ} {ℓ : ℕ} {U : Config N n} {v : Site n → G.carrier} {y x : Site n} {μ ν : Fin 4}

omit [NeZero n] in
/-- The transported summand in the gauge `v`, on a bond on which `v U v⁻¹ = g`. -/
theorem Ad_Ad_pointTwist {g : GLN} (h : (v x : GLN) * U μ x = g * v (x + unit n μ)) (Y : Mat) :
    Ad (v x : GLN) (Ad (U μ x) (pointTwist ℓ v y Y (x + unit n μ))) =
      (pointCutoff ℓ y (x + unit n μ) : ℂ) • Ad g (Ad (v y : GLN) Y) := by
  rw [← Ad_mul, h, Ad_mul, Ad_pointTwist, Ad_smul]

/-- The norm of a real multiple. -/
theorem norm_ofReal_smul_le {c d : ℝ} (hc : |c| ≤ d) (Z : Mat) : ‖(c : ℂ) • Z‖ ≤ d * ‖Z‖ := by
  rw [norm_smul, norm_real, Real.norm_eq_abs]
  gcongr

/-- **The first difference on a bond of the ball** is at most `(9/2 + 2) ‖Y‖ / ℓ`. -/
theorem norm_Ad_pointTwist_sub_le_of_mem (ha : 0 < a) (hℓ : 2 ≤ ℓ) (hn : 4 * ℓ ≤ n)
    (hv : IsSmallGaugeOn G a U (pointBall ℓ y) (ℓ * a) 1 v) (Y : Mat) (hx : x ∈ pointBall ℓ y)
    (hx' : x + unit n μ ∈ pointBall ℓ y) :
    ‖Ad (U μ x) (pointTwist ℓ v y Y (x + unit n μ)) - pointTwist ℓ v y Y x‖ ≤
      13 / 2 * (ℓ : ℝ)⁻¹ * ‖Y‖ := by
  obtain ⟨B, hB, -⟩ := hv.exists_form ha (by omega)
  obtain ⟨h1, h2, h3⟩ := hB x μ hx hx'
  rw [← SmallPlaquettes.norm_Ad_unitary G (v x).2, Ad_sub, Ad_Ad_pointTwist h2, Ad_pointTwist]
  set Z := Ad (v y : GLN) Y with hZ
  have hY : ‖Z‖ = ‖Y‖ := SmallPlaquettes.norm_Ad_unitary G (v y).2 Y
  set c' := pointCutoff ℓ y (x + unit n μ)
  set c := pointCutoff ℓ y x
  have e : (c' : ℂ) • Ad (expU (I • B μ x)) Z - (c : ℂ) • Z =
      (c' : ℂ) • (Ad (expU (I • B μ x)) Z - Z) + ((c' - c : ℝ) : ℂ) • Z := by
    push_cast; module
  have k1 := norm_Ad_expU_sub_le h1 Z
  have k2 : |c'| ≤ 1 := abs_pointCutoff_le_one _ _ _
  rw [e]
  calc _ ≤ 1 * ‖Ad (expU (I • B μ x)) Z - Z‖ + 9 / 2 * (ℓ : ℝ)⁻¹ * ‖Z‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_ofReal_smul_le k2 _)
          (norm_ofReal_smul_le (abs_pointCutoff_add_unit_sub_le hℓ hn y x μ) _))
    _ ≤ 1 * (2 * (ℓ : ℝ)⁻¹ * ‖Z‖) + 9 / 2 * (ℓ : ℝ)⁻¹ * ‖Z‖ := by gcongr; exact k1.trans (by gcongr)
    _ = 13 / 2 * (ℓ : ℝ)⁻¹ * ‖Y‖ := by rw [hY]; ring

/-- **The summand next to a site outside the ball** is at most `27 ‖Y‖ / ℓ²`. -/
theorem norm_pointTwist_le_of_notMem (hℓ : 0 < ℓ) (Y : Mat) {w : Site n} (hw : w ∉ pointBall ℓ y)
    (hx : dinf x w ≤ 1) : ‖pointTwist ℓ v y Y x‖ ≤ 27 * ((ℓ : ℝ)⁻¹) ^ 2 * ‖Y‖ := by
  rw [norm_pointTwist]
  gcongr
  exact pointCutoff_le_of_dinf_le_one hℓ (not_le.1 (mt mem_pointBall.2 hw)).le hx

/-- **The first difference of the summand of one point** is at most `27 ‖Y‖ / ℓ`, also on the bonds
which cross the boundary of the ball. -/
theorem norm_Ad_pointTwist_sub_le (ha : 0 < a) (hℓ : 2 ≤ ℓ) (hn : 4 * ℓ ≤ n)
    (hv : IsSmallGaugeOn G a U (pointBall ℓ y) (ℓ * a) 1 v) (hU : U μ x ∈ G.carrier) (Y : Mat) :
    ‖Ad (U μ x) (pointTwist ℓ v y Y (x + unit n μ)) - pointTwist ℓ v y Y x‖ ≤
      27 * (ℓ : ℝ)⁻¹ * ‖Y‖ := by
  have hℓ' : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hq : (ℓ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hq0 : (0 : ℝ) ≤ (ℓ : ℝ)⁻¹ := by positivity
  have hq2 : ((ℓ : ℝ)⁻¹) ^ 2 ≤ (ℓ : ℝ)⁻¹ := pow_le_of_le_one hq0 hq two_ne_zero
  by_cases hx : x ∈ pointBall ℓ y
  · by_cases hx' : x + unit n μ ∈ pointBall ℓ y
    · refine (norm_Ad_pointTwist_sub_le_of_mem ha hℓ hn hv Y hx hx').trans ?_
      gcongr
      norm_num
    · rw [pointTwist_eq_zero (by omega) v Y hx', BlockAverageTransports.Ad_zero, zero_sub, norm_neg]
      refine (norm_pointTwist_le_of_notMem (by omega) Y hx'
        ((dinf_comm _ _).trans_le (dinf_add_unit x μ))).trans ?_
      gcongr
  · rw [pointTwist_eq_zero (by omega) v Y hx, sub_zero, SmallPlaquettes.norm_Ad_unitary G hU]
    refine (norm_pointTwist_le_of_notMem (by omega) Y hx (dinf_add_unit x μ)).trans ?_
    gcongr

/-- **The second difference on a square of the ball** is at most `78 ‖Y‖ / ℓ²`. -/
theorem norm_pointTwist_second_le_of_subset (ha : 0 < a) (hℓ : 2 ≤ ℓ) (hn : 4 * ℓ ≤ n)
    (hv : IsSmallGaugeOn G a U (pointBall ℓ y) (ℓ * a) 1 v) (Y : Mat)
    (hx : plaqCorners x μ ν ⊆ pointBall ℓ y) :
    ‖Ad (U μ x) (Ad (U ν (x + unit n μ)) (pointTwist ℓ v y Y (x + unit n μ + unit n ν)) -
        pointTwist ℓ v y Y (x + unit n μ)) -
      (Ad (U ν x) (pointTwist ℓ v y Y (x + unit n ν)) - pointTwist ℓ v y Y x)‖ ≤
      78 * ((ℓ : ℝ)⁻¹) ^ 2 * ‖Y‖ := by
  obtain ⟨B, hB, hB'⟩ := hv.exists_form ha (by omega)
  obtain ⟨p0, p1, p2, p3⟩ := plaqCorners_subset_iff.1 hx
  obtain ⟨a1, a2, a3⟩ := hB x μ p0 p1
  obtain ⟨b1, b2, b3⟩ := hB x ν p0 p2
  obtain ⟨c1, c2, c3⟩ := hB (x + unit n μ) ν p1 p3
  have hd := hB' x μ ν hx
  have hW1 := norm_Ad_pointTwist_sub_le_of_mem ha hℓ hn hv Y p1 p3
  rw [← SmallPlaquettes.norm_Ad_unitary G (v (x + unit n μ)).2, Ad_sub, Ad_Ad_pointTwist c2,
    Ad_pointTwist] at hW1
  have e0 : ∀ Z : Mat, Ad (v x : GLN) (Ad (U μ x) Z) =
      Ad (expU (I • B μ x)) (Ad (v (x + unit n μ) : GLN) Z) := fun Z ↦ by
    rw [← Ad_mul, a2, Ad_mul]
  rw [← SmallPlaquettes.norm_Ad_unitary G (v x).2, Ad_sub, e0, Ad_sub (v (x + unit n μ) : GLN),
    Ad_Ad_pointTwist c2, Ad_pointTwist, Ad_sub (v x : GLN), Ad_Ad_pointTwist b2, Ad_pointTwist]
  set Z := Ad (v y : GLN) Y
  have hY : ‖Z‖ = ‖Y‖ := SmallPlaquettes.norm_Ad_unitary G (v y).2 Y
  have hs := abs_pointCutoff_second_diff_le hℓ hn y x μ ν
  have hf := abs_pointCutoff_add_unit_sub_le hℓ hn y x μ
  have h1 : |pointCutoff ℓ y (x + unit n μ + unit n ν)| ≤ 1 :=
    abs_pointCutoff_le_one _ _ _
  set c11 := pointCutoff ℓ y (x + unit n μ + unit n ν)
  set c10 := pointCutoff ℓ y (x + unit n μ)
  set c01 := pointCutoff ℓ y (x + unit n ν)
  set c00 := pointCutoff ℓ y x
  set P := Ad (expU (I • B ν (x + unit n μ))) Z
  set Q := Ad (expU (I • B ν x)) Z
  set W := (c11 : ℂ) • P - (c10 : ℂ) • Z
  set q := (ℓ : ℝ)⁻¹
  have hq0 : 0 ≤ q := by positivity
  have hQ : ‖Q‖ = ‖Z‖ := SupportCont.opNorm_Ad_unitary (isU_expU_I_smul b1) Z
  have hPQ : ‖P - Q‖ ≤ 2 * q ^ 2 * ‖Z‖ :=
    (norm_Ad_expU_sub_Ad_expU_le c1 b1 Z).trans (by gcongr)
  have hQZ : ‖Q - Z‖ ≤ 2 * q * ‖Z‖ := (norm_Ad_expU_sub_le b1 Z).trans (by gcongr)
  have hW : ‖Ad (expU (I • B μ x)) W - W‖ ≤ 2 * q * (13 / 2 * q * ‖Y‖) :=
    (norm_Ad_expU_sub_le a1 W).trans (by gcongr)
  have e : Ad (expU (I • B μ x)) W - ((c01 : ℂ) • Q - (c00 : ℂ) • Z) =
      (Ad (expU (I • B μ x)) W - W) + (c11 : ℂ) • (P - Q) +
        ((c11 - c10 - (c01 - c00) : ℝ) : ℂ) • Q + ((c10 - c00 : ℝ) : ℂ) • (Q - Z) := by
    simp only [W]; push_cast; module
  rw [e]
  calc _ ≤ 2 * q * (13 / 2 * q * ‖Y‖) + 1 * (2 * q ^ 2 * ‖Z‖) + 54 * q ^ 2 * ‖Q‖ +
        9 / 2 * q * (2 * q * ‖Z‖) := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add hW ?_)) (norm_ofReal_smul_le hs _))) ?_)
        · exact (norm_ofReal_smul_le h1 _).trans (by gcongr)
        · exact (norm_ofReal_smul_le hf _).trans (by gcongr)
    _ = 78 * q ^ 2 * ‖Y‖ := by rw [hQ, hY]; ring

/-- The part of the second difference in a repeated direction which remains if one of the two outer
sites lies outside the ball: `‖c Z - 2 c₁ Z'‖` with `Z`, `Z'` related by the transport of one bond,
`c₁ ≤ 27 q²` and `|c - 2 c₁| ≤ 54 q²`, for `q ≤ 1/2`. -/
private theorem norm_smul_sub_two_smul_le {q c c₁ : ℝ} (hq : q ≤ 1 / 2) (h0 : 0 ≤ c₁)
    (h1 : c₁ ≤ 27 * q ^ 2) (h2 : |c - 2 * c₁| ≤ 54 * q ^ 2) {Z Z' : Mat}
    (hZ : ‖Z' - Z‖ ≤ 2 * q * ‖Z‖) :
    ‖(c : ℂ) • Z - (2 * c₁ : ℂ) • Z'‖ ≤ 2 ^ 7 * q ^ 2 * ‖Z‖ := by
  have e : (c : ℂ) • Z - (2 * c₁ : ℂ) • Z' =
      ((c - 2 * c₁ : ℝ) : ℂ) • Z - ((2 * c₁ : ℝ) : ℂ) • (Z' - Z) := by push_cast; module
  have h3 : |2 * c₁| ≤ 54 * q ^ 2 := by rw [abs_of_nonneg (by positivity)]; linarith
  rw [e]
  calc _ ≤ 54 * q ^ 2 * ‖Z‖ + 54 * q ^ 2 * (2 * q * ‖Z‖) :=
        (norm_sub_le _ _).trans (add_le_add (norm_ofReal_smul_le h2 _)
          ((norm_ofReal_smul_le h3 _).trans (by gcongr)))
    _ = (54 + 108 * q) * (q ^ 2 * ‖Z‖) := by ring
    _ ≤ 2 ^ 7 * (q ^ 2 * ‖Z‖) := by gcongr; linarith
    _ = 2 ^ 7 * q ^ 2 * ‖Z‖ := by ring

/-- **The second difference in a repeated direction across the boundary of the ball**. -/
theorem norm_pointTwist_second_le_self (ha : 0 < a) (hℓ : 2 ≤ ℓ) (hn : 4 * ℓ ≤ n)
    (hv : IsSmallGaugeOn G a U (pointBall ℓ y) (ℓ * a) 1 v) (hU : U μ x ∈ G.carrier)
    (hU' : U μ (x + unit n μ) ∈ G.carrier) (Y : Mat)
    (hx : ¬ plaqCorners x μ μ ⊆ pointBall ℓ y) :
    ‖Ad (U μ x) (Ad (U μ (x + unit n μ)) (pointTwist ℓ v y Y (x + unit n μ + unit n μ)) -
        pointTwist ℓ v y Y (x + unit n μ)) -
      (Ad (U μ x) (pointTwist ℓ v y Y (x + unit n μ)) - pointTwist ℓ v y Y x)‖ ≤
      2 ^ 7 * ((ℓ : ℝ)⁻¹) ^ 2 * ‖Y‖ := by
  have hℓ0 : 0 < ℓ := by omega
  have hq2 : (ℓ : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [← one_div]; exact one_div_le_one_div_of_le two_pos (by exact_mod_cast hℓ)
  have hq0 : (0 : ℝ) ≤ (ℓ : ℝ)⁻¹ := by positivity
  have hs := abs_pointCutoff_second_diff_le hℓ hn y x μ μ
  have d1 : dinf (x + unit n μ) x ≤ 1 := dinf_add_unit x μ
  have d2 : dinf (x + unit n μ + unit n μ) (x + unit n μ) ≤ 1 := dinf_add_unit _ μ
  have hY (g : G.carrier) : ‖Ad (g : GLN) Y‖ = ‖Y‖ := SmallPlaquettes.norm_Ad_unitary G g.2 Y
  have hAd {g : GLN} (hg : g ∈ G.carrier) (Z : Mat) : ‖Ad g Z‖ = ‖Z‖ :=
    SmallPlaquettes.norm_Ad_unitary G hg Z
  obtain ⟨B, hB, -⟩ := hv.exists_form ha hℓ0
  by_cases h1 : x + unit n μ ∈ pointBall ℓ y
  · have e : Ad (U μ x) (Ad (U μ (x + unit n μ)) (pointTwist ℓ v y Y (x + unit n μ + unit n μ)) -
          pointTwist ℓ v y Y (x + unit n μ)) -
        (Ad (U μ x) (pointTwist ℓ v y Y (x + unit n μ)) - pointTwist ℓ v y Y x) =
        Ad (U μ x) (Ad (U μ (x + unit n μ)) (pointTwist ℓ v y Y (x + unit n μ + unit n μ))) +
          pointTwist ℓ v y Y x - (2 : ℂ) • Ad (U μ x) (pointTwist ℓ v y Y (x + unit n μ)) := by
      rw [Ad_sub]; module
    rw [e]
    by_cases h0 : x ∈ pointBall ℓ y
    · have h2 : x + unit n μ + unit n μ ∉ pointBall ℓ y := fun h2 ↦
        hx (plaqCorners_subset_iff.2 ⟨h0, h1, h1, h2⟩)
      obtain ⟨b1, b2, b3⟩ := hB x μ h0 h1
      have c2 := pointCutoff_eq_zero hℓ0 (not_le.1 (mt mem_pointBall.2 h2)).le
      have c1 := pointCutoff_le_of_dinf_le_one hℓ0 (not_le.1 (mt mem_pointBall.2 h2)).le
        ((dinf_comm _ _).trans_le d2)
      rw [pointTwist_eq_zero hℓ0 v Y h2, BlockAverageTransports.Ad_zero,
        BlockAverageTransports.Ad_zero, zero_add, ← hAd (v x).2, Ad_sub, Ad_smul,
        Ad_Ad_pointTwist b2, Ad_pointTwist, smul_smul, ← hY (v y)]
      refine norm_smul_sub_two_smul_le hq2 (pointCutoff_nonneg _ _ _) c1 ?_
        ((norm_Ad_expU_sub_le b1 _).trans (by gcongr))
      rw [c2] at hs
      convert hs using 2
      ring
    · obtain c0 := pointCutoff_eq_zero hℓ0 (not_le.1 (mt mem_pointBall.2 h0)).le
      have c1 := pointCutoff_le_of_dinf_le_one hℓ0 (not_le.1 (mt mem_pointBall.2 h0)).le d1
      rw [pointTwist_eq_zero hℓ0 v Y h0, add_zero, ← Ad_smul, ← Ad_sub, hAd hU]
      by_cases h2 : x + unit n μ + unit n μ ∈ pointBall ℓ y
      · obtain ⟨b1, b2, b3⟩ := hB _ μ h1 h2
        have hZ : ‖Ad (expU (I • B μ (x + unit n μ))) (Ad (v y : GLN) Y)‖ = ‖Y‖ :=
          (SupportCont.opNorm_Ad_unitary (isU_expU_I_smul b1) _).trans (hY _)
        rw [← hAd (v (x + unit n μ)).2, Ad_sub, Ad_smul, Ad_Ad_pointTwist b2, Ad_pointTwist,
          smul_smul, ← hZ]
        refine norm_smul_sub_two_smul_le hq2 (pointCutoff_nonneg _ _ _) c1 ?_ ?_
        · rw [c0] at hs
          convert hs using 2
          ring
        · rw [hZ, ← hY (v y), norm_sub_rev]
          exact (norm_Ad_expU_sub_le b1 _).trans (by gcongr)
      · rw [pointTwist_eq_zero hℓ0 v Y h2, BlockAverageTransports.Ad_zero, zero_sub, norm_neg,
          norm_smul, norm_pointTwist, Complex.norm_ofNat]
        have := mul_le_mul_of_nonneg_right c1 (norm_nonneg Y)
        nlinarith [mul_nonneg (sq_nonneg (ℓ : ℝ)⁻¹) (norm_nonneg Y)]
  · have k0 := norm_pointTwist_le_of_notMem (v := v) hℓ0 Y h1 ((dinf_comm _ _).trans_le d1)
    have k2 := norm_pointTwist_le_of_notMem (v := v) hℓ0 Y h1 d2
    rw [pointTwist_eq_zero hℓ0 v Y h1, sub_zero, BlockAverageTransports.Ad_zero, zero_sub,
      sub_neg_eq_add]
    refine (norm_add_le _ _).trans ?_
    rw [hAd hU, hAd hU']
    nlinarith [mul_nonneg (sq_nonneg (ℓ : ℝ)⁻¹) (norm_nonneg Y)]

/-- **The second difference of the summand of one point** is at most `2⁷ ‖Y‖ / ℓ²`, on every square
on whose bonds `U` is in `G`, in distinct directions and in a repeated one. -/
theorem norm_pointTwist_second_le (ha : 0 < a) (hℓ : 2 ≤ ℓ) (hn : 4 * ℓ ≤ n)
    (hv : IsSmallGaugeOn G a U (pointBall ℓ y) (ℓ * a) 1 v) (hU : U μ x ∈ G.carrier)
    (hU' : U ν (x + unit n μ) ∈ G.carrier) (hU'' : U ν x ∈ G.carrier) (Y : Mat) :
    ‖Ad (U μ x) (Ad (U ν (x + unit n μ)) (pointTwist ℓ v y Y (x + unit n μ + unit n ν)) -
        pointTwist ℓ v y Y (x + unit n μ)) -
      (Ad (U ν x) (pointTwist ℓ v y Y (x + unit n ν)) - pointTwist ℓ v y Y x)‖ ≤
      2 ^ 7 * ((ℓ : ℝ)⁻¹) ^ 2 * ‖Y‖ := by
  by_cases hx : plaqCorners x μ ν ⊆ pointBall ℓ y
  · refine (norm_pointTwist_second_le_of_subset ha hℓ hn hv Y hx).trans ?_
    gcongr
    norm_num
  rcases eq_or_ne μ ν with rfl | hμν
  · exact norm_pointTwist_second_le_self ha hℓ hn hv hU hU' Y hx
  obtain ⟨w, hw, hw'⟩ := not_subset.1 hx
  have k {z : Site n} (hz : z ∈ plaqCorners x μ ν) :=
    norm_pointTwist_le_of_notMem (v := v) (by omega) Y hw'
      (dinf_le_one_of_mem_plaqCorners hμν hz hw)
  have k0 := k (z := x) (by simp [plaqCorners])
  have k1 := k (z := x + unit n μ) (by simp [plaqCorners])
  have k2 := k (z := x + unit n ν) (by simp [plaqCorners])
  have k3 := k (z := x + unit n μ + unit n ν) (by simp [plaqCorners])
  have hAd {g : GLN} (hg : g ∈ G.carrier) (Z : Mat) : ‖Ad g Z‖ = ‖Z‖ :=
    SmallPlaquettes.norm_Ad_unitary G hg Z
  refine (norm_sub_le _ _).trans ((add_le_add ((hAd hU _).trans_le (norm_sub_le _ _))
    (norm_sub_le _ _)).trans ?_)
  rw [hAd hU', hAd hU'']
  nlinarith [mul_nonneg (sq_nonneg (ℓ : ℝ)⁻¹) (norm_nonneg Y)]

end Bounds

end CoreLean.WilsonLoop
