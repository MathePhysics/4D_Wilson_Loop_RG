module

public import CoreLean.WilsonLoop.Core.ActivitySumConstants
public import CoreLean.WilsonLoop.Core.ActivitySumGeometry
public import CoreLean.WilsonLoop.Core.ActivityTerm

@[expose] public section

/-!
# The numbers of the summation of `lem:activity-sum`

The bounds on real numbers behind the summation of `lem:activity-sum` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`): its setting, the bound of the numbers `K_𝔠` of (ii) and
(iii), the bound `eq:activity-term-general` of the terms, a term of `eq:activity-sum-terms` against
`e^{τ d}`, the sums over the pairs `(𝐃, P)` of products of weights, and the weight `W` of a union of
cubes.  The summation itself, for the families of terms of the lemma, is in
`Core/ActivitySum.lean`.

## Main definitions

* `IsActivitySumSetting`: the setting of `lem:activity-sum`: a cube geometry on a grid nested in
  a grid of ratio `L ≥ 49`, `κ ≥ 10κ₂`, `κ₁ = 4κ`; `CubeSystem.isActivitySumSetting_stepGeometry`:
  the geometry of a step is one.
* `FluctuationGeometry.activityPairWeight`: the bound `K w^{#P} Π_{Y ∈ 𝐃}(1 + 2¹²M⁴(1 + d_n(Y)))`
  of the numbers `K_𝔠` of (ii) and (iii).
* `FluctuationGeometry.activityTermBound`: the bound `e^{θ #(Z₀)}` times the right side of
  `eq:activity-term-general` of the terms of (iii) and of `lem:marked-activity`.
* `FluctuationGeometry.domainBondWeight`: the weight `W` of a union of cubes.

## Main statements

* `activityBound_mul_exp_le`, `exp_mul_activityBound_mul_exp_le`: a term of
  `eq:activity-sum-terms`, with the factor `e^{θ #(Z₀)}` of (iii), times `e^{τ d}` is at most
  `Π_{b ∈ P} w_P Π_{Y ∈ 𝐃} w(Y)` (the Core's "The sum", first step).
* `sum_prod_mul_prod_le_prod_one_add`, `sum_prod_mul_prod_le_exp`,
  `sum_prod_mul_prod_le_mul_exp`: `Σ_{(𝐃,P)} Π w ≤ Π(1 + w) ≤ e^W`, and
  `Σ_{(𝐃,P) ≠ (∅,∅)} Π w ≤ W e^W`.
* `FluctuationGeometry.IsDomainSummable.domainBondWeight_le`, `sum_activityDomainWeight_add_le`:
  `W ≤ (L⁴ c_dom c + 8(LM)⁴ w_P) #(Z)`, and `W ≤ ε_H(w) #(Z)`, for the weight `W` of a union of
  cubes (`FluctuationGeometry.domainBondWeight`).

## References

* Core, `lem:activity-sum`, `eq:activity-sum-terms`, `eq:activity-sum-counts`,
  `eq:activity-sum-geometry`, `eq:activity-term-general`, `lem:cube-count`, `eq:domain-sum`.
-/

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The setting of `lem:activity-sum`** (Core): a cube geometry `K` on the grid `g` (the Core's
`π_n`, `IsGridGeometry`), nested in the grid `G` (`π_{n+1}`, `g.side ∣ G.side`) of ratio
`L = G.side / g.side ≥ 49`, with `κ ≥ 10κ₂` and `κ₁ = 4κ`. -/
structure IsActivitySumSetting {T ι 𝔊 : Type*} {n : ℕ} [NeZero n] (g G : CubeGrid n)
    (K : FluctuationGeometry T ι 𝔊 g.Idx) (κ κ₁ : ℝ) : Prop where
  /-- `K` is a cube geometry on the grid `g`. -/
  isGridGeometry : FluctuationGeometry.IsGridGeometry g K
  /-- The grid `g` is nested in `G`. -/
  side_dvd : g.side ∣ G.side
  /-- `L ≥ 49`. -/
  le_ratio : 49 ≤ G.side / g.side
  /-- `κ ≥ 10κ₂`. -/
  ten_kappa2_le : 10 * PolymerGrid.kappa2 ≤ κ
  /-- `κ₁ = 4κ`. -/
  κ₁_eq : κ₁ = 4 * κ

/-- **The setting of `lem:activity-sum` for the geometry of a step** (Core): the geometry of the
domains `𝐃_n` on the grid `π_n` of a cube system, nested in `π_{n+1}`, of ratio `L`, for `L ≥ 49`,
`κ ≥ 10κ₂` and `κ₁ = 4κ`. -/
theorem CubeSystem.isActivitySumSetting_stepGeometry (C : CubeSystem) {n : ℕ} (hn : n + 1 ≤ C.k)
    (B₀ : Finset (Fin 4 × Site (C.cellNum n))) {𝔊 : Type*}
    (markedCubes : 𝔊 → Finset (C.pi n (Nat.le_of_succ_le hn)).Idx) (hL : 49 ≤ C.L) {κ : ℝ}
    (hκ : 10 * PolymerGrid.kappa2 ≤ κ) :
    IsActivitySumSetting (C.pi n (Nat.le_of_succ_le hn)) (C.pi (n + 1) hn)
      (C.stepGeometry n (Nat.le_of_succ_le hn) (C.pi n (Nat.le_of_succ_le hn)) B₀ markedCubes)
      κ (4 * κ) where
  isGridGeometry := Scales.isGridGeometry_stepGeometry _ _ _ _ _ _ (C.cells_side_dvd_pi _)
  side_dvd := C.pi_side_dvd_pi_of_le (Nat.le_succ n) hn
  le_ratio := by
    rwa [C.pi_side, C.pi_side, pow_succ, ← mul_assoc,
      Nat.mul_div_cancel_left _
        (Nat.mul_pos (show 0 < C.M from pow_pos C.L_pos _) (pow_pos C.L_pos n))]
  ten_kappa2_le := hκ
  κ₁_eq := rfl

/-! ### A term of `eq:activity-sum-terms` against `e^{τ d}` -/

/-- **A term of `lem:activity-term` as products** (Core, the proof of `lem:activity-sum`, "The
terms"): `4 e^{α₄}/R_Y = ε₁ e^{-4/5 κ d_n(Y)}`. -/
theorem activityBound_eq_mul_prod {T ι 𝔊 Q : Type*} (K : FluctuationGeometry T ι 𝔊 Q)
    (𝒟 : Finset ι) (Z₀ : Finset Q) {κ E₀ εV M Xsup K𝔠 cA : ℝ} (hE₀ : E₀ ≠ 0) (hεV : εV ≠ 0)
    (hM : M ≠ 0) (hcA : cA ≠ 0) :
    activityBound K 𝒟 Z₀ κ E₀ εV M Xsup K𝔠 cA =
      Xsup * K𝔠 * Real.exp Z₀.card *
        ∏ y ∈ 𝒟, activityEpsOne M E₀ εV cA * Real.exp (-(4 / 5 * κ * K.size y)) := by
  unfold activityBound activityEpsOne
  congr 1
  refine prod_congr rfl fun y _ ↦ ?_
  rw [Real.exp_neg]
  field_simp

/-- **The factor `e^{θ #(Z₀)}` as weights** (Core, the proof of `lem:activity-sum`, "(iii)"): for
`θ ≥ 0`, by `#(Z₀) ≤ 2⁹ Σ_{Y ∈ 𝐃}(1 + d_n(Y)) + 2 #P` (`IsGridGeometry.card_pairUnion_le`; the
Core counts `32 #P`), `e^{θ #(Z₀)} ≤ Π_{Y ∈ 𝐃} e^{2⁹θ(1 + d_n(Y))} Π_{b ∈ P} e^{2θ}`. -/
theorem FluctuationGeometry.IsGridGeometry.exp_mul_card_pairUnion_le {T ι 𝔊 : Type*} [Fintype 𝔊]
    [IsEmpty 𝔊] {n : ℕ} [NeZero n] {g : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx}
    (hK : FluctuationGeometry.IsGridGeometry g K) {θ : ℝ} (hθ : 0 ≤ θ) (𝒟 : Finset ι)
    (B : Finset T) :
    Real.exp (θ * #(K.pairUnion 𝒟 B)) ≤
      (∏ y ∈ 𝒟, Real.exp (2 ^ 9 * θ * (1 + K.size y))) * ∏ _b ∈ B, Real.exp (2 * θ) := by
  rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp, sum_const, nsmul_eq_mul,
    ← mul_sum]
  linarith [mul_le_mul_of_nonneg_left (hK.card_pairUnion_le 𝒟 B) hθ]

/-! ### The bound of the numbers `K_𝔠` -/

namespace FluctuationGeometry

variable {T ι 𝔊 Q : Type*} (K : FluctuationGeometry T ι 𝔊 Q)

/-- **The bound `K w^{#P} Π(𝐃)` of the numbers `K_𝔠`** (Core, `lem:activity-sum`(ii)): for a pair
`(𝐃, P)`, `K w^{#P} Π_{Y ∈ 𝐃}(1 + 2¹²M⁴(1 + d_n(Y)))`, the product being the Core's `Π(𝐃)`. -/
def activityPairWeight (M Kc w : ℝ) (𝒟 : Finset ι) (B : Finset T) : ℝ :=
  Kc * w ^ #B * ∏ y ∈ 𝒟, (1 + 2 ^ 12 * M ^ 4 * (1 + K.size y))

variable {K} {M Kc w : ℝ} {𝒟 : Finset ι} {B : Finset T}

/-- The bound of the pair `(∅, ∅)` is `K`. -/
@[simp]
theorem activityPairWeight_empty : K.activityPairWeight M Kc w ∅ ∅ = Kc := by
  simp [activityPairWeight]

/-- The bound is nonnegative for `K, w ≥ 0` and domains of nonnegative sizes. -/
theorem activityPairWeight_nonneg (hs : ∀ y, 0 ≤ K.size y) (hKc : 0 ≤ Kc) (hw : 0 ≤ w) :
    0 ≤ K.activityPairWeight M Kc w 𝒟 B :=
  mul_nonneg (by positivity) (prod_nonneg fun y _ ↦ by have := hs y; positivity)

/-- **`w^{#P} ≤ w^{#P} Π(𝐃)`**: numbers `K_𝔠 = w^{#P}` satisfy the hypothesis of
`lem:activity-sum`(ii) with `K = 1` (Core, the proofs of (i) and of `prop:mean-integral`(i)). -/
theorem pow_card_le_activityPairWeight (hs : ∀ y, 0 ≤ K.size y) (hw : 0 ≤ w) :
    w ^ #B ≤ K.activityPairWeight M 1 w 𝒟 B := by
  rw [activityPairWeight, one_mul]
  exact le_mul_of_one_le_right (pow_nonneg hw _)
    (one_le_prod₀ fun y _ ↦ le_add_of_nonneg_right (by have := hs y; positivity))

end FluctuationGeometry

/-! ### The bound of the terms -/

namespace FluctuationGeometry

variable {T ι 𝔊 Q : Type*} [Fintype 𝔊] [DecidableEq Q] (K : FluctuationGeometry T ι 𝔊 Q)

/-- **The bound of the terms of `lem:activity-sum`(iii) and of `lem:marked-activity`** (Core,
"with a mean"): `e^{θ #(Z₀)}` times the right side of `eq:activity-term-general` for the pair
`(𝐃, P)`, `Z₀ = Z₀(𝐃, P)`, with the number `K_𝔠(𝐃, P)`.  The families of terms of the two lemmas are
bounded by it (`IsBoundedActivityTermFamily`); at `θ = 0` it is the bound of `lem:activity-term`
(`activityTermBound_zero`). -/
def activityTermBound (θ κ E₀ εV M Xsup : ℝ) (K𝔠 : Finset ι → Finset T → ℝ) (cA : ℝ)
    (𝒟 : Finset ι) (B : Finset T) : ℝ :=
  Real.exp (θ * #(K.pairUnion 𝒟 B)) *
    activityBound K 𝒟 (K.pairUnion 𝒟 B) κ E₀ εV M Xsup (K𝔠 𝒟 B) cA

variable {K} {θ κ E₀ εV M Xsup cA : ℝ} {K𝔠 K𝔠' : Finset ι → Finset T → ℝ} {𝒟 : Finset ι}
  {B : Finset T}

/-- `activityTermBound` unfolded. -/
theorem activityTermBound_eq :
    K.activityTermBound θ κ E₀ εV M Xsup K𝔠 cA 𝒟 B =
      Real.exp (θ * #(K.pairUnion 𝒟 B)) *
        activityBound K 𝒟 (K.pairUnion 𝒟 B) κ E₀ εV M Xsup (K𝔠 𝒟 B) cA :=
  rfl

/-- At `θ = 0` the bound is that of `lem:activity-term`. -/
@[simp]
theorem activityTermBound_zero :
    K.activityTermBound 0 κ E₀ εV M Xsup K𝔠 cA 𝒟 B =
      activityBound K 𝒟 (K.pairUnion 𝒟 B) κ E₀ εV M Xsup (K𝔠 𝒟 B) cA := by
  simp [activityTermBound_eq]

/-- The bound is nonnegative. -/
theorem activityTermBound_nonneg (hX : 0 ≤ Xsup) (hK𝔠 : 0 ≤ K𝔠 𝒟 B) (hcA : 0 ≤ cA)
    (hE₀ : 0 ≤ E₀) (hεV : 0 ≤ εV) : 0 ≤ K.activityTermBound θ κ E₀ εV M Xsup K𝔠 cA 𝒟 B :=
  mul_nonneg (Real.exp_pos _).le (activityBound_nonneg K 𝒟 _ hX hK𝔠 hcA hE₀ hεV)

/-- The bound grows with the number `K_𝔠`. -/
theorem activityTermBound_mono (hX : 0 ≤ Xsup) (hcA : 0 ≤ cA) (hE₀ : 0 ≤ E₀) (hεV : 0 ≤ εV)
    (h : K𝔠 𝒟 B ≤ K𝔠' 𝒟 B) :
    K.activityTermBound θ κ E₀ εV M Xsup K𝔠 cA 𝒟 B ≤
      K.activityTermBound θ κ E₀ εV M Xsup K𝔠' cA 𝒟 B :=
  mul_le_mul_of_nonneg_left (activityBound_mono K 𝒟 _ hX hcA hE₀ hεV h) (Real.exp_pos _).le

end FluctuationGeometry

section Terms

variable {T ι 𝔊 : Type*} [Fintype 𝔊] [IsEmpty 𝔊] {n : ℕ} [NeZero n] {g G : CubeGrid n}
  {K : FluctuationGeometry T ι 𝔊 g.Idx} {κ κ₁ : ℝ} (hA : IsActivitySumSetting g G K κ κ₁)

variable {Z : Finset G.Idx} (hZ : Cubes.IsConn Z) {𝒟 : Finset ι} {B : Finset T}
  (hZ₀Z : CubeGrid.activityCentre g G (K.pairUnion 𝒟 B) ⊆ Z) {ρ β ρD : ℝ}
  (hr : IsActivitySumRate κ ρ β ρD) {E₀ εV M Xsup Kc w cA : ℝ} (hE₀ : 0 < E₀) (hεV : 0 < εV)
  (hM : 0 < M) (hcA : 0 < cA) (hX : 0 ≤ Xsup) (hKc : 0 ≤ Kc) (hw : 0 ≤ w)
include hA hZ hZ₀Z hr hE₀ hεV hM hcA hX hKc hw

/-- **A term of `eq:activity-sum-terms` against `e^{τ d}`** (Core, the proof of
`lem:activity-sum`, "The sum"): for data without marked factors in the setting of the lemma, a
polymer `Z` of `G` (`π_{n+1}`), a pair `(𝐃, P)` with `Z'₀ ⊆ Z`, `Z₀ = Z₀(𝐃, P)`, `σ` the cubes of
`Z \ Z'₀`, and rate data `(ρ, β, ρ_D)`, `τ = ρ + 2`, the right side of `eq:activity-term-general`
with `K_𝔠 = K w^{#P} Π_{Y ∈ 𝐃}(1 + 2¹²M⁴(1 + d_n(Y)))`, times the factor `e^{-κ₁ #σ}` of
`lem:parameter-expansion`, is at most `X_sup K e^{-τ d} Π_{Y ∈ 𝐃} w(Y) Π_{b ∈ P} w_P`, with the rate
`ρ_D` of `w(Y)` and the exponent `β` of `w_P`.  It combines `eq:activity-sum-geometry`,
`lem:cube-count` and `eq:activity-sum-counts`. -/
theorem activityBound_mul_exp_le :
    activityBound K 𝒟 (K.pairUnion 𝒟 B) κ E₀ εV M Xsup (K.activityPairWeight M Kc w 𝒟 B) cA *
        Real.exp (-(κ₁ * #(Z \ CubeGrid.activityCentre g G (K.pairUnion 𝒟 B)))) ≤
      Xsup * Kc * Real.exp (-((ρ + 2) * G.linSize Z)) *
        ((∏ y ∈ 𝒟, activityDomainWeight M κ E₀ εV cA ρD (K.size y)) *
          ∏ _b ∈ B, activityBondWeight β κ w) := by
  set σ : ℝ := (#(Z \ CubeGrid.activityCentre g G (K.pairUnion 𝒟 B)) : ℝ)
  set d := G.linSize Z
  set S := ∑ y ∈ 𝒟, K.size y
  set τ := ρ + 2 with hτ
  have hK := hA.isGridGeometry
  rw [activityBound_eq_mul_prod K 𝒟 _ hE₀.ne' hεV.ne' hM.ne' hcA.ne', hA.κ₁_eq,
    FluctuationGeometry.activityPairWeight]
  simp only [activityDomainWeight, domainWeight, activityBondWeight]
  have he₁0 := activityEpsOne_nonneg (M := M) (E₀ := E₀) hεV.le hcA.le
  set c : ℝ := 2 ^ 12 * M ^ 4 with hc
  set e₁ := activityEpsOne M E₀ εV cA
  have hc0 : 0 ≤ c := by positivity
  clear_value c e₁
  have hs : ∀ y, 0 ≤ K.size y := hK.size_nonneg
  have hS0 : 0 ≤ S := sum_nonneg fun y _ ↦ hs y
  have hd0 : 0 ≤ d := CubeGrid.linSize_nonneg Z
  have hσ0 : 0 ≤ σ := Nat.cast_nonneg _
  have h𝒟0 : (0 : ℝ) ≤ #𝒟 := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ #B := Nat.cast_nonneg _
  have hprod : ∀ (a : ℝ) (f : ι → ℝ),
      ∏ y ∈ 𝒟, a * Real.exp (f y) = a ^ #𝒟 * Real.exp (∑ y ∈ 𝒟, f y) := fun a f ↦ by
    rw [prod_mul_distrib, prod_const, Real.exp_sum]
  -- the linear inequality of the exponents
  have hgeo := hK.linSize_le_of_activityCentre_subset hA.side_dvd hA.le_ratio hZ 𝒟 B hZ₀Z
  have hcard := hK.card_pairUnion_le 𝒟 B
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at hcard
  have hτ0 : 0 ≤ τ := by linarith [hr.nonneg]
  have hτd : τ * d ≤ τ * (1 / 2 * S + 15 * #𝒟 + 314 * #B + 3 * σ) :=
    mul_le_mul_of_nonneg_left hgeo hτ0
  have hτS : τ / 2 * S ≤ (4 / 5 * κ - ρD - 2 ^ 9 - 1) * S :=
    mul_le_mul_of_nonneg_right (by linarith [hr.half_add_le]) hS0
  have hτ𝒟 : 15 * τ * #𝒟 ≤ 19 * κ * #𝒟 := mul_le_mul_of_nonneg_right hr.fifteen_mul_le h𝒟0
  have hτB : 314 * τ * #B ≤ β * κ * #B := mul_le_mul_of_nonneg_right hr.bond_mul_le hB0
  have hτσ : 3 * τ * σ ≤ 4 * κ * σ := mul_le_mul_of_nonneg_right hr.three_mul_le hσ0
  have key : S + #(K.pairUnion 𝒟 B) + -(4 / 5 * κ * S) + -(4 * κ * σ) ≤
      -(τ * d) + #𝒟 * (19 * κ + 2 ^ 9) + -(ρD * S) + #B * (β * κ + 32) := by
    linarith
  -- the products as exponentials
  have hP : 0 ≤ Xsup * Kc * w ^ #B * (1 + c) ^ #𝒟 * e₁ ^ #𝒟 := by positivity
  calc _ ≤ Xsup * (Kc * w ^ #B * ∏ y ∈ 𝒟, (1 + c) * Real.exp (K.size y)) *
          Real.exp #(K.pairUnion 𝒟 B) *
          (∏ y ∈ 𝒟, e₁ * Real.exp (-(4 / 5 * κ * K.size y))) * Real.exp (-(4 * κ * σ)) := by
        gcongr with y hy
        · exact fun y _ ↦ by have := hs y; positivity
        · exact ActivitySumArith.factor_exp hc0 (hs y)
    _ = Xsup * Kc * w ^ #B * (1 + c) ^ #𝒟 * e₁ ^ #𝒟 *
          Real.exp (S + #(K.pairUnion 𝒟 B) + -(4 / 5 * κ * S) + -(4 * κ * σ)) := by
        rw [hprod, hprod, sum_neg_distrib, ← mul_sum, Real.exp_add, Real.exp_add, Real.exp_add]
        ring
    _ ≤ Xsup * Kc * w ^ #B * (1 + c) ^ #𝒟 * e₁ ^ #𝒟 *
          Real.exp (-(τ * d) + #𝒟 * (19 * κ + 2 ^ 9) + -(ρD * S) + #B * (β * κ + 32)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 key) hP
    _ = _ := by
        rw [hprod, prod_const, sum_neg_distrib, ← mul_sum, Real.exp_add, Real.exp_add,
          Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, mul_pow, mul_pow, mul_pow]
        ring

/-- **A term of `eq:activity-sum-terms` with the factor `e^{θ #(Z₀)}` against `e^{τ d}`** (Core,
the proof of `lem:activity-sum`, "(iii)"): for `θ ≥ 0`, the term of `activityBound_mul_exp_le`
times `e^{θ #(Z₀)}` (`FluctuationGeometry.activityTermBound`) is at most
`X_sup K e^{-τ d} Π_{Y ∈ 𝐃} e^{2⁹θ} w_θ(Y) Π_{b ∈ P} e^{32θ} w_P`, with the rate `ρ_D - 2⁹θ` of
`w_θ(Y)`. -/
theorem exp_mul_activityBound_mul_exp_le {θ : ℝ} (hθ : 0 ≤ θ) :
    K.activityTermBound θ κ E₀ εV M Xsup (K.activityPairWeight M Kc w) cA 𝒟 B *
        Real.exp (-(κ₁ * #(Z \ CubeGrid.activityCentre g G (K.pairUnion 𝒟 B)))) ≤
      Xsup * Kc * Real.exp (-((ρ + 2) * G.linSize Z)) *
        ((∏ y ∈ 𝒟, Real.exp (2 ^ 9 * θ) *
            activityDomainWeight M κ E₀ εV cA (ρD - 2 ^ 9 * θ) (K.size y)) *
          ∏ _b ∈ B, activityBondWeight β κ (Real.exp (32 * θ) * w)) := by
  have hwD := fun y ↦ activityDomainWeight_nonneg (M := M) (κ := κ) (E₀ := E₀) hεV.le hcA.le
    ρD (K.size y)
  have hwP := activityBondWeight_nonneg (β := β) (κ := κ) hw
  have hK𝔠 := FluctuationGeometry.activityPairWeight_nonneg (M := M) (𝒟 := 𝒟) (B := B)
    hA.isGridGeometry.size_nonneg hKc hw
  calc _ = Real.exp (θ * #(K.pairUnion 𝒟 B)) * (activityBound K 𝒟 (K.pairUnion 𝒟 B) κ E₀ εV M
          Xsup (K.activityPairWeight M Kc w 𝒟 B) cA *
          Real.exp (-(κ₁ * #(Z \ CubeGrid.activityCentre g G (K.pairUnion 𝒟 B))))) :=
        mul_assoc _ _ _
    _ ≤ ((∏ y ∈ 𝒟, Real.exp (2 ^ 9 * θ * (1 + K.size y))) * ∏ _b ∈ B, Real.exp (2 * θ)) *
          (Xsup * Kc * Real.exp (-((ρ + 2) * G.linSize Z)) *
            ((∏ y ∈ 𝒟, activityDomainWeight M κ E₀ εV cA ρD (K.size y)) *
              ∏ _b ∈ B, activityBondWeight β κ w)) :=
        mul_le_mul (hA.isGridGeometry.exp_mul_card_pairUnion_le hθ 𝒟 B)
          (activityBound_mul_exp_le hA hZ hZ₀Z hr hE₀ hεV hM hcA hX hKc hw)
          (mul_nonneg (activityBound_nonneg K 𝒟 _ hX hK𝔠 hcA.le hE₀.le hεV.le)
            (Real.exp_pos _).le) (by positivity)
    _ = Xsup * Kc * Real.exp (-((ρ + 2) * G.linSize Z)) *
        ((∏ y ∈ 𝒟, Real.exp (2 ^ 9 * θ * (1 + K.size y)) *
            activityDomainWeight M κ E₀ εV cA ρD (K.size y)) *
          ∏ _b ∈ B, Real.exp (2 * θ) * activityBondWeight β κ w) := by
        rw [prod_mul_distrib, prod_mul_distrib]
        ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (prod_congr rfl fun y _ ↦ ?_).le
          (prod_le_prod₀ (fun b _ ↦ by positivity) fun b _ ↦ ?_)
          (prod_nonneg fun b _ ↦ by positivity) (prod_nonneg fun y _ ↦ ?_)) (by positivity)
        · rw [mul_add, mul_one, Real.exp_add, mul_assoc, exp_mul_activityDomainWeight]
        · rw [mul_activityBondWeight]
          simp only [activityBondWeight]
          gcongr
          linarith
        · exact mul_nonneg (Real.exp_pos _).le
            (activityDomainWeight_nonneg hεV.le hcA.le _ _)

end Terms

/-- **The sum over the pairs, as a product** (Core, the proofs of `lem:activity-sum` and of
`lem:marked-activity`, "The sum": "expanding the product"): for nonnegative weights `f` and `g`,
the sum of `Π_{a ∈ 𝐃} f(a) Π_{b ∈ P} g(b)` over any set of pairs `(𝐃, P)` with `𝐃 ⊆ A` and
`P ⊆ C` is at most `Π_A (1 + f) Π_C (1 + g)`, the sum over all such pairs. -/
theorem sum_prod_mul_prod_le_prod_one_add {α β : Type*}
    {S : Finset (Finset α × Finset β)} {A : Finset α} {C : Finset β} {f : α → ℝ} {g : β → ℝ}
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ b, 0 ≤ g b) (hS : ∀ p ∈ S, p.1 ⊆ A ∧ p.2 ⊆ C) :
    ∑ p ∈ S, (∏ a ∈ p.1, f a) * ∏ b ∈ p.2, g b ≤
      (∏ a ∈ A, (1 + f a)) * ∏ b ∈ C, (1 + g b) := by
  classical
  calc ∑ p ∈ S, (∏ a ∈ p.1, f a) * ∏ b ∈ p.2, g b
      ≤ ∑ p ∈ A.powerset ×ˢ C.powerset, (∏ a ∈ p.1, f a) * ∏ b ∈ p.2, g b :=
        sum_le_sum_of_subset_of_nonneg (fun p hp ↦
          mem_product.2 ⟨mem_powerset.2 (hS p hp).1, mem_powerset.2 (hS p hp).2⟩)
          fun p _ _ ↦ mul_nonneg (prod_nonneg fun a _ ↦ hf a) (prod_nonneg fun b _ ↦ hg b)
    _ = _ := by rw [sum_product, prod_one_add, prod_one_add, sum_mul_sum]

/-- **The sum over the pairs, `(∅, ∅)` included** (Core, the proof of `lem:marked-activity`, "The
sum"): for nonnegative weights `f` and `g`, the sum of `Π_{a ∈ 𝐃} f(a) Π_{b ∈ P} g(b)` over pairs
`(𝐃, P)` with `𝐃 ⊆ A` and `P ⊆ C` is at most `Π_A (1 + f) Π_C (1 + g) ≤ e^W`,
`W = Σ_A f + Σ_C g`. -/
theorem sum_prod_mul_prod_le_exp {α β : Type*}
    {S : Finset (Finset α × Finset β)} {A : Finset α} {C : Finset β} {f : α → ℝ} {g : β → ℝ}
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ b, 0 ≤ g b) (hS : ∀ p ∈ S, p.1 ⊆ A ∧ p.2 ⊆ C) :
    ∑ p ∈ S, (∏ a ∈ p.1, f a) * ∏ b ∈ p.2, g b ≤ Real.exp (∑ a ∈ A, f a + ∑ b ∈ C, g b) := by
  rw [Real.exp_add]
  exact (sum_prod_mul_prod_le_prod_one_add hf hg hS).trans
    (mul_le_mul (Real.prod_one_add_le_exp_sum A hf) (Real.prod_one_add_le_exp_sum C hg)
      (prod_nonneg fun b _ ↦ by linarith [hg b]) (Real.exp_pos _).le)

/-- **The sum over the pairs** (Core, the proof of `lem:activity-sum`, "The sum"): for nonnegative
weights `f` and `g`, the sum of `Π_{a ∈ 𝐃} f(a) Π_{b ∈ P} g(b)` over pairs `(𝐃, P) ≠ (∅, ∅)` with
`𝐃 ⊆ A` and `P ⊆ C` is at most `Π_A (1 + f) Π_C (1 + g) - 1 ≤ W e^W`, `W = Σ_A f + Σ_C g`. -/
theorem sum_prod_mul_prod_le_mul_exp {α β : Type*}
    {S : Finset (Finset α × Finset β)} {A : Finset α} {C : Finset β} {f : α → ℝ} {g : β → ℝ}
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ b, 0 ≤ g b) (hS : ∀ p ∈ S, p.1 ⊆ A ∧ p.2 ⊆ C)
    (h0 : (∅, ∅) ∉ S) :
    ∑ p ∈ S, (∏ a ∈ p.1, f a) * ∏ b ∈ p.2, g b ≤
      (∑ a ∈ A, f a + ∑ b ∈ C, g b) * Real.exp (∑ a ∈ A, f a + ∑ b ∈ C, g b) := by
  classical
  have h := sum_prod_mul_prod_le_prod_one_add (S := insert (∅, ∅) S) hf hg
    (forall_mem_insert _ _ _ |>.2 ⟨⟨empty_subset _, empty_subset _⟩, hS⟩)
  rw [sum_insert h0, prod_empty, prod_empty, one_mul] at h
  have h' := ActivitySumArith.prod_sub_one_le (A.disjSum C) (Sum.elim f g) fun i ↦ i.rec hf hg
  simp only [prod_disjSum, sum_disjSum, Sum.elim_inl, Sum.elim_inr] at h'
  linarith [h'.1, h'.2]

/-! ### The weight `W` of a union of cubes -/

namespace FluctuationGeometry

variable {T ι 𝔊 : Type*} [Fintype T] [Fintype ι] {n : ℕ} [NeZero n]

/-- **The weight `W` of a union of cubes** (Core, the proofs of `lem:activity-sum` and of
`lem:marked-activity`, "The sum"): for weights `w(Y)` of the domains and `w_P(b)` of the bonds,
the sum of the weights of the domains `Y ⊆ Z` and of the bonds with both ends in `Z`, for a union
`Z` of cubes of the coarser grid `G` (`π_{n+1}`).  The sum over the pairs `(𝐃, P)` of `Z` of the
products of the weights is at most `e^W`
(`ActivityConditions.norm_activity_pairSum_le_mul_exp_weight`),
and `W ≤ (L⁴ c_dom c + 8(LM)⁴ w_P) #(Z)` (`IsDomainSummable.domainBondWeight_le`). -/
def domainBondWeight (g G : CubeGrid n) (K : FluctuationGeometry T ι 𝔊 g.Idx) (wY : ι → ℝ)
    (wP : T → ℝ) (Z : Finset G.Idx) : ℝ :=
  ∑ y with K.domainCubes y ⊆ CubeGrid.refine g G Z, wY y +
    ∑ b ∈ K.bondsIn (CubeGrid.refine g G Z), wP b

variable {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx} {wY : ι → ℝ} {wP : T → ℝ}

/-- `W` unfolded. -/
theorem domainBondWeight_eq (Z : Finset G.Idx) :
    K.domainBondWeight g G wY wP Z = ∑ y with K.domainCubes y ⊆ CubeGrid.refine g G Z, wY y +
      ∑ b ∈ K.bondsIn (CubeGrid.refine g G Z), wP b :=
  rfl

/-- `W ≥ 0` for nonnegative weights. -/
theorem domainBondWeight_nonneg (hwY : ∀ y, 0 ≤ wY y) (hwP : ∀ b, 0 ≤ wP b) (Z : Finset G.Idx) :
    0 ≤ K.domainBondWeight g G wY wP Z :=
  add_nonneg (sum_nonneg fun y _ ↦ hwY y) (sum_nonneg fun b _ ↦ hwP b)

/-- `W` is linear in the weights: the weights `c w(Y)` and `c w_P(b)` give `c W`. -/
theorem domainBondWeight_const_mul (c : ℝ) (Z : Finset G.Idx) :
    K.domainBondWeight g G (fun y ↦ c * wY y) (fun b ↦ c * wP b) Z =
      c * K.domainBondWeight g G wY wP Z := by
  simp only [domainBondWeight, ← mul_sum, mul_add]

end FluctuationGeometry

/-- **The weights of the domains and of the bonds in a union of cubes** (Core, the proofs of
`lem:activity-sum` and of `lem:marked-activity`, "The sum"): for a union `Z` of cubes of the
coarser grid `G` (`π_{n+1}`), the weights `c e^{-ρ d_n(Y)}` (`domainWeight`) of the domains `Y ⊆ Z`
and `w_P` of the bonds with both ends in `Z` sum to at most `(L⁴ c_dom c + 8(LM)⁴ w_P) #(Z)`
(`domainBondConstant`), `c, w_P ≥ 0`: `Z` is the union of `L⁴ #(Z)` cubes of `g` (`π_n`), which
carry at most `8 M⁴` bonds each, and `eq:domain-sum` at the rate `ρ` bounds the sum over the
domains through each of them by `c_dom`. -/
theorem FluctuationGeometry.IsDomainSummable.domainBondWeight_le {T ι 𝔊 : Type*}
    [Fintype T] [Fintype ι] {n : ℕ} [NeZero n] {g G : CubeGrid n}
    {K : FluctuationGeometry T ι 𝔊 g.Idx} {ρ cdom c M wP : ℝ} (hdom : K.IsDomainSummable ρ cdom)
    (hne : ∀ y, (K.domainCubes y).Nonempty) (hbond : K.IsBondBounded M) (hg : g.side ∣ G.side)
    (Z : Finset G.Idx) (hc : 0 ≤ c) (hwP : 0 ≤ wP) :
    K.domainBondWeight g G (fun y ↦ domainWeight c ρ (K.size y)) (fun _ ↦ wP) Z ≤
      domainBondConstant ((G.side / g.side : ℕ) : ℝ) M cdom c wP * #Z := by
  have hR : (#(CubeGrid.refine g G Z) : ℝ) = #Z * ((G.side / g.side : ℕ) : ℝ) ^ 4 := by
    exact_mod_cast CubeGrid.card_refine hg Z
  calc _ = c * ∑ y with K.domainCubes y ⊆ CubeGrid.refine g G Z, Real.exp (-(ρ * K.size y)) +
        #(K.bondsIn (CubeGrid.refine g G Z)) * wP := by
        simp only [FluctuationGeometry.domainBondWeight, domainWeight, ← mul_sum, sum_const,
          nsmul_eq_mul]
    _ ≤ c * (cdom * #(CubeGrid.refine g G Z)) + 8 * M ^ 4 * #(CubeGrid.refine g G Z) * wP :=
        add_le_add (mul_le_mul_of_nonneg_left (hdom.sum_filter_subset_le hne _) hc)
          (mul_le_mul_of_nonneg_right (hbond _) hwP)
    _ = _ := by
        rw [hR, domainBondConstant]
        ring

/-- **`W ≤ a ε_H(w) #(Z)`** (Core, the proof of `lem:activity-sum`, "The sum" and "(iii)"): the
weights `a w(Y)` of the domains `Y ⊆ Z`, `a ≥ 1`, and `w_P` of the bonds with both ends in `Z`, for
a union `Z` of cubes of the coarser grid `G` (`π_{n+1}`), sum to at most `a ε_H(w) #(Z)`
(`FluctuationGeometry.IsDomainSummable.domainBondWeight_le`).  The Core's (iii) takes
`a = e^{2⁹θ}`. -/
theorem sum_activityDomainWeight_add_le {T ι 𝔊 : Type*} [Fintype T] [Fintype ι] {n : ℕ}
    [NeZero n] {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx} {a β M κ ρ E₀ εV cA w : ℝ}
    (ha : 1 ≤ a) (hdom : K.IsDomainSummable ρ PolymerGrid.D7)
    (hne : ∀ y, (K.domainCubes y).Nonempty) (hbond : K.IsBondBounded M) (hg : g.side ∣ G.side)
    (Z : Finset G.Idx) (hεV : 0 ≤ εV) (hcA : 0 ≤ cA) (hw : 0 ≤ w) :
    K.domainBondWeight g G (fun y ↦ a * activityDomainWeight M κ E₀ εV cA ρ (K.size y))
        (fun _ ↦ activityBondWeight β κ w) Z ≤
      a * activitySumConstant β ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA w * #Z := by
  have he₁ := activityEpsOne_nonneg (M := M) (E₀ := E₀) hεV hcA
  have hwP := activityBondWeight_nonneg (β := β) (κ := κ) hw
  simp only [activityDomainWeight, mul_domainWeight]
  refine (hdom.domainBondWeight_le hne hbond hg Z (by positivity) hwP).trans
    (mul_le_mul_of_nonneg_right (domainBondConstant_mul_le ha hwP) (Nat.cast_nonneg _))

end CoreLean.WilsonLoop
