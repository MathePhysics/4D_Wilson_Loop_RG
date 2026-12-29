module

public import CoreLean.WilsonLoop.Core.ActivitySum
public import CoreLean.WilsonLoop.Core.MarkedActivityConstants
public import CoreLean.WilsonLoop.Core.MarkedActivityGeometry

/-!
# The bound of the activity of a marked polymer — the summation of `lem:marked-activity`

The Core's `lem:marked-activity` (`Continuum Limit Drafts/BALABAN_CORE.tex`) bounds the activity
`𝖧_{𝔊'}(M)` of a marked polymer `M` of `π_{n+1}` by
`‖𝒳_{𝔊'}‖_sup e^{(L⁴ + 1)#(D')} e^{15κ m_D} e^{-9/10 κ d_{n+1}(M; D')}`
(`eq:marked-activity-bound`), `D = D^#(𝔊')` with `m_D` components and `D'` the smallest union of
cubes of `π_{n+1}` which contains `D^{∼3}`.  Its proof uses of the terms `f_{𝐃,P}` their
holomorphy and the bound `eq:activity-term` only, as that of `lem:activity-sum`; this file proves
it once, for any family of terms `f̃_{𝐃,P}` holomorphic on the domains of `lem:activity-term` and
bounded there by `e^{θ #(Z₀)}` times the right side of `eq:activity-term-general`
(`IsBoundedActivityTermFamily`), with numbers `K_𝔠 ≤ K w^{#P}`.  The part "With a mean" is the
case `θ > 0`.

## Main definitions

* `FluctuationGeometry.markedCentre`: `D' = (D^#(𝔊'))'₀`.
* `FluctuationGeometry.markedActivityBound`: the right side of `eq:marked-activity-bound`, with
  the rate `θ` of the part "With a mean".

## Main statements

* `exp_mul_activityBound_mul_exp_le_marked`: a term of `eq:marked-activity-terms`, with the factor
  `e^{θ #(Z₀)}`, times `e^{τ d'}`, `0 ≤ τ ≤ 19/20 κ`, is at most
  `X_sup K e^{(1 + θ)L⁴ #(D') + 15κ m_D} Π_{Y ∈ 𝐃} w(Y) Π_{b ∈ P} w_P` (the Core's "The sum",
  first step).
* `sum_markedDomainWeight_add_le`: `W ≤ ε^θ_M #(M)`.
* `IsActivitySetting.norm_activity_pairSum_le_marked`: **the summation of `lem:marked-activity`**,
  `eq:marked-activity-bound` for any bounded family of terms, with and without a mean.

## Implementation notes

* **The data.**  The marks of the data are those of `𝔊'`: `D = D^#` is `K.markedUnion univ`, which
  every `Z₀ = Z₀(𝐃, P)` contains, and `D' = K.markedCentre g G univ`.  The setting is that
  of `lem:activity-sum` (`IsActivitySumSetting`: `L ≥ 49`, `κ ≥ 10κ₂`, `κ₁ = 4κ`), which is that
  of `lem:marked-activity`; the marked factors are allowed (no `IsEmpty 𝔊`), and the factor
  `‖𝒳_{𝔊'}‖_sup` is the bound `X_sup` of `IsActivitySetting.norm_marked_le`.
* **The components of `M` which miss `D'`: the patched "The sum".**  The Core's step
  `W ≤ #(D') + d'` applies `lem:contracted-geometry`(v) to each component of `M`, "which contains
  cubes of `D'`".  This holds for a marked polymer every set `D_G` of which with cubes in `M` lies
  in `M` (`FluctuationGeometry.IsProper.inter_activityCentre_nonempty`), as for the members of a
  family of marked polymers, but not for every marked polymer
  (`Cubes.not_forall_isMarkedPolymer_inter_biUnion_marksIn_nonempty`).  The summation here does
  not need it: every pair `(𝐃, P)` of the sum has a domain or a bond in each of the `m` components
  of `M` which miss `D'` (`FluctuationGeometry.IsConnected.card_filter_components_disjoint_le`),
  so the sum with the weights doubled, times `2^{-m}`, bounds it: it is at most `2^{-m} e^{2W}`.
  With `#(M) ≤ 81 #(D') + 324 d' + 81 m` (`CubeGrid.card_le_linSizeRel_add_card_components`,
  from `#(C) ≤ 81 + 324 d(C)` for a connected `C`) and `324 ε_M ≤ 1`,
  `2W ≤ ½ #(D') + 2d' + ½ m`, and `2^{-m} e^{m/2} ≤ 1`; the term bound is taken with
  `τ = 9/10 κ + 2 ≤ 19/20 κ` in the place of the Core's `9/10 κ + 1` to pay for `e^{2d'}`.  The
  bound is the Core's, with its constants, for every union `M` of cubes.
* **`(∅, ∅)`.**  With marked factors the pair `(∅, ∅)` may be one of the sum, and the sum over the
  pairs is bounded by `e^W` (`ActivityConditions.norm_activity_pairSum_le_mul_exp_weight`), not
  by `W e^W`.
* **Sharper intermediates.**  As in `lem:activity-sum`, the coefficient of a term is bounded by
  `e^{-κ₁ #σ}` and `#(Z₀ \ Y₀) ≤ 2 #P`; the statements keep the Core's constants.

## References

* Core, `lem:marked-activity`, `eq:marked-activity-bound`, `eq:marked-activity-terms`,
  `eq:marked-activity-geometry`, `lem:activity-term`, `eq:activity-term-general`,
  `lem:parameter-expansion`, `lem:cube-count`, `eq:domain-sum`, `lem:contracted-geometry`(v).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes

/-! ### The right side of `eq:marked-activity-bound` -/

namespace FluctuationGeometry

variable {T ι 𝔊 : Type*} {n : ℕ} [NeZero n] (g G : CubeGrid n)
  (K : FluctuationGeometry T ι 𝔊 g.Idx)

/-- **`D' = (D^#(𝔊'))'₀`** (Core, `lem:marked-activity`): the smallest union of cubes of `G`
(`π_{n+1}`) which contains `D^{∼3}`, for `D = D^#(𝔊')` the union of the sets `D_G`, `G ∈ 𝔊'`
(`CubeGrid.activityCentre`). -/
def markedCentre (s : Finset 𝔊) : Finset G.Idx :=
  CubeGrid.activityCentre g G (K.markedUnion s)

/-- **The right side of `eq:marked-activity-bound`** (Core, `lem:marked-activity`), with a
prefactor `X` and the rate `θ` of the part "With a mean":
`X e^{((1 + θ)L⁴ + 1)#(D')} e^{15κ m_D} e^{-9/10 κ d_{n+1}(Z; D')}`, for `D = D^#(𝔊')` with `m_D`
components, `D' = (D)'₀` (`markedCentre`) and `L` the ratio of the sides of `G` and `g`.  The
Core's bound is the case `θ = 0`, `X = ‖𝒳_{𝔊'}‖_sup`. -/
def markedActivityBound (s : Finset 𝔊) (θ κ X : ℝ) (Z : Finset G.Idx) : ℝ :=
  X * Real.exp (((1 + θ) * ((G.side / g.side : ℕ) : ℝ) ^ 4 + 1) * #(K.markedCentre g G s)) *
    Real.exp (15 * κ * #(components (K.markedUnion s))) *
    Real.exp (-(9 / 10 * κ * G.linSizeRel Z (K.markedCentre g G s)))

variable {g G K} {s : Finset 𝔊} {θ θ' κ X X' : ℝ} {Z : Finset G.Idx}

/-- The bound is nonnegative for `X ≥ 0`. -/
theorem markedActivityBound_nonneg (hX : 0 ≤ X) : 0 ≤ K.markedActivityBound g G s θ κ X Z := by
  unfold markedActivityBound
  positivity

/-- The bound is monotone in the prefactor `X ≥ 0` and in the rate `θ`. -/
theorem markedActivityBound_mono (hX : 0 ≤ X) (hXX' : X ≤ X') (hθ : θ ≤ θ') :
    K.markedActivityBound g G s θ κ X Z ≤ K.markedActivityBound g G s θ' κ X' Z := by
  unfold markedActivityBound
  gcongr
  exact hX.trans hXX'

end FluctuationGeometry

/-! ### A term of `eq:marked-activity-terms` against `e^{τ d'}` -/

section Terms

variable {T ι 𝔊 : Type*} [Fintype 𝔊] {n : ℕ} [NeZero n] {g G : CubeGrid n}
  {K : FluctuationGeometry T ι 𝔊 g.Idx} {κ κ₁ : ℝ} (hA : IsActivitySumSetting g G K κ κ₁)
  {Z : Finset G.Idx} {𝒟 : Finset ι} {B : Finset T}
  (hZ₀Z : CubeGrid.activityCentre g G (K.pairUnion 𝒟 B) ⊆ Z) {θ : ℝ} (hθ : 0 ≤ θ)
  {E₀ εV M Xsup Kc w cA : ℝ} (hE₀ : 0 < E₀) (hεV : 0 < εV) (hM : 0 < M) (hcA : 0 < cA)
  (hX : 0 ≤ Xsup) (hKc : 0 ≤ Kc) (hw : 0 ≤ w)
include hA hZ₀Z hθ hE₀ hεV hM hcA hX hKc hw

/-- **A term of `eq:marked-activity-terms` against `e^{τ d'}`** (Core, the proof of
`lem:marked-activity`, "The sum" and "With a mean"): in the setting of the lemma, for a union `M`
of cubes of `G` (`π_{n+1}`), a pair `(𝐃, P)` with `Z'₀ ⊆ M`, `Z₀ = Z₀(𝐃, P)`, `σ` the cubes of
`M \ Z'₀`, `D = D^#` with `m_D` components, `D' = (D)'₀`, `d' = d_{n+1}(M; D')` and `θ ≥ 0`, the
right side of `eq:activity-term-general` with `K_𝔠 = K w^{#P}`, times `e^{θ #(Z₀)}`
(`FluctuationGeometry.activityTermBound`) and the factor
`e^{-κ₁ #σ}` of `lem:parameter-expansion`, is at most
`X_sup K e^{(1 + θ)L⁴ #(D') + 15κ m_D} e^{-τ d'} Π_{Y ∈ 𝐃} w(Y) Π_{b ∈ P} w_P` for every
`0 ≤ τ ≤ 19/20 κ` (the Core: `τ = 9/10 κ + 1`; the patched summation takes `9/10 κ + 2`), with
the weights `w(Y)` of `markedDomainWeight` and `w_P = e^{390κ + 32 + 32θ} w`.  It combines
`eq:marked-activity-geometry` and the count `#(Z₀) ≤ 2⁹ Σ(1 + d_n(Y)) + L⁴ #(D') + 32 #P`. -/
theorem exp_mul_activityBound_mul_exp_le_marked {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ : τ ≤ 19 / 20 * κ) :
    K.activityTermBound θ κ E₀ εV M Xsup (fun _ B ↦ Kc * w ^ #B) cA 𝒟 B *
        Real.exp (-(κ₁ * #(Z \ CubeGrid.activityCentre g G (K.pairUnion 𝒟 B)))) ≤
      Xsup * Kc * Real.exp ((1 + θ) * ((G.side / g.side : ℕ) : ℝ) ^ 4 *
          #(K.markedCentre g G univ) + 15 * κ * #(components (K.markedUnion univ))) *
        Real.exp (-(τ * G.linSizeRel Z (K.markedCentre g G univ))) *
        ((∏ y ∈ 𝒟, markedDomainWeight θ M κ E₀ εV cA (K.size y)) *
          ∏ _b ∈ B, activityBondWeight 390 κ (Real.exp (32 * θ) * w)) := by
  have hK := hA.isGridGeometry
  unfold FluctuationGeometry.markedCentre
  rw [FluctuationGeometry.activityTermBound_eq,
    activityBound_eq_mul_prod K 𝒟 _ hE₀.ne' hεV.ne' hM.ne' hcA.ne', hA.κ₁_eq]
  simp only [markedDomainWeight, domainWeight, activityBondWeight]
  set N : ℝ := (#(K.pairUnion 𝒟 B) : ℝ)
  set σ : ℝ := (#(Z \ CubeGrid.activityCentre g G (K.pairUnion 𝒟 B)) : ℝ)
  set d := G.linSizeRel Z (CubeGrid.activityCentre g G (K.markedUnion univ))
  set nD : ℝ := (#(CubeGrid.activityCentre g G (K.markedUnion univ)) : ℝ)
  set mD : ℝ := (#(components (K.markedUnion univ)) : ℝ)
  set L : ℝ := ((G.side / g.side : ℕ) : ℝ)
  set S := ∑ y ∈ 𝒟, K.size y
  set e₁ := activityEpsOne M E₀ εV cA
  have he₁ : 0 ≤ e₁ := activityEpsOne_nonneg hεV.le hcA.le
  -- the products as exponentials
  have hprod₁ : ∏ y ∈ 𝒟, e₁ * Real.exp (-(4 / 5 * κ * K.size y)) =
      e₁ ^ #𝒟 * Real.exp (-(4 / 5 * κ * S)) := by
    rw [prod_mul_distrib, prod_const, ← Real.exp_sum, sum_neg_distrib, ← mul_sum]
  have hprod₂ : ∀ c r : ℝ, ∏ y ∈ 𝒟, e₁ * Real.exp c * Real.exp (-(r * K.size y)) =
      e₁ ^ #𝒟 * Real.exp (#𝒟 * c) * Real.exp (-(r * S)) := fun c r ↦ by
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, ← Real.exp_nat_mul,
      ← Real.exp_sum, sum_neg_distrib, ← mul_sum]
  have hprod₃ : ∀ a b : ℝ, ∏ _b ∈ B, Real.exp a * (Real.exp b * w) =
      w ^ #B * Real.exp (#B * a) * Real.exp (#B * b) := fun a b ↦ by
    rw [prod_const, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    ring
  rw [hprod₁, hprod₂, hprod₃]
  -- the linear inequality of the exponents
  have hκ0 : 0 ≤ κ := by linarith [hA.ten_kappa2_le, PolymerGrid.two_pow_ten_le_kappa2]
  have hτκ' : τ ≤ κ := by linarith
  have hS0 : 0 ≤ S := sum_nonneg fun y _ ↦ hK.size_nonneg y
  have hσ0 : 0 ≤ σ := Nat.cast_nonneg _
  have h𝒟0 : (0 : ℝ) ≤ #𝒟 := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ #B := Nat.cast_nonneg _
  have hmD0 : 0 ≤ mD := Nat.cast_nonneg _
  have hgeo := hK.linSizeRel_activityCentre_markedUnion_le hA.side_dvd hA.le_ratio 𝒟 B hZ₀Z
  have hcard := hK.card_pairUnion_le_add_card_activityCentre hA.side_dvd 𝒟 B
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at hcard
  have hτd := mul_le_mul_of_nonneg_left hgeo hτ₀
  have hθN := mul_le_mul_of_nonneg_left hcard hθ
  have hτS := mul_le_mul_of_nonneg_right hτ hS0
  have hτB := mul_le_mul_of_nonneg_right hτ hB0
  have hτ𝒟 := mul_le_mul_of_nonneg_right hτκ' h𝒟0
  have hτσ := mul_le_mul_of_nonneg_right hτκ' hσ0
  have hτm := mul_le_mul_of_nonneg_right hτκ' hmD0
  have hκB := mul_nonneg hκ0 hB0
  have hθB := mul_nonneg hθ hB0
  have hκσ := mul_nonneg hκ0 hσ0
  have key : θ * N + N + -(4 / 5 * κ * S) + -(4 * κ * σ) ≤
      (1 + θ) * L ^ 4 * nD + 15 * κ * mD + -(τ * d) + #𝒟 * (15 * κ + 2 ^ 9 + 2 ^ 9 * θ) +
        -((κ / 6 - 2 ^ 9 - 2 ^ 9 * θ) * S) + #B * (390 * κ + 32) + #B * (32 * θ) := by
    linarith
  have hA₀ : 0 ≤ Xsup * Kc * w ^ #B * e₁ ^ #𝒟 := by positivity
  calc _ = Xsup * Kc * w ^ #B * e₁ ^ #𝒟 *
        Real.exp (θ * N + N + -(4 / 5 * κ * S) + -(4 * κ * σ)) := by
        simp only [Real.exp_add]
        ring
    _ ≤ Xsup * Kc * w ^ #B * e₁ ^ #𝒟 * Real.exp ((1 + θ) * L ^ 4 * nD + 15 * κ * mD +
          -(τ * d) + #𝒟 * (15 * κ + 2 ^ 9 + 2 ^ 9 * θ) + -((κ / 6 - 2 ^ 9 - 2 ^ 9 * θ) * S) +
          #B * (390 * κ + 32) + #B * (32 * θ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 key) hA₀
    _ = _ := by
        simp only [Real.exp_add]
        ring

end Terms

/-! ### The weights of a marked polymer -/

/-- **`W ≤ ε^θ_M #(M)`** (Core, the proof of `lem:marked-activity`, "The sum" and "With a
mean"): the weights `w(Y)` (`markedDomainWeight`) of the domains `Y ⊆ M` and
`w_P = e^{390κ + 32 + 32θ} w` of the bonds with both ends in `M`, for a union `M` of cubes of the
coarser grid `G` (`π_{n+1}`), sum to at most `ε^θ_M #(M)`, by `eq:domain-sum` at the rate
`κ/6 - 2⁹ - 2⁹θ` of `w(Y)` summed over the `L⁴ #(M)` cubes of `π_n` in `M`, and the count
`N_M ≤ 8(LM)⁴ #(M)` of the bonds. -/
theorem sum_markedDomainWeight_add_le {T ι 𝔊 : Type*} [Fintype T] [Fintype ι] {n : ℕ}
    [NeZero n] {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx} {θ M κ E₀ εV cA w : ℝ}
    (hdom : K.IsDomainSummable (κ / 6 - 2 ^ 9 - 2 ^ 9 * θ) PolymerGrid.D7)
    (hne : ∀ y, (K.domainCubes y).Nonempty) (hbond : K.IsBondBounded M) (hg : g.side ∣ G.side)
    (Z : Finset G.Idx) (hεV : 0 ≤ εV) (hcA : 0 ≤ cA) (hw : 0 ≤ w) :
    K.domainBondWeight g G (fun y ↦ markedDomainWeight θ M κ E₀ εV cA (K.size y))
        (fun _ ↦ activityBondWeight 390 κ (Real.exp (32 * θ) * w)) Z ≤
      markedActivityConstant θ ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA w * #Z := by
  have := activityEpsOne_nonneg (M := M) (E₀ := E₀) hεV hcA
  exact hdom.domainBondWeight_le hne hbond hg Z (by positivity)
    (activityBondWeight_nonneg (by positivity))

/-! ### The summation -/

namespace IsActivitySetting

variable {T F P ι 𝔊 E' : Type*} {E : 𝔊 → Type*} [Fintype T] [DecidableEq T] [Fintype ι]
  [Fintype 𝔊] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, MeasurableSpace (E G)] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] [CompleteSpace E'] {n : ℕ} [NeZero n] {g G : CubeGrid n}
  {K : FluctuationGeometry T ι 𝔊 g.Idx} {D : FluctuationData T F P ι 𝔊 E}
  {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F} {𝓛 : Set P}
  {κ E₀ εV t κ₁ δI M Xsup cA CA θ : ℝ} {f : P → Finset ι → Finset T → (G.Idx → ℂ) → E'}
  {K𝔠 : Finset ι → Finset T → ℝ}
  (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
include hS

/-- **The summation of `lem:marked-activity`** (Core, the proof, "The terms", "The sum" and "With a
mean"): in the setting of `lem:activity-term`, in that of `lem:marked-activity`
(`IsActivitySumSetting`: `L ≥ 49`, `κ ≥ 10κ₂`, `κ₁ = 4κ`), let `θ ∈ [0, 1]` and let `f̃_{𝐃,P}` be
functions holomorphic in `(s, λ)` on the domains of `lem:activity-term` and bounded there by
`e^{θ #(Z₀)}` times the right side of `eq:activity-term-general` (`IsBoundedActivityTermFamily`)
with numbers `K_𝔠 ≤ K w^{#P}`, `K ≥ 0`, `w ≥ 0`.  Let `D = D^#` (`K.markedUnion univ`) with `m_D`
components and `D' = (D)'₀`.  If `324 ε^θ_M ≤ 1` (`markedActivityConstant`), the function `H̃(M)`
formed from them as `𝖧(M)` is formed from `f(Z₀; ·)` satisfies
`‖H̃(M)‖ ≤ X_sup K e^{((1 + θ)L⁴ + 1)#(D')} e^{15κ m_D} e^{-9/10 κ d_{n+1}(M; D')}`
for every union `M` of cubes of `π_{n+1}`.

With the data restricted to the marked factors of `𝔊' = 𝔊(M)`, `X_sup = ‖𝒳_{𝔊'}‖_sup` and the
terms of `lem:activity-term` (`θ = 0`, `K_𝔠 = (e^{-½γ₂r²})^{#P}`, `K = 1`), it is
`eq:marked-activity-bound` (`IsActivityTermConstants.norm_activity_restrictParamTerm_le_marked`,
`Core/MarkedActivityCases.lean`); with the terms of the data with a mean (`θ = C_m η_m² M⁴`) it is
the form "With a mean", for data whose marks are all those of `𝔊'`
(`IsMeanTermConstants.norm_activity_paramTerm_le_marked`) and for the marks `𝔊(M)`
(`IsMeanTermConstants.norm_activity_restrictParamTerm_le_marked`, through
`IsMeanActivitySetting.comapMarks`).

**The patched sum.**  The Core bounds the sum over the pairs by `e^W`, `W ≤ ε_M #(M)`, and
`#(M) ≤ 81 #(D') + 324 d'` by `lem:contracted-geometry`(v) on each component of `M`, "which
contains cubes of `D'`"; this fails for some marked polymers
(`Cubes.not_forall_isMarkedPolymer_inter_biUnion_marksIn_nonempty`).  Every pair has a domain or
a bond in each of the `m` components of `M` which miss `D'`
(`FluctuationGeometry.IsConnected.card_filter_components_disjoint_le`), so that doubling the
weights costs a factor `2^{-m}` on each term: the sum is at most `2^{-m} e^{2W}`, with
`#(M) ≤ 81 #(D') + 324 d' + 81 m` (`CubeGrid.card_le_linSizeRel_add_card_components`), and the
term bound is taken with `τ = 9/10 κ + 2 ≤ 19/20 κ` in the place of the Core's `9/10 κ + 1`.  The
Core's constants are kept.  The function is holomorphic in `λ`
(`IsActivitySetting.differentiableOn_activity_pairSum`). -/
theorem norm_activity_pairSum_le_marked (hA : IsActivitySumSetting g G K κ κ₁) (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ ≤ 1)
    (hf : IsBoundedActivityTermFamily g G K κ₁ 𝓛 f (K.activityTermBound θ κ E₀ εV M Xsup K𝔠 cA))
    {Kc w : ℝ} (hKc : 0 ≤ Kc) (hK𝔠 : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → K𝔠 𝒟 B ≤ Kc * w ^ #B)
    (hw : 0 ≤ w)
    (hε : 324 * markedActivityConstant θ ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA w ≤ 1)
    (Z : Finset G.Idx) {l : P} (hl : l ∈ 𝓛) :
    ‖activity g G (K.pairSum (f l)) Z‖ ≤ K.markedActivityBound g G univ θ κ (Xsup * Kc) Z := by
  classical
  simp only [FluctuationGeometry.markedActivityBound, FluctuationGeometry.markedCentre]
  -- the numbers
  have hK := hA.isGridGeometry
  have hX : 0 ≤ Xsup := hS.Xsup_nonneg hl
  have hw' : 0 ≤ Real.exp (32 * θ) * w := by positivity
  have hτ : 9 / 10 * κ + 2 ≤ 19 / 20 * κ := by
    linarith [hA.ten_kappa2_le, PolymerGrid.two_pow_ten_le_kappa2]
  have hτ₀ : 0 ≤ 9 / 10 * κ + 2 := by
    linarith [hA.ten_kappa2_le, PolymerGrid.two_pow_ten_le_kappa2]
  set D' := CubeGrid.activityCentre g G (K.markedUnion univ)
  set L : ℝ := ((G.side / g.side : ℕ) : ℝ)
  set d := G.linSizeRel Z D'
  set a := (1 + θ) * L ^ 4 * #D' + 15 * κ * #(components (K.markedUnion univ))
  set εM := markedActivityConstant θ L M κ E₀ εV cA w
  set m := #{C ∈ components Z | Disjoint C D'}
  -- the weights of the domains and of the bonds
  set wY : ι → ℝ := fun y ↦ markedDomainWeight θ M κ E₀ εV cA (K.size y)
  set wP : T → ℝ := fun _ ↦ activityBondWeight 390 κ (Real.exp (32 * θ) * w)
  have hwY : ∀ y, 0 ≤ wY y := fun y ↦ markedDomainWeight_nonneg hS.εV_pos.le hS.cA_pos.le _ _
  have hwP : ∀ b, 0 ≤ wP b := fun _ ↦ activityBondWeight_nonneg hw'
  set W := K.domainBondWeight g G wY wP Z
  -- "The sum", patched: each term against `e^{τ d'}`, `τ = 9/10 κ + 2`, and `2^{-m}` against the
  -- doubled weights of its domains and bonds, of which it has at least `m`
  have hH : ‖activity g G (K.pairSum (f l)) Z‖ ≤
      Xsup * Kc * Real.exp a * Real.exp (-((9 / 10 * κ + 2) * d)) * (2⁻¹ ^ m) *
        Real.exp (K.domainBondWeight g G (fun y ↦ 2 * wY y) (fun b ↦ 2 * wP b) Z) := by
    refine hS.norm_activity_pairSum_le_mul_exp_weight hf hl Z (by positivity)
      (fun y ↦ mul_nonneg zero_le_two (hwY y)) (fun b ↦ mul_nonneg zero_le_two (hwP b))
      fun 𝒟 B hB hpair ↦ ?_
    have hm : m ≤ #𝒟 + #B := hK.card_filter_components_disjoint_le hA.side_dvd
      hpair.activityCentre_subset fun C hC ↦ by
        obtain ⟨C', hC', hC'C⟩ := hpair.componentsMeet C hC
        obtain ⟨c, hc⟩ := nonempty_of_mem_components hC'
        exact ⟨c, mem_inter.2 ⟨hC'C hc, subset_of_mem_components hC' hc⟩⟩
    have h2 : (1 : ℝ) ≤ 2⁻¹ ^ m * (2 ^ #𝒟 * 2 ^ #B) := by
      rw [← pow_add, inv_pow, inv_mul_eq_div, one_le_div (by positivity)]
      exact pow_le_pow_right₀ one_le_two hm
    refine ((mul_le_mul_of_nonneg_right (FluctuationGeometry.activityTermBound_mono hX
      hS.cA_pos.le hS.E₀_pos.le hS.εV_pos.le (hK𝔠 _ _ hB)) (Real.exp_pos _).le).trans
      (exp_mul_activityBound_mul_exp_le_marked hA hpair.activityCentre_subset hθ₀ hS.E₀_pos
        hS.εV_pos hS.M_pos hS.cA_pos hX hKc hw hτ₀ hτ)).trans ?_
    have hprod : (∏ y ∈ 𝒟, 2 * wY y) * ∏ b ∈ B, 2 * wP b =
        (2 ^ #𝒟 * 2 ^ #B) * ((∏ y ∈ 𝒟, wY y) * ∏ b ∈ B, wP b) := by
      rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const]
      ring
    have hP : 0 ≤ (∏ y ∈ 𝒟, wY y) * ∏ b ∈ B, wP b :=
      mul_nonneg (prod_nonneg fun y _ ↦ hwY y) (prod_nonneg fun b _ ↦ hwP b)
    have hc : 0 ≤ Xsup * Kc * Real.exp a * Real.exp (-((9 / 10 * κ + 2) * d)) := by positivity
    rw [hprod]
    exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hP h2) hc).trans_eq (by ring)
  -- `W ≤ ε_M #(M)`, by `eq:domain-sum`
  have hW : W ≤ εM * #Z := sum_markedDomainWeight_add_le
    (hK.isDomainSummable (kappaC_le_markedDomainRate_sub hA.ten_kappa2_le hθ₁))
    hK.domainCubes_nonempty hS.isBondBounded hA.side_dvd Z hS.εV_pos.le hS.cA_pos.le hw
  -- `#(M) ≤ 81 #(D') + 324 d' + 81 m`, by `lem:contracted-geometry`(v)
  have hcount : (#Z : ℝ) ≤ 81 * #D' + 324 * d + 81 * m := by
    have h := CubeGrid.card_le_linSizeRel_add_card_components (g := G) Z D'
    have hD'Z : (#(D' ∩ Z) : ℝ) ≤ #D' := by exact_mod_cast card_le_card inter_subset_left
    linarith
  rw [FluctuationGeometry.domainBondWeight_const_mul] at hH
  have h := markedActivity_le_of_le_mul_exp (H := ‖activity g G (K.pairSum (f l)) Z‖) (a := a)
    (ρ := 9 / 10 * κ) (mul_nonneg hX hKc)
    (markedActivityConstant_nonneg hS.εV_pos.le hS.cA_pos.le hw) (Nat.cast_nonneg _)
    (CubeGrid.linSizeRel_nonneg Z D') hW hcount hε (hH.trans_eq (by ring))
  refine h.trans_eq ?_
  rw [show a + #D' = ((1 + θ) * L ^ 4 + 1) * #D' + 15 * κ * #(components (K.markedUnion univ))
    by simp only [a]; ring, Real.exp_add, ← mul_assoc]

end IsActivitySetting

end CoreLean.WilsonLoop
