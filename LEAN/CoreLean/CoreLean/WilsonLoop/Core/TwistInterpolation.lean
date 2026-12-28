module

public import CoreLean.CentralBond
public import CoreLean.WilsonLoop.Core.CellCentreDistance
public import CoreLean.WilsonLoop.Core.CellsOn
public import CoreLean.WilsonLoop.Core.LinfDist
public import CoreLean.WilsonLoop.Core.MembershipTwist
public import CoreLean.WilsonLoop.Core.PointTwist
public import CoreLean.WilsonLoop.Core.TwistBounds
public import CoreLean.WilsonLoop.Core.TwistProfile
public import CoreLean.WilsonLoop.GaugeGroup.LieSubspace

@[expose] public section

/-!
# A transformation with given values at points of a scale

`lem:twist-interpolation` (Core, `BALABAN_CORE.tex`): for a set `𝒜` of points of `T^{(m)}`, a gauge field `U` which is regular near the
points in local gauges `v_y`, and a function `σ` on `𝒜` with values in `𝔤^c`, the `0`-form

  `λ_σ(x) = Σ_{y ∈ 𝒜} χ_y(x) Ad_{v_y(x)⁻¹v_y(y)}σ(y)`

has the values `σ(y)` at the points, vanishes at the sites which are farther than `a_m/3` from the points, and
`a_m‖D_Uλ_σ‖ ≤ 2⁴‖σ(y)‖`, `a_m²‖∇_UD_Uλ_σ‖ ≤ 2⁸‖σ(y)‖` near `y` (`twistInterp_bounds`).

The Core has the constant `2⁷`. In the Core the formula of the gauge is used also at the bonds with one end outside `S_y`, where the gauge
is not given; here a plaquette with a corner outside `S_y` is treated separately: the values of `χ_y` at its other corners are at most
`(4R⁻¹)²`, `R = a_m/3a₀`, because `χ_y` vanishes to the second order at the boundary of `S_y`. This is the reason for `2⁸`.
-/

open Set NormedSpace
open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational PairConcrete LatticePaths RetainedGauge

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The adjoint action of a unitary exponential -/

/-- `‖Ad_{e^{iY'}}M - Ad_{e^{iY}}M‖ ≤ 2‖Y' - Y‖‖M‖` for Hermitean matrices. -/
lemma norm_Ad_herm_sub_le {Y Y' : Mat} (hY : Yᴴ = Y) (hY' : Y'ᴴ = Y') (M : Mat) :
    ‖Ad (expU (Complex.I • Y')) M - Ad (expU (Complex.I • Y)) M‖ ≤ 2 * ‖Y' - Y‖ * ‖M‖ := by
  have hu : ∀ {Z : Mat}, Zᴴ = Z → ‖exp (Complex.I • Z)‖ ≤ 1 := fun {Z} hZ => by
    have := CentralBond.norm_exp_isX Z hZ 1
    rw [one_smul] at this
    exact this.le
  have hn : ∀ {Z : Mat}, Zᴴ = Z → (-Z)ᴴ = -Z := fun {Z} hZ => by rw [Matrix.conjTranspose_neg, hZ]
  rw [Ad_expU, Ad_expU, ← smul_neg, ← smul_neg]
  have e : exp (Complex.I • Y') * M * exp (Complex.I • -Y') - exp (Complex.I • Y) * M * exp (Complex.I • -Y) =
      (exp (Complex.I • Y') - exp (Complex.I • Y)) * M * exp (Complex.I • -Y') +
        exp (Complex.I • Y) * M * (exp (Complex.I • -Y') - exp (Complex.I • -Y)) := by noncomm_ring
  have h1 := CentralBond.norm_exp_sub_exp_le Y' Y hY' hY
  have h2 := (CentralBond.norm_exp_sub_exp_le (-Y') (-Y) (hn hY') (hn hY)).trans_eq (by rw [neg_sub_neg, norm_sub_rev] : _ = ‖Y' - Y‖)
  have h0 := mul_nonneg (norm_nonneg (Y' - Y)) (norm_nonneg M)
  have k1 : ‖(exp (Complex.I • Y') - exp (Complex.I • Y)) * M * exp (Complex.I • -Y')‖ ≤ ‖Y' - Y‖ * ‖M‖ * 1 :=
    (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))) (hu (hn hY'))
      (norm_nonneg _) h0)
  have k2 : ‖exp (Complex.I • Y) * M * (exp (Complex.I • -Y') - exp (Complex.I • -Y))‖ ≤ 1 * ‖M‖ * ‖Y' - Y‖ :=
    (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hu hY) (norm_nonneg _))) h2
      (norm_nonneg _) (by positivity))
  rw [e]
  exact (norm_add_le _ _).trans (by linarith only [k1, k2])

section Interp

variable {S : SeqDom} {G : GaugeGroup N}

local notation "Fine" => Site (SequenceAverages.N0 S)

/-- The set `S_y` of the sites within the distance `a_m/3` of `y`. -/
def pointBox (S : SeqDom) (m : ℕ) (y : Site (SequenceAverages.N0 S)) : Set (Site (SequenceAverages.N0 S)) :=
  {x | ∀ κ, |(((x - y) κ).valMinAbs : ℝ)| ≤ (S.L : ℝ) ^ m / 3}

/-- **A regular gauge at a point**: on the bonds of `S_y`, `U^v = e^{ia₀A}` with `a_m‖A‖ ≤ 1` and `a_m²‖∇A‖ ≤ 1`. -/
structure PointGauge (G : GaugeGroup N) (S : SeqDom) (U : Config N (SequenceAverages.N0 S)) (m : ℕ) (y : Site (SequenceAverages.N0 S))
    (v : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A : Form1 N (SequenceAverages.N0 S)) : Prop where
  hv : ∀ x, v x ∈ G.carrier
  hA : ∀ ν x, A ν x ∈ G.lie
  eq : ∀ ν, ∀ x ∈ bondsOf (pointBox S m y) ν, U.gauge v ν x = expU (Complex.I • (aC S • A ν x))
  sup : ∀ ν, ∀ x ∈ bondsOf (pointBox S m y) ν, sp S.L S.k m * ‖A ν x‖ ≤ 1
  grad : ∀ μ ν x, PlaqIn (pointBox S m y) μ ν x → sp S.L S.k m ^ 2 * ‖dF S A μ ν x‖ ≤ 1

/-- The summand of a point `y`, for a value `M = σ(y)`. -/
def twistAt (m : ℕ) (y : Fine) (v : Fine → GLN) (M : Mat) (x : Fine) : Mat :=
  ((cutZ ((S.L : ℝ) ^ m / 3) (x - y) : ℝ) : ℂ) • Ad ((v x)⁻¹) (Ad (v y) M)

/-- **The `0`-form `λ_σ`.** -/
def twistInterp (m : ℕ) (𝒜 : Finset Fine) (v : Fine → Fine → GLN) (σ : Fine → Mat) (x : Fine) : Mat :=
  ∑ y ∈ 𝒜, twistAt m y (v y) (σ y) x

variable {m : ℕ} {y : Site (SequenceAverages.N0 S)} {v : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {A : Form1 N (SequenceAverages.N0 S)} {U : Config N (SequenceAverages.N0 S)}

omit [NeZero N] in
lemma coord_shift (x y : Fine) (μ κ : Fin 4) : (x + unit (SequenceAverages.N0 S) μ - y : Fine) κ = (x - y) κ + ((if κ = μ then 1 else 0 : ℤ) : ZMod (SequenceAverages.N0 S)) := by
  rw [Pi.sub_apply, Pi.add_apply, unit_eq_cast, Pi.sub_apply]; ring

/-- The norm of a summand. -/
theorem norm_twistAt (hv : ∀ x, v x ∈ G.carrier) (M : Mat) (x : Fine) :
    ‖twistAt m y v M x‖ = cutZ ((S.L : ℝ) ^ m / 3) (x - y) * ‖M‖ := by
  rw [twistAt, norm_smul, Complex.norm_real, Real.norm_of_nonneg (cutZ_nonneg _),
    SmallPlaquettes.norm_Ad_unitary G (G.carrier.inv_mem (hv x)), SmallPlaquettes.norm_Ad_unitary G (hv y)]

/-- The hypotheses on the scale: `12 < L^m`, and the torus is larger than two boxes. -/
structure ScaleRoom (S : SeqDom) (m : ℕ) : Prop where
  big : (12 : ℝ) < (S.L : ℝ) ^ m
  torus : 2 * ((S.L : ℝ) ^ m / 3 + 3) ≤ SequenceAverages.N0 S

namespace ScaleRoom

variable (h : ScaleRoom S m)
include h

lemma radius : 10 / 3 ≤ (S.L : ℝ) ^ m / 3 := by linarith only [h.big]

omit h in
lemma eps_eq : 1 / ((S.L : ℝ) ^ m / 3) = 3 * (1 / (S.L : ℝ) ^ m) := by rw [one_div_div]; ring

lemma q_mem : 0 ≤ 1 / (S.L : ℝ) ^ m ∧ 1 / (S.L : ℝ) ^ m ≤ 1 / 12 := by
  have h0 : (0 : ℝ) < (S.L : ℝ) ^ m := by linarith only [h.big]
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) h.big.le⟩

/-- **The cut-off at the sites next to one outside `S_y`.** -/
lemma cut_near {z₀ z : Fine} {κ : Fin 4} (h0 : (S.L : ℝ) ^ m / 3 < |(((z₀ - y) κ).valMinAbs : ℝ)|) {k : ℤ} {K : ℝ} (hk : |k| ≤ 2)
    (hK : |(k : ℝ)| ≤ K) (hz : (z - y) κ = (z₀ - y) κ + ((k : ℤ) : ZMod (SequenceAverages.N0 S))) :
    cutZ ((S.L : ℝ) ^ m / 3) (z - y) ≤ 36 * K ^ 2 * (1 / (S.L : ℝ) ^ m) ^ 2 := by
  refine (cutZ_near h.radius h.torus h0 hk hz).trans ?_
  rw [eps_eq]
  have h1 := h.q_mem.1
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK (by positivity)) (by norm_num)) 2).trans_eq ?_
  ring

end ScaleRoom

/-- The value of a summand transported along a bond of `S_y`, in the gauge `v`. -/
lemma Ad_twistAt_next (hg : PointGauge G S U m y v A) {ν : Fin 4} {x : Fine} (hx : x ∈ bondsOf (pointBox S m y) ν) (M : Mat) :
    Ad (U ν x) (twistAt m y v M (x + unit _ ν)) =
      Ad (v x)⁻¹ (((cutZ ((S.L : ℝ) ^ m / 3) (x + unit _ ν - y) : ℝ) : ℂ) • Ad (expU (Complex.I • (aC S • A ν x))) (Ad (v y) M)) := by
  have e : U ν x * (v (x + unit _ ν))⁻¹ = (v x)⁻¹ * U.gauge v ν x := by
    show _ = (v x)⁻¹ * (v x * U ν x * (v (x + unit _ ν))⁻¹)
    group
  rw [twistAt, Ad_smul, Ad_smul, ← hg.eq ν x hx, ← Ad_mul, e, Ad_mul]

omit [NeZero N] in
lemma twistAt_eq (M : Mat) (x : Fine) :
    twistAt m y v M x = Ad (v x)⁻¹ (((cutZ ((S.L : ℝ) ^ m / 3) (x - y) : ℝ) : ℂ) • Ad (v y) M) := (Ad_smul _ _ _).symm

lemma PointGauge.herm (hg : PointGauge G S U m y v A) (ν : Fin 4) (x : Fine) : (aC S • A ν x)ᴴ = aC S • A ν x := by
  rw [Matrix.conjTranspose_smul, (GaugeGroup.mem_lie_iff.1 (hg.hA ν x)).2]
  congr 1; exact Complex.conj_ofReal _

lemma PointGauge.small (hg : PointGauge G S U m y v A) {ν : Fin 4} {x : Fine} (hx : x ∈ bondsOf (pointBox S m y) ν) :
    ‖aC S • A ν x‖ ≤ 1 / (S.L : ℝ) ^ m := by
  have ha := a0_pos S
  have hL : (0 : ℝ) < (S.L : ℝ) ^ m := pow_pos (by exact_mod_cast S.Lpos) m
  have h1 := hg.sup ν x hx
  have e : sp S.L S.k m = a0 S * (S.L : ℝ) ^ m := by simp only [sp, a0]; ring
  rw [e] at h1
  rw [norm_real_smul ha.le, le_div_iff₀ hL]
  linarith only [h1]

lemma PointGauge.small_diff (hg : PointGauge G S U m y v A) {μ ν : Fin 4} {x : Fine} (hP : PlaqIn (pointBox S m y) μ ν x) :
    ‖aC S • A ν (x + unit _ μ) - aC S • A ν x‖ ≤ (1 / (S.L : ℝ) ^ m) ^ 2 := by
  have ha := a0_pos S
  have hL : (0 : ℝ) < (S.L : ℝ) ^ m := pow_pos (by exact_mod_cast S.Lpos) m
  have h1 := hg.grad μ ν x hP
  have e : sp S.L S.k m = a0 S * (S.L : ℝ) ^ m := by simp only [sp, a0]; ring
  have e2 : aC S • A ν (x + unit _ μ) - aC S • A ν x = aC S • (aC S • dF S A μ ν x) := by
    rw [dF, smul_inv_smul₀ (Complex.ofReal_ne_zero.2 ha.ne'), smul_sub]
  rw [e] at h1
  rw [e2, norm_real_smul ha.le, norm_real_smul ha.le, div_pow, one_pow, le_div_iff₀ (by positivity)]
  linarith only [h1]

/-- **The first covariant differences of a summand**: at most `10L^{-m}‖M‖` at every bond of the torus. -/
theorem norm_twistAt_diff_le (hr : ScaleRoom S m) (hU : ∀ μ x, U μ x ∈ G.carrier) (hg : PointGauge G S U m y v A) (M : Mat) (ν : Fin 4)
    (x : Fine) : ‖Ad (U ν x) (twistAt m y v M (x + unit _ ν)) - twistAt m y v M x‖ ≤ 10 * (1 / (S.L : ℝ) ^ m) * ‖M‖ := by
  obtain ⟨hq0, hq1⟩ := hr.q_mem
  set q := 1 / (S.L : ℝ) ^ m with hq
  have hM := norm_nonneg M
  have hqq : q ^ 2 ≤ 1 / 12 * q := by rw [sq]; exact mul_le_mul_of_nonneg_right hq1 hq0
  have hn : ∀ {z : Fine}, cutZ ((S.L : ℝ) ^ m / 3) (z - y) ≤ 36 * 1 ^ 2 * q ^ 2 → ‖twistAt m y v M z‖ ≤ 3 * q * ‖M‖ := fun h => by
    rw [norm_twistAt hg.hv]; exact mul_le_mul_of_nonneg_right (h.trans (by linarith only [hqq])) hM
  have hzero : ∀ {z : Fine} {κ : Fin 4}, (S.L : ℝ) ^ m / 3 < |(((z - y) κ).valMinAbs : ℝ)| → twistAt m y v M z = 0 := fun {z κ} h => by
    have h1 := hr.cut_near (z := z) h (k := 0) (K := 0) (by norm_num) (by norm_num) (by simp)
    rw [← norm_eq_zero, norm_twistAt hg.hv]
    exact le_antisymm (mul_nonpos_of_nonpos_of_nonneg (h1.trans_eq (by ring)) hM) (mul_nonneg (cutZ_nonneg _) hM)
  have hk : ∀ κ : Fin 4, |(if κ = ν then 1 else 0 : ℤ)| ≤ 2 ∧ |((if κ = ν then 1 else 0 : ℤ) : ℝ)| ≤ 1 := fun κ => by split_ifs <;> norm_num
  by_cases hx : x ∈ pointBox S m y
  · by_cases hx' : x + unit _ ν ∈ pointBox S m y
    · -- in the gauge of the point
      have h1 := cutZ_diff hr.radius hr.torus (x - y) ν
      rw [ScaleRoom.eps_eq, ← hq, sub_add_eq_add_sub] at h1
      have h2 := norm_Ad_herm_sub_le (Matrix.conjTranspose_zero) (hg.herm ν x) (Ad (v y) M)
      rw [sub_zero, SmallPlaquettes.norm_Ad_unitary G (hg.hv y), smul_zero, expU_zero, Ad_one] at h2
      have h3 := hg.small ⟨hx, hx'⟩
      rw [Ad_twistAt_next hg ⟨hx, hx'⟩, twistAt_eq, ← Ad_sub, SmallPlaquettes.norm_Ad_unitary G (G.carrier.inv_mem (hg.hv x))]
      set T := Ad (v y) M with hT
      set Y := Ad (expU (Complex.I • (aC S • A ν x))) T with hY
      have hYn : ‖Y‖ = ‖M‖ := by
        rw [hY, ← hg.eq ν x ⟨hx, hx'⟩]
        exact (SmallPlaquettes.norm_Ad_unitary G (G.carrier.mul_mem (G.carrier.mul_mem (hg.hv _) (hU _ _))
          (G.carrier.inv_mem (hg.hv _))) T).trans (SmallPlaquettes.norm_Ad_unitary G (hg.hv y) M)
      set c := cutZ ((S.L : ℝ) ^ m / 3) (x - y) with hc
      set c' := cutZ ((S.L : ℝ) ^ m / 3) (x + unit _ ν - y) with hc'
      have e : ((c' : ℝ) : ℂ) • Y - ((c : ℝ) : ℂ) • T = ((c' - c : ℝ) : ℂ) • Y + ((c : ℝ) : ℂ) • (Y - T) := by
        rw [Complex.ofReal_sub, sub_smul, smul_sub]; abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (cutZ_nonneg _), hYn]
      have k1 := mul_le_mul_of_nonneg_right h1 hM
      have k2 := mul_le_mul (cutZ_le_one (R := (S.L : ℝ) ^ m / 3) (x - y)) h2 (norm_nonneg _) zero_le_one
      have k3 := mul_le_mul_of_nonneg_right h3 hM
      have k4 := mul_nonneg hq0 hM
      linarith only [k1, k2, k3, k4]
    · obtain ⟨κ, hκ⟩ := not_forall.1 hx'
      have h1 := hr.cut_near (z := x) (not_le.1 hκ) (k := -(if κ = ν then 1 else 0)) (K := 1) (by rw [abs_neg]; exact (hk κ).1)
        (by rw [Int.cast_neg, abs_neg]; exact (hk κ).2) (by rw [coord_shift]; push_cast; ring)
      rw [hzero (not_le.1 hκ), show Ad (U ν x) 0 = 0 from map_zero (RelativeAverage.AdL (U ν x)), zero_sub, norm_neg]
      exact (hn h1).trans (by linarith only [mul_nonneg hq0 hM])
  · obtain ⟨κ, hκ⟩ := not_forall.1 hx
    have h1 := hr.cut_near (z := x + unit _ ν) (not_le.1 hκ) (k := if κ = ν then 1 else 0) (K := 1) (hk κ).1 (hk κ).2 (coord_shift _ _ _ _)
    rw [hzero (not_le.1 hκ), sub_zero, SmallPlaquettes.norm_Ad_unitary G (hU ν x)]
    exact (hn h1).trans (by linarith only [mul_nonneg hq0 hM])

/-- **The second covariant differences of a summand**: at most `2⁸L^{-2m}‖M‖`. -/
theorem norm_twistAt_second_le (hr : ScaleRoom S m) (hU : ∀ μ x, U μ x ∈ G.carrier) (hg : PointGauge G S U m y v A) (M : Mat)
    (μ ν : Fin 4) (x : Fine) :
    ‖Ad (U μ x) (Ad (U ν (x + unit _ μ)) (twistAt m y v M (x + unit _ μ + unit _ ν)) - twistAt m y v M (x + unit _ μ)) -
      (Ad (U ν x) (twistAt m y v M (x + unit _ ν)) - twistAt m y v M x)‖ ≤ 2 ^ 8 * (1 / (S.L : ℝ) ^ m) ^ 2 * ‖M‖ := by
  obtain ⟨hq0, hq1⟩ := hr.q_mem
  set q := 1 / (S.L : ℝ) ^ m with hq
  have hM := norm_nonneg M
  have hqM := mul_nonneg (sq_nonneg q) hM
  have hadn : ∀ ρ z (F : Mat), ‖Ad (U ρ z) F‖ = ‖F‖ := fun ρ z F => SmallPlaquettes.norm_Ad_unitary G (hU ρ z) F
  by_cases hin : x ∈ pointBox S m y ∧ x + unit _ μ ∈ pointBox S m y ∧ x + unit _ ν ∈ pointBox S m y ∧
      x + unit _ μ + unit _ ν ∈ pointBox S m y
  · -- the plaquette lies in `S_y`: the gauge of the point
    obtain ⟨x0, x1, x2, x3⟩ := hin
    have b1 : x ∈ bondsOf (pointBox S m y) ν := ⟨x0, x2⟩
    have b2 : x ∈ bondsOf (pointBox S m y) μ := ⟨x0, x1⟩
    have b3 : x + unit _ μ ∈ bondsOf (pointBox S m y) ν := ⟨x1, x3⟩
    set T := Ad (v y) M with hT
    have hTn : ‖T‖ = ‖M‖ := SmallPlaquettes.norm_Ad_unitary G (hg.hv y) M
    set c := cutZ ((S.L : ℝ) ^ m / 3) (x - y) with hc
    set c₁ := cutZ ((S.L : ℝ) ^ m / 3) (x + unit _ μ - y) with hc₁
    set c₂ := cutZ ((S.L : ℝ) ^ m / 3) (x + unit _ ν - y) with hc₂
    set c₃ := cutZ ((S.L : ℝ) ^ m / 3) (x + unit _ μ + unit _ ν - y) with hc₃
    set Y := Ad (expU (Complex.I • (aC S • A ν x))) T with hY
    set Y' := Ad (expU (Complex.I • (aC S • A ν (x + unit _ μ)))) T with hY'
    set P := ((c₂ : ℝ) : ℂ) • Y - ((c : ℝ) : ℂ) • T with hP
    set P' := ((c₃ : ℝ) : ℂ) • Y' - ((c₁ : ℝ) : ℂ) • T with hP'
    -- the expression in the gauge
    have e1 : Ad (U ν x) (twistAt m y v M (x + unit _ ν)) - twistAt m y v M x = Ad (v x)⁻¹ P := by
      rw [Ad_twistAt_next hg b1, twistAt_eq, ← Ad_sub]
    have e2 : Ad (U ν (x + unit _ μ)) (twistAt m y v M (x + unit _ μ + unit _ ν)) - twistAt m y v M (x + unit _ μ) =
        Ad (v (x + unit _ μ))⁻¹ P' := by
      rw [Ad_twistAt_next hg b3, twistAt_eq, ← Ad_sub]
    have e3 : Ad (U μ x) (Ad (v (x + unit _ μ))⁻¹ P') = Ad (v x)⁻¹ (Ad (expU (Complex.I • (aC S • A μ x))) P') := by
      rw [← hg.eq μ x b2, ← Ad_mul, ← Ad_mul]
      congr 1
      show _ = (v x)⁻¹ * (v x * U μ x * (v (x + unit _ μ))⁻¹)
      group
    rw [e1, e2, e3, ← Ad_sub, SmallPlaquettes.norm_Ad_unitary G (G.carrier.inv_mem (hg.hv x))]
    have hid : ∀ ρ z, z ∈ bondsOf (pointBox S m y) ρ → ∀ F : Mat, ‖Ad (expU (Complex.I • (aC S • A ρ z))) F - F‖ ≤ 2 * q * ‖F‖ :=
      fun ρ z hz F => by
        have h2 := norm_Ad_herm_sub_le (Matrix.conjTranspose_zero) (hg.herm ρ z) F
        rw [sub_zero, smul_zero, expU_zero, Ad_one] at h2
        exact h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hg.small hz) (by norm_num)) (norm_nonneg _))
    have hun : ∀ ρ z, z ∈ bondsOf (pointBox S m y) ρ → ∀ F : Mat, ‖Ad (expU (Complex.I • (aC S • A ρ z))) F‖ = ‖F‖ := fun ρ z hz F => by
      rw [← hg.eq ρ z hz]
      exact SmallPlaquettes.norm_Ad_unitary G (G.carrier.mul_mem (G.carrier.mul_mem (hg.hv _) (hU _ _)) (G.carrier.inv_mem (hg.hv _))) F
    have d1 : ∀ z ρ, |cutZ ((S.L : ℝ) ^ m / 3) (z + unit _ ρ - y) - cutZ ((S.L : ℝ) ^ m / 3) (z - y)| ≤ 39 / 5 * q := fun z ρ => by
      have h1 := cutZ_diff hr.radius hr.torus (z - y) ρ
      rw [ScaleRoom.eps_eq, ← hq, sub_add_eq_add_sub] at h1
      exact h1.trans_eq (by ring)
    have d2 : |c₃ - c₁ - c₂ + c| ≤ 81 * q ^ 2 := by
      have h1 := cutZ_second hr.radius hr.torus (x - y) μ ν
      have hs : ∀ (z : Fine) ρ, z - y + unit _ ρ = z + unit _ ρ - y := fun z ρ => sub_add_eq_add_sub _ _ _
      rw [ScaleRoom.eps_eq, ← hq, hs, hs, hs] at h1
      exact h1.trans (le_of_eq (by ring))
    have hnr : ∀ (t : ℝ) (F : Mat), ‖((t : ℝ) : ℂ) • F‖ = |t| * ‖F‖ := fun t F => by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hc1 : ∀ z : Fine, |cutZ ((S.L : ℝ) ^ m / 3) z| ≤ 1 := fun z => by rw [abs_of_nonneg (cutZ_nonneg _)]; exact cutZ_le_one _
    -- the first differences
    have hP'n : ‖P'‖ ≤ 49 / 5 * q * ‖M‖ := by
      have e : P' = ((c₃ - c₁ : ℝ) : ℂ) • Y' + ((c₁ : ℝ) : ℂ) • (Y' - T) := by
        rw [hP', Complex.ofReal_sub, sub_smul, smul_sub]; abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [hnr, hnr, hun _ _ b3, hTn]
      have k1 := mul_le_mul_of_nonneg_right (d1 (x + unit _ μ) ν) hM
      have k2 := mul_le_mul (hc1 (x + unit _ μ - y)) (hid _ _ b3 T) (norm_nonneg _) zero_le_one
      rw [hTn] at k2
      linarith only [k1, k2]
    -- the second difference
    have hPP : ‖P' - P‖ ≤ 81 * q ^ 2 * ‖M‖ + 39 / 5 * q * (2 * q * ‖M‖) + 2 * q ^ 2 * ‖M‖ := by
      have e : P' - P = ((c₃ - c₁ - c₂ + c : ℝ) : ℂ) • Y' + ((c₁ - c : ℝ) : ℂ) • (Y' - T) + ((c₂ : ℝ) : ℂ) • (Y' - Y) := by
        rw [hP', hP]; simp only [Complex.ofReal_sub, Complex.ofReal_add, sub_smul, add_smul, smul_sub]; abel
      have h3 := norm_Ad_herm_sub_le (hg.herm ν x) (hg.herm ν (x + unit _ μ)) T
      rw [e]
      refine (norm_add₃_le).trans ?_
      rw [hnr, hnr, hnr, hun _ _ b3, hTn]
      have k1 := mul_le_mul_of_nonneg_right d2 hM
      have k2 := mul_le_mul (d1 x μ) (hid _ _ b3 T) (norm_nonneg _) (by positivity)
      have k3 := mul_le_mul (hc1 (x + unit _ ν - y)) h3 (norm_nonneg _) zero_le_one
      have k4 := mul_le_mul_of_nonneg_right (hg.small_diff ⟨x0, x1, x2, x3⟩) hM
      rw [hTn] at k2 k3
      linarith only [k1, k2, k3, k4]
    have h4 := norm_add_le (Ad (expU (Complex.I • (aC S • A μ x))) P' - P') (P' - P)
    rw [sub_add_sub_cancel] at h4
    have h5 := (hid _ _ b2 P').trans (mul_le_mul_of_nonneg_left hP'n (by positivity))
    linarith only [h4, h5, hPP, hqM]
  · -- a corner lies outside `S_y`: the values at the others are small
    have hn : ∀ {z : Fine} {K : ℝ}, cutZ ((S.L : ℝ) ^ m / 3) (z - y) ≤ 36 * K ^ 2 * q ^ 2 → ‖twistAt m y v M z‖ ≤ 36 * K ^ 2 * (q ^ 2 * ‖M‖) :=
      fun h => by rw [norm_twistAt hg.hv, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h hM
    have hout : ∀ {z₀ : Fine}, z₀ ∉ pointBox S m y → ∀ {z : Fine} (k : Fin 4 → ℤ) (K : ℝ),
        (∀ κ, |k κ| ≤ 2 ∧ |((k κ : ℤ) : ℝ)| ≤ K) → (∀ κ, (z - y) κ = (z₀ - y) κ + ((k κ : ℤ) : ZMod (SequenceAverages.N0 S))) →
        ‖twistAt m y v M z‖ ≤ 36 * K ^ 2 * (q ^ 2 * ‖M‖) := fun {z₀} hz₀ {z} k K hk hz => by
      obtain ⟨κ, hκ⟩ := not_forall.1 hz₀
      exact hn (hr.cut_near (not_le.1 hκ) (hk κ).1 (hk κ).2 (hz κ))
    have htot : ∀ {a b c d t : ℝ}, ‖twistAt m y v M x‖ ≤ a * t → ‖twistAt m y v M (x + unit _ μ)‖ ≤ b * t →
        ‖twistAt m y v M (x + unit _ ν)‖ ≤ c * t → ‖twistAt m y v M (x + unit _ μ + unit _ ν)‖ ≤ d * t →
        ‖Ad (U μ x) (Ad (U ν (x + unit _ μ)) (twistAt m y v M (x + unit _ μ + unit _ ν)) - twistAt m y v M (x + unit _ μ)) -
          (Ad (U ν x) (twistAt m y v M (x + unit _ ν)) - twistAt m y v M x)‖ ≤ (a + b + c + d) * t := fun {a b c d t} h0 h1 h2 h3 => by
      refine (norm_sub_le _ _).trans ?_
      rw [hadn]
      have k1 := norm_sub_le (Ad (U ν (x + unit _ μ)) (twistAt m y v M (x + unit _ μ + unit _ ν))) (twistAt m y v M (x + unit _ μ))
      have k2 := norm_sub_le (Ad (U ν x) (twistAt m y v M (x + unit _ ν))) (twistAt m y v M x)
      rw [hadn] at k1 k2
      linarith only [k1, k2, h0, h1, h2, h3]
    let δ : Fin 4 → Fin 4 → ℤ := fun ρ κ => if κ = ρ then 1 else 0
    have hδ : ∀ ρ κ, δ ρ κ = 0 ∨ δ ρ κ = 1 := fun ρ κ => by by_cases h : κ = ρ <;> simp [δ, h]
    have hc1 : ∀ ρ (z : Fine) κ, (z + unit (SequenceAverages.N0 S) ρ - y : Fine) κ = (z - y) κ + ((δ ρ κ : ℤ) : ZMod _) := fun ρ z κ => coord_shift z y ρ κ
    have hfin : ∀ {t : ℝ}, t ≤ 216 * (q ^ 2 * ‖M‖) → t ≤ 2 ^ 8 * q ^ 2 * ‖M‖ := fun h => h.trans (by linarith only [hqM])
    refine hfin ?_
    by_cases h0 : x ∈ pointBox S m y
    · by_cases h1 : x + unit _ μ ∈ pointBox S m y
      · by_cases h2 : x + unit _ ν ∈ pointBox S m y
        · have h3 : x + unit _ μ + unit _ ν ∉ pointBox S m y := fun h3 => hin ⟨h0, h1, h2, h3⟩
          refine (htot (hout h3 (fun κ => -(δ μ κ + δ ν κ)) 2 ?_ fun κ => ?_) (hout h3 (fun κ => -δ ν κ) 1 ?_ fun κ => ?_)
            (hout h3 (fun κ => -δ μ κ) 1 ?_ fun κ => ?_) (hout h3 (fun _ => 0) 0 (by simp) fun κ => by simp)).trans_eq (by ring)
          · intro κ; rcases hδ μ κ with h | h <;> rcases hδ ν κ with h' | h' <;> norm_num [h, h']
          · simp only [hc1]; push_cast; ring
          · intro κ; rcases hδ ν κ with h | h <;> norm_num [h]
          · simp only [hc1]; push_cast; ring
          · intro κ; rcases hδ μ κ with h | h <;> norm_num [h]
          · simp only [hc1]; push_cast; ring
        · refine (htot (hout h2 (fun κ => -δ ν κ) 1 ?_ fun κ => ?_) (hout h2 (fun κ => δ μ κ - δ ν κ) 1 ?_ fun κ => ?_)
            (hout h2 (fun _ => 0) 0 (by simp) fun κ => by simp) (hout h2 (fun κ => δ μ κ) 1 ?_ fun κ => ?_)).trans ?_
          · intro κ; rcases hδ ν κ with h | h <;> norm_num [h]
          · simp only [hc1]; push_cast; ring
          · intro κ; rcases hδ μ κ with h | h <;> rcases hδ ν κ with h' | h' <;> norm_num [h, h']
          · simp only [hc1]; push_cast; ring
          · intro κ; rcases hδ μ κ with h | h <;> norm_num [h]
          · simp only [hc1]; push_cast; ring
          · linarith only [hqM]
      · refine (htot (hout h1 (fun κ => -δ μ κ) 1 ?_ fun κ => ?_) (hout h1 (fun _ => 0) 0 (by simp) fun κ => by simp)
          (hout h1 (fun κ => δ ν κ - δ μ κ) 1 ?_ fun κ => ?_) (hout h1 (fun κ => δ ν κ) 1 ?_ fun κ => ?_)).trans ?_
        · intro κ; rcases hδ μ κ with h | h <;> norm_num [h]
        · simp only [hc1]; push_cast; ring
        · intro κ; rcases hδ μ κ with h | h <;> rcases hδ ν κ with h' | h' <;> norm_num [h, h']
        · simp only [hc1]; push_cast; ring
        · intro κ; rcases hδ ν κ with h | h <;> norm_num [h]
        · exact hc1 _ _ _
        · linarith only [hqM]
    · refine (htot (hout h0 (fun _ => 0) 0 (by simp) fun κ => by simp) (hout h0 (fun κ => δ μ κ) 1 ?_ fun κ => ?_)
        (hout h0 (fun κ => δ ν κ) 1 ?_ fun κ => ?_) (hout h0 (fun κ => δ μ κ + δ ν κ) 2 ?_ fun κ => ?_)).trans_eq (by ring)
      · intro κ; rcases hδ μ κ with h | h <;> norm_num [h]
      · exact hc1 _ _ _
      · intro κ; rcases hδ ν κ with h | h <;> norm_num [h]
      · exact hc1 _ _ _
      · intro κ; rcases hδ μ κ with h | h <;> rcases hδ ν κ with h' | h' <;> norm_num [h, h']
      · simp only [hc1]; push_cast; ring

/-! ### The interpolating form -/

/-- **The points of a scale**: two different points of `𝒜` differ by at least `a_m` in a coordinate. -/
def ScalePoints (S : SeqDom) (m : ℕ) (𝒜 : Finset (Site (SequenceAverages.N0 S))) : Prop :=
  ∀ y ∈ 𝒜, ∀ y' ∈ 𝒜, y ≠ y' → ∃ κ, (S.L : ℝ) ^ m ≤ |(((y - y') κ).valMinAbs : ℝ)|

lemma abs_valMinAbs_add_le {n : ℕ} (a b : ZMod n) : |((a + b).valMinAbs : ℝ)| ≤ |(a.valMinAbs : ℝ)| + |(b.valMinAbs : ℝ)| := by
  have h1 := (ZMod.natAbs_valMinAbs_add_le a b).trans (Int.natAbs_add_le _ _)
  have h2 : (((a + b).valMinAbs.natAbs : ℕ) : ℝ) ≤ a.valMinAbs.natAbs + b.valMinAbs.natAbs := by exact_mod_cast h1
  simpa only [Nat.cast_natAbs, Int.cast_abs] using h2

omit [NeZero N] in
/-- A summand vanishes at the sites which are reached from `x` by at most two bonds, if `x` is far from its point. -/
lemma twistAt_eq_zero (hr : ScaleRoom S m) {x : Fine} {κ : Fin 4} (h : (S.L : ℝ) ^ m / 3 + 2 < |(((x - y) κ).valMinAbs : ℝ)|) (M : Mat) {z : Fine}
    {k : ℤ} (hk : |k| ≤ 2) (hz : (z - y) κ = (x - y) κ + ((k : ℤ) : ZMod (SequenceAverages.N0 S))) : twistAt m y v M z = 0 := by
  have hR0 : 0 < (S.L : ℝ) ^ m / 3 := by have := hr.radius; linarith only [this]
  have h0 : cutZ ((S.L : ℝ) ^ m / 3) (z - y) = 0 := by
    refine le_antisymm ((cutZ_le_cut1 _ κ).trans_eq ?_) (cutZ_nonneg _)
    rw [hz, cut1_add hR0 hr.torus _ hk]
    refine profH_eq_zero ?_
    rw [abs_div, abs_of_pos hR0, le_div_iff₀ hR0, one_mul]
    have h1 := abs_sub_abs_le_abs_sub (((x - y) κ).valMinAbs : ℝ) ((((x - y) κ).valMinAbs : ℝ) + k)
    rw [sub_add_cancel_left, abs_neg] at h1
    have h2 : |(k : ℝ)| ≤ 2 := by exact_mod_cast hk
    push_cast
    linarith only [h, h1, h2]
  rw [twistAt, h0, Complex.ofReal_zero, zero_smul]

/-- **`lem:twist-interpolation`, the values**: `λ_σ(y) = σ(y)`. -/
theorem twistInterp_apply (hr : ScaleRoom S m) {𝒜 : Finset Fine} (h𝒜 : ScalePoints S m 𝒜) {v : Fine → Fine → GLN} (σ : Fine → Mat) {y : Fine}
    (hy : y ∈ 𝒜) : twistInterp m 𝒜 v σ y = σ y := by
  rw [twistInterp, Finset.sum_eq_single_of_mem y hy fun y' hy' hne => ?_]
  · rw [twistAt, sub_self, cutZ_zero, Complex.ofReal_one, one_smul, ← Ad_mul, inv_mul_cancel, Ad_one]
  · obtain ⟨κ, hκ⟩ := h𝒜 y hy y' hy' hne.symm
    exact twistAt_eq_zero hr (lt_of_lt_of_le (by have := hr.big; linarith only [this]) hκ) _ (k := 0) (by norm_num) (by simp)

omit [NeZero N] in
/-- `λ_σ` is linear in `σ` over the complex numbers. -/
theorem twistInterp_linear (𝒜 : Finset Fine) (v : Fine → Fine → GLN) (c : ℂ) (σ σ' : Fine → Mat) :
    twistInterp m 𝒜 v (fun y => c • σ y + σ' y) = fun x => c • twistInterp m 𝒜 v σ x + twistInterp m 𝒜 v σ' x := by
  funext x
  simp only [twistInterp, twistAt, Ad_add, Ad_smul, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun y _ => smul_comm _ _ _

/-- **The values of `λ_σ`** lie in `𝔤^c`, and in `𝔤` if those of `σ` do. -/
theorem twistInterp_mem (hG : G.LieInput) {𝒜 : Finset Fine} {v : Fine → Fine → GLN} (hv : ∀ y ∈ 𝒜, ∀ x, v y x ∈ G.carrier) {σ : Fine → Mat} (x : Fine) :
    ((∀ y ∈ 𝒜, σ y ∈ G.lieC) → twistInterp m 𝒜 v σ x ∈ G.lieC) ∧ ((∀ y ∈ 𝒜, σ y ∈ G.lie) → twistInterp m 𝒜 v σ x ∈ G.lie) := by
  have h1 : (∀ y ∈ 𝒜, σ y ∈ G.lieC) → twistInterp m 𝒜 v σ x ∈ G.lieC := fun h => (G.lieCSubmodule hG).sum_mem fun y hy =>
    (G.lieCSubmodule hG).smul_mem _ (GaugeGroup.Ad_mem_lieC_of_mem (G.carrier.inv_mem (hv y hy x))
      (GaugeGroup.Ad_mem_lieC_of_mem (hv y hy y) (h y hy)))
  refine ⟨h1, fun h => GaugeGroup.mem_lie_iff.2 ⟨h1 fun y hy => G.lie_subset_lieC (h y hy), ?_⟩⟩
  rw [twistInterp, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have h2 := GaugeGroup.Ad_mem_lie (G.carrier.inv_mem (hv y hy x)) (GaugeGroup.Ad_mem_lie (hv y hy y) (h y hy))
  rw [twistAt, Matrix.conjTranspose_smul, (GaugeGroup.mem_lie_iff.1 h2).2]
  congr 1; exact Complex.conj_ofReal _

/-- **`lem:twist-interpolation`, the bounds** (`eq:twist-interpolation`): at every site `x` of the torus either `λ_σ`, `D_Uλ_σ`, and
`∇_UD_Uλ_σ` vanish, or `x` is within the distance `a_m/3 + 2a₀` of a point `y` of `𝒜`, and
`‖λ_σ(x)‖ ≤ ‖σ(y)‖`, `a_m‖D_Uλ_σ‖ ≤ 2⁴‖σ(y)‖`, `a_m²‖∇_UD_Uλ_σ‖ ≤ 2⁸‖σ(y)‖`. -/
theorem twistInterp_bounds (hr : ScaleRoom S m) {𝒜 : Finset Fine} (h𝒜 : ScalePoints S m 𝒜) (hU : ∀ μ x, U μ x ∈ G.carrier)
    {v : Fine → Fine → GLN} {A : Fine → Form1 N (SequenceAverages.N0 S)} (hg : ∀ y ∈ 𝒜, PointGauge G S U m y (v y) (A y)) (σ : Fine → Mat)
    (x : Fine) :
    (twistInterp m 𝒜 v σ x = 0 ∧ (∀ ν, D0 (aC S) U (twistInterp m 𝒜 v σ) ν x = 0) ∧
      ∀ μ ν, Transports.gradU (aC S) U (D0 (aC S) U (twistInterp m 𝒜 v σ)) (μ, ν) x = 0) ∨
    ∃ y ∈ 𝒜, (∀ κ, |(((x - y) κ).valMinAbs : ℝ)| ≤ (S.L : ℝ) ^ m / 3 + 2) ∧ ‖twistInterp m 𝒜 v σ x‖ ≤ ‖σ y‖ ∧
      (∀ ν, sp S.L S.k m * ‖D0 (aC S) U (twistInterp m 𝒜 v σ) ν x‖ ≤ 2 ^ 4 * ‖σ y‖) ∧
      ∀ μ ν, sp S.L S.k m ^ 2 * ‖Transports.gradU (aC S) U (D0 (aC S) U (twistInterp m 𝒜 v σ)) (μ, ν) x‖ ≤ 2 ^ 8 * ‖σ y‖ := by
  have ha := a0_pos S
  have hL : (0 : ℝ) < (S.L : ℝ) ^ m := by have := hr.big; linarith only [this]
  have hsp : sp S.L S.k m = a0 S * (S.L : ℝ) ^ m := by simp only [sp, a0]; ring
  have hcast : aC S ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  -- the four values which enter
  have hone : ∀ κ ν : Fin 4, |(if κ = ν then 1 else 0 : ℤ)| ≤ 1 := fun κ ν => by split_ifs <;> norm_num
  have hfar : ∀ {y'}, (∃ κ, (S.L : ℝ) ^ m / 3 + 2 < |(((x - y') κ).valMinAbs : ℝ)|) → ∀ μ ν, twistAt m y' (v y') (σ y') x = 0 ∧
      twistAt m y' (v y') (σ y') (x + unit _ ν) = 0 ∧ twistAt m y' (v y') (σ y') (x + unit _ μ + unit _ ν) = 0 := fun {y'} h μ ν => by
    obtain ⟨κ, hκ⟩ := h
    refine ⟨twistAt_eq_zero hr hκ _ (k := 0) (by norm_num) (by simp), twistAt_eq_zero hr hκ _ ((hone κ ν).trans (by norm_num)) (coord_shift _ _ _ _),
      twistAt_eq_zero hr hκ _ (k := (if κ = μ then 1 else 0) + if κ = ν then 1 else 0)
        ((abs_add_le _ _).trans (by have h1 := hone κ μ; have h2 := hone κ ν; linarith only [h1, h2])) ?_⟩
    rw [coord_shift, coord_shift, Int.cast_add, add_assoc]
  -- the two differences of a form
  have hD : ∀ (l : Fine → Mat) ν x, D0 (aC S) U l ν x = (aC S)⁻¹ • (Ad (U ν x) (l (x + unit _ ν)) - l x) := fun l ν x => rfl
  have hDD : ∀ (l : Fine → Mat) μ ν, Transports.gradU (aC S) U (D0 (aC S) U l) (μ, ν) x = (aC S)⁻¹ • ((aC S)⁻¹ •
      (Ad (U μ x) (Ad (U ν (x + unit _ μ)) (l (x + unit _ μ + unit _ ν)) - l (x + unit _ μ)) - (Ad (U ν x) (l (x + unit _ ν)) - l x))) :=
    fun l μ ν => by
      show (aC S)⁻¹ • (Ad (U μ x) (D0 (aC S) U l ν (x + unit _ μ)) - D0 (aC S) U l ν x) = _
      rw [hD, hD, Ad_smul, smul_sub (aC S)⁻¹ (Ad (U μ x) _)]
  have hAd0 : ∀ W : GLN, Ad W (0 : Mat) = 0 := fun W => map_zero (RelativeAverage.AdL W)
  have hinv : ∀ M : Mat, ‖(aC S)⁻¹ • M‖ = (a0 S)⁻¹ * ‖M‖ := fun M => by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
  by_cases h : ∃ y ∈ 𝒜, ∀ κ, |(((x - y) κ).valMinAbs : ℝ)| ≤ (S.L : ℝ) ^ m / 3 + 2
  · obtain ⟨y, hy, hxy⟩ := h
    refine Or.inr ⟨y, hy, hxy, ?_⟩
    -- the other summands vanish
    have hother : ∀ y' ∈ 𝒜, y' ≠ y → ∃ κ, (S.L : ℝ) ^ m / 3 + 2 < |(((x - y') κ).valMinAbs : ℝ)| := fun y' hy' hne => by
      obtain ⟨κ, hκ⟩ := h𝒜 y hy y' hy' hne.symm
      refine ⟨κ, ?_⟩
      have h1 := abs_valMinAbs_add_le ((x - y') κ) ((y - x) κ)
      have h2 : |(((y - x) κ).valMinAbs : ℝ)| = |(((x - y) κ).valMinAbs : ℝ)| := by
        have := ZMod.natAbs_valMinAbs_neg ((x - y) κ)
        rw [show -(x - y) κ = (y - x) κ by simp] at this
        have h3 : (((y - x) κ).valMinAbs.natAbs : ℝ) = ((x - y) κ).valMinAbs.natAbs := by exact_mod_cast this
        simpa only [Nat.cast_natAbs, Int.cast_abs] using h3
      rw [show (x - y') κ + (y - x) κ = (y - y') κ by simp only [Pi.sub_apply]; ring, h2] at h1
      linarith only [h1, hκ, hxy κ, hr.big]
    have hval : ∀ μ ν, twistInterp m 𝒜 v σ x = twistAt m y (v y) (σ y) x ∧
        twistInterp m 𝒜 v σ (x + unit _ ν) = twistAt m y (v y) (σ y) (x + unit _ ν) ∧
        twistInterp m 𝒜 v σ (x + unit _ μ + unit _ ν) = twistAt m y (v y) (σ y) (x + unit _ μ + unit _ ν) := fun μ ν =>
      ⟨Finset.sum_eq_single_of_mem y hy fun y' h1 h2 => (hfar (hother y' h1 h2) μ ν).1,
        Finset.sum_eq_single_of_mem y hy fun y' h1 h2 => (hfar (hother y' h1 h2) μ ν).2.1,
        Finset.sum_eq_single_of_mem y hy fun y' h1 h2 => (hfar (hother y' h1 h2) μ ν).2.2⟩
    refine ⟨?_, fun ν => ?_, fun μ ν => ?_⟩
    · rw [(hval 0 0).1, norm_twistAt (hg y hy).hv]
      exact mul_le_of_le_one_left (norm_nonneg _) (cutZ_le_one _)
    · have h1 := norm_twistAt_diff_le hr hU (hg y hy) (σ y) ν x
      rw [hD, (hval ν ν).1, (hval ν ν).2.1, hinv, hsp]
      have h2 := mul_le_mul_of_nonneg_left h1 hL.le
      have e : (S.L : ℝ) ^ m * (10 * (1 / (S.L : ℝ) ^ m) * ‖σ y‖) = 10 * ‖σ y‖ := by field_simp
      rw [e] at h2
      rw [mul_mul_mul_comm, mul_inv_cancel₀ ha.ne', one_mul]
      linarith only [h2, norm_nonneg (σ y)]
    · have h1 := norm_twistAt_second_le hr hU (hg y hy) (σ y) μ ν x
      rw [hDD, (hval μ ν).1, (hval μ ν).2.1, (hval μ ν).2.2, (hval μ μ).2.1, hinv, hinv, hsp]
      have h2 := mul_le_mul_of_nonneg_left h1 (pow_pos hL 2).le
      have e : ((S.L : ℝ) ^ m) ^ 2 * (2 ^ 8 * (1 / (S.L : ℝ) ^ m) ^ 2 * ‖σ y‖) = 2 ^ 8 * ‖σ y‖ := by field_simp
      rw [e] at h2
      refine (le_of_eq ?_).trans h2
      field_simp
  · have hz : ∀ y' ∈ 𝒜, ∃ κ, (S.L : ℝ) ^ m / 3 + 2 < |(((x - y') κ).valMinAbs : ℝ)| := fun y' hy' => by
      by_contra h1
      exact h ⟨y', hy', fun κ => not_lt.1 fun h2 => h1 ⟨κ, h2⟩⟩
    have hval : ∀ μ ν, twistInterp m 𝒜 v σ x = 0 ∧ twistInterp m 𝒜 v σ (x + unit _ ν) = 0 ∧
        twistInterp m 𝒜 v σ (x + unit _ μ + unit _ ν) = 0 := fun μ ν =>
      ⟨Finset.sum_eq_zero fun y' h1 => (hfar (hz y' h1) μ ν).1, Finset.sum_eq_zero fun y' h1 => (hfar (hz y' h1) μ ν).2.1,
        Finset.sum_eq_zero fun y' h1 => (hfar (hz y' h1) μ ν).2.2⟩
    refine Or.inl ⟨(hval 0 0).1, fun ν => ?_, fun μ ν => ?_⟩
    · rw [hD, (hval ν ν).1, (hval ν ν).2.1, hAd0, sub_zero, smul_zero]
    · rw [hDD, (hval μ ν).1, (hval μ ν).2.1, (hval μ ν).2.2, (hval μ μ).2.1, hAd0, hAd0, sub_zero, hAd0, sub_zero, smul_zero, smul_zero]

end Interp

end CoreLean.WilsonLoop

end
