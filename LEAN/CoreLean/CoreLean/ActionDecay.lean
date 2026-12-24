module

public import CoreLean.ActionField
public import CoreLean.NearDerivDecay
public import CoreLean.NearDerivNorm
public import CoreLean.PolarisationDecayGeom
public import CoreLean.CoverConstants

@[expose] public section

/-! # `lem:action-coefficient`(ii): the decay of the kernel

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:action-coefficient`(ii): "For the bound we take `B₁ = t₁𝟏_b` and
`B₂ = t₁𝟏_{b'}` … the first line of `eq:background-derivative` gives
`|(∂K(B₁))_{μν}(x)| ⩽ 2B₆√N a_j^{−2}e^{−δ₂|y − b₋|₁/a_j}` … `|Π^a(b, b')| ⩽ 24NB₆² coth(¼δ₂)⁴e^{−½δ₂|b₋ − b'₋|₁/a_j}`."

With `K = D𝓗(0)` and the ball `X_x` of radius `2a₀` about a site `x`, which contains the corners of the plaquettes at
`x`, `eq:near-field-derivative` (`zone_field_deriv_decay` at `Z = 𝕋`, `n = j`) bounds the gradients of `Ku` on `X_x` by
`a_j^{−2}C_He^{−½δ dist(X_x, supp u)/a_j}|u|`, so that `|(∂Ku)_{μν}(x)|` is at most twice that (`D1_K_le`). For the
fields `T₀𝟏_b` and `T₀𝟏_{b'}`, `T₀ ∈ 𝔤^c` with `tr T₀² ≠ 0`, `Π^a(T₀𝟏_b, T₀𝟏_{b'}) = Π^a(b, b')tr T₀²`
(`actForm_single`), and the pairing `⟨∂KB₁, ∂KB₂⟩` is a sum over the sites `x`, whose terms decay in the sum of the
two distances (`supportDist_add_ge`) and in the distance of `x` from `b` (`supportDist_ge_point`); the sum over the fine
sites is that of `Blocks.sum_exp_dinf_le` in the unit `a_j` (`dist_fine_bond`), and `a₀⁴L^{4j} = a_j⁴`.
The distances are measured on the torus, as in `prop:polarisation`(i); the core's `ℓ¹` bound implies this one.
* `plaqIn_ball`, `D1_K_le`, `actForm_single`, `action_kernel_decay`. -/

open Set Filter Topology Metric Asymptotics
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RelativeAverage RetainedGauge PairConcrete
  SequenceOperators LatticePaths RetainedVariational WalkLocal ActionAxial

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- The corners of the plaquettes at `x` lie in the ball of radius `2a₀` about `x`. -/
lemma plaqIn_ball (T : SeqDom) (x : Site (SequenceAverages.N0 T)) (μ ν : Fin 4) :
    PlaqIn (T.ef ⁻¹' closedBall (T.ef x) (2 * a0 T)) μ ν x := by
  have ha := a0_pos T
  have h1 : ∀ (z : Site (SequenceAverages.N0 T)) κ, dist (T.ef (z + unit _ κ)) (T.ef z) ≤ a0 T :=
    fun z κ => WalkFamilies.dist_ef_add_unit z κ
  refine ⟨?_, ?_, ?_, ?_⟩
  · show dist (T.ef x) (T.ef x) ≤ 2 * a0 T
    rw [dist_self]; positivity
  · show dist (T.ef (x + unit _ μ)) (T.ef x) ≤ 2 * a0 T
    linarith only [h1 x μ, ha]
  · show dist (T.ef (x + unit _ ν)) (T.ef x) ≤ 2 * a0 T
    linarith only [h1 x ν, ha]
  · show dist (T.ef (x + unit _ μ + unit _ ν)) (T.ef x) ≤ 2 * a0 T
    have := dist_triangle (T.ef (x + unit _ μ + unit _ ν)) (T.ef (x + unit _ μ)) (T.ef x)
    linarith only [this, h1 (x + unit _ μ) ν, h1 x μ]

variable (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

/-- **`|(∂Ku)_{μν}(x)| ⩽ 2a_j^{−2}C_He^{−½δ dist(X_x, supp u)/a_j}|u|`.** -/
lemma D1_K_le (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hSL : S.L = R₀.L)
    (hSame : Q.P.SameNumbers P₀) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb)
    (hj1 : 1 ≤ j) (c : ZoneChart S Q univ j hj) (hr : 0 < Q.P.C_d * cubeEps S Q)
    (u : LBond (zoneT S Q univ j hj) → Mat) (hul : ∀ cb, u cb ∈ G.lieC) (μ ν : Fin 4)
    (x : Site (SequenceAverages.N0 (zoneT S Q univ j hj))) :
    ‖D1 (aC (zoneT S Q univ j hj)) oneC (fderiv ℂ (zoneH c) 0 u) μ ν x‖ ≤
      2 * (zoneCH S Q * Real.exp (-(Q.P.δ / 2) * supportDist (zoneT S Q univ j hj)
        (closedBall ((zoneT S Q univ j hj).ef x) (2 * a0 (zoneT S Q univ j hj))) j u) * ‖u‖) /
        sp S.L S.k j ^ 2 := by
  have h := zone_field_deriv_decay S R₀ P₀ hP₀ Q hSL hSame hM hβd (n := j) hj hj1 le_rfl (Z := univ)
    (X := (closedBall ((zoneT S Q univ j hj).ef x) (2 * a0 (zoneT S Q univ j hj)) : Set (Tor (ellT S.L S.mT))))
    (fun _ _ w hw => absurd (mem_univ w) hw) c 0 (fun _ => (G.lieCSubmodule hG).zero_mem)
    (by rw [norm_zero]; exact hr) u hul
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  have hg : ∀ q : Fin 4 × Fin 4, sp S.L S.k j ^ 2 *
      ‖Transports.gradU (aC S) (fun _ _ => 1) (fderiv ℂ (zoneH c) 0 u) q x‖ ≤
      xNormF S (closedBall ((zoneT S Q univ j hj).ef x) (2 * a0 (zoneT S Q univ j hj))) j Q.βd
        (fderiv ℂ (zoneH c) 0 u) := fun q => by
    refine le_trans ?_ (le_max_of_le_left (le_max_right _ _))
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact le_supOn (P := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) =>
      PlaqIn (fineSet S (closedBall ((zoneT S Q univ j hj).ef x) (2 * a0 (zoneT S Q univ j hj)))) q.1 q.2.1 q.2.2)
      (f := fun q => ‖Transports.gradU (aC S) (fun _ _ => 1) (fderiv ℂ (zoneH c) 0 u) (q.1, q.2.1) q.2.2‖)
      (a := (q.1, q.2, x)) (plaqIn_ball (zoneT S Q univ j hj) x q.1 q.2)
  have hD : D1 (aC (zoneT S Q univ j hj)) oneC (fderiv ℂ (zoneH c) 0 u) μ ν x =
      Transports.gradU (aC S) (fun _ _ => 1) (fderiv ℂ (zoneH c) 0 u) (μ, ν) x -
        Transports.gradU (aC S) (fun _ _ => 1) (fderiv ℂ (zoneH c) 0 u) (ν, μ) x := rfl
  rw [hD, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2))
  calc ‖_ - _‖ * sp S.L S.k j ^ 2 ≤ (‖Transports.gradU (aC S) (fun _ _ => 1) (fderiv ℂ (zoneH c) 0 u) (μ, ν) x‖ +
        ‖Transports.gradU (aC S) (fun _ _ => 1) (fderiv ℂ (zoneH c) 0 u) (ν, μ) x‖) * sp S.L S.k j ^ 2 :=
        mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)
    _ = sp S.L S.k j ^ 2 * ‖Transports.gradU (aC S) (fun _ _ => 1) (fderiv ℂ (zoneH c) 0 u) (μ, ν) x‖ +
        sp S.L S.k j ^ 2 * ‖Transports.gradU (aC S) (fun _ _ => 1) (fderiv ℂ (zoneH c) 0 u) (ν, μ) x‖ := by ring
    _ ≤ _ := by linarith only [hg (μ, ν), hg (ν, μ)]

omit [NeZero N] in
/-- **`Π(T𝟏_b, T𝟏_{b'}) = Π(b, b')tr T²`** for a form with an expansion in coefficients. -/
lemma actForm_single {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Submodule ℂ Mat} (Pol : (ι → V) → (ι → V) → ℂ)
    (P : ι → ι → ℂ) (hexp : ∀ B₁ B₂, Pol B₁ B₂ = ∑ b, ∑ b', P b b' * Matrix.trace ((B₁ b : Mat) * (B₂ b' : Mat)))
    (T : V) (b b' : ι) :
    Pol (Pi.single b T) (Pi.single b' T) = P b b' * Matrix.trace ((T : Mat) * (T : Mat)) := by
  rw [hexp, Finset.sum_eq_single b (fun c _ hc => by
    refine Finset.sum_eq_zero fun c' _ => ?_
    rw [Pi.single_eq_of_ne hc, Submodule.coe_zero, zero_mul, Matrix.trace_zero, mul_zero]) (by simp),
    Finset.sum_eq_single b' (fun c' _ hc' => by
    rw [Pi.single_eq_of_ne hc', Submodule.coe_zero, mul_zero, Matrix.trace_zero, mul_zero]) (by simp)]
  simp

omit [NeZero N] in
/-- The sum over the fine sites: `Σ_x e^{−¼δ|x − p|/a_j} ⩽ L^{4j}(2 + 32/δ)⁴`. -/
lemma fine_exp_sum (T : SeqDom) (j : ℕ) (cb : LBond T) {δ : ℝ} (hδ : 0 < δ) :
    ∑ x : Site (SequenceAverages.N0 T), Real.exp (-(δ / 4) * (dist (T.ef x) cb.val.2.1 / sp T.L T.k j)) ≤
      ((T.L : ℝ) ^ j * (2 + 32 / δ)) ^ 4 := by
  have hL1 : (1 : ℝ) ≤ (T.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast T.Lpos)
  have hLpos : (0 : ℝ) < (T.L : ℝ) ^ j := by linarith only [hL1]
  have ht : 0 < δ / 4 / (T.L : ℝ) ^ j := by positivity
  have e : ∀ x : Site (SequenceAverages.N0 T), Real.exp (-(δ / 4) * (dist (T.ef x) cb.val.2.1 / sp T.L T.k j)) =
      Real.exp (-(δ / 4 / (T.L : ℝ) ^ j * Blocks.dinf (BlockFormDirichlet.LayerBump.initialFine T cb) x)) := fun x => by
    rw [← dist_fine_bond, Blocks.dinf_comm]
    congr 1
    ring
  rw [Finset.sum_congr rfl fun x _ => e x]
  refine (Blocks.sum_exp_dinf_le (BlockFormDirichlet.LayerBump.initialFine T cb) ht).trans ?_
  have h2 := Cover.two_div_one_sub_exp_le (show 0 < δ / 4 / (T.L : ℝ) ^ j / 4 by positivity)
  have h3 : 2 + 2 / (δ / 4 / (T.L : ℝ) ^ j / 4) ≤ (T.L : ℝ) ^ j * (2 + 32 / δ) := by
    have e3 : 2 / (δ / 4 / (T.L : ℝ) ^ j / 4) = (T.L : ℝ) ^ j * (32 / δ) := by field_simp; ring
    rw [e3]
    nlinarith only [hL1]
  exact pow_le_pow_left₀ (by
    have := Real.exp_lt_one_iff.2 (show -(δ / 4 / (T.L : ℝ) ^ j / 4) < 0 by
      have : 0 < δ / 4 / (T.L : ℝ) ^ j / 4 := by positivity
      linarith only [this])
    exact div_nonneg (by norm_num) (by linarith only [this])) (h2.trans h3) 4

/-- **The decay of the kernel**: `|Π^a(b, b')tr T₀²| ⩽ 64(C_H|T₀|)²e^{2δ}(2 + 32/δ)⁴e^{−¼δ dist(b₋, b'₋)/a_j}`. -/
theorem action_kernel_decay (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hSL : S.L = R₀.L)
    (hSame : Q.P.SameNumbers P₀) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb)
    (hj1 : 1 ≤ j) (c : ZoneChart S Q univ j hj) (hr : 0 < Q.P.C_d * cubeEps S Q)
    (P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ)
    (hexp : ∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
      actForm S Q hj c B₁ B₂ = ∑ b, ∑ b', P b b' * Matrix.trace ((B₁ b : Mat) * (B₂ b' : Mat)))
    (hsym : ∀ b b', P b b' = P b' b) (T₀ : G.lieCSubmodule hG) (b b' : LBond (zoneT S Q univ j hj)) :
    ‖P b b' * Matrix.trace ((T₀ : Mat) * (T₀ : Mat))‖ ≤
      64 * (zoneCH S Q * ‖(T₀ : Mat)‖) ^ 2 * Real.exp (2 * Q.P.δ) * (2 + 32 / Q.P.δ) ^ 4 *
        Real.exp (-(Q.P.δ / 4) * (dist b.val.2.1 b'.val.2.1 / sp S.L S.k j)) := by
  classical
  have hδ := Q.P.δ_pos
  have hCH := zoneCH_nonneg S Q
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  have ha0 := a0_pos S
  by_cases hT0 : (T₀ : Mat) = 0
  · rw [hT0, zero_mul, Matrix.trace_zero, mul_zero, norm_zero]; positivity
  rw [← actForm_single (actForm S Q hj c) P hexp T₀ b b', actForm_eq_curvForm S Q hj c hr P hexp hsym]
  -- the two directions
  have hlie : ∀ (b₀ : LBond (zoneT S Q univ j hj)) cb, dataL hG _ ((Pi.single b₀ T₀ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG)) cb ∈ G.lieC := fun b₀ cb =>
    (GaugeGroup.mem_lieCSubmodule _).mp ((Pi.single b₀ T₀ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) cb).2
  have hsupp : ∀ (b₀ : LBond (zoneT S Q univ j hj)) cb, dataL hG _ ((Pi.single b₀ T₀ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG)) cb ≠ 0 → cb = b₀ :=
    fun b₀ cb h => by
      by_contra hc
      exact h (by show (((Pi.single b₀ T₀ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) cb : G.lieCSubmodule hG) : Mat) = 0; rw [Pi.single_eq_of_ne hc]; rfl)
  have hne : ∀ (b₀ : LBond (zoneT S Q univ j hj)) (x : Site (SequenceAverages.N0 (zoneT S Q univ j hj))),
      ∃ x' : Site (SequenceAverages.N0 (zoneT S Q univ j hj)), ∃ cb : LBond (zoneT S Q univ j hj),
        (zoneT S Q univ j hj).ef x' ∈ closedBall ((zoneT S Q univ j hj).ef x) (2 * a0 (zoneT S Q univ j hj)) ∧
          dataL hG _ ((Pi.single b₀ T₀ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG)) cb ≠ 0 := fun b₀ x =>
    ⟨x, b₀, by rw [mem_closedBall, dist_self]; have := a0_pos (zoneT S Q univ j hj); linarith only [this], by
      show (((Pi.single b₀ T₀ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) b₀ : G.lieCSubmodule hG) : Mat) ≠ 0; rw [Pi.single_eq_same]; exact hT0⟩
  have hnorm : ∀ b₀ : LBond (zoneT S Q univ j hj), ‖dataL hG _ ((Pi.single b₀ T₀ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG))‖ = ‖(T₀ : Mat)‖ := fun b₀ => by
    rw [norm_dataL, Pi.norm_single]; rfl
  have hdiam : ∀ x : Site (SequenceAverages.N0 (zoneT S Q univ j hj)),
      ∀ z ∈ closedBall ((zoneT S Q univ j hj).ef x) (2 * a0 (zoneT S Q univ j hj)),
      ∀ z' ∈ closedBall ((zoneT S Q univ j hj).ef x) (2 * a0 (zoneT S Q univ j hj)),
        dist z z' ≤ 4 * a0 (zoneT S Q univ j hj) := fun x z hz z' hz' => by
    rw [mem_closedBall] at hz hz'
    have := dist_triangle_right z z' ((zoneT S Q univ j hj).ef x)
    linarith only [this, hz, hz']
  have hasp : a0 S / sp S.L S.k j ≤ 1 := by
    rw [div_le_one hsp]
    unfold sp
    have hL1 : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast S.Lpos)
    have : a0 S = eta S.L S.k := rfl
    rw [this]
    nlinarith only [hL1, eta_pos (k := S.k) S.Lpos]
  -- the term of a site
  have hterm : ∀ (x : Site (SequenceAverages.N0 (zoneT S Q univ j hj))) (μ ν : Fin 4),
      ‖aC (zoneT S Q univ j hj)‖ ^ 4 *
        (‖D1 (aC (zoneT S Q univ j hj)) oneC (fderiv ℂ (zoneH c) 0 (dataL hG _ ((Pi.single b T₀ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG)))) μ ν x‖ *
          ‖D1 (aC (zoneT S Q univ j hj)) oneC (fderiv ℂ (zoneH c) 0 (dataL hG _ ((Pi.single b' T₀ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG)))) μ ν x‖) ≤
        4 * (zoneCH S Q * ‖(T₀ : Mat)‖) ^ 2 * Real.exp (2 * Q.P.δ) *
          Real.exp (-(Q.P.δ / 4) * (dist b.val.2.1 b'.val.2.1 / sp S.L S.k j)) *
          (Real.exp (-(Q.P.δ / 4) * (dist ((zoneT S Q univ j hj).ef x) b.val.2.1 / sp S.L S.k j)) *
            (‖aC (zoneT S Q univ j hj)‖ ^ 4 / sp S.L S.k j ^ 4)) := fun x μ ν => by
    have k1 := D1_K_le S Q hj R₀ P₀ hP₀ hSL hSame hM hβd hj1 c hr _ (hlie b) μ ν x
    have k2 := D1_K_le S Q hj R₀ P₀ hP₀ hSL hSame hM hβd hj1 c hr _ (hlie b') μ ν x
    rw [hnorm] at k1 k2
    have hs1 := supportDist_ge_point (zoneT S Q univ j hj) _ j _ (hdiam x) (mem_closedBall_self (by have := a0_pos (zoneT S Q univ j hj); linarith only [this]))
      (hne b x) (hsupp b)
    have hs12 := supportDist_add_ge (zoneT S Q univ j hj) _ j _ _ (hdiam x) (hne b x) (hne b' x) (hsupp b) (hsupp b')
    have hs2 := supportDist_nonneg (zoneT S Q univ j hj)
      (closedBall ((zoneT S Q univ j hj).ef x) (2 * a0 (zoneT S Q univ j hj))) j (dataL hG _ ((Pi.single b' T₀ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG)))
    -- the exponents
    have hexp1 : -(Q.P.δ / 2) * supportDist (zoneT S Q univ j hj)
          (closedBall ((zoneT S Q univ j hj).ef x) (2 * a0 (zoneT S Q univ j hj))) j (dataL hG _ ((Pi.single b T₀ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG))) +
        -(Q.P.δ / 2) * supportDist (zoneT S Q univ j hj)
          (closedBall ((zoneT S Q univ j hj).ef x) (2 * a0 (zoneT S Q univ j hj))) j (dataL hG _ ((Pi.single b' T₀ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG))) ≤
        2 * Q.P.δ + -(Q.P.δ / 4) * (dist b.val.2.1 b'.val.2.1 / sp S.L S.k j) +
          -(Q.P.δ / 4) * (dist ((zoneT S Q univ j hj).ef x) b.val.2.1 / sp S.L S.k j) := by
      have e1 : (dist b.val.2.1 b'.val.2.1 - 4 * a0 S) / sp S.L S.k j =
          dist b.val.2.1 b'.val.2.1 / sp S.L S.k j - 4 * (a0 S / sp S.L S.k j) := by ring
      have e2 : (dist ((zoneT S Q univ j hj).ef x) b.val.2.1 - 4 * a0 S) / sp S.L S.k j =
          dist ((zoneT S Q univ j hj).ef x) b.val.2.1 / sp S.L S.k j - 4 * (a0 S / sp S.L S.k j) := by ring
      have hs1a : (dist ((zoneT S Q univ j hj).ef x) b.val.2.1 - 4 * a0 S) / sp S.L S.k j ≤
          supportDist (zoneT S Q univ j hj) (closedBall ((zoneT S Q univ j hj).ef x) (2 * a0 (zoneT S Q univ j hj))) j
            (dataL hG _ ((Pi.single b T₀ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG))) := hs1
      have hs12a : (dist b.val.2.1 b'.val.2.1 - 4 * a0 S) / sp S.L S.k j ≤
          supportDist (zoneT S Q univ j hj) (closedBall ((zoneT S Q univ j hj).ef x) (2 * a0 (zoneT S Q univ j hj))) j
            (dataL hG _ ((Pi.single b T₀ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG))) +
          supportDist (zoneT S Q univ j hj) (closedBall ((zoneT S Q univ j hj).ef x) (2 * a0 (zoneT S Q univ j hj))) j
            (dataL hG _ ((Pi.single b' T₀ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG))) := hs12
      rw [e2] at hs1a
      rw [e1] at hs12a
      have hs1' := hs1a
      have hs12' := hs12a
      have m1 := mul_le_mul_of_nonneg_left hs1' (show 0 ≤ Q.P.δ / 4 by positivity)
      have m2 := mul_le_mul_of_nonneg_left hs12' (show 0 ≤ Q.P.δ / 4 by positivity)
      have m3 := mul_nonneg (show 0 ≤ Q.P.δ / 4 by positivity) hs2
      have m4 := mul_le_mul_of_nonneg_left hasp (show 0 ≤ 2 * Q.P.δ by positivity)
      nlinarith only [m1, m2, m3, m4]
    have hE := Real.exp_le_exp.2 hexp1
    rw [Real.exp_add, Real.exp_add, Real.exp_add] at hE
    have hk : ‖D1 (aC (zoneT S Q univ j hj)) oneC (fderiv ℂ (zoneH c) 0 (dataL hG _ ((Pi.single b T₀ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG)))) μ ν x‖ *
        ‖D1 (aC (zoneT S Q univ j hj)) oneC (fderiv ℂ (zoneH c) 0 (dataL hG _ ((Pi.single b' T₀ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG)))) μ ν x‖ ≤
        4 * (zoneCH S Q * ‖(T₀ : Mat)‖) ^ 2 / sp S.L S.k j ^ 4 *
          (Real.exp (-(Q.P.δ / 2) * supportDist (zoneT S Q univ j hj)
            (closedBall ((zoneT S Q univ j hj).ef x) (2 * a0 (zoneT S Q univ j hj))) j (dataL hG _ ((Pi.single b T₀ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG)))) *
          Real.exp (-(Q.P.δ / 2) * supportDist (zoneT S Q univ j hj)
            (closedBall ((zoneT S Q univ j hj).ef x) (2 * a0 (zoneT S Q univ j hj))) j
              (dataL hG _ ((Pi.single b' T₀ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG))))) := by
      refine (mul_le_mul k1 k2 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
      field_simp
      ring
    calc _ ≤ ‖aC (zoneT S Q univ j hj)‖ ^ 4 * (4 * (zoneCH S Q * ‖(T₀ : Mat)‖) ^ 2 / sp S.L S.k j ^ 4 *
          (Real.exp (2 * Q.P.δ) * Real.exp (-(Q.P.δ / 4) * (dist b.val.2.1 b'.val.2.1 / sp S.L S.k j)) *
            Real.exp (-(Q.P.δ / 4) * (dist ((zoneT S Q univ j hj).ef x) b.val.2.1 / sp S.L S.k j)))) :=
          mul_le_mul_of_nonneg_left (hk.trans (mul_le_mul_of_nonneg_left hE (by positivity))) (by positivity)
      _ = _ := by ring
  -- the sum over the sites
  have hsum := fine_exp_sum (zoneT S Q univ j hj) j b hδ
  have haC : ‖aC (zoneT S Q univ j hj)‖ ^ 4 / sp S.L S.k j ^ 4 * ((S.L : ℝ) ^ j * (2 + 32 / Q.P.δ)) ^ 4 =
      (2 + 32 / Q.P.δ) ^ 4 := by
    have h1 : ‖aC (zoneT S Q univ j hj)‖ = eta S.L S.k := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (a0_pos _)]; rfl
    rw [h1]
    unfold sp
    have := eta_pos (k := S.k) S.Lpos
    have hL : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (by exact_mod_cast S.Lpos) _
    field_simp
  unfold curvForm
  calc _ ≤ ∑ x : Site (SequenceAverages.N0 (zoneT S Q univ j hj)), ∑ μ : Fin 4, ∑ ν : Fin 4,
        4 * (zoneCH S Q * ‖(T₀ : Mat)‖) ^ 2 * Real.exp (2 * Q.P.δ) *
          Real.exp (-(Q.P.δ / 4) * (dist b.val.2.1 b'.val.2.1 / sp S.L S.k j)) *
          (Real.exp (-(Q.P.δ / 4) * (dist ((zoneT S Q univ j hj).ef x) b.val.2.1 / sp S.L S.k j)) *
            (‖aC (zoneT S Q univ j hj)‖ ^ 4 / sp S.L S.k j ^ 4)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun μ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => ?_)))
        refine le_trans ?_ (hterm x μ ν)
        split_ifs
        · rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left (RetainedUnit.norm_ntr_le_mul _ _) (by positivity)
        · rw [norm_zero]; positivity
    _ = 16 * (4 * (zoneCH S Q * ‖(T₀ : Mat)‖) ^ 2 * Real.exp (2 * Q.P.δ) *
          Real.exp (-(Q.P.δ / 4) * (dist b.val.2.1 b'.val.2.1 / sp S.L S.k j)) *
          (‖aC (zoneT S Q univ j hj)‖ ^ 4 / sp S.L S.k j ^ 4)) *
          ∑ x : Site (SequenceAverages.N0 (zoneT S Q univ j hj)),
            Real.exp (-(Q.P.δ / 4) * (dist ((zoneT S Q univ j hj).ef x) b.val.2.1 / sp S.L S.k j)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        push_cast; ring
    _ ≤ 16 * (4 * (zoneCH S Q * ‖(T₀ : Mat)‖) ^ 2 * Real.exp (2 * Q.P.δ) *
          Real.exp (-(Q.P.δ / 4) * (dist b.val.2.1 b'.val.2.1 / sp S.L S.k j)) *
          (‖aC (zoneT S Q univ j hj)‖ ^ 4 / sp S.L S.k j ^ 4)) * ((S.L : ℝ) ^ j * (2 + 32 / Q.P.δ)) ^ 4 :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by
        rw [← haC]; ring

end RetainedSmallField
end CoreLean

end
