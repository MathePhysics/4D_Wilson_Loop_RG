module

public import CoreLean.ActionChain
public import CoreLean.ActionKernel
public import CoreLean.ActionDecay
public import CoreLean.ActionReal
public import CoreLean.ActionCoefficients
public import CoreLean.LocalUnitsCubeGeom

@[expose] public section

/-! # The decay of the kernel of the minimal form along the chain of tori

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:action-coefficient`(iii): "everything above applies to it with the
same numbers"; in particular the decay (ii) holds on every torus `𝕋_m` with the same constant.

On one torus, the kernel `kerK` of the explicit formula is `N` times the real part of the coefficient
`Π^a(⟨0, e_μ⟩, ⟨x, e_ν⟩)` (`kerK_eq_coeff`, from `kernel_formula`), and the distance of the two bonds in the unit
`a_j` is at least `|x|_∞` (`dinf_le_dist_bondT`), so the decay (ii) gives
`|K_{μν}(x)| ⩽ C_ke^{−(δ/4)|x|_∞}` (`kerK_decay`). The constant depends on `N`, `L`, the numbers of `Q.P`, and the
hermitian matrix `T₀` only, so it is the same on every torus `wideSeq S m` (`kerK_chain_decay`).
* `cd_scale`, `kerK_eq_coeff`, `dinf_le_dist_bondT`, `decC`, `kerK_decay`, `kerK_chain_decay`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean

namespace Blocks

/-- `|A·a|` in `ℤ/AK` is `A|a|`. -/
lemma cd_scale {A K N : ℕ} [NeZero K] [NeZero N] (hA : 0 < A) (hN : A * K = N) (a : ZMod K) :
    cd (((A * a.val : ℕ)) : ZMod N) = A * cd a := by
  have hI := ZMod.valMinAbs_mem_Ioc a
  set t := a.valMinAbs with ht
  have hdvd : (K : ℤ) ∣ t - (a.val : ℤ) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, ht, ZMod.coe_valMinAbs]
  have hc : (((A * a.val : ℕ)) : ZMod N) = ((A * t : ℤ) : ZMod N) := by
    rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub, ← hN]
    push_cast
    rw [show (A : ℤ) * t - A * a.val = A * (t - a.val) by ring]
    exact mul_dvd_mul_left _ hdvd
  have hA' : (0 : ℤ) < A := by exact_mod_cast hA
  have h1 : -(N : ℤ) < 2 * (A * t) := by
    have := hI.1
    rw [← hN]; push_cast; nlinarith
  have h2 : 2 * (A * t) ≤ (N : ℤ) := by
    have := hI.2
    rw [← hN]; push_cast; nlinarith
  unfold cd
  rw [hc, valMinAbs_intCast h1 h2, Int.natAbs_mul, Int.natAbs_natCast]

end Blocks

namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RelativeAverage RetainedGauge PairConcrete
  SequenceOperators LatticePaths SFBounds BlockFormDirichlet.LayerBump TorusFourier MomentumSymbols

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

/-- **The explicit kernel is `N` times the coefficient.** -/
lemma kerK_eq_coeff (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (haV : 0 < Q.P.aV0) (hr : 0 < Q.P.C_d * cubeEps S Q) (hj1 : 1 ≤ j) (c : ZoneChart S Q univ j hj)
    (P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ)
    (hexp : ∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
      actForm S Q hj c B₁ B₂ = ∑ b, ∑ b', P b b' * Matrix.trace ((B₁ b : Mat) * (B₂ b' : Mat)))
    (hsym : ∀ b b', P b b' = P b' b) (hreal : ∀ b b', (P b b').im = 0)
    (T₀ : G.lieCSubmodule hG) (hT : (T₀ : Mat)ᴴ = T₀) (hτ : 0 < (ntr ((T₀ : Mat) * (T₀ : Mat))).re)
    (x : TorusFourier.Tor (Kj (zoneT S Q univ j hj) j)) (μ ν : Fin 4) :
    kerK (rj (zoneT S Q univ j hj) j) (Kj (zoneT S Q univ j hj) j) μ ν x =
      (N : ℝ) * (P (bondT S Q hj 0 μ) (bondT S Q hj x ν)).re := by
  rw [kernel_formula S Q hj hGc hconn haV hr hj1 c P hexp hsym hreal T₀ hT hτ 0 x μ ν, zero_sub]
  unfold kerK
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]

/-- **The distance of the bonds `⟨0, e_μ⟩`, `⟨x, e_ν⟩` in the unit `a_j` is at least `|x|_∞`.** -/
lemma dinf_le_dist_bondT (x : TorusFourier.Tor (Kj (zoneT S Q univ j hj) j)) (μ ν : Fin 4) :
    (Blocks.dinf 0 x : ℝ) ≤
      dist (bondT S Q hj 0 μ).val.2.1 (bondT S Q hj x ν).val.2.1 / sp S.L S.k j := by
  rw [← ef_initialFine, ← ef_initialFine, initialFine_bondT, initialFine_bondT,
    WalkFamilies.dist_ef_le_dinf]
  have hL : (0 : ℝ) < (S.L : ℝ) ^ j := by have := S.Lpos; positivity
  have heta : 0 < eta S.L S.k := by unfold eta; have := S.Lpos; positivity
  show (Blocks.dinf 0 x : ℝ) ≤ (Blocks.dinf (zfine S Q hj 0) (zfine S Q hj x) : ℝ) * eta S.L S.k /
    ((S.L : ℝ) ^ j * eta S.L S.k)
  rw [mul_div_mul_right _ _ heta.ne', le_div_iff₀ hL]
  -- the coordinates of `zfine` are `Lʲ` times those of the point of the coarse torus
  obtain ⟨ν₀, -, hν₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty
    (fun ν => Blocks.cd ((0 : TorusFourier.Tor (Kj (zoneT S Q univ j hj) j)) ν - x ν))
  have hd : Blocks.dinf 0 x = Blocks.cd ((0 : TorusFourier.Tor (Kj (zoneT S Q univ j hj) j)) ν₀ - x ν₀) := hν₀
  have hfine := Blocks.cd_le_dinf (zfine S Q hj 0) (zfine S Q hj x) ν₀
  have hz : ∀ y : TorusFourier.Tor (Kj (zoneT S Q univ j hj) j), zfine S Q hj y ν₀ =
      (((S.L ^ j * (y ν₀).val : ℕ)) : ZMod (SequenceAverages.N0 (zoneT S Q univ j hj))) := fun y => by
    unfold zfine; rw [tr_emb (S := zoneT S Q univ j hj) hj]; rfl
  rw [hz, hz, Pi.zero_apply, ZMod.val_zero, mul_zero, Nat.cast_zero, zero_sub, Blocks.cd_neg,
    Blocks.cd_scale (pow_pos S.Lpos j) (L_pow_mul_K (S := zoneT S Q univ j hj) hj)] at hfine
  rw [hd, Pi.zero_apply, zero_sub, Blocks.cd_neg, mul_comm]
  exact_mod_cast hfine

/-- The constant of the decay of the kernel. -/
def decC (T₀ : Mat) : ℝ :=
  (N : ℝ) * (64 * (zoneCH S Q * ‖T₀‖) ^ 2 * Real.exp (2 * Q.P.δ) * (2 + 32 / Q.P.δ) ^ 4) / ‖Matrix.trace (T₀ * T₀)‖

/-- **The decay of the kernel on one torus.** -/
lemma kerK_decay (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hSL : S.L = R₀.L)
    (hSame : Q.P.SameNumbers P₀) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (haV : 0 < Q.P.aV0) (hr : 0 < Q.P.C_d * cubeEps S Q) (hj1 : 1 ≤ j) (c : ZoneChart S Q univ j hj)
    (P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ)
    (hexp : ∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
      actForm S Q hj c B₁ B₂ = ∑ b, ∑ b', P b b' * Matrix.trace ((B₁ b : Mat) * (B₂ b' : Mat)))
    (hsym : ∀ b b', P b b' = P b' b) (hreal : ∀ b b', (P b b').im = 0)
    (T₀ : G.lieCSubmodule hG) (hT : (T₀ : Mat)ᴴ = T₀) (hτ : 0 < (ntr ((T₀ : Mat) * (T₀ : Mat))).re)
    (μ ν : Fin 4) (x : TorusFourier.Tor (Kj (zoneT S Q univ j hj) j)) :
    |kerK (rj (zoneT S Q univ j hj) j) (Kj (zoneT S Q univ j hj) j) μ ν x| ≤
      decC S Q (T₀ : Mat) * Real.exp (-(Q.P.δ / 4 * Blocks.dinf 0 x)) := by
  rw [kerK_eq_coeff S Q hj hGc hconn haV hr hj1 c P hexp hsym hreal T₀ hT hτ x μ ν]
  have hd := action_kernel_decay S Q hj R₀ P₀ hP₀ hSL hSame hM hβd hj1 c hr P hexp hsym T₀
    (bondT S Q hj 0 μ) (bondT S Q hj x ν)
  have hδ := Q.P.δ_pos
  -- the trace of `T₀²` is not `0`
  have htr : 0 < ‖Matrix.trace ((T₀ : Mat) * (T₀ : Mat))‖ := by
    refine norm_pos_iff.2 fun h => ?_
    rw [ntr, h, mul_zero, Complex.zero_re] at hτ
    exact lt_irrefl _ hτ
  -- the exponent
  have hexpo : Real.exp (-(Q.P.δ / 4) * (dist (bondT S Q hj 0 μ).val.2.1 (bondT S Q hj x ν).val.2.1 /
      sp S.L S.k j)) ≤ Real.exp (-(Q.P.δ / 4 * Blocks.dinf 0 x)) := by
    refine Real.exp_le_exp.2 ?_
    have := dinf_le_dist_bondT S Q hj x μ ν
    have h4 : 0 < Q.P.δ / 4 := by positivity
    nlinarith
  have hB : 0 ≤ 64 * (zoneCH S Q * ‖(T₀ : Mat)‖) ^ 2 * Real.exp (2 * Q.P.δ) * (2 + 32 / Q.P.δ) ^ 4 := by
    positivity
  have hP : ‖P (bondT S Q hj 0 μ) (bondT S Q hj x ν)‖ ≤
      (64 * (zoneCH S Q * ‖(T₀ : Mat)‖) ^ 2 * Real.exp (2 * Q.P.δ) * (2 + 32 / Q.P.δ) ^ 4) /
        ‖Matrix.trace ((T₀ : Mat) * (T₀ : Mat))‖ * Real.exp (-(Q.P.δ / 4 * Blocks.dinf 0 x)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ htr, ← norm_mul]
    exact hd.trans (mul_le_mul_of_nonneg_left hexpo hB)
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  rw [abs_mul, abs_of_nonneg hNn]
  calc (N : ℝ) * |(P (bondT S Q hj 0 μ) (bondT S Q hj x ν)).re| ≤
        (N : ℝ) * ‖P (bondT S Q hj 0 μ) (bondT S Q hj x ν)‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hNn
    _ ≤ (N : ℝ) * ((64 * (zoneCH S Q * ‖(T₀ : Mat)‖) ^ 2 * Real.exp (2 * Q.P.δ) * (2 + 32 / Q.P.δ) ^ 4) /
        ‖Matrix.trace ((T₀ : Mat) * (T₀ : Mat))‖ * Real.exp (-(Q.P.δ / 4 * Blocks.dinf 0 x))) :=
        mul_le_mul_of_nonneg_left hP hNn
    _ = decC S Q (T₀ : Mat) * Real.exp (-(Q.P.δ / 4 * Blocks.dinf 0 x)) := by unfold decC; ring

omit [NeZero N] in
/-- A bound on the kernel on a torus carries over to an equal side. -/
lemma kerK_bound_transport {r K K' : ℕ} [NeZero K] [NeZero K'] (e : K = K') {μ ν : Fin 4} {C δ : ℝ}
    (h : ∀ x : TorusFourier.Tor K, |kerK r K μ ν x| ≤ C * Real.exp (-(δ * Blocks.dinf 0 x))) :
    ∀ x : TorusFourier.Tor K', |kerK r K' μ ν x| ≤ C * Real.exp (-(δ * Blocks.dinf 0 x)) := by
  subst e; exact h

/-- **The decay of the kernel along the chain of tori, with one constant.** -/
theorem kerK_chain_decay (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hsimple : SimpleLie hG) (hSL : S.L = R₀.L)
    (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    (hβd : Q.βd ≤ Q.P.βb) (haV : 0 < Q.P.aV0) (hr : 0 < Q.P.C_d * cubeEps S Q) (hj1 : 1 ≤ j)
    (T₀ : G.lieCSubmodule hG) (hT : (T₀ : Mat)ᴴ = T₀) (h0 : (T₀ : Mat) ≠ 0) (μ ν : Fin 4) (m : ℕ)
    (x : TorusFourier.Tor (Kc (hS S) (Kj (zoneT S Q univ j hj) j) m)) :
    |kerK (rj (zoneT S Q univ j hj) j) (Kc (hS S) (Kj (zoneT S Q univ j hj) j) m) μ ν x| ≤
      decC S Q (T₀ : Mat) * Real.exp (-(Q.P.δ / 4 * Blocks.dinf 0 x)) := by
  have hτ : 0 < (ntr ((T₀ : Mat) * (T₀ : Mat))).re := by
    have h := (trace_sq_herm hT h0).2
    rw [ntr, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    have : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
    positivity
  obtain ⟨c⟩ := zone_chart_univ hG hGc R₀ P₀ hP₀ (wideSeq S m) (wideQ S Q m) hSL hSame hϱ hM hj1 hj
  obtain ⟨P, hexp, -, hsym, -⟩ := action_coefficients G hG hGc hconn R₀ P₀ hP₀ hsimple (wideSeq S m) (wideQ S Q m)
    hSL hSame hϱ hM hj1 hj c
  have hreal := action_kernel_real (wideSeq S m) (wideQ S Q m) hj hGc hconn haV hr hj1 c P hexp hsym T₀ hT h0
  exact kerK_bound_transport (wideKj S Q hj m)
    (fun y => kerK_decay (wideSeq S m) (wideQ S Q m) hj R₀ P₀ hP₀ hSL hSame hM hβd hGc hconn haV hr hj1 c P hexp
      hsym hreal T₀ hT hτ μ ν y) x

end RetainedSmallField
end CoreLean

end
