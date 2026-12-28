module

public import CoreLean.ActionTorusForm
public import CoreLean.ActionKernelSum

@[expose] public section

/-! # The kernel of the polarisation of the action

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:action-coefficient`(iii): "hence `Π̂(−q) = Π^♯(q)` … for
`q ∈ G_ℓ ∖ {0}` … and the real symmetric matrix `Π̂(0)` vanishes."

The coefficients of `Π^a` are real and symmetric, and `Σ_{b,b'}Π^a(b, b')β(b)β(b') = N⁻¹rhs(β)` for the real `β`
(`quad_eq_rhs`, from `actForm_dataOf`, `tr T₀² = N tr₀ T₀²`). Polarising at the fields of two bonds
(`quad_polar`, `rhs_polar`, `rhsB_delta`),
`Π^a(⟨y, y + e_μ⟩, ⟨x, x + e_ν⟩) = N⁻¹K⁻⁴Σ_{q ≠ 0}Re χ_q(y − x)Π^♯_{μν}(q)` (`kernel_formula`): the kernel is the
inverse transform of `Π^♯` without the momentum `0`, in the form of the inversion formula, which is the
identification of its transform.
* `deltaR`, `quad_polar`, `quad_eq_rhs`, `kernel_formula`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RelativeAverage RetainedGauge PairConcrete
  SequenceOperators LatticePaths SFBounds BlockFormDirichlet.LayerBump TorusFourier MomentumSymbols

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The real field of one bond. -/
def deltaR {K : ℕ} (y : TorusFourier.Tor K) (μ : Fin 4) : Fin 4 → TorusFourier.Tor K → ℝ :=
  fun κ z => if κ = μ then (if z = y then 1 else 0) else 0

omit [NeZero N] in
/-- **Polarisation of a symmetric quadratic form at two points.** -/
lemma quad_polar {ι : Type*} [Fintype ι] [DecidableEq ι] (Pm : ι → ι → ℝ) (hs : ∀ a b, Pm a b = Pm b a) (a b : ι) :
    (∑ p, ∑ q, Pm p q * (((if p = a then 1 else 0) + (if p = b then 1 else 0)) *
        ((if q = a then 1 else 0) + (if q = b then 1 else 0)))) -
      (∑ p, ∑ q, Pm p q * (((if p = a then 1 else 0) - (if p = b then 1 else 0)) *
        ((if q = a then 1 else 0) - (if q = b then 1 else 0)))) = 4 * Pm a b := by
  rw [← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  have e : ∀ p q, Pm p q * (((if p = a then (1 : ℝ) else 0) + (if p = b then 1 else 0)) *
      ((if q = a then 1 else 0) + (if q = b then 1 else 0)) -
      ((if p = a then 1 else 0) - (if p = b then 1 else 0)) * ((if q = a then 1 else 0) - (if q = b then 1 else 0))) =
      2 * ((if p = a then (if q = b then Pm p q else 0) else 0) + (if p = b then (if q = a then Pm p q else 0) else 0)) :=
    fun p q => by split_ifs <;> ring
  simp only [e, ← Finset.mul_sum, Finset.sum_add_distrib]
  have h1 : ∑ p, ∑ q, (if p = a then (if q = b then Pm p q else 0) else 0) = Pm a b := by
    rw [Fintype.sum_eq_single a (fun p hp => by simp [hp]), Fintype.sum_eq_single b (fun q hq => by simp [hq])]
    simp
  have h2 : ∑ p, ∑ q, (if p = b then (if q = a then Pm p q else 0) else 0) = Pm b a := by
    rw [Fintype.sum_eq_single b (fun p hp => by simp [hp]), Fintype.sum_eq_single a (fun q hq => by simp [hq])]
    simp
  rw [h1, h2, hs b a]; ring

variable (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

/-- **`Σ_{b,b'}Π^a(b, b')β(b)β(b') = N⁻¹rhs(β)`** for real `β`. -/
lemma quad_eq_rhs (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (haV : 0 < Q.P.aV0) (hr : 0 < Q.P.C_d * cubeEps S Q) (hj1 : 1 ≤ j) (c : ZoneChart S Q univ j hj)
    (P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ)
    (hexp : ∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
      actForm S Q hj c B₁ B₂ = ∑ b, ∑ b', P b b' * Matrix.trace ((B₁ b : Mat) * (B₂ b' : Mat)))
    (hreal : ∀ b b', (P b b').im = 0)
    (T₀ : G.lieCSubmodule hG) (hT : (T₀ : Mat)ᴴ = T₀) (hτ : 0 < (ntr ((T₀ : Mat) * (T₀ : Mat))).re)
    (β : Fin 4 → TorusFourier.Tor (Kj (zoneT S Q univ j hj) j) → ℝ) :
    ∑ p : TorusFourier.Tor (Kj (zoneT S Q univ j hj) j) × Fin 4, ∑ q : TorusFourier.Tor (Kj (zoneT S Q univ j hj) j) × Fin 4,
      (P (bondT S Q hj p.1 p.2) (bondT S Q hj q.1 q.2)).re * (β p.2 p.1 * β q.2 q.1) =
      (N : ℝ)⁻¹ * MomentumTorus.rhs (rj (zoneT S Q univ j hj) j) (Kj (zoneT S Q univ j hj) j)
        (fun μ y => (β μ y : ℂ)) := by
  have h := actForm_dataOf S Q hj hGc hconn haV hr hj1 c T₀ hT hτ β
  rw [hexp] at h
  -- reindex the bonds
  have hre : (∑ b, ∑ b', P b b' * Matrix.trace (((dataOf S Q hj β T₀ b : G.lieCSubmodule hG) : Mat) *
      ((dataOf S Q hj β T₀ b' : G.lieCSubmodule hG) : Mat))).re =
      (N : ℝ) * (ntr ((T₀ : Mat) * (T₀ : Mat))).re *
        ∑ p : TorusFourier.Tor (Kj (zoneT S Q univ j hj) j) × Fin 4,
          ∑ q : TorusFourier.Tor (Kj (zoneT S Q univ j hj) j) × Fin 4,
            (P (bondT S Q hj p.1 p.2) (bondT S Q hj q.1 q.2)).re * (β p.2 p.1 * β q.2 q.1) := by
    rw [← (bondEquiv S Q hj).sum_comp]
    simp only [← (bondEquiv S Q hj).sum_comp (fun b' => _ * Matrix.trace (_ * _))]
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have e1 : (bondEquiv S Q hj) p = bondT S Q hj p.1 p.2 := rfl
    have e2 : (bondEquiv S Q hj) q = bondT S Q hj q.1 q.2 := rfl
    rw [e1, e2, dataOf_bondT, dataOf_bondT]
    simp only [Submodule.coe_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have htr : Matrix.trace ((T₀ : Mat) * (T₀ : Mat)) = (N : ℂ) * ntr ((T₀ : Mat) * (T₀ : Mat)) := by
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
      unfold ntr; rw [← mul_assoc, mul_inv_cancel₀ hN0, one_mul]
    have hτi : (ntr ((T₀ : Mat) * (T₀ : Mat))).im = 0 := ntr_herm_im hT hT
    rw [htr, Complex.mul_re, Complex.mul_re, Complex.mul_re, Complex.mul_re, Complex.mul_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
      Complex.natCast_im, hτi, hreal]
    ring
  rw [hre] at h
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  field_simp at h ⊢
  linarith only [h]

omit [NeZero N] in
lemma deltaR_pair {K : ℕ} (y : TorusFourier.Tor K) (μ : Fin 4) (p : TorusFourier.Tor K × Fin 4) :
    deltaR y μ p.2 p.1 = if p = (y, μ) then 1 else 0 := by
  unfold deltaR
  by_cases h1 : p.2 = μ <;> by_cases h2 : p.1 = y <;> simp [h1, h2, Prod.ext_iff]

omit [NeZero N] in
lemma deltaR_cast {K : ℕ} [NeZero K] (y : TorusFourier.Tor K) (μ : Fin 4) :
    (fun κ z => ((deltaR y μ κ z : ℝ) : ℂ)) = deltaF K y μ := by
  funext κ z; unfold deltaR deltaF; split_ifs <;> simp

/-- **The kernel formula** (see the module documentation). -/
theorem kernel_formula (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (haV : 0 < Q.P.aV0) (hr : 0 < Q.P.C_d * cubeEps S Q) (hj1 : 1 ≤ j) (c : ZoneChart S Q univ j hj)
    (P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ)
    (hexp : ∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
      actForm S Q hj c B₁ B₂ = ∑ b, ∑ b', P b b' * Matrix.trace ((B₁ b : Mat) * (B₂ b' : Mat)))
    (hsym : ∀ b b', P b b' = P b' b) (hreal : ∀ b b', (P b b').im = 0)
    (T₀ : G.lieCSubmodule hG) (hT : (T₀ : Mat)ᴴ = T₀) (hτ : 0 < (ntr ((T₀ : Mat) * (T₀ : Mat))).re)
    (y x : TorusFourier.Tor (Kj (zoneT S Q univ j hj) j)) (μ ν : Fin 4) :
    (P (bondT S Q hj y μ) (bondT S Q hj x ν)).re =
      (N : ℝ)⁻¹ * (((Kj (zoneT S Q univ j hj) j : ℕ) : ℝ) ^ 4)⁻¹ *
        ∑ q ∈ Finset.univ.filter (fun q : TorusFourier.Tor (Kj (zoneT S Q univ j hj) j) => q ≠ 0),
          (ch q (y - x) * actSym (rj (zoneT S Q univ j hj) j) μ ν
            (MomentumTorus.pk (Kj (zoneT S Q univ j hj) j) q)).re := by
  classical
  set Pm : TorusFourier.Tor (Kj (zoneT S Q univ j hj) j) × Fin 4 → TorusFourier.Tor (Kj (zoneT S Q univ j hj) j) × Fin 4 → ℝ :=
    fun p q => (P (bondT S Q hj p.1 p.2) (bondT S Q hj q.1 q.2)).re with hPm
  have hs : ∀ a b, Pm a b = Pm b a := fun a b => by simp only [hPm, hsym]
  have hq := fun β => quad_eq_rhs S Q hj hGc hconn haV hr hj1 c P hexp hreal T₀ hT hτ β
  have hp := hq (fun κ z => deltaR y μ κ z + deltaR x ν κ z)
  have hm := hq (fun κ z => deltaR y μ κ z - deltaR x ν κ z)
  simp only [deltaR_pair] at hp hm
  have hpol := quad_polar Pm hs (y, μ) (x, ν)
  have e1 : (fun μ' y' => (((deltaR y μ μ' y' + deltaR x ν μ' y' : ℝ)) : ℂ)) =
      fun μ' y' => ((deltaR y μ μ' y' : ℝ) : ℂ) + ((deltaR x ν μ' y' : ℝ) : ℂ) := by funext; push_cast; rfl
  have e2 : (fun μ' y' => (((deltaR y μ μ' y' - deltaR x ν μ' y' : ℝ)) : ℂ)) =
      fun μ' y' => ((deltaR y μ μ' y' : ℝ) : ℂ) - ((deltaR x ν μ' y' : ℝ) : ℂ) := by funext; push_cast; rfl
  rw [e1] at hp
  rw [e2] at hm
  have hpm : (∑ p, ∑ q, Pm p q * ((if p = (y, μ) then (1 : ℝ) else 0) + (if p = (x, ν) then 1 else 0)) *
      ((if q = (y, μ) then 1 else 0) + (if q = (x, ν) then 1 else 0))) -
      (∑ p, ∑ q, Pm p q * ((if p = (y, μ) then (1 : ℝ) else 0) - (if p = (x, ν) then 1 else 0)) *
      ((if q = (y, μ) then 1 else 0) - (if q = (x, ν) then 1 else 0))) = 4 * Pm (y, μ) (x, ν) := by
    rw [← hpol]
    congr 1 <;> refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_ <;> ring
  have key : 4 * Pm (y, μ) (x, ν) = (N : ℝ)⁻¹ * (4 * rhsB (rj (zoneT S Q univ j hj) j) (Kj (zoneT S Q univ j hj) j)
      (deltaF _ y μ) (deltaF _ x ν)) := by
    rw [← hpm]
    simp only [hPm] at hp hm ⊢
    rw [show (∑ p, ∑ q, (P (bondT S Q hj p.1 p.2) (bondT S Q hj q.1 q.2)).re *
        ((if p = (y, μ) then (1 : ℝ) else 0) + (if p = (x, ν) then 1 else 0)) *
        ((if q = (y, μ) then 1 else 0) + (if q = (x, ν) then 1 else 0))) =
      (N : ℝ)⁻¹ * MomentumTorus.rhs _ _ (fun μ' y' => ((deltaR y μ μ' y' : ℝ) : ℂ) + ((deltaR x ν μ' y' : ℝ) : ℂ)) by
        rw [← hp]; refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_; ring]
    rw [show (∑ p, ∑ q, (P (bondT S Q hj p.1 p.2) (bondT S Q hj q.1 q.2)).re *
        ((if p = (y, μ) then (1 : ℝ) else 0) - (if p = (x, ν) then 1 else 0)) *
        ((if q = (y, μ) then 1 else 0) - (if q = (x, ν) then 1 else 0))) =
      (N : ℝ)⁻¹ * MomentumTorus.rhs _ _ (fun μ' y' => ((deltaR y μ μ' y' : ℝ) : ℂ) - ((deltaR x ν μ' y' : ℝ) : ℂ)) by
        rw [← hm]; refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_; ring]
    have h5 := rhs_polar (rj (zoneT S Q univ j hj) j) (Kj (zoneT S Q univ j hj) j)
      (fun κ z => ((deltaR y μ κ z : ℝ) : ℂ)) (fun κ z => ((deltaR x ν κ z : ℝ) : ℂ))
    rw [deltaR_cast, deltaR_cast] at h5
    rw [← mul_sub, h5]
  rw [rhsB_delta] at key
  have hP : (P (bondT S Q hj y μ) (bondT S Q hj x ν)).re = Pm (y, μ) (x, ν) := rfl
  rw [hP]
  linarith only [key]

end RetainedSmallField
end CoreLean

end
