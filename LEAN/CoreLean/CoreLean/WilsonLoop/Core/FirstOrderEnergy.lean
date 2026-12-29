module

public import CoreLean.WilsonLoop.Core.AverageNearOne
public import CoreLean.WilsonLoop.Core.BackgroundFieldFirstOrder
public import CoreLean.WilsonLoop.Core.BoxTreeLinear
public import CoreLean.WilsonLoop.Core.LabelDataOrdersAction

/-!
# The curvature energy of the first-order move

The curl of the first-order move of the background field at the trivial field is compared with its covariant curl at the base (Core, the proof of `lem:box-shells-action`).

* `DomainSeq.IsSupportBackgroundBase.curvatureEnergyOn_supportBackgroundDeriv_le`: the comparison on a set of sites on which the base is near `1`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {hG : G.LieInput} {W : Finset (Site S.size)} {a₀v r B₆ : ℝ} {V₀ : Data G S} {U₀ : GField G S.size}

/-- **The curvature energy of the first-order move**: on a set `T ⊆ Ω_j` of sites on which `U₀` is within `τ` of `1`, the energy of `a₀K` is at most `2N` times the weighted form `Σ_p ζ(p)|a₀²(D_{U₀}K)(p)|²`,
if `ζ = 1` on the plaquettes of `T`, up to `512 #T (τ B₆‖B‖ L^{-j})²`. -/
theorem IsSupportBackgroundBase.curvatureEnergyOn_supportBackgroundDeriv_le (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ r B₆) (hr : 0 < r) (hB₆ : 0 ≤ B₆)
    {B : LBond D.toSeqDom → Mat} (hB : ∀ c, B c ∈ G.lieC) {P : Finset (Site S.size × Fin 4 × Fin 4)} {ζ : Site S.size × Fin 4 × Fin 4 → ℝ} (hζ : ∀ p ∈ P, 0 ≤ ζ p)
    {T : Finset (Site S.size)} (hT : ∀ p ∈ plaquettesIn T, p ∈ P ∧ ζ p = 1) {j : ℕ} (hj : T ⊆ D.Ω j) {τ : ℝ} (hτ : 0 ≤ τ)
    (hU : ∀ μ, ∀ x ∈ T, x + unit _ μ ∈ T → ‖((U₀ μ x : GLN) : Mat) - 1‖ ≤ τ) :
    curvatureEnergyOn (fun q : Fin 4 × Site S.size => ((S.spacing 0 : ℝ) : ℂ) • D.supportBackgroundDeriv hG W V₀ U₀ r B₆ B q.1 q.2) (plaquettesIn T) ≤
      2 * N * ∑ p ∈ P, ζ p * (S.spacing 0 ^ 2 * hs (D1 ((S.spacing 0 : ℝ) : ℂ) U₀.toConfig (D.supportBackgroundDeriv hG W V₀ U₀ r B₆ B) p.2.1 p.2.2 p.1)) ^ 2 +
        512 * #T * (τ * (B₆ * ‖B‖) * ((S.L : ℝ) ^ j)⁻¹) ^ 2 := by
  classical
  obtain ⟨K, hK⟩ : ∃ K, K = D.supportBackgroundDeriv hG W V₀ U₀ r B₆ B := ⟨_, rfl⟩
  have h0 : 0 < S.spacing 0 := S.spacing_pos 0
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have key : ∀ p ∈ plaquettesIn T, ‖bondCurvature (fun q : Fin 4 × Site S.size => ((S.spacing 0 : ℝ) : ℂ) • K q.1 q.2) p.2.1 p.2.2 p.1‖ ^ 2 ≤
      2 * N * (ζ p * (S.spacing 0 ^ 2 * hs (D1 ((S.spacing 0 : ℝ) : ℂ) U₀.toConfig K p.2.1 p.2.2 p.1)) ^ 2) + 32 * (τ * (B₆ * ‖B‖) * ((S.L : ℝ) ^ j)⁻¹) ^ 2 := fun p hp => by
    obtain ⟨hlt, hc⟩ := mem_plaquettesIn.1 hp
    have hx : p.1 ∈ T := hc (by simp [plaqCorners])
    have hμ : p.1 + unit _ p.2.1 ∈ T := hc (by simp [plaqCorners])
    have hν : p.1 + unit _ p.2.2 ∈ T := hc (by simp [plaqCorners])
    have hf := h.isPlaquetteFormBound_supportBackgroundDeriv hr hB p
    rw [← hK] at hf
    have h1 := sq_norm_bondCurvature_le (G := G) (fun μ x => (U₀ μ x).2) h0 (S.spacing_pos _) hf (hU _ _ hx hμ) (hU _ _ hx hν)
    refine h1.trans ?_
    rw [(hT p hp).2, one_mul]
    refine add_le_add (le_of_eq (mul_assoc _ _ _).symm) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (mul_nonneg (mul_nonneg hτ h0.le) (mul_nonneg hB₆ (norm_nonneg _))) (S.spacing_pos _).le) ?_ 2) (by norm_num))
    have hjp : j ≤ D.plaqMinLayer p := le_inf' _ _ fun y hy => (D.toDomSeq.mem_iff _ _).1 (hj (hc hy))
    have h5 : S.spacing (D.plaqMinLayer p) = (S.L : ℝ) ^ D.plaqMinLayer p * S.spacing 0 := S.spacing_eq_pow_mul _
    rw [h5, div_eq_mul_inv, mul_inv]
    calc τ * S.spacing 0 * (B₆ * ‖B‖) * (((S.L : ℝ) ^ D.plaqMinLayer p)⁻¹ * (S.spacing 0)⁻¹) = τ * (B₆ * ‖B‖) * ((S.L : ℝ) ^ D.plaqMinLayer p)⁻¹ * (S.spacing 0 * (S.spacing 0)⁻¹) := by ring
      _ = τ * (B₆ * ‖B‖) * ((S.L : ℝ) ^ D.plaqMinLayer p)⁻¹ := by rw [mul_inv_cancel₀ h0.ne', mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ hL hjp)) (by positivity)
  rw [← hK, curvatureEnergyOn]
  refine (sum_le_sum key).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (fun p hp => (hT p hp).1) fun p hp _ => mul_nonneg (hζ p hp) (sq_nonneg _)) (by positivity)) ?_
  have hcard : (#(plaquettesIn T) : ℝ) ≤ 16 * #T := by exact_mod_cast card_plaquettesIn_le_mul T
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans (le_of_eq (by ring))

end DomainSeq

end CoreLean.WilsonLoop
