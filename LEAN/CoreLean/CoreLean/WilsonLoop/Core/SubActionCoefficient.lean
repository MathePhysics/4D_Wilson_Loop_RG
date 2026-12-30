module

public import CoreLean.WilsonLoop.Core.ActionTorusTotal
public import CoreLean.WilsonLoop.Core.CoefficientOfForm
public import CoreLean.WilsonLoop.Core.RegularTermsPolarisation
public import CoreLean.WilsonLoop.Core.TorusCoefficients
public import CoreLean.WilsonLoop.Core.TorusSymm

/-!
# The coefficient of a family less its counterterm

Core (`BALABAN_CORE.tex`), `lem:cell-energy`: the coefficient `β` is linear, so that the coefficient of a family less the counterterm with the number `b` is `β(E) - b β(A)`, where `β(A)` is one up to an exponentially small error (`lem:action-coefficient`). It is small if `b` is a coefficient of the family up to a small error, and `|b|` is bounded by the bound of the terms, by the decay of the kernel.

* `polarisationBeta_sub_const_mul`: the linearity.
* `exists_norm_polarisationBeta_le_of_hasNearBounds`: the bound of the coefficient of a family.
* `norm_polarisationBeta_sub_const_mul_le`: the coefficient of a difference `F - b A`.
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField Polarisation _root_.CoreLean.GaugeGroup

section Linear

variable {d m : ℕ} [NeZero m] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The coefficient `β` is homogeneous** on the functions of class `C²` at `0`. -/
theorem polarisationBeta_const_mul {A : (Fin (d + 2) × (Fin (d + 2) → ZMod m) → V) → ℂ} (hA : ContDiffAt ℝ 2 A 0) (b : ℂ) :
    polarisationBeta (fun B ↦ b * A B) = b * polarisationBeta A := by
  have h1 : ∀ B₁ B₂, polarisation (fun B ↦ b * A B) B₁ B₂ = b * polarisation A B₁ B₂ := fun B₁ B₂ ↦ by
    rw [polarisation_eq_iteratedFDeriv, polarisation_eq_iteratedFDeriv]
    exact congrArg (· ![B₁, B₂]) (iteratedFDeriv_const_smul_apply' (a := b) hA)
  simp only [polarisationBeta, polarisationMoment, polarisationKernel, polarisationCoeff, h1, Finset.mul_sum, Finset.smul_sum, mul_smul_comm]

/-- **The coefficient `β` is linear** on the functions of class `C²` at `0`. -/
theorem polarisationBeta_sub_const_mul {F A : (Fin (d + 2) × (Fin (d + 2) → ZMod m) → V) → ℂ} (hF : ContDiffAt ℝ 2 F 0) (hA : ContDiffAt ℝ 2 A 0) (b : ℂ) :
    polarisationBeta (fun B ↦ F B - b * A B) = polarisationBeta F - b * polarisationBeta A := by
  have h1 : (fun B ↦ F B - b * A B) = F + fun B ↦ -b * A B := funext fun B ↦ by
    rw [Pi.add_apply]
    ring
  rw [h1, polarisationBeta_add hF (contDiffAt_const.mul hA), polarisationBeta_const_mul hA]
  ring

/-- **The coefficient of `F - b A`** is small if `b` is close to the coefficient of `F` and the coefficient of `A` is close to one. -/
theorem norm_polarisationBeta_sub_const_mul_le {F A : (Fin (d + 2) × (Fin (d + 2) → ZMod m) → V) → ℂ} (hF : ContDiffAt ℝ 2 F 0) (hA : ContDiffAt ℝ 2 A 0) (b : ℂ) {ε₁ ε₂ : ℝ} (h1 : ‖b - polarisationBeta F‖ ≤ ε₁) (h2 : ‖polarisationBeta A - 1‖ ≤ ε₂) :
    ‖polarisationBeta (fun B ↦ F B - b * A B)‖ ≤ ε₁ + (‖polarisationBeta F‖ + ε₁) * ε₂ := by
  have hb : ‖b‖ ≤ ‖polarisationBeta F‖ + ε₁ := by
    have := norm_add_le (polarisationBeta F) (b - polarisationBeta F)
    rw [add_sub_cancel] at this
    exact this.trans (add_le_add_right h1 _)
  have h3 : polarisationBeta F - b * polarisationBeta A = -(b - polarisationBeta F) - b * (polarisationBeta A - 1) := by ring
  rw [polarisationBeta_sub_const_mul hF hA, h3]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, norm_mul]
  exact add_le_add h1 (mul_le_mul hb h2 (norm_nonneg _) ((norm_nonneg _).trans hb))

end Linear

/-- A function with complex values which is, near `0`, a holomorphic function of class `C²` read along a real linear map is of class `C²` at `0`. -/
theorem contDiffAt_of_eventuallyEq_comp_complex {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {F : V → ℂ} {Φ : E → ℂ} (ι : V →L[ℝ] E) (hΦ : ContDiffAt ℂ 2 Φ 0) (hF : ∀ᶠ B in 𝓝 0, F B = Φ (ι B)) : ContDiffAt ℝ 2 F 0 :=
  (ContDiffAt.comp (g := Φ) 0 (by rw [map_zero]; exact hΦ.restrict_scalars ℝ) ι.contDiff.contDiffAt).congr_of_eventuallyEq hF

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The coefficient of a function of the real fields is bounded by the bound of the terms** (Core `prop:polarisation`(i)): for a simple group there is a number `C`, which depends on the group only, such that the coefficient of a function which is, near `0`, the function of the polarisation of a family with the facts of its single terms at the real data is bounded by the number `A` of the family times a function of the rate. -/
theorem exists_norm_polarisationBeta_le_of_hasNearBounds [CompactSpace G.carrier] (hsimple : G.IsSimple) (hG : G.LieInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : SeqDom} {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k} {c : ZoneChart S Q univ j hj} {E : TermFamily (N := N) S} {r A κ δ : ℝ}, HasNearBounds c E r A κ δ → 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ →
      ∀ {ρ : ℝ}, 0 < ρ → 2 * ρ ≤ δ → 2 * ρ * (S.L : ℝ) ^ S.mM ≤ 1 → ∀ {m : ℕ} [NeZero m] (hm : nn (hS S) S.mT S.k j = m) {F : (Fin 4 × Site m → LieSpace hG) → ℂ},
      (∀ᶠ B in 𝓝 0, F B = polPhi S c E (zoneField S Q hj hm B)) →
      ContDiffAt ℝ 2 F 0 ∧ ‖polarisationBeta (d := 2) F‖ ≤ C * (2 / (1 - Real.exp (-(ρ / 2 / 4)))) ^ 4 * A * expMoment 4 2 (ρ / 2) := by
  obtain ⟨C, hC, hcoeff⟩ := exists_torusCoefficients hG G.isClosed_mats (hsimple.simpleLie hG)
  refine ⟨N * C, mul_pos (Nat.cast_pos.2 (NeZero.pos N)) hC, fun {S Q j hj c E r A κ δ} h hκ {ρ} hρ hρδ hρM {m} _ hm {F} hF ↦ ?_⟩
  subst hm
  obtain ⟨P, hP, -, -, -, hdec⟩ := hcoeff h hκ hρ hρδ hρM
  have hΦ : ContDiffAt ℂ 2 (polPhi S c E) 0 := h.analyticAt_polPhi.contDiffAt
  refine ⟨contDiffAt_of_eventuallyEq_comp_complex (zoneField S Q hj rfl) hΦ hF, ?_⟩
  refine (norm_polarisationBeta_le (half_pos hρ) (isExpDecay_of_forall_le (C := N * C * (2 / (1 - Real.exp (-(ρ / 2 / 4)))) ^ 4 * A) (half_pos hρ).le fun x i ↦ ?_)).trans le_rfl
  rw [abs_norm, polarisationKernel, polarisationCoeff_eq_mul hsimple rfl hΦ hF hP, norm_mul, Complex.norm_natCast, mul_assoc (N : ℝ), mul_assoc (N : ℝ), mul_assoc (N : ℝ)]
  exact mul_le_mul_of_nonneg_left (polK_decay S Q hj P (half_pos hρ).le hdec 0 1 x i) (Nat.cast_nonneg _)

end CoreLean.WilsonLoop

end
