module

public import CoreLean.WilsonLoop.Core.TorusSymm

/-!
# The moments of the polarisation of the torus

Core (`BALABAN_CORE.tex`), `prop:polarisation`(iv), for a family with the facts of its single terms (`HasNearBounds`) of which the total is covariant at the real data near `0`: the second moments of the kernel are `β T_{μνκλ}` up to an exponentially small error, `β` the coefficient of the family.
In the proof of `lem:cell-energy`, "The moments", the family is the one less its counterterm, whose coefficient is small.

* `torusMomentError`: the error.
* `exists_torusMoments`: the coefficients of the polarisation, their invariance under the translations, and the second moments.
-/

@[expose] public section

open Set Filter Topology Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField RetainedGauge RetainedVariational Polarisation _root_.CoreLean.GaugeGroup

/-- **The error of the moments of a kernel on a torus with `n` points in each direction** which decays with the constant `A` and the rate `δ` (`moments_complex`). -/
def torusMomentError (δ A : ℝ) (n : ℕ) : ℝ := 51 * 5040 * (4 / δ) ^ 7 * Real.exp (5 * δ / 2) * A * Real.exp (-(δ * n / 4))

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The moments of the polarisation of the torus** (Core `prop:polarisation`(iv)): for a simple group there is a number `C`, which depends on the group only, such that for every family with the facts of its single terms and a total which is covariant at the real data near `0` the coefficients of the polarisation are a kernel `Π_{μν}(y - x)`,
whose second moments are `β T_{μνκλ}` up to `6 e`, with `β` the second moment of `Π_{12}` in the directions `1`, `2` and `e` the error of the decay. -/
theorem exists_torusMoments (hG : G.LieInput) [CompactSpace G.carrier] (hsimple : SimpleLie hG) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : SeqDom} {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k} {c : ZoneChart S Q univ j hj} {E : TermFamily (N := N) S} {r A κ δ : ℝ}, HasNearBounds c E r A κ δ → 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ →
      ∀ {ρ : ℝ}, 0 < ρ → 2 * ρ ≤ δ → 2 * ρ * (S.L : ℝ) ^ S.mM ≤ 1 → ∀ {m : ℕ} [NeZero m] (hm : nn (hS S) S.mT S.k j = m),
      (∀ h : LatticeSymm m, ∀ᶠ B in 𝓝 (0 : Fin 4 × Site m → LieSpace hG), polPhi S c E (zoneField S Q hj hm (h.fieldEquiv (LieSpace hG) B)) = polPhi S c E (zoneField S Q hj hm B)) →
      ∃ P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ,
        (∀ B₁ B₂, polForm S c E B₁ B₂ = ∑ b, ∑ b', P b b' * trace ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ))) ∧
        (∀ P' : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ, (∀ B₁ B₂, polForm S c E B₁ B₂ = ∑ b, ∑ b', P' b b' * trace ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ))) → P' = P) ∧
        (∀ μ ν (x y : Site (nn (hS S) S.mT S.k j)), P (zoneBond S Q hj x μ) (zoneBond S Q hj y ν) = polK S Q hj P μ ν (y - x)) ∧
        ∀ μ ν κ' l, ‖∑ x, polK S Q hj P μ ν x * ((nc x κ' : ℂ) * (nc x l : ℂ)) - (∑ x, polK S Q hj P 1 2 x * ((nc x 1 : ℂ) * (nc x 2 : ℂ))) * (invTensor μ ν κ' l : ℂ)‖ ≤
          6 * torusMomentError (ρ / 2) (C * (2 / (1 - Real.exp (-(ρ / 2 / 4)))) ^ 4 * A) (nn (hS S) S.mT S.k j) := by
  obtain ⟨C, hC, hcoeff⟩ := exists_torusCoefficients hG G.isClosed_mats hsimple
  refine ⟨C, hC, fun {S Q j hj c E r A κ δ} h hκ {ρ} hρ hρδ hρM {m} _ hm hcov ↦ ?_⟩
  obtain ⟨P, hP, huniq, hsym, hward, hdec⟩ := hcoeff h hκ hρ hρδ hρM
  have han := h.analyticAt_polPhi
  refine ⟨P, hP, huniq, coeff_eq_polK hsimple hm han hP hcov, ?_⟩
  have : NeZero (nn (hS S) S.mT S.k j) := ⟨by unfold nn; positivity⟩
  have hEven : Even (nn (hS S) S.mT S.k j) := by unfold nn; exact even_two_mul _
  exact (moments_complex (polK S Q hj P) hEven (fun μ lam ↦ (polK_ward S Q hj P hsym hward μ lam).1) (fun μ lam ↦ (polK_ward S Q hj P hsym hward μ lam).2)
    (fun ε hε π μ ν x ↦ polK_eq_rT hsimple hm han hP hcov hε π μ ν x) (half_pos hρ) (fun μ ν y i ↦ polK_decay S Q hj P (half_pos hρ).le hdec μ ν y i)).2.2

end CoreLean.WilsonLoop

end
