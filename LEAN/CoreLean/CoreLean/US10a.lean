module

public import CoreLean.Algebra
public import Mathlib.Tactic.Monotonicity.Lemmas
public import BakerCampbellHausdorff.AnalyticLog
public import BakerCampbellHausdorff.Dexp
public import BakerCampbellHausdorff.ExpBounds
public import BakerCampbellHausdorff.Lie
public import BakerCampbellHausdorff.LogExp
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.CharP.Pi
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Ring.Action.Pointwise.Finset
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Finite.List
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.Interval.Finset.Box
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

/-! # `lem:unit-second-entry`, US10a: the inverse of `x + Γ_S(𝐔, 𝐉)` from that of `x + Γ_S(𝐔, 0)`

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, (iii): "the family `(𝒲_κ)` is an expansion of
`𝒲 := -(Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0))(x + Γ_S(𝐔, 0))^{-1}`, so that `I - 𝒲` is invertible ... Since
`x + Γ_S(𝐔, 𝐉) = (I - 𝒲)(x + Γ_S(𝐔, 0))`, this operator is invertible, with the inverse
`(x + Γ_S(𝐔, 0))^{-1}(I - 𝒲)^{-1}`". The inverse of `x + Γ_S(𝐔, 0)` is given on the `𝔤^c`-valued functions on `S`
only (`lem:unit-inverse-walks`(iv)): `Inv₀ = 1_S Inv₀ 1_S`, and for `𝔤^c`-valued `μ`, `Inv₀μ` is `𝔤^c`-valued,
`Γ₀Inv₀μ = 1_Sμ` and `Inv₀Γ₀μ = 1_Sμ`, where `Γ₀ = x1_S + Γ_S(𝐔, 0)`. With `D = Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)`,
`1_SD = D = D1_S`, `D` with `𝔤^c`-valued outputs, and `P` the inverse of `I - 𝒲`, `𝒲 = -DInv₀`, the operator
`Inv := Inv₀P` has the same properties for `Γ₀ + D`: `Pμ = μ + 𝒲Pμ` is `𝔤^c`-valued with `μ`;
`(Γ₀ + D)Inv₀Pμ = 1_SPμ - 𝒲Pμ = 1_Sμ` since `1_S𝒲 = 𝒲`; and `(I - 𝒲)Γ₀μ = Γ₀μ + DInv₀Γ₀μ = (Γ₀ + D)μ`, so that
`Inv(Γ₀ + D)μ = Inv₀Γ₀μ = 1_Sμ`.
* `inv_perturb_restricted`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

include hG in
/-- **The inverse of `Γ₀ + D` on the `𝔤^c`-valued functions on `S`** from that of `Γ₀`. -/
theorem inv_perturb_restricted {ι : Type*} (R Dop Γ₀ Inv₀ P : (ι → Mat) →L[ℂ] (ι → Mat))
    (hRR : R.comp R = R) (hRD : R.comp Dop = Dop) (hDR : Dop.comp R = Dop) (hDl : ∀ ν c, Dop ν c ∈ G.lieC)
    (hI₀ : Inv₀ = R.comp (Inv₀.comp R))
    (h₀ : ∀ μ : ι → Mat, (∀ c, μ c ∈ G.lieC) →
      (∀ c, Inv₀ μ c ∈ G.lieC) ∧ Γ₀ (Inv₀ μ) = R μ ∧ Inv₀ (Γ₀ μ) = R μ)
    (hP1 : (ContinuousLinearMap.id ℂ _ - (-(Dop.comp Inv₀))).comp P = ContinuousLinearMap.id ℂ _)
    (hP2 : P.comp (ContinuousLinearMap.id ℂ _ - (-(Dop.comp Inv₀))) = ContinuousLinearMap.id ℂ _) :
    Inv₀.comp P = R.comp ((Inv₀.comp P).comp R) ∧
      ∀ μ : ι → Mat, (∀ c, μ c ∈ G.lieC) →
        (∀ c, (Inv₀.comp P) μ c ∈ G.lieC) ∧ (Γ₀ + Dop) ((Inv₀.comp P) μ) = R μ ∧
          (Inv₀.comp P) ((Γ₀ + Dop) μ) = R μ := by
  have hRR' : ∀ ν, R (R ν) = R ν := fun ν => DFunLike.congr_fun hRR ν
  have hRD' : ∀ ν, R (Dop ν) = Dop ν := fun ν => DFunLike.congr_fun hRD ν
  have hDR' : ∀ ν, Dop (R ν) = Dop ν := fun ν => DFunLike.congr_fun hDR ν
  have hI₀' : ∀ ν, Inv₀ ν = R (Inv₀ (R ν)) := fun ν => DFunLike.congr_fun hI₀ ν
  have hRI : ∀ ν, R (Inv₀ ν) = Inv₀ ν := fun ν => by rw [hI₀' ν, hRR']
  have hIR : ∀ ν, Inv₀ (R ν) = Inv₀ ν := fun ν => by rw [hI₀' (R ν), hRR', ← hI₀']
  -- the two inverse identities pointwise
  have e1 : ∀ ν, P ν + Dop (Inv₀ (P ν)) = ν := fun ν => by
    have := DFunLike.congr_fun hP1 ν
    simpa [sub_neg_eq_add] using this
  have e2 : ∀ ν, P (ν + Dop (Inv₀ ν)) = ν := fun ν => by
    have := DFunLike.congr_fun hP2 ν
    simpa [sub_neg_eq_add] using this
  have hPR : ∀ ν, P (R ν) = R (P ν) := fun ν => by
    have h : R (P ν) + Dop (Inv₀ (R (P ν))) = R ν := by
      rw [hIR]
      conv_rhs => rw [← e1 ν]
      rw [map_add, hRD']
    rw [← h, e2]
  have hmem : ∀ X : Mat, X ∈ GaugeGroup.lieCSubmodule hG ↔ X ∈ G.lieC := fun X => GaugeGroup.mem_lieCSubmodule hG
  refine ⟨ContinuousLinearMap.ext fun ν => ?_, fun μ hμ => ?_⟩
  · simp only [ContinuousLinearMap.comp_apply]
    rw [hPR, hIR, hRI]
  · set ν := P μ with hν
    have hνμ : ν = μ - Dop (Inv₀ ν) := by rw [eq_sub_iff_add_eq]; exact e1 μ
    have hνl : ∀ c, ν c ∈ G.lieC := fun c => by
      rw [hνμ, Pi.sub_apply]
      exact (hmem _).1 (Submodule.sub_mem _ ((hmem _).2 (hμ c)) ((hmem _).2 (hDl _ c)))
    obtain ⟨hIl, hΓI, -⟩ := h₀ ν hνl
    refine ⟨fun c => (show Inv₀ ν c ∈ G.lieC from hIl c), ?_, ?_⟩
    · show Γ₀ (Inv₀ ν) + Dop (Inv₀ ν) = R μ
      have hRν : R ν = R μ - Dop (Inv₀ ν) := by
        have h1 : R ν = R (μ - Dop (Inv₀ ν)) := congrArg R hνμ
        rw [h1, map_sub, hRD']
      rw [hΓI, hRν]
      abel
    · show Inv₀ (P (Γ₀ μ + Dop μ)) = R μ
      have h : Γ₀ μ + Dop μ = Γ₀ μ + Dop (Inv₀ (Γ₀ μ)) := by rw [(h₀ μ hμ).2.2, hDR']
      rw [h, e2, (h₀ μ hμ).2.2]

end WalkFamilies
end CoreLean

end
