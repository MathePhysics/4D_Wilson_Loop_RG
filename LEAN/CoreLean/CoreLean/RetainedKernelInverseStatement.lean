module

public import CoreLean.GaugeCoercive
public import CoreLean.PairDirichletLayerGeometry

@[expose] public section

/-! The physical inverse-entry theorem on determining sites and positive layer bonds. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex BlockFormDirichlet
open scoped InnerProductSpace Classical

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "EN" => EuclideanSpace ℂ (Fin N × Fin N)
local notation "RM[" S "]" => ((SeqDom.R S * SeqDom.L S ^ SeqDom.mM S : ℕ) : ℝ)

/-- A complex Hilbert–Schmidt value as its physical matrix. The use of
the unnormalised Euclidean norm changes every vector norm by the same
factor, so the induced operator norm on entries is unchanged. -/
def retainedKernelValue {G : GaugeGroup N} {hG : G.LieInput} (u : lieCE hG) : Mat :=
  flat.symm (u : EN)

/-- The entry of a finite operator, evaluated between a point source and
a coordinate projection. -/
def retainedKernelEntry {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ (L2 ι V)) (c p : ι) : V →L[ℂ] V :=
  let src : V →ₗ[ℂ] L2 ι V :=
    { toFun := single p
      map_add' := by
        intro u v
        exact PiLp.single_add 2 p
      map_smul' := by
        intro t u
        ext i
        by_cases h : i = p <;> simp [single, Pi.single_apply, h] }
  LinearMap.toContinuousLinearMap ((PiLp.projₗ 2 (fun _ : ι => V) c) ∘ₗ T ∘ₗ src)

/-- The physical hypotheses and conclusion for a fixed finite site or bond
index set. The real trace form is normalised as in the manuscript. -/
def RetainedKernelInverseOn {G : GaugeGroup N} (hG : G.LieInput)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (firstEnd : ι → Bp S) : Prop :=
  ∀ (δ κ γ θ₀ : ℝ), 0 < δ → δ ≤ 1 → 1 ≤ κ → 0 < γ → γ ≤ 1 → 0 < θ₀ →
    S.toContSeq.r1 (1 / 2) (δ / 2) ≤ RM[S] →
  ∀ (T₀ T₁ : ι → ι → (lieCE hG →L[ℂ] lieCE hG)),
    (∀ c p, ‖T₀ c p‖ ≤ κ * Real.exp (-(δ * dB S (firstEnd c) (firstEnd p)))) →
    (∀ μ : L2 ι (lieCE hG), (∀ c, μ.ofLp c ∈ lieW hG) →
      ∀ c, (kerApply T₀ μ).ofLp c ∈ lieW hG) →
    (∀ μ ν : L2 ι (lieCE hG), (∀ c, μ.ofLp c ∈ lieW hG) → (∀ c, ν.ofLp c ∈ lieW hG) →
      (∑ c, ntr (retainedKernelValue (μ.ofLp c) * retainedKernelValue ((kerApply T₀ ν).ofLp c))) =
        ∑ c, ntr (retainedKernelValue (ν.ofLp c) * retainedKernelValue ((kerApply T₀ μ).ofLp c))) →
    (∀ μ : L2 ι (lieCE hG), (∀ c, μ.ofLp c ∈ lieW hG) →
      γ * (∑ c, hs2 (retainedKernelValue (μ.ofLp c))) ≤
        (∑ c, ntr (retainedKernelValue (μ.ofLp c) * retainedKernelValue ((kerApply T₀ μ).ofLp c))).re) →
    (∀ (y : Bp S) (θ : ℝ), 0 ≤ θ → θ ≤ θ₀ →
      OpBound (V := lieCE hG) (conjKer (V := lieCE hG) θ (fun c => dB S (firstEnd c) y) T₁)
        (γ / 4)) →
    let T := kerLin (ι := ι) (V := lieCE hG) (T₀ + T₁)
    let θ := min θ₀ (min (δ / 2) (γ * δ / (24 * κ * S.toContSeq.c1 (1 / 2) (δ / 2))))
    IsUnit T ∧ ∀ c p, ‖retainedKernelEntry (Ring.inverse T) c p‖ ≤
      2 / γ * Real.exp (-(θ * dB S (firstEnd c) (firstEnd p)))

/-- The two index sets of the physical inverse-entry theorem. -/
def RetainedKernelInverseTheorem {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) : Prop :=
  (∀ X : Set (Bp S), letI := Fintype.ofFinite (↑X)
    RetainedKernelInverseOn hG (fun c : X => c.val)) ∧
  (4 * (S.L : ℝ) ≤ RM[S] → ∀ ΩD : Set (Tor (ellT S.L S.mT)),
    RetainedKernelInverseOn hG (fun c : retainedLayerBonds S ΩD => layerInitialCenter c.val))

end

end CoreLean.WalkLocal
