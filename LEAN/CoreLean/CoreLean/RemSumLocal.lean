module

public import CoreLean.RemOrder
public import CoreLean.RemRegroup
public import Mathlib.Tactic.Monotonicity.Lemmas
public import BakerCampbellHausdorff.Dexp
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.CharP.Pi
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Finite.List
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.ZetaValues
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

/-! # `lem:remainder-local`(i): the remainder as the sum of the local terms

The proof of `lem:remainder-local`(i): "The sums over the cubes, the unions `Y₀`, the points, and the bonds are finite on
the torus, and `T₂` is linear; so `Σ_Y𝐕_g(Y) = E_g − T₂E_g` and `Σ_Y𝐕_J(Y) = E_J`. By `eq:fluctuation-weight` …
`T₂E_g = −½⟨A, C^*Δ^{(n)}CA⟩`, and `eq:remainder-local` follows."

Here the combinatorial part, for terms `t(□, σ)` (the terms of `eq:parameter-localisation` of the cube `□`, `σ` the
cells outside its centre `Y_c(□)`), `G_y` (the points of `Γ_{n+1}`, with their unions `Y_y`), and the terms `J_r` of
the Jacobian (with their unions `Y_r`): with
`𝐕_g(Y) = −g⁻²(Σ_{□ : Y_c(□) ⊆ Y}(t(□, Y∖Y_c(□)) − T₂t(□, Y∖Y_c(□))) + Σ_{y : Y_y = Y}(G_y − T₂G_y))` and
`𝐕_J(Y) = Σ_{r : Y_r = Y}J_r`, if `E_g = −g⁻²(Σ_□Σ_σt(□, σ) + Σ_yG_y − c)` (a constant `c`), `Σ_rJ_r = E_J`,
`E_g − T₂E_g = g⁻²R` (`Eg_T2`) and `𝐏 = E_J + g⁻²R` (`fluctRemainder_eq_bracket`), then `𝐏 = Σ_Y(𝐕_g(Y) + 𝐕_J(Y))`.
* `T2_sum`, `T2_affine`, `Vg`, `VJ`, `sum_local_terms`. -/

open Filter Topology

noncomputable section

namespace CoreLean
namespace RemainderLocal

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **`T₂` of a finite sum** of functions holomorphic at `0`. -/
theorem T2_sum {β : Type*} (s : Finset β) {f : β → (ι → F) → ℂ} (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0)
    (A : ι → F) : T2 (fun x => ∑ i ∈ s, f i x) A = ∑ i ∈ s, T2 (f i) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [T2]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [T2_add (hf i (Finset.mem_insert_self i s))
      (Finset.analyticAt_fun_sum _ fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-- **`T₂(af + c) = aT₂f + c`** for `f` holomorphic at `0`. -/
theorem T2_affine {f : (ι → F) → ℂ} (hf : AnalyticAt ℂ f 0) (a c : ℂ) (A : ι → F) :
    T2 (fun x => a * f x + c) A = a * T2 f A + c := by
  have e : T2 (fun x => a * f x + c) A = T2 (fun x => a * f x) A + c := by
    unfold T2
    have h1 : fderiv ℂ (fun x => a * f x + c) = fderiv ℂ (fun x => a * f x) :=
      funext fun x => fderiv_add_const c
    rw [h1]
    ring
  rw [e, T2_const_mul hf]

variable {α κ π ρ : Type*} [DecidableEq α]

/-- **`𝐕_g(Y)`**: the terms of the cubes whose centre lies in `Y`, regrouped by `Y`, and the terms of the points with
the union `Y`, each with its Taylor polynomial of degree `2` removed, times `−g⁻²`. -/
def Vg (g : ℂ) (K : Finset κ) (Yc : κ → Finset α) (t : κ → Finset α → (ι → F) → ℂ) (Py : Finset π)
    (Yy : π → Finset α) (Gy : π → (ι → F) → ℂ) (Y : Finset α) (A : ι → F) : ℂ :=
  -(g ^ 2)⁻¹ * ((∑ k ∈ K.filter (fun k => Yc k ⊆ Y), (t k (Y \ Yc k) A - T2 (t k (Y \ Yc k)) A)) +
    ∑ y ∈ Py.filter (fun y => Yy y = Y), (Gy y A - T2 (Gy y) A))

/-- **`𝐕_J(Y)`**: the terms of the Jacobian with the union `Y`. -/
def VJ (R : Finset ρ) (Yr : ρ → Finset α) (Jr : ρ → (ι → F) → ℂ) (Y : Finset α) (A : ι → F) : ℂ :=
  ∑ r ∈ R.filter (fun r => Yr r = Y), Jr r A

/-- **`eq:remainder-local` from the expansions**: `𝐏 = Σ_{Y ⊆ 𝒰}(𝐕_g(Y) + 𝐕_J(Y))`, for a finite universe `𝒰` of
cells which contains the centres of the cubes and the unions of the points and of the terms of the Jacobian. -/
theorem sum_local_terms (𝒰 : Finset α) (g : ℂ) (K : Finset κ) (Yc : κ → Finset α) (t : κ → Finset α → (ι → F) → ℂ)
    (Py : Finset π) (Yy : π → Finset α) (Gy : π → (ι → F) → ℂ) (R : Finset ρ) (Yr : ρ → Finset α)
    (Jr : ρ → (ι → F) → ℂ) (hYc : ∀ k ∈ K, Yc k ⊆ 𝒰) (hYy : ∀ y ∈ Py, Yy y ⊆ 𝒰) (hYr : ∀ r ∈ R, Yr r ⊆ 𝒰)
    (ht : ∀ k σ, AnalyticAt ℂ (t k σ) 0) (hG : ∀ y, AnalyticAt ℂ (Gy y) 0)
    (Eg EJ Rm Pf : (ι → F) → ℂ) (c : ℂ)
    (hEg : ∀ A, Eg A = -(g ^ 2)⁻¹ * ((∑ k ∈ K, ∑ σ ∈ 𝒰.powerset.filter
      (fun σ => Disjoint σ (Yc k)), t k σ A) + (∑ y ∈ Py, Gy y A) - c))
    (A : ι → F) (hEJ : ∑ r ∈ R, Jr r A = EJ A)
    (hT : Eg A - T2 Eg A = (g ^ 2)⁻¹ * Rm A) (hP : Pf A = EJ A + (g ^ 2)⁻¹ * Rm A) :
    Pf A = ∑ Y ∈ 𝒰.powerset, (Vg g K Yc t Py Yy Gy Y A + VJ R Yr Jr Y A) := by
  classical
  set Etot : (ι → F) → ℂ := fun x => (∑ k ∈ K, ∑ σ ∈ 𝒰.powerset.filter
      (fun σ => Disjoint σ (Yc k)), t k σ x) + ∑ y ∈ Py, Gy y x
  have hEa : AnalyticAt ℂ Etot 0 :=
    (Finset.analyticAt_fun_sum _ fun k _ => Finset.analyticAt_fun_sum _ fun σ _ => ht k σ).add
      (Finset.analyticAt_fun_sum _ fun y _ => hG y)
  -- `T₂E_tot = Σ_□Σ_σT₂t(□, σ) + Σ_yT₂G_y`
  have hTE : T2 Etot A = (∑ k ∈ K, ∑ σ ∈ 𝒰.powerset.filter
      (fun σ => Disjoint σ (Yc k)), T2 (t k σ) A) + ∑ y ∈ Py, T2 (Gy y) A := by
    show T2 (fun x => (∑ k ∈ K, ∑ σ ∈ 𝒰.powerset.filter
      (fun σ => Disjoint σ (Yc k)), t k σ x) + ∑ y ∈ Py, Gy y x) A = _
    rw [T2_add (Finset.analyticAt_fun_sum _ fun k _ => Finset.analyticAt_fun_sum _ fun σ _ => ht k σ)
      (Finset.analyticAt_fun_sum _ fun y _ => hG y), T2_sum Py (fun y _ => hG y) A,
      T2_sum K (fun k _ => Finset.analyticAt_fun_sum _ fun σ _ => ht k σ) A]
    congr 1
    exact Finset.sum_congr rfl fun k _ => T2_sum _ (fun σ _ => ht k σ) A
  -- `E_g − T₂E_g = −g⁻²(E_tot − T₂E_tot)`
  have hEg' : Eg = fun x => -(g ^ 2)⁻¹ * Etot x + (g ^ 2)⁻¹ * c := funext fun x => by rw [hEg x]; ring
  have hgT : Eg A - T2 Eg A = -(g ^ 2)⁻¹ * (Etot A - T2 Etot A) := by
    rw [hEg', T2_affine hEa]
    ring
  -- `Σ_Y𝐕_g(Y) = −g⁻²(E_tot − T₂E_tot)`
  have hVg : ∑ Y ∈ 𝒰.powerset, Vg g K Yc t Py Yy Gy Y A = -(g ^ 2)⁻¹ * (Etot A - T2 Etot A) := by
    unfold Vg
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hTE]
    congr 1
    have h1 := regroupU 𝒰 K Yc hYc (fun k σ => t k σ A - T2 (t k σ) A)
    have h2 : ∑ Y ∈ 𝒰.powerset, ∑ y ∈ Py.filter (fun y => Yy y = Y), (Gy y A - T2 (Gy y) A) =
        ∑ y ∈ Py, (Gy y A - T2 (Gy y) A) :=
      Finset.sum_fiberwise_of_maps_to (fun y hy => Finset.mem_powerset.2 (hYy y hy)) _
    rw [← h1, h2]
    simp only [Etot, Finset.sum_sub_distrib]
    ring
  -- `Σ_Y𝐕_J(Y) = E_J`
  have hVJ : ∑ Y ∈ 𝒰.powerset, VJ R Yr Jr Y A = EJ A := by
    unfold VJ
    rw [Finset.sum_fiberwise_of_maps_to (fun r hr => Finset.mem_powerset.2 (hYr r hr))]
    exact hEJ
  rw [Finset.sum_add_distrib, hVg, hVJ, ← hgT, hT, hP]
  ring

end RemainderLocal
end CoreLean
