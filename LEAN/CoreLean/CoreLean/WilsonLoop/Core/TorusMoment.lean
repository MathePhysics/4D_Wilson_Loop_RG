module

public import CoreLean.WilsonLoop.Core.CollectedFamily
public import CoreLean.WilsonLoop.Core.KernelSymbol
public import CoreLean.WilsonLoop.Core.PolarisationSum

/-!
# The coefficient `β(𝐄)` of a family of regular terms on the torus

Core `def:polarisation` attaches to a family `𝐄` of regular terms at the scale `j` on the torus the
coefficient `β(𝐄) = Σ_x Π_{12}(x) x₁x₂ / a_j²` (`eq:coefficient`) of the function
`B ↦ Σ_z 𝐄(U_j(e^{iB}), z)` of the unit fields `B` of `T^{(j)}`, with the minimal configurations
`U_j(e^{iB})` of the sequence `Ω₁ = ⋯ = Ω_j = 𝕋` (`eq:moved-minimiser`).  [WL] defines the
coefficient `β^c_{k+1}` of the second family as the limit over the tori of `𝔗_∞` of the
coefficients `β(𝐄^{(k+1)}_{c,m})` (`eq:beta-definition`), and bounds it by
`|β(𝐄^{(k+1)}_c)| ≤ C₉ C_δ E^c_{k+1}`, `C_δ = Σ_{y ∈ ℤ⁴} |y|² e^{-δ₄|y|}` (the proof of
`prop:coefficients`(i), from Core `prop:polarisation`(i)).

## Main definitions

* `CoreLean.WilsonLoop.RegularFamily.torusTotal`: `B ↦ Σ_z 𝐄(𝕋, U(B), z)`, the sum of the terms over
  the torus at the configuration `U(B)` of a unit field.
* `CoreLean.WilsonLoop.RegularFamily.torusMoment`: its coefficient `β(𝐄)` (`polarisationBeta`).

## Main statements

* `norm_polarisationMoment_le`, `norm_polarisationBeta_le`: a kernel with the decay
  `‖Π_{μν}(x)‖ ≤ C e^{-δ|x̃|_∞}` has second moments and coefficient at most
  `C Σ_{y ∈ ℤ^d} |y|_∞² e^{-δ|y|_∞}` (`expMoment`), uniformly in the torus: the bound of the
  proof of [WL] `prop:coefficients`(i), with values in any normed space
  (`norm_sum_valMinAbs_mul_valMinAbs_smul_le` of `Core/KernelSymbol.lean`).
* `RegularFamily.torusMoment_add`: `β` is additive on the families whose totals are `C²`.
* `RegularFamily.torusMoment_ofPolymer`, `RTermFamily.torusMoment_collect`,
  `CubeSystem.torusMoment_secondFamily`: the coefficient of a family which divides a function
  equally among the points is that of the sum of the function over the domains; that of a
  collected family is that of the sum of the `𝐑`-terms over all the domains (Core
  `lem:collected-terms`(iii)); and so for the second family of a step.
* `RegularFamily.norm_torusMoment_le`: `|β(𝐄)| ≤ C C_δ` under the decay `C e^{-δ|x|}` of the
  kernel of the family, which Core `prop:polarisation`(i) gives with `C = C₉ E₀`.

## Implementation notes

* **The configurations `U(B)` are an argument.**  The Core reads the family at the minimal
  configurations `U_j(e^{iB})` of the torus sequence (`torusBackground` of
  `Core/TorusBackground.lean` at the data `e^{iB}`); the definitions here take any map `U` from the
  unit fields to the configurations, and the coefficient of the Core is the one at that map.
* **The units.**  The moments are taken in the units of the lattice of the unit fields, as
  `polarisationBeta`; for the unit fields of `T^{(j)}` these are the units `a_j` of
  `eq:coefficient`.
* The decay of the kernel (Core `prop:polarisation`(i)) is a hypothesis of
  `norm_torusMoment_le`, in the form `IsExpDecay` of `Core/KernelSymbol.lean`; for the families of
  regular terms of upstream's presentation it is `exists_polarisationKernel_bounds`
  (`Core/RegularTermsPolarisation.lean`).

## References

* Core `def:polarisation`, `eq:coefficient`, `prop:polarisation`(i), `lem:collected-terms`(iii),
  `thm:collected-step`(i).
* [WL] `eq:beta-definition`, `eq:beta-split`, `prop:coefficients` and its proof.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-! ### The coefficient of a decaying kernel -/

section Moments

variable {d n : ℕ} [NeZero n] {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The second moments of a decaying kernel are bounded uniformly in the torus**, for a function
with values in any normed space: if `‖Π_{μν}(x)‖ ≤ C e^{-δ|x̃|_∞}`, then
`‖Σ_x Π_{μν}(x) x̃_κ x̃_λ‖ ≤ C Σ_{y ∈ ℤ^d} |y|_∞² e^{-δ|y|_∞}`. -/
theorem norm_polarisationMoment_le {F : (Fin d × (Fin d → ZMod n) → E) → W} {μ ν : Fin d}
    {C δ : ℝ} (hδ : 0 < δ) (hK : IsExpDecay C δ fun x ↦ ‖polarisationKernel F μ ν x‖)
    (κ l : Fin d) : ‖polarisationMoment F μ ν κ l‖ ≤ C * expMoment d 2 δ :=
  norm_sum_valMinAbs_mul_valMinAbs_smul_le hδ hK κ l

/-- **The coefficient of a decaying kernel** (the proof of [WL] `prop:coefficients`(i), from Core
`prop:polarisation`(i)): if `‖Π_{12}(x)‖ ≤ C e^{-δ|x̃|_∞}`, then
`‖β(F)‖ ≤ C C_δ`, `C_δ = Σ_{y ∈ ℤ^d} |y|_∞² e^{-δ|y|_∞}`. -/
theorem norm_polarisationBeta_le {F : (Fin (d + 2) × (Fin (d + 2) → ZMod n) → E) → W} {C δ : ℝ}
    (hδ : 0 < δ) (hK : IsExpDecay C δ fun x ↦ ‖polarisationKernel F 0 1 x‖) :
    ‖polarisationBeta F‖ ≤ C * expMoment (d + 2) 2 δ :=
  norm_polarisationMoment_le hδ hK 0 1

end Moments

/-! ### The coefficient of a family on the torus -/

namespace RegularFamily

variable {N n p : ℕ} [NeZero n] {π c : CubeGrid n} {G : GaugeGroup N} (a : ℂ)
  (hG : G.LieInput) {V : Type*} (U : (Fin 4 × Site p → V) → Config N n)

/-- **The sum of the terms of a family over the torus at the configurations of the unit fields**
(Core `def:polarisation`, with the sum `eq:regular-covariance`): `B ↦ Σ_z 𝐄(𝕋, U(B), z)`, the sum
over the points `z` of the lattice of the terms of the domains `X ∋ z` at the pairs
`(U(B)|_X, J(U(B))|_X)`.  The Core's map is `B ↦ U_j(e^{iB})`. -/
def torusTotal (E : RegularFamily N π c) (B : Fin 4 × Site p → V) : ℂ :=
  ∑ z, E.sumIn a hG univ (U B) z

@[simp]
theorem torusTotal_add (E E' : RegularFamily N π c) :
    (E + E').torusTotal a hG U = E.torusTotal a hG U + E'.torusTotal a hG U := by
  funext B
  simp [torusTotal, sum_add_distrib]

@[simp]
theorem torusTotal_zero : (0 : RegularFamily N π c).torusTotal a hG U = 0 := by
  funext B
  simp [torusTotal]

/-- **The total of a family which divides a function equally among the points** is the sum of the
function over the domains. -/
theorem torusTotal_ofPolymer (h : c.side ∣ π.side)
    (F : (X : Finset π.Idx) → PairOn N (π.unionSites X) → ℂ) :
    (ofPolymer c F).torusTotal a hG U =
      fun B ↦ ∑ X ∈ Cubes.domains π.num, F X (PairOn.ofCurrent a hG (π.unionSites X) (U B)) := by
  funext B
  exact sum_sumIn_univ_ofPolymer a hG (U B) h F

variable [NeZero p] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The coefficient `β(𝐄)` of a family of regular terms on the torus** (Core `def:polarisation`,
`eq:coefficient`): the coefficient `polarisationBeta` of `B ↦ Σ_z 𝐄(𝕋, U(B), z)`.  At the minimal
configurations `U = U_j(e^{iB})` of the torus sequence it is the Core's `β(𝐄)`, and on the tori of
`𝔗_∞` its limit for the second family is the coefficient `β^c` of [WL] `eq:beta-definition`. -/
def torusMoment (E : RegularFamily N π c) : ℂ :=
  polarisationBeta (d := 2) (E.torusTotal a hG U)

@[simp]
theorem torusMoment_zero : (0 : RegularFamily N π c).torusMoment a hG U = 0 := by
  rw [torusMoment, torusTotal_zero, polarisationBeta_zero]

/-- **`β` is additive** on the families whose totals are of class `C²` at `0` ([WL]
`eq:beta-split`: "the moment is linear in the family"). -/
theorem torusMoment_add {E E' : RegularFamily N π c}
    (hE : ContDiffAt ℝ 2 (E.torusTotal a hG U) 0) (hE' : ContDiffAt ℝ 2 (E'.torusTotal a hG U) 0) :
    (E + E').torusMoment a hG U = E.torusMoment a hG U + E'.torusMoment a hG U := by
  rw [torusMoment, torusTotal_add, polarisationBeta_add hE hE']
  rfl

/-- The coefficient of a family which divides a function equally among the points is that of the
sum of the function over the domains. -/
theorem torusMoment_ofPolymer (h : c.side ∣ π.side)
    (F : (X : Finset π.Idx) → PairOn N (π.unionSites X) → ℂ) :
    (ofPolymer c F).torusMoment a hG U = polarisationBeta (d := 2) fun B ↦
      ∑ X ∈ Cubes.domains π.num, F X (PairOn.ofCurrent a hG (π.unionSites X) (U B)) := by
  rw [torusMoment, torusTotal_ofPolymer a hG U h]

/-- **The coefficient of a family with a decaying kernel** ([WL] the proof of
`prop:coefficients`(i): `|β(𝐄^{(k+1)}_c)| ≤ C₉ C_δ E^c_{k+1}`): if the kernel of the total decays
as `C e^{-δ|x̃|_∞}` (Core `prop:polarisation`(i), with `C = C₉ E₀` for a family with the bound
`E₀`), then `|β(𝐄)| ≤ C C_δ`, `C_δ = Σ_{y ∈ ℤ⁴} |y|_∞² e^{-δ|y|_∞}`. -/
theorem norm_torusMoment_le (E : RegularFamily N π c) {C δ : ℝ} (hδ : 0 < δ)
    (hK : IsExpDecay C δ fun x ↦ ‖polarisationKernel (E.torusTotal a hG U) 0 1 x‖) :
    ‖E.torusMoment a hG U‖ ≤ C * expMoment 4 2 δ :=
  norm_polarisationBeta_le (d := 2) hδ hK

end RegularFamily

namespace RTermFamily

variable {N p : ℕ} [NeZero p] {C : CubeSystem} {j : ℕ} {hj : j ≤ C.k}
  (R : RTermFamily N (C.pi j hj)) {m : ℕ} (hjm : j ≤ m) (hm : m ≤ C.k) {G : GaugeGroup N} (a : ℂ)
  (hG : G.LieInput) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] (U : (Fin 4 × Site p → V) → Config N C.size)

/-- **The coefficient of a collected family is that of the sum of the `𝐑`-terms** over all the
domains of their scale (Core `lem:collected-terms`(iii), first sentence), for a family of the
width `0`, or `3` with `D ≥ 2`. -/
theorem torusMoment_collect (hw : R.FitsCollection (m - j)) :
    (R.collect hjm hm).torusMoment a hG U = polarisationBeta (d := 2) fun B ↦
      ∑ X ∈ Cubes.domains (C.pi j hj).num, R X (PairOn.ofCurrent a hG (R.sites X) (U B)) := by
  unfold RegularFamily.torusMoment RegularFamily.torusTotal
  simp_rw [sum_sumIn_collect R hjm hm a hG _ hw]

end RTermFamily

namespace CubeSystem

variable {N p : ℕ} [NeZero p] {C : CubeSystem} (ρ : CollectionRadii)
  (R : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)) {n : ℕ} (hn : n + 1 ≤ C.k)
  (inc : (X : Finset (C.pi (n + 1) hn).Idx) → PairOn N ((C.pi (n + 1) hn).unionSites X) → ℂ)
  {G : GaugeGroup N} (a : ℂ) (hG : G.LieInput) {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (U : (Fin 4 × Site p → V) → Config N C.size)

/-- **The coefficient of the second family of a step** (Core `thm:collected-step`(i), [WL]
`eq:beta-definition`): `β(𝐄^{(n+1)}_c)` is the coefficient of the sum over the domains of the
increment of the fluctuation integral and of the `𝐑`-terms of the scales collected at `n + 1`. -/
theorem torusMoment_secondFamily
    (hw : ∀ j (hj : j ≤ C.k), (R j hj).FitsCollection (ρ.depth C j)) :
    (secondFamily ρ R hn inc).torusMoment a hG U = polarisationBeta (d := 2) fun B ↦
      ∑ X ∈ Cubes.domains (C.pi (n + 1) hn).num,
          inc X (PairOn.ofCurrent a hG ((C.pi (n + 1) hn).unionSites X) (U B)) +
        ∑ j : Fin (n + 1), if 1 ≤ (j : ℕ) ∧ ρ.collectScale C j = n + 1 then
          ∑ X ∈ Cubes.domains (C.pi j (by omega)).num,
            R j (by omega) X (PairOn.ofCurrent a hG ((R j (by omega)).sites X) (U B)) else 0 := by
  unfold RegularFamily.torusMoment RegularFamily.torusTotal
  simp_rw [sum_sumIn_secondFamily ρ R hn inc a hG _ hw]

end CubeSystem

end WilsonLoop

end CoreLean
