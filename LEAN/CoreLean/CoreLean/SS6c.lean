import CoreLean.SS6b
import CoreLean.LP4m
import CoreLean.P3B26c

/-! # `prop:space-stability`(ii), SS6c: holomorphy along the disc

Proof of (ii): "So the deviation `B_τ` [...] is defined, holomorphic in `τ` [...] `U_{m,Z}(𝐔_τ; U) = (e^{ia₀𝓗_τ}U₀)^{w_τ}`
[...] holomorphic in `τ` on the disc `|τ| < R`" and "The function `φ(λ) ≔ ℓ(P(Rλ) − P(0))/(...)` is holomorphic on the
unit disc". A family of configurations whose values are holomorphic in a parameter has holomorphic plaquettes
(`plaq_family_analyticAt`: products and inverses of units, `analyticAt_inverse`) and a holomorphic current
(`current_family_analyticAt`: `J = D^*F`, `F = a⁻²π(imW(U(∂p)))`, `π` linear); the configuration `U(B)` of a chart,
along the deviations of a holomorphic family of forms, is holomorphic (`moved_param_analyticAt`:
`chart_moved_analyticAt` after `deviation_param_analyticAt`).
* `inv_family_analyticAt`, `plaq_family_analyticAt`, `current_family_analyticAt`, `moved_param_analyticAt`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem inv_family_analyticAt (f : E → GLN) {z : E} (hf : AnalyticAt ℂ (fun z' => (f z' : Mat)) z) :
    AnalyticAt ℂ (fun z' => (((f z')⁻¹ : GLN) : Mat)) z := by
  have hI := analyticAt_inverse (𝕜 := ℂ) (f z)
  have e : (fun z' => (((f z')⁻¹ : GLN) : Mat)) = fun z' => Ring.inverse ((f z' : GLN) : Mat) := by
    funext z'; rw [Ring.inverse_unit]
  rw [e]
  exact AnalyticAt.comp_of_eq (g := Ring.inverse) hI hf rfl

theorem Ad_family_analyticAt (f : E → GLN) (g : E → Mat) {z : E} (hf : AnalyticAt ℂ (fun z' => (f z' : Mat)) z)
    (hg : AnalyticAt ℂ g z) : AnalyticAt ℂ (fun z' => Ad (f z') (g z')) z := by
  simp only [Ad]
  exact (hf.mul hg).mul (inv_family_analyticAt f hf)

/-- The projection `π` onto `𝔤^c` is holomorphic (it is `ℂ`-linear on a finite-dimensional space). -/
theorem piProj_analyticAt (hG : G.LieInput) (X0 : Mat) : AnalyticAt ℂ (piProj hG) X0 := by
  let πL : Mat →ₗ[ℂ] Mat := { toFun := piProj hG, map_add' := proj_add hG, map_smul' := proj_smul hG }
  have h := (LinearMap.toContinuousLinearMap πL).analyticAt X0
  rwa [LinearMap.coe_toContinuousLinearMap'] at h

variable {n : ℕ} [NeZero n]

/-- **The plaquettes of a holomorphic family of configurations are holomorphic.** -/
theorem plaq_family_analyticAt (W : E → Config N n) {z : E}
    (h : ∀ μ x, AnalyticAt ℂ (fun z' => (W z' μ x : Mat)) z) (μ ν : Fin 4) (x : Site n) :
    AnalyticAt ℂ (fun z' => (plaq (W z') μ ν x : Mat)) z := by
  simp only [plaq_eq, Units.val_mul]
  exact (((h μ x).mul (h ν _)).mul (inv_family_analyticAt (fun z' => W z' μ (x + unit n ν)) (h μ _))).mul
    (inv_family_analyticAt (fun z' => W z' ν x) (h ν x))

/-- The linear map `X ↦ a⁻²π(X/(2i))` of the curvature is holomorphic. -/
theorem curvLin_analyticAt (a : ℂ) (hG : G.LieInput) (X0 : Mat) :
    AnalyticAt ℂ (fun X : Mat => (a ^ 2)⁻¹ • piProj hG ((1 / (2 * Complex.I) : ℂ) • X)) X0 := by
  let L : Mat →ₗ[ℂ] Mat :=
    { toFun := fun X => (a ^ 2)⁻¹ • piProj hG ((1 / (2 * Complex.I) : ℂ) • X)
      map_add' := fun X Y => by rw [smul_add, proj_add, smul_add]
      map_smul' := fun c X => by
        simp only [RingHom.id_apply]
        rw [smul_comm (1 / (2 * Complex.I) : ℂ) c X, proj_smul, smul_comm] }
  have h := (LinearMap.toContinuousLinearMap L).analyticAt X0
  rwa [LinearMap.coe_toContinuousLinearMap'] at h

omit [NeZero N] in
theorem curv_eq (a : ℂ) (hG : G.LieInput) (U : Config N n) (ν κ : Fin 4) (y : Site n) :
    curv a hG U ν κ y = (a ^ 2)⁻¹ • piProj hG ((1 / (2 * Complex.I) : ℂ) •
      (((plaq U ν κ y : GLN) : Mat) - (((plaq U ν κ y)⁻¹ : GLN) : Mat))) := rfl

/-- **The current of a holomorphic family of configurations is holomorphic.** -/
theorem current_family_analyticAt (a : ℂ) (hG : G.LieInput) (W : E → Config N n) {z : E}
    (h : ∀ μ x, AnalyticAt ℂ (fun z' => (W z' μ x : Mat)) z) (μ : Fin 4) (x : Site n) :
    AnalyticAt ℂ (fun z' => current a hG (W z') μ x) z := by
  have hcurv : ∀ ν κ y, AnalyticAt ℂ (fun z' => curv a hG (W z') ν κ y) z := fun ν κ y => by
    have hp := plaq_family_analyticAt W h ν κ y
    have hpi := inv_family_analyticAt (fun z' => plaq (W z') ν κ y) hp
    have hc := (curvLin_analyticAt a hG _).comp (hp.sub hpi)
    have e : (fun z' => curv a hG (W z') ν κ y) =
        (fun X : Mat => (a ^ 2)⁻¹ • piProj hG ((1 / (2 * Complex.I) : ℂ) • X)) ∘
          (fun z' => ((plaq (W z') ν κ y : GLN) : Mat) - (((plaq (W z') ν κ y)⁻¹ : GLN) : Mat)) :=
      funext fun z' => curv_eq a hG (W z') ν κ y
    rw [e]
    exact hc
  have hterm : ∀ ν, AnalyticAt ℂ (fun z' => if ν ≠ μ then
      a⁻¹ • (Ad ((W z').val ⟨x, ν, false⟩) (curv a hG (W z') ν μ (x - unit n ν)) - curv a hG (W z') ν μ x)
      else (0 : Mat)) z := fun ν => by
    by_cases hν : ν ≠ μ
    · simp only [hν, ne_eq, not_false_eq_true, ↓reduceIte]
      have hv : ∀ z', (W z').val ⟨x, ν, false⟩ = (W z' ν (x - unit n ν))⁻¹ := fun z' => by simp [Config.val]
      simp only [hv]
      exact (analyticAt_const (v := a⁻¹)).smul ((Ad_family_analyticAt (fun z' => (W z' ν (x - unit n ν))⁻¹) _
        (inv_family_analyticAt (fun z' => W z' ν (x - unit n ν)) (h ν _)) (hcurv ν μ _)).sub (hcurv ν μ x))
    · push Not at hν
      simp only [hν, ne_eq, not_true_eq_false, ↓reduceIte]
      exact analyticAt_const
  have hs := Finset.analyticAt_sum (𝕜 := ℂ) Finset.univ (fun ν _ => hterm ν)
  convert hs using 1
  funext z'
  simp only [current, Ds2, Dbw, Finset.sum_apply]

section Chart

variable {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L} {hm : P.m₁ ≤ Q.mM}
  {Y : Set (Tor (ellT Q.L Q.mT))}

local notation "T" => retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
local notation "Yf" => SeqDom.ef T ⁻¹' Y

open Classical in
/-- **The configuration of a chart along the deviations of a holomorphic family of forms is holomorphic.** -/
theorem moved_param_analyticAt {U V : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U V)
    (A : E → supportBondSet T Yf → Mat) (z : E) (hA : AnalyticAt ℂ A z)
    (hdef : SupportDeviationDefined hG Q P hm Y U (supportMove U (A z)))
    (hD : ∀ cb : LBond T, AnalyticAt ℂ (fun A'' : supportBondSet T Yf → Mat =>
      ((layerData T (supportedConfigValue T Yf (supportMove U A'')) cb : Matˣ) : Mat)) (A z))
    (hsm : ‖supportDeviation hG Q P hm Y U (supportMove U (A z))‖ < P.C_d * d.ε₁)
    (hl : ∀ c, supportDeviation hG Q P hm Y U (supportMove U (A z)) c ∈ G.lieC) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 T)) :
    AnalyticAt ℂ (fun z' => ((d.moved (supportDeviation hG Q P hm Y U (supportMove U (A z'))) μ x : Matˣ) : Mat))
      z :=
  (chart_moved_analyticAt d _ hsm hl μ x).comp_of_eq (deviation_param_analyticAt U A z hA hdef hD) rfl

end Chart

end RetainedSmallField
end CoreLean

end
