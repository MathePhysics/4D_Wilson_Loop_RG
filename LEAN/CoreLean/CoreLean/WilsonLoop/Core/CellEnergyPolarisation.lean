module

public import CoreLean.WilsonLoop.Core.PairSpaceNearTrivial
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.LinePolarisation
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.CauchyEstimates
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.HolomorphicAnalytic
public import CoreLean.WilsonLoop.GaugeGroup.LieSubspace

/-!
# Polarisation of the energy of an affine field

Core `lem:cell-smooth`, "The quadratic part". The real line derivative defining
`cellEnergy` is the diagonal of a complex bilinear form on the span of the real
and imaginary curvatures. Thus four real curvatures suffice in `lem:cell-energy`.

## Main statements

`IsRegular.cellEnergy_bilinear` identifies the Hessian on a plane of curvatures.
`IsRegular.exists_norm_cellEnergy_le_sum` bounds the complex energy by four real energies.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator ComplexStarModule

noncomputable section

namespace CoreLean.WilsonLoop.RegularFamily

open RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] {C : CubeSystem} {P : PairSpaceParams N C G}
    {P₀ : DerivedConstants P.setting.hG C.L} {j : ℕ} {hj : j ≤ C.k}
    {E : RegularFamily N (C.pi j hj) (C.cells j hj)} {α₀ α₁ E₀ κ : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The cell sum on a complex plane of curvatures is twice differentiable at zero
(Core `lem:cell-smooth`, "The quadratic part"). -/
private theorem IsRegular.contDiffAt_cellSum_plane
    (hE : E.IsRegular G (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (β : ℝ) (Q S : Finset (Site C.size)) (o : Site C.size)
    (W : (ℂ × ℂ) →ₗ[ℂ] (Fin 4 → Fin 4 → Mat)) (hW : ∀ w μ ν, W w μ ν ∈ G.lieC) :
    ContDiffAt ℂ 2 (fun w ↦ E.cellSum (C.spacing 0) P.setting.hG β Q S
      (expMul (C.spacing 0 : ℂ) (constCurvatureForm (C.spacing 0) o (W w)) 1)) 0 := by
  let T := (constCurvatureForm (C.spacing 0) o).comp W
  have hT (w : ℂ × ℂ) (μ : Fin 4) (x : Site C.size) : T w μ x ∈ G.lieC := by
    simp only [T, LinearMap.comp_apply, constCurvatureForm_apply]
    exact (G.lieCSubmodule P.setting.hG).smul_mem _ ((G.lieCSubmodule P.setting.hG).sum_mem
      fun i _ ↦ (G.lieCSubmodule P.setting.hG).smul_mem _ (hW w i μ))
  exact (hE.analyticAt_cellSum_expMul_comp hP₀ hP hL hα₀ hα₁ β Q S (A := T)
    (T.toContinuousLinearMap.analyticAt _) (map_zero T) hT).contDiffAt

/-- Core `lem:cell-smooth`, "The quadratic part". The energy on any complex
plane of curvatures is the diagonal of a complex bilinear form. -/
theorem IsRegular.cellEnergy_bilinear
    (hE : E.IsRegular G (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (β : ℝ) (Q S : Finset (Site C.size)) (o : Site C.size)
    (W : (ℂ × ℂ) →ₗ[ℂ] (Fin 4 → Fin 4 → Mat)) (hW : ∀ w μ ν, W w μ ν ∈ G.lieC) :
    ∃ H : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) →L[ℂ] ℂ,
      ∀ v, E.cellEnergy (C.spacing 0) P.setting.hG β Q S o (W v) = H v v := by
  let f := fun w ↦ E.cellSum (C.spacing 0) P.setting.hG β Q S
    (expMul (C.spacing 0 : ℂ) (constCurvatureForm (C.spacing 0) o (W w)) 1)
  have hf := hE.contDiffAt_cellSum_plane hP₀ hP hL hα₀ hα₁ β Q S o W hW
  refine ⟨fderiv ℂ (fderiv ℂ f) 0, fun v ↦ ?_⟩
  have h := hf.iteratedDeriv_comp_ofReal_smul v
  rw [iteratedFDeriv_two_apply] at h
  simpa only [f, map_smul, cellEnergy] using h

/-- Core `lem:cell-smooth`, "The quadratic part". Use the four real curvatures
`A,B,A+B,A-B` for `F=A+iB`. The pointwise bound loses only a factor two, independent
of the torus and the scale. The same counterterm coefficient occurs throughout. -/
theorem IsRegular.exists_norm_cellEnergy_le_sum
    (hE : E.IsRegular G (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (β : ℝ) (Q S : Finset (Site C.size)) (o : Site C.size)
    {F : Fin 4 → Fin 4 → Mat} (hF : ∀ μ ν, F μ ν ∈ G.lieC)
    (hsk : ∀ μ ν, F ν μ = -F μ ν) {f : ℝ} (hb : ∀ μ ν, ‖F μ ν‖ ≤ f) :
    ∃ W : Fin 4 → Fin 4 → Fin 4 → Mat, (∀ i μ ν, W i μ ν ∈ G.lie) ∧
      (∀ i μ ν, W i ν μ = -W i μ ν) ∧ (∀ i μ ν, ‖W i μ ν‖ ≤ 2 * f) ∧
      ‖E.cellEnergy (C.spacing 0) P.setting.hG β Q S o F‖ ≤
        ∑ i, ‖E.cellEnergy (C.spacing 0) P.setting.hG β Q S o (W i)‖ := by
  let A : Fin 4 → Fin 4 → Mat := fun μ ν ↦ ℜ (F μ ν)
  let B : Fin 4 → Fin 4 → Mat := fun μ ν ↦ ℑ (F μ ν)
  have hA (μ ν) : A μ ν ∈ G.lie := GaugeGroup.realPart_mem_lie (hF μ ν)
  have hB (μ ν) : B μ ν ∈ G.lie := GaugeGroup.imaginaryPart_mem_lie (hF μ ν)
  have ha (μ ν) : A ν μ = -A μ ν := by simp [A, hsk μ ν]
  have hb' (μ ν) : B ν μ = -B μ ν := by simp [B, hsk μ ν]
  have h₁ (μ ν) : ‖A μ ν‖ ≤ f := (realPart.norm_le _).trans (hb μ ν)
  have h₂ (μ ν) : ‖B μ ν‖ ≤ f := (imaginaryPart.norm_le _).trans (hb μ ν)
  refine ⟨![A, B, A + B, A - B], ?_, ?_, ?_, ?_⟩
  · intro i μ ν
    fin_cases i
    · exact hA μ ν
    · exact hB μ ν
    · exact (G.lieSubmodule P.setting.hG).add_mem (hA μ ν) (hB μ ν)
    · exact (G.lieSubmodule P.setting.hG).sub_mem (hA μ ν) (hB μ ν)
  · intro i μ ν
    fin_cases i <;> simp [ha μ ν, hb' μ ν] <;> abel
  · intro i μ ν
    rw [two_mul]
    have hf := (norm_nonneg _).trans (hb μ ν)
    fin_cases i
    · exact (h₁ μ ν).trans (le_add_of_nonneg_right hf)
    · exact (h₂ μ ν).trans (le_add_of_nonneg_right hf)
    · exact (norm_add_le _ _).trans (add_le_add (h₁ μ ν) (h₂ μ ν))
    · exact (norm_sub_le _ _).trans (add_le_add (h₁ μ ν) (h₂ μ ν))
  · let W : (ℂ × ℂ) →ₗ[ℂ] (Fin 4 → Fin 4 → Mat) :=
      (LinearMap.fst ℂ ℂ ℂ).smulRight A + (LinearMap.snd ℂ ℂ ℂ).smulRight B
    have hw (w : ℂ × ℂ) : W w = w.1 • A + w.2 • B := rfl
    have hm (w : ℂ × ℂ) (μ ν) : W w μ ν ∈ G.lieC :=
      (G.lieCSubmodule P.setting.hG).add_mem
        ((G.lieCSubmodule P.setting.hG).smul_mem w.1 (GaugeGroup.lie_subset_lieC (hA μ ν)))
        ((G.lieCSubmodule P.setting.hG).smul_mem w.2 (GaugeGroup.lie_subset_lieC (hB μ ν)))
    have hdiff := hE.contDiffAt_cellSum_plane hP₀ hP hL hα₀ hα₁ β Q S o W hm
    let a : ℂ × ℂ := (1, 0)
    let b : ℂ × ℂ := (0, 1)
    have hua : W a = A := by simp [hw, a]
    have hub : W b = B := by simp [hw, b]
    have hs : A + Complex.I • B = F := funext fun μ ↦ funext fun ν ↦
      realPart_add_I_smul_imaginaryPart (F μ ν)
    have hpol := hdiff.iteratedDeriv_two_comp_ofReal_smul_add_I_smul a b
    simp only [map_smul, ← cellEnergy.eq_def] at hpol
    simp only [map_add, map_smul, map_sub, hua, hub, hs] at hpol
    rw [Fin.sum_univ_four, hpol, add_assoc]
    refine (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) ?_)
    rw [norm_smul, norm_div, Complex.norm_I, show ‖(2 : ℂ)‖ = 2 by norm_num,
      div_mul_eq_mul_div, one_mul]
    exact (half_le_self (norm_nonneg _)).trans (norm_sub_le _ _)

end CoreLean.WilsonLoop.RegularFamily
