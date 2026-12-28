module

public import CoreLean.SRFam
public import CoreLean.LAPairRepInst
public import CoreLean.LADiffFamily

@[expose] public section

/-! # The quadruples of a holomorphic family of representatives

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy, invariance, and the background": "Let the forms of
representatives with the real part `U` depend holomorphically on a parameter. The quadruples `q₁` depend holomorphically
on it". For representatives `(q(t), U, A'(t))` of pairs on `Z` with one real part `U` (`𝐔(t) = e^{ia₀A'(t)}U` on the bonds
of `Z`) and forms `K(t)`, `ψ(t)`, `p(t)` holomorphic at `t₀`:
* `pairConfig_family_analyticAt`: the values of the configurations `𝐔(t)` and of their inverses are holomorphic;
* `repQuad_family_analyticAt`: the forms `(A'(t), K(t), ψ(t), p″(t))` by which `q₁(t)` is moved from `U`
  (`repQuad_eq_move`) are holomorphic (`Ds2_family_analyticAt`, `D0_family_analyticAt`).
* `pairConfig_family_analyticAt`, `repQuad_family_analyticAt`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] in
/-- **The configurations of a holomorphic family of representatives are holomorphic**, with their inverses. -/
theorem pairConfig_family_analyticAt (S : SeqDom) {Z : Set (Tor (ellT S.L S.mT))} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (qf : E → RetainedSmallField.PairOn (N := N) S Z)
    (U : SupportedConfig S (RetainedSmallField.fineSet S Z) N) (A'f : E → RetainedSmallField.XBonds S Z → Mat)
    {t₀ : E} (hrep : ∀ᶠ t in nhds t₀, ∀ b, (qf t).1 b = expU ((Complex.I * aC S) • A'f t b) * U b)
    (hA : AnalyticAt ℂ A'f t₀) :
    (∀ μ x, AnalyticAt ℂ (fun t => ((RetainedSmallField.pairConfig S (qf t) μ x : GLN) : Mat)) t₀) ∧
      ∀ μ x, AnalyticAt ℂ (fun t => (((RetainedSmallField.pairConfig S (qf t) μ x)⁻¹ : GLN) : Mat)) t₀ := by
  have hb : ∀ b, AnalyticAt ℂ (fun t => A'f t b) t₀ := fun b =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : RetainedSmallField.XBonds S Z => Mat) b).analyticAt _).comp hA
  refine ⟨fun μ x => ?_, fun μ x => ?_⟩
  · show AnalyticAt ℂ (fun t => ((supportedConfigValue S (RetainedSmallField.fineSet S Z) (qf t).1 μ x : GLN) : Mat)) t₀
    unfold supportedConfigValue
    by_cases h : (μ, x) ∈ supportBondSet S (RetainedSmallField.fineSet S Z)
    · simp only [dif_pos h]
      refine (((NormedSpace.exp_analytic _).comp ((hb ⟨(μ, x), h⟩).const_smul (c := Complex.I * aC S))).mul
        (analyticAt_const (v := ((U ⟨(μ, x), h⟩ : GLN) : Mat)))).congr (hrep.mono fun t ht => ?_)
      simp only [Function.comp_apply, ht, Units.val_mul, expU_val]
      rfl
    · simp only [dif_neg h]
      exact analyticAt_const
  · show AnalyticAt ℂ (fun t => (((supportedConfigValue S (RetainedSmallField.fineSet S Z) (qf t).1 μ x)⁻¹ : GLN) :
      Mat)) t₀
    unfold supportedConfigValue
    by_cases h : (μ, x) ∈ supportBondSet S (RetainedSmallField.fineSet S Z)
    · simp only [dif_pos h]
      refine ((analyticAt_const (v := (((U ⟨(μ, x), h⟩)⁻¹ : GLN) : Mat))).mul ((NormedSpace.exp_analytic _).comp
        ((hb ⟨(μ, x), h⟩).const_smul (c := Complex.I * aC S)).neg)).congr (hrep.mono fun t ht => ?_)
      simp only [Function.comp_apply, ht, mul_inv_rev, Units.val_mul, expU_inv, expU_val]
      rfl
    · simp only [dif_neg h, _root_.inv_one]
      exact analyticAt_const

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

/-- **The forms of the quadruples of a holomorphic family of representatives are holomorphic** (see the module
documentation). -/
theorem repQuad_family_analyticAt {Z : Set (Tor (ellT S.L S.mT))} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (qf : E → RetainedSmallField.PairOn (N := N) S Z) (U : SupportedConfig S (RetainedSmallField.fineSet S Z) N)
    (A'f : E → RetainedSmallField.XBonds S Z → Mat)
    {t₀ : E} (hrep : ∀ᶠ t in nhds t₀, ∀ b, (qf t).1 b = expU ((Complex.I * aC S) • A'f t b) * U b)
    (Kf : E → Form2 N (SequenceAverages.N0 S)) (ψf : E → Form0 N (SequenceAverages.N0 S))
    (pf : E → Form1 N (SequenceAverages.N0 S)) (hA : AnalyticAt ℂ A'f t₀) (hK : AnalyticAt ℂ Kf t₀)
    (hψ : AnalyticAt ℂ ψf t₀) (hp : AnalyticAt ℂ pf t₀) :
    AnalyticAt ℂ (fun t => (RetainedSmallField.formValue S Z (A'f t), Kf t, ψf t,
      (repQuad S n mw hmw' hC (qf t) U (Kf t) (ψf t) (pf t)).p)) t₀ := by
  obtain ⟨hV, hVi⟩ := pairConfig_family_analyticAt S qf U A'f hrep hA
  have hK' : ∀ μ ν x, AnalyticAt ℂ (fun t => Kf t μ ν x) t₀ := fun μ ν x => by
    have := (analyticAt_pi_iff.1 hK) μ
    have := (analyticAt_pi_iff.1 this) ν
    exact (analyticAt_pi_iff.1 this) x
  have hψ' : ∀ x, AnalyticAt ℂ (fun t => ψf t x) t₀ := fun x => (analyticAt_pi_iff.1 hψ) x
  have hp' : ∀ μ x, AnalyticAt ℂ (fun t => pf t μ x) t₀ := fun μ x => by
    have := (analyticAt_pi_iff.1 hp) μ
    exact (analyticAt_pi_iff.1 this) x
  have hU0 : ∀ μ x, AnalyticAt ℂ (fun _ : E => ((supportedConfigValue S (RetainedSmallField.fineSet S Z) U μ x : GLN) :
      Mat)) t₀ := fun _ _ => analyticAt_const
  have hU0i : ∀ μ x, AnalyticAt ℂ (fun _ : E => (((supportedConfigValue S (RetainedSmallField.fineSet S Z) U μ x)⁻¹ :
      GLN) : Mat)) t₀ := fun _ _ => analyticAt_const
  -- the form `A'` read on the torus is linear in `A'`
  set FV : (RetainedSmallField.XBonds S Z → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 S) :=
    LinearMap.toContinuousLinearMap
      { toFun := RetainedSmallField.formValue S Z
        map_add' := fun A B => by
          funext μ x; unfold RetainedSmallField.formValue
          by_cases h : (μ, x) ∈ supportBondSet S (RetainedSmallField.fineSet S Z)
          · simp only [Pi.add_apply, dif_pos h]
          · simp only [Pi.add_apply, dif_neg h, add_zero]
        map_smul' := fun c A => by
          funext μ x; unfold RetainedSmallField.formValue
          by_cases h : (μ, x) ∈ supportBondSet S (RetainedSmallField.fineSet S Z)
          · simp only [Pi.smul_apply, dif_pos h, RingHom.id_apply]
          · simp only [Pi.smul_apply, dif_neg h, smul_zero] } with hFV
  refine ((FV.analyticAt _).comp hA).prod (hK.prod (hψ.prod ?_))
  rw [analyticAt_pi_iff]; intro μ
  rw [analyticAt_pi_iff]; intro x
  show AnalyticAt ℂ (fun t => if RetainedSmallField.IsInteriorBond S (RetainedSmallField.fineSet S Z) μ x then
      pf t μ x + (Ds2 (aC S) (supportedConfigValue S (RetainedSmallField.fineSet S Z) U) (Kf t) μ x -
          Ds2 (aC S) (RetainedSmallField.pairConfig S (qf t)) (Kf t) μ x) +
        (D0 (aC S) (supportedConfigValue S (RetainedSmallField.fineSet S Z) U) (ψf t) μ x -
          D0 (aC S) (RetainedSmallField.pairConfig S (qf t)) (ψf t) μ x)
    else 0) t₀
  split_ifs
  · exact ((hp' μ x).add ((Ds2_family_analyticAt (aC S) _ hU0 hU0i Kf hK' μ x).sub
      (Ds2_family_analyticAt (aC S) _ hV hVi Kf hK' μ x))).add
      ((D0_family_analyticAt (aC S) _ hU0 hU0i ψf hψ' μ x).sub (D0_family_analyticAt (aC S) _ hV hVi ψf hψ' μ x))
  · exact analyticAt_const

end RetainedUnit
end CoreLean
