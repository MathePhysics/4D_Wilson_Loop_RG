module

public import CoreLean.P3B26b

@[expose] public section

/-! # `lem:layer-pair`(i), P3B26c: `B` and `𝐔^Y` are holomorphic in `A'`

For every chart `d` at `𝐔 = e^{ia₀A'}U`, given that the data `M^j(e^{ia₀A''}U)(c)` are holomorphic in `A''` at `A'`
(P3B26b): the deviation `B(A'') = (1/i)Log(M(e^{ia₀A''}U)(c)V₀(c)⁻¹)` is holomorphic at `A'`, the matrix lying in the
domain of the principal logarithm there (`d.defined`, `principalLog_analyticAt`); `𝓗` is holomorphic at `B(A')` (the
chart's `move`, `B ∈ 𝔤^c`, `‖B‖ < C_dε₁`); so `𝐔^Y = e^{ia₀𝓗(B(A''))}U₀` is holomorphic at `A'`.
* `chart_deviation_analyticAt`, `chart_critical_analyticAt`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  LatticeKappa WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`B` is holomorphic in `A'`.** -/
theorem chart_deviation_analyticAt {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L}
    {hm : P.m₁ ≤ Q.mM} {Y : Set (Tor (ellT Q.L Q.mT))}
    {U V : SupportedConfig (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
      (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) N}
    (d : SupportChart hG Q P hm Y U V)
    (A' : supportBondSet (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
      (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) → Mat)
    (hV : V = supportMove U A')
    (hD : ∀ cb, AnalyticAt ℂ (fun A'' => ((layerData (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
      (supportedConfigValue _ _ (supportMove U A'')) cb : Matˣ) : Mat)) A') :
    AnalyticAt ℂ (fun A'' => supportDeviation hG Q P hm Y U (supportMove U A'')) A' := by
  rw [analyticAt_pi_iff]
  intro cb
  unfold supportDeviation
  by_cases hcb : cb ∈ retainedLayerBonds (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
      (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ''
        (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y))
  · simp only [if_pos hcb]
    have hspec := d.defined cb hcb
    rw [hV] at hspec
    refine AnalyticAt.fun_const_smul ?_
    have hM : AnalyticAt ℂ (fun A'' => supportDeviationMatrix hG Q P hm Y U (supportMove U A'') cb) A' := by
      unfold supportDeviationMatrix
      exact (hD cb).mul analyticAt_const
    exact AnalyticAt.comp_of_eq (g := principalLog)
      (f := fun A'' => supportDeviationMatrix hG Q P hm Y U (supportMove U A'') cb)
      (principalLog_analyticAt hspec) hM rfl
  · simp only [if_neg hcb]
    exact analyticAt_const

open Classical in
/-- **`𝐔^Y` is holomorphic in `A'`.** -/
theorem chart_critical_analyticAt {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L}
    {hm : P.m₁ ≤ Q.mM} {Y : Set (Tor (ellT Q.L Q.mT))}
    {U V : SupportedConfig (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
      (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) N}
    (d : SupportChart hG Q P hm Y U V)
    (A' : supportBondSet (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
      (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) → Mat)
    (hV : V = supportMove U A')
    (hBlie : ∀ c, supportDeviation hG Q P hm Y U V c ∈ G.lieC)
    (hB : AnalyticAt ℂ (fun A'' => supportDeviation hG Q P hm Y U (supportMove U A'')) A') (μ : Fin 4) (x) :
    AnalyticAt ℂ (fun A'' => ((d.criticalAt (supportMove U A'') μ x : Matˣ) : Mat)) A' := by
  obtain ⟨-, -, hAll⟩ := d.move
  obtain ⟨hAan, -⟩ := hAll (supportDeviation hG Q P hm Y U V) d.small hBlie
  have hB' : supportDeviation hG Q P hm Y U (supportMove U A') = supportDeviation hG Q P hm Y U V := by rw [hV]
  -- the form `𝓗(B(A''))`
  rw [← hB'] at hAan
  have hF : AnalyticAt ℂ (fun A'' => d.fieldAt (supportMove U A'')) A' := by
    unfold SupportChart.fieldAt
    exact AnalyticAt.comp_of_eq (f := fun A'' => supportDeviation hG Q P hm Y U (supportMove U A'')) hAan hB rfl
  have hFμx : AnalyticAt ℂ (fun A'' => d.fieldAt (supportMove U A'') μ x) A' := by
    have h1 := (analyticAt_pi_iff.1 hF) μ
    exact (analyticAt_pi_iff.1 h1) x
  unfold SupportChart.criticalAt
  simp only [AverageHolo.moveC, Units.val_mul, expU_val, Pi.smul_apply]
  exact ((NormedSpace.exp_analytic _).comp_of_eq ((hFμx.fun_const_smul (c := aC _)).fun_const_smul
    (c := Complex.I)) rfl).fun_mul analyticAt_const

end CoreLean.RetainedSmallField

end
