module

public import CoreLean.P3B29d
public import CoreLean.P3B26c

@[expose] public section

/-! # `lem:layer-pair`(i), P3B29e: `B ∈ 𝔤` for `G`-valued data

On a layer bond `c` of `Y`, `M(c) = M^i(𝐔)(c)V₀(c)⁻¹ ∈ G` when the data of `𝐔` lie in `G`, and `M(c) = e^{iB(c)}`
(`exp_principalLog`), so `‖M(c) − 1‖ ≤ e^{‖B‖} − 1 ≤ 2‖B‖`; for `‖B‖ ≤ r` this is within the radius of `log_mem_lie`,
the principal logarithm is the series `LogM` (`principalLog_eq_LogM`), and `B(c) = (1/i)LogM(M(c)) ∈ 𝔤`.
* `supportDeviation_mem_lie`. -/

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
/-- **`B ∈ 𝔤` for `G`-valued data** (see the module documentation). -/
theorem supportDeviation_mem_lie (G : GaugeGroup N) (hGc : IsClosed G.mats) :
    ∃ r : ℝ, 0 < r ∧ ∀ {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L}
      {hm : P.m₁ ≤ Q.mM} {Y : Set (Tor (ellT Q.L Q.mT))}
      {U V : SupportedConfig (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
        (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) N},
      SupportDeviationDefined hG Q P hm Y U V →
      (∀ c, layerData (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
        (supportedConfigValue _ _ V) c ∈ G.carrier) →
      (∀ c, supportData hG Q P hm Y U c ∈ G.carrier) →
      ‖supportDeviation hG Q P hm Y U V‖ ≤ r → ∀ c, supportDeviation hG Q P hm Y U V c ∈ G.lie := by
  obtain ⟨rl, hrl, hrl4, hlog⟩ := RelativeAverage.log_mem_lie G hGc
  refine ⟨rl / 2, by positivity, ?_⟩
  intro hG Q P hm Y U V hdef hVG hUG hB c
  have hBc : ‖supportDeviation hG Q P hm Y U V c‖ ≤ rl / 2 := (norm_le_pi_norm _ c).trans hB
  have hBc' := hBc
  unfold supportDeviation at hBc' ⊢
  by_cases hc : c ∈ retainedLayerBonds (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
      (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ''
        (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y))
  · rw [if_pos hc] at hBc' ⊢
    set M := supportDeviationMatrix hG Q P hm Y U V c with hMdef
    set Lg := principalLog M
    have hexp : NormedSpace.exp Lg = M := exp_principalLog (hdef c hc)
    have hL : Lg = Complex.I • ((-Complex.I) • Lg) := by
      rw [smul_smul]; simp
    have hnorm : ‖M - 1‖ ≤ rl := by
      rw [← hexp, hL]
      refine (BakerCampbellHausdorff.norm_exp_sub_one_le ℂ _).trans ?_
      rw [norm_smul, Complex.norm_I, one_mul]
      have hx0 : 0 ≤ ‖(-Complex.I) • Lg‖ := norm_nonneg _
      have hx1 : ‖(-Complex.I) • Lg‖ ≤ 1 := by linarith
      have := Real.abs_exp_sub_one_le (x := ‖(-Complex.I) • Lg‖) (by rw [abs_of_nonneg hx0]; exact hx1)
      rw [abs_of_nonneg hx0] at this
      linarith [(abs_le.1 this).2]
    -- `M(c)` as an element of `G`
    let Mu : Matˣ := layerData (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
      (supportedConfigValue _ _ V) c * (supportData hG Q P hm Y U c)⁻¹
    have hMu : (Mu : Mat) = M := by simp only [Mu, Units.val_mul, hMdef, supportDeviationMatrix]
    have hMuG : Mu ∈ G.carrier := G.carrier.mul_mem (hVG c) (G.carrier.inv_mem (hUG c))
    have hnorm' : ‖(Mu : Mat) - 1‖ ≤ rl := hMu ▸ hnorm
    obtain ⟨hmem, -, -⟩ := hlog Mu hMuG rl hnorm' le_rfl
    have hlt : ‖M - 1‖ < 1 := lt_of_le_of_lt hnorm (by linarith)
    have hPL : Lg = LogM M := principalLog_eq_LogM hlt
    rw [hPL]
    rw [hMu] at hmem
    have hI : (1 / Complex.I : ℂ) = -Complex.I := by rw [one_div, Complex.inv_I]
    rw [hI] at hmem
    exact hmem
  · rw [if_neg hc]
    exact G.zero_mem_lie

end CoreLean.RetainedSmallField

end
