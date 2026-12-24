module

public import CoreLean.NestedBoxes5
public import CoreLean.CubeAnalytic
public import CoreLean.PrincipalMatrixLogarithmAnalytic

@[expose] public section

/-! # `lem:nested-boxes`(i): the real values and the holomorphy of `𝓡`

BALABAN_CORE.tex (`959793639893`), proof of `lem:nested-boxes`(i): "… `𝓡(B)(c)` is defined, holomorphic … For real `B`
the configuration `W` is a gauge field, its averages lie in `G`, and `𝓡(B)` has its values in `𝔤`."

At a retained bond `c` of `Z` the data of `W` is `u(B)(c₋)e^{iX}u(B)(c₊)^{−1}` (`zoneW_layer`, `zoneE_data_Z`) with
`X = B^Z(𝓗(B), 0)(c)`. For real `B` the form `𝓗(B)` is real and `u(B)` has its values in `G` (the chart), so that `X ∈ 𝔤`
(`boxB_real`) and the data lies in `G`, within `C_nτ/2 ⩽ r_l` of `id` (`nestR_bound`); its logarithm is in `i𝔤`
(`log_mem_lie`): `nestR_real`.
* `nestR_real`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet Logarithm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`𝓡(B)` is `𝔤`-valued for real `B`** (see the module documentation). -/
theorem nestR_real (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c rg : ℝ, 0 < c ∧ 0 < rg ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {Z Z' : Set (Tor (ellT S.L S.mT))} {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k),
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z → IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z' →
      Z ⊆ (zoneT S Q Z' j hj).Ω j →
    ∀ (c' : ZoneChart S Q Z' j hj) (B : LBond (zoneT S Q Z' j hj) → Mat),
      ‖B‖ < Q.P.C_d * cubeEps S Q → ‖B‖ ≤ rg → (∀ cb, B cb ∈ G.lie) →
    ∀ τ : ℝ, 0 < τ → τ ≤ c →
      (∀ μ y, (∃ z ∈ Z, dist (S.ef y) z ≤ sp S.L S.k j) → sp S.L S.k j * ‖zoneH c' B μ y‖ ≤ τ) →
      ∀ cb, nestR c' Z B cb ∈ G.lie := by
  classical
  obtain ⟨cN, Cn, rg, hcN, hCn, hrg, hNB⟩ := nestR_bound G hG hGc R₀ P₀ hP₀
  obtain ⟨cE, KE, hcE, hKE, hEZ⟩ := zoneE_data_Z G hG hGc R₀ P₀ hP₀
  obtain ⟨cR, hcR, hRe⟩ := boxB_real G hG hGc R₀ P₀ hP₀
  obtain ⟨rl, hrl, hrl4, hlog⟩ := RelativeAverage.log_mem_lie G hGc
  refine ⟨min (min cN (cE / 10)) (min (cR / 10) (rl / (Cn / 2 + 1))), rg,
    lt_min (lt_min hcN (by positivity)) (lt_min (by positivity) (by positivity)), hrg, ?_⟩
  intro S Q hSL hSame hϱ hM Z Z' j hj1 hj hZ hZ' hZtop c' B hBr hBg hBl τ hτ hτc hH cb
  have hBlC : ∀ cb, B cb ∈ G.lieC := fun cb => G.lie_subset_lieC (hBl cb)
  have hτN : τ ≤ cN := hτc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτE : 10 * τ ≤ cE := by
    have := hτc.trans ((min_le_left _ _).trans (min_le_right _ _)); linarith only [this]
  have hτR : 10 * τ ≤ cR := by
    have := hτc.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith only [this]
  have hτl : Cn / 2 * τ ≤ rl := by
    have := hτc.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith only [this, hτ, hCn]
  have hZb : ∀ μ x, x ∈ bondsOf (fineSet S Z) μ → sp S.L S.k j * ‖zoneH c' B μ x‖ ≤ τ := fun μ x hx =>
    hH μ x ⟨S.ef x, hx.1, by rw [dist_self]; exact (Lattices.sp_pos (k := S.k) S.Lpos j).le⟩
  by_cases hcb : cb ∈ retainedLayerBonds (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef '' ((zoneT S Q Z j hj).ef ⁻¹' Z))
  · -- the chart at real data
    obtain ⟨-, -, hAll⟩ := c'.move
    obtain ⟨-, -, -, -, -, -, -, -, hreal, -⟩ := hAll B hBr hBlC
    obtain ⟨hHr, hu, -⟩ := hreal hBl
    have hu' : ∀ x, zoneGauge c' B x ∈ G.carrier := hu
    have hHr' : ∀ μ x, zoneH c' B μ x ∈ G.lie := hHr
    -- the data of `e^{ia₀𝓗(B)}` is `e^{iX}` with `X ∈ 𝔤`
    obtain ⟨-, hdata⟩ := hEZ S Q hSL hSame hϱ hM hj1 hj hZ c' B hBr hBlC τ hτ hτE hZb
    have hA0 : ∀ μ x, x ∈ bondsOf (fineSet S Z) μ →
        sp S.L S.k j * ‖(0 : Form1 N (SequenceAverages.N0 S)) μ x‖ ≤ τ := fun μ x _ => by
      rw [show ‖(0 : Form1 N (SequenceAverages.N0 S)) μ x‖ = 0 by simp, mul_zero]; exact hτ.le
    have hX := hRe S Q hSL hSame hϱ hM hj1 hj hZ (zoneH c' B) 0 τ τ hτ.le hτ (by linarith only [hτR])
      (fun _ _ => G.zero_mem_lie) hHr' hA0 hZb cb
    have hMG : layerData (zoneT S Q Z j hj) (zoneW (S := S) c' B :
        Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) cb ∈ G.carrier := by
      rw [zoneW_layer Q hj c' B cb]
      show zoneGauge c' B (bondMinus (zoneT S Q Z j hj) cb) *
        layerData (zoneT S Q Z j hj) (zoneE (S := S) c' B : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) cb *
        (zoneGauge c' B (bondPlus (zoneT S Q Z j hj) cb))⁻¹ ∈ G.carrier
      rw [hdata cb hcb]
      exact G.carrier.mul_mem (G.carrier.mul_mem (hu' _) (RelativeAverage.exp_mem_of_lie G hX))
        (G.carrier.inv_mem (hu' _))
    have hMb := (hNB S Q hSL hSame hϱ hM hj1 hj hZ hZ' hZtop c' B hBr hBg hBlC τ hτ hτN hH cb).1 hcb
    obtain ⟨hlie, -, -⟩ := hlog _ hMG _ hMb hτl
    have hM1 : ‖((layerData (zoneT S Q Z j hj) (zoneW (S := S) c' B :
        Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) cb : Matˣ) : Mat) - 1‖ < 1 := by
      linarith only [hMb, hτl, hrl4]
    unfold nestR
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcb), principalLog_eq_LogM hM1,
      show (-Complex.I) = 1 / Complex.I by rw [one_div, Complex.inv_I]]
    exact hlie
  · unfold nestR
    rw [ite_eq_right_of_eq_false _ _ (eq_false hcb)]
    exact G.zero_mem_lie

end RetainedSmallField
end CoreLean

end
