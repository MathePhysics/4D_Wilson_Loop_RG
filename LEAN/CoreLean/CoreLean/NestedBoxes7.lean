module

public import CoreLean.NestedBoxes6

@[expose] public section

/-! # `lem:nested-boxes`(i): the holomorphy of `𝓡`

BALABAN_CORE.tex (`959793639893`), proof of `lem:nested-boxes`(i): "`𝓡(B)(c)` is defined, holomorphic, and of a norm of
at most `16s`."

At a retained bond `c` of `Z`, `𝓡(B)(c) = (1/i)log(u(B)(c₋)D(B)u(B)(c₊)^{−1})` with the data `D(B)` of `e^{ia₀𝓗(B)}` at
`c` (`zoneW_layer`). For every `B` the configuration `e^{ia₀𝓗(B)}` agrees on the bonds of `Z` with the supported move of
the trivial configuration by the restriction of `𝓗(B)` (`supportMove`), whose data are holomorphic in the form
(`zone_dev_facts`); `𝓗(B)` and `u(B)` are holomorphic in `B` (the chart), the inverse is holomorphic on the invertible
matrices (`units_inv_analyticAt`), and the logarithm on the matrices within `1` of `id` (`principalLog_analyticAt`), the
data of `W` being within `C_nτ/2 < 1` of `id` (`nestR_bound`).
* `zoneE_restrict_move`, `nestR_analyticAt`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet Logarithm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`e^{ia₀𝓗(B)}` on the bonds of `Z` is the supported move of the trivial configuration by `𝓗(B)`.** -/
lemma zoneE_restrict_move {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) {Z Z' : Set (Tor (ellT S.L S.mT))}
    {j : ℕ} (hj : j ≤ S.k) (c' : ZoneChart S Q Z' j hj) (B : LBond (zoneT S Q Z' j hj) → Mat) :
    restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
        (zoneE (S := S) c' B : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) =
      supportMove (zoneOne S Q Z j hj) (fun b => zoneH c' B b.val.1 b.val.2) := by
  funext b
  obtain ⟨⟨μ, x⟩, hb⟩ := b
  show (zoneE (S := S) c' B) μ x = expU ((Complex.I * aC (zoneT S Q Z j hj)) • zoneH c' B μ x) * 1
  unfold zoneE
  rw [zoneOne_value S Q Z' hj]
  show expU (Complex.I • (aC (zoneT S Q Z' j hj) • zoneH c' B μ x)) * 1 = _
  rw [smul_smul]
  rfl

open Classical in
/-- **`B ↦ 𝓡(B)(c)` is holomorphic** (see the module documentation). -/
theorem nestR_analyticAt (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c rg : ℝ, 0 < c ∧ 0 < rg ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {Z Z' : Set (Tor (ellT S.L S.mT))} {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k),
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z → IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z' →
      Z ⊆ (zoneT S Q Z' j hj).Ω j →
    ∀ (c' : ZoneChart S Q Z' j hj) (B : LBond (zoneT S Q Z' j hj) → Mat),
      ‖B‖ < Q.P.C_d * cubeEps S Q → ‖B‖ ≤ rg → (∀ cb, B cb ∈ G.lieC) →
    ∀ τ : ℝ, 0 < τ → τ ≤ c →
      (∀ μ y, (∃ z ∈ Z, dist (S.ef y) z ≤ sp S.L S.k j) → sp S.L S.k j * ‖zoneH c' B μ y‖ ≤ τ) →
      ∀ cb, AnalyticAt ℂ (fun B' => nestR c' Z B' cb) B := by
  classical
  obtain ⟨cN, Cn, rg, hcN, hCn, hrg, hNB⟩ := nestR_bound G hG hGc R₀ P₀ hP₀
  obtain ⟨cD, KD, hcD, hKD, hDF⟩ := zone_dev_facts G hG hGc R₀ P₀ hP₀
  have hL : (0 : ℝ) < R₀.L := by exact_mod_cast R₀.Lpos
  refine ⟨min (min cN (cD / R₀.L)) (1 / (Cn / 2 + 1)), rg,
    lt_min (lt_min hcN (by positivity)) (by positivity), hrg, ?_⟩
  intro S Q hSL hSame hϱ hM Z Z' j hj1 hj hZ hZ' hZtop c' B hBr hBg hBl τ hτ hτc hH cb
  have hτN : τ ≤ cN := hτc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτD : (S.L : ℝ) * τ ≤ cD := by
    have := hτc.trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hL, mul_comm] at this
    rw [show (S.L : ℝ) = R₀.L by rw [hSL]]; exact this
  have hτ1 : Cn / 2 * τ < 1 := by
    have := hτc.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith only [this, hτ, hCn]
  by_cases hcb : cb ∈ retainedLayerBonds (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef '' ((zoneT S Q Z j hj).ef ⁻¹' Z))
  · -- the function at the retained bond
    have e : (fun B' => nestR c' Z B' cb) = fun B' => (-Complex.I) • principalLog
        ((layerData (zoneT S Q Z j hj) (zoneW (S := S) c' B' :
          Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) cb : Matˣ) : Mat) := by
      funext B'
      unfold nestR
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcb)]
    rw [e]
    -- the chart
    obtain ⟨-, -, hAll⟩ := c'.move
    obtain ⟨hHan, hHl, hU, -⟩ := hAll B hBr hBl
    have hu : ∀ x, AnalyticAt ℂ (fun B' => ((zoneGauge c' B' x : Matˣ) : Mat)) B := fun x => (hU x).1
    have hH' : AnalyticAt ℂ (fun B' => zoneH c' B') B := hHan
    -- the data of `e^{ia₀𝓗(B')}` at `cb`
    obtain ⟨hcol, hRM, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hZ
    have hD : ∀ B', ((layerData (zoneT S Q Z j hj)
        (zoneE (S := S) c' B' : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) cb : Matˣ) : Mat) =
        ((layerData (zoneT S Q Z j hj) (supportedConfigValue (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
          (supportMove (zoneOne S Q Z j hj) (fun b => zoneH c' B' b.val.1 b.val.2))) cb : Matˣ) : Mat) := fun B' => by
      rw [← zoneE_restrict_move Q hj c' B']
      have h := supportSetting_restricted_data (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) hcol hRM
        (zoneE (S := S) c' B' : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) cb hcb
      exact congrArg (fun M : Matˣ => (M : Mat)) h.symm
    have hUG : LatticeKappa.IsGField G (fun _ _ => (1 : Matˣ) : Config N (SequenceAverages.N0 S)) :=
      fun _ _ => G.carrier.one_mem
    have hPl : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S Z) μ ν x →
        hs ((plaq (fun _ _ => (1 : Matˣ) : Config N (SequenceAverages.N0 S)) μ ν x : Mat) - 1) ≤
          0 * (a0 S / sp S.L S.k j) ^ 2 := fun μ ν x _ _ => by
      rw [zero_mul]
      exact le_of_eq (by rw [show (fun _ _ => (1 : Matˣ)) = (RelativeAverage.oneC (N := N)) from rfl,
        LevelsBridge.plaq_oneC, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero])
    have hAb : ∀ b : supportBondSet (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z),
        sp S.L S.k j * ‖zoneH c' B b.val.1 b.val.2‖ ≤ τ := fun b =>
      hH _ _ ⟨S.ef b.val.2, b.2.1, by rw [dist_self]; exact (Lattices.sp_pos (k := S.k) S.Lpos j).le⟩
    obtain ⟨-, -, -, hDA, -, -⟩ := hDF S Q hSL hSame hϱ hM j hj1 hj Z hZ (fun _ _ => 1) hUG 0 τ le_rfl hτ
      (by rw [mul_zero]; exact hcD.le) hτD hPl (fun b => zoneH c' B b.val.1 b.val.2) (fun b => hHl _ _) hAb
    have hA'an : AnalyticAt ℂ (fun B' => (fun b : supportBondSet (zoneT S Q Z j hj)
        ((zoneT S Q Z j hj).ef ⁻¹' Z) => zoneH c' B' b.val.1 b.val.2)) B := by
      rw [analyticAt_pi_iff]
      intro b
      exact analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hH' b.val.1) b.val.2
    have hDan : AnalyticAt ℂ (fun B' => ((layerData (zoneT S Q Z j hj)
        (zoneE (S := S) c' B' : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) cb : Matˣ) : Mat)) B := by
      simp only [hD]
      exact (hDA cb).comp_of_eq hA'an rfl
    -- the data of `W` and its logarithm
    have hW : ∀ B', ((layerData (zoneT S Q Z j hj) (zoneW (S := S) c' B' :
        Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) cb : Matˣ) : Mat) =
        ((zoneGauge c' B' (bondMinus (zoneT S Q Z j hj) cb) : Matˣ) : Mat) *
          ((layerData (zoneT S Q Z j hj)
            (zoneE (S := S) c' B' : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) cb : Matˣ) : Mat) *
          (((zoneGauge c' B' (bondPlus (zoneT S Q Z j hj) cb))⁻¹ : Matˣ) : Mat) := fun B' => by
      rw [zoneW_layer Q hj c' B' cb]
      rfl
    have hWan : AnalyticAt ℂ (fun B' => ((layerData (zoneT S Q Z j hj) (zoneW (S := S) c' B' :
        Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) cb : Matˣ) : Mat)) B := by
      simp only [hW]
      exact ((hu _).mul hDan).mul (CoreLean.RelativeAverage.inv_analyticAt (hu _))
    have hMb := (hNB S Q hSL hSame hϱ hM hj1 hj hZ hZ' hZtop c' B hBr hBg hBl τ hτ hτN hH cb).1 hcb
    have hlogan := principalLog_analyticAt (principalLog_domain_of_norm_lt_one (hMb.trans_lt hτ1))
    exact (hlogan.comp_of_eq hWan rfl).const_smul (c := -Complex.I)
  · have e : (fun B' => nestR c' Z B' cb) = fun _ => 0 := by
      funext B'
      unfold nestR
      rw [ite_eq_right_of_eq_false _ _ (eq_false hcb)]
    rw [e]
    exact analyticAt_const

end RetainedSmallField
end CoreLean

end
