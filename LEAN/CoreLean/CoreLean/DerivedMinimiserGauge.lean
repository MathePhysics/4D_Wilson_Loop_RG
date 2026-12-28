module

public import CoreLean.LIIt
public import CoreLean.SS6o
public import CoreLean.CubeRealIdentity
public import CoreLean.RelativeAverageCov

@[expose] public section

/-! # The derived configuration of a transformed pair

BALABAN_CORE.tex, `def:derived-minimiser`. For a gauge field `U`, a form `H` with values in `𝔤^c`, `𝐔 = e^{ia₀H}U`, and a gauge transformation `u` with
values in `G`, the derived configuration `U_{m,Z}(𝐔^u; U^u)` is on the bonds of the union `Z` of cubes the transform of `U_{m,Z}(𝐔; U)` by the
transformation `ū`, which is constant on the blocks of the determining set and equal to `u` at its points. Both pairs have a chart (`union_disc_chart`) with
the same constant `ε₁`, the deviation of the transformed pair is `Ad_uB` (`supportDeviation_gauge`), and the configurations of the charts are related by `ū`
(`chart_gauge_extend`).
* `derivedMinimiser_gauge`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete RetainedVariational RetainedGauge
  MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal WalkFamilies

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The derived configuration of a transformed pair** (see the module documentation). -/
theorem derivedMinimiser_gauge (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (l : ℕ) (hl : l ≤ S.k) (j' : ℕ), 1 ≤ j' → Q.mc + j' ≤ S.mT + S.k → ∀ (Z : Set (Tor (ellT S.L S.mT))),
      IsCubeUnion S (gridSide S (S.L ^ Q.mc) j') Z →
    ∀ (Ub : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G Ub → ∀ (c₀ c₁ : ℝ), 0 ≤ c₀ → 0 < c₁ →
      (S.L : ℝ) ^ 2 * c₀ ≤ c → (S.L : ℝ) * c₁ ≤ c →
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S Z) μ ν x →
        hs ((plaq Ub μ ν x : Mat) - 1) ≤ c₀ * (a0 S / sp S.L S.k l) ^ 2) →
    ∀ H : Form1 N (SequenceAverages.N0 S),
      (∀ μ x, x ∈ bondsOf (fineSet S Z) μ → H μ x ∈ G.lieC ∧ sp S.L S.k l * ‖H μ x‖ ≤ c₁) →
    ∀ u : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, u x ∈ G.carrier) →
      ∃ v : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, v x ∈ G.carrier) ∧ ∀ μ x, x ∈ bondsOf (fineSet S Z) μ →
        derivedMinimiser S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z (Ub.gauge u) ((AverageHolo.moveC Ub (aC S • H)).gauge u) μ x =
          (derivedMinimiser S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z Ub (AverageHolo.moveC Ub (aC S • H))).gauge v μ x := by
  have hh : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨cax, hcax, hAxC0⟩ := retained_support_axial_chart G hG hGc (hS R₀) hh
  obtain ⟨c1, K, hc1, hK, hDC⟩ := union_disc_chart G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c2, hc2, hCF⟩ := union_chart_facts G hG hGc hconn R₀ P₀ hP₀ hcax hK
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  refine ⟨min c1 c2, lt_min hc1 hc2, ?_⟩
  intro S Q hSL hSame hϱ hM l hl j' hj' hj'k Z hZ Ub hUb c₀ c₁ hc₀ hc₁ hc₀c hc₁c hPl H hH u hu
  obtain ⟨hcol, hRM, hTh, -, -, -, -, -, -, -, -, -, -⟩ := union_setting_facts hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hl hj' hj'k hZ
  -- the transformed data satisfy the same bounds
  have hUbu : LatticeKappa.IsGField G (Ub.gauge u) := fun μ x =>
    G.carrier.mul_mem (G.carrier.mul_mem (hu x) (hUb μ x)) (G.carrier.inv_mem (hu _))
  have hPlu : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S Z) μ ν x →
      hs ((plaq (Ub.gauge u) μ ν x : Mat) - 1) ≤ c₀ * (a0 S / sp S.L S.k l) ^ 2 := fun μ ν x hμν hP => by
    have e : (((plaq (Ub.gauge u) μ ν x : Matˣ) : Mat) - 1) = Ad (u x) (((plaq Ub μ ν x : Matˣ) : Mat) - 1) := by
      rw [plaq_gauge]
      simp only [Ad, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
    rw [e, GaugeGroup.hs_Ad (hu x)]
    exact hPl μ ν x hμν hP
  have hHu : ∀ μ x, x ∈ bondsOf (fineSet S Z) μ → AdF1 u H μ x ∈ G.lieC ∧ sp S.L S.k l * ‖AdF1 u H μ x‖ ≤ c₁ := fun μ x hx => by
    refine ⟨G.Ad_mem_lieC_of_mem (hu x) (hH μ x hx).1, ?_⟩
    show sp S.L S.k l * ‖Ad (u x) (H μ x)‖ ≤ c₁
    rw [GaugeGroup.opNorm_Ad (hu x)]
    exact (hH μ x hx).2
  have hmove : AverageHolo.moveC (Ub.gauge u) (aC S • AdF1 u H) = (AverageHolo.moveC Ub (aC S • H)).gauge u := by
    rw [← RelativeAverage.moveC_gauge]
    refine congrArg _ (funext fun μ => funext fun x => ?_)
    exact (Ad_smul (u x) (aC S) (H μ x)).symm
  -- the two charts
  obtain ⟨d, hd, hdτ⟩ := hDC S Q hSL hSame hϱ hM l hl j' hj' hj'k Z hZ Ub hUb c₀ c₁ hc₀ hc₁ (hc₀c.trans (min_le_left _ _))
    (hc₁c.trans (min_le_left _ _)) hPl 1 one_pos (fun _ => H) (fun _ _ => analyticAt_const) (fun _ _ => hH)
  obtain ⟨dk, hdk, hdkτ⟩ := hDC S Q hSL hSame hϱ hM l hl j' hj' hj'k Z hZ (Ub.gauge u) hUbu c₀ c₁ hc₀ hc₁
    (hc₀c.trans (min_le_left _ _)) (hc₁c.trans (min_le_left _ _)) hPlu 1 one_pos (fun _ => AdF1 u H) (fun _ _ => analyticAt_const)
    (fun _ _ => hHu)
  obtain ⟨hBn, hBl, -, hW⟩ := hdτ 0 (by rw [norm_zero]; exact one_pos)
  obtain ⟨-, -, -, hWk⟩ := hdkτ 0 (by rw [norm_zero]; exact one_pos)
  have hO := (hCF S Q hSL hSame hϱ hM l hl j' hj' hj'k Z hZ Ub hUb c₀ c₁ hc₀ hc₁ (hc₀c.trans (min_le_right _ _))
    (hc₁c.trans (min_le_right _ _)) hPl).2
  have hOk := (hCF S Q hSL hSame hϱ hM l hl j' hj' hj'k Z hZ (Ub.gauge u) hUbu c₀ c₁ hc₀ hc₁ (hc₀c.trans (min_le_right _ _))
    (hc₁c.trans (min_le_right _ _)) hPlu).2
  -- the number `ε₁`
  have hLc₁ : 0 < (S.L : ℝ) * c₁ := mul_pos (by exact_mod_cast S.Lpos) hc₁
  have hKL : 0 ≤ K * ((S.L : ℝ) * c₁) := mul_nonneg hK hLc₁.le
  have h2L : 0 ≤ 2 * ((S.L : ℝ) ^ 2 * c₀) := by positivity
  have hBε : K * ((S.L : ℝ) * c₁) < d.ε₁ := by rw [hd]; linarith only [hLc₁, hKL, h2L]
  have hε : 0 < d.ε₁ := hKL.trans_lt hBε
  have hεk : d.ε₁ = dk.ε₁ := hd.trans hdk.symm
  have hCd := Q.P.one_le_C_d
  have hnk := fun z => norm_devGauge (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) u hu z
  have hres : ∀ F : Config N (SequenceAverages.N0 S), supportGauge (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
      (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) F) u =
      restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) (F.gauge u) := fun F => supportGauge_restrict _ _ F u
  -- the deviation of the transformed pair
  have hdev := supportDeviation_gauge (hG := hG) (Q := derivedSeq S hG Q.P Q.mc l hl Q.mc_le Z) (P := Q.P) (hm := Q.m₁_le) (Y := Z)
    hcol hRM (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
      (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) Ub)
    (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
      (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) (AverageHolo.moveC Ub (aC S • H))) u
  have key := chart_gauge_extend hGc hComplex d dk u hu hcol hRM (cax := cax)
    (fun X α hα hαc hX => hAxC0 _ hTh hRM _ hcol X α hα hαc hX)
    (fun c hc => by
      have h := supportData_gauge (hG := hG) (Q := derivedSeq S hG Q.P Q.mc l hl Q.mc_le Z) (P := Q.P) (hm := Q.m₁_le) (Y := Z) hcol hRM
        (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) Ub) u c hc
      exact (congrArg (fun U' => supportData hG (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Z) Q.P Q.m₁_le Z U' c) (hres Ub)).symm.trans h) hε (le_mul_of_one_le_left hε.le hCd)
    (fun z hz => by
      rw [hnk, ← hεk]
      exact hz.trans_le (le_mul_of_one_le_left hε.le hCd))
    (fun z hz hzr => by
      obtain ⟨α, hα, hαc, h⟩ := hO z (by rw [← hd]; exact hz.le) hzr
      obtain ⟨α', hα', hα'c, h'⟩ := hOk (devGauge _ u z) (by rw [hnk, ← hd]; exact hz.le) fun c => GaugeGroup.Ad_mem_lie (hu _) (hzr c)
      exact ⟨α, α', hα, hα', hαc, hα'c, h, h'⟩)
    _ (hBn.trans_lt hBε) hBl
  refine ⟨blockConst (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) u, fun x => hu _, fun μ x hx => ?_⟩
  have h3 : supportDeviation hG (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Z) Q.P Q.m₁_le Z
      (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) (Ub.gauge u))
      (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) (AverageHolo.moveC (Ub.gauge u) (aC S • AdF1 u H))) =
      devGauge (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) u (supportDeviation hG (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Z) Q.P Q.m₁_le Z
        (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) Ub)
        (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) (AverageHolo.moveC Ub (aC S • H)))) :=
    (congrArg (fun F : Config N (SequenceAverages.N0 S) => supportDeviation hG (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Z) Q.P Q.m₁_le Z
      (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) (Ub.gauge u))
      (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) F)) hmove).trans <|
    (congrArg₂ (supportDeviation hG (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Z) Q.P Q.m₁_le Z) (hres Ub)
      (hres (AverageHolo.moveC Ub (aC S • H)))).symm.trans hdev
  rw [← hmove]
  refine (hWk μ x hx).trans ((congrArg (fun B => dk.moved B μ x) h3).trans ?_)
  have h2 := congrArg (fun X => supportedConfigValue (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
    (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) X μ x) key
  have hv : ∀ F : Config N (SequenceAverages.N0 (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)),
      supportedConfigValue (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z)
        (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) F) μ x = F μ x := fun F =>
    support_config_value_on _ _ F μ x hx
  refine (hv _).symm.trans (h2.trans ((hv _).trans ?_))
  exact congrArg (fun w => blockConst (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) u x * w *
    (blockConst (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) u (x + unit (SequenceAverages.N0 S) μ))⁻¹) ((hv _).trans (hW μ x hx).symm)

end RetainedSmallField
end CoreLean
