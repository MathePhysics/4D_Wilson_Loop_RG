module

public import CoreLean.BoxData1
public import CoreLean.NearHolo
public import CoreLean.NearPartSizes

@[expose] public section

/-! # `lem:box-data`(i) and (ii): holomorphy, the bound of the derivative, and the real values

BALABAN_CORE.tex (`959793639893`), `lem:box-data`: "(i) `B^Z(𝐀)` is defined, it is a holomorphic function of `𝐀` … If
`𝐔` is a gauge field and `𝐀` has its values in `𝔤`, then `B^Z(𝐀)` has its values in `𝔤`. (ii) The derivative of `B^Z` at
`𝐀` in the direction `δ𝐀` satisfies `‖DB^Z(𝐀)[δ𝐀]‖_∞ ⩽ 2hα'₂/ρ_d`", with the proof: "If `α'₂ > 0`, let `ε` be a complex
number with `|ε| ⩽ ρ_d/(8hα'₂)` and `𝐀_ε ≔ 𝐀 + εδ𝐀` … the function `B^Z(𝐀_ε)(c)` is defined, holomorphic in `ε` … At
`ε = 0` this is the bound of (i), and Cauchy's estimate on the disc gives `‖DB^Z(𝐀)[δ𝐀](c)‖ ⩽ (1/4)·8hα'₂/ρ_d`. … If `𝐔`
is a gauge field, `𝔥` has its values in `𝔤`; if also `𝐀` does, the matrices `e^{ia₀𝐀(b)}e^{ia₀𝔥(b)}` lie in `G`, their
logarithms in `i𝔤` (Lemma `lem:logarithm`(ii)), the averages in `G`, and so `B^Z(𝐀)` has its values in `𝔤`."

As `nearB_pair_analyticAt` and `nearB_sizes` for `□₀`, with the zone `Z` (`zone_setting_facts`) and the hypotheses on
`𝐀`, `δ𝐀`, and `𝔥` in the unit `a_j` on the bonds of `Z` (the gain `h` of the core, see `BoxData1`): `(𝔥, 𝐀) ↦ B^Z(𝐀)` is
holomorphic (`boxB_pair_analyticAt`), and on the disc `|ε| < (α + γ + α')/α'` the bound of `boxB_bound` gives Cauchy's
estimate `‖DB^Z(𝐀)[δ𝐀]‖_∞ ⩽ K'α'` (`boxB_sizes`). For `𝔤`-valued `𝐀` and `𝔥` the form `A(𝐀) = a₀^{−1}Ψ(a₀𝐀, a₀𝔥)` is
`𝔤`-valued (`psi_mem_lie`), and the deviation of a real moved configuration is real (`zone_dev_facts`): `boxB_real`.
* `boxB_pair_analyticAt`, `boxB_sizes`, `boxB_real`. -/

open Set Metric Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  StepCubes Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`(𝔥, 𝐀) ↦ B^Z(𝐀)` is holomorphic** (as `nearB_pair_analyticAt`). -/
theorem boxB_pair_analyticAt (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k),
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z →
    ∀ (h A : Form1 N (SequenceAverages.N0 S)) (β α : ℝ), 0 ≤ β → 0 < α → 32 * (9 * α + β) ≤ 1 →
      (S.L : ℝ) * (9 * α + β) ≤ c → (∀ μ x, A μ x ∈ G.lieC) → (∀ μ x, h μ x ∈ G.lieC) →
      (∀ μ x, x ∈ bondsOf (fineSet S Z) μ → sp S.L S.k j * ‖h μ x‖ ≤ β) →
      (∀ μ x, x ∈ bondsOf (fineSet S Z) μ → sp S.L S.k j * ‖A μ x‖ ≤ α) →
      SupportDeviationDefined hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le Z) Q.P Q.m₁_le Z (zoneOne S Q Z j hj)
          (restrictSupport (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)
            (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A))) →
      AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
        boxB Q Z j hj p.1 p.2) (h, A) := by
  classical
  obtain ⟨cA, hcA, hDA⟩ := supported_data_analyticAt G hG hGc (hS R₀) (by
    change 1 ≤ (R₀.L - 1) / 2; have := R₀.three_le_L; omega)
  refine ⟨cA, hcA, ?_⟩
  intro S Q hSL hSame hϱ hM Z j hj1 hj hZ h A β α hβ hα hsmall hLc hAl hhl hhb' hAb hdef
  have ha := a0_pos S
  obtain ⟨hcol, hRM, hSh, -, -, hmT, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hZ
  set A₁ : Form1 N (SequenceAverages.N0 S) := A with hA₁
  have hA₁l : ∀ μ x, A₁ μ x ∈ G.lieC := hAl
  have hhb : ∀ i (b : Fin 4 × Site (SequenceAverages.N0 S)),
      b ∈ supportBondSet (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' (zoneT S Q Z j hj).Ω i ∩
        (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)) → sp S.L S.k i * ‖h b.1 b.2‖ ≤ β := fun i b hb => by
    have hij : i ≤ j := by
      by_contra hlt
      have := hb.1.1
      rw [show (zoneT S Q Z j hj).Ω i = ∅ from zoneT_Ω_empty Q Z hj (by omega)] at this
      exact this
    exact (mul_le_mul_of_nonneg_right (sp_mono (S := S) hij) (norm_nonneg _)).trans (hhb' _ _ ⟨hb.1.2, hb.2.2⟩)
  have ha0 : a0 S = sp S.L S.k 0 := by
    show eta S.L S.k = (S.L : ℝ) ^ 0 * eta S.L S.k
    rw [pow_zero, one_mul]
  have hα32 : α ≤ 1 / 32 := by linarith only [hsmall, hβ, hα]
  have hβ32 : β ≤ 1 / 32 := by linarith only [hsmall, hβ, hα]
  have hA32 : ∀ μ x, x ∈ bondsOf (fineSet S (Z)) μ → a0 S * ‖A₁ μ x‖ ≤ 1 / 32 := fun μ x hx => by
    have h1 := hAb μ x hx
    have h2 : a0 S ≤ sp S.L S.k j := ha0 ▸ sp_mono (S := S) (Nat.zero_le j)
    exact ((mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans h1).trans hα32
  have hh32 : ∀ b : supportBondSet (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z),
      a0 S * ‖h b.val.1 b.val.2‖ ≤ 1 / 32 := fun b => by
    have hb0 : b.val ∈ supportBondSet (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' (zoneT S Q Z j hj).Ω 0 ∩
        (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)) := by
      refine ⟨⟨?_, b.2.1⟩, ⟨?_, b.2.2⟩⟩ <;> simp [(zoneT S Q Z j hj).Ω_zero]
    have h1 := hhb 0 b.val hb0
    rw [← ha0] at h1
    exact h1.trans hβ32
  -- the form `A(t𝐀)` on the bonds of `□₀`
  let A' : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) →
      supportBondSet (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z) → Mat :=
    fun p b => nearA p.1 p.2 b.val.1 b.val.2
  have hA'l : ∀ b, A' (h, A) b ∈ G.lieC := fun b =>
    nearA_mem (hG := hG) S h A₁ _ _ (hA₁l _ _) (hhl _ _) (hA32 _ _ b.2) (hh32 b)
  have hlayer : ∀ i (b : supportBondSet (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)),
      b.val ∈ supportBondSet (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' (zoneT S Q Z j hj).Ω i ∩
        (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)) →
      sp (zoneT S Q Z j hj).L (zoneT S Q Z j hj).k i * ‖A' (h, A) b‖ ≤ 9 * α + β := by
    intro i b hb
    have hin : i ≤ j := by
      by_contra hlt
      have := hb.1.1
      rw [show (zoneT S Q Z j hj).Ω i = ∅ from zoneT_Ω_empty Q Z hj (by omega)] at this
      exact this
    have hspi := Lattices.sp_pos (k := S.k) S.Lpos i
    have h1 := norm_nearA_le S h A₁ b.val.1 b.val.2 (hA32 _ _ b.2) (hh32 b)
    have h2 : sp S.L S.k i * ‖A₁ b.val.1 b.val.2‖ ≤ α :=
      (mul_le_mul_of_nonneg_right (sp_mono (S := S) hin) (norm_nonneg _)).trans (hAb _ _ b.2)
    have h3 := hhb i b.val hb
    calc sp S.L S.k i * ‖A' (h, A) b‖ ≤ sp S.L S.k i * (9 * ‖A₁ b.val.1 b.val.2‖ + ‖h b.val.1 b.val.2‖) :=
          mul_le_mul_of_nonneg_left h1 hspi.le
      _ = 9 * (sp S.L S.k i * ‖A₁ b.val.1 b.val.2‖) + sp S.L S.k i * ‖h b.val.1 b.val.2‖ := by ring
      _ ≤ 9 * α + β := by linarith only [h2, h3]
  -- the trivial real part
  have hone : supportedConfigValue (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)
      (zoneOne S Q Z j hj) = fun _ _ => 1 := by
    funext μ x
    unfold supportedConfigValue zoneOne restrictSupport
    split_ifs <;> rfl
  have hPl : ∀ i μ ν x, μ ≠ ν → PlaqIn ((zoneT S Q Z j hj).ef ⁻¹' (zoneT S Q Z j hj).Ω i ∩
      (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)) μ ν x →
      hs ((plaq (supportedConfigValue (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)
        (zoneOne S Q Z j hj)) μ ν x : Mat) - 1) ≤
        0 * (a0 (zoneT S Q Z j hj) / sp (zoneT S Q Z j hj).L (zoneT S Q Z j hj).k i) ^ 2 := by
    intro i μ ν x _ _
    rw [hone, zero_mul]
    exact le_of_eq (by rw [show (fun _ _ => (1 : Matˣ)) = (RelativeAverage.oneC (N := N)) from rfl,
      LevelsBridge.plaq_oneC, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero])
  have hLA : ((zoneT S Q Z j hj).L : ℝ) * (9 * α + β) ≤ cA := hLc
  have hD := hDA (zoneT S Q Z j hj) hSh hmT _ hcol hRM (zoneOne S Q Z j hj)
    (fun b => by rw [show zoneOne S Q Z j hj b = 1 from rfl]; exact G.carrier.one_mem)
    (A' (h, A)) hA'l 0 (9 * α + β) le_rfl (by positivity) (by rw [mul_zero]; exact hcA.le) hLA hPl hlayer
  -- `A(𝐀) = a₀^{−1}Ψ(a₀𝐀, a₀𝔥)` is holomorphic in `(𝔥, 𝐀)`
  have hA'an : AnalyticAt ℂ A' (h, A) := by
    rw [analyticAt_pi_iff]
    intro b
    have e : (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) => A' p b) =
        fun p => (aC S)⁻¹ • psi (aC S • p.2 b.val.1 b.val.2) (aC S • p.1 b.val.1 b.val.2) := by
      funext p
      exact nearA_eq_psi S p.1 p.2 b.val.1 b.val.2
    rw [e]
    have hn : ∀ X : Mat, ‖aC S • X‖ = a0 S * ‖X‖ := fun X => by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    have hin : (aC S • A b.val.1 b.val.2, aC S • h b.val.1 b.val.2) ∈
        {w : Mat × Mat | ‖w.1‖ + ‖w.2‖ < Real.log 2} := by
      show ‖aC S • A b.val.1 b.val.2‖ + ‖aC S • h b.val.1 b.val.2‖ < Real.log 2
      rw [hn, hn]
      have h1 : a0 S * ‖A b.val.1 b.val.2‖ ≤ 1 / 32 := hA32 _ _ b.2
      have h2 := hh32 b
      have hlog := log_two_gt_eighth
      linarith only [h1, h2, hlog]
    have hpsi : AnalyticAt ℂ (fun w : Mat × Mat => psi w.1 w.2)
        (aC S • A b.val.1 b.val.2, aC S • h b.val.1 b.val.2) := analyticOnNhd_psi _ hin
    have hlin : AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
        (aC S • p.2 b.val.1 b.val.2, aC S • p.1 b.val.1 b.val.2)) (h, A) := by
      have l2 : AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
          p.2 b.val.1 b.val.2) (h, A) :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (SequenceAverages.N0 S) => Mat) b.val.2).comp
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site (SequenceAverages.N0 S) → Mat)
            b.val.1).comp (ContinuousLinearMap.snd ℂ (Form1 N (SequenceAverages.N0 S))
              (Form1 N (SequenceAverages.N0 S))))).analyticAt _
      have l1 : AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
          p.1 b.val.1 b.val.2) (h, A) :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (SequenceAverages.N0 S) => Mat) b.val.2).comp
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site (SequenceAverages.N0 S) → Mat)
            b.val.1).comp (ContinuousLinearMap.fst ℂ (Form1 N (SequenceAverages.N0 S))
              (Form1 N (SequenceAverages.N0 S))))).analyticAt _
      exact (l2.const_smul (c := aC S)).prod (l1.const_smul (c := aC S))
    have hc : AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
        psi (aC S • p.2 b.val.1 b.val.2) (aC S • p.1 b.val.1 b.val.2)) (h, A) :=
      AnalyticAt.comp (g := fun w : Mat × Mat => psi w.1 w.2)
        (f := fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
          (aC S • p.2 b.val.1 b.val.2, aC S • p.1 b.val.1 b.val.2)) hpsi hlin
    exact hc.const_smul (c := (aC S)⁻¹)
  -- the deviation
  have hmove : ∀ p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S),
      restrictSupport (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)
        (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA p.1 p.2)) = supportMove (zoneOne S Q Z j hj) (A' p) :=
    fun p => by
      funext b
      show expU (Complex.I • (aC S • nearA p.1 p.2 b.val.1 b.val.2)) * 1 =
        expU ((Complex.I * aC (zoneT S Q Z j hj)) • nearA p.1 p.2 b.val.1 b.val.2) * 1
      rw [smul_smul]
      rfl
  have e : (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
      boxB Q Z j hj p.1 p.2) = fun p =>
      supportDeviation hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (Z)) Q.P Q.m₁_le (Z)
        (zoneOne S Q Z j hj) (supportMove (zoneOne S Q Z j hj) (A' p)) := by
    funext p
    unfold boxB
    rw [hmove p]
  rw [e]
  rw [hmove (h, A)] at hdef
  exact deviation_param_analyticAt (zoneOne S Q Z j hj) A' (h, A) hA'an hdef hD


open Classical in
/-- **The sizes of `B^Z(𝐀)` and `DB^Z(𝐀)[δ𝐀]`** (`lem:box-data`(i), (ii); as `nearB_sizes`). -/
theorem boxB_sizes (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ K₀ : ℝ, 0 < c₀ ∧ 0 ≤ K₀ ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k),
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z →
    ∀ (h A δA : Form1 N (SequenceAverages.N0 S)), (∀ μ x, A μ x ∈ G.lieC) → (∀ μ x, δA μ x ∈ G.lieC) →
      (∀ μ x, h μ x ∈ G.lieC) →
    ∀ {α γ α' : ℝ}, 0 ≤ γ → 0 < α' → α' ≤ α → α + γ ≤ c₀ →
      (∀ μ x, x ∈ bondsOf (fineSet S Z) μ → sp S.L S.k j * ‖A μ x‖ ≤ α) →
      (∀ μ x, x ∈ bondsOf (fineSet S Z) μ → sp S.L S.k j * ‖δA μ x‖ ≤ α') →
      (∀ μ x, x ∈ bondsOf (fineSet S Z) μ → sp S.L S.k j * ‖h μ x‖ ≤ γ) →
      DifferentiableAt ℂ (boxB Q Z j hj h) A ∧ (∀ cb, boxB Q Z j hj h A cb ∈ G.lieC) ∧
        ‖boxB Q Z j hj h A‖ ≤ K₀ * (α + γ) ∧
        (∀ cb, fderiv ℂ (boxB Q Z j hj h) A δA cb ∈ G.lieC) ∧
        ‖fderiv ℂ (boxB Q Z j hj h) A δA‖ ≤ K₀ * α' := by
  classical
  obtain ⟨c_an, hc_an, hAn⟩ := boxB_pair_analyticAt G hG hGc R₀ P₀ hP₀
  obtain ⟨c_b, K_b, hc_b, hK_b, hB⟩ := boxB_bound G hG hGc R₀ P₀ hP₀
  set L : ℝ := (R₀.L : ℝ) with hLdef
  have hL : 0 < L := by rw [hLdef]; exact_mod_cast R₀.Lpos
  have hlog := Real.log_pos one_lt_two
  set c₀ : ℝ := min (1 / 896) (min (c_an / (28 * L)) (min (c_b / (28 * L)) (Real.log 2 / (56 * L * (K_b + 1)))))
    with hc₀
  have hc₀0 : 0 < c₀ := lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨c₀, 28 * K_b * L, hc₀0, by positivity, ?_⟩
  intro S Q hSL hSame hϱ hM Z j hj1 hj hZ h A δA hAl hδl hhl α γ α' hγ hα' hα'α hαγ hA0 hd0 hh0
  have hSL' : (S.L : ℝ) = L := by rw [hLdef, hSL]
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hα : 0 < α := hα'.trans_le hα'α
  have hc1 : c₀ ≤ 1 / 896 := min_le_left _ _
  have hc2 : c₀ ≤ c_an / (28 * L) := (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : c₀ ≤ c_b / (28 * L) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc4 : c₀ ≤ Real.log 2 / (56 * L * (K_b + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the radius of the disc
  set ρ : ℝ := (α + γ + α') / α' with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρα : ρ * α' = α + γ + α' := by rw [hρ]; field_simp
  have h28 : ∀ ε ∈ ball (0 : ℂ) ρ, 9 * (α + ‖ε‖ * α') + γ ≤ 28 * (α + γ) := fun ε hε => by
    rw [mem_ball, dist_zero_right] at hε
    have : ‖ε‖ * α' ≤ α + γ + α' := by nlinarith only [hε, hα', hρα]
    nlinarith only [this, hα'α, hγ, hα]
  -- the bounds of the line `𝐀 + εδ𝐀`
  have hline1 : ∀ ε : ℂ, ∀ μ x, x ∈ bondsOf (fineSet S Z) μ →
      sp S.L S.k j * ‖(A + ε • δA) μ x‖ ≤ α + ‖ε‖ * α' := fun ε μ x hx => by
    have e : (A + ε • δA) μ x = A μ x + ε • δA μ x := rfl
    have h1 := hA0 μ x hx
    have h2 := hd0 μ x hx
    have h3 : ‖A μ x + ε • δA μ x‖ ≤ ‖A μ x‖ + ‖ε‖ * ‖δA μ x‖ := (norm_add_le _ _).trans (by rw [norm_smul])
    rw [e]
    calc sp S.L S.k j * ‖A μ x + ε • δA μ x‖ ≤ sp S.L S.k j * (‖A μ x‖ + ‖ε‖ * ‖δA μ x‖) :=
          mul_le_mul_of_nonneg_left h3 hspj.le
      _ = sp S.L S.k j * ‖A μ x‖ + ‖ε‖ * (sp S.L S.k j * ‖δA μ x‖) := by ring
      _ ≤ α + ‖ε‖ * α' := by
          have h4 : ‖ε‖ * (sp S.L S.k j * ‖δA μ x‖) ≤ ‖ε‖ * α' := mul_le_mul_of_nonneg_left h2 (norm_nonneg ε)
          linarith only [h1, h4]
  have hline4 : ∀ ε : ℂ, ∀ μ x, (A + ε • δA) μ x ∈ G.lieC := fun ε μ x =>
    (G.lieCSubmodule hG).add_mem (hAl μ x) ((G.lieCSubmodule hG).smul_mem ε (hδl μ x))
  -- the hypotheses of `boxB_bound` and of the holomorphy on the disc
  have hdisc : ∀ ε ∈ ball (0 : ℂ) ρ,
      DifferentiableAt ℂ (boxB Q Z j hj h) (A + ε • δA) ∧
        (∀ cb, boxB Q Z j hj h (A + ε • δA) cb ∈ G.lieC) ∧
        ‖boxB Q Z j hj h (A + ε • δA)‖ ≤ K_b * ((S.L : ℝ) * (9 * (α + ‖ε‖ * α') + γ)) := fun ε hε => by
    have hpos : 0 < α + ‖ε‖ * α' := by positivity
    have h9 := h28 ε hε
    have h32 : 32 * (9 * (α + ‖ε‖ * α') + γ) ≤ 1 := by nlinarith only [h9, hc1, hαγ]
    have hLc : (S.L : ℝ) * (9 * (α + ‖ε‖ * α') + γ) ≤ c_an := by
      rw [hSL']
      calc L * (9 * (α + ‖ε‖ * α') + γ) ≤ L * (28 * c₀) :=
            mul_le_mul_of_nonneg_left (h9.trans (by linarith only [hαγ])) hL.le
        _ ≤ L * (28 * (c_an / (28 * L))) := by gcongr
        _ = c_an := by field_simp
    have hLb : (S.L : ℝ) * (9 * (α + ‖ε‖ * α') + γ) ≤ c_b := by
      rw [hSL']
      calc L * (9 * (α + ‖ε‖ * α') + γ) ≤ L * (28 * c₀) :=
            mul_le_mul_of_nonneg_left (h9.trans (by linarith only [hαγ])) hL.le
        _ ≤ L * (28 * (c_b / (28 * L))) := by gcongr
        _ = c_b := by field_simp
    have hKb : K_b * ((S.L : ℝ) * (9 * (α + ‖ε‖ * α') + γ)) < Real.log 2 := by
      rw [hSL']
      have e1 : L * (9 * (α + ‖ε‖ * α') + γ) ≤ Real.log 2 / (2 * (K_b + 1)) := by
        calc L * (9 * (α + ‖ε‖ * α') + γ) ≤ L * (28 * c₀) :=
              mul_le_mul_of_nonneg_left (h9.trans (by linarith only [hαγ])) hL.le
          _ ≤ L * (28 * (Real.log 2 / (56 * L * (K_b + 1)))) := by gcongr
          _ = Real.log 2 / (2 * (K_b + 1)) := by field_simp; ring
      have e2 : K_b * (Real.log 2 / (2 * (K_b + 1))) < Real.log 2 := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith only [hlog, hK_b]
      calc K_b * (L * (9 * (α + ‖ε‖ * α') + γ)) ≤ K_b * (Real.log 2 / (2 * (K_b + 1))) :=
            mul_le_mul_of_nonneg_left e1 hK_b
        _ < Real.log 2 := e2
    obtain ⟨hdef, hnorm, hmem⟩ := hB S Q hSL hSame hϱ hM hj1 hj hZ h (A + ε • δA) (α + ‖ε‖ * α') γ hγ hpos
      h32 hLb hKb (hline4 ε) hhl (hline1 ε) hh0
    have hP := hAn S Q hSL hSame hϱ hM hj1 hj hZ h (A + ε • δA) γ (α + ‖ε‖ * α') hγ hpos h32 hLc (hline4 ε) hhl
      hh0 (hline1 ε) hdef
    exact ⟨(hP.comp (analyticAt_const.prod analyticAt_id)).differentiableAt, hmem, hnorm⟩
  have hb0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ0
  obtain ⟨hd0', hm0, hn0⟩ := hdisc 0 hb0
  simp only [zero_smul, add_zero, norm_zero, zero_mul] at hd0' hm0 hn0
  -- the bound at every point of the disc
  have hKdisc : ∀ ε ∈ ball (0 : ℂ) ρ, ‖boxB Q Z j hj h (A + ε • δA)‖ ≤ 28 * K_b * L * (α + γ) := fun ε hε => by
    refine (hdisc ε hε).2.2.trans ?_
    rw [hSL']
    have := h28 ε hε
    calc K_b * (L * (9 * (α + ‖ε‖ * α') + γ)) ≤ K_b * (L * (28 * (α + γ))) := by gcongr
      _ = 28 * K_b * L * (α + γ) := by ring
  -- the derivative along the line
  have hline : HasDerivAt (fun ε : ℂ => boxB Q Z j hj h (A + ε • δA)) (fderiv ℂ (boxB Q Z j hj h) A δA) 0 := by
    have h1 : HasDerivAt (fun ε : ℂ => A + ε • δA) δA 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const δA).const_add A
    have h2 : HasFDerivAt (boxB Q Z j hj h) (fderiv ℂ (boxB Q Z j hj h) A) (A + (0 : ℂ) • δA) := by
      simpa using hd0'.hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  have hclosed : IsClosed ((G.lieCSubmodule hG : Submodule ℂ Mat) : Set Mat) :=
    Submodule.isClosed_of_finiteDimensional _
  refine ⟨hd0', hm0, ?_, fun cb => ?_, ?_⟩
  · refine hn0.trans ?_
    rw [hSL']
    have h9 : 9 * α + γ ≤ 28 * (α + γ) := by linarith
    have hKL : 0 ≤ K_b * L := mul_nonneg hK_b hL.le
    nlinarith [mul_le_mul_of_nonneg_left h9 hKL]
  · refine deriv_mem_of_eventually (G.lieCSubmodule hG) hclosed (hasDerivAt_pi.1 hline cb) ?_
    filter_upwards [isOpen_ball.mem_nhds hb0] with ε hε
    exact (hdisc ε hε).2.1 cb
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun cb => ?_
    have hU : ∀ ε ∈ ball (0 : ℂ) ρ, ∀ i : Fin 1, (fun _ => A) i + ε • (fun _ => δA) i ∈
        {A' | DifferentiableAt ℂ (boxB Q Z j hj h) A'} := fun ε hε _ => (hdisc ε hε).1
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : (LBond (zoneT S Q Z j hj) → Mat) →L[ℂ] Mat,
        Φ = ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond (zoneT S Q Z j hj) => Mat) cb := ⟨_, rfl⟩
    have key := CauchyBanach.norm_comb_fderiv_le
      (F := fun A' => Φ (boxB Q Z j hj h A'))
      (U := {A' | DifferentiableAt ℂ (boxB Q Z j hj h) A'})
      (fun x hx => Φ.differentiableAt.comp x hx) (fun _ : Fin 1 => (1 : ℂ))
      (fun _ => A) (fun _ => δA) hρ0 hU (K := 28 * K_b * L * (α + γ)) (fun ε hε => by
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_smul]
        rw [hΦ]
        exact (norm_le_pi_norm (boxB Q Z j hj h (A + ε • δA)) cb).trans (hKdisc ε hε))
    have hcomp : fderiv ℂ (fun A' => Φ (boxB Q Z j hj h A')) A = Φ.comp (fderiv ℂ (boxB Q Z j hj h) A) :=
      (Φ.hasFDerivAt.comp A hd0'.hasFDerivAt).fderiv
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_smul] at key
    rw [hcomp, ContinuousLinearMap.comp_apply, hΦ, ContinuousLinearMap.proj_apply] at key
    refine key.trans ?_
    rw [div_le_iff₀ hρ0]
    have : 28 * K_b * L * (α + γ) ≤ 28 * K_b * L * (α + γ + α') := by
      have : 0 ≤ 28 * K_b * L := by positivity
      nlinarith only [this, hα']
    calc 28 * K_b * L * (α + γ) ≤ 28 * K_b * L * (α + γ + α') := this
      _ = 28 * K_b * L * α' * ρ := by rw [← hρα]; ring


/-- **`A(𝐀) ∈ 𝔤` for `𝔤`-valued `𝐀` and `𝔥`** at small fields (`psi_mem_lie`). -/
lemma nearA_mem_lie (G : GaugeGroup N) {cψ : ℝ}
    (hψ : ∀ Y Z : Mat, Y ∈ G.lie → Z ∈ G.lie → ‖Y‖ ≤ cψ → ‖Z‖ ≤ cψ → psi Y (-Z) ∈ G.lie)
    (S : SeqDom) (h A : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4) (x : Site (SequenceAverages.N0 S))
    (hAl : A μ x ∈ G.lie) (hhl : h μ x ∈ G.lie) (hA : a0 S * ‖A μ x‖ ≤ cψ) (hh : a0 S * ‖h μ x‖ ≤ cψ) :
    nearA h A μ x ∈ G.lie := by
  have ha := a0_pos S
  have hn : ∀ X : Mat, ‖aC S • X‖ = a0 S * ‖X‖ := fun X => by
    rw [norm_smul, show aC S = ((a0 S : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hY : aC S • A μ x ∈ G.lie := G.smul_mem_lie hAl (a0 S)
  have hZ : -(aC S • h μ x) ∈ G.lie := G.neg_mem_lie (G.smul_mem_lie hhl (a0 S))
  have hp := hψ _ _ hY hZ (by rw [hn]; exact hA) (by rw [norm_neg, hn]; exact hh)
  rw [neg_neg] at hp
  rw [nearA_eq_psi, show (aC S)⁻¹ = (((a0 S)⁻¹ : ℝ) : ℂ) by rw [Complex.ofReal_inv]]
  exact G.smul_mem_lie hp _

open Classical in
/-- **`B^Z(𝐀)` is `𝔤`-valued for `𝔤`-valued `𝐀` and `𝔥`** (see the module documentation). -/
theorem boxB_real (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k),
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z →
    ∀ (h A : Form1 N (SequenceAverages.N0 S)) (α β : ℝ), 0 ≤ β → 0 < α → 9 * α + β ≤ c →
      (∀ μ x, A μ x ∈ G.lie) → (∀ μ x, h μ x ∈ G.lie) →
      (∀ μ x, x ∈ bondsOf (fineSet S Z) μ → sp S.L S.k j * ‖A μ x‖ ≤ α) →
      (∀ μ x, x ∈ bondsOf (fineSet S Z) μ → sp S.L S.k j * ‖h μ x‖ ≤ β) →
      ∀ cb, boxB Q Z j hj h A cb ∈ G.lie := by
  classical
  obtain ⟨cD, K, hcD, hK, hDF⟩ := zone_dev_facts G hG hGc R₀ P₀ hP₀
  obtain ⟨cψ, hcψ, hψ⟩ := GroupMean.psi_mem_lie G hGc
  have hL : (0 : ℝ) < R₀.L := by exact_mod_cast R₀.Lpos
  refine ⟨min (1 / 32) (min cψ (cD / R₀.L)), lt_min (by norm_num) (lt_min hcψ (by positivity)), ?_⟩
  intro S Q hSL hSame hϱ hM Z j hj1 hj hZ h A α β hβ hα hsmall hAl hhl hAb hhb
  have hs1 : 9 * α + β ≤ 1 / 32 := hsmall.trans (min_le_left _ _)
  have hs2 : 9 * α + β ≤ cψ := hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs3 : 9 * α + β ≤ cD / R₀.L := hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hSL' : (S.L : ℝ) = R₀.L := by rw [hSL]
  have ha := a0_pos S
  have ha0 : a0 S = sp S.L S.k 0 := by
    show eta S.L S.k = (S.L : ℝ) ^ 0 * eta S.L S.k
    rw [pow_zero, one_mul]
  have ha0j : a0 S ≤ sp S.L S.k j := ha0 ▸ sp_mono (S := S) (Nat.zero_le j)
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hAa : ∀ μ x, x ∈ bondsOf (fineSet S Z) μ → a0 S * ‖A μ x‖ ≤ α := fun μ x hx =>
    (mul_le_mul_of_nonneg_right ha0j (norm_nonneg _)).trans (hAb μ x hx)
  have hha : ∀ μ x, x ∈ bondsOf (fineSet S Z) μ → a0 S * ‖h μ x‖ ≤ β := fun μ x hx =>
    (mul_le_mul_of_nonneg_right ha0j (norm_nonneg _)).trans (hhb μ x hx)
  -- the form `A(𝐀)` on the bonds of `Z`
  let A' : supportBondSet (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z) → Mat :=
    fun b => nearA h A b.val.1 b.val.2
  have h32A : ∀ b : supportBondSet (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z),
      a0 S * ‖A b.val.1 b.val.2‖ ≤ 1 / 32 := fun b => by
    have := hAa _ _ b.2; linarith only [this, hs1, hα, hβ]
  have h32h : ∀ b : supportBondSet (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z),
      a0 S * ‖h b.val.1 b.val.2‖ ≤ 1 / 32 := fun b => by
    have := hha _ _ b.2; linarith only [this, hs1, hα, hβ]
  have hA'l : ∀ b, A' b ∈ G.lieC := fun b =>
    nearA_mem (hG := hG) S h A _ _ (G.lie_subset_lieC (hAl _ _)) (G.lie_subset_lieC (hhl _ _)) (h32A b) (h32h b)
  have hA'r : ∀ b, A' b ∈ G.lie := fun b =>
    nearA_mem_lie G hψ S h A _ _ (hAl _ _) (hhl _ _)
      ((hAa _ _ b.2).trans (by linarith only [hs2, hα, hβ])) ((hha _ _ b.2).trans (by linarith only [hs2, hα, hβ]))
  have hA'b : ∀ b, sp S.L S.k j * ‖A' b‖ ≤ 9 * α + β := fun b => by
    have h1 := norm_nearA_le S h A b.val.1 b.val.2 (h32A b) (h32h b)
    have h2 := hAb _ _ b.2
    have h3 := hhb _ _ b.2
    calc sp S.L S.k j * ‖A' b‖ ≤ sp S.L S.k j * (9 * ‖A b.val.1 b.val.2‖ + ‖h b.val.1 b.val.2‖) :=
          mul_le_mul_of_nonneg_left h1 hspj.le
      _ = 9 * (sp S.L S.k j * ‖A b.val.1 b.val.2‖) + sp S.L S.k j * ‖h b.val.1 b.val.2‖ := by ring
      _ ≤ 9 * α + β := by linarith only [h2, h3]
  -- the deviation of the moved trivial configuration
  have hUG : LatticeKappa.IsGField G (fun _ _ => (1 : Matˣ) : Config N (SequenceAverages.N0 S)) :=
    fun _ _ => G.carrier.one_mem
  have hLc : (S.L : ℝ) * (9 * α + β) ≤ cD := by
    rw [hSL']
    have := mul_le_mul_of_nonneg_left hs3 hL.le
    rwa [mul_div_cancel₀ _ hL.ne'] at this
  have hPl : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S Z) μ ν x →
      hs ((plaq (fun _ _ => (1 : Matˣ) : Config N (SequenceAverages.N0 S)) μ ν x : Mat) - 1) ≤
        0 * (a0 S / sp S.L S.k j) ^ 2 := fun μ ν x _ _ => by
    rw [zero_mul]
    exact le_of_eq (by rw [show (fun _ _ => (1 : Matˣ)) = (RelativeAverage.oneC (N := N)) from rfl,
      LevelsBridge.plaq_oneC, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero])
  obtain ⟨-, -, -, -, -, hreal⟩ := hDF S Q hSL hSame hϱ hM j hj1 hj Z hZ (fun _ _ => 1) hUG 0 (9 * α + β) le_rfl
    (by positivity) (by rw [mul_zero]; exact hcD.le) hLc hPl A' hA'l hA'b
  have hmove : restrictSupport (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)
      (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A)) =
      supportMove (restrictSupport (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z) (fun _ _ => 1)) A' := by
    funext b
    show expU (Complex.I • (aC S • nearA h A b.val.1 b.val.2)) * 1 =
      expU ((Complex.I * aC (zoneT S Q Z j hj)) • nearA h A b.val.1 b.val.2) * 1
    rw [smul_smul]
    rfl
  intro cb
  unfold boxB
  rw [hmove]
  exact hreal hA'r cb

end RetainedSmallField
end CoreLean

end
