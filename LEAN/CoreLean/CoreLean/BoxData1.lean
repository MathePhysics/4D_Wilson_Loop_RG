module

public import CoreLean.BoxDivision3
public import CoreLean.NearData
public import CoreLean.RetainedAdmissiblePrincipalLog

@[expose] public section

/-! # `lem:box-data`(i): the data of a box

BALABAN_CORE.tex (`959793639893`), `lem:box-data`: "Let `A(𝐀) ≔ (ia₀)^{−1}log(e^{ia₀𝐀}e^{ia₀𝔥})` on the bonds of `Z`,
and for `i ⩽ j` and the bonds `c` of `T^{(i)}` with `B^i(c) ⊂ Z` let `B^Z(𝐀)(c) ≔ (1/i)log M^i(e^{ia₀A(𝐀)})(c)` …
(i) `B^Z(𝐀)` is defined, …, and `‖B^Z(𝐀)‖_∞ ⩽ 4C'₃C₁₇hα_*`. If `𝐔` is a gauge field and `𝐀` has its values in `𝔤`, then
`B^Z(𝐀)` has its values in `𝔤`", with the proof: "`a_i‖𝔥‖_{∞,𝖡_c} ⩽ hC₁₇Mα'₀`, and `a_i‖𝐀‖_∞ ⩽ hα₂` … Proposition
`prop:relative-average-order`(i) and (vi) at the trivial field … show that `M^i(e^{ia₀A(𝐀)})(c)` is defined … and within
`C'₃a_i‖A(𝐀)‖_{∞,𝖡_c} ⩽ 1/8` of `id`."

The data are those of the sequence `zoneT` of `Z` (`Z` a union of cubes of `π_{j−1}`) on its retained bonds: the
deviation of `e^{ia₀A(𝐀)}` from the trivial configuration on the support `Z` (`boxB`; `nearB` is the case `Z = □₀`).
Their bound is `supportDeviation_bound_lieC` at the trivial real part: the layers of `zoneT` have the scales `i ⩽ j`, so
that `a_i‖A(𝐀)‖ ⩽ a_j(9‖𝐀‖ + ‖𝔥‖)` (`norm_nearA_le`), and with the hypotheses `a_j‖𝐀‖ ⩽ α`, `a_j‖𝔥‖ ⩽ β` on the bonds
of `Z` the bound is `K·L(9α + β)`; for `a_n‖𝐀‖ ⩽ α₂` and `a_{n+1}‖𝔥‖ ⩽ C₁₇Mα'₀` this is `α = hα₂`, `β = hC₁₇Mα'₀`, the gain
`h = a_j/a_n` of the core. The configuration `e^{ia₀A(𝐀)}` has the data `e^{iB^Z(𝐀)}` on the retained bonds
(`boxB_small`: the reference data of the trivial configuration is `1`, and `exp ∘ log = id` on the domain of the
logarithm), and for `𝔤`-valued `𝐀` and `𝔥` it is a gauge field, whose averages lie in `G`, so that `B^Z(𝐀)` is `𝔤`-valued
(`boxB_real`).
* `boxB`, `nearB_eq_boxB`, `boxB_bound`, `boxB_small`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedVariational StepCubes WalkLocal
  PairConcrete BlockFormDirichlet RetainedGauge Logarithm LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hG : G.LieInput}

/-- **`B^Z(𝐀)(c) = (1/i)log M^i(e^{ia₀A(𝐀)})(c)`** on the retained layer bonds of `Z` (`0` on the others). -/
def boxB (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT))) (j : ℕ) (hj : j ≤ S.k)
    (h A : Form1 N (SequenceAverages.N0 S)) : LBond (zoneT S Q Z j hj) → Mat :=
  supportDeviation hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le Z) Q.P Q.m₁_le Z (zoneOne S Q Z j hj)
    (restrictSupport (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)
      (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A)))

/-- `B(𝐀)` of `def:near-data`(i) is `B^{□₀}(𝐀)`. -/
lemma nearB_eq_boxB (Q : PairSetting hG S) (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) (hj : j ≤ S.k)
    (h A : Form1 N (SequenceAverages.N0 S)) : nearB Q n k j hj h A = boxB Q (cube0 S n k) j hj h A := rfl

/-- The domains of `zoneT` above its order are empty. -/
lemma zoneT_Ω_empty (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT))) {j : ℕ} (hj : j ≤ S.k) {i : ℕ}
    (hi : j < i) : (zoneT S Q Z j hj).Ω i = ∅ := by
  show (if i ≤ j then minimalDomain S Q.P.m₁ Q.mc Z i else ∅) = ∅
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

open Classical in
/-- **`lem:box-data`(i), the bound** (see the module documentation). -/
theorem boxB_bound (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k),
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z →
    ∀ (h A : Form1 N (SequenceAverages.N0 S)) (α β : ℝ), 0 ≤ β → 0 < α → 32 * (9 * α + β) ≤ 1 →
      (S.L : ℝ) * (9 * α + β) ≤ c → K * ((S.L : ℝ) * (9 * α + β)) < Real.log 2 →
      (∀ μ x, A μ x ∈ G.lieC) → (∀ μ x, h μ x ∈ G.lieC) →
      (∀ μ x, x ∈ bondsOf (fineSet S Z) μ → sp S.L S.k j * ‖A μ x‖ ≤ α) →
      (∀ μ x, x ∈ bondsOf (fineSet S Z) μ → sp S.L S.k j * ‖h μ x‖ ≤ β) →
      SupportDeviationDefined hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le Z) Q.P Q.m₁_le Z (zoneOne S Q Z j hj)
          (restrictSupport (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)
            (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A))) ∧
        ‖boxB Q Z j hj h A‖ ≤ K * ((S.L : ℝ) * (9 * α + β)) ∧ ∀ cb, boxB Q Z j hj h A cb ∈ G.lieC := by
  obtain ⟨c, K, hc, hK, hDev⟩ := supportDeviation_bound_lieC G hG hGc (hS R₀) (by
    change 1 ≤ (R₀.L - 1) / 2; have := R₀.three_le_L; omega)
  refine ⟨c, K, hc, hK, ?_⟩
  intro S Q hSL hSame hϱ hM Z j hj1 hj hZ h A α β hβ hα hsmall hLc hlog hAl hhl hAb hhb
  have ha := a0_pos S
  obtain ⟨hcol, hRM, -, hSh, -, hmT, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hZ
  have ha0 : a0 S = sp S.L S.k 0 := by
    show eta S.L S.k = (S.L : ℝ) ^ 0 * eta S.L S.k
    rw [pow_zero, one_mul]
  have ha0j : a0 S ≤ sp S.L S.k j := ha0 ▸ sp_mono (S := S) (Nat.zero_le j)
  have hA32 : ∀ μ x, x ∈ bondsOf (fineSet S Z) μ → a0 S * ‖A μ x‖ ≤ 1 / 32 := fun μ x hx => by
    have h1 := hAb μ x hx
    nlinarith only [h1, ha0j, norm_nonneg (A μ x), hsmall, hβ, hα]
  have hh32 : ∀ μ x, x ∈ bondsOf (fineSet S Z) μ → a0 S * ‖h μ x‖ ≤ 1 / 32 := fun μ x hx => by
    have h1 := hhb μ x hx
    nlinarith only [h1, ha0j, norm_nonneg (h μ x), hsmall, hβ, hα]
  -- the form `A(𝐀)` on the bonds of `Z`
  let A' : supportBondSet (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z) → Mat :=
    fun b => nearA h A b.val.1 b.val.2
  have hA'l : ∀ b, A' b ∈ G.lieC := fun b =>
    nearA_mem (hG := hG) S h A _ _ (hAl _ _) (hhl _ _) (hA32 _ _ b.2) (hh32 _ _ b.2)
  have hlayer : ∀ i (b : supportBondSet (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)),
      b.val ∈ supportBondSet (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' (zoneT S Q Z j hj).Ω i ∩
        (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)) →
      sp (zoneT S Q Z j hj).L (zoneT S Q Z j hj).k i * ‖A' b‖ ≤ 9 * α + β := by
    intro i b hb
    have hij : i ≤ j := by
      by_contra hlt
      have := hb.1.1
      rw [show (zoneT S Q Z j hj).Ω i = ∅ from zoneT_Ω_empty Q Z hj (by omega)] at this
      exact this
    have hspi := Lattices.sp_pos (k := S.k) S.Lpos i
    have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
    have hsij : sp S.L S.k i ≤ sp S.L S.k j := sp_mono (S := S) hij
    have h1 := norm_nearA_le S h A b.val.1 b.val.2 (hA32 _ _ b.2) (hh32 _ _ b.2)
    have h2 : sp S.L S.k i * ‖A b.val.1 b.val.2‖ ≤ α :=
      (mul_le_mul_of_nonneg_right hsij (norm_nonneg _)).trans (hAb _ _ b.2)
    have h3 : sp S.L S.k i * ‖h b.val.1 b.val.2‖ ≤ β :=
      (mul_le_mul_of_nonneg_right hsij (norm_nonneg _)).trans (hhb _ _ b.2)
    calc sp S.L S.k i * ‖A' b‖ ≤ sp S.L S.k i * (9 * ‖A b.val.1 b.val.2‖ + ‖h b.val.1 b.val.2‖) :=
          mul_le_mul_of_nonneg_left h1 hspi.le
      _ = 9 * (sp S.L S.k i * ‖A b.val.1 b.val.2‖) + sp S.L S.k i * ‖h b.val.1 b.val.2‖ := by ring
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
  have hmove : restrictSupport (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)
      (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A)) = supportMove (zoneOne S Q Z j hj) A' := by
    funext b
    show expU (Complex.I • (aC S • nearA h A b.val.1 b.val.2)) * 1 =
      expU ((Complex.I * aC (zoneT S Q Z j hj)) • nearA h A b.val.1 b.val.2) * 1
    rw [smul_smul]
    rfl
  have hD := hDev (derivedSeq S hG Q.P Q.mc j hj Q.mc_le Z) Q.P Q.m₁_le Z hSh hcol hRM hmT
    (zoneOne S Q Z j hj) (fun b => by rw [show zoneOne S Q Z j hj b = 1 from rfl]; exact G.carrier.one_mem)
    A' hA'l 0 (9 * α + β) le_rfl (by positivity) (by rw [mul_zero]; exact hc.le) hLc hlog hPl hlayer
  unfold boxB
  rw [hmove]
  exact hD

/-- **The configuration `e^{ia₀A(𝐀)}` has the data `e^{iB^Z(𝐀)}`** on the retained bonds of `Z`. -/
theorem boxB_small (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT))) {j : ℕ} (hj : j ≤ S.k)
    (h A : Form1 N (SequenceAverages.N0 S))
    (hcol : SupportCollar (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z))
    (hRM : 2 * (zoneT S Q Z j hj).L ≤ (zoneT S Q Z j hj).R * (zoneT S Q Z j hj).L ^ (zoneT S Q Z j hj).mM)
    (hdef : SupportDeviationDefined hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le Z) Q.P Q.m₁_le Z (zoneOne S Q Z j hj)
      (restrictSupport (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)
        (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A)))) :
    ∀ cb ∈ retainedLayerBonds (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef '' ((zoneT S Q Z j hj).ef ⁻¹' Z)),
      layerData (zoneT S Q Z j hj) (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A) :
          Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) cb =
        expU (Complex.I • boxB Q Z j hj h A cb) := by
  intro cb hcb
  have hV0 := zoneV0_one (G := G) (hG := hG) S Q Z hj
  have hsd : supportData hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le Z) Q.P Q.m₁_le Z (zoneOne S Q Z j hj) cb = 1 := by
    have := congrFun hV0 cb
    exact this
  have hM : supportDeviationMatrix hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le Z) Q.P Q.m₁_le Z (zoneOne S Q Z j hj)
      (restrictSupport (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)
        (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A))) cb =
      (layerData (zoneT S Q Z j hj) (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A) :
          Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) cb : Mat) := by
    unfold supportDeviationMatrix
    rw [hsd, inv_one, Units.val_one, mul_one, supportSetting_restricted_data _ _ hcol hRM _ cb hcb]
  have hb : boxB Q Z j hj h A cb = (-Complex.I) • principalLog
      ((layerData (zoneT S Q Z j hj) (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A) :
          Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) cb : Matˣ) : Mat) := by
    unfold boxB supportDeviation
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcb), hM]
  have hspec := hdef cb hcb
  rw [hM] at hspec
  rw [hb, smul_smul, show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg], one_smul]
  exact (expU_principalLog_eq _ hspec).symm

end RetainedSmallField
end CoreLean

end
