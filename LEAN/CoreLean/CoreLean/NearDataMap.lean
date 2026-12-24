module

public import CoreLean.NearData
public import CoreLean.NearZoneReal
public import CoreLean.NearDerivatives
public import CoreLean.LP4m
public import CoreLean.P3B26b
public import CoreLean.PolarisationChart

@[expose] public section

/-! # The data of the torus configuration on the layers of the cube

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "(c): the comparison": "Let `𝓑(B)` be the data of the
configuration `U_j(e^{iB})` on the layers of `𝐁_j(□₀)` … `𝓑_S(B)(c') ≔ (1/i)log M^i(U_j(e^{iB}))(c')`, holomorphic in `B`,
vanishing at `B = 0`, and bounded by `1` on a polydisc of a radius `r_𝓑` which depends on `L` and `G` only, by
Proposition `prop:relative-average-order`(vi)."

We take the data of the configuration `e^{ia₀𝓗(B)}` of the torus chart, before its gauge transformation `u(B)` to the
axial gauge: `𝓑(B)` is the deviation of `e^{ia₀𝓗(B)}` from the trivial configuration on the layers of the minimal
sequence of `□₀` of the order `j` with the support `□₀` (`calB`). The field of the chart satisfies `a_j‖𝓗(B)‖ ⩽ c₁₅a_*`
for `‖B‖ < 2c₂₀a_*` (`prop:near-derivatives`(v) with `X' = 𝕋`, `xNorm`), so on the bonds of `Ω_i`, `i ⩽ j`,
`a_i‖𝓗(B)‖ ⩽ c₁₅a_*`; for `a_*` small (depending on `L` and `G`) the deviation is defined, `𝔤^c`-valued, and at most
`KLc₁₅a_*` (`supportDeviation_bound_lieC`, the trivial configuration having the plaquettes `id`), and it is holomorphic
in `B` (`deviation_param_analyticAt`, `supported_data_analyticAt`, the holomorphy of `𝓗`): `calB_facts`.
* `calB`, `field_bound_univ`, `calB_facts`. -/

open Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal StepCubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`𝓑(B)`**: the deviation of `e^{ia₀𝓗(B)}`, `𝓗` the field of the torus chart, from the trivial configuration on the
layers of the minimal sequence of `□₀` of the order `j`. -/
def calB {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)} {j : ℕ}
    {hj : j ≤ S.k} (c_u : ZoneChart S Q univ j hj) (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) :
    LBond (zoneT S Q (cube0 S n k) j hj) → Mat :=
  supportDeviation hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P Q.m₁_le (cube0 S n k)
    (zoneOne S Q (cube0 S n k) j hj)
    (supportMove (zoneOne S Q (cube0 S n k) j hj) fun b => zoneH c_u (dataL hG _ B) b.val.1 b.val.2)

/-- **The field of the torus chart is small in the units of `a_j`**: `xNorm` over `𝕋` bounds `a_j‖𝓗(B)‖`. -/
lemma field_bound_univ {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k}
    (c_u : ZoneChart S Q univ j hj) {B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG}
    (hB : ‖B‖ < Q.P.C_d * cubeEps S Q) (β : ℝ) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    sp S.L S.k j * ‖zoneH c_u (dataL hG _ B) μ x‖ ≤ xNorm (S := S) hG univ j β (zoneHK c_u B) := by
  unfold xNorm xNormF
  rw [zoneHK_lift c_u hB]
  refine le_trans ?_ (le_max_left _ _ |>.trans (le_max_left _ _))
  refine mul_le_mul_of_nonneg_left ?_ (Lattices.sp_pos S.Lpos j).le
  exact le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S univ) q.1)
    (f := fun q => ‖zoneH c_u (dataL hG _ B) q.1 q.2‖) (a := (μ, x)) ⟨trivial, trivial⟩

open Classical in
/-- **The data map is holomorphic, bounded, and `𝔤^c`-valued** on a polydisc of a radius depending on `L` and `G`
only (see the module documentation). -/
theorem calB_facts (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ ρ M : ℝ, 0 < ρ ∧ 0 ≤ M ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n : ℕ} (_ : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (_ : 1 ≤ j) (_ : j ≤ n) (hj : j ≤ S.k)
      (c_u : ZoneChart S Q univ j hj),
      ρ < Q.P.C_d * cubeEps S Q ∧
      ∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, ‖B‖ < ρ →
        AnalyticAt ℂ (calB (k := k) c_u) B ∧ ‖calB (k := k) c_u B‖ ≤ M ∧ (∀ cb, calB (k := k) c_u B cb ∈ G.lieC) ∧
        SupportDeviationDefined hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P Q.m₁_le (cube0 S n k)
          (zoneOne S Q (cube0 S n k) j hj)
          (supportMove (zoneOne S Q (cube0 S n k) j hj) fun b => zoneH c_u (dataL hG _ B) b.val.1 b.val.2) := by
  classical
  obtain ⟨a₆, c₁₅, c₂₀, C₂₀, ha₆, hc₁₅, hc₂₀, hC₂₀, hND⟩ := near_derivatives G hG hGc hconn R₀ P₀ hP₀
  have hh : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨cd, K, hcd, hK, hDev⟩ := supportDeviation_bound_lieC G hG hGc (hS R₀) hh
  obtain ⟨ca, hca, hAn⟩ := supported_data_analyticAt G hG hGc (hS R₀) hh
  have hL : (0 : ℝ) < R₀.L := by exact_mod_cast R₀.Lpos
  obtain ⟨t, htd⟩ : ∃ t : ℝ, t = min cd (min ca (Real.log 2 / (2 * (K + 1)))) := ⟨_, rfl⟩
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : 0 < t := by rw [htd]; exact lt_min hcd (lt_min hca (by positivity))
  obtain ⟨a, had⟩ : ∃ a : ℝ, a = min a₆ (t / (R₀.L * c₁₅)) := ⟨_, rfl⟩
  have ha : 0 < a := by rw [had]; exact lt_min ha₆ (by positivity)
  have ha₆' : a ≤ a₆ := by rw [had]; exact min_le_left _ _
  have hLa : (R₀.L : ℝ) * (c₁₅ * a) ≤ t := by
    have : a ≤ t / (R₀.L * c₁₅) := by rw [had]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith only [this]
  have htd' : t ≤ cd := by rw [htd]; exact min_le_left _ _
  have hta : t ≤ ca := by rw [htd]; exact (min_le_right _ _).trans (min_le_left _ _)
  have htl : K * t < Real.log 2 := by
    have h1 : t ≤ Real.log 2 / (2 * (K + 1)) := by rw [htd]; exact (min_le_right _ _).trans (min_le_right _ _)
    have h2 : K * t ≤ K * (Real.log 2 / (2 * (K + 1))) := mul_le_mul_of_nonneg_left h1 hK
    have h3 : K * (Real.log 2 / (2 * (K + 1))) < Real.log 2 := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith only [hlog, hK]
    linarith only [h2, h3]
  refine ⟨2 * c₂₀ * a, K * (R₀.L * (c₁₅ * a)), by positivity, by positivity, ?_⟩
  intro S Q hSL hSame hϱ hM hβd n hn k j hj1 hjn hj c_u
  -- the field of the torus chart
  have hU := isCubeUnion_univ S S.mM (j - 1)
  obtain ⟨hlt, hx, -⟩ := (hND S Q hSL hSame hϱ hM hβd (n := j) hj hj1 le_rfl hU c_u).1 (X' := univ)
    (fun _ _ w hw => absurd (mem_univ w) hw) (α₀ := a) (α₁ := a) (Sb := 0) ha ha ha₆' ha₆'
    (fun _ => 0) (fun _ _ => ⟨analyticAt_const, by simp⟩)
  rw [min_self] at hlt hx
  refine ⟨hlt, fun B hB => ?_⟩
  have hBc : ‖B‖ < Q.P.C_d * cubeEps S Q := hB.trans hlt
  have hBd : ‖dataL hG _ B‖ < Q.P.C_d * cubeEps S Q := by rw [norm_dataL]; exact hBc
  have hfield : ∀ μ x, sp S.L S.k j * ‖zoneH c_u (dataL hG _ B) μ x‖ ≤ c₁₅ * a := fun μ x =>
    (field_bound_univ c_u hBc Q.βd μ x).trans (hx B hB)
  -- the minimal sequence of `□₀`
  obtain ⟨hcol, hRM, -, hThD, -, hmT, -, -, -, -, -, hempty, -⟩ :=
    zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj (cube0_isCubeUnion_lower S hn k hj1 (by omega))
  set A' : supportBondSet (zoneT S Q (cube0 S n k) j hj) (SeqDom.ef (zoneT S Q (cube0 S n k) j hj) ⁻¹' cube0 S n k) →
      Mat := fun b => zoneH c_u (dataL hG _ B) b.val.1 b.val.2 with hA'd
  have hA'l : ∀ b, A' b ∈ G.lieC := fun b => zoneH_mem c_u hBd (fun cb => (B cb).2) _ _
  have hlayer : ∀ i (b : supportBondSet (zoneT S Q (cube0 S n k) j hj)
      (SeqDom.ef (zoneT S Q (cube0 S n k) j hj) ⁻¹' cube0 S n k)),
      b.val ∈ supportBondSet (zoneT S Q (cube0 S n k) j hj) ((zoneT S Q (cube0 S n k) j hj).ef ⁻¹'
        (zoneT S Q (cube0 S n k) j hj).Ω i ∩ (SeqDom.ef (zoneT S Q (cube0 S n k) j hj) ⁻¹' cube0 S n k)) →
      sp (zoneT S Q (cube0 S n k) j hj).L (zoneT S Q (cube0 S n k) j hj).k i * ‖A' b‖ ≤ c₁₅ * a := by
    intro i b hb
    have hij : i ≤ j := by
      by_contra hlt'
      have h1 := hb.1.1
      rw [show (zoneT S Q (cube0 S n k) j hj).Ω i = ∅ from hempty i (by omega)] at h1
      exact h1
    have h2 : sp S.L S.k i ≤ sp S.L S.k j := sp_mono (S := S) hij
    have h3 := hfield b.val.1 b.val.2
    exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans h3
  have hPl : ∀ i μ ν x, μ ≠ ν → PlaqIn ((zoneT S Q (cube0 S n k) j hj).ef ⁻¹' (zoneT S Q (cube0 S n k) j hj).Ω i ∩
      (SeqDom.ef (zoneT S Q (cube0 S n k) j hj) ⁻¹' cube0 S n k)) μ ν x →
      hs ((plaq (supportedConfigValue (zoneT S Q (cube0 S n k) j hj)
        (SeqDom.ef (zoneT S Q (cube0 S n k) j hj) ⁻¹' cube0 S n k) (zoneOne S Q (cube0 S n k) j hj)) μ ν x : Mat) - 1) ≤
        0 * (a0 (zoneT S Q (cube0 S n k) j hj) / sp (zoneT S Q (cube0 S n k) j hj).L
          (zoneT S Q (cube0 S n k) j hj).k i) ^ 2 := by
    intro i μ ν x _ _
    rw [zoneOne_value S Q (cube0 S n k) hj, zero_mul]
    exact le_of_eq (by rw [LevelsBridge.plaq_oneC, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero])
  have hTL : ((zoneT S Q (cube0 S n k) j hj).L : ℝ) = R₀.L := by exact_mod_cast hSL
  have hone : ∀ b, zoneOne S Q (cube0 S n k) j hj b ∈ G.carrier := fun b => by
    rw [show zoneOne S Q (cube0 S n k) j hj b = 1 from rfl]; exact G.carrier.one_mem
  have hc1 : ((zoneT S Q (cube0 S n k) j hj).L : ℝ) * (c₁₅ * a) ≤ cd := by rw [hTL]; exact hLa.trans htd'
  have hc2 : ((zoneT S Q (cube0 S n k) j hj).L : ℝ) * (c₁₅ * a) ≤ ca := by rw [hTL]; exact hLa.trans hta
  have hc3 : K * (((zoneT S Q (cube0 S n k) j hj).L : ℝ) * (c₁₅ * a)) < Real.log 2 := by
    rw [hTL]; exact (mul_le_mul_of_nonneg_left hLa hK).trans_lt htl
  obtain ⟨hdef, hbd, hmem⟩ := hDev (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P Q.m₁_le (cube0 S n k)
    hThD hcol hRM hmT (zoneOne S Q (cube0 S n k) j hj) hone A' hA'l 0 (c₁₅ * a) le_rfl (by positivity)
    (by rw [mul_zero]; exact hcd.le) hc1 hc3 hPl hlayer
  refine ⟨?_, by rw [← hTL]; exact hbd, hmem, hdef⟩
  -- the holomorphy
  have hAz : AnalyticAt ℂ (fun B' : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG =>
      fun b : supportBondSet (zoneT S Q (cube0 S n k) j hj)
        (SeqDom.ef (zoneT S Q (cube0 S n k) j hj) ⁻¹' cube0 S n k) => zoneH c_u (dataL hG _ B') b.val.1 b.val.2) B := by
    have h1 : AnalyticAt ℂ (fun B' => zoneH c_u (dataL hG _ B')) B :=
      AnalyticAt.comp (g := zoneH c_u) (f := dataL hG _) (zoneH_analyticAt c_u hBd (fun cb => (B cb).2))
        ((dataL hG _).analyticAt B)
    refine analyticAt_pi_iff.2 fun b => ?_
    have h2 : AnalyticAt ℂ (fun F : Form1 N (SequenceAverages.N0 S) => F b.val.1 b.val.2)
        (zoneH c_u (dataL hG _ B)) :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (SequenceAverages.N0 S) => Mat) b.val.2).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site (SequenceAverages.N0 S) → Mat)
          b.val.1)).analyticAt _
    exact AnalyticAt.comp (g := fun F : Form1 N (SequenceAverages.N0 S) => F b.val.1 b.val.2)
      (f := fun B' => zoneH c_u (dataL hG _ B')) h2 h1
  exact deviation_param_analyticAt (zoneOne S Q (cube0 S n k) j hj) _ B hAz hdef
    (hAn (zoneT S Q (cube0 S n k) j hj) hThD hmT _ hcol hRM (zoneOne S Q (cube0 S n k) j hj) hone A' hA'l
      0 (c₁₅ * a) le_rfl (by positivity) (by rw [mul_zero]; exact hca.le) hc2 hPl hlayer)

end RetainedSmallField
end CoreLean

end
