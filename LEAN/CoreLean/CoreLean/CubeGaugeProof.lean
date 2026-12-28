module

public import CoreLean.CubeFieldNorm
public import CoreLean.CubeHolder
public import CoreLean.CubeBlockClause
public import CoreLean.CubeHoloReal
public import CoreLean.CubeFactor
public import CoreLean.CubeCovClause
public import CoreLean.CubeGaugeParts
public import CoreLean.CubeGaugeChartStatement

@[expose] public section

/-! # `prop:cube-gauge`, CG11: the proposition

**`prop:cube-gauge`** (`cube_gauge_statement`). The number `c₁₁` is the least of the numbers of the identity
(`cube_identity_rep`), the form (`cube_h_rep`), the factorisation (`cube_factor`) and the block clause
(`cube_block_clause`); `C₁₇` the largest of `1`, `|C_mm|C_B`, `|C_H|C_B` and `C_f`, with `C_B` the bound of the deviation,
`C_H` the constant of the Hölder bound (`cube_holder`, a function of `L`, `B₆'` and `δ` only) and `C_f` that of the
factorisation. For every cube there is a chart (`cube_chart_nonempty`); the gauge of the cube is `w = w''^{−1}ĝu` and
`𝔥 = 𝓗(𝔟_{B''})` of the chart. Its clauses:
* (i) `CubeChart.gauge_eq_of` with `cube_identity_rep`;
* (ii) the holomorphy on the set where `w` and `𝔥` are holomorphic in `A'` (`CubeChart.holoSet`), which contains the
  representatives (`cube_point_analytic` with the facts of `cube_h_rep`), and the values in `G` and `𝔤`
  (`cube_point_real`), a representative being the pair `cubeMkPair` of its form, base and second entry;
* (iii) `CubeChart.cov_exists`, the uniqueness of `ū` on `□₀` by `cube_block_clause` (every site of `□₀` lies in the
  block of its determining point).
The bounds `eq:cube-gauge` on `□^{∼4}` are bounded by `‖𝔥‖_{∞,*}` (`cube4_sup_le`, `cube4_grad_le`), which is at most
`C_mm‖B''‖ ≤ |C_mm|C_BMα'₀` (`cube_h_rep`); the Hölder bound is `cube_holder` for `β ≤ β_b`, `β_b` at most the exponent of the background field of the
constants (`DerivedConstants.βb`, which the core takes to be `½(1 + β_d)`); the factorisation is
`cube_factor`; the block clause is `cube_block_clause`.
The gauge is that of the chart `c` (`cube_gauge_chart_statement`, FINDINGS F568).
* `le_C17`, `holderConstant`, `cube_gauge_chart_statement`, `cube_gauge_statement`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages RelativeAverage
  RetainedVariational BlockPaths LatticePaths LevelsBridge PairConcrete SFBounds WalkLocal RetainedGauge AverageHolo
  BlockFormDirichlet StepCubes

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- A bound `a ≤ bX` with `b ≤ C` and `X ≥ 0` is a bound `a ≤ CX`. -/
theorem le_C17 {a b C X : ℝ} (hX : 0 ≤ X) (hab : a ≤ b * X) (hb : b ≤ C) : a ≤ C * X :=
  hab.trans (mul_le_mul_of_nonneg_right hb hX)

/-- The constant of the Hölder bound of `cube_holder`, a function of `L`, `B₆'` and `δ`. -/
def holderConstant (L : ℕ) (B₆' δ : ℝ) : ℝ :=
  768 * (L : ℝ) ^ 3 * B₆' * (2 ^ 15 * (L : ℝ) ^ 2 + 1) *
    (2 ^ 21 * (L : ℝ) ^ 8 * Real.exp (2 * (1 / 2 * δ)) * (1 / 2 * δ)⁻¹ ^ 4)

/-- **`prop:cube-gauge`.** -/
theorem cube_gauge_chart_statement (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hL11 : 11 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) {βb : ℝ} (hβb : βb ≤ P₀.βb) :
    CubeGaugeChartStatement hG R₀ P₀ βb := by
  classical
  have hComplex : G.carrier ≤ G.complexified := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨cI, hcI, hI⟩ := cube_identity_rep G hG hGc hconn hN R₀ P₀ hP₀
  obtain ⟨cH, CB, hcH, hCB, hH⟩ := cube_h_rep G hG hGc hN R₀ P₀ hP₀
  obtain ⟨cF, Cf, hcF, hCf, hF⟩ := cube_factor G hG hGc hN R₀ hL11 P₀ hP₀
  obtain ⟨cK, hcK, hK⟩ := cube_block_clause G hG hGc hconn hN R₀ hL11 P₀ hP₀
  set Chol := holderConstant R₀.L P₀.B₆' P₀.δ with hChol
  set c₁₁ := min (min cI cH) (min cF cK) with hc₁₁
  set C₁₇ := max 1 (max (|P₀.Cmm| * CB) (max (|Chol| * CB) Cf)) with hC₁₇
  have hc₁₁0 : 0 < c₁₁ := lt_min (lt_min hcI hcH) (lt_min hcF hcK)
  have hcI' : c₁₁ ≤ cI := (min_le_left _ _).trans (min_le_left _ _)
  have hcH' : c₁₁ ≤ cH := (min_le_left _ _).trans (min_le_right _ _)
  have hcF' : c₁₁ ≤ cF := (min_le_right _ _).trans (min_le_left _ _)
  have hcK' : c₁₁ ≤ cK := (min_le_right _ _).trans (min_le_right _ _)
  have hC1 : |P₀.Cmm| * CB ≤ C₁₇ := (le_max_left _ _).trans (le_max_right _ _)
  have hC2 : |Chol| * CB ≤ C₁₇ := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC3 : Cf ≤ C₁₇ := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨c₁₁, C₁₇, hc₁₁0, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro S Q hSL hSame hϱ hM h10 n hn α₀ α₁ hα₀ hα₁ hsm k
  have c : CubeChart Q n hn k := Classical.choice (cube_chart_nonempty hG hGc R₀ P₀ hP₀ S Q hSL hSame hϱ hM n hn k)
  -- the facts at the representatives
  have hI' := hI c₁₁ hc₁₁0 hcI' S Q hSL hSame hϱ hM h10 n hn k c hα₀ hα₁ hsm
  have hH' := hH c₁₁ hc₁₁0 hcH' S Q hSL hSame hϱ hM h10 n hn k c hα₀ hα₁ hsm
  have hF' := hF c₁₁ hc₁₁0 hcF' S Q hSL hSame hϱ hM h10 n hn k c hα₀ hα₁ hsm
  have hK' := hK c₁₁ hc₁₁0 hcK' S Q hSL hSame hϱ hM h10 n hn k c hα₀ hα₁ hsm
  -- the setting of `T_□`
  obtain ⟨hcol, hRM, hTh, -, -, hmT, -⟩ :=
    cube_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM (l := n + 1) (by omega) hn (isScaleCube_stepCube S n k)
  have hL : 11 ≤ (cubeT S Q n hn k).L := by change 11 ≤ S.L; rw [hSL]; exact hL11
  have hTh' : hS (cubeT S Q n hn k) = hS R₀ := hTh
  have hh : 1 ≤ hS (cubeT S Q n hn k) := by
    rw [hTh']; unfold hS; omega
  have hnl := level_size_all (cubeT S Q n hn k) hmT
  have hr : 0 < Q.P.C_d * cubeEps S Q :=
    mul_pos (zero_lt_one.trans_le Q.P.one_le_C_d) (div_pos Q.P.aV1'_pos Q.P.C_d'_pos)
  have hMα₀ : 0 ≤ (S.L : ℝ) ^ S.mM * α₀ := by positivity
  have hMα : 0 ≤ (S.L : ℝ) ^ S.mM * (α₀ + α₁) := by positivity
  have hCmm : Q.P.Cmm = P₀.Cmm := hSame.2.2.2.2.2.2.2.2.2.2.1
  have hB₆' : Q.P.B₆' = P₀.B₆' := hSame.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hδ : Q.P.δ = P₀.δ := hSame.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hβbQ : Q.P.βb = P₀.βb := hSame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  -- a representative is the pair of its form, base and second entry
  have hqe : ∀ q U A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' → q = cubeMkPair n k A' U q.2 :=
    fun q U A' hq => Prod.ext (funext hq.rep) rfl
  -- the gauge of the cube
  let g : CubeGauge Q n hn k α₀ α₁ (baseSite S n k) :=
    { w := fun q U _ => c.w q U
      h := fun q U _ => c.h q
      gauge_eq := fun q U A' hq => c.gauge_eq_of q U (hI' q U A' hq)
      holo := fun U J => by
        refine ⟨c.holoSet U J, c.isOpen_holoSet U J, fun A' hq => ?_, (c.differentiableOn_holoSet U J).1,
          (c.differentiableOn_holoSet U J).2⟩
        obtain ⟨-, -, hBl, -, -, hsmB, -, -, hdef, hdat, hW⟩ := hH' _ U A' hq
        have ha := cube_point_analytic c U J A' hW hdef hdat hsmB hBl
        exact ⟨ha.2, ha.1⟩
      real := fun q U A' hq hA => by
        have e := hqe q U A' hq
        obtain ⟨-, -, hBl, hBr, -, hsmB, -, -, -, -, -⟩ := hH' q U A' hq
        rw [e] at hBl hBr hsmB ⊢
        exact cube_point_real c U hq.real_mem q.2 A' hA hsmB hBl (hBr hA)
      lie := fun q U A' hq μ y => by
        obtain ⟨-, -, hBl, -, -, hsmB, -, -, -, -, -⟩ := hH' q U A' hq
        obtain ⟨-, -, hAll⟩ := c.move
        exact (hAll _ hsmB hBl).2.1 μ y
      cov := fun q U A' v U' A'' hv hq hq' => by
        obtain ⟨-, -, hBl, -, -, hBn, -, -, -, -, -⟩ := hH' q U A' hq
        obtain ⟨-, -, -, -, -, hBn', -, -, -, -, -⟩ := hH' _ U' A'' hq'
        obtain ⟨p1, p2, p4, p5⟩ := c.cov_exists hGc hComplex hh hL hnl hRM hr h10 hcol q U U' v hv
          (hI' q U A' hq) (hI' _ U' A'' hq') hBl hBn hBn'
        refine ⟨_, p1, p2, fun ub' h1 h2 x hx => ?_, p4, p5⟩
        have hy := mem_determiningBlockOfFine (cubeT S Q n hn k) x
        exact (hK' q U A' v U' A'' ub' hq hq' h1 h2 _ x hy).trans
          (hK' q U A' v U' A'' _ hq hq' p1 p2 _ x hy).symm }
  refine ⟨c, g, fun _ _ _ => ⟨rfl, rfl⟩, fun q U A' hq => ?_,
    fun q U A' v U' A'' ub hv hq hq' h1 h2 y x hy _ => hK' q U A' v U' A'' ub hq hq' h1 h2 y x hy⟩
  obtain ⟨-, -, hBl, -, hBCB, hBn, -, hhn, -, -, -⟩ := hH' q U A' hq
  have hland : landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
      (fun _ => 1) (c.h q) ≤ |P₀.Cmm| * CB * ((S.L : ℝ) ^ S.mM * α₀) := by
    refine (hhn.trans ?_)
    rw [hCmm, mul_assoc]
    exact mul_le_mul (le_abs_self _) hBCB (norm_nonneg _) (abs_nonneg _)
  have hlandC : landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
      (fun _ => 1) (c.h q) ≤ C₁₇ * ((S.L : ℝ) ^ S.mM * α₀) := le_C17 hMα₀ hland hC1
  refine ⟨?_, ?_, fun β hβ0 hβ => ?_, ?_, ?_⟩
  · rw [mul_assoc]; exact (cube4_sup_le S Q hn k hM (c.h q)).trans hlandC
  · rw [mul_assoc]; exact (cube4_grad_le S Q hn k hM (c.h q)).trans hlandC
  · -- the Hölder bound
    have hhol := cube_holder S G hG R₀ P₀ hP₀ Q hSL hSame hM h10 hn k c.hΩ c.D c.F₀ c.inner
      (CubeChart.B Q n hn k q) hBl hBn.le β hβ0 (hβ.trans (hβb.trans hβbQ.ge))
    have hc : 768 * (S.L : ℝ) ^ 3 * Q.P.B₆' * (2 ^ 15 * (S.L : ℝ) ^ 2 + 1) *
        ((cubeT S Q n hn k).toContSeq).c1 (1 / 2) Q.P.δ = Chol := by
      have hc1 : ((cubeT S Q n hn k).toContSeq).c1 (1 / 2) P₀.δ =
          2 ^ 21 * (S.L : ℝ) ^ 8 * Real.exp (2 * (1 / 2 * P₀.δ)) * (1 / 2 * P₀.δ)⁻¹ ^ 4 := rfl
      have hLr : (S.L : ℝ) = (R₀.L : ℝ) := by rw [hSL]
      rw [hChol, holderConstant, hB₆', hδ, hc1, hLr]
    rw [hc] at hhol
    rw [mul_assoc]
    refine hhol.trans (le_C17 hMα₀ ?_ hC2)
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self _) hBCB (norm_nonneg _) (abs_nonneg _)
  · rw [mul_assoc]; exact hlandC
  · obtain ⟨wr, wc, hwr, hw⟩ := hF' q U A' hq
    refine ⟨wr, wc, hwr, fun x hx => ⟨(hw x hx).1, ?_⟩⟩
    rw [mul_assoc]
    exact le_C17 hMα (hw x hx).2 hC3

/-- **`prop:cube-gauge`** (`cube_gauge_chart_statement` without the chart). -/
theorem cube_gauge_statement (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hL11 : 11 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) {βb : ℝ} (hβb : βb ≤ P₀.βb) :
    CubeGaugeStatement hG R₀ P₀ βb :=
  (cube_gauge_chart_statement G hG hGc hconn hN R₀ hL11 P₀ hP₀ hβb).toStatement

end RetainedSmallField
end CoreLean

end
