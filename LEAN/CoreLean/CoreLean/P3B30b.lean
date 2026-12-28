module

public import CoreLean.P3B30a
public import CoreLean.P3S1
public import CoreLean.P3B13b
public import CoreLean.P3B15
public import CoreLean.P3B16
public import CoreLean.P3B19
public import CoreLean.P3B20
public import CoreLean.P3B21
public import CoreLean.P3B22c
public import CoreLean.P3B23
public import CoreLean.P3B24d
public import CoreLean.P3B25

@[expose] public section

/-! # `lem:layer-pair`(i), P3B30b: the statement (i)

The chart exists (`layerPair_chart_exists`, with `‖B‖ ≤ KLα₁` and the orbit at `B₃ε₁`,
`ε₁ ≤ (2 + 2(K + 1))(L²α₀ + Lα₁)`), and at every chart: `B ∈ 𝔤^c` (`supportDeviation_bound_lieC`); the holomorphy
and the real clause (`chart_analytic_real`); `‖w_B − 1‖ ≤ C_wLC_mm‖B‖` (`chart_wB_bound`); `Ad_T^{±1} ≤ 3`
(`chart_transport_Ad`, `supported_W_bound`); the field (`layerPair_field`), the plaquettes (`layerPair_U0_plaq`,
`layerPair_critical_plaq`) and the currents (`layerPair_U0_current`, `layerPair_critical_current`) on `Y^{∼−1}`. With
`β = B₃ε₁ ≤ K_β(α₀ + α₁)`, `K_β = B₃(2 + 2(K + 1))L²`, and `ρ = C_mm‖B‖ ≤ K_ρα₁`, `K_ρ = C_mmKL`, every bound of (i)
is at most `C_dl(α₀ + α₁)` (resp. `C_dlα₁`) for `C_dl ≥ C_dl⁰ = K_β + (21 + 512N((L + L²)L² + L³))K_ρ + C_wLK_ρ + 1`,
and every smallness hypothesis of the ingredients is `Xs' ≤ m` for one of finitely many numbers `X ≤ M`, with
`s' = L^{m_M}(α₀ + α₁) ≤ c_dl ≤ m/M`. The statement is given for every `c_dl ≤ m/M` and `C_dl ≥ C_dl⁰` with
`C_dlc_dl ≤ 1/8`, so that it combines with the other items.
* `small_mul`, `layerPair_TY_facts`, `crit_current_arith`, `layerPair_i`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  LatticeKappa WalkFamilies
open SupportCont (Six)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

theorem small_mul {X M s m : ℝ} (hX : 0 ≤ X) (hXM : X ≤ M) (hM : 0 < M) (hs : 0 ≤ s) (hsm : s ≤ m / M) :
    X * s ≤ m := by
  calc X * s ≤ M * (m / M) := mul_le_mul hXM hsm hs hM.le
    _ = m := by field_simp

/-- `β + ρ + 512N((L + L²)L²ρ(ρ + β) + L³ρ³) ≤ β + (1 + 512N((L + L²)L² + L³))ρ` for `ρ + β ≤ 1`. -/
theorem crit_current_arith {β ρ L : ℝ} (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (h1 : ρ + β ≤ 1) :
    β + ρ + 512 * N * ((L + L ^ 2) * L ^ 2 * ρ * (ρ + β) + L ^ 3 * ρ ^ 3) ≤
      β + (1 + 512 * N * ((L + L ^ 2) * L ^ 2 + L ^ 3)) * ρ := by
  have hρ1 : ρ ≤ 1 := by linarith
  have a1 : ρ * (ρ + β) ≤ ρ := by nlinarith
  have a2 : ρ ^ 3 ≤ ρ := by
    have : ρ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hA : 0 ≤ (L + L ^ 2) * L ^ 2 := by positivity
  have hB : 0 ≤ L ^ 3 := by positivity
  have hN : (0 : ℝ) ≤ 512 * N := by positivity
  have e1 : (L + L ^ 2) * L ^ 2 * ρ * (ρ + β) ≤ (L + L ^ 2) * L ^ 2 * ρ := by
    have := mul_le_mul_of_nonneg_left a1 hA
    calc (L + L ^ 2) * L ^ 2 * ρ * (ρ + β) = (L + L ^ 2) * L ^ 2 * (ρ * (ρ + β)) := by ring
      _ ≤ (L + L ^ 2) * L ^ 2 * ρ := this
  have e2 : L ^ 3 * ρ ^ 3 ≤ L ^ 3 * ρ := mul_le_mul_of_nonneg_left a2 hB
  have e3 := mul_le_mul_of_nonneg_left (add_le_add e1 e2) hN
  nlinarith

/-- The geometric facts on the localised sequence `T_Y`. -/
theorem layerPair_TY_facts {hG : G.LieInput} (S : SeqDom) (n : ℕ) (Q : PairSetting hG S)
    (hn : n < S.k) (h27 : 27 ≤ S.R) (hmc : Q.mc ≤ S.mM) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    (Y : Set (Tor (ellT S.L S.mT))) (hY : IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y)
    (Ys : Set (Tor (ellT S.L S.mT))) (hYs : LayerSupport S Y Ys) (hR₂2 : 2 ≤ Q.P.R₂) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) :
    let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' Ys
    SupportCollar TY Yf ∧ 2 * TY.L ≤ TY.R * TY.L ^ TY.mM ∧ 2 ≤ TY.mT ∧ 2 ≤ S.mM := by
  intro SY TY Yf
  obtain ⟨hMesh, -, hmc1, hmcM, -, -⟩ := pairSetting_geometry Q hR₂2 hM hϱ
  have hmM2 : 2 ≤ S.mM := by omega
  have hWide : RetainedSupportWideCollar SY Q.P.m₁ Q.P.R₂ Ys :=
    LayerSupport.wideCollar hn hmc h27 hmcM hY hYs hMesh
  refine ⟨supportCollar_of_wide SY Q.m₁_le _ hWide hR₂2,
    reblock_two_L_le SY Q.m₁_le _ (by change 2 ≤ 27; norm_num) hmc1, ?_, hmM2⟩
  change 2 ≤ S.mT
  exact hmM2.trans S.mM_le

open Classical in
/-- **`lem:layer-pair`(i)** (see the module documentation). -/
theorem layerPair_i (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ cdl₀ Cdl₀ : ℝ, 0 < cdl₀ ∧ 0 < Cdl₀ ∧ ∀ cdl Cdl : ℝ, 0 < cdl → cdl ≤ cdl₀ → Cdl₀ ≤ Cdl → Cdl * cdl ≤ 1 / 8 →
  ∀ (S : SeqDom) (n : ℕ) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
    (hn : n < S.k) → S.Ω (n + 2) = ∅ →
    (h27 : 27 ≤ S.R) → (hmc : Q.mc ≤ S.mM) → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
  ∀ Y : Set (Tor (ellT S.L S.mT)), IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y →
  ∀ Ys : Set (Tor (ellT S.L S.mT)), LayerSupport S Y Ys →
  let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
  let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
  let Yf := SeqDom.ef TY ⁻¹' Ys
  let Ym1 := SeqDom.ef TY ⁻¹' (tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y ∩ Ys)
  ∀ α₀ α₁ : ℝ, 0 < α₀ → 0 < α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ cdl →
  ∀ (U V : SupportedConfig TY Yf N) (A' : supportBondSet TY Yf → Mat),
    (∀ b, U b ∈ G.carrier) → (∀ b, A' b ∈ G.lieC) → V = supportMove U A' →
    (∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i)) μ ν x →
      hs ((plaq (supportedConfigValue TY Yf U) μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k i) ^ 2) →
    (∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf, b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i)) →
      sp S.L S.k i * ‖A' b‖ ≤ α₁) →
    (Nonempty (SupportChart hG SY Q.P Q.m₁_le Ys U V) ∧
      ∀ d : SupportChart hG SY Q.P Q.m₁_le Ys U V,
        let U₀ : Config N (SequenceAverages.N0 TY) := supportedConfigValue TY Yf d.U₀
        (∀ μ x, AnalyticAt ℂ (fun A'' : supportBondSet TY Yf → Mat =>
          ((d.criticalAt (supportMove U A'') μ x : Matˣ) : Mat)) A') ∧
        (∀ x, AnalyticAt ℂ (fun A'' : supportBondSet TY Yf → Mat =>
          ((d.transportAt (supportMove U A'') x : Matˣ) : Mat)) A') ∧
        ((∀ b, A' b ∈ G.lie) →
          (∀ b : supportBondSet TY Yf, d.critical b.val.1 b.val.2 ∈ G.carrier) ∧ ∀ x, d.transport x ∈ G.carrier) ∧
        (∀ x, ‖((d.wB x : Matˣ) : Mat) - 1‖ ≤ Cdl * α₁) ∧ Cdl * α₁ ≤ 1 / 8 ∧
        (∀ x (Z : Mat), ‖Ad (d.transport x) Z‖ ≤ 3 * ‖Z‖ ∧ ‖Ad (d.transport x)⁻¹ Z‖ ≤ 3 * ‖Z‖) ∧
        (∀ x ∈ Ym1, ∀ μ ν, vectorBlockSpacing S x * ‖d.field μ x‖ + vectorBlockSpacing S x ^ 2 *
          ‖(((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • (Ad (U₀ ν x) (d.field μ (x + unit _ ν)) - d.field μ x)‖ ≤
            Cdl * α₁) ∧
        (∀ μ ν x, μ ≠ ν → PlaqIn Ym1 μ ν x →
          hs ((plaq U₀ μ ν x : Mat) - 1) ≤ Cdl * (α₀ + α₁) * (a0 S / plaqUnit S μ ν x) ^ 2 ∧
          hs ((plaq d.critical μ ν x : Mat) - 1) ≤ Cdl * (α₀ + α₁) * (a0 S / plaqUnit S μ ν x) ^ 2) ∧
        (∀ μ x, x ∈ bondsOf Ym1 μ → Six (PlaqIn Yf) μ x →
          bondUnit S μ x ^ 3 * ‖current (aC TY) hG U₀ μ x‖ ≤ Cdl * (α₀ + α₁) ∧
          bondUnit S μ x ^ 3 * ‖current (aC TY) hG d.critical μ x‖ ≤ Cdl * (α₀ + α₁))) := by
  let h := hS R₀
  have hh : 1 ≤ h := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨cdl₁, K, hcdl₁, hK, hEx⟩ := layerPair_chart_exists G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c19, K19, hc19, hK19, hDev⟩ := supportDeviation_bound_lieC G hG hGc h hh
  obtain ⟨ca, hca, hAR⟩ := chart_analytic_real G hG hGc h hh
  obtain ⟨rw, Cw, hrw, hCw, hWB⟩ := chart_wB_bound G hGc h hh
  obtain ⟨cWb, hcWb, hWb⟩ := supported_W_bound G hG hGc h hh
  have hP₀' := hP₀
  obtain ⟨-, -, hR₂, -, -, hB₃1, -⟩ := hP₀'
  set L : ℝ := (R₀.L : ℝ) with hLdef
  have hL1 : (1 : ℝ) ≤ L := by rw [hLdef]; exact_mod_cast R₀.Lpos
  have hL0 : 0 ≤ L := by linarith
  have hCmm : 0 ≤ P₀.Cmm := P₀.B₆_nonneg.trans P₀.B₆_le
  have hB₃0 : 0 ≤ P₀.B₃ := by linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hsq : 0 < Real.sqrt N := Real.sqrt_pos.2 hNr
  let E : ℝ := 2 + 2 * (K + 1)
  have hE : 0 < E := by positivity
  let Kβ : ℝ := P₀.B₃ * E * L ^ 2
  let Kρ : ℝ := P₀.Cmm * K * L
  have hKβ : 0 ≤ Kβ := by positivity
  have hKρ : 0 ≤ Kρ := by positivity
  let Mx : ℝ := 1 + K19 + K + L ^ 2 * Kβ + L * Kρ + Real.sqrt N * Kβ + 2 * Kρ + Kβ + Kρ
  have t1 : 0 ≤ L ^ 2 * Kβ := by positivity
  have t2 : 0 ≤ L * Kρ := by positivity
  have t3 : 0 ≤ Real.sqrt N * Kβ := by positivity
  have hMx1 : 1 ≤ Mx := by simp only [Mx]; linarith only [t1, t2, t3, hK19, hK, hKβ, hKρ]
  have hMx : 0 < Mx := by linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h48 : 0 < 1 / (48 * Real.sqrt N) := one_div_pos.2 (mul_pos (by norm_num) hsq)
  obtain ⟨m, hm, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ cdl₁ ∧ m ≤ c19 ∧ m ≤ ca ∧
      m ≤ cWb ∧ m ≤ 2 * rw ∧ m ≤ rw / 2 ∧ m ≤ Real.log 2 / 2 ∧ m ≤ 1 / (48 * Real.sqrt N) ∧ m ≤ 1 / 512 ∧
      m ≤ 1 := by
    refine ⟨min cdl₁ (min c19 (min ca (min cWb (min (2 * rw) (min (rw / 2) (min (Real.log 2 / 2)
      (min (1 / (48 * Real.sqrt N)) (min (1 / 512) 1)))))))),
      lt_min hcdl₁ (lt_min hc19 (lt_min hca (lt_min hcWb (lt_min (by positivity) (lt_min (by positivity)
        (lt_min (by positivity) (lt_min h48 (lt_min (by norm_num) one_pos)))))))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _)))))))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))))
  let Cdl₀ : ℝ := Kβ + (21 + 512 * N * ((L + L ^ 2) * L ^ 2 + L ^ 3)) * Kρ + Cw * L * Kρ + 1
  have hCN : 0 ≤ 512 * (N : ℝ) * ((L + L ^ 2) * L ^ 2 + L ^ 3) := by positivity
  have hCwLK : 0 ≤ Cw * L * Kρ := by positivity
  have hCdl₀ : 0 < Cdl₀ := by positivity
  refine ⟨m / Mx, Cdl₀, div_pos hm hMx, hCdl₀, ?_⟩
  intro cdl Cdl hcdl hcdl0 hCdl hCc S n Q hSL hSame hϱ hn hS2 h27 hmc hM Y hY Ys hYs SY TY Yf Ym1 α₀ α₁ hα₀ hα₁ hsmall
    U V A' hUG hA'lie hV hPl0 hA0
  subst hV
  have hSame' := hSame
  obtain ⟨-, -, e_R₂, -, -, e_B₃, -, -, -, -, e_Cmm, -, -, -, -⟩ := hSame'
  have hSLr : (S.L : ℝ) = L := by rw [hLdef]; exact_mod_cast hSL
  have hTL : (TY.L : ℝ) = S.L := rfl
  -- the geometry
  have hR₂2 : 2 ≤ Q.P.R₂ := by rw [e_R₂]; omega
  obtain ⟨hcol, hRM, hmT, hmM2⟩ := layerPair_TY_facts S n Q hn h27 hmc hM Y hY Ys hYs hR₂2 hϱ
  have hTh : hS TY = h := by
    change (S.L - 1) / 2 = (R₀.L - 1) / 2
    rw [hSL]
  obtain ⟨hPl, hA⟩ := layerPair_hyps S n Q hn h27 hmc Y Ys U A' α₀ α₁ hPl0 hA0
  -- the smallness
  set s' : ℝ := (S.L : ℝ) ^ S.mM * (α₀ + α₁) with hs'def
  obtain ⟨hα₀s, hα₁s⟩ := chart_small (by exact_mod_cast S.Lpos : (1 : ℝ) ≤ S.L) hmM2 hα₀.le hα₁.le
    (le_refl s')
  have hs'0 : 0 ≤ s' := by positivity
  have hs'm : s' ≤ m / Mx := hsmall.trans hcdl0
  have hX : ∀ X, 0 ≤ X → X ≤ Mx → X * s' ≤ m := fun X h0 h1 => small_mul h0 h1 hMx hs'0 hs'm
  have hsm : s' ≤ m := by simpa using hX 1 zero_le_one hMx1
  have hss : α₀ + α₁ ≤ s' := by
    have : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)
    exact le_mul_of_one_le_left (by positivity) this
  have hα₁c : α₁ ≤ cdl := by linarith only [hss, hsmall, hα₀]
  -- the chart, the deviation and the orbit
  obtain ⟨hNe, hBn, ε₁, hε₁0, hε₁b, hOrbit⟩ := hEx S n Q hSL hSame hϱ hn h27 hmc hM Y hY Ys hYs α₀ α₁ hα₀ hα₁
    (hsm.trans m1) U A' hUG hPl0 hA0
  have hK19L : K19 * ((TY.L : ℝ) * α₁) < Real.log 2 := by
    rw [hTL]
    have : K19 * ((S.L : ℝ) * α₁) ≤ K19 * s' := mul_le_mul_of_nonneg_left hα₁s hK19
    have h2 := hX K19 hK19 (by simp only [Mx]; linarith only [t1, t2, t3, hK19, hK, hKβ, hKρ])
    linarith only [this, h2, m7, hlog]
  obtain ⟨-, -, hBlie⟩ := hDev SY Q.P Q.m₁_le Ys hTh hcol hRM hmT U hUG A' hA'lie α₀ α₁ hα₀.le hα₁
    (hα₀s.trans (hsm.trans m2)) (hα₁s.trans (hsm.trans m2)) hK19L hPl hA
  refine ⟨hNe, fun d => ?_⟩
  intro U₀
  have hcrit : SupportedCriticalField TY hG Yf d.U₀ := by
    obtain ⟨-, -, -, -, hc⟩ := hOrbit
    exact hc d.U₀ d.minimal
  have hreg := hOrbit.regular_of_critical (AverageHolo.carrier_le_complexified G hGc hconn) d.U₀ d.minimal.1
    d.minimal.2.1 hcrit
  -- the two numbers `β = B₃ε₁` and `ρ = C_mm‖B‖`
  set B := supportDeviation hG SY Q.P Q.m₁_le Ys U (supportMove U A') with hBdef
  set β := Q.P.B₃ * ε₁ with hβdef
  set ρ := Q.P.Cmm * ‖B‖ with hρdef
  have hβ0 : 0 ≤ β := by rw [hβdef, e_B₃]; positivity
  have hρ0 : 0 ≤ ρ := by rw [hρdef, e_Cmm]; positivity
  have hβs : β ≤ Kβ * (α₀ + α₁) := by
    have hLL : (S.L : ℝ) * α₁ ≤ (S.L : ℝ) ^ 2 * α₁ := by
      have : (S.L : ℝ) ≤ (S.L : ℝ) ^ 2 :=
        le_self_pow₀ (by exact_mod_cast S.Lpos : (1 : ℝ) ≤ S.L) (by norm_num)
      exact mul_le_mul_of_nonneg_right this hα₁.le
    have h1 : ε₁ ≤ E * ((S.L : ℝ) ^ 2 * (α₀ + α₁)) := by
      refine hε₁b.trans (mul_le_mul_of_nonneg_left ?_ hE.le)
      calc (S.L : ℝ) ^ 2 * α₀ + (S.L : ℝ) * α₁ ≤ (S.L : ℝ) ^ 2 * α₀ + (S.L : ℝ) ^ 2 * α₁ :=
            by linarith only [hLL]
        _ = (S.L : ℝ) ^ 2 * (α₀ + α₁) := by ring
    rw [hβdef, e_B₃]
    calc P₀.B₃ * ε₁ ≤ P₀.B₃ * (E * ((S.L : ℝ) ^ 2 * (α₀ + α₁))) := mul_le_mul_of_nonneg_left h1 hB₃0
      _ = Kβ * (α₀ + α₁) := by simp only [Kβ, hSLr]; ring
  have hρs : ρ ≤ Kρ * α₁ := by
    rw [hρdef, e_Cmm]
    calc P₀.Cmm * ‖B‖ ≤ P₀.Cmm * (K * ((S.L : ℝ) * α₁)) := mul_le_mul_of_nonneg_left hBn hCmm
      _ = Kρ * α₁ := by simp only [Kρ, hSLr]; ring
  have hρs' : ρ ≤ Kρ * (α₀ + α₁) := hρs.trans (mul_le_mul_of_nonneg_left (by linarith only [hα₀]) hKρ)
  -- the smallness of `β` and `ρ`
  have sβ (X : ℝ) (h0 : 0 ≤ X) (h1 : X * Kβ ≤ Mx) : X * β ≤ m := by
    have h2 := hX (X * Kβ) (mul_nonneg h0 hKβ) h1
    have h3 : X * (Kβ * (α₀ + α₁)) ≤ X * (Kβ * s') :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hss hKβ) h0
    have h4 : X * β ≤ X * (Kβ * (α₀ + α₁)) := mul_le_mul_of_nonneg_left hβs h0
    have h5 : X * (Kβ * s') = X * Kβ * s' := by ring
    linarith only [h2, h3, h4, h5]
  have sρ (X : ℝ) (h0 : 0 ≤ X) (h1 : X * Kρ ≤ Mx) : X * ρ ≤ m := by
    have h2 := hX (X * Kρ) (mul_nonneg h0 hKρ) h1
    have h3 : X * (Kρ * (α₀ + α₁)) ≤ X * (Kρ * s') :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hss hKρ) h0
    have h4 : X * ρ ≤ X * (Kρ * (α₀ + α₁)) := mul_le_mul_of_nonneg_left hρs' h0
    have h5 : X * (Kρ * s') = X * Kρ * s' := by ring
    linarith only [h2, h3, h4, h5]
  have hL2β : (S.L : ℝ) ^ 2 * β ≤ m := by rw [hSLr]; exact sβ _ (by positivity) (by simp only [Mx]; linarith only [t1, t2, t3, hK19, hK, hKβ, hKρ])
  have hLρ : (S.L : ℝ) * ρ ≤ m := by rw [hSLr]; exact sρ _ hL0 (by simp only [Mx]; linarith only [t1, t2, t3, hK19, hK, hKβ, hKρ])
  have hNβ : Real.sqrt N * β ≤ m := sβ _ hsq.le (by simp only [Mx]; linarith only [t1, t2, t3, hK19, hK, hKβ, hKρ])
  have h2ρ : 2 * ρ ≤ m := sρ _ (by norm_num) (by simp only [Mx]; linarith only [t1, t2, t3, hK19, hK, hKβ, hKρ])
  have hβ1 : β ≤ m := by simpa using sβ 1 zero_le_one (by simp only [Mx]; linarith only [t1, t2, t3, hK19, hK, hKβ, hKρ])
  have hρ1 : ρ ≤ m := by simpa using sρ 1 zero_le_one (by simp only [Mx]; linarith only [t1, t2, t3, hK19, hK, hKβ, hKρ])
  have hBm : ‖B‖ ≤ m := by
    have h1 : ‖B‖ ≤ K * s' := hBn.trans (mul_le_mul_of_nonneg_left hα₁s hK)
    have h2 := hX K hK (by simp only [Mx]; linarith only [t1, t2, t3, hK19, hK, hKβ, hKρ])
    linarith only [h1, h2]
  -- the holomorphy and the real clause
  obtain ⟨hcA, htA, hRe⟩ := hAR A' d hTh hmT hcol hRM hUG hA'lie α₀ α₁ hα₀.le hα₁
    (hα₀s.trans (hsm.trans m3)) (hα₁s.trans (hsm.trans m3)) hPl hA hβ0 (hL2β.trans m3) hreg hBlie
    (hBm.trans m3) (hLρ.trans m3)
  -- `w_B` and the transports
  have hw : ∀ x, ‖((d.wB x : Matˣ) : Mat) - 1‖ ≤ Cdl * α₁ := by
    intro x
    refine (hWB d hTh hcol hRM hβ0 (hL2β.trans m5) hreg hBlie (hLρ.trans m6) x).trans ?_
    have h1 : Cw * ((TY.L : ℝ) * ρ) ≤ Cw * L * Kρ * α₁ := by
      rw [hTL, hSLr]
      calc Cw * (L * ρ) ≤ Cw * (L * (Kρ * α₁)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρs hL0) hCw.le
        _ = Cw * L * Kρ * α₁ := by ring
    have h2 : Cw * L * Kρ ≤ Cdl := by
      have : 0 ≤ (21 + 512 * N * ((L + L ^ 2) * L ^ 2 + L ^ 3)) * Kρ := by positivity
      simp only [Cdl₀] at hCdl; linarith only [hCdl, this, hKβ]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hα₁.le)
  have h18 : Cdl * α₁ ≤ 1 / 8 := (mul_le_mul_of_nonneg_left hα₁c (hCdl₀.le.trans hCdl)).trans hCc
  have hAd : ∀ x (Z : Mat), ‖Ad (d.transport x) Z‖ ≤ 3 * ‖Z‖ ∧ ‖Ad (d.transport x)⁻¹ Z‖ ≤ 3 * ‖Z‖ := by
    intro x Z
    exact chart_transport_Ad d x ((hw x).trans h18)
      (hWb TY hTh hmT Yf hcol hRM U hUG A' hA'lie α₀ α₁ hα₀.le hα₁ (hα₀s.trans (hsm.trans m4))
        (hα₁s.trans (hsm.trans m4)) hPl hA x) Z
  -- the comparison constants
  have hCβ : Kβ ≤ Cdl := by
    have : 0 ≤ (21 + 512 * N * ((L + L ^ 2) * L ^ 2 + L ^ 3)) * Kρ := by positivity
    simp only [Cdl₀] at hCdl; linarith only [hCdl, this, hCwLK]
  have hβC : β ≤ Cdl * (α₀ + α₁) := hβs.trans (mul_le_mul_of_nonneg_right hCβ (by linarith only [hα₀, hα₁]))
  have hβρC : β + 20 * ρ ≤ Cdl * (α₀ + α₁) := by
    have h1 : β + 20 * ρ ≤ (Kβ + 20 * Kρ) * (α₀ + α₁) := by linarith only [hβs, hρs']
    have h2 : Kβ + 20 * Kρ ≤ Cdl := by
      have : 0 ≤ (1 + 512 * N * ((L + L ^ 2) * L ^ 2 + L ^ 3)) * Kρ := by positivity
      simp only [Cdl₀] at hCdl; linarith only [hCdl, this, hCwLK]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by linarith only [hα₀, hα₁]))
  have hcurC : β + (1 + 512 * N * (((S.L : ℝ) + (S.L : ℝ) ^ 2) * (S.L : ℝ) ^ 2 + (S.L : ℝ) ^ 3)) * ρ ≤
      Cdl * (α₀ + α₁) := by
    rw [hSLr]
    have h1 : β + (1 + 512 * N * ((L + L ^ 2) * L ^ 2 + L ^ 3)) * ρ ≤
        (Kβ + (1 + 512 * N * ((L + L ^ 2) * L ^ 2 + L ^ 3)) * Kρ) * (α₀ + α₁) := by
      have := mul_le_mul_of_nonneg_left hρs' (by positivity : (0 : ℝ) ≤ 1 + 512 * N * ((L + L ^ 2) * L ^ 2 + L ^ 3))
      linarith only [hβs, this]
    have h2 : Kβ + (1 + 512 * N * ((L + L ^ 2) * L ^ 2 + L ^ 3)) * Kρ ≤ Cdl := by
      have : 0 ≤ 20 * Kρ := by positivity
      simp only [Cdl₀] at hCdl; linarith only [hCdl, this, hCwLK]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by linarith only [hα₀, hα₁]))
  refine ⟨hcA, htA, hRe, hw, h18, hAd, ?_, ?_, ?_⟩
  · -- the field
    intro x hx μ ν
    refine (layerPair_field G hG S n Q hn hS2 h27 hmc hM Y Ys U (supportMove U A') d hBlie x hx μ ν).trans ?_
    have : 2 * Q.P.Cmm * ‖B‖ ≤ 2 * Kρ * α₁ := by
      have := mul_le_mul_of_nonneg_left hρs (by norm_num : (0 : ℝ) ≤ 2)
      rw [hρdef] at this; linarith only [this]
    have h2 : 2 * Kρ ≤ Cdl := by
      have : 0 ≤ (19 + 512 * N * ((L + L ^ 2) * L ^ 2 + L ^ 3)) * Kρ := by positivity
      simp only [Cdl₀] at hCdl; linarith only [hCdl, this, hCwLK, hKβ]
    calc 2 * Q.P.Cmm * ‖B‖ ≤ 2 * Kρ * α₁ := this
      _ ≤ Cdl * α₁ := mul_le_mul_of_nonneg_right h2 hα₁.le
  · -- the plaquettes
    intro μ ν x hμν hx
    have hsq0 : 0 ≤ (a0 S / plaqUnit S μ ν x) ^ 2 := sq_nonneg _
    refine ⟨?_, ?_⟩
    · exact (layerPair_U0_plaq G hG hGc hconn S n Q hn hS2 h27 hmc hM Y Ys U _ d hOrbit μ ν x hμν hx).trans
        (mul_le_mul_of_nonneg_right hβC hsq0)
    · refine (layerPair_critical_plaq G hG hGc hconn S n Q hn hS2 h27 hmc hM Y Ys U _ d hOrbit hBlie hβ0
        (hNβ.trans m9) (by
          have e : 2 * Q.P.Cmm * ‖B‖ ≤ 1 / 512 := by
            rw [show 2 * Q.P.Cmm * ‖B‖ = 2 * ρ by rw [hρdef]; ring]
            exact h2ρ.trans m9
          exact e) μ ν x hμν hx).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ hsq0
      have : β + 10 * (2 * Q.P.Cmm * ‖B‖) = β + 20 * ρ := by rw [hρdef]; ring
      rw [this]; exact hβρC
  · -- the currents
    intro μ x hx hSix
    refine ⟨(layerPair_U0_current G hG hGc hconn S n Q hn hS2 h27 hmc hM Y Ys U _ d hOrbit μ x hx hSix).trans hβC, ?_⟩
    refine (layerPair_critical_current G hG hGc hconn S n Q hn hS2 h27 hmc hM Y Ys hRM U _ d hOrbit hBlie hβ0
      (hL2β.trans m8) (hLρ.trans m8) μ x hx hSix).trans ?_
    have hρβ : ρ + β ≤ 1 := by linarith only [hρ1, hβ1, m9]
    exact (crit_current_arith hβ0 hρ0 (by exact_mod_cast (Nat.zero_le _)) hρβ).trans hcurC

end RetainedSmallField
end CoreLean

end
