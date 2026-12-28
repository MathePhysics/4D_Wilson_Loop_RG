module

public import CoreLean.LP4v
public import CoreLean.LP4w
public import CoreLean.LP5p
public import CoreLean.AA2a

@[expose] public section

/-! # `lem:layer-pair`(iv), LP4x: the derived minimiser of `𝐔^Y` on `□₀` is `(𝐔^Y)^{W}`

For every chart `d` of `𝖲_Y`, with `U₀` its base and `𝐔^Y` its configuration, `U_{l,□₀}(𝐔^Y; U₀) = (𝐔^Y)^{W}` on the
bonds of `□₀`, `W` the transports of the minimal sequence of `□₀`, provided the plaquettes of `U₀` in `□₀` are bounded
by `c₀(a₀/a_l)²` with `L²c₀` small. The family `z ↦ 𝐔^Y(z) = e^{ia₀𝒜_z}U₀` on the polydisc
`‖z‖ < min(C_dε₁(d), 2(K + 1)Lα₁)` satisfies the hypotheses of `cube_family_identity`: `𝒜_z` is holomorphic (the
chart's moved minimiser), with values in `𝔤^c` and `a_l‖𝒜_z‖ ≤ C_mm‖z‖` on `□₀` (`chart_fieldB_bounds`, the units of
`𝖲_Y` on `□₀` are at least `a_l` by `cube_localised`), and at the real points `chart_real_cube` applies with the
orbits of the moved data of the wide chart of `layerPair_v_pairV`. At `z = B`, the deviation of `d`, `𝐔^Y(B)` is the
configuration of `d`.
* `layerPair_iv_identity`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`U_{l,□₀}(𝐔^Y; U₀) = (𝐔^Y)^{W}` on `□₀`** (see the module documentation). -/
theorem layerPair_iv_identity (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ cdl cF : ℝ, 0 < cdl ∧ 0 < cF ∧ ∀ (S : SeqDom) (n : ℕ) (Q : PairSetting hG S), S.L = R₀.L →
      Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb → (hn : n < S.k) → S.Ω (n + 2) = ∅ → (h27 : 27 ≤ S.R) →
      (hmc : Q.mc ≤ S.mM) → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ Y : Set (Tor (ellT S.L S.mT)), IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y →
  ∀ Ys : Set (Tor (ellT S.L S.mT)), LayerSupport S Y Ys →
    let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' Ys
    ∀ α₀ α₁ : ℝ, 0 < α₀ → 0 < α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ cdl →
    ∀ (U V : SupportedConfig TY Yf N) (A' : supportBondSet TY Yf → Mat),
      (∀ b, U b ∈ G.carrier) → (∀ b, A' b ∈ G.lieC) → V = supportMove U A' →
      (∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i)) μ ν x →
        hs ((plaq (supportedConfigValue TY Yf U) μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k i) ^ 2) →
      (∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf, b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i)) →
        sp S.L S.k i * ‖A' b‖ ≤ α₁) →
    ∀ (l : ℕ), 1 ≤ l → l ≤ n + 1 → ∀ (hl : l ≤ S.k) (Qc : Set (Tor (ellT S.L S.mT))), IsScaleCube S (l - 1) Qc →
      tildeIter S (gridSide S (S.L ^ S.mM) (l - 1)) 8 Qc ⊆ S.Ω l →
      tildeIter S (gridSide S (S.L ^ S.mM) (l - 1)) 5 Qc ⊆ tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y →
    let Q0 := tildeIter S (gridSide S (S.L ^ S.mM) (l - 1)) 5 Qc
    ∀ (d : SupportChart hG SY Q.P Q.m₁_le Ys U V) (c₀ : ℝ), 0 ≤ c₀ → (S.L : ℝ) ^ 2 * c₀ ≤ cF →
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S Q0) μ ν x →
        hs ((plaq (supportedConfigValue TY Yf d.U₀) μ ν x : Mat) - 1) ≤ c₀ * (a0 S / sp S.L S.k l) ^ 2) →
      ∀ μ x, x ∈ bondsOf (fineSet S Q0) μ →
        derivedMinimiser S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Q0 (supportedConfigValue TY Yf d.U₀) d.critical μ x =
          (d.critical.gauge (blockChainTransport (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Q0) d.critical)) μ x := by
  obtain ⟨cF, hcF, hFam⟩ := cube_family_identity G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cR, hcR, hRC⟩ := chart_real_cube G hG hGc hconn R₀ P₀ hP₀
  have hP₀' := hP₀
  obtain ⟨-, -, -, -, -, hB₃, -⟩ := hP₀'
  set Lr : ℝ := (R₀.L : ℝ) with hLr
  have hL1 : (1 : ℝ) ≤ Lr := by rw [hLr]; exact_mod_cast R₀.Lpos
  have hB₃0 : 0 < P₀.B₃ := by linarith only [hB₃]
  have hCmm0 : 0 ≤ P₀.Cmm := P₀.B₆_nonneg.trans P₀.B₆_le
  set Cm : ℝ := P₀.Cmm + 1 with hCm
  have hCm0 : 0 < Cm := by rw [hCm]; linarith only [hCmm0]
  set cax : ℝ := min cR (cF / (2 * P₀.B₃ * Lr ^ 2)) with hcaxdef
  have hcax : 0 < cax := lt_min hcR (by positivity)
  obtain ⟨cA, K, hcA, hK, hPair⟩ := layerPair_v_pairV G hG hGc hconn R₀ P₀ hP₀ hcax
  have hK1 : (0 : ℝ) < K + 1 := by linarith only [hK]
  refine ⟨min cA (cF / (2 * Lr ^ 2 * Cm * (K + 1))), cF, lt_min hcA (by positivity), hcF, ?_⟩
  intro S n Q hSL hSame hϱ hn hS2 h27 hmc hM Y hY Ys hYs SY TY Yf α₀ α₁ hα₀ hα₁ hsmall U V A' hUG hA'l hV hPl hA'b
    l hl1 hln hl Qc hQc h8 h5 Q0 d c₀ hc₀ hc₀F hPlU μ x hx
  have e_B₃ : Q.P.B₃ = P₀.B₃ := hSame.2.2.2.2.2.1
  have e_Cmm : Q.P.Cmm = P₀.Cmm := hSame.2.2.2.2.2.2.2.2.2.2.1
  have hSLr : (S.L : ℝ) = Lr := by rw [hLr]; exact_mod_cast hSL
  obtain ⟨-, -, -, -, hmM2, -⟩ := setting_facts G hG R₀ P₀ hP₀ S n Q hSL hSame hϱ hn h27 hmc hM Y Ys hY hYs
  have hL1' : (1 : ℝ) ≤ (S.L : ℝ) := by rw [hSLr]; exact hL1
  obtain ⟨-, hα₁c⟩ := chart_small hL1' hmM2 hα₀.le hα₁.le hsmall
  obtain ⟨-, dw, hdwε, hBn, hBl, hMO⟩ := hPair S n Q hSL hSame hϱ hn h27 hmc hM Y hY Ys hYs α₀ α₁ hα₀ hα₁
    (hsmall.trans (min_le_left _ _)) U V A' hUG hA'l hV hPl hA'b
  -- the polydisc
  have hLα : 0 < (S.L : ℝ) * α₁ := by positivity
  set ρ : ℝ := 2 * ((K + 1) * ((S.L : ℝ) * α₁)) with hρdef
  have hρ : 0 < ρ := by positivity
  have hBρ : ‖supportDeviation hG SY Q.P Q.m₁_le Ys U V‖ < ρ := by
    have h1 : K * ((S.L : ℝ) * α₁) < 2 * ((K + 1) * ((S.L : ℝ) * α₁)) := by nlinarith only [hK, hLα]
    exact lt_of_le_of_lt hBn h1
  have hr : 0 < min (Q.P.C_d * d.ε₁) ρ := lt_min (lt_of_le_of_lt (norm_nonneg _) d.small) hρ
  have hρw : ρ ≤ dw.ε₁ := by
    rw [hdwε]
    have h0 : 0 ≤ 2 * ((S.L : ℝ) ^ 2 * α₀) := by positivity
    have h1 : 0 ≤ (K + 1) * ((S.L : ℝ) * α₁) := by positivity
    linarith only [h0, h1]
  -- the base
  have hUbG : LatticeKappa.IsGField G (supportedConfigValue TY Yf d.U₀) :=
    supportedConfigValue_isGField TY G Yf d.U₀ d.minimal.2.1.1
  -- the bound of the forms
  have hα₁' : α₁ ≤ cF / (2 * Lr ^ 2 * Cm * (K + 1)) :=
    (le_mul_of_one_le_left hα₁.le hL1').trans (hα₁c.trans (min_le_right _ _))
  have hc₁F : (S.L : ℝ) * (Cm * ρ) ≤ cF := by
    have key : (S.L : ℝ) * (Cm * (2 * ((K + 1) * ((S.L : ℝ) * α₁)))) = α₁ * (2 * Lr ^ 2 * Cm * (K + 1)) := by
      rw [hSLr]; ring
    rw [hρdef, key]
    exact (le_div_iff₀ (by positivity)).1 hα₁'
  refine hFam S Q hSL hSame hϱ hM l hl1 hl Qc hQc (supportedConfigValue TY Yf d.U₀) hUbG c₀ (Cm * ρ) hc₀
    (mul_pos hCm0 hρ) hc₀F hc₁F hPlU TY (min (Q.P.C_d * d.ε₁) ρ) hr (fun z => d.formB z) ?_ ?_ ?_
    (supportDeviation hG SY Q.P Q.m₁_le Ys U V) (lt_min d.small hBρ) hBl μ x hx
  · -- holomorphy
    intro z hz hzl
    obtain ⟨-, -, hAll⟩ := d.move
    exact (hAll z (lt_of_lt_of_le hz (min_le_left _ _)) hzl).1
  · -- values and bounds on `□₀`
    intro z hz hzl ν y hy
    have hb := chart_fieldB_bounds d z (lt_of_lt_of_le hz (min_le_left _ _)) hzl
    refine ⟨hb.1 ν y, ?_⟩
    have hloc := (cube_localised S n Q hn hmc hM Y hl1 hln h8 h5 _ hy.1).2
    have hsp : sp S.L S.k l ≤ vectorBlockSpacing TY y := WalkFamilies.sp_le_vectorBlockSpacing TY hloc
    have h1 := (hb.2 y ν ν).1
    have h2 : Q.P.Cmm * ‖z‖ ≤ Cm * ρ := by
      rw [e_Cmm]
      exact mul_le_mul (by rw [hCm]; linarith only) (hz.le.trans (min_le_right _ _)) (norm_nonneg _) hCm0.le
    exact ((mul_le_mul_of_nonneg_right hsp (norm_nonneg _)).trans h1).trans h2
  · -- the real points
    intro z hz hzr
    have hzd : ‖z‖ < Q.P.C_d * d.ε₁ := lt_of_lt_of_le hz (min_le_left _ _)
    have hzw : ‖z‖ ≤ dw.ε₁ := (hz.le.trans (min_le_right _ _)).trans hρw
    obtain ⟨α, hα, hαc, hO⟩ := hMO z hzw hzr
    obtain ⟨hAlie, hmin, horb⟩ := hRC S n Q hSL hSame hϱ hn hS2 h27 hmc hM Y hY Ys hYs U V d l hl1 hln hl Qc hQc h8 h5 z hzd
      hzr α hα (hαc.trans (min_le_left _ _)) hO
    refine ⟨fun ν y _ => hAlie ν y, Q.P.B₃ * (2 * ((S.L : ℝ) ^ 2 * α)),
      mul_nonneg (by rw [e_B₃]; exact hB₃0.le) (by positivity), ?_, hmin, horb⟩
    have hαc' : (S.L : ℝ) ^ 2 * α ≤ cF / (2 * P₀.B₃ * Lr ^ 2) := hαc.trans (min_le_right _ _)
    have key : (S.L : ℝ) ^ 2 * (Q.P.B₃ * (2 * ((S.L : ℝ) ^ 2 * α))) =
        ((S.L : ℝ) ^ 2 * α) * (2 * P₀.B₃ * Lr ^ 2) := by
      rw [e_B₃, hSLr]; ring
    rw [key]
    exact (le_div_iff₀ (by positivity)).1 hαc'

end RetainedSmallField
end CoreLean

end
