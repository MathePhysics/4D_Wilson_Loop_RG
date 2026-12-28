module

public import CoreLean.DomainPair9

@[expose] public section

/-! # `lem:domain-pair`(iv): the derived minimiser of `𝐔^Y` on `□₀`, on the given sequence

BALABAN_CORE.tex (`959793639893`), proof of `lem:domain-pair`(iv), "the derived minimiser": "Let `𝖲_□` be the minimal
sequence of `□₀` of the order `n + 1` … By Theorem `thm:minimiser`(ii) and Lemma `lem:axial-representative`, with the
recursion `eq:axial-transformation` for the reference `id`, `𝐔_□ = (𝐔^Y)^g`."

`layerPair_iv_identity` (LP4x) for the sequence `univSeq S₀ n` of the charts of `lem:domain-pair`, with the derived
minimiser and the transports `W` of the minimal sequence of `□₀` formed on `S₀`: the minimal sequence of `□₀` reads the
lattice only, and for `univSeq S₀ n` it equals that for `S₀` (`minimalSeq_univ`), so that the minimality and the orbit
clause at the real points carry over (`minimal_orbit_transport`) and `cube_family_identity` applies on `S₀`. The proof is
that of LP4x otherwise.
* `layerPair_iv_identity_base`. -/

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
/-- **`U_{l,□₀}(𝐔^Y; U₀) = (𝐔^Y)^{W}` on `□₀`, on the given sequence** (see the module documentation). -/
theorem layerPair_iv_identity_base (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ cdl cF : ℝ, 0 < cdl ∧ 0 < cF ∧ ∀ (S₀ : SeqDom) (n : ℕ) (hn₀ : n + 1 ≤ S₀.k) (Q₀ : PairSetting hG S₀),
      S₀.L = R₀.L →
      (Q₀.toUniv n hn₀).P.SameNumbers P₀ → (Q₀.toUniv n hn₀).P.ϱ ≤ (Q₀.toUniv n hn₀).layer.ϱb → (hn : n < (univSeq S₀ n hn₀).k) → (univSeq S₀ n hn₀).Ω (n + 2) = ∅ → (h27 : 27 ≤ (univSeq S₀ n hn₀).R) →
      (hmc : (Q₀.toUniv n hn₀).mc ≤ (univSeq S₀ n hn₀).mM) → 2 * (27 + (univSeq S₀ n hn₀).L) * (univSeq S₀ n hn₀).L ^ (Q₀.toUniv n hn₀).mc ≤ (univSeq S₀ n hn₀).L ^ (univSeq S₀ n hn₀).mM →
    ∀ Y : Set (Tor (ellT (univSeq S₀ n hn₀).L (univSeq S₀ n hn₀).mT)), IsCubeUnion (univSeq S₀ n hn₀) (gridSide (univSeq S₀ n hn₀) ((univSeq S₀ n hn₀).L ^ (univSeq S₀ n hn₀).mM) n) Y →
    let SY := localisedSeq (univSeq S₀ n hn₀) (Q₀.toUniv n hn₀).P.m₁ (Q₀.toUniv n hn₀).mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY (Q₀.toUniv n hn₀).P.m₁ (Q₀.toUniv n hn₀).m₁_le (retained_base_cells (S := SY) (Q₀.toUniv n hn₀).m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' Y
    ∀ α₀ α₁ : ℝ, 0 < α₀ → 0 < α₁ → ((univSeq S₀ n hn₀).L : ℝ) ^ (univSeq S₀ n hn₀).mM * (α₀ + α₁) ≤ cdl →
    ∀ (U V : SupportedConfig TY Yf N) (A' : supportBondSet TY Yf → Mat),
      (∀ b, U b ∈ G.carrier) → (∀ b, A' b ∈ G.lieC) → V = supportMove U A' →
      (∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' (Y ∩ (univSeq S₀ n hn₀).Ω i)) μ ν x →
        hs ((plaq (supportedConfigValue TY Yf U) μ ν x : Mat) - 1) ≤ α₀ * (a0 (univSeq S₀ n hn₀) / sp (univSeq S₀ n hn₀).L (univSeq S₀ n hn₀).k i) ^ 2) →
      (∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf, b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' (Y ∩ (univSeq S₀ n hn₀).Ω i)) →
        sp (univSeq S₀ n hn₀).L (univSeq S₀ n hn₀).k i * ‖A' b‖ ≤ α₁) →
    ∀ (l : ℕ), 1 ≤ l → l ≤ n + 1 → ∀ (hl : l ≤ (univSeq S₀ n hn₀).k) (Qc : Set (Tor (ellT (univSeq S₀ n hn₀).L (univSeq S₀ n hn₀).mT))), IsScaleCube (univSeq S₀ n hn₀) (l - 1) Qc →
      tildeIter (univSeq S₀ n hn₀) (gridSide (univSeq S₀ n hn₀) ((univSeq S₀ n hn₀).L ^ (univSeq S₀ n hn₀).mM) (l - 1)) 8 Qc ⊆ (univSeq S₀ n hn₀).Ω l →
      tildeIter (univSeq S₀ n hn₀) (gridSide (univSeq S₀ n hn₀) ((univSeq S₀ n hn₀).L ^ (univSeq S₀ n hn₀).mM) (l - 1)) 5 Qc ⊆ tildeNeg (univSeq S₀ n hn₀) (gridSide (univSeq S₀ n hn₀) ((univSeq S₀ n hn₀).L ^ (univSeq S₀ n hn₀).mM) n) 2 Y →
    let Q0 := tildeIter (univSeq S₀ n hn₀) (gridSide (univSeq S₀ n hn₀) ((univSeq S₀ n hn₀).L ^ (univSeq S₀ n hn₀).mM) (l - 1)) 5 Qc
    ∀ (d : SupportChart hG SY (Q₀.toUniv n hn₀).P (Q₀.toUniv n hn₀).m₁_le Y U V) (c₀ : ℝ), 0 ≤ c₀ → ((univSeq S₀ n hn₀).L : ℝ) ^ 2 * c₀ ≤ cF →
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet (univSeq S₀ n hn₀) Q0) μ ν x →
        hs ((plaq (supportedConfigValue TY Yf d.U₀) μ ν x : Mat) - 1) ≤ c₀ * (a0 (univSeq S₀ n hn₀) / sp (univSeq S₀ n hn₀).L (univSeq S₀ n hn₀).k l) ^ 2) →
      ∀ μ x, x ∈ bondsOf (fineSet (univSeq S₀ n hn₀) Q0) μ →
        derivedMinimiser S₀ hG Q₀.P Q₀.mc l hl Q₀.mc_le Q₀.m₁_le Q0 (supportedConfigValue TY Yf d.U₀) d.critical μ x =
          (d.critical.gauge (blockChainTransport (derivedSeq S₀ hG Q₀.P Q₀.mc l hl Q₀.mc_le Q0) d.critical)) μ x := by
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
  intro S₀ n hn₀ Q₀ hSL hSame hϱ hn hS2 h27 hmc hM Y hY SY TY Yf α₀ α₁ hα₀ hα₁ hsmall U V A' hUG hA'l hV hPl hA'b
    l hl1 hln hl Qc hQc h8 h5 Q0 d c₀ hc₀ hc₀F hPlU μ x hx
  have e_B₃ : (Q₀.toUniv n hn₀).P.B₃ = P₀.B₃ := hSame.2.2.2.2.2.1
  have e_Cmm : (Q₀.toUniv n hn₀).P.Cmm = P₀.Cmm := hSame.2.2.2.2.2.2.2.2.2.2.1
  have hSLr : ((univSeq S₀ n hn₀).L : ℝ) = Lr := by rw [hLr]; exact_mod_cast hSL
  obtain ⟨-, -, -, -, hmM2, -⟩ := setting_facts G hG R₀ P₀ hP₀ (univSeq S₀ n hn₀) n (Q₀.toUniv n hn₀) hSL hSame hϱ hn h27 hmc hM Y Y hY (layerSupport_self _ Y)
  have hL1' : (1 : ℝ) ≤ ((univSeq S₀ n hn₀).L : ℝ) := by rw [hSLr]; exact hL1
  obtain ⟨-, hα₁c⟩ := chart_small hL1' hmM2 hα₀.le hα₁.le hsmall
  obtain ⟨-, dw, hdwε, hBn, hBl, hMO⟩ := hPair (univSeq S₀ n hn₀) n (Q₀.toUniv n hn₀) hSL hSame hϱ hn h27 hmc hM Y hY Y (layerSupport_self _ Y) α₀ α₁ hα₀ hα₁
    (hsmall.trans (min_le_left _ _)) U V A' hUG hA'l hV hPl hA'b
  -- the polydisc
  have hLα : 0 < ((univSeq S₀ n hn₀).L : ℝ) * α₁ := by positivity
  set ρ : ℝ := 2 * ((K + 1) * (((univSeq S₀ n hn₀).L : ℝ) * α₁)) with hρdef
  have hρ : 0 < ρ := by positivity
  have hBρ : ‖supportDeviation hG SY (Q₀.toUniv n hn₀).P (Q₀.toUniv n hn₀).m₁_le Y U V‖ < ρ := by
    have h1 : K * (((univSeq S₀ n hn₀).L : ℝ) * α₁) < 2 * ((K + 1) * (((univSeq S₀ n hn₀).L : ℝ) * α₁)) := by nlinarith only [hK, hLα]
    exact lt_of_le_of_lt hBn h1
  have hr : 0 < min ((Q₀.toUniv n hn₀).P.C_d * d.ε₁) ρ := lt_min (lt_of_le_of_lt (norm_nonneg _) d.small) hρ
  have hρw : ρ ≤ dw.ε₁ := by
    rw [hdwε]
    have h0 : 0 ≤ 2 * (((univSeq S₀ n hn₀).L : ℝ) ^ 2 * α₀) := by positivity
    have h1 : 0 ≤ (K + 1) * (((univSeq S₀ n hn₀).L : ℝ) * α₁) := by positivity
    linarith only [h0, h1]
  -- the base
  have hUbG : LatticeKappa.IsGField G (supportedConfigValue TY Yf d.U₀) :=
    supportedConfigValue_isGField TY G Yf d.U₀ d.minimal.2.1.1
  -- the bound of the forms
  have hα₁' : α₁ ≤ cF / (2 * Lr ^ 2 * Cm * (K + 1)) :=
    (le_mul_of_one_le_left hα₁.le hL1').trans (hα₁c.trans (min_le_right _ _))
  have hc₁F : ((univSeq S₀ n hn₀).L : ℝ) * (Cm * ρ) ≤ cF := by
    have key : ((univSeq S₀ n hn₀).L : ℝ) * (Cm * (2 * ((K + 1) * (((univSeq S₀ n hn₀).L : ℝ) * α₁)))) = α₁ * (2 * Lr ^ 2 * Cm * (K + 1)) := by
      rw [hSLr]; ring
    rw [hρdef, key]
    exact (le_div_iff₀ (by positivity)).1 hα₁'
  refine hFam S₀ Q₀ hSL hSame hϱ hM l hl1 hl Qc hQc (supportedConfigValue TY Yf d.U₀) hUbG c₀ (Cm * ρ) hc₀
    (mul_pos hCm0 hρ) hc₀F hc₁F hPlU TY (min ((Q₀.toUniv n hn₀).P.C_d * d.ε₁) ρ) hr (fun z => d.formB z) ?_ ?_ ?_
    (supportDeviation hG SY (Q₀.toUniv n hn₀).P (Q₀.toUniv n hn₀).m₁_le Y U V) (lt_min d.small hBρ) hBl μ x hx
  · -- holomorphy
    intro z hz hzl
    obtain ⟨-, -, hAll⟩ := d.move
    exact (hAll z (lt_of_lt_of_le hz (min_le_left _ _)) hzl).1
  · -- values and bounds on `□₀`
    intro z hz hzl ν y hy
    have hb := chart_fieldB_bounds d z (lt_of_lt_of_le hz (min_le_left _ _)) hzl
    refine ⟨hb.1 ν y, ?_⟩
    have hloc := (cube_localised (univSeq S₀ n hn₀) n (Q₀.toUniv n hn₀) hn hmc hM Y hl1 hln h8 h5 _ hy.1).2
    have hsp : sp (univSeq S₀ n hn₀).L (univSeq S₀ n hn₀).k l ≤ vectorBlockSpacing TY y := WalkFamilies.sp_le_vectorBlockSpacing TY hloc
    have h1 := (hb.2 y ν ν).1
    have h2 : (Q₀.toUniv n hn₀).P.Cmm * ‖z‖ ≤ Cm * ρ := by
      rw [e_Cmm]
      exact mul_le_mul (by rw [hCm]; linarith only) (hz.le.trans (min_le_right _ _)) (norm_nonneg _) hCm0.le
    exact ((mul_le_mul_of_nonneg_right hsp (norm_nonneg _)).trans h1).trans h2
  · -- the real points
    intro z hz hzr
    have hzd : ‖z‖ < (Q₀.toUniv n hn₀).P.C_d * d.ε₁ := lt_of_lt_of_le hz (min_le_left _ _)
    have hzw : ‖z‖ ≤ dw.ε₁ := (hz.le.trans (min_le_right _ _)).trans hρw
    obtain ⟨α, hα, hαc, hO⟩ := hMO z hzw hzr
    obtain ⟨hAlie, hmin, horb⟩ := hRC (univSeq S₀ n hn₀) n (Q₀.toUniv n hn₀) hSL hSame hϱ hn hS2 h27 hmc hM Y hY Y (layerSupport_self _ Y) U V d l hl1 hln hl Qc hQc h8 h5 z hzd
      hzr α hα (hαc.trans (min_le_left _ _)) hO
    refine ⟨fun ν y _ => hAlie ν y, (Q₀.toUniv n hn₀).P.B₃ * (2 * (((univSeq S₀ n hn₀).L : ℝ) ^ 2 * α)),
      mul_nonneg (by rw [e_B₃]; exact hB₃0.le) (by positivity), ?_,
      (minimal_orbit_transport (minimalSeq_univ S₀ n hn₀ Q₀.P.m₁ Q₀.mc Q0 l hl Q₀.mc_le) HEq.rfl HEq.rfl HEq.rfl _ _
        ⟨hmin, horb⟩).1,
      (minimal_orbit_transport (minimalSeq_univ S₀ n hn₀ Q₀.P.m₁ Q₀.mc Q0 l hl Q₀.mc_le) HEq.rfl HEq.rfl HEq.rfl _ _
        ⟨hmin, horb⟩).2⟩
    have hαc' : ((univSeq S₀ n hn₀).L : ℝ) ^ 2 * α ≤ cF / (2 * P₀.B₃ * Lr ^ 2) := hαc.trans (min_le_right _ _)
    have key : ((univSeq S₀ n hn₀).L : ℝ) ^ 2 * ((Q₀.toUniv n hn₀).P.B₃ * (2 * (((univSeq S₀ n hn₀).L : ℝ) ^ 2 * α))) =
        (((univSeq S₀ n hn₀).L : ℝ) ^ 2 * α) * (2 * P₀.B₃ * Lr ^ 2) := by
      rw [e_B₃, hSLr]; ring
    exact (le_of_eq key).trans ((le_div_iff₀ (by positivity)).1 hαc')

end RetainedSmallField
end CoreLean

end
