module

public import CoreLean.LP4o
public import CoreLean.LP4r
public import CoreLean.LP4Gb
public import CoreLean.LP4y

@[expose] public section

/-! # `lem:layer-pair`(iv), LP4z: the transports of `𝖲_□` at `e^{ia₀H}U_b`

For a gauge field `U_b` whose plaquettes in `□₀` are bounded by `c₀(a₀/a_l)²` and a form `H` with values in `𝔤^c` and
`a_l‖H‖ ≤ c₁` on the bonds of `□₀`, `L²c₀, Lc₁` small, the transports `W(y, x)` of the minimal sequence of `□₀` at
`Z = e^{ia₀H}U_b` satisfy `‖Ad_{W(y,x)}^{±1}Z'‖ ≤ 2‖Z'‖` and lie in `G^c`: they are those of `T_□` at `Z|_□`
(`derived_blockChainTransport_eq`, `derived_blockChainTransport_local`), to which `supported_W_bound` and
`supported_W_Gc` apply with the bounds of `cube_layer_bounds`.
* `cube_W_facts`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The transports of `𝖲_□` at `e^{ia₀H}U_b`** (see the module documentation). -/
theorem cube_W_facts (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (l : ℕ), 1 ≤ l → ∀ (hl : l ≤ S.k) (Qc : Set (Tor (ellT S.L S.mT))), IsScaleCube S (l - 1) Qc →
    let Q0 := tildeIter S (gridSide S (S.L ^ S.mM) (l - 1)) 5 Qc
    let DQ := derivedSeq S hG Q.P Q.mc l hl Q.mc_le Q0
    ∀ (Ub : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G Ub → ∀ (c₀ c₁ : ℝ), 0 ≤ c₀ → 0 < c₁ →
      (S.L : ℝ) ^ 2 * c₀ ≤ c → (S.L : ℝ) * c₁ ≤ c →
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S Q0) μ ν x →
        hs ((plaq Ub μ ν x : Mat) - 1) ≤ c₀ * (a0 S / sp S.L S.k l) ^ 2) →
    ∀ H : Form1 N (SequenceAverages.N0 S), (∀ μ x, x ∈ bondsOf (fineSet S Q0) μ →
      H μ x ∈ G.lieC ∧ sp S.L S.k l * ‖H μ x‖ ≤ c₁) →
    (∀ x (Z : Mat), ‖Ad (blockChainTransport DQ (AverageHolo.moveC Ub (aC S • H)) x) Z‖ ≤ 2 * ‖Z‖ ∧
      ‖Ad (blockChainTransport DQ (AverageHolo.moveC Ub (aC S • H)) x)⁻¹ Z‖ ≤ 2 * ‖Z‖) ∧
    ∀ x, blockChainTransport DQ (AverageHolo.moveC Ub (aC S • H)) x ∈ G.complexified := by
  have hh : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨cB, hcB, hWB⟩ := supported_W_bound G hG hGc (hS R₀) hh
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨cC, hcC, hWC⟩ := supported_W_Gc G hG hGc hComplex (hS R₀) hh
  refine ⟨min cB cC, lt_min hcB hcC, ?_⟩
  intro S Q hSL hSame hϱ hM l hl1 hl Qc hQc Q0 DQ Ub hUbG c₀ c₁ hc₀ hc₁ hc₀c hc₁c hPlU H hH
  obtain ⟨hcol, hRM, hTh, -, -, hmT, -, -, -, -, -, hempty, -⟩ :=
    cube_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hl1 hl hQc
  set TQ := derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Q0
  set Xf := SeqDom.ef TQ ⁻¹' Q0
  set Ub' : SupportedConfig TQ Xf N := restrictSupport TQ Xf Ub
  set A : supportBondSet TQ Xf → Mat := fun b => H b.val.1 b.val.2
  set Z := AverageHolo.moveC Ub (aC S • H)
  have hVZ : supportMove Ub' A = restrictSupport TQ Xf Z := by
    funext b
    show expU ((Complex.I * aC TQ) • H b.val.1 b.val.2) * Ub b.val.1 b.val.2 =
      expU (Complex.I • (aC S • H b.val.1 b.val.2)) * Ub b.val.1 b.val.2
    rw [smul_smul]
    rfl
  obtain ⟨hPl, hAl⟩ := cube_layer_bounds S Q hl Q0 hempty Ub (c₁ := c₁) hc₀ hPlU
  have hAT := hAl A (fun b => (hH b.val.1 b.val.2 b.property).2)
  have hUbG' : ∀ b, Ub' b ∈ G.carrier := fun b => hUbG b.val.1 b.val.2
  have hAl' : ∀ b, A b ∈ G.lieC := fun b => (hH b.val.1 b.val.2 b.property).1
  have hT : ∀ y, blockChainTransport TQ (supportedConfigValue TQ Xf (supportMove Ub' A)) y =
      blockChainTransport DQ Z y := fun y => by
    rw [hVZ]
    exact (derived_blockChainTransport_eq S Q.P Q.mc l hl Q.mc_le Q.m₁_le Q0 _ y).trans
      (derived_blockChainTransport_local S Q.P Q.mc l hl Q.mc_le Q0 _ Z
        (fun ν z h1 h2 => support_config_value_on TQ _ Z ν z ⟨h1, h2⟩) y)
  refine ⟨fun x Z' => ?_, fun x => ?_⟩
  · have h := hWB TQ hTh hmT Xf hcol hRM Ub' hUbG' A hAl' c₀ c₁ hc₀ hc₁ (hc₀c.trans (min_le_left _ _))
      (hc₁c.trans (min_le_left _ _)) hPl hAT x Z'
    rw [hT x] at h
    exact h
  · have h := hWC TQ hTh hmT Xf hcol hRM Ub' hUbG' A hAl' c₀ c₁ hc₀ hc₁ (hc₀c.trans (min_le_right _ _))
      (hc₁c.trans (min_le_right _ _)) hPl hAT x
    rw [hT x] at h
    exact h

end RetainedSmallField
end CoreLean

end
