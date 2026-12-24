/-
`thm:small-field`(viii) with the interchange of (vi): `‖hG∇K‖₂`, `‖h∇G∇K‖₂`, `‖h∇^*G∇K‖₂` for the operator `G` on
the torus (`Gs_fw_torus`), from `Gs_fw_of` and `vecHyp_torus`.
-/
module

public import CoreLean.SFL2Tilde

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  PartitionUnity RegularAverages AxialStraightLattice BoxGeometry ConcretePairing SFLocal SequenceOperators
  CompressedInverse LocalLaplacian

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option hygiene false in
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
set_option hygiene false in
local notation "jj" => (S.toDomSeq).sc
/-- **`thm:small-field`(viii), the interchanged source `G∇K = G(Σ_νD_νK_ν)` on the torus**: with the hypotheses of
`Gs_bounds_torus`, for `K = (K_ν)` supported in `Δ(y')` and `h` supported in `Δ(y)`, the `L²`-norms of `hG∇K`,
`h∇G∇K`, and `h∇^*G∇K`, the differences at the spacing `1`. -/
theorem Gs_fw_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
    ∃ c Ko C Ko' C' : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
      ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM2' : 2 * (S.L : ℝ) ≤ RMS) (hRM18 : 18 * (S.L : ℝ) ≤ RMS) (hRM11 : 11 * (S.L : ℝ) ≤ RMS)
        (hR1' : 1 ≤ S.R * S.L ^ S.mM)
        (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
        (hGG : G.carrier ≤ G.complexified)
        {X : Fin 4 → Site NF → Mat} {α₁ η δ0 δ₁ : ℝ}
        (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η Set.univ δ0)
        (hsmallTb : CTd S N δ0 α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ0) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
        (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c) (hKαc : Ko * (α₁ * S.L) ≤ c)
        (hKαc' : Ko' * (α₁ * S.L) ≤ c) (hε' : Real.exp (4 * (S.L : ℝ) ^ 3 * C' * (Ko' * (α₁ * S.L))) - 1 ≤ 1)
        (hα512 : α₁ ≤ 1 / 512) (hω : 480 * (S.L : ℝ) ^ 4 * α₁ ≤ 1) (hαZ : 324 * CZ N * (S.L : ℝ) ^ 6 * α₁ ≤ 1)
        (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ0) ≤ RMS) (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ0) ≤ RMS)
        (hsmallT : CTd S N δ0 α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ0) ≤ gammaB N / 4)
        (hsmallT0 : CTd S N δ0 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ0) ≤ gammaB N / 4)
        (hRMθs : 32 * Real.log S.L / (thetaB S N δ0 / 2) ≤ RMS)
        (hRMθc : (S.toContSeq).r1 (1 / 2) (7 / 16 * thetaB S N δ0) ≤ RMS)
        (hRMc : (S.toContSeq).r1 (1 / 2) (3 / 4 * δ0) ≤ RMS)
        (hRMa : (S.toContSeq).r1 (1 / 2) (1 / 8 * δ0) ≤ RMS)
        (hRMq : (S.toContSeq).r1 (1 / 2) (thetaB S N δ0) ≤ RMS)
        (hRMq2 : (S.toContSeq).r1 (1 / 2) (thetaB S N δ0 / 2) ≤ RMS)
        (hRMs8 : 32 * Real.log S.L / (thetaB S N δ0 / 4 / 2) ≤ RMS)
        (hRMc8 : (S.toContSeq).r1 (1 / 2) (7 / 16 * (thetaB S N δ0 / 4)) ≤ RMS)
        (hRMd2 : (S.toContSeq).r1 (1 / 2) (7 / 16 * (thetaB S N δ0 / 4) / 2) ≤ RMS)
        (hRMds : 32 * Real.log S.L / (2 * (7 / 16 * (thetaB S N δ0 / 4))) ≤ RMS)
        (hRMp2 : (S.toContSeq).r1 (1 / 2) (7 / 16 * thetaB S N δ0 / 2) ≤ RMS)
        (hRMps : 32 * Real.log S.L / (2 * (7 / 16 * thetaB S N δ0)) ≤ RMS)
        (hRMsum : (S.toContSeq).r1 (1 / 2) (7 / 32 * thetaB S N δ0) ≤ RMS)
        (hRMsum2 : (S.toContSeq).r1 (1 / 2) (7 / 32 * thetaB S N δ0 / 2) ≤ RMS)
        (hRMss : 32 * Real.log S.L / (2 * (7 / 32 * thetaB S N δ0)) ≤ RMS)
        (hR1 : 1 ≤ S.R) (hRM2 : 2 * (S.L : ℝ) ≤ RMS) (hRMn : 2 * S.L ≤ S.R * S.L ^ S.mM)
        (hcutS : 8 * Real.exp (-(2 * (kap0 S N δ0 * (((S.L ^ S.mM : ℕ) : ℝ) / S.L)))) *
          Kbar S.L (kap0 S N δ0) (CIone S N δ0 (kap0 S N δ0)) Cbump ≤ 1 / 16)
        {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1) (hΘ : ThetaIMS S N δ0 (Cloc S.L) ε ≤ 1 / 2)
        (hδ₁0 : 0 < δ₁) (hδ₁L : δ₁ ≤ 1 / (128 * S.L)) (hδ₁θ : δ₁ ≤ 1 / 4 * (7 / 32 * thetaB S N δ0))
        (hRMs₁ : 32 * Real.log S.L / δ₁ ≤ RMS) (hRM1₁ : (S.toContSeq).r1 (1 / 2) δ₁ ≤ RMS)
        (hRMF : Real.log S.L / RMS ≤ 7 / 64 * thetaB S N δ0)
        (hc : 0 < cDec S N δ0 α₁ η C Ko δ₁)
        (hc0 : 0 < (2 ^ 13 * Cloc S.L)⁻¹ - Econj S N δ0 α₁ η 0 (epsQ S N C Ko α₁ δ₁))
        (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0),
      ∀ {y y' : Site NF}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq →
        ∀ {K : Fin 4 → Fin 4 → Site NF → Mat}, (∀ ν k x, x ∉ Blk S.toDomSeq (jj y') y' → K ν k x = 0) →
        ∀ {h : Site NF → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) → (∀ x, |h x| ≤ Hh) →
        (√(∑ x, h x ^ 2 * nsq fun k => Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k x) ≤
          SequenceAverages.a0 S ^ 2 * (8 * ((S.L : ℝ) ^ jj y * Real.exp (2 * δ₁) * (Real.exp (δ₁ * (S.L + 2)) * Real.exp (-(δ₁ * S.dF y y'))) * Hh * (4 * CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁) * √(∑ x, ∑ ν : Fin 4, nsq fun k => K ν k x))))) ∧
        (√(∑ x, h x ^ 2 * ∑ μ : Fin 4, nsq fun k => Dfw 1 (cfgX X) μ (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k) x) ≤
          SequenceAverages.a0 S ^ 2 * (8 * (3 * S.L * (Real.exp (2 * δ₁) * (Real.exp (δ₁ * (S.L + 2)) * Real.exp (-(δ₁ * S.dF y y'))) * Hh) * (4 * CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁) * √(∑ x, ∑ ν : Fin 4, nsq fun k => K ν k x))))) ∧
        (√(∑ x, h x ^ 2 * ∑ μ : Fin 4, nsq fun k => Dbw 1 (cfgX X) μ (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k) x) ≤
          SequenceAverages.a0 S ^ 2 * (8 * (12 * S.L * (Real.exp (2 * δ₁) * (Real.exp (δ₁ * (S.L + 2)) * Real.exp (-(δ₁ * S.dF y y'))) * Hh) * (4 * CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁) * √(∑ x, ∑ ν : Fin 4, nsq fun k => K ν k x))))) := by
  obtain ⟨c1, hc1, hB⟩ := ops_bridge_torus h₀ hh₀ G hGc hG
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hV⟩ := vecHyp_torus h₀ hh₀ G hGc hG hN
  refine ⟨min c1 c, Ko, C, Ko', C', lt_min hc1 hc', hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ H hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  obtain ⟨V, hU⟩ := hV S rfl hRM2' hRM18 hRM11 hR1' hn hGG H hsmallTb hXc (lt_of_lt_of_le hαc (min_le_right _ _)) (hKαc.trans (min_le_right _ _))
    (hKαc'.trans (min_le_right _ _)) hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0
  obtain ⟨-, -, hGs⟩ := hB S rfl hRM2' hn hGG H hRMb hRMs4 hsmallTb hXc (lt_of_lt_of_le hαc (min_le_left _ _)) ha
  exact fun {_ _} hy hy' {_} hKs {_ _} hHh hhs hhb => Gs_fw_of S V hU ha hGs hy hy' hKs hHh hhs hhb

end SFBounds
end CoreLean

end
