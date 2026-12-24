/-
`thm:small-field`(viii) in the pointwise form at the concrete operator `G` on the torus (`𝐔 = e^{iX}`, `𝖺 = 1`):
the hypotheses `VecHyp` of `prop:sf-vector` at the transports `W_𝐔` and the concrete constraint operator
(`vecHyp_torus`, from `decay_U_comp` with `constraintOp_hQ` and from `hQloc_concrete`), and the bounds of the values
and of the gradient of `G` (`Gs_values_torus`, `Gs_gradient_torus`).

The rate is `δ₁`, the constant of the decay `c = (2^{13}C_loc)^{-1} - E(δ₁, ε_Q(δ₁))`, and `C_𝒩 = 864√8NL⁸`.
-/
module

public import CoreLean.SFVectorN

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

/-- The constant `ε_Q(δ)` of `constraintOp_hQ`. -/
def epsQ (S : SeqDom) (N : ℕ) (C Ko α₁ δ : ℝ) : ℝ :=
  96 * (S.L : ℝ) ^ 3 * δ + 576 * (S.L : ℝ) ^ 2 * N *
    ((Real.exp (4 * (S.L : ℝ) ^ 3 * C * (Ko * (α₁ * S.L))) - 1) *
      (4 + (Real.exp (4 * (S.L : ℝ) ^ 3 * C * (Ko * (α₁ * S.L))) - 1)))

/-- The constant `c = (2^{13}C_loc)^{-1} - E(δ, ε_Q)` of `eq:sf-vector-decay`. -/
def cDec (S : SeqDom) (N : ℕ) (δ0 α₁ η C Ko δ : ℝ) : ℝ :=
  (2 ^ 13 * Cloc S.L)⁻¹ - Econj S N δ0 α₁ η δ (epsQ S N C Ko α₁ δ)

/-- **The hypotheses of `prop:sf-vector` at the concrete operator on the torus.** -/
theorem vecHyp_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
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
        (hc0 : 0 < (2 ^ 13 * Cloc S.L)⁻¹ - Econj S N δ0 α₁ η 0 (epsQ S N C Ko α₁ δ₁)),
      VecHyp S hG X (Wf S (cfgX X)) (QOpc S X) α₁ η δ0 δ₁ (cDec S N δ0 α₁ η C Ko δ₁)
        (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) ∧
      IsUnit (ckern (piF1 hG Set.univ) (TU S hG X (Wf S (cfgX X)) (QOpc S X))) := by
  obtain ⟨c2, Ko, C, hc2, hKo, hC, hQ⟩ := constraintOp_hQ h₀ hh₀ G hGc hN
  obtain ⟨c3, Ko', C', hc3, hKo', hC', hQl⟩ := hQloc_concrete h₀ hh₀ G hGc hN
  refine ⟨min c2 c3, Ko, C, Ko', C', lt_min hc2 hc3, hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ H hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4
    hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1
    hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0
  unfold cDec at hc ⊢
  unfold epsQ at hc hc0 ⊢
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hδL : 16 * S.L * δ₁ ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 128 * S.L)).1 hδ₁L
    have e : 16 * S.L * δ₁ = (δ₁ * (128 * S.L)) / 8 := by ring
    rw [e]; linarith
  have hU : IsUnit (ckern (piF1 hG Set.univ) (TU S hG X (Wf S (cfgX X)) (QOpc S X))) := by
    obtain ⟨hQ1, hQ2⟩ := hQ S rfl hRM18 hR1' hn H.hX H.hα0 (hαc.le.trans (min_le_left _ _))
      (hKαc.trans (min_le_left _ _)) hδ₁0.le hδL (fun _ => 0) (fun x x' => by simp only [sub_self, abs_zero]; exact mul_nonneg hδ₁0.le (S.dF_nonneg _ _))
      (aa := ((1 : ℝ) : ℂ)) (by simp)
    exact (H.decay_U_comp hG hα512 hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8
      hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0.le hδ₁θ hδL (fun _ => 0)
      (fun x x' => by simp only [sub_self, abs_zero]; exact mul_nonneg hδ₁0.le (S.dF_nonneg _ _)) (QOpc S X) hQ1 hQ2 hc hc0 (piF1 hG Set.univ) (fun A => piF1_idem hG _ A)
      (piF1_expA S hG) (piF1_pair1V S hG) 0 0).1
  refine ⟨⟨H, cfgX_mem_Gc S hXc, hα512, hω, hαZ, hδ₁0, hδ₁L, hδ₁θ, hRMs₁, hRM1₁, hRMF, hRMb, hRMs4, hsmallT,
    hRMθs, hRMθc, hc, by positivity, ?_, ?_⟩, ?_⟩
  · intro ph hph J K v hv hT
    obtain ⟨hQ1, hQ2⟩ := hQ S rfl hRM18 hR1' hn H.hX H.hα0 (hαc.le.trans (min_le_left _ _))
      (hKαc.trans (min_le_left _ _)) hδ₁0.le hδL ph hph (aa := ((1 : ℝ) : ℂ)) (by simp)
    have hdec := H.decay_U_comp hG hα512 hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8
      hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0.le hδ₁θ hδL ph hph
      (QOpc S X) hQ1 hQ2 hc hc0 (piF1 hG Set.univ) (fun A => piF1_idem hG _ A) (piF1_expA S hG) (piF1_pair1V S hG) J K
    exact hdec.2 v hv hT
  · intro u x _ z hz
    exact hQl S rfl hRM2 hRM11 H.hRM8 hRMn hn H.hX H.hα0 (hαc.le.trans (min_le_right _ _))
      (hKαc'.trans (min_le_right _ _)) hε' hG (aa := ((1 : ℝ) : ℂ)) (by simp) u x z hz
  · exact hU

lemma sqrt_nsq_smul (c : ℂ) (w : Fin 4 → Mat) : √(nsq fun k => c • w k) = ‖c‖ * √(nsq w) := by
  unfold nsq
  simp only [hs2_smul, ← Finset.mul_sum]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

/-- **The values of `G` at the concrete operator** from `VecHyp`, the invertibility, and the bridge
`G = a₀²cinv π₁T(𝐔)`: `|G(J + D^*_𝐔K)(z)| ≤ a₀²C_ve^{-(7/8)δ₁d(y, y')}(a_j²F + a_jΓ)` (differences at the spacing
`1`, the spacings `a_j` in the units of the fine lattice). -/
theorem Gs_values_of [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Fin 4 → Site NF → Mat}
    {α₁ η δ0 δ₁ c CN : ℝ} (V : VecHyp S hG X (Wf S (cfgX X)) (QOpc S X) α₁ η δ0 δ₁ c CN)
    (hU : IsUnit (ckern (piF1 hG Set.univ) (TU S hG X (Wf S (cfgX X)) (QOpc S X))))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (piF1 hG Set.univ) (TU S hG X (Wf S (cfgX X)) (QOpc S X)))
    {y y' z : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    (hz : z ∈ Blk S.toDomSeq (jj y) y) {J : Fin 4 → Site NF → Mat}
    {K : Fin 4 → Fin 4 → Site NF → Mat} {F Γ : ℝ} (hF : 0 ≤ F) (hΓ : 0 ≤ Γ)
    (hJs : ∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → J k x = 0)
    (hKs : ∀ μ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → K μ k x = 0)
    (hJb : ∀ x, nsq (fun k => J k x) ≤ F ^ 2) (hKb : ∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) :
    √(nsq fun k => Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
        (J + DsU S X K) k z) ≤
      SequenceAverages.a0 S ^ 2 * (Cv S δ₁ (CsV S N δ0 α₁ c) CN * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
        ((S.L : ℝ) ^ (2 * jj y) * F + (S.L : ℝ) ^ jj y * Γ)) := by
  have ha0 := SequenceAverages.a0_pos S
  have key := Gs_decay S hG X _ ha hGs J K
    (fun v => √(nsq fun k => v k z) ≤ Cv S δ₁ (CsV S N δ0 α₁ c) CN * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
      ((S.L : ℝ) ^ (2 * jj y) * F + (S.L : ℝ) ^ jj y * Γ))
    ⟨hU, fun v hv hT => V.values hy hy' hz hF hΓ hJs hKs hJb hKb hv hT⟩
  simp only [Pi.smul_apply] at key
  rw [sqrt_nsq_smul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha0.le] at key
  rw [inv_mul_le_iff₀ (by positivity)] at key
  exact key

/-- **The gradient of `G` at the concrete operator**: for `K = 0`,
`|D_{𝐔,ν}GJ(z)| ≤ a₀C_ge^{-(7/8)δ₁d(y, y')}a_jF` with the forward difference at the spacing `a₀`. -/
theorem Gs_gradient_of [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Fin 4 → Site NF → Mat}
    {α₁ η δ0 δ₁ c CN : ℝ} (V : VecHyp S hG X (Wf S (cfgX X)) (QOpc S X) α₁ η δ0 δ₁ c CN)
    (hU : IsUnit (ckern (piF1 hG Set.univ) (TU S hG X (Wf S (cfgX X)) (QOpc S X))))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (piF1 hG Set.univ) (TU S hG X (Wf S (cfgX X)) (QOpc S X)))
    {y y' z : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    (hz : z ∈ Blk S.toDomSeq (jj y) y) {J : Fin 4 → Site NF → Mat} {F : ℝ} (hF : 0 ≤ F)
    (hJs : ∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → J k x = 0)
    (hJb : ∀ x, nsq (fun k => J k x) ≤ F ^ 2) (ν : Fin 4) :
    √(nsq fun k => Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
        (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
          (J + DsU S X 0) k) z) ≤
      SequenceAverages.a0 S * (Cg S δ₁ (CsV S N δ0 α₁ c) CN α₁ * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
        ((S.L : ℝ) ^ jj y * F + 0)) := by
  have ha0 := SequenceAverages.a0_pos S
  have key := Gs_decay S hG X _ ha hGs J 0
    (fun v => √(nsq fun k => Dfw 1 (cfgX X) ν (v k) z) ≤ Cg S δ₁ (CsV S N δ0 α₁ c) CN α₁ *
      Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * ((S.L : ℝ) ^ jj y * F + 0))
    ⟨hU, fun v hv hT => V.gradient hy hy' hz hF hJs hJb hv hT ν⟩
  have hD : ∀ (a : ℂ) (f : Site NF → Mat), Dfw 1 (cfgX X) ν (a • f) z = a • Dfw 1 (cfgX X) ν f z := fun a f => by
    simp only [Dfw, Pi.smul_apply, Ad_smul, inv_one, one_smul, smul_sub]
  simp only [Pi.smul_apply] at key
  simp only [hD] at key
  rw [sqrt_nsq_smul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha0.le,
    inv_mul_le_iff₀ (by positivity)] at key
  have e : ∀ k, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
      (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
        (J + DsU S X 0) k) z = (((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • Dfw 1 (cfgX X) ν
      (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
        (J + DsU S X 0) k) z := fun k => by rw [Dfw_scale]; rfl
  simp only [e]
  rw [sqrt_nsq_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha0.le]
  calc (SequenceAverages.a0 S)⁻¹ * √(nsq fun k => Dfw 1 (cfgX X) ν
        (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
          (J + DsU S X 0) k) z)
      ≤ (SequenceAverages.a0 S)⁻¹ * (SequenceAverages.a0 S ^ 2 * (Cg S δ₁ (CsV S N δ0 α₁ c) CN α₁ *
          Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * ((S.L : ℝ) ^ jj y * F + 0))) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by field_simp

/-- **`thm:small-field`(viii) in the pointwise form, on the torus**: at `𝐔 = e^{iX}`, `𝖺 = 1`, under `ScalarHyp` at
`W_𝐔`, the hypotheses of `decay_U` and the smallness of `α₁` and of the rate `δ₁`, the operator `G` of the concrete
layer satisfies, for `J`, `K` supported in `Δ̃(y')` with `|J| ≤ F`, `|K_μ| ≤ Γ` and `z ∈ Δ(y)`,
`|G(J + D^*_𝐔K)(z)| ≤ a₀²C_ve^{-(7/8)δ₁d(y, y')}(a_j²F + a_jΓ)` and `|D_{𝐔,ν}GJ(z)| ≤ a₀C_ge^{-(7/8)δ₁d(y, y')}a_jF`
(spacings in the units of the fine lattice; `C_v`, `C_g` of `prop:sf-bounds` with `C_* = CsV`, `C_𝒩 = 864√8NL⁸`). -/
theorem Gs_bounds_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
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
      (∀ {y y' z : Site NF}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq (jj y) y →
        ∀ {J : Fin 4 → Site NF → Mat} {K : Fin 4 → Fin 4 → Site NF → Mat} {F Γ : ℝ}, 0 ≤ F → 0 ≤ Γ →
        (∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → J k x = 0) →
        (∀ μ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → K μ k x = 0) →
        (∀ x, nsq (fun k => J k x) ≤ F ^ 2) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) →
        √(nsq fun k => Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
            (J + DsU S X K) k z) ≤
          SequenceAverages.a0 S ^ 2 * (Cv S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁))
            (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
            ((S.L : ℝ) ^ (2 * jj y) * F + (S.L : ℝ) ^ jj y * Γ))) ∧
      (∀ {y y' z : Site NF}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq (jj y) y →
        ∀ {J : Fin 4 → Site NF → Mat} {F : ℝ}, 0 ≤ F →
        (∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → J k x = 0) →
        (∀ x, nsq (fun k => J k x) ≤ F ^ 2) → ∀ ν : Fin 4,
        √(nsq fun k => Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
            (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
              (J + DsU S X 0) k) z) ≤
          SequenceAverages.a0 S * (Cg S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁))
            (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
            ((S.L : ℝ) ^ jj y * F + 0))) := by
  obtain ⟨c1, hc1, hB⟩ := ops_bridge_torus h₀ hh₀ G hGc hG
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hV⟩ := vecHyp_torus h₀ hh₀ G hGc hG hN
  refine ⟨min c1 c, Ko, C, Ko', C', lt_min hc1 hc', hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ H hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  obtain ⟨V, hU⟩ := hV S rfl hRM2' hRM18 hRM11 hR1' hn hGG H hsmallTb hXc (lt_of_lt_of_le hαc (min_le_right _ _)) (hKαc.trans (min_le_right _ _))
    (hKαc'.trans (min_le_right _ _)) hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0
  obtain ⟨-, -, hGs⟩ := hB S rfl hRM2' hn hGG H hRMb hRMs4 hsmallTb hXc (lt_of_lt_of_le hαc (min_le_left _ _)) ha
  exact ⟨fun {_ _ _} hy hy' hz {_ _ _ _} hF hΓ hJs hKs hJb hKb => Gs_values_of S V hU ha hGs hy hy' hz hF hΓ hJs hKs hJb hKb,
    fun {_ _ _} hy hy' hz {_ _} hF hJs hJb ν => Gs_gradient_of S V hU ha hGs hy hy' hz hF hJs hJb ν⟩

end SFBounds
end CoreLean

end
