/-
`thm:small-field`(viii) with (v): the source-side difference `∇` in the place of `∇^*` in `eq:propagator-second` and
`eq:propagator-second-holder` for `G`, componentwise, on the torus (FINDINGS F504): the source
`(Σ_νD_{𝐔,ν}K_{ν,k})_k` is `D^*_𝐔K'` with `K'_{ν,k} = shf_ν K_{ν,k}`, split by the partition into the pieces
`ζ_wK'` (`srcG_fw_decomp`), each bounded by `Gs_second_torus`, the third conclusion of `Gs_holder_torus`,
`Gs_holder_second_bw_torus`, and summed over the at most `N_W` points of `W(y')`.
-/
import CoreLean.SFSecondFw

open Finset Matrix
open scoped Matrix.Norms.L2Operator Classical

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SFLocal LocalLaplacian InteriorSchauder
  SmallFieldDecay SmallFieldCoercivity SequenceOperators CompressedInverse PartitionUnity RegularAverages
  AxialStraightLattice BoxGeometry ConcretePairing

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option hygiene false in
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
set_option hygiene false in
local notation "jj" => (S.toDomSeq).sc
set_option quotPrecheck false in
set_option hygiene false in
local notation "ζp" => (S.toDomSeq).zeta

omit S in
/-- `|Σ_iv_i| ≤ Σ_i|v_i|` for families, over a finite set. -/
lemma sqrt_nsq_fsum_le {m : ℕ} [NeZero N] {ι : Type*} (s : Finset ι) (w : ι → Fin m → Mat) :
    √(nsq fun k => ∑ i ∈ s, w i k) ≤ ∑ i ∈ s, √(nsq (w i)) := by
  induction s using Finset.induction_on with
  | empty => simp [nsq, hs2, ntr]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (sqrt_nsq_add_le _ _).trans (add_le_add le_rfl ih)

omit S in
lemma hs_le_of_nsq {m : ℕ} {v : Fin m → Mat} {Γ : ℝ} (hΓ : 0 ≤ Γ) (h : nsq v ≤ Γ ^ 2) (k : Fin m) :
    hs (v k) ≤ Γ := by
  have h1 : hs2 (v k) ≤ nsq v := Finset.single_le_sum (f := fun i => hs2 (v i)) (fun i _ => hs2_nonneg _) (mem_univ k)
  have h2 : hs (v k) ^ 2 ≤ Γ ^ 2 := by rw [hs_sq]; exact h1.trans h
  nlinarith [hs_nonneg (v k)]

/-- The pieces `ζ_wK'` of the source of `G`. -/
def pcG (X : Fin 4 → Site NF → Mat) (K : Fin 4 → Fin 4 → Site NF → Mat) (w : Site NF) :
    Fin 4 → Fin 4 → Site NF → Mat :=
  fun ν k x => ((ζp w x : ℝ) : ℂ) • shf S X ν (K ν k) x

/-- **The decomposition of the source of `G`**: `(Σ_νD_{𝐔,ν}K_{ν,k})_k = Σ_{w ∈ W(y')}D^*_𝐔(ζ_wK')`. -/
lemma srcG_fw_decomp (hRM8 : 8 * (S.L : ℝ) ^ 2 ≤ RMS) (X : Fin 4 → Site NF → Mat) {y' : Site NF}
    {K : Fin 4 → Fin 4 → Site NF → Mat} (hKs : ∀ μ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → K μ k x = 0) :
    (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) =
      ∑ w ∈ Wset S y', ((0 : Fin 4 → Site NF → Mat) + DsU S X (pcG S X K w)) := by
  funext μ z
  rw [Finset.sum_apply, Finset.sum_apply]
  simp only [Pi.add_apply, Pi.zero_apply, zero_add, DsU, pcG]
  have e1 : ∀ ν, shf S X ν (K ν μ) = ∑ w ∈ Wset S y', fun x => ((ζp w x : ℝ) : ℂ) • shf S X ν (K ν μ) x :=
    fun ν => by funext x; rw [Finset.sum_apply]; exact shf_decomp S hRM8 X ν (hKs ν μ) x
  calc ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z = ∑ ν, Dbw 1 (cfgX X) ν (shf S X ν (K ν μ)) z := by
        simp only [Dfw_eq_Dbw_shf S]
    _ = ∑ ν, ∑ w ∈ Wset S y', Dbw 1 (cfgX X) ν (fun x => ((ζp w x : ℝ) : ℂ) • shf S X ν (K ν μ) x) z :=
        Finset.sum_congr rfl fun ν _ => by
          conv_lhs => rw [e1 ν]
          rw [Dbw_sum, Finset.sum_apply]
    _ = _ := Finset.sum_comm

variable {S}

/-- The hypotheses of the bounds for a piece `ζ_wK'`: support in `Δ̃(w)`, `|ζ_wK'_ν| ≤ 2Γ`, modulus `Λ_w`. -/
lemma pcG_hyps (hRM8 : 8 * (S.L : ℝ) ^ 2 ≤ RMS) (hRM1 : 1 ≤ S.R * S.L ^ S.mM) (hRML : (S.L : ℝ) < RMS)
    {X : Fin 4 → Site NF → Mat} {α₁ : ℝ} (hXr : RegField S X α₁) (hα0 : 0 ≤ α₁)
    (hX32 : ∀ μ x, ‖X μ x‖ ≤ 1 / 32) (hX : ∀ μ x Z, hs (Ad (cfgX X μ x) Z) ≤ 2 * hs Z)
    {y' w : Site NF} (hw : w ∈ Wset S y') {K : Fin 4 → Fin 4 → Site NF → Mat} {Γ Λm β : ℝ} (hΓ : 0 ≤ Γ)
    (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hKb : ∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2)
    (hmod : ∀ μ k (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
      hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β) :
    (∀ μ k x, (S.L : ℝ) ^ jj w ≤ (dinf x w : ℝ) → pcG S X K w μ k x = 0) ∧
    (∀ μ x, nsq (fun k => pcG S X K w μ k x) ≤ (2 * Γ) ^ 2) ∧
    (∀ μ k (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj w →
      hs (pcG S X K w μ k a - pcG S X K w μ k b) ≤ Lw S α₁ Γ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj w) ^ β) := by
  have hwB : w ∈ detB S.toDomSeq := (mem_filter.1 hw).1
  refine ⟨fun μ k x hx => pc_supp S hRM8 _ x hx, fun μ x => ?_, fun μ k a b hab => ?_⟩
  · have h1 : ∀ k, hs2 (pcG S X K w μ k x) ≤ 4 * hs2 (K μ k (x + unit _ μ)) := fun k => by
      rw [← hs_sq, ← hs_sq]
      have h := pc_bound hRM8 hX μ (f := K μ k) hwB x
      have h0 := hs_nonneg (pcG S X K w μ k x)
      simp only [pcG] at h0 ⊢
      nlinarith
    have h2 := hKb μ (x + unit _ μ)
    unfold nsq at h2 ⊢
    calc ∑ k, hs2 (pcG S X K w μ k x) ≤ ∑ k, 4 * hs2 (K μ k (x + unit _ μ)) := Finset.sum_le_sum fun k _ => h1 k
      _ = 4 * ∑ k, hs2 (K μ k (x + unit _ μ)) := by rw [Finset.mul_sum]
      _ ≤ (2 * Γ) ^ 2 := by nlinarith
  · exact pc_mod hRM8 hRM1 hRML hXr hα0 hX32 hX μ hw hΓ hΛm hβ0 hβ1
      (fun x => hs_le_of_nsq hΓ (hKb μ x) k) (hmod μ k) a b hab

variable (S)

lemma K2g_nonneg {δ Cs CN α₁ β : ℝ} (hδ : 0 ≤ δ) (hCs : 0 ≤ Cs) (hCN : 0 ≤ CN) (hα : 0 ≤ α₁) (hβ0 : 0 < β)
    (hβ1 : β < 1) : 0 ≤ K2g S δ Cs CN α₁ β := by
  obtain ⟨hC2, -, -⟩ := consts_nonneg S hδ hCs hCN hα
  have hβ' : 0 < min β (1 / 2) := lt_min hβ0 (by norm_num)
  have hKb : 0 ≤ Ksfb CN β := by unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; positivity
  have hKb' : 0 ≤ Ksfb CN (min β (1 / 2)) := by
    unfold Ksfb; have := KH_ge (min β (1 / 2)) (by have := min_le_right β (1 / 2); linarith)
    have := KD_ge (min β (1 / 2)) hβ' (by have := min_le_right β (1 / 2); linarith); positivity
  have hCTh : 0 ≤ CTh S δ Cs := by
    unfold CTh CF; have : 0 ≤ (S.toContSeq).c1 (1 / 2) δ := by unfold Summation.ContSeq.c1; positivity
    positivity
  unfold K2g; positivity

set_option maxHeartbeats 3200000 in
/-- **`thm:small-field`(viii) with (v), `eq:propagator-second` for `G` with the source-side `∇`, on the torus**
(FINDINGS F504; `srcG_fw_decomp`, `Gs_second_torus` for each piece). -/
theorem Gs_second_fw_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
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
      ∀ {y y' z : Site NF}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq (jj y) y →
        ∀ {K : Fin 4 → Fin 4 → Site NF → Mat} {Γ Λm β : ℝ}, 0 ≤ Γ → 0 ≤ Λm → 0 < β → β ≤ 1 / 2 →
        (∀ μ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) →
        (∀ μ k (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
          hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β) → ∀ ν : Fin 4,
        √(nsq fun k => Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k) z) ≤
          NW S * (SequenceAverages.a0 S * (SFBHyp.C2nd S N 4 δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (Real.exp (7 / 8 * δ₁ * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * δ₁ * S.dF y y'))) *
            (Lw S α₁ Γ Λm + 2 * Γ))) := by
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hGS⟩ := Gs_second_torus h₀ hh₀ G hGc hG hN
  refine ⟨c, Ko, C, Ko', C', hc', hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ H hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  intro y y' z hy hy' hz K Γ Λm β hΓ hΛm hβ0 hβ1 hKs hKb hmod ν
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hRML : (S.L : ℝ) < RMS := by linarith
  have hα := H.hα0
  have hLw0 : 0 ≤ Lw S α₁ Γ Λm := by unfold Lw; positivity
  have hCs : 0 ≤ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) := by
    have h1 : 0 < cDec S N δ0 α₁ η C Ko δ₁ := hc
    have h2 := H.CPg_nonneg (N := N) (δ := δ0); unfold CsV; positivity
  have hC0 : 0 ≤ SFBHyp.C2nd S N 4 δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β :=
    C2nd_nonneg S hδ₁0.le hCs (by positivity) H.hα0 hβ0 (by linarith) 4
  rw [srcG_fw_decomp S H.hRM8 X hKs, map_sum]
  simp only [Finset.sum_apply, Dfw_sum]
  refine (sqrt_nsq_fsum_le _ _).trans ?_
  set T := SequenceAverages.a0 S * (SFBHyp.C2nd S N 4 δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (Real.exp (7 / 8 * δ₁ * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * δ₁ * S.dF y y'))) * (Lw S α₁ Γ Λm + 2 * Γ))
  have hpiece : ∀ w ∈ Wset S y', √(nsq fun k => Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
      (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha (0 + DsU S X (pcG S X K w)) k) z) ≤ T := by
    intro w hw
    have hwB : w ∈ detB S.toDomSeq := (mem_filter.1 hw).1
    obtain ⟨hs1, hs2', hs3⟩ := pcG_hyps H.hRM8 hR1' hRML H.hX H.hα0 (fun μ x => H.normX_le μ x)
      (fun μ x Z => H.hs_Ad_fw μ x Z) hw hΓ hΛm hβ0 (by linarith) hKb hmod
    have hb := hGS S rfl hRM2' hRM18 hRM11 hR1' hn hGG H hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha hy hwB hz (by positivity : (0 : ℝ) ≤ 2 * Γ) hLw0 hβ0 hβ1 hs1 hs2' hs3 ν
    refine hb.trans ?_
    have hd := Wset_dist S H.hRM8 hR1' hw
    have t := S.dF_triangle y w y'
    have hE : Real.exp (-(7 / 8 * δ₁ * S.dF y w)) ≤
        Real.exp (7 / 8 * δ₁ * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) := by
      have h1 : S.dF y y' ≤ S.dF y w + (16 * (S.L : ℝ) ^ 2 + S.L) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 7 / 8 * δ₁)
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have ha0 := SequenceAverages.a0_pos S
    simp only [T]
    gcongr
  have ha0 := SequenceAverages.a0_pos S
  have hT0 : 0 ≤ T := by simp only [T]; positivity
  refine (Finset.sum_le_sum hpiece).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_Wset S H.hRM8 hR1' y') hT0

set_option maxHeartbeats 3200000 in
/-- **`thm:small-field`(viii) with (v), `eq:propagator-second-holder` for `G` with the source-side `∇`, on the torus**
(FINDINGS F504; `srcG_fw_decomp`, the third conclusion of `Gs_holder_torus` for each piece). -/
theorem Gs_holder_second_fw_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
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
      ∀ {y y' : Site NF}, y' ∈ detB S.toDomSeq →
        ∀ {K : Fin 4 → Fin 4 → Site NF → Mat} {Γ Λm : ℝ}, 0 ≤ Γ → 0 ≤ Λm →
        (∀ μ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) →
        ∀ {β : ℝ}, 0 < β → β < 1 →
        (∀ μ k (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
          hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β) →
        ∀ (k0 ν : Fin 4), ∀ (ζ : Site NF → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi →
        (∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) →
        (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β) →
        Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
            Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k0) x) ≤
          NW S * (SequenceAverages.a0 S * ((((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
            (Real.sqrt N * (K2g S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (Real.exp (7 / 8 * δ₁ * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * δ₁ * S.dF y y'))) * (Lw S α₁ Γ Λm + 2 * Γ))))))) := by
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hGH⟩ := Gs_holder_torus h₀ hh₀ G hGc hG hN
  refine ⟨c, Ko, C, Ko', C', hc', hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ H hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  obtain ⟨-, -, hS2⟩ := hGH S rfl hRM2' hRM18 hRM11 hR1' hn hGG H hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  intro y y' hy' K Γ Λm hΓ hΛm hKs hKb β hβ0 hβ1 hmod k0 ν ζ Zβ Zi hZβ hZi hζs hζb hζm
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hRML : (S.L : ℝ) < RMS := by linarith
  have hα := H.hα0
  have hLw0 : 0 ≤ Lw S α₁ Γ Λm := by unfold Lw; positivity
  have hCs : 0 ≤ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) := by
    have h1 : 0 < cDec S N δ0 α₁ η C Ko δ₁ := hc
    have h2 := H.CPg_nonneg (N := N) (δ := δ0); unfold CsV; positivity
  have hK0 : 0 ≤ K2g S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β := K2g_nonneg S hδ₁0.le hCs (by positivity) H.hα0 hβ0 hβ1
  rw [srcG_fw_decomp S H.hRM8 X hKs, map_sum]
  simp only [Finset.sum_apply, Dfw_sum, Finset.smul_sum]
  refine (holderNorm_sum_le S _ _).trans ?_
  set T := SequenceAverages.a0 S * ((((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
    (Real.sqrt N * (K2g S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (Real.exp (7 / 8 * δ₁ * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * δ₁ * S.dF y y'))) * (Lw S α₁ Γ Λm + 2 * Γ))))))
  have hpiece : ∀ w ∈ Wset S y', Transports.holderNorm S.L S.k SmallPlaquettes.triv β
      (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha (0 + DsU S X (pcG S X K w)) k0) x) ≤ T := by
    intro w hw
    have hwB : w ∈ detB S.toDomSeq := (mem_filter.1 hw).1
    obtain ⟨hs1, hs2', hs3⟩ := pcG_hyps H.hRM8 hR1' hRML H.hX H.hα0 (fun μ x => H.normX_le μ x)
      (fun μ x Z => H.hs_Ad_fw μ x Z) hw hΓ hΛm hβ0 (by linarith) hKb hmod
    have hb := hS2 hwB (by positivity : (0 : ℝ) ≤ 2 * Γ) hLw0 hs1 hs2' hβ0 hβ1 hs3 k0 ν ζ hZβ hZi hζs hζb hζm
    refine hb.trans ?_
    have hd := Wset_dist S H.hRM8 hR1' hw
    have t := S.dF_triangle y w y'
    have hE : Real.exp (-(7 / 8 * δ₁ * S.dF y w)) ≤
        Real.exp (7 / 8 * δ₁ * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) := by
      have h1 : S.dF y y' ≤ S.dF y w + (16 * (S.L : ℝ) ^ 2 + S.L) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 7 / 8 * δ₁)
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have ha0 := SequenceAverages.a0_pos S
    simp only [T]
    gcongr
  have ha0 := SequenceAverages.a0_pos S
  have hT0 : 0 ≤ T := by simp only [T]; positivity
  refine (Finset.sum_le_sum hpiece).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_Wset S H.hRM8 hR1' y') hT0

set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(viii) with (v), `eq:propagator-second` for `G` with `∇^*` on the left and `∇` on the source,
on the torus** (`Gs_second_fw_torus` at `z - e_ν`, `bw_of_fw_nsq`). -/
theorem Gs_second_bwfw_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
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
      ∀ {y y' z : Site NF}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq (jj y) y →
        ∀ {K : Fin 4 → Fin 4 → Site NF → Mat} {Γ Λm β : ℝ}, 0 ≤ Γ → 0 ≤ Λm → 0 < β → β ≤ 1 / 2 →
        (∀ μ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) →
        (∀ μ k (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
          hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β) → ∀ ν : Fin 4,
        √(nsq fun k => Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k) z) ≤
          2 * Real.exp (7 / 8 * δ₁ * (S.L + 4)) * (NW S * (SequenceAverages.a0 S * (SFBHyp.C2nd S N 4 δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β *
            Real.exp (7 / 8 * δ₁ * (16 * (S.L : ℝ) ^ 2 + S.L)) * (Lw S α₁ Γ Λm + 2 * Γ)))) *
              Real.exp (-(7 / 8 * δ₁ * S.dF y y')) := by
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hGF⟩ := Gs_second_fw_torus h₀ hh₀ G hGc hG hN
  refine ⟨c, Ko, C, Ko', C', hc', hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ H hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  intro y y' z hy hy' hz K Γ Λm β hΓ hΛm hβ0 hβ1 hKs hKb hmod ν
  exact bw_of_fw_nsq S hR1' hδ₁0.le _ (cfgX X) (fun μ x Z => H.hs_Ad_bw μ x Z) (fun k => Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k) ν
    (fun y₁ hy₁ x₁ hx₁ => (hGF S rfl hRM2' hRM18 hRM11 hR1' hn hGG H hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
      hy₁ hy' hx₁ hΓ hΛm hβ0 hβ1 hKs hKb hmod ν).trans (le_of_eq (by ring))) hy hz

set_option maxHeartbeats 3200000 in
/-- **`thm:small-field`(viii) with (v), `eq:propagator-second-holder` for `G` with `∇^*` on the left and `∇` on the
source, on the torus** (FINDINGS F504; `srcG_fw_decomp`, `Gs_holder_second_bw_torus` for each piece). -/
theorem Gs_holder_second_bwfw_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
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
      ∀ {y y' : Site NF}, y' ∈ detB S.toDomSeq →
        ∀ {K : Fin 4 → Fin 4 → Site NF → Mat} {Γ Λm : ℝ}, 0 ≤ Γ → 0 ≤ Λm →
        (∀ μ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) →
        ∀ {β : ℝ}, 0 < β → β < 1 →
        (∀ μ k (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
          hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β) →
        ∀ (k0 ν : Fin 4), ∀ (ζ : Site NF → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi →
        (∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) →
        (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β) →
        Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
            Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k0) x) ≤
          NW S * (SequenceAverages.a0 S * ((2 + 8 * α₁ * (S.L : ℝ) ^ 2) * ((((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
            (Real.sqrt N * (K2g S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (Real.exp (7 / 8 * δ₁ * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * δ₁ * S.dF y y'))) * (Lw S α₁ Γ Λm + 2 * Γ)))))))) := by
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hGH⟩ := Gs_holder_second_bw_torus h₀ hh₀ G hGc hG hN
  refine ⟨c, Ko, C, Ko', C', hc', hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ H hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  
  intro y y' hy' K Γ Λm hΓ hΛm hKs hKb β hβ0 hβ1 hmod k0 ν ζ Zβ Zi hZβ hZi hζs hζb hζm
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hRML : (S.L : ℝ) < RMS := by linarith
  have hα := H.hα0
  have hLw0 : 0 ≤ Lw S α₁ Γ Λm := by unfold Lw; positivity
  have hCs : 0 ≤ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) := by
    have h1 : 0 < cDec S N δ0 α₁ η C Ko δ₁ := hc
    have h2 := H.CPg_nonneg (N := N) (δ := δ0); unfold CsV; positivity
  have hK0 : 0 ≤ K2g S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β := K2g_nonneg S hδ₁0.le hCs (by positivity) H.hα0 hβ0 hβ1
  rw [srcG_fw_decomp S H.hRM8 X hKs, map_sum]
  simp only [Finset.sum_apply, Dbw_sum, Finset.smul_sum]
  refine (holderNorm_sum_le S _ _).trans ?_
  set T := SequenceAverages.a0 S * ((2 + 8 * α₁ * (S.L : ℝ) ^ 2) * ((((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
    (Real.sqrt N * (K2g S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (Real.exp (7 / 8 * δ₁ * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * δ₁ * S.dF y y'))) * (Lw S α₁ Γ Λm + 2 * Γ)))))))
  have hpiece : ∀ w ∈ Wset S y', Transports.holderNorm S.L S.k SmallPlaquettes.triv β
      (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha (0 + DsU S X (pcG S X K w)) k0) x) ≤ T := by
    intro w hw
    have hwB : w ∈ detB S.toDomSeq := (mem_filter.1 hw).1
    obtain ⟨hs1, hs2', hs3⟩ := pcG_hyps H.hRM8 hR1' hRML H.hX H.hα0 (fun μ x => H.normX_le μ x)
      (fun μ x Z => H.hs_Ad_fw μ x Z) hw hΓ hΛm hβ0 (by linarith) hKb hmod
    have hb := hGH S rfl hRM2' hRM18 hRM11 hR1' hn hGG H hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha hwB (by positivity : (0 : ℝ) ≤ 2 * Γ) hLw0 hs1 hs2' hβ0 hβ1 hs3 k0 ν ζ hZβ hZi hζs hζb hζm
    refine hb.trans ?_
    have hd := Wset_dist S H.hRM8 hR1' hw
    have t := S.dF_triangle y w y'
    have hE : Real.exp (-(7 / 8 * δ₁ * S.dF y w)) ≤
        Real.exp (7 / 8 * δ₁ * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) := by
      have h1 : S.dF y y' ≤ S.dF y w + (16 * (S.L : ℝ) ^ 2 + S.L) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 7 / 8 * δ₁)
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have ha0 := SequenceAverages.a0_pos S
    simp only [T]
    gcongr
  have ha0 := SequenceAverages.a0_pos S
  have hT0 : 0 ≤ T := by simp only [T]; positivity
  refine (Finset.sum_le_sum hpiece).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_Wset S H.hRM8 hR1' y') hT0

end SFBounds
end CoreLean

end
