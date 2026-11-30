/-
`thm:small-field`(v), the interchange of the left difference in `eq:propagator-second`: `∇^*G'∇^*λ` and
`∇^*G(D^*_𝐔K)` in the places of `∇G'∇^*λ` and `∇G(D^*_𝐔K)`, on the torus.

By `eq:sf-interchange`, `(D^*_{𝐔,ν}F)(x) = -Ad_{𝐔(x, x - e_ν)}(D_{𝐔,ν}F)(x - e_ν)` at every spacing, and
`Ad_{𝐔(b)}^{-1}` at most doubles the norm. The site `x - e_ν` lies in the block of the point `y(x - e_ν)` of `𝐁`, at a
weighted distance of at most `L + 4` from `y`; so a bound of `D_{𝐔,ν}F` at the points of every block, with the
factor `e^{-(7/8)δd(·, y')}`, gives the bound of `D^*_{𝐔,ν}F` with the factor `2e^{(7/8)δ(L+4)}`.

* `Dbw_eq_Dfw_a`: the identity at the spacing `a`;
* `bw_of_fw_hs`, `bw_of_fw_nsq`: the transfer of a pointwise bound, for a matrix and for a family;
* `Gp_second_bw_torus`, `Gs_second_bw_torus`.
-/
import CoreLean.SFHolderBw

open Finset Matrix
open scoped Matrix.Norms.L2Operator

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

/-- `(D^*_{𝐔,μ}v)(x) = -Ad_{𝐔(x, x - e_μ)}(D_{𝐔,μ}v)(x - e_μ)` at the spacing `a`. -/
lemma Dbw_eq_Dfw_a (a : ℂ) (U : Config N NF) (μ : Fin 4) (v : Site NF → Mat) (x : Site NF) :
    Dbw a U μ v x = -Ad (U μ (x - unit _ μ))⁻¹ (Dfw a U μ v (x - unit _ μ)) := by
  rw [Dbw_scale, Dfw_scale, Pi.smul_apply, Pi.smul_apply, Dbw_eq_Dfw S U μ v x, Ad_smul, smul_neg]

/-- The site `x - e_ν` of a site `x` of the block of `y` lies in the block of `y₁ = y(x - e_ν)`, and
`e^{-(7/8)δd(y₁, y')} ≤ e^{(7/8)δ(L+4)}e^{-(7/8)δd(y, y')}`. -/
lemma exp_shift_bc (hRM1 : 1 ≤ S.R * S.L ^ S.mM) {δ : ℝ} (hδ : 0 ≤ δ) {y y' x : Site NF}
    (hy : y ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq (jj y) y) (ν : Fin 4) :
    Real.exp (-(7 / 8 * δ * S.dF (bc S.toDomSeq (x - unit _ ν)) y')) ≤
      Real.exp (7 / 8 * δ * (S.L + 4)) * Real.exp (-(7 / 8 * δ * S.dF y y')) := by
  set x₁ := x - unit _ ν
  set y₁ := bc S.toDomSeq x₁
  have hd : S.dF y y' ≤ S.dF y₁ y' + (S.L + 4) := by
    have e1 : S.dF y x ≤ 2 := by
      rw [S.dF_comm, ← (sc_mem_blk (S := S.toDomSeq) hy hx).2]; exact dF_bc_le S x
    have e2 : S.dF x x₁ ≤ S.L := (dF_unit_le S hRM1 x ν).2
    have e3 : S.dF x₁ y₁ ≤ 2 := dF_bc_le S x₁
    have t1 := S.dF_triangle y x y'
    have t2 := S.dF_triangle x x₁ y'
    have t3 := S.dF_triangle x₁ y₁ y'
    linarith
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  nlinarith

/-- **The transfer of a pointwise bound to the backward difference**, for a matrix-valued `F`. -/
lemma bw_of_fw_hs (hRM1 : 1 ≤ S.R * S.L ^ S.mM) {δ C : ℝ} (hδ : 0 ≤ δ) (a : ℂ) (U : Config N NF)
    (hU : ∀ μ x Z, hs (Ad (U μ x)⁻¹ Z) ≤ 2 * hs Z) (F : Site NF → Mat) (ν : Fin 4) {y' : Site NF}
    (hF : ∀ y₁ ∈ detB S.toDomSeq, ∀ x₁ ∈ Blk S.toDomSeq (jj y₁) y₁,
      hs (Dfw a U ν F x₁) ≤ C * Real.exp (-(7 / 8 * δ * S.dF y₁ y')))
    {y x : Site NF} (hy : y ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq (jj y) y) :
    hs (Dbw a U ν F x) ≤ 2 * Real.exp (7 / 8 * δ * (S.L + 4)) * C * Real.exp (-(7 / 8 * δ * S.dF y y')) := by
  set x₁ := x - unit _ ν
  have h1 := hF _ (bc_mem_detB S x₁) x₁ (mem_blk_bc S x₁)
  have hC : 0 ≤ C := by
    have := (hs_nonneg _).trans h1
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hE := exp_shift_bc S hRM1 hδ (y' := y') hy hx ν
  rw [Dbw_eq_Dfw_a S, SupportCont.hs_neg]
  refine (hU ν x₁ _).trans ?_
  calc 2 * hs (Dfw a U ν F x₁) ≤ 2 * (C * Real.exp (-(7 / 8 * δ * S.dF (bc S.toDomSeq x₁) y'))) := by gcongr
    _ ≤ 2 * (C * (Real.exp (7 / 8 * δ * (S.L + 4)) * Real.exp (-(7 / 8 * δ * S.dF y y')))) := by gcongr
    _ = _ := by ring

/-- **The transfer of a pointwise bound to the backward difference**, for a family `F = (F_k)`. -/
lemma bw_of_fw_nsq {m : ℕ} (hRM1 : 1 ≤ S.R * S.L ^ S.mM) {δ C : ℝ} (hδ : 0 ≤ δ) (a : ℂ) (U : Config N NF)
    (hU : ∀ μ x Z, hs (Ad (U μ x)⁻¹ Z) ≤ 2 * hs Z) (F : Fin m → Site NF → Mat) (ν : Fin 4) {y' : Site NF}
    (hF : ∀ y₁ ∈ detB S.toDomSeq, ∀ x₁ ∈ Blk S.toDomSeq (jj y₁) y₁,
      √(nsq fun k => Dfw a U ν (F k) x₁) ≤ C * Real.exp (-(7 / 8 * δ * S.dF y₁ y')))
    {y x : Site NF} (hy : y ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq (jj y) y) :
    √(nsq fun k => Dbw a U ν (F k) x) ≤
      2 * Real.exp (7 / 8 * δ * (S.L + 4)) * C * Real.exp (-(7 / 8 * δ * S.dF y y')) := by
  set x₁ := x - unit _ ν
  have h1 := hF _ (bc_mem_detB S x₁) x₁ (mem_blk_bc S x₁)
  have hC : 0 ≤ C := by
    have := (Real.sqrt_nonneg _).trans h1
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hE := exp_shift_bc S hRM1 hδ (y' := y') hy hx ν
  have e : (fun k => Dbw a U ν (F k) x) =
      fun k => (fun Z => -Ad (U ν x₁)⁻¹ Z) (Dfw a U ν (F k) x₁) := by
    funext k; exact Dbw_eq_Dfw_a S a U ν (F k) x
  rw [e]
  refine (sqrt_nsq_map_le (T := fun Z => -Ad (U ν x₁)⁻¹ Z) (by norm_num : (0 : ℝ) ≤ 2)
    (fun Z => by rw [SupportCont.hs_neg]; exact hU ν x₁ Z) _).trans ?_
  calc 2 * √(nsq fun k => Dfw a U ν (F k) x₁)
      ≤ 2 * (C * Real.exp (-(7 / 8 * δ * S.dF (bc S.toDomSeq x₁) y'))) := by gcongr
    _ ≤ 2 * (C * (Real.exp (7 / 8 * δ * (S.L + 4)) * Real.exp (-(7 / 8 * δ * S.dF y y')))) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(v), `eq:propagator-second` with `∇^*` in the place of the left `∇`, on the torus**:
`|(D^*_{𝐔,ν}G'∇^*λ)(x)| ≤ 2e^{(7/8)δ(L+4)}C₂ₙ(Λ_m + G_b)e^{-(7/8)δd(y, y')}` (`Gp_second_torus` at `x - e_ν`,
`bw_of_fw_hs`). -/
theorem Gp_second_bw_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η Set.univ δ)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' x : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
      (hx : x ∈ Blk S.toDomSeq (jj y) y) {lam : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {Gb Λm β : ℝ}
      (hGb : 0 ≤ Gb) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
      (hsupp : ∀ μ x', (S.L : ℝ) ^ jj y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Gb)
      (hmod : ∀ μ (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
        hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β) (ν : Fin 4),
      hs (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
            (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam)) x) ≤
        2 * Real.exp (7 / 8 * δ * (S.L + 4)) * (SFBHyp.C2nd S N 1 δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β * (Λm + Gb)) *
          Real.exp (-(7 / 8 * δ * S.dF y y')) := by
  obtain ⟨c, hc, h⟩ := Gp_second_torus h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ H hRMb hRMs4 hsmallT hXc hαc y y' x hy hy' hx lam Gb Λm β hGb hΛm hβ0 hβ1
    hsupp hbd hmod ν => ?_⟩
  subst hSL
  have hRM1 : 1 ≤ S.R * S.L ^ S.mM := by have := Nat.one_le_pow S.mM S.L S.Lpos; nlinarith [S.one_le_R]
  exact bw_of_fw_hs S hRM1 H.hδ0.le _ (cfgX X) (fun μ x Z => H.hs_Ad_bw μ x Z) _ ν
    (fun y₁ hy₁ x₁ hx₁ => (h S rfl hRM hn hGG H hRMb hRMs4 hsmallT hXc hαc hy₁ hy' hx₁ hGb hΛm hβ0 hβ1 hsupp hbd hmod
      ν).trans (le_of_eq (by ring))) hy hx

set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(v), `eq:propagator-second` for `G` with `∇^*` in the place of the left `∇`, on the
torus**: `|D^*_{𝐔,ν}GD^*_𝐔K(z)| ≤ 2e^{(7/8)δ₁(L+4)}a₀C₂ₙ(Λ_m + Γ)e^{-(7/8)δ₁d(y, y')}` (`Gs_second_torus` at
`z - e_ν`, `bw_of_fw_nsq`). -/
theorem Gs_second_bw_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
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
        √(nsq fun k => Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha (0 + DsU S X K) k) z) ≤
          2 * Real.exp (7 / 8 * δ₁ * (S.L + 4)) * (SequenceAverages.a0 S * (SFBHyp.C2nd S N 4 δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (Λm + Γ))) *
            Real.exp (-(7 / 8 * δ₁ * S.dF y y')) := by
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hGS⟩ := Gs_second_torus h₀ hh₀ G hGc hG hN
  refine ⟨c, Ko, C, Ko', C', hc', hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ H hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  intro y y' z hy hy' hz K Γ Λm β hΓ hΛm hβ0 hβ1 hKs hKb hmod ν
  exact bw_of_fw_nsq S hR1' hδ₁0.le _ (cfgX X) (fun μ x Z => H.hs_Ad_bw μ x Z) _ ν
    (fun y₁ hy₁ x₁ hx₁ => (hGS S rfl hRM2' hRM18 hRM11 hR1' hn hGG H hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
      hy₁ hy' hx₁ hΓ hΛm hβ0 hβ1 hKs hKb hmod ν).trans (le_of_eq (by ring))) hy hz

end SFBounds
end CoreLean

end
