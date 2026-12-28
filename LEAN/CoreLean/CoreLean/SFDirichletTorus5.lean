/-
`thm:small-field` for a Dirichlet domain `Ω_D` (BALABAN_CORE.tex, `def:dirichlet-domain`): the torus theorems with the
operators of the domain (`PsD`, `GsD`, `RsD`, `DeltaAD`, the block inverse on `𝐁_D`), the scalar hypotheses with the
domain `Ω_D`, and `Ω_1 ⊂ Ω_D⁻` (`hwide`); the proofs are those of the torus with the bridges `ops_bridge_dir` and
`vecHyp_dir`.
-/
module

public import CoreLean.SFDirichletTorus3
public import CoreLean.SFVectorLap

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open AxialStraightLattice Blocks BoxGeometry CompressedInverse ConcretePairing Lattices LocalLaplacian PartitionUnity RegularAverages SFBox SFBox.SeqDomBox SFLocal SeqDom SequenceOperators SmallFieldBlocks SmallFieldCoercivity SmallFieldDecay

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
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

namespace VecHypD

variable {S} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
  {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {W : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {QOp : Module.End ℂ (Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)}
  {ΩD : Set (Site (SequenceAverages.N0 S))} {α₁ η δ0 δ₁ c CN : ℝ}
  (V : VecHypD S hG X W QOp ΩD α₁ η δ0 δ₁ c CN)
include V

/-- **`thm:small-field`(viii), `Δ_𝐔G`** in the fine model: under a pointwise bound of the constraint term by the
maximum of `|u|` on the ball of the radius `2a_{j(z)+1}`, `|Δ_𝐔GJ(z)| ≤ C_Δe^{-(7/8)δ₁d(y, y')}F` for `J` supported
in `Δ̃(y')`, `|J| ≤ F`, `z ∈ Δ(y)`, with `C_* = CsV + 81C_𝒵α₁L⁴ + C_p`. -/
theorem lap_dir {CNp : ℝ} (hCNp : 0 ≤ CNp)
    (hQpt : ∀ (u : Fin 4 → Site NF → Mat) (z : Site NF) (M : ℝ),
      (∀ z'', (dinf z'' z : ℝ) ≤ 2 * (S.L : ℝ) ^ (jj z + 1) → √(nsq fun k => u k z'') ≤ M) →
        √(nsq fun k => piProj hG (QOp u k z)) ≤ CNp * ((S.L : ℝ) ^ (2 * jj z))⁻¹ * M)
    {y y' z : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    (hz : z ∈ Blk S.toDomSeq (jj y) y) (hzD : z ∈ ΩDm S ΩD) {J : Fin 4 → Site NF → Mat} {F : ℝ} (hF : 0 ≤ F)
    (hJs : ∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → J k x = 0)
    (hJb : ∀ x, nsq (fun k => J k x) ≤ F ^ 2)
    {v : Fin 4 → Site NF → Mat} (hv : SequenceOperators.piF1 hG ΩD v = v)
    (hT : SequenceOperators.piF1 hG ΩD (TUD S hG X W ΩD QOp v) = SequenceOperators.piF1 hG ΩD (J + DsU S X 0)) :
    √(nsq fun k => Lap 1 (cfgX X) (v k) z) ≤
      CDel S δ₁ (CsV S N δ0 α₁ c + 81 * CZ N * α₁ * (S.L : ℝ) ^ 4 + CNp) CN *
        Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * (F + ((S.L : ℝ) ^ jj y)⁻¹ * 0) := by
  classical
  have hCZ : 0 ≤ CZ N := by unfold CZ; positivity
  have hα0 := V.H.hα0
  have hCs := V.CsV_ge_one
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hle : CsV S N δ0 α₁ c ≤ CsV S N δ0 α₁ c + 81 * CZ N * α₁ * (S.L : ℝ) ^ 4 + CNp := by
    have : 0 ≤ 81 * CZ N * α₁ * (S.L : ℝ) ^ 4 := by positivity
    linarith
  have Hb := (V.sfbHyp_dir hy' hF le_rfl hJs (fun μ k x _ => rfl) hJb (fun μ x => by simp [nsq, hs2, ntr]) hv hT).mono_Cs
    hle
  -- a maximiser of `|u|` on the ball
  set B := (univ : Finset (Site NF)).filter fun z'' => (dinf z'' z : ℝ) ≤ 2 * (S.L : ℝ) ^ (jj z + 1)
  have hzB : z ∈ B := by
    simp only [B, mem_filter, mem_univ, true_and, dinf_self'', Nat.cast_zero]; positivity
  obtain ⟨z', hz'B, hmax⟩ := Finset.exists_max_image B (fun z'' => √(nsq fun k => v k z'')) ⟨z, hzB⟩
  have hz'd : (dinf z' z : ℝ) ≤ 2 * (S.L : ℝ) ^ (jj z + 1) := by
    simp only [B, mem_filter, mem_univ, true_and] at hz'B; exact hz'B
  set M := √(nsq fun k => v k z')
  have hball : ∀ z'', (dinf z'' z : ℝ) ≤ 2 * (S.L : ℝ) ^ (jj z + 1) → √(nsq fun k => v k z'') ≤ M :=
    fun z'' h => hmax z'' (by simp only [B, mem_filter, mem_univ, true_and]; exact h)
  have hZ := Zop_pt S G hG V.hRML V.H.hX hα0 V.hα512 V.hω v z (M := M) fun e he => by
    refine hball _ ?_
    have h1 : (dinf (z + castS e) z : ℝ) ≤ 1 := by exact_mod_cast dinf_add_castS_le S z he
    have h2 : (1 : ℝ) ≤ 2 * (S.L : ℝ) ^ (jj z + 1) := by
      have : (1 : ℝ) ≤ (S.L : ℝ) ^ (jj z + 1) := one_le_pow₀ (by exact_mod_cast S.Lpos)
      linarith
    linarith
  have hN := hQpt v z M hball
  have hneg : (nsq fun k => -piProj hG (QOp v k z)) = nsq fun k => piProj hG (QOp v k z) := by
    unfold nsq; refine Finset.sum_congr rfl fun k _ => ?_; rw [← hs_sq, ← hs_sq, SupportCont.hs_neg]
  have hZN : √(nsq fun k => Zop S hG X v k z) + √(nsq fun k => -piProj hG (QOp v k z)) ≤
      (CsV S N δ0 α₁ c + 81 * CZ N * α₁ * (S.L : ℝ) ^ 4 + CNp) * ((S.L : ℝ) ^ (2 * jj z))⁻¹ * M := by
    rw [hneg]
    have hM0 : 0 ≤ M := Real.sqrt_nonneg _
    have hp : 0 ≤ ((S.L : ℝ) ^ (2 * jj z))⁻¹ := by positivity
    have h1 : 0 ≤ CsV S N δ0 α₁ c * ((S.L : ℝ) ^ (2 * jj z))⁻¹ * M := by
      have := V.CsV_ge_one; positivity
    nlinarith
  exact Hb.lap_bound (fun k μ x => V.proj_zero') hy hz hzD hz'd hZN

end VecHypD

/-- **`Δ_𝐔G` at the concrete operator** from `VecHyp`, the invertibility, the bridge, and the pointwise bound of the
constraint term: `|Δ_𝐔GJ(z)| ≤ C_Δe^{-(7/8)δ₁d(y, y')}F`, the Laplacian at the spacing `a₀`. -/
theorem Gs_lap_of_dir [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Fin 4 → Site NF → Mat}
    {α₁ η δ0 δ₁ c CN : ℝ} {ΩD : Set (Site NF)} (V : VecHypD S hG X (Wf S (cfgX X)) (QOpc S X) ΩD α₁ η δ0 δ₁ c CN)
    (hU : IsUnit (ckern (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X))))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X)))
    {CNp : ℝ} (hCNp : 0 ≤ CNp)
    (hQpt : ∀ (u : Fin 4 → Site NF → Mat) (z : Site NF) (M : ℝ),
      (∀ z'', (dinf z'' z : ℝ) ≤ 2 * (S.L : ℝ) ^ (jj z + 1) → √(nsq fun k => u k z'') ≤ M) →
        √(nsq fun k => piProj hG (QOpc S X u k z)) ≤ CNp * ((S.L : ℝ) ^ (2 * jj z))⁻¹ * M)
    {y y' z : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    (hz : z ∈ Blk S.toDomSeq (jj y) y) (hzD : z ∈ ΩDm S ΩD) {J : Fin 4 → Site NF → Mat} {F : ℝ} (hF : 0 ≤ F)
    (hJs : ∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → J k x = 0)
    (hJb : ∀ x, nsq (fun k => J k x) ≤ F ^ 2) :
    √(nsq fun k => Lap (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X)
        (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
          (J + DsU S X 0) k) z) ≤
      CDel S δ₁ (CsV S N δ0 α₁ c + 81 * CZ N * α₁ * (S.L : ℝ) ^ 4 + CNp) CN *
        Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * (F + ((S.L : ℝ) ^ jj y)⁻¹ * 0) := by
  have key := Gs_decay_dir S hG X _ ha hGs J 0
    (fun v => √(nsq fun k => Lap 1 (cfgX X) (v k) z) ≤
      CDel S δ₁ (CsV S N δ0 α₁ c + 81 * CZ N * α₁ * (S.L : ℝ) ^ 4 + CNp) CN *
        Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * (F + ((S.L : ℝ) ^ jj y)⁻¹ * 0))
    ⟨hU, fun v hv hT => V.lap_dir hCNp hQpt hy hy' hz hzD hF hJs hJb hv hT⟩
  simp only [Pi.smul_apply, Lap_smul_fun] at key
  have e : ∀ f : Site NF → Mat, Lap (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) f z =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ • Lap 1 (cfgX X) f z := fun f => Lap_scale' S _ _ f z
  simp only [e]
  exact key

/-- **`thm:small-field`(viii) for `Δ_𝐔G`, on a wide Dirichlet domain `Ω_D`**: with the hypotheses of `Gs_bounds_dir`,
`|Δ_𝐔GJ(z)| ≤ C_Δe^{-(7/8)δ₁d(y, y')}F` for `J` supported in `Δ̃(y')`, `|J| ≤ F`, `z ∈ Δ(y)`, with
`C_* = CsV + 81C_𝒵α₁L⁴ + 6912NL²`. -/
theorem Gs_lap_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
    ∃ c Ko C Ko' C' Ko'' C'' : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
      ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM2' : 2 * (S.L : ℝ) ≤ RMS) (hRM18 : 18 * (S.L : ℝ) ≤ RMS) (hRM11 : 11 * (S.L : ℝ) ≤ RMS)
        (hR1' : 1 ≤ S.R * S.L ^ S.mM)
        (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
        (hGG : G.carrier ≤ G.complexified)
        {X : Fin 4 → Site NF → Mat} {α₁ η δ0 δ₁ : ℝ}
        (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ0)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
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
        (hKαc'' : Ko'' * (α₁ * S.L) ≤ c) (hε'' : Real.exp (4 * (S.L : ℝ) ^ 3 * C'' * (Ko'' * (α₁ * S.L))) - 1 ≤ 1)
        (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0),
      ∀ {y y' z : Site NF}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq (jj y) y → z ∈ ΩDm S ΩD →
        ∀ {J : Fin 4 → Site NF → Mat} {F : ℝ}, 0 ≤ F →
        (∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → J k x = 0) →
        (∀ x, nsq (fun k => J k x) ≤ F ^ 2) →
        √(nsq fun k => Lap (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X)
            (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
              (J + DsU S X 0) k) z) ≤
          CDel S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁) + 81 * CZ N * α₁ * (S.L : ℝ) ^ 4 +
            6912 * N * (S.L : ℝ) ^ 2) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) *
            Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * (F + ((S.L : ℝ) ^ jj y)⁻¹ * 0) := by
  obtain ⟨c1, hc1, hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hV⟩ := vecHyp_dir h₀ hh₀ G hGc hG hN
  obtain ⟨c4, Ko'', C'', hc4, -, -, hQp⟩ := hQpt_concrete h₀ hh₀ G hGc hN
  refine ⟨min c1 (min c c4), Ko, C, Ko', C', Ko'', C'', lt_min hc1 (lt_min hc' hc4), hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ ΩD H hwide hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 hKαc'' hε'' ha
  obtain ⟨V, hU⟩ := hV S rfl hRM2' hRM18 hRM11 hR1' hn hGG ΩD H hwide hsmallTb hXc (lt_of_lt_of_le hαc (le_trans (min_le_right _ _) (min_le_left _ _))) (hKαc.trans (le_trans (min_le_right _ _) (min_le_left _ _)))
    (hKαc'.trans (le_trans (min_le_right _ _) (min_le_left _ _))) hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0
  obtain ⟨-, -, -, hGs⟩ := hB S rfl hRM2' hn hGG ΩD H hwide hRMb hRMs4 hsmallTb hXc (lt_of_lt_of_le hαc (min_le_left _ _)) ha
  have hQpt := fun u z M hM => hQp S rfl hRM2 hRM11 hRMn hn H.hX H.hα0
    ((hαc.le.trans (min_le_right _ _)).trans (min_le_right _ _))
    (hKαc''.trans ((min_le_right _ _).trans (min_le_right _ _))) hε'' hG (aa := ((1 : ℝ) : ℂ)) (by simp) u z M hM
  exact fun {_ _ _} hy hy' hz hzD {_ _} hF hJs hJb =>
    Gs_lap_of_dir S V hU ha hGs (by positivity) hQpt hy hy' hz hzD hF hJs hJb

end SFBounds
end CoreLean

end
