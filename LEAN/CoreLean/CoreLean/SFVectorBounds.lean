/-
`prop:sf-vector` of BALABAN_CORE.tex in the fine model (`a₀ = 1`): the hypotheses of `prop:sf-bounds` for the
operator `G` on `1`-forms with `m = 4`, assembled, and the bounds (iv) of `thm:propagators` for `G` as in (viii).

The hypotheses `VecHyp`: `ScalarHyp` at the transports `W` (for `P(𝐔)`), links in `G^c`, the smallness of `α₁`
(`α₁ ≤ 1/512`, `480L⁴α₁ ≤ 1`, `324C_𝒵L⁶α₁ ≤ 1`), the rate `δ₁` of `prop:sf-bounds` with its conditions on `RM`, the
decay bound `eq:sf-vector-decay` for the compressed operator (the conclusion of `decay_U_comp`, constant `c⁻¹`, rate
`δ₁`), and the local `L²` bound of the constraint term `-πQ_op u` with the constant `C_𝒩` (step (2) of the proof,
a hypothesis on `Q_op` here; it is discharged at the concrete constraint operator separately).

* `VecHyp.sfbHyp`: `SFBHyp` for `u = G(J + D^*_𝐔K)` (`πu = u`, `πT(𝐔)u = π(J + D^*_𝐔K)`), `f = πJ`, `g = πK`,
  `C_* = 6Lc⁻¹ + 1 + 8Le^{(7/8)θ_B}C_{Pg}`;
* `VecHyp.values`, `VecHyp.gradient`: `|u(z)| ≤ C_v e^{-(7/8)δ₁d(y, y')}(a_j²F + a_jΓ)` and, for `K = 0`,
  `|D_{𝐔,ν}u(z)| ≤ C_g e^{-(7/8)δ₁d(y, y')}a_jF`, `z ∈ Δ(y)`, `J`, `K` supported in `Δ̃(y')`.
-/
module

public import CoreLean.SFVectorF

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  SequenceOperators CompressedInverse SFLocal LocalLaplacian

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "NF" => SequenceAverages.N0 S
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
local notation "jj" => (S.toDomSeq).sc

/-- The hypotheses of `prop:sf-vector` in the fine model. -/
structure VecHyp [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (X : Fin 4 → Site NF → Mat)
    (W : Site NF → Site NF → (Matrix (Fin N) (Fin N) ℂ)ˣ) (QOp : Module.End ℂ (Fin 4 → Site NF → Mat))
    (α₁ η δ0 δ₁ c CN : ℝ) : Prop where
  H : ScalarHyp S X α₁ W η Set.univ δ0
  hUc : ∀ μ x, cfgX X μ x ∈ G.complexified
  hα512 : α₁ ≤ 1 / 512
  hω : 480 * (S.L : ℝ) ^ 4 * α₁ ≤ 1
  hαZ : 324 * CZ N * (S.L : ℝ) ^ 6 * α₁ ≤ 1
  hδ₁0 : 0 < δ₁
  hδ₁L : δ₁ ≤ 1 / (128 * S.L)
  hδ₁θ : δ₁ ≤ 1 / 4 * (7 / 32 * thetaB S N δ0)
  hRMs₁ : 32 * Real.log S.L / δ₁ ≤ RMS
  hRM1₁ : (S.toContSeq).r1 (1 / 2) δ₁ ≤ RMS
  hRMF : Real.log S.L / RMS ≤ 7 / 64 * thetaB S N δ0
  hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ0) ≤ RMS
  hRMs4 : 32 * Real.log S.L / (1 / 4 * δ0) ≤ RMS
  hsmallT : CTd S N δ0 α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ0) ≤ gammaB N / 4
  hRMθs : 32 * Real.log S.L / (thetaB S N δ0 / 2) ≤ RMS
  hRMθc : (S.toContSeq).r1 (1 / 2) (7 / 16 * thetaB S N δ0) ≤ RMS
  hc : 0 < c
  hCN : 0 ≤ CN
  hdec : ∀ ph : Site NF → ℝ, (∀ x x', |ph x - ph x'| ≤ δ₁ * S.dF x x') →
    ∀ (J : Fin 4 → Site NF → Mat) (K : Fin 4 → Fin 4 → Site NF → Mat) (v : Fin 4 → Site NF → Mat),
      piF1 hG Set.univ v = v → piF1 hG Set.univ (TU S hG X W QOp v) = piF1 hG Set.univ (J + DsU S X K) →
        √(gradNorm S (expA S ph v) + wnorm S (expA S ph v)) ≤
          c⁻¹ * (√(wInv S (expA S ph J)) + 3 * S.L * √(Knorm S ph K))
  hQloc : ∀ (u : Fin 4 → Site NF → Mat) (x : Site NF), 2 ≤ jj x → ∀ z,
    InQr ((S.L : ℝ) ^ jj x)⁻¹ (xbar x) 8 z →
      ‖SFBox.liftM (N := N) (fun k x' => (((S.L : ℝ) ^ jj x) ^ 2 : ℝ) • (-piProj hG (QOp u k x'))) z‖ ≤
        CN * pn ((S.L : ℝ) ^ jj x)⁻¹ (QF ((S.L : ℝ) ^ jj x)⁻¹ (xbar x) (8 + 2 * S.L)) 2
          (fun z => ‖SFBox.liftM (N := N) u z‖)

/-- The number `C_* = 6Lc⁻¹ + 1 + 8Le^{(7/8)θ_B}C_{Pg}` of `prop:sf-vector`. -/
def CsV (N : ℕ) (δ0 α₁ c : ℝ) : ℝ :=
  6 * S.L * c⁻¹ + 1 + 8 * S.L * Real.exp (7 / 8 * thetaB S N δ0) * ScalarHyp.CPg S N δ0 α₁

namespace VecHyp

variable {S} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
  {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {W : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {QOp : Module.End ℂ (Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)}
  {α₁ η δ0 δ₁ c CN : ℝ} (V : VecHyp S hG X W QOp α₁ η δ0 δ₁ c CN)
include V

lemma hRML : (S.L : ℝ) < RMS := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have h8 := V.H.hRM8
  have h2 : (S.L : ℝ) ≤ (S.L : ℝ) ^ 2 := le_self_pow₀ hL1 (by norm_num)
  linarith

lemma CsV_ge_one : 1 ≤ CsV S N δ0 α₁ c := by
  have hL : (0 : ℝ) ≤ S.L := by positivity
  have := V.H.CPg_nonneg (N := N)
  have hc := inv_nonneg.2 V.hc.le
  have h1 : 0 ≤ 6 * (S.L : ℝ) * c⁻¹ := by positivity
  have h2 : 0 ≤ 8 * (S.L : ℝ) * Real.exp (7 / 8 * thetaB S N δ0) * ScalarHyp.CPg S N δ0 α₁ := by positivity
  unfold CsV; linarith

lemma proj_zero' : piProj hG (0 : Mat) = 0 := by simpa using proj_smul hG 0 (0 : Mat)

lemma nsq_proj_le (w : Fin 4 → Mat) : nsq (fun k => piProj hG (w k)) ≤ nsq w := by
  unfold nsq
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← hs_sq, ← hs_sq]
  exact pow_le_pow_left₀ (hs_nonneg _) (hs_proj_le hG _) 2

/-- **The hypotheses of `prop:sf-bounds` for `G`** (`prop:sf-vector`, `m = 4`). -/
theorem sfbHyp {y' : Site NF} (hy' : y' ∈ detB S.toDomSeq) {J : Fin 4 → Site NF → Mat}
    {K : Fin 4 → Fin 4 → Site NF → Mat} {F Γ : ℝ} (hF : 0 ≤ F) (hΓ : 0 ≤ Γ)
    (hJs : ∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → J k x = 0)
    (hKs : ∀ μ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → K μ k x = 0)
    (hJb : ∀ x, nsq (fun k => J k x) ≤ F ^ 2) (hKb : ∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2)
    {v : Fin 4 → Site NF → Mat} (hv : piF1 hG Set.univ v = v)
    (hT : piF1 hG Set.univ (TU S hG X W QOp v) = piF1 hG Set.univ (J + DsU S X K)) :
    SFBHyp S X α₁ Set.univ δ₁ (CsV S N δ0 α₁ c) CN v (fun k x => piProj hG (J k x))
      (fun k ν x => piProj hG (K ν k x)) (Zop S hG X v) (fun k x => -piProj hG (QOp v k x))
      (fun k x => piProj hG (Dfw 1 (cfgX X) k (Pop S X W Set.univ (Ds1L a1 (cfgX X) v)) x)) (Zc S hG X) y' F Γ := by
  have hθ := V.H.thetaB_pos (N := N)
  have hCP := V.H.CPg_nonneg (N := N)
  have hL : (0 : ℝ) ≤ S.L := by positivity
  refine ⟨V.H.hX, V.H.hα0, V.H.hα, V.H.hRM8, V.hRMs₁, V.hRM1₁, V.hδ₁0, V.hδ₁L, fun _ _ => Set.mem_univ _,
    V.CsV_ge_one, V.hCN, hy', hF, hΓ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k x hx; rw [hJs k x hx, V.proj_zero']
  · intro k μ x hx; rw [hKs μ k x hx, V.proj_zero']
  · intro x; exact (V.nsq_proj_le _).trans (hJb x)
  · intro μ x; exact (V.nsq_proj_le (fun k => K μ k x)).trans (hKb μ x)
  · intro ph hph
    have h := H1_of_decay S hG X V.hUc (TU S hG X W QOp) V.hc V.hdec J K v hv hT ph hph
    refine h.trans ?_
    have h0 : 0 ≤ √(fN S ph fun k x => piProj hG (J k x)) + √(gN S ph fun k ν x => piProj hG (K ν k x)) := by
      positivity
    refine mul_le_mul_of_nonneg_right ?_ h0
    have h2 : 0 ≤ 8 * (S.L : ℝ) * Real.exp (7 / 8 * thetaB S N δ0) * ScalarHyp.CPg S N δ0 α₁ := by positivity
    unfold CsV; linarith
  · exact localEqn_G S hG X W QOp V.hUc J K v hv hT
  · intro x _ z hz
    exact hZs_Zc S G hG V.hRML V.H.hRM8 V.H.hX V.H.hα0 V.hα512 V.hω V.hαZ x z hz
  · intro x hj z hz
    exact V.hQloc v x hj z hz
  · intro z
    have h := V.H.hFu_G hG V.hRMb V.hRMs4 V.hsmallT V.hRMθs V.hRMθc V.hRMF V.hδ₁0.le V.hδ₁θ v z
    refine h.trans ?_
    have h0 : 0 ≤ ((S.L : ℝ) ^ (2 * jj z))⁻¹ * ∑ x', ((S.L : ℝ) ^ (4 * jj x'))⁻¹ *
        Real.exp (-(2 * δ₁ * S.dF z x')) * √(nsq fun k => v k x') := by positivity
    have hle : 8 * S.L * Real.exp (7 / 8 * thetaB S N δ0) * ScalarHyp.CPg S N δ0 α₁ ≤ CsV S N δ0 α₁ c := by
      have hc := inv_nonneg.2 V.hc.le
      have h1 : 0 ≤ 6 * (S.L : ℝ) * c⁻¹ := by positivity
      unfold CsV; linarith
    calc 8 * S.L * Real.exp (7 / 8 * thetaB S N δ0) * ScalarHyp.CPg S N δ0 α₁ * ((S.L : ℝ) ^ (2 * jj z))⁻¹ *
          ∑ x', ((S.L : ℝ) ^ (4 * jj x'))⁻¹ * Real.exp (-(2 * δ₁ * S.dF z x')) * √(nsq fun k => v k x')
        = 8 * S.L * Real.exp (7 / 8 * thetaB S N δ0) * ScalarHyp.CPg S N δ0 α₁ * (((S.L : ℝ) ^ (2 * jj z))⁻¹ *
          ∑ x', ((S.L : ℝ) ^ (4 * jj x'))⁻¹ * Real.exp (-(2 * δ₁ * S.dF z x')) * √(nsq fun k => v k x')) := by
          ring
      _ ≤ CsV S N δ0 α₁ c * (((S.L : ℝ) ^ (2 * jj z))⁻¹ *
          ∑ x', ((S.L : ℝ) ^ (4 * jj x'))⁻¹ * Real.exp (-(2 * δ₁ * S.dF z x')) * √(nsq fun k => v k x')) :=
          mul_le_mul_of_nonneg_right hle h0
      _ = _ := by ring

/-- **`thm:small-field`(viii), the values of `G`** in the fine model: for `J`, `K` supported in `Δ̃(y')` with
`|J| ≤ F`, `|K_μ| ≤ Γ`, and `z ∈ Δ(y)`, `|G(J + D^*_𝐔K)(z)| ≤ C_ve^{-(7/8)δ₁d(y, y')}(a_j²F + a_jΓ)`. -/
theorem values {y y' z : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    (hz : z ∈ Blk S.toDomSeq (jj y) y) {J : Fin 4 → Site NF → Mat}
    {K : Fin 4 → Fin 4 → Site NF → Mat} {F Γ : ℝ} (hF : 0 ≤ F) (hΓ : 0 ≤ Γ)
    (hJs : ∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → J k x = 0)
    (hKs : ∀ μ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → K μ k x = 0)
    (hJb : ∀ x, nsq (fun k => J k x) ≤ F ^ 2) (hKb : ∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2)
    {v : Fin 4 → Site NF → Mat} (hv : piF1 hG Set.univ v = v)
    (hT : piF1 hG Set.univ (TU S hG X W QOp v) = piF1 hG Set.univ (J + DsU S X K)) :
    √(nsq fun k => v k z) ≤ Cv S δ₁ (CsV S N δ0 α₁ c) CN * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
      ((S.L : ℝ) ^ (2 * jj y) * F + (S.L : ℝ) ^ jj y * Γ) :=
  (V.sfbHyp hy' hF hΓ hJs hKs hJb hKb hv hT).values hy hz

/-- **`thm:small-field`(viii), the gradient of `G`** in the fine model: for `J` supported in `Δ̃(y')` with
`|J| ≤ F` and `z ∈ Δ(y)`, `|D_{𝐔,ν}GJ(z)| ≤ C_ge^{-(7/8)δ₁d(y, y')}a_jF`. -/
theorem gradient {y y' z : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    (hz : z ∈ Blk S.toDomSeq (jj y) y) {J : Fin 4 → Site NF → Mat} {F : ℝ} (hF : 0 ≤ F)
    (hJs : ∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → J k x = 0)
    (hJb : ∀ x, nsq (fun k => J k x) ≤ F ^ 2)
    {v : Fin 4 → Site NF → Mat} (hv : piF1 hG Set.univ v = v)
    (hT : piF1 hG Set.univ (TU S hG X W QOp v) = piF1 hG Set.univ (J + DsU S X 0)) (ν : Fin 4) :
    √(nsq fun k => Dfw 1 (cfgX X) ν (v k) z) ≤
      Cg S δ₁ (CsV S N δ0 α₁ c) CN α₁ * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * ((S.L : ℝ) ^ jj y * F + 0) := by
  have Hb := V.sfbHyp hy' hF le_rfl hJs (fun μ k x _ => rfl) hJb
    (fun μ x => by simp [nsq, hs2, ntr]) hv hT
  exact Hb.gradient (fun k μ x => V.proj_zero') hy hz ν

end VecHyp

end SFBounds
end CoreLean

end
