/-
`thm:small-field` for a Dirichlet domain `Ω_D` (BALABAN_CORE.tex, `def:dirichlet-domain`): the torus theorems with the
operators of the domain (`PsD`, `GsD`, `RsD`, `DeltaAD`, the block inverse on `𝐁_D`), the scalar hypotheses with the
domain `Ω_D`, and `Ω_1 ⊂ Ω_D⁻` (`hwide`); the proofs are those of the torus with the bridges `ops_bridge_dir` and
`vecHyp_dir`.
-/
import CoreLean.SFDirichletOps
import CoreLean.SFDirichletVec
import CoreLean.SFDirichletTorus2
import CoreLean.SFHolderBw
import CoreLean.SFHolderFw
import CoreLean.SFHolderSecondBw
import CoreLean.SFL2Second
import CoreLean.SFL2SecondG
import CoreLean.SFL2SecondShiftT
import CoreLean.SFL2Tilde
import CoreLean.SFL2TildeG
import CoreLean.SFL2Torus
import CoreLean.SFSecondBw
import CoreLean.SFSecondFwG
import CoreLean.SFVecBridge
import CoreLean.SFVectorHolder
import CoreLean.SFVectorInterchange
import CoreLean.SFVectorTorus

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open AxialStraightLattice Blocks BoxGeometry Complex CompressedInverse ConcretePairing InteriorSchauder Lattices LocalLaplacian PartitionUnity RegularAverages SFBox SFBox.SeqDomBox SFLocal SeqDom SequenceOperators SmallFieldBlocks SmallFieldCoercivity SmallFieldDecay Transports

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

/-- **The decay of `G` from the decay of the compressed fine-model inverse** (`thm:small-field`(viii), the form of
eq:sf-vector-decay): if `G = a₀²cinv π₁T` and the compressed inverse of `T` satisfies the conclusion of
`decay_U_comp` for `J + D^*_𝐔K`, then `v = a₀^{-2}G(J + D^*_𝐔K)` satisfies the same bound. -/
theorem Gs_decay_dir {ΩD : Set (Site (SequenceAverages.N0 S))} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ)
    (T : Module.End ℂ (Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ)) (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
      ΩD ha = ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) •
        CompressedInverse.cinv (SequenceOperators.piF1 hG ΩD) T)
    (J : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ) (K : Fin 4 → Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ)
    (B : (Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ) → Prop)
    (hdec : IsUnit (CompressedInverse.ckern (SequenceOperators.piF1 hG ΩD) T) ∧
      ∀ v, SequenceOperators.piF1 hG ΩD v = v →
        SequenceOperators.piF1 hG ΩD (T v) = SequenceOperators.piF1 hG ΩD (J + DsU S X K) → B v) :
    B (((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ •
      GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
        (J + DsU S X K)) := by
  have hP : ∀ x : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ,
      SequenceOperators.piF1 hG ΩD (SequenceOperators.piF1 hG ΩD x) =
        SequenceOperators.piF1 hG ΩD x := fun x => SequenceOperators.piF1_idem hG _ x
  have ha2 : ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) ≠ 0 := pow_ne_zero 2 ha
  rw [hGs, LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ ha2, one_smul]
  exact hdec.2 _ (CompressedInverse.P_cinv hP _) (CompressedInverse.P_T_cinv hP hdec.1 _)

/-- **The values of `G` at the concrete operator** from `VecHyp`, the invertibility, and the bridge
`G = a₀²cinv π₁T(𝐔)`: `|G(J + D^*_𝐔K)(z)| ≤ a₀²C_ve^{-(7/8)δ₁d(y, y')}(a_j²F + a_jΓ)` (differences at the spacing
`1`, the spacings `a_j` in the units of the fine lattice). -/
theorem Gs_values_of_dir [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Fin 4 → Site NF → Mat}
    {α₁ η δ0 δ₁ c CN : ℝ} {ΩD : Set (Site NF)} (V : VecHypD S hG X (Wf S (cfgX X)) (QOpc S X) ΩD α₁ η δ0 δ₁ c CN)
    (hU : IsUnit (ckern (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X))))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X)))
    {y y' z : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    (hz : z ∈ Blk S.toDomSeq (jj y) y) {J : Fin 4 → Site NF → Mat}
    {K : Fin 4 → Fin 4 → Site NF → Mat} {F Γ : ℝ} (hF : 0 ≤ F) (hΓ : 0 ≤ Γ)
    (hJs : ∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → J k x = 0)
    (hKs : ∀ μ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → K μ k x = 0)
    (hJb : ∀ x, nsq (fun k => J k x) ≤ F ^ 2) (hKb : ∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) :
    √(nsq fun k => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
        (J + DsU S X K) k z) ≤
      SequenceAverages.a0 S ^ 2 * (Cv S δ₁ (CsV S N δ0 α₁ c) CN * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
        ((S.L : ℝ) ^ (2 * jj y) * F + (S.L : ℝ) ^ jj y * Γ)) := by
  have ha0 := SequenceAverages.a0_pos S
  have key := Gs_decay_dir S hG X _ ha hGs J K
    (fun v => √(nsq fun k => v k z) ≤ Cv S δ₁ (CsV S N δ0 α₁ c) CN * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
      ((S.L : ℝ) ^ (2 * jj y) * F + (S.L : ℝ) ^ jj y * Γ))
    ⟨hU, fun v hv hT => V.values_dir hy hy' hz hF hΓ hJs hKs hJb hKb hv hT⟩
  simp only [Pi.smul_apply] at key
  rw [sqrt_nsq_smul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha0.le] at key
  rw [inv_mul_le_iff₀ (by positivity)] at key
  exact key

/-- **The gradient of `G` at the concrete operator**: for `K = 0`,
`|D_{𝐔,ν}GJ(z)| ≤ a₀C_ge^{-(7/8)δ₁d(y, y')}a_jF` with the forward difference at the spacing `a₀`. -/
theorem Gs_gradient_of_dir [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Fin 4 → Site NF → Mat}
    {α₁ η δ0 δ₁ c CN : ℝ} {ΩD : Set (Site NF)} (V : VecHypD S hG X (Wf S (cfgX X)) (QOpc S X) ΩD α₁ η δ0 δ₁ c CN)
    (hU : IsUnit (ckern (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X))))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X)))
    {y y' z : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    (hz : z ∈ Blk S.toDomSeq (jj y) y) {J : Fin 4 → Site NF → Mat} {F : ℝ} (hF : 0 ≤ F)
    (hJs : ∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → J k x = 0)
    (hJb : ∀ x, nsq (fun k => J k x) ≤ F ^ 2) (ν : Fin 4) :
    √(nsq fun k => Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
        (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
          (J + DsU S X 0) k) z) ≤
      SequenceAverages.a0 S * (Cg S δ₁ (CsV S N δ0 α₁ c) CN α₁ * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
        ((S.L : ℝ) ^ jj y * F + 0)) := by
  have ha0 := SequenceAverages.a0_pos S
  have key := Gs_decay_dir S hG X _ ha hGs J 0
    (fun v => √(nsq fun k => Dfw 1 (cfgX X) ν (v k) z) ≤ Cg S δ₁ (CsV S N δ0 α₁ c) CN α₁ *
      Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * ((S.L : ℝ) ^ jj y * F + 0))
    ⟨hU, fun v hv hT => V.gradient_dir hy hy' hz hF hJs hJb hv hT ν⟩
  have hD : ∀ (a : ℂ) (f : Site NF → Mat), Dfw 1 (cfgX X) ν (a • f) z = a • Dfw 1 (cfgX X) ν f z := fun a f => by
    simp only [Dfw, Pi.smul_apply, Ad_smul, inv_one, one_smul, smul_sub]
  simp only [Pi.smul_apply] at key
  simp only [hD] at key
  rw [sqrt_nsq_smul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha0.le,
    inv_mul_le_iff₀ (by positivity)] at key
  have e : ∀ k, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
      (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
        (J + DsU S X 0) k) z = (((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • Dfw 1 (cfgX X) ν
      (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
        (J + DsU S X 0) k) z := fun k => by rw [Dfw_scale]; rfl
  simp only [e]
  rw [sqrt_nsq_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha0.le]
  calc (SequenceAverages.a0 S)⁻¹ * √(nsq fun k => Dfw 1 (cfgX X) ν
        (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
          (J + DsU S X 0) k) z)
      ≤ (SequenceAverages.a0 S)⁻¹ * (SequenceAverages.a0 S ^ 2 * (Cg S δ₁ (CsV S N δ0 α₁ c) CN α₁ *
          Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * ((S.L : ℝ) ^ jj y * F + 0))) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by field_simp

/-- **`∇^*G` at the concrete operator** (`thm:small-field`(viii), interchange): with the backward difference at the
spacing `a₀`, `|D^*_{𝐔,ν}GJ(z)| ≤ a₀·2Le^{(7/8)δ₁(L+4)}C_ge^{-(7/8)δ₁d(y, y')}a_jF`. -/
theorem Gs_Dbw_of_dir [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Fin 4 → Site NF → Mat}
    {α₁ η δ0 δ₁ c CN : ℝ} {ΩD : Set (Site NF)} (V : VecHypD S hG X (Wf S (cfgX X)) (QOpc S X) ΩD α₁ η δ0 δ₁ c CN)
    (hU : IsUnit (ckern (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X))))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X)))
    {y y' z : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    (hz : z ∈ Blk S.toDomSeq (jj y) y) {J : Fin 4 → Site NF → Mat} {F : ℝ} (hF : 0 ≤ F)
    (hJs : ∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → J k x = 0)
    (hJb : ∀ x, nsq (fun k => J k x) ≤ F ^ 2) (ν : Fin 4) :
    √(nsq fun k => Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
        (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
          (J + DsU S X 0) k) z) ≤
      SequenceAverages.a0 S * (2 * S.L * Real.exp (7 / 8 * δ₁ * (S.L + 4)) *
        Cg S δ₁ (CsV S N δ0 α₁ c) CN α₁ * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * ((S.L : ℝ) ^ jj y * F)) := by
  have hRM1 : 1 ≤ S.R * S.L ^ S.mM := by have := Nat.one_le_pow S.mM S.L S.Lpos; nlinarith [S.one_le_R]
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ha0 := SequenceAverages.a0_pos S
  have hδ := V.hδ₁0
  set z₁ := z - unit NF ν with hz₁
  set y₁ := bc S.toDomSeq z₁
  set Gv := GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
    (J + DsU S X 0)
  have hg := Gs_gradient_of_dir S V hU ha hGs (bc_mem_detB S z₁) hy' (mem_blk_bc S z₁) hF hJs hJb ν
  have hCg : 0 ≤ Cg S δ₁ (CsV S N δ0 α₁ c) CN α₁ :=
    (consts_nonneg S hδ.le (zero_le_one.trans V.CsV_ge_one) V.hCN V.H.hα0).2.1
  -- the scale and the distance at `y₁`
  have hsc : jj y₁ ≤ jj y + 1 := by
    rw [sc_bc, ← (sc_mem_blk (S := S.toDomSeq) hy hz).1]
    have := (S.sc_sub_le hRM1 z₁ ν).1
    rwa [hz₁, sub_add_cancel] at this
  have hP : (S.L : ℝ) ^ jj y₁ ≤ S.L * (S.L : ℝ) ^ jj y := by
    calc (S.L : ℝ) ^ jj y₁ ≤ (S.L : ℝ) ^ (jj y + 1) := pow_le_pow_right₀ hL1 hsc
      _ = S.L * (S.L : ℝ) ^ jj y := by rw [pow_succ]; ring
  have hd : S.dF y y' ≤ S.dF y₁ y' + (S.L + 4) := by
    have e1 : S.dF y z ≤ 2 := by
      rw [S.dF_comm, ← (sc_mem_blk (S := S.toDomSeq) hy hz).2]; exact dF_bc_le S z
    have e2 : S.dF z z₁ ≤ S.L := (dF_unit_le S hRM1 z ν).2
    have e3 : S.dF z₁ y₁ ≤ 2 := dF_bc_le S z₁
    have t1 := S.dF_triangle y z y'
    have t2 := S.dF_triangle z z₁ y'
    have t3 := S.dF_triangle z₁ y₁ y'
    linarith
  have hE : Real.exp (-(7 / 8 * δ₁ * S.dF y₁ y')) ≤
      Real.exp (7 / 8 * δ₁ * (S.L + 4)) * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  -- `D^*_ν = -Ad⁻¹D_ν(· - e_ν)`
  have hcomp : ∀ k, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (Gv k) z =
      (((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • -Ad (cfgX X ν z₁)⁻¹ (Dfw 1 (cfgX X) ν (Gv k) z₁) := fun k => by
    rw [Dbw_scale, Pi.smul_apply, Dbw_eq_Dfw]
  have hnsq : (nsq fun k => -Ad (cfgX X ν z₁)⁻¹ (Dfw 1 (cfgX X) ν (Gv k) z₁)) ≤
      4 * nsq fun k => Dfw 1 (cfgX X) ν (Gv k) z₁ := by
    unfold nsq; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← hs_sq, ← hs_sq, SupportCont.hs_neg]
    have h := V.H.hs_Ad_bw ν z₁ (Dfw 1 (cfgX X) ν (Gv k) z₁)
    have h0 := hs_nonneg (Ad (cfgX X ν z₁)⁻¹ (Dfw 1 (cfgX X) ν (Gv k) z₁))
    nlinarith
  have hD1 : ∀ k, Dfw 1 (cfgX X) ν (Gv k) z₁ =
      ((SequenceAverages.a0 S : ℝ) : ℂ) • Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (Gv k) z₁ := fun k => by
    rw [Dfw_scale (((SequenceAverages.a0 S : ℝ) : ℂ)), Pi.smul_apply, smul_smul, mul_inv_cancel₀ ha, one_smul]
  simp only [hcomp]
  rw [sqrt_nsq_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha0.le]
  have h2 : √(nsq fun k => -Ad (cfgX X ν z₁)⁻¹ (Dfw 1 (cfgX X) ν (Gv k) z₁)) ≤
      2 * (SequenceAverages.a0 S * √(nsq fun k => Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (Gv k) z₁)) := by
    refine (Real.sqrt_le_sqrt hnsq).trans (le_of_eq ?_)
    simp only [hD1]
    rw [Real.sqrt_mul (by norm_num), sqrt_nsq_smul, Complex.norm_real, Real.norm_of_nonneg ha0.le,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  calc (SequenceAverages.a0 S)⁻¹ * √(nsq fun k => -Ad (cfgX X ν z₁)⁻¹ (Dfw 1 (cfgX X) ν (Gv k) z₁))
      ≤ (SequenceAverages.a0 S)⁻¹ * (2 * (SequenceAverages.a0 S *
          (SequenceAverages.a0 S * (Cg S δ₁ (CsV S N δ0 α₁ c) CN α₁ * Real.exp (-(7 / 8 * δ₁ * S.dF y₁ y')) *
            ((S.L : ℝ) ^ jj y₁ * F + 0))))) := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg ha0.le) (by norm_num)
    _ = SequenceAverages.a0 S * (2 * (Cg S δ₁ (CsV S N δ0 α₁ c) CN α₁ * Real.exp (-(7 / 8 * δ₁ * S.dF y₁ y')) *
          ((S.L : ℝ) ^ jj y₁ * F))) := by field_simp; ring
    _ ≤ SequenceAverages.a0 S * (2 * (Cg S δ₁ (CsV S N δ0 α₁ c) CN α₁ *
          (Real.exp (7 / 8 * δ₁ * (S.L + 4)) * Real.exp (-(7 / 8 * δ₁ * S.dF y y'))) *
          ((S.L * (S.L : ℝ) ^ jj y) * F))) := by gcongr
    _ = _ := by ring

/-- **`G∇` at the concrete operator** (`thm:small-field`(viii), interchange): for `K = (K_ν)` with each `K_ν`
supported in `Δ(y')` and `|K_ν| ≤ Γ`, with the forward differences at the spacing `1`,
`|G(Σ_νD_{𝐔,ν}K_ν)(z)| ≤ a₀²·8e^{(7/8)δ₁(L+2)}C_ve^{-(7/8)δ₁d(y, y')}a_jΓ`. -/
theorem Gs_Dfw_src_of_dir [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Fin 4 → Site NF → Mat}
    {α₁ η δ0 δ₁ c CN : ℝ} {ΩD : Set (Site NF)} (V : VecHypD S hG X (Wf S (cfgX X)) (QOpc S X) ΩD α₁ η δ0 δ₁ c CN)
    (hU : IsUnit (ckern (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X))))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X)))
    {y y' z : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    (hz : z ∈ Blk S.toDomSeq (jj y) y) {K : Fin 4 → Fin 4 → Site NF → Mat} {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (hKs : ∀ ν k x, x ∉ Blk S.toDomSeq (jj y') y' → K ν k x = 0) (hKb : ∀ ν x, nsq (fun k => K ν k x) ≤ Γ ^ 2) :
    √(nsq fun k => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
        (fun μ x => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) x) k z) ≤
      SequenceAverages.a0 S ^ 2 * (8 * Real.exp (7 / 8 * δ₁ * (S.L + 2)) * Cv S δ₁ (CsV S N δ0 α₁ c) CN *
        Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * ((S.L : ℝ) ^ jj y * Γ)) := by
  have hRM1 : 1 ≤ S.R * S.L ^ S.mM := by have := Nat.one_le_pow S.mM S.L S.Lpos; nlinarith [S.one_le_R]
  have ha0 := SequenceAverages.a0_pos S
  have hδ := V.hδ₁0
  have hCv : 0 ≤ Cv S δ₁ (CsV S N δ0 α₁ c) CN :=
    (consts_nonneg S hδ.le (zero_le_one.trans V.CsV_ge_one) V.hCN V.H.hα0).2.2
  set K' : Fin 4 → Fin 4 → Site NF → Mat := fun ν μ x => -Ad (cfgX X ν x) (K ν μ (x + unit _ ν)) with hK'
  set Gop := GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
  have hsrc : (fun μ x => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) x) =
      ∑ ν, ((0 : Fin 4 → Site NF → Mat) + DsU S X (Pi.single (M := fun _ : Fin 4 => Fin 4 → Site NF → Mat) ν (K' ν))) := by
    funext μ x
    rw [Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp only [Pi.add_apply, Pi.zero_apply, zero_add, DsU]
    rw [Finset.sum_eq_single ν]
    · simp only [Pi.single_eq_same]
      exact congrFun (Dfw_eq_Dbw S (cfgX X) ν (K ν μ)) x
    · intro ν' _ hne
      simp only [Pi.single_eq_of_ne hne, Pi.zero_apply]
      simp [Dbw, Ad]
    · intro h; exact absurd (Finset.mem_univ ν) h
  have hE1 : 1 ≤ Real.exp (7 / 8 * δ₁ * (S.L + 2)) := by
    have : (0 : ℝ) ≤ S.L := by positivity
    exact Real.one_le_exp (by positivity)
  -- the bound of one direction
  have hone : ∀ ν, √(nsq fun k => Gop ((0 : Fin 4 → Site NF → Mat) +
      DsU S X (Pi.single (M := fun _ : Fin 4 => Fin 4 → Site NF → Mat) ν (K' ν))) k z) ≤
      SequenceAverages.a0 S ^ 2 * (Real.exp (7 / 8 * δ₁ * (S.L + 2)) * Cv S δ₁ (CsV S N δ0 α₁ c) CN *
        Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * ((S.L : ℝ) ^ jj y * (2 * Γ))) := by
    intro ν
    have hb2 : ∀ μ x, nsq (fun k => Pi.single (M := fun _ : Fin 4 => Fin 4 → Site NF → Mat) ν (K' ν) μ k x) ≤
        (2 * Γ) ^ 2 := by
      intro μ x
      rcases eq_or_ne μ ν with rfl | hne
      · simp only [Pi.single_eq_same, hK']
        unfold nsq
        calc ∑ k, hs2 (-Ad (cfgX X μ x) (K μ k (x + unit _ μ))) ≤ ∑ k, 4 * hs2 (K μ k (x + unit _ μ)) := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [← hs_sq, ← hs_sq, SupportCont.hs_neg]
              have h := V.H.hs_Ad_fw μ x (K μ k (x + unit _ μ))
              have h0 := hs_nonneg (Ad (cfgX X μ x) (K μ k (x + unit _ μ)))
              nlinarith
          _ = 4 * nsq (fun k => K μ k (x + unit _ μ)) := by rw [nsq, Finset.mul_sum]
          _ ≤ (2 * Γ) ^ 2 := by have := hKb μ (x + unit _ μ); nlinarith
      · rw [Pi.single_eq_of_ne hne]
        simp only [Pi.zero_apply]
        simp [nsq, hs2, ntr]; positivity
    have hnz : ∀ μ k x, Pi.single (M := fun _ : Fin 4 => Fin 4 → Site NF → Mat) ν (K' ν) μ k x ≠ 0 →
        x + unit _ ν ∈ Blk S.toDomSeq (jj y') y' := by
      intro μ k x hne
      rcases eq_or_ne μ ν with rfl | hμν
      · by_contra hm
        apply hne
        simp only [Pi.single_eq_same, hK', hKs μ k _ hm, Ad, mul_zero, zero_mul, neg_zero]
      · exact absurd (by rw [Pi.single_eq_of_ne hμν]; rfl) hne
    have h2Γ : (0 : ℝ) ≤ 2 * Γ := by linarith
    have hJ0 : ∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → (0 : Fin 4 → Site NF → Mat) k x = 0 :=
      fun _ _ _ => rfl
    rcases Nat.eq_zero_or_pos (jj y') with h0 | hpos
    · set y'' := bc S.toDomSeq (y' - unit _ ν)
      have hsupp'' : ∀ μ k x, (S.L : ℝ) ^ jj y'' ≤ (dinf x y'' : ℝ) →
          Pi.single (M := fun _ : Fin 4 => Fin 4 → Site NF → Mat) ν (K' ν) μ k x = 0 := by
        intro μ k x hle
        by_contra hne
        have hm := hnz μ k x hne
        have hd0 : dinf (x + unit _ ν) y' = 0 := by
          have := dinf_le_half S hm; rw [h0] at this; simpa [half] using this
        have hx' : x = y' - unit _ ν := by rw [← eq_of_dinf_zero S hd0, add_sub_cancel_right]
        have := dinf_lt_of_blk S (mem_blk_bc S (y' - unit _ ν))
        rw [hx'] at hle
        exact absurd hle (not_le.2 this)
      have h := Gs_values_of_dir S V hU ha hGs hy (bc_mem_detB S _) hz le_rfl h2Γ (fun _ _ _ => rfl) hsupp''
        (fun x => by simp [nsq, hs2, ntr]) hb2
      have hd : S.dF y y' ≤ S.dF y y'' + (S.L + 2) := by
        have e1 : S.dF y'' (y' - unit _ ν) ≤ 2 := by rw [S.dF_comm]; exact dF_bc_le S _
        have e2 : S.dF (y' - unit _ ν) y' ≤ S.L := by rw [S.dF_comm]; exact (dF_unit_le S hRM1 y' ν).2
        have t1 := S.dF_triangle y y'' y'
        have t2 := S.dF_triangle y'' (y' - unit _ ν) y'
        linarith
      have hE : Real.exp (-(7 / 8 * δ₁ * S.dF y y'')) ≤
          Real.exp (7 / 8 * δ₁ * (S.L + 2)) * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
      refine h.trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc Cv S δ₁ (CsV S N δ0 α₁ c) CN * Real.exp (-(7 / 8 * δ₁ * S.dF y y'')) *
            ((S.L : ℝ) ^ (2 * jj y) * 0 + (S.L : ℝ) ^ jj y * (2 * Γ))
          ≤ Cv S δ₁ (CsV S N δ0 α₁ c) CN * (Real.exp (7 / 8 * δ₁ * (S.L + 2)) *
            Real.exp (-(7 / 8 * δ₁ * S.dF y y'))) * ((S.L : ℝ) ^ (2 * jj y) * 0 + (S.L : ℝ) ^ jj y * (2 * Γ)) := by
            gcongr
        _ = _ := by ring
    · have hsupp' : ∀ μ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) →
          Pi.single (M := fun _ : Fin 4 => Fin 4 → Site NF → Mat) ν (K' ν) μ k x = 0 := by
        intro μ k x hle
        by_contra hne
        have hm := hnz μ k x hne
        have h1 := dinf_le_half S hm
        have h2 : dinf x (x + unit _ ν) ≤ 1 := by rw [dinf_comm]; exact dinf_add_unit' S x ν
        have h3 := dinf_triangle x (x + unit _ ν) y'
        have hh := two_half_add_one S.L_odd (jj y')
        have hL3 : 3 ≤ S.L ^ jj y' :=
          (S.three_le_L).trans (by simpa using Nat.pow_le_pow_right S.Lpos hpos)
        have hlt : dinf x y' < S.L ^ jj y' := by omega
        exact absurd hle (not_le.2 (by exact_mod_cast hlt))
      have h := Gs_values_of_dir S V hU ha hGs hy hy' hz le_rfl h2Γ hJ0 hsupp' (fun x => by simp [nsq, hs2, ntr]) hb2
      refine h.trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : 0 ≤ Cv S δ₁ (CsV S N δ0 α₁ c) CN * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
          ((S.L : ℝ) ^ jj y * (2 * Γ)) := by positivity
      calc Cv S δ₁ (CsV S N δ0 α₁ c) CN * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
            ((S.L : ℝ) ^ (2 * jj y) * 0 + (S.L : ℝ) ^ jj y * (2 * Γ))
          = 1 * (Cv S δ₁ (CsV S N δ0 α₁ c) CN * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
            ((S.L : ℝ) ^ jj y * (2 * Γ))) := by ring
        _ ≤ Real.exp (7 / 8 * δ₁ * (S.L + 2)) * (Cv S δ₁ (CsV S N δ0 α₁ c) CN *
            Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * ((S.L : ℝ) ^ jj y * (2 * Γ))) := by gcongr
        _ = _ := by ring
  rw [hsrc, map_sum]
  have e : (fun k => (∑ ν, Gop ((0 : Fin 4 → Site NF → Mat) +
      DsU S X (Pi.single (M := fun _ : Fin 4 => Fin 4 → Site NF → Mat) ν (K' ν)))) k z) =
      fun k => ∑ ν, Gop ((0 : Fin 4 → Site NF → Mat) +
        DsU S X (Pi.single (M := fun _ : Fin 4 => Fin 4 → Site NF → Mat) ν (K' ν))) k z := by
    funext k; rw [Finset.sum_apply, Finset.sum_apply]
  rw [e]
  refine (sqrt_nsq_sum_le (fun ν k => Gop ((0 : Fin 4 → Site NF → Mat) +
    DsU S X (Pi.single (M := fun _ : Fin 4 => Fin 4 → Site NF → Mat) ν (K' ν))) k z)).trans ?_
  refine (Finset.sum_le_sum fun ν _ => hone ν).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring_nf
  exact le_rfl

set_option maxHeartbeats 1600000 in
/-- **`eq:propagator-second` for `G` at the concrete operator**: for `K` supported in `Δ̃(y')` with `|K_μ| ≤ Γ` and
the modulus `Λ_m` of its components at the exponent `β ≤ 1/2` and the scale `j'`, and `z ∈ Δ(y)`,
`|D_{𝐔,ν}G D^*_𝐔K(z)| ≤ a₀C₂ₙe^{-(7/8)δ₁d(y, y')}(Λ_m + Γ)` (`D^*_𝐔` at the spacing `1`, `D_{𝐔,ν}` at `a₀`). -/
theorem Gs_second_of_dir [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Fin 4 → Site NF → Mat}
    {α₁ η δ0 δ₁ c CN : ℝ} {ΩD : Set (Site NF)} (V : VecHypD S hG X (Wf S (cfgX X)) (QOpc S X) ΩD α₁ η δ0 δ₁ c CN)
    (hU : IsUnit (ckern (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X))))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X)))
    {y y' z : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    (hz : z ∈ Blk S.toDomSeq (jj y) y) {K : Fin 4 → Fin 4 → Site NF → Mat} {Γ Λm β : ℝ} (hΓ : 0 ≤ Γ)
    (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hKs : ∀ μ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → K μ k x = 0)
    (hKb : ∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2)
    (hmod : ∀ μ k (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
      hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β) (ν : Fin 4) :
    √(nsq fun k => Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
        (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
          (0 + DsU S X K) k) z) ≤
      SequenceAverages.a0 S * (SFBHyp.C2nd S N 4 δ₁ (CsV S N δ0 α₁ c) CN α₁ β *
        Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * (Λm + Γ)) := by
  have ha0 := SequenceAverages.a0_pos S
  have hgm : ∀ k μ (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
      hs (piProj hG (K μ k a) - piProj hG (K μ k b)) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β := by
    intro k μ a b hab
    have e : piProj hG (K μ k a) - piProj hG (K μ k b) = piProj hG (K μ k a - K μ k b) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, proj_add, ← neg_one_smul ℂ (K μ k b), proj_smul, neg_one_smul]
    rw [e]; exact (hs_proj_le hG _).trans (hmod μ k a b hab)
  have key := Gs_decay_dir S hG X _ ha hGs 0 K
    (fun v => √(nsq fun k => Dfw 1 (cfgX X) ν (v k) z) ≤ SFBHyp.C2nd S N 4 δ₁ (CsV S N δ0 α₁ c) CN α₁ β *
      Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * (Λm + Γ))
    ⟨hU, fun v hv hT => (V.sfbHyp_dir hy' le_rfl hΓ (fun k x _ => rfl) hKs (fun x => by simp [nsq, hs2, ntr]) hKb hv
      hT).second rfl hβ0 hβ1 hΛm hgm hy hz ν⟩
  have hD : ∀ (a : ℂ) (f : Site NF → Mat), Dfw 1 (cfgX X) ν (a • f) z = a • Dfw 1 (cfgX X) ν f z := fun a f => by
    simp only [Dfw, Pi.smul_apply, Ad_smul, inv_one, one_smul, smul_sub]
  simp only [Pi.smul_apply] at key
  simp only [hD] at key
  rw [sqrt_nsq_smul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha0.le,
    inv_mul_le_iff₀ (by positivity)] at key
  have e : ∀ k, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
      (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
        (0 + DsU S X K) k) z = (((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • Dfw 1 (cfgX X) ν
      (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
        (0 + DsU S X K) k) z := fun k => by rw [Dfw_scale]; rfl
  simp only [e]
  rw [sqrt_nsq_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha0.le]
  calc (SequenceAverages.a0 S)⁻¹ * √(nsq fun k => Dfw 1 (cfgX X) ν
        (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
          (0 + DsU S X K) k) z)
      ≤ (SequenceAverages.a0 S)⁻¹ * (SequenceAverages.a0 S ^ 2 * (SFBHyp.C2nd S N 4 δ₁ (CsV S N δ0 α₁ c) CN α₁ β *
          Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * (Λm + Γ))) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by field_simp


namespace VecHypD

variable {S} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
  {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {W : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {QOp : Module.End ℂ (Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)}
  {ΩD : Set (Site (SequenceAverages.N0 S))} {α₁ η δ0 δ₁ c CN : ℝ}
  (V : VecHypD S hG X W QOp ΩD α₁ η δ0 δ₁ c CN)
include V

set_option maxHeartbeats 1600000 in
/-- **`eq:propagator-holder` for `∇^*G`** in the fine model, componentwise: for `J` supported in `Δ̃(y')` with
`|J| ≤ F`, `‖ζD^*_{𝐔,ν}v_{k₀}‖^{(k)}_β ≤ (a_k/a_j)^β(Z_β + Z_∞)K_{hb}·16L⁴C_*a_je^{-(7/8)δ₁d(y, y')}F`. -/
theorem holder_Dbw_K_dir {y' : Site NF} (hy' : y' ∈ detB S.toDomSeq) {J : Fin 4 → Site NF → Mat} {F : ℝ}
    (hF : 0 ≤ F) (hJs : ∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → J k x = 0)
    (hJb : ∀ x, nsq (fun k => J k x) ≤ F ^ 2)
    {v : Fin 4 → Site NF → Mat} (hv : SequenceOperators.piF1 hG ΩD v = v)
    (hT : SequenceOperators.piF1 hG ΩD (TUD S hG X W ΩD QOp v) = SequenceOperators.piF1 hG ΩD (J + DsU S X 0))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {y : Site NF} (k0 : Fin 4) (ν : Fin 4) (ζ : Site NF → ℝ) {Zβ Zi : ℝ}
    (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hζs : ∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β)
    {kk : ℕ} (hjk : jj y ≤ kk) :
    Transports.holderNorm S.L kk SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dbw 1 (cfgX X) ν (v k0) x) ≤
      ((S.L : ℝ) ^ kk / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
        (Khb S N δ₁ (CsV S N δ0 α₁ c) CN α₁ β * (16 * (S.L : ℝ) ^ 4 * CsV S N δ0 α₁ c * (S.L : ℝ) ^ jj y *
          Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * F))) := by
  have Hb := V.sfbHyp_dir hy' hF le_rfl hJs (fun μ k x _ => rfl) hJb (fun μ x => by simp [nsq, hs2, ntr]) hv hT
  have hgrad := Hb.holder_Dbw (fun k μ x => V.proj_zero') hβ0 hβ1 k0 ν ζ hZβ hZi hζs hζb hζm hjk
  refine hgrad.trans ?_
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hδ := V.hδ₁0
  have hss := scale_shift_exp S hδ V.hRMs₁ y y'
  set Cs := CsV S N δ0 α₁ c
  have hcs : 0 ≤ Cs := le_trans zero_le_one V.CsV_ge_one
  have hCN := V.hCN
  have hα0 := V.H.hα0
  have hM0 : M0 S Cs y' F 0 = 16 * S.L * Cs * ((S.L : ℝ) ^ (3 * jj y') * F) := by unfold M0; ring
  have hKh : 0 ≤ Khb S N δ₁ Cs CN α₁ β := by
    obtain ⟨hC2, -, -⟩ := consts_nonneg S hδ.le hcs hCN hα0
    have hKb : 0 ≤ Ksfb CN β := by
      unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; positivity
    have hCTh : 0 ≤ CTh S δ₁ Cs := by
      unfold CTh CF; have : 0 ≤ (S.toContSeq).c1 (1 / 2) δ₁ := by unfold Summation.ContSeq.c1; positivity
      positivity
    have hcg : 0 ≤ Cd S δ₁ Cs CN + 24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ₁ Cs CN := by
      have hKb2 : 0 ≤ Ksfb CN (1 / 2) := by
        unfold Ksfb; have := KH_ge (1 / 2) (by norm_num); have := KD_ge (1 / 2) (by norm_num) (by norm_num)
        positivity
      unfold Cd; positivity
    unfold Khb; positivity
  set E := Real.exp (-phiY S δ₁ y' y)
  have hE : E = Real.exp (-(δ₁ * S.dF y y')) := rfl
  have hr : 0 ≤ ((S.L : ℝ) ^ kk / (S.L : ℝ) ^ jj y) ^ β := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hr
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [hM0]
  have key : ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * E * (16 * S.L * Cs * ((S.L : ℝ) ^ (3 * jj y') * F)) ≤
      16 * (S.L : ℝ) ^ 4 * Cs * (S.L : ℝ) ^ jj y * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * F := by
    rw [hE]
    calc ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * Real.exp (-(δ₁ * S.dF y y')) * (16 * S.L * Cs * ((S.L : ℝ) ^ (3 * jj y') * F))
        = 16 * S.L * Cs * F * (((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * (S.L : ℝ) ^ (3 * jj y') *
          Real.exp (-(δ₁ * S.dF y y'))) := by ring
      _ ≤ 16 * S.L * Cs * F * ((S.L : ℝ) ^ 3 * (S.L : ℝ) ^ jj y * Real.exp (-(7 / 8 * δ₁ * S.dF y y'))) := by
          gcongr
      _ = _ := by ring
  exact mul_le_mul_of_nonneg_left key hKh

end VecHypD

namespace VecHypD

variable {S} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
  {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {W : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {QOp : Module.End ℂ (Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)}
  {ΩD : Set (Site (SequenceAverages.N0 S))} {α₁ η δ0 δ₁ c CN : ℝ}
  (V : VecHypD S hG X W QOp ΩD α₁ η δ0 δ₁ c CN)
include V

set_option maxHeartbeats 3200000 in
/-- **`eq:propagator-second-holder` for `∇^*GD^*_𝐔`** in the fine model, componentwise: for `K` supported in
`Δ̃(y')` with `|K_μ| ≤ Γ` and the modulus `Λ_m` of its components at the exponent `β` and the scale `j'`,
`‖ζD_{𝐔,ν}v_{k₀}‖^{(k)}_β ≤ (a_k/a_j)^β(Z_β + Z_∞)√NK₂e^{-(7/8)δ₁d(y, y')}(Λ_m + Γ)`. -/
theorem holder_second_bw_K_dir {y' : Site NF} (hy' : y' ∈ detB S.toDomSeq) {K : Fin 4 → Fin 4 → Site NF → Mat}
    {Γ Λm : ℝ} (hΓ : 0 ≤ Γ) (hΛm : 0 ≤ Λm) (hKs : ∀ μ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → K μ k x = 0)
    (hKb : ∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2)
    {v : Fin 4 → Site NF → Mat} (hv : SequenceOperators.piF1 hG ΩD v = v)
    (hT : SequenceOperators.piF1 hG ΩD (TUD S hG X W ΩD QOp v) = SequenceOperators.piF1 hG ΩD (0 + DsU S X K))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hmod : ∀ μ k (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
      hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β)
    {y : Site NF} (k0 : Fin 4) (ν : Fin 4) (ζ : Site NF → ℝ) {Zβ Zi : ℝ}
    (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hζs : ∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β)
    {kk : ℕ} (hjk : jj y ≤ kk) :
    Transports.holderNorm S.L kk SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dbw 1 (cfgX X) ν (v k0) x) ≤
      (2 + 8 * α₁ * (S.L : ℝ) ^ 2) * (((S.L : ℝ) ^ kk / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
        (Real.sqrt N * (K2g S δ₁ (CsV S N δ0 α₁ c) CN α₁ β * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
          (Λm + Γ))))) := by
  have Hb := V.sfbHyp_dir hy' le_rfl hΓ (fun k x _ => rfl) hKs (fun x => by simp [nsq, hs2, ntr]) hKb hv hT
  have hgm : ∀ k μ (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
      hs (piProj hG (K μ k a) - piProj hG (K μ k b)) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β := by
    intro k μ a b hab
    have e : piProj hG (K μ k a) - piProj hG (K μ k b) = piProj hG (K μ k a - K μ k b) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, proj_add, ← neg_one_smul ℂ (K μ k b), proj_smul, neg_one_smul]
    rw [e]; exact (hs_proj_le hG _).trans (hmod μ k a b hab)
  have hsec := Hb.holder_second_bw hβ0 hβ1 hΛm hgm k0 ν ζ hZβ hZi hζs hζb hζm hjk
  refine hsec.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by have := V.H.hα0; positivity)
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hδ := V.hδ₁0
  have hss := scale_shift_exp0 S hδ V.hRMs₁ y y'
  set Cs := CsV S N δ0 α₁ c
  have hcs : 0 ≤ Cs := le_trans zero_le_one V.CsV_ge_one
  have hCN := V.hCN
  have hα0 := V.H.hα0
  have hM0 : M0 S Cs y' 0 Γ = 16 * S.L * Cs * ((S.L : ℝ) ^ (2 * jj y') * Γ) := by unfold M0; ring
  obtain ⟨hC2, -, -⟩ := consts_nonneg S hδ.le hcs hCN hα0
  have hβ' : 0 < min β (1 / 2) := lt_min hβ0 (by norm_num)
  have hKb : 0 ≤ Ksfb CN β := by
    unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; positivity
  have hKb' : 0 ≤ Ksfb CN (min β (1 / 2)) := by
    unfold Ksfb; have := KH_ge (min β (1 / 2)) (by have := min_le_right β (1 / 2); linarith)
    have := KD_ge (min β (1 / 2)) hβ' (by have := min_le_right β (1 / 2); linarith); positivity
  have hCTh : 0 ≤ CTh S δ₁ Cs := by
    unfold CTh CF; have : 0 ≤ (S.toContSeq).c1 (1 / 2) δ₁ := by unfold Summation.ContSeq.c1; positivity
    positivity
  set E := Real.exp (-phiY S δ₁ y' y)
  have hE : E = Real.exp (-(δ₁ * S.dF y y')) := rfl
  set E7 := Real.exp (-(7 / 8 * δ₁ * S.dF y y'))
  have hE7 : E ≤ E7 := by
    rw [hE]; exact Real.exp_le_exp.2 (by have := S.dF_nonneg y y'; nlinarith)
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hE70 : 0 ≤ E7 := (Real.exp_pos _).le
  have hr : 0 ≤ ((S.L : ℝ) ^ kk / (S.L : ℝ) ^ jj y) ^ β := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hr
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [hM0]
  set A1 := 3 * (S.L : ℝ) ^ 4 + Ksfb CN (min β (1 / 2)) * CTh S δ₁ Cs + 24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ₁ Cs CN
  set A2 := Ksfb CN β * CTh S δ₁ Cs * (1 + 6 * α₁ * S.L) + 16 * α₁ * (S.L : ℝ) ^ 4 * C2 S δ₁ Cs CN *
    Real.exp (8 * S.L * δ₁)
  set Kb' := Ksfb CN (min β (1 / 2))
  set Kb := Ksfb CN β
  set Mt := ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * E * (16 * S.L * Cs * ((S.L : ℝ) ^ (2 * jj y') * Γ))
  have hA1 : 0 ≤ A1 := by positivity
  have hA2 : 0 ≤ A2 := by positivity
  have hkey : Mt ≤ 16 * (S.L : ℝ) ^ 3 * Cs * ((Λm + Γ) * E7) := by
    have h1 : Mt = 16 * S.L * Cs * Γ * (((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * (S.L : ℝ) ^ (2 * jj y') *
        Real.exp (-(δ₁ * S.dF y y'))) := by simp only [Mt, hE]; ring
    rw [h1]
    calc 16 * S.L * Cs * Γ * (((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * (S.L : ℝ) ^ (2 * jj y') * Real.exp (-(δ₁ * S.dF y y')))
        ≤ 16 * S.L * Cs * Γ * ((S.L : ℝ) ^ 2 * E7) := by gcongr
      _ = 16 * (S.L : ℝ) ^ 3 * Cs * (Γ * E7) := by ring
      _ ≤ 16 * (S.L : ℝ) ^ 3 * Cs * ((Λm + Γ) * E7) := by gcongr; linarith
  have hΓE : (Λm + 2 * Γ) * E ≤ 2 * ((Λm + Γ) * E7) := by
    calc (Λm + 2 * Γ) * E ≤ 2 * (Λm + Γ) * E7 := mul_le_mul (by linarith) hE7 hE0 (by positivity)
      _ = _ := by ring
  have hN0 : (0 : ℝ) ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hc1 : 0 ≤ A1 * (S.L : ℝ) ^ 2 * Real.exp (8 * S.L * δ₁) := by positivity
  have hc2 : 0 ≤ 4 * Kb' * S.L * Real.exp S.L * Real.exp (8 * S.L * δ₁) := by positivity
  have hc3 : 0 ≤ 4 * Kb * (S.L : ℝ) ^ 2 * Real.exp S.L := by positivity
  have hL2 : (0 : ℝ) ≤ 2 + 2 * S.L := by positivity
  calc _ = Real.sqrt N * ((2 + 2 * S.L) * (A1 * (S.L : ℝ) ^ 2 * Real.exp (8 * S.L * δ₁) * Mt +
          4 * Kb' * S.L * Real.exp S.L * Real.exp (8 * S.L * δ₁) * ((Λm + 2 * Γ) * E)) + A2 * Mt +
          4 * Kb * (S.L : ℝ) ^ 2 * Real.exp S.L * ((Λm + 2 * Γ) * E)) := by
        simp only [Mt]; push_cast; ring
    _ ≤ Real.sqrt N * ((2 + 2 * S.L) * (A1 * (S.L : ℝ) ^ 2 * Real.exp (8 * S.L * δ₁) *
            (16 * (S.L : ℝ) ^ 3 * Cs * ((Λm + Γ) * E7)) +
          4 * Kb' * S.L * Real.exp S.L * Real.exp (8 * S.L * δ₁) * (2 * ((Λm + Γ) * E7))) +
          A2 * (16 * (S.L : ℝ) ^ 3 * Cs * ((Λm + Γ) * E7)) +
          4 * Kb * (S.L : ℝ) ^ 2 * Real.exp S.L * (2 * ((Λm + Γ) * E7))) := by gcongr
    _ = _ := by simp only [K2g, A1, A2, Kb, Kb']; ring

end VecHypD

namespace VecHypD

variable {S} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
  {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {W : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {QOp : Module.End ℂ (Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)}
  {ΩD : Set (Site (SequenceAverages.N0 S))} {α₁ η δ0 δ₁ c CN : ℝ}
  (V : VecHypD S hG X W QOp ΩD α₁ η δ0 δ₁ c CN)
include V

set_option maxHeartbeats 1600000 in
/-- **`eq:propagator-holder` for `∇G`** in the fine model, componentwise: for `J` supported in `Δ̃(y')` with
`|J| ≤ F`, `‖ζD_{𝐔,ν}v_{k₀}‖^{(k)}_β ≤ (a_k/a_j)^β(Z_β + Z_∞)K_h·16L⁴C_*a_je^{-(7/8)δ₁d(y, y')}F`. -/
theorem holder_grad_K_dir {y' : Site NF} (hy' : y' ∈ detB S.toDomSeq) {J : Fin 4 → Site NF → Mat} {F : ℝ}
    (hF : 0 ≤ F) (hJs : ∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → J k x = 0)
    (hJb : ∀ x, nsq (fun k => J k x) ≤ F ^ 2)
    {v : Fin 4 → Site NF → Mat} (hv : SequenceOperators.piF1 hG ΩD v = v)
    (hT : SequenceOperators.piF1 hG ΩD (TUD S hG X W ΩD QOp v) = SequenceOperators.piF1 hG ΩD (J + DsU S X 0))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {y : Site NF} (k0 : Fin 4) (ν : Fin 4) (ζ : Site NF → ℝ) {Zβ Zi : ℝ}
    (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hζs : ∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β)
    {kk : ℕ} (hjk : jj y ≤ kk) :
    Transports.holderNorm S.L kk SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dfw 1 (cfgX X) ν (v k0) x) ≤
      ((S.L : ℝ) ^ kk / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
        (Kh S N δ₁ (CsV S N δ0 α₁ c) CN α₁ β * (16 * (S.L : ℝ) ^ 4 * CsV S N δ0 α₁ c * (S.L : ℝ) ^ jj y *
          Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * F))) := by
  have Hb := V.sfbHyp_dir hy' hF le_rfl hJs (fun μ k x _ => rfl) hJb (fun μ x => by simp [nsq, hs2, ntr]) hv hT
  have hgrad := Hb.holder_grad (fun k μ x => V.proj_zero') hβ0 hβ1 k0 ν ζ hZβ hZi hζs hζb hζm hjk
  refine hgrad.trans ?_
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hδ := V.hδ₁0
  have hss := scale_shift_exp S hδ V.hRMs₁ y y'
  set Cs := CsV S N δ0 α₁ c
  have hcs : 0 ≤ Cs := le_trans zero_le_one V.CsV_ge_one
  have hCN := V.hCN
  have hα0 := V.H.hα0
  have hM0 : M0 S Cs y' F 0 = 16 * S.L * Cs * ((S.L : ℝ) ^ (3 * jj y') * F) := by unfold M0; ring
  have hKh : 0 ≤ Kh S N δ₁ Cs CN α₁ β := by
    obtain ⟨hC2, -, -⟩ := consts_nonneg S hδ.le hcs hCN hα0
    have hKb : 0 ≤ Ksfb CN β := by
      unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; positivity
    have hCTh : 0 ≤ CTh S δ₁ Cs := by
      unfold CTh CF; have : 0 ≤ (S.toContSeq).c1 (1 / 2) δ₁ := by unfold Summation.ContSeq.c1; positivity
      positivity
    have hcg : 0 ≤ Cd S δ₁ Cs CN + 24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ₁ Cs CN := by
      have hKb2 : 0 ≤ Ksfb CN (1 / 2) := by
        unfold Ksfb; have := KH_ge (1 / 2) (by norm_num); have := KD_ge (1 / 2) (by norm_num) (by norm_num)
        positivity
      unfold Cd; positivity
    unfold Kh; positivity
  set E := Real.exp (-phiY S δ₁ y' y)
  have hE : E = Real.exp (-(δ₁ * S.dF y y')) := rfl
  have hr : 0 ≤ ((S.L : ℝ) ^ kk / (S.L : ℝ) ^ jj y) ^ β := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hr
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [hM0]
  have key : ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * E * (16 * S.L * Cs * ((S.L : ℝ) ^ (3 * jj y') * F)) ≤
      16 * (S.L : ℝ) ^ 4 * Cs * (S.L : ℝ) ^ jj y * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * F := by
    rw [hE]
    calc ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * Real.exp (-(δ₁ * S.dF y y')) * (16 * S.L * Cs * ((S.L : ℝ) ^ (3 * jj y') * F))
        = 16 * S.L * Cs * F * (((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * (S.L : ℝ) ^ (3 * jj y') *
          Real.exp (-(δ₁ * S.dF y y'))) := by ring
      _ ≤ 16 * S.L * Cs * F * ((S.L : ℝ) ^ 3 * (S.L : ℝ) ^ jj y * Real.exp (-(7 / 8 * δ₁ * S.dF y y'))) := by
          gcongr
      _ = _ := by ring
  calc _ = Kh S N δ₁ Cs CN α₁ β * (((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * E * (16 * S.L * Cs * ((S.L : ℝ) ^ (3 * jj y') * F))) := by
        unfold Kh; ring
    _ ≤ Kh S N δ₁ Cs CN α₁ β *
        (16 * (S.L : ℝ) ^ 4 * Cs * (S.L : ℝ) ^ jj y * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * F) :=
        mul_le_mul_of_nonneg_left key hKh

end VecHypD

namespace VecHypD

variable {S} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
  {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {W : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {QOp : Module.End ℂ (Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)}
  {ΩD : Set (Site (SequenceAverages.N0 S))} {α₁ η δ0 δ₁ c CN : ℝ}
  (V : VecHypD S hG X W QOp ΩD α₁ η δ0 δ₁ c CN)
include V

set_option maxHeartbeats 1600000 in
/-- **`eq:propagator-holder` for `GD^*_𝐔`** in the fine model, componentwise: for `K` supported in `Δ̃(y')` with
`|K_μ| ≤ Γ`, `‖ζv_{k₀}‖^{(k)}_β ≤ (a_k/a_j)^β(Z_β + Z_∞)K_v·16L³C_*a_je^{-(7/8)δ₁d(y, y')}Γ`. -/
theorem holder_Dstar_K_dir {y' : Site NF} (hy' : y' ∈ detB S.toDomSeq) {K : Fin 4 → Fin 4 → Site NF → Mat} {Γ : ℝ}
    (hΓ : 0 ≤ Γ) (hKs : ∀ μ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → K μ k x = 0)
    (hKb : ∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2)
    {v : Fin 4 → Site NF → Mat} (hv : SequenceOperators.piF1 hG ΩD v = v)
    (hT : SequenceOperators.piF1 hG ΩD (TUD S hG X W ΩD QOp v) = SequenceOperators.piF1 hG ΩD (0 + DsU S X K))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {y : Site NF} (k0 : Fin 4) (ζ : Site NF → ℝ) {Zβ Zi : ℝ}
    (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hζs : ∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β)
    {kk : ℕ} (hjk : jj y ≤ kk) :
    Transports.holderNorm S.L kk SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • v k0 x) ≤
      ((S.L : ℝ) ^ kk / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
        (Kv S N δ₁ (CsV S N δ0 α₁ c) CN β * (16 * (S.L : ℝ) ^ 3 * CsV S N δ0 α₁ c) * (S.L : ℝ) ^ jj y *
          Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * Γ)) := by
  have Hb := V.sfbHyp_dir hy' le_rfl hΓ (fun k x _ => rfl) hKs (fun x => by simp [nsq, hs2, ntr]) hKb hv hT
  have hval := Hb.holder_val hβ0 hβ1 k0 ζ hZβ hZi hζs hζb hζm hjk
  refine hval.trans ?_
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hδ := V.hδ₁0
  have hss := scale_shift_exp2 S hδ V.hRMs₁ y y'
  set Cs := CsV S N δ0 α₁ c
  have hcs : 0 ≤ Cs := le_trans zero_le_one V.CsV_ge_one
  have hCN := V.hCN
  have hM0 : M0 S Cs y' 0 Γ = 16 * S.L * Cs * ((S.L : ℝ) ^ (2 * jj y') * Γ) := by unfold M0; ring
  have hKv : 0 ≤ Kv S N δ₁ Cs CN β := by
    obtain ⟨hC2, -, -⟩ := consts_nonneg S hδ.le hcs hCN V.H.hα0
    have hKb : 0 ≤ Ksfb CN β := by
      unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; positivity
    have hCTh : 0 ≤ CTh S δ₁ Cs := by
      unfold CTh CF; have : 0 ≤ (S.toContSeq).c1 (1 / 2) δ₁ := by unfold Summation.ContSeq.c1; positivity
      positivity
    unfold Kv; positivity
  set E := Real.exp (-phiY S δ₁ y' y)
  have hE : E = Real.exp (-(δ₁ * S.dF y y')) := rfl
  have hr : 0 ≤ ((S.L : ℝ) ^ kk / (S.L : ℝ) ^ jj y) ^ β := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hr
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [hM0]
  have key : ((S.L : ℝ) ^ jj y)⁻¹ * E * (16 * S.L * Cs * ((S.L : ℝ) ^ (2 * jj y') * Γ)) ≤
      16 * (S.L : ℝ) ^ 3 * Cs * (S.L : ℝ) ^ jj y * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * Γ := by
    rw [hE]
    calc ((S.L : ℝ) ^ jj y)⁻¹ * Real.exp (-(δ₁ * S.dF y y')) * (16 * S.L * Cs * ((S.L : ℝ) ^ (2 * jj y') * Γ))
        = 16 * S.L * Cs * Γ * (((S.L : ℝ) ^ jj y)⁻¹ * (S.L : ℝ) ^ (2 * jj y') *
          Real.exp (-(δ₁ * S.dF y y'))) := by ring
      _ ≤ 16 * S.L * Cs * Γ * ((S.L : ℝ) ^ 2 * (S.L : ℝ) ^ jj y * Real.exp (-(7 / 8 * δ₁ * S.dF y y'))) := by
          gcongr
      _ = _ := by ring
  calc _ = Kv S N δ₁ Cs CN β * (((S.L : ℝ) ^ jj y)⁻¹ * E * (16 * S.L * Cs * ((S.L : ℝ) ^ (2 * jj y') * Γ))) := by
        unfold Kv; ring
    _ ≤ Kv S N δ₁ Cs CN β *
        (16 * (S.L : ℝ) ^ 3 * Cs * (S.L : ℝ) ^ jj y * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * Γ) :=
        mul_le_mul_of_nonneg_left key hKv
    _ = _ := by ring

end VecHypD

namespace VecHypD

variable {S} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
  {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {W : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {QOp : Module.End ℂ (Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)}
  {ΩD : Set (Site (SequenceAverages.N0 S))} {α₁ η δ0 δ₁ c CN : ℝ}
  (V : VecHypD S hG X W QOp ΩD α₁ η δ0 δ₁ c CN)
include V

set_option maxHeartbeats 3200000 in
/-- **`eq:propagator-second-holder` for `∇GD^*_𝐔`** in the fine model, componentwise: for `K` supported in
`Δ̃(y')` with `|K_μ| ≤ Γ` and the modulus `Λ_m` of its components at the exponent `β` and the scale `j'`,
`‖ζD_{𝐔,ν}v_{k₀}‖^{(k)}_β ≤ (a_k/a_j)^β(Z_β + Z_∞)√NK₂e^{-(7/8)δ₁d(y, y')}(Λ_m + Γ)`. -/
theorem holder_second_K_dir {y' : Site NF} (hy' : y' ∈ detB S.toDomSeq) {K : Fin 4 → Fin 4 → Site NF → Mat}
    {Γ Λm : ℝ} (hΓ : 0 ≤ Γ) (hΛm : 0 ≤ Λm) (hKs : ∀ μ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → K μ k x = 0)
    (hKb : ∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2)
    {v : Fin 4 → Site NF → Mat} (hv : SequenceOperators.piF1 hG ΩD v = v)
    (hT : SequenceOperators.piF1 hG ΩD (TUD S hG X W ΩD QOp v) = SequenceOperators.piF1 hG ΩD (0 + DsU S X K))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hmod : ∀ μ k (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
      hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β)
    {y : Site NF} (k0 : Fin 4) (ν : Fin 4) (ζ : Site NF → ℝ) {Zβ Zi : ℝ}
    (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hζs : ∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β)
    {kk : ℕ} (hjk : jj y ≤ kk) :
    Transports.holderNorm S.L kk SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dfw 1 (cfgX X) ν (v k0) x) ≤
      ((S.L : ℝ) ^ kk / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
        (Real.sqrt N * (K2g S δ₁ (CsV S N δ0 α₁ c) CN α₁ β * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
          (Λm + Γ)))) := by
  have Hb := V.sfbHyp_dir hy' le_rfl hΓ (fun k x _ => rfl) hKs (fun x => by simp [nsq, hs2, ntr]) hKb hv hT
  have hgm : ∀ k μ (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
      hs (piProj hG (K μ k a) - piProj hG (K μ k b)) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β := by
    intro k μ a b hab
    have e : piProj hG (K μ k a) - piProj hG (K μ k b) = piProj hG (K μ k a - K μ k b) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, proj_add, ← neg_one_smul ℂ (K μ k b), proj_smul, neg_one_smul]
    rw [e]; exact (hs_proj_le hG _).trans (hmod μ k a b hab)
  have hsec := Hb.holder_second hβ0 hβ1 hΛm hgm k0 ν ζ hZβ hZi hζs hζb hζm hjk
  refine hsec.trans ?_
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hδ := V.hδ₁0
  have hss := scale_shift_exp0 S hδ V.hRMs₁ y y'
  set Cs := CsV S N δ0 α₁ c
  have hcs : 0 ≤ Cs := le_trans zero_le_one V.CsV_ge_one
  have hCN := V.hCN
  have hα0 := V.H.hα0
  have hM0 : M0 S Cs y' 0 Γ = 16 * S.L * Cs * ((S.L : ℝ) ^ (2 * jj y') * Γ) := by unfold M0; ring
  obtain ⟨hC2, -, -⟩ := consts_nonneg S hδ.le hcs hCN hα0
  have hβ' : 0 < min β (1 / 2) := lt_min hβ0 (by norm_num)
  have hKb : 0 ≤ Ksfb CN β := by
    unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; positivity
  have hKb' : 0 ≤ Ksfb CN (min β (1 / 2)) := by
    unfold Ksfb; have := KH_ge (min β (1 / 2)) (by have := min_le_right β (1 / 2); linarith)
    have := KD_ge (min β (1 / 2)) hβ' (by have := min_le_right β (1 / 2); linarith); positivity
  have hCTh : 0 ≤ CTh S δ₁ Cs := by
    unfold CTh CF; have : 0 ≤ (S.toContSeq).c1 (1 / 2) δ₁ := by unfold Summation.ContSeq.c1; positivity
    positivity
  set E := Real.exp (-phiY S δ₁ y' y)
  have hE : E = Real.exp (-(δ₁ * S.dF y y')) := rfl
  set E7 := Real.exp (-(7 / 8 * δ₁ * S.dF y y'))
  have hE7 : E ≤ E7 := by
    rw [hE]; exact Real.exp_le_exp.2 (by have := S.dF_nonneg y y'; nlinarith)
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hE70 : 0 ≤ E7 := (Real.exp_pos _).le
  have hr : 0 ≤ ((S.L : ℝ) ^ kk / (S.L : ℝ) ^ jj y) ^ β := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hr
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [hM0]
  set A1 := 3 * (S.L : ℝ) ^ 4 + Ksfb CN (min β (1 / 2)) * CTh S δ₁ Cs + 24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ₁ Cs CN
  set A2 := Ksfb CN β * CTh S δ₁ Cs * (1 + 6 * α₁ * S.L) + 16 * α₁ * (S.L : ℝ) ^ 4 * C2 S δ₁ Cs CN *
    Real.exp (8 * S.L * δ₁)
  set Kb' := Ksfb CN (min β (1 / 2))
  set Kb := Ksfb CN β
  set Mt := ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * E * (16 * S.L * Cs * ((S.L : ℝ) ^ (2 * jj y') * Γ))
  have hA1 : 0 ≤ A1 := by positivity
  have hA2 : 0 ≤ A2 := by positivity
  have hkey : Mt ≤ 16 * (S.L : ℝ) ^ 3 * Cs * ((Λm + Γ) * E7) := by
    have h1 : Mt = 16 * S.L * Cs * Γ * (((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * (S.L : ℝ) ^ (2 * jj y') *
        Real.exp (-(δ₁ * S.dF y y'))) := by simp only [Mt, hE]; ring
    rw [h1]
    calc 16 * S.L * Cs * Γ * (((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * (S.L : ℝ) ^ (2 * jj y') * Real.exp (-(δ₁ * S.dF y y')))
        ≤ 16 * S.L * Cs * Γ * ((S.L : ℝ) ^ 2 * E7) := by gcongr
      _ = 16 * (S.L : ℝ) ^ 3 * Cs * (Γ * E7) := by ring
      _ ≤ 16 * (S.L : ℝ) ^ 3 * Cs * ((Λm + Γ) * E7) := by gcongr; linarith
  have hΓE : (Λm + 2 * Γ) * E ≤ 2 * ((Λm + Γ) * E7) := by
    calc (Λm + 2 * Γ) * E ≤ 2 * (Λm + Γ) * E7 := mul_le_mul (by linarith) hE7 hE0 (by positivity)
      _ = _ := by ring
  have hN0 : (0 : ℝ) ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hc1 : 0 ≤ A1 * (S.L : ℝ) ^ 2 * Real.exp (8 * S.L * δ₁) := by positivity
  have hc2 : 0 ≤ 4 * Kb' * S.L * Real.exp S.L * Real.exp (8 * S.L * δ₁) := by positivity
  have hc3 : 0 ≤ 4 * Kb * (S.L : ℝ) ^ 2 * Real.exp S.L := by positivity
  have hL2 : (0 : ℝ) ≤ 2 + 2 * S.L := by positivity
  calc _ = Real.sqrt N * ((2 + 2 * S.L) * (A1 * (S.L : ℝ) ^ 2 * Real.exp (8 * S.L * δ₁) * Mt +
          4 * Kb' * S.L * Real.exp S.L * Real.exp (8 * S.L * δ₁) * ((Λm + 2 * Γ) * E)) + A2 * Mt +
          4 * Kb * (S.L : ℝ) ^ 2 * Real.exp S.L * ((Λm + 2 * Γ) * E)) := by
        simp only [Mt]; push_cast; ring
    _ ≤ Real.sqrt N * ((2 + 2 * S.L) * (A1 * (S.L : ℝ) ^ 2 * Real.exp (8 * S.L * δ₁) *
            (16 * (S.L : ℝ) ^ 3 * Cs * ((Λm + Γ) * E7)) +
          4 * Kb' * S.L * Real.exp S.L * Real.exp (8 * S.L * δ₁) * (2 * ((Λm + Γ) * E7))) +
          A2 * (16 * (S.L : ℝ) ^ 3 * Cs * ((Λm + Γ) * E7)) +
          4 * Kb * (S.L : ℝ) ^ 2 * Real.exp S.L * (2 * ((Λm + Γ) * E7))) := by gcongr
    _ = _ := by simp only [K2g, A1, A2, Kb, Kb']; ring

end VecHypD

/-- **The transfer of a Hölder bound of `∇v` to the concrete `G`**: if every solution `v` of the projected
equation `π₁T(𝐔)v = π₁(J + D^*_𝐔K)` satisfies `‖ζD_{𝐔,ν}v_{k₀}‖_β ≤ B` (differences at the spacing `1`), then
`‖ζD_{𝐔,ν}(G(J + D^*_𝐔K))_{k₀}‖_β ≤ a₀B` with the forward difference at the spacing `a₀`. -/
theorem Gs_holder_transfer_dir {ΩD : Set (Site (SequenceAverages.N0 S))} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Fin 4 → Site NF → Mat}
    {T : Module.End ℂ (Fin 4 → Site NF → Mat)} (hU : IsUnit (ckern (SequenceOperators.piF1 hG ΩD) T))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (SequenceOperators.piF1 hG ΩD) T)
    (J : Fin 4 → Site NF → Mat) (K : Fin 4 → Fin 4 → Site NF → Mat) {L kk : ℕ} {β B : ℝ} (k0 ν : Fin 4)
    (ζ : Site NF → ℝ)
    (hB : ∀ v, SequenceOperators.piF1 hG ΩD v = v → SequenceOperators.piF1 hG ΩD (T v) = SequenceOperators.piF1 hG ΩD (J + DsU S X K) →
      Transports.holderNorm L kk SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dfw 1 (cfgX X) ν (v k0) x) ≤ B) :
    Transports.holderNorm L kk SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
        Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
          (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
            (J + DsU S X K) k0) x) ≤ SequenceAverages.a0 S * B := by
  have ha0 := SequenceAverages.a0_pos S
  have key := Gs_decay_dir S hG X T ha hGs J K
    (fun v => Transports.holderNorm L kk SmallPlaquettes.triv β
      (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dfw 1 (cfgX X) ν (v k0) x) ≤ B) ⟨hU, hB⟩
  beta_reduce at key
  have hD : ∀ (a : ℂ) (f : Site NF → Mat) z, Dfw 1 (cfgX X) ν (a • f) z = a • Dfw 1 (cfgX X) ν f z := fun a f z => by
    simp only [Dfw, Pi.smul_apply, Ad_smul, inv_one, one_smul, smul_sub]
  set Gv := GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
    (J + DsU S X K)
  have e : ∀ x, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (Gv k0) x =
      ((SequenceAverages.a0 S : ℝ) : ℂ) • Dfw 1 (cfgX X) ν ((((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ • Gv) k0) x :=
    fun x => by
    have e1 : Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (Gv k0) x =
        (((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • Dfw 1 (cfgX X) ν (Gv k0) x := by rw [Dfw_scale]; rfl
    rw [e1, Pi.smul_apply, hD, smul_smul]
    congr 1; field_simp
  simp only [e]
  refine (holderNorm_smul_c S _ ζ _).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]
  exact mul_le_mul_of_nonneg_left key ha0.le

/-- **The transfer of a Hölder bound of `v` to the concrete `G`**: `‖ζ(G(J + D^*_𝐔K))_{k₀}‖_β ≤ a₀²B`. -/
theorem Gs_holder_transfer_val_dir {ΩD : Set (Site (SequenceAverages.N0 S))} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Fin 4 → Site NF → Mat}
    {T : Module.End ℂ (Fin 4 → Site NF → Mat)} (hU : IsUnit (ckern (SequenceOperators.piF1 hG ΩD) T))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (SequenceOperators.piF1 hG ΩD) T)
    (J : Fin 4 → Site NF → Mat) (K : Fin 4 → Fin 4 → Site NF → Mat) {L kk : ℕ} {β B : ℝ} (k0 : Fin 4)
    (ζ : Site NF → ℝ)
    (hB : ∀ v, SequenceOperators.piF1 hG ΩD v = v → SequenceOperators.piF1 hG ΩD (T v) = SequenceOperators.piF1 hG ΩD (J + DsU S X K) →
      Transports.holderNorm L kk SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • v k0 x) ≤ B) :
    Transports.holderNorm L kk SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
        GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
          (J + DsU S X K) k0 x) ≤ SequenceAverages.a0 S ^ 2 * B := by
  have ha0 := SequenceAverages.a0_pos S
  have key := Gs_decay_dir S hG X T ha hGs J K
    (fun v => Transports.holderNorm L kk SmallPlaquettes.triv β
      (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • v k0 x) ≤ B) ⟨hU, hB⟩
  beta_reduce at key
  set Gv := GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
    (J + DsU S X K)
  have ha2 : ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) ≠ 0 := pow_ne_zero 2 ha
  have e : ∀ x, Gv k0 x = ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) •
      ((((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ • Gv) k0 x) := fun x => by
    rw [Pi.smul_apply, Pi.smul_apply, smul_smul, mul_inv_cancel₀ ha2, one_smul]
  simp only [e]
  refine (holderNorm_smul_c S _ ζ _).trans ?_
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg ha0.le]
  exact mul_le_mul_of_nonneg_left key (by positivity)


/-- **The transfer of a Hölder bound of `∇^*v` to the concrete `G`**: if every solution `v` of the projected
equation `π₁T(𝐔)v = π₁(J + D^*_𝐔K)` satisfies `‖ζD^*_{𝐔,ν}v_{k₀}‖_β ≤ B` (differences at the spacing `1`), then
`‖ζD^*_{𝐔,ν}(G(J + D^*_𝐔K))_{k₀}‖_β ≤ a₀B` with the backward difference at the spacing `a₀`. -/
theorem Gs_holder_transfer_bw_dir {ΩD : Set (Site (SequenceAverages.N0 S))} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Fin 4 → Site NF → Mat}
    {T : Module.End ℂ (Fin 4 → Site NF → Mat)} (hU : IsUnit (ckern (SequenceOperators.piF1 hG ΩD) T))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (SequenceOperators.piF1 hG ΩD) T)
    (J : Fin 4 → Site NF → Mat) (K : Fin 4 → Fin 4 → Site NF → Mat) {L kk : ℕ} {β B : ℝ} (k0 ν : Fin 4)
    (ζ : Site NF → ℝ)
    (hB : ∀ v, SequenceOperators.piF1 hG ΩD v = v → SequenceOperators.piF1 hG ΩD (T v) = SequenceOperators.piF1 hG ΩD (J + DsU S X K) →
      Transports.holderNorm L kk SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dbw 1 (cfgX X) ν (v k0) x) ≤ B) :
    Transports.holderNorm L kk SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
        Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
          (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
            (J + DsU S X K) k0) x) ≤ SequenceAverages.a0 S * B := by
  have ha0 := SequenceAverages.a0_pos S
  have key := Gs_decay_dir S hG X T ha hGs J K
    (fun v => Transports.holderNorm L kk SmallPlaquettes.triv β
      (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dbw 1 (cfgX X) ν (v k0) x) ≤ B) ⟨hU, hB⟩
  beta_reduce at key
  have hD : ∀ (a : ℂ) (f : Site NF → Mat) z, Dbw 1 (cfgX X) ν (a • f) z = a • Dbw 1 (cfgX X) ν f z := fun a f z => by
    simp only [Dbw, Pi.smul_apply, Ad_smul, inv_one, one_smul, smul_sub]
  set Gv := GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
    (J + DsU S X K)
  have e : ∀ x, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (Gv k0) x =
      ((SequenceAverages.a0 S : ℝ) : ℂ) • Dbw 1 (cfgX X) ν ((((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ • Gv) k0) x :=
    fun x => by
    have e1 : Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (Gv k0) x =
        (((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • Dbw 1 (cfgX X) ν (Gv k0) x := by rw [Dbw_scale]; rfl
    rw [e1, Pi.smul_apply, hD, smul_smul]
    congr 1; field_simp
  simp only [e]
  refine (holderNorm_smul_c S _ ζ _).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]
  exact mul_le_mul_of_nonneg_left key ha0.le


/-- **`thm:small-field`(vi), first group, for `G`** at the concrete operator: for `J`, `K` supported in `Δ(y')`
and `h` supported in `Δ(y)`, `‖hG(J + D^*K)‖₂ ≤ a₀²a_je^{2δ₁}e^{-δ₁d}‖h‖_∞M₂` and
`‖h∇G(J + D^*K)‖₂ ≤ a₀²·3Le^{2δ₁}e^{-δ₁d}‖h‖_∞M₂`, `M₂ = C_*e^{2δ₁}(a_{j'}‖J‖₂ + ‖K‖₂)` (the differences at the
spacing `1`). -/
theorem Gs_l2_of_dir [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Fin 4 → Site NF → Mat}
    {α₁ η δ0 δ₁ c CN : ℝ} {ΩD : Set (Site NF)} (V : VecHypD S hG X (Wf S (cfgX X)) (QOpc S X) ΩD α₁ η δ0 δ₁ c CN)
    (hU : IsUnit (ckern (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X))))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X)))
    {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    {J : Fin 4 → Site NF → Mat} {K : Fin 4 → Fin 4 → Site NF → Mat}
    (hJs : ∀ k x, x ∉ Blk S.toDomSeq (jj y') y' → J k x = 0)
    (hKs : ∀ μ k x, x ∉ Blk S.toDomSeq (jj y') y' → K μ k x = 0)
    {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
    (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) :
    √(∑ x, h x ^ 2 * nsq fun k => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X)
        1 ΩD ha (J + DsU S X K) k x) ≤
      SequenceAverages.a0 S ^ 2 * ((S.L : ℝ) ^ jj y * Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y')) * Hh *
        (CsV S N δ0 α₁ c * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' * √(∑ x, nsq fun k => J k x) +
          √(∑ x, ∑ μ : Fin 4, nsq fun k => K μ k x)))) ∧
    √(∑ x, h x ^ 2 * ∑ ν : Fin 4, nsq fun k => Dfw 1 (cfgX X) ν (GsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha (J + DsU S X K) k) x) ≤
      SequenceAverages.a0 S ^ 2 * (3 * S.L * (Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y')) * Hh) *
        (CsV S N δ0 α₁ c * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' * √(∑ x, nsq fun k => J k x) +
          √(∑ x, ∑ μ : Fin 4, nsq fun k => K μ k x)))) := by
  have ha0 := SequenceAverages.a0_pos S
  have hCs := V.CsV_ge_one
  set MJ := √(∑ x, nsq fun k => J k x)
  set MK := √(∑ x, ∑ μ : Fin 4, nsq fun k => K μ k x)
  have hsuppΔ : ∀ x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → x ∉ Blk S.toDomSeq (jj y') y' :=
    fun x hx hm => absurd (dinf_lt_of_blk S hm) (not_lt.2 hx)
  have hJb : ∀ x, nsq (fun k => J k x) ≤ MJ ^ 2 := fun x => by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => nsq_nonneg _)]
    exact Finset.single_le_sum (f := fun x => nsq fun k => J k x) (fun _ _ => nsq_nonneg _) (Finset.mem_univ x)
  have hKb : ∀ μ x, nsq (fun k => K μ k x) ≤ MK ^ 2 := fun μ x => by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _)]
    calc nsq (fun k => K μ k x) ≤ ∑ μ' : Fin 4, nsq fun k => K μ' k x :=
          Finset.single_le_sum (f := fun μ' => nsq fun k => K μ' k x) (fun _ _ => nsq_nonneg _) (Finset.mem_univ μ)
      _ ≤ ∑ x', ∑ μ' : Fin 4, nsq fun k => K μ' k x' :=
          Finset.single_le_sum (f := fun x' => ∑ μ' : Fin 4, nsq fun k => K μ' k x')
            (fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _) (Finset.mem_univ x)
  -- the bound for the solutions `v` of the compressed equation
  have hprop : ∀ v, SequenceOperators.piF1 hG ΩD v = v → SequenceOperators.piF1 hG ΩD (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X) v) =
      SequenceOperators.piF1 hG ΩD (J + DsU S X K) →
      √(∑ x, h x ^ 2 * nsq fun k => v k x) ≤ (S.L : ℝ) ^ jj y * Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y')) *
          Hh * (CsV S N δ0 α₁ c * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' * MJ + MK)) ∧
        √(∑ x, h x ^ 2 * ∑ ν : Fin 4, nsq fun k => Dfw 1 (cfgX X) ν (v k) x) ≤
          3 * S.L * (Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y')) * Hh) *
            (CsV S N δ0 α₁ c * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' * MJ + MK)) := by
    intro v hv hT
    have Hb := V.sfbHyp_dir hy' (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (fun k x hx => hJs k x (hsuppΔ x hx))
      (fun μ k x hx => hKs μ k x (hsuppΔ x hx)) hJb hKb hv hT
    obtain ⟨b1, b2⟩ := Hb.l2_bounds hy (fun k x hx => by simp only [hJs k x hx]; exact V.proj_zero')
      (fun k μ x hx => by simp only [hKs μ k x hx]; exact V.proj_zero') hHh hhs hhb
    have hJ' : √(∑ x, nsq fun k => piProj hG (J k x)) ≤ MJ := Real.sqrt_le_sqrt (sum_nsq_proj_le S hG J)
    have hK' : √(∑ x, ∑ μ : Fin 4, nsq fun k => piProj hG (K μ k x)) ≤ MK :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun μ _ =>
        Finset.sum_le_sum fun k _ => by
          rw [← hs_sq, ← hs_sq]; exact pow_le_pow_left₀ (hs_nonneg _) (hs_proj_le hG _) 2)
    have hmono : CsV S N δ0 α₁ c * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' *
          √(∑ x, nsq fun k => piProj hG (J k x)) + √(∑ x, ∑ μ : Fin 4, nsq fun k => piProj hG (K μ k x))) ≤
        CsV S N δ0 α₁ c * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' * MJ + MK) := by
      have : (S.L : ℝ) ^ jj y' * √(∑ x, nsq fun k => piProj hG (J k x)) ≤ (S.L : ℝ) ^ jj y' * MJ :=
        mul_le_mul_of_nonneg_left hJ' (by positivity)
      have hp : 0 ≤ CsV S N δ0 α₁ c * Real.exp (2 * δ₁) := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith) hp
    exact ⟨b1.trans (mul_le_mul_of_nonneg_left hmono (by have := V.hδ₁0; positivity)),
      b2.trans (mul_le_mul_of_nonneg_left hmono (by have := V.hδ₁0; positivity))⟩
  have key := Gs_decay_dir S hG X _ ha hGs J K _ ⟨hU, hprop⟩
  obtain ⟨k1, k2⟩ := key
  simp only [Pi.smul_apply] at k1 k2
  have hD : ∀ (a : ℂ) (f : Site NF → Mat) ν x, Dfw 1 (cfgX X) ν (a • f) x = a • Dfw 1 (cfgX X) ν f x :=
    fun a f ν x => by simp only [Dfw, Pi.smul_apply, Ad_smul, inv_one, one_smul, smul_sub]
  simp only [hD] at k2
  have hns : ∀ (w : Fin 4 → Mat), (nsq fun k => ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ • w k) =
      ((SequenceAverages.a0 S ^ 2)⁻¹) ^ 2 * nsq w := fun w => by
    unfold nsq; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [RegularAverages.hs2_smul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha0.le]
  simp only [hns] at k1 k2
  have hpos : 0 < (SequenceAverages.a0 S ^ 2)⁻¹ := by positivity
  have hsc : ∀ (b : Site NF → ℝ), (∀ x, 0 ≤ b x) →
      √(∑ x, h x ^ 2 * (((SequenceAverages.a0 S ^ 2)⁻¹) ^ 2 * b x)) = (SequenceAverages.a0 S ^ 2)⁻¹ *
        √(∑ x, h x ^ 2 * b x) := fun b hb => by
    rw [show (∑ x, h x ^ 2 * (((SequenceAverages.a0 S ^ 2)⁻¹) ^ 2 * b x)) =
      ((SequenceAverages.a0 S ^ 2)⁻¹) ^ 2 * ∑ x, h x ^ 2 * b x by rw [Finset.mul_sum]; congr 1; funext x; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos.le]
  rw [hsc _ (fun _ => nsq_nonneg _), inv_mul_le_iff₀ (by positivity)] at k1
  have k2' : √(∑ x, h x ^ 2 * ∑ ν : Fin 4, (((SequenceAverages.a0 S ^ 2)⁻¹) ^ 2 * nsq fun k =>
      Dfw 1 (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
        (J + DsU S X K) k) x)) = (SequenceAverages.a0 S ^ 2)⁻¹ * √(∑ x, h x ^ 2 * ∑ ν : Fin 4, nsq fun k =>
      Dfw 1 (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
        (J + DsU S X K) k) x) := by
    rw [← hsc _ (fun _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _)]
    congr 1; refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Finset.mul_sum]
  rw [k2', inv_mul_le_iff₀ (by positivity)] at k2
  exact ⟨k1, k2⟩

set_option maxHeartbeats 1600000 in
/-- **`‖h∇∇GJ‖₂` at the concrete operator `G`** from `VecHyp`: for `J` supported in `Δ(y')` and `h` supported in
`Δ(y)`, `‖h∇∇GJ‖₂ ≤ ‖h‖_∞K₂^{L²}e^{-(7/8)δ₁d(y, y')}‖J‖₂`, the differences at the spacing `a₀`. -/
theorem Gs_l2_second_of_dir [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Fin 4 → Site NF → Mat}
    {α₁ η δ0 δ₁ c CN : ℝ} {ΩD : Set (Site NF)} (V : VecHypD S hG X (Wf S (cfgX X)) (QOpc S X) ΩD α₁ η δ0 δ₁ c CN)
    (hU : IsUnit (ckern (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X))))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X)))
    {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) {J : Fin 4 → Site NF → Mat}
    (hJs : ∀ k x, x ∉ Blk S.toDomSeq (jj y') y' → J k x = 0)
    {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
    (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) :
    √(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
        (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
          (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
            (J + DsU S X 0) k)) x) ≤
      Hh * (K2L S δ₁ (CsV S N δ0 α₁ c) CN * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
        √(∑ x, nsq fun k => J k x)) := by
  have hsuppΔ : ∀ x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → x ∉ Blk S.toDomSeq (jj y') y' :=
    fun x hx hm => absurd (dinf_lt_of_blk S hm) (not_lt.2 hx)
  have hK0 : 0 ≤ K2L S δ₁ (CsV S N δ0 α₁ c) CN := by
    unfold K2L Kdd K2b
    have := V.CsV_ge_one; have := V.hCN
    have : 0 ≤ CF S δ₁ := by
      unfold CF; have : 0 ≤ (S.toContSeq).c1 (1 / 2) δ₁ := by unfold Summation.ContSeq.c1; positivity
      positivity
    positivity
  have hPJ : √(∑ x, nsq fun k => piProj hG (J k x)) ≤ √(∑ x, nsq fun k => J k x) :=
    Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => V.nsq_proj_le _)
  have key := Gs_decay_dir S hG X _ ha hGs J 0
    (fun v => √(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (v k)) x) ≤
      Hh * (K2L S δ₁ (CsV S N δ0 α₁ c) CN * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * √(∑ x, nsq fun k => J k x)))
    ⟨hU, fun v hv hT => by
      have Hb := V.sfbHyp_dir hy' (F := √(∑ x, nsq fun k => J k x)) (Real.sqrt_nonneg _) le_rfl
        (fun k x hx => hJs k x (hsuppΔ x hx)) (fun μ k x _ => rfl)
        (fun x => by
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => nsq_nonneg _)]
          exact Finset.single_le_sum (f := fun x => nsq fun k => J k x) (fun _ _ => nsq_nonneg _) (Finset.mem_univ x))
        (fun μ x => by simp [nsq, hs2, ntr]) hv hT
      refine (Hb.l2_second_f (fun k μ x => V.proj_zero') hy
        (fun k x hx => by rw [hJs k x hx, V.proj_zero']) hHh hhs hhb).trans ?_
      gcongr⟩
  beta_reduce at key
  set Gv := GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
    (J + DsU S X 0)
  have e : ∀ κ ν x k, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
      (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (Gv k)) x =
      Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν ((((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ • Gv) k)) x := by
    intro κ ν x k
    rw [show ((((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ • Gv) k) =
      (((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ • Gv k) from rfl]
    simp only [Dfw_scale (((SequenceAverages.a0 S : ℝ) : ℂ)), Dfw_one_smul, Pi.smul_apply, smul_smul]
    congr 1; field_simp
  simp only [e]
  exact key

set_option maxHeartbeats 3200000 in
/-- **The second group with `∇^*` on the left for `G`** from `VecHyp`: for `J` supported in `Δ(y')` and `h`
supported in `Δ(y)`, `‖h∇^*∇GJ‖₂`, `‖h∇∇^*GJ‖₂`, `‖h∇^*∇^*GJ‖₂ ≤ ‖h‖_∞K₂^{L²,b}e^{-(7/8)δ₁d(y, y')}‖J‖₂`, the
differences at the spacing `a₀`. -/
theorem Gs_l2_second_bw_of_dir [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Fin 4 → Site NF → Mat}
    {α₁ η δ0 δ₁ c CN : ℝ} {ΩD : Set (Site NF)} (V : VecHypD S hG X (Wf S (cfgX X)) (QOpc S X) ΩD α₁ η δ0 δ₁ c CN)
    (hU : IsUnit (ckern (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X))))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X)))
    {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) {J : Fin 4 → Site NF → Mat}
    (hJs : ∀ k x, x ∉ Blk S.toDomSeq (jj y') y' → J k x = 0)
    {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
    (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) :
    (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
        (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
          (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
            (J + DsU S X 0) k)) x) ≤
      Hh * (K2Lb S δ₁ (CsV S N δ0 α₁ c) CN * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
        √(∑ x, nsq fun k => J k x))) ∧
    (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
        (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
          (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
            (J + DsU S X 0) k)) x) ≤
      Hh * (K2Lb S δ₁ (CsV S N δ0 α₁ c) CN * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
        √(∑ x, nsq fun k => J k x))) ∧
    (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
        (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
          (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
            (J + DsU S X 0) k)) x) ≤
      Hh * (K2Lb S δ₁ (CsV S N δ0 α₁ c) CN * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
        √(∑ x, nsq fun k => J k x))) := by
  have hsuppΔ : ∀ x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → x ∉ Blk S.toDomSeq (jj y') y' :=
    fun x hx hm => absurd (dinf_lt_of_blk S hm) (not_lt.2 hx)
  set K := K2Lb S δ₁ (CsV S N δ0 α₁ c) CN * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * √(∑ x, nsq fun k => J k x)
  have hPJ : √(∑ x, nsq fun k => piProj hG (J k x)) ≤ √(∑ x, nsq fun k => J k x) :=
    Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => V.nsq_proj_le _)
  have hK2 : 0 ≤ K2Lb S δ₁ (CsV S N δ0 α₁ c) CN := by
    unfold K2Lb KddSh K2b
    have := V.CsV_ge_one; have := V.hCN
    have : 0 ≤ CF S δ₁ := by
      unfold CF; have : 0 ≤ (S.toContSeq).c1 (1 / 2) δ₁ := by unfold Summation.ContSeq.c1; positivity
      positivity
    have : (0 : ℝ) ≤ S.L := by positivity
    positivity
  have key := Gs_decay_dir S hG X _ ha hGs J 0
    (fun v => (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dbw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (v k)) x) ≤
        Hh * K) ∧
      (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dfw 1 (cfgX X) κ (Dbw 1 (cfgX X) ν (v k)) x) ≤
        Hh * K) ∧
      (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dbw 1 (cfgX X) κ (Dbw 1 (cfgX X) ν (v k)) x) ≤
        Hh * K))
    ⟨hU, fun v hv hT => by
      have Hb := V.sfbHyp_dir hy' (F := √(∑ x, nsq fun k => J k x)) (Real.sqrt_nonneg _) le_rfl
        (fun k x hx => hJs k x (hsuppΔ x hx)) (fun μ k x _ => rfl)
        (fun x => by
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => nsq_nonneg _)]
          exact Finset.single_le_sum (f := fun x => nsq fun k => J k x) (fun _ _ => nsq_nonneg _) (Finset.mem_univ x))
        (fun μ x => by simp [nsq, hs2, ntr]) hv hT
      obtain ⟨c1, c2, c3⟩ := Hb.l2_second_bw_f (fun k μ x => V.proj_zero') hy
        (fun k x hx => by rw [hJs k x hx, V.proj_zero']) hHh hhs hhb
      have hm : Hh * (K2Lb S δ₁ (CsV S N δ0 α₁ c) CN * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
          √(∑ x, nsq fun k => piProj hG (J k x))) ≤ Hh * K := by
        simp only [K]; gcongr
      exact ⟨c1.trans hm, c2.trans hm, c3.trans hm⟩⟩
  beta_reduce at key
  set Gv := GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
    (J + DsU S X 0)
  have hsc : ∀ k, ((((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ • Gv) k) =
      (((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ • Gv k) := fun k => rfl
  have h1 : (((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ * ((((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ *
      (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2)) = 1 := by field_simp
  have e1 : ∀ κ ν x k, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
      (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (Gv k)) x =
      Dbw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν ((((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ • Gv) k)) x := by
    intro κ ν x k
    rw [hsc]
    simp only [Dbw_scale (((SequenceAverages.a0 S : ℝ) : ℂ)), Dfw_scale (((SequenceAverages.a0 S : ℝ) : ℂ)),
      Dfw_one_smul, Dbw_one_smul, Pi.smul_apply, smul_smul]
    congr 1; field_simp
  have e2 : ∀ κ ν x k, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
      (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (Gv k)) x =
      Dfw 1 (cfgX X) κ (Dbw 1 (cfgX X) ν ((((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ • Gv) k)) x := by
    intro κ ν x k
    rw [hsc]
    simp only [Dbw_scale (((SequenceAverages.a0 S : ℝ) : ℂ)), Dfw_scale (((SequenceAverages.a0 S : ℝ) : ℂ)),
      Dfw_one_smul, Dbw_one_smul, Pi.smul_apply, smul_smul]
    congr 1; field_simp
  have e3 : ∀ κ ν x k, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
      (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (Gv k)) x =
      Dbw 1 (cfgX X) κ (Dbw 1 (cfgX X) ν ((((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ • Gv) k)) x := by
    intro κ ν x k
    rw [hsc]
    simp only [Dbw_scale (((SequenceAverages.a0 S : ℝ) : ℂ)), Dbw_one_smul, Pi.smul_apply, smul_smul]
    congr 1; field_simp
  simp only [e1, e2, e3]
  exact key

set_option maxHeartbeats 1600000 in
/-- **The interchanged first group for `G`**: `‖h∇^*G(J + D^*K)‖₂ ≤ a₀²·12Le^{2δ₁}e^{-δ₁d}‖h‖_∞M₂` with
`M₂ = C_*e^{2δ₁}(a_{j'}‖J‖₂ + ‖K‖₂)`, the differences at the spacing `1`. -/
theorem Gs_l2_bw_of_dir [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Fin 4 → Site NF → Mat}
    {α₁ η δ0 δ₁ c CN : ℝ} {ΩD : Set (Site NF)} (V : VecHypD S hG X (Wf S (cfgX X)) (QOpc S X) ΩD α₁ η δ0 δ₁ c CN)
    (hU : IsUnit (ckern (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X))))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X)))
    {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    {J : Fin 4 → Site NF → Mat} {K : Fin 4 → Fin 4 → Site NF → Mat}
    (hJs : ∀ k x, x ∉ Blk S.toDomSeq (jj y') y' → J k x = 0)
    (hKs : ∀ μ k x, x ∉ Blk S.toDomSeq (jj y') y' → K μ k x = 0)
    {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
    (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) :
    √(∑ x, h x ^ 2 * ∑ ν : Fin 4, nsq fun k => Dbw 1 (cfgX X) ν (GsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha (J + DsU S X K) k) x) ≤
      SequenceAverages.a0 S ^ 2 * (12 * S.L * (Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y')) * Hh) *
        (CsV S N δ0 α₁ c * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' * √(∑ x, nsq fun k => J k x) +
          √(∑ x, ∑ μ : Fin 4, nsq fun k => K μ k x)))) := by
  have ha0 := SequenceAverages.a0_pos S
  have hCs := V.CsV_ge_one
  set MJ := √(∑ x, nsq fun k => J k x)
  set MK := √(∑ x, ∑ μ : Fin 4, nsq fun k => K μ k x)
  have hsuppΔ : ∀ x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → x ∉ Blk S.toDomSeq (jj y') y' :=
    fun x hx hm => absurd (dinf_lt_of_blk S hm) (not_lt.2 hx)
  have hJb : ∀ x, nsq (fun k => J k x) ≤ MJ ^ 2 := fun x => by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => nsq_nonneg _)]
    exact Finset.single_le_sum (f := fun x => nsq fun k => J k x) (fun _ _ => nsq_nonneg _) (Finset.mem_univ x)
  have hKb : ∀ μ x, nsq (fun k => K μ k x) ≤ MK ^ 2 := fun μ x => by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _)]
    calc nsq (fun k => K μ k x) ≤ ∑ μ' : Fin 4, nsq fun k => K μ' k x :=
          Finset.single_le_sum (f := fun μ' => nsq fun k => K μ' k x) (fun _ _ => nsq_nonneg _) (Finset.mem_univ μ)
      _ ≤ ∑ x', ∑ μ' : Fin 4, nsq fun k => K μ' k x' :=
          Finset.single_le_sum (f := fun x' => ∑ μ' : Fin 4, nsq fun k => K μ' k x')
            (fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _) (Finset.mem_univ x)
  have hprop : ∀ v, SequenceOperators.piF1 hG ΩD v = v → SequenceOperators.piF1 hG ΩD (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X) v) =
      SequenceOperators.piF1 hG ΩD (J + DsU S X K) →
      √(∑ x, h x ^ 2 * ∑ ν : Fin 4, nsq fun k => Dbw 1 (cfgX X) ν (v k) x) ≤
        12 * S.L * (Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y')) * Hh) *
          (CsV S N δ0 α₁ c * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' * MJ + MK)) := by
    intro v hv hT
    have Hb := V.sfbHyp_dir hy' (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (fun k x hx => hJs k x (hsuppΔ x hx))
      (fun μ k x hx => hKs μ k x (hsuppΔ x hx)) hJb hKb hv hT
    have b := Hb.l2_grad_bw hy hHh hhs hhb
    have m := Hb.wnorm_blk (fun k x hx => by simp only [hJs k x hx]; exact V.proj_zero')
      (fun k μ x hx => by simp only [hKs μ k x hx]; exact V.proj_zero')
    have hJ' : √(∑ x, nsq fun k => piProj hG (J k x)) ≤ MJ := Real.sqrt_le_sqrt (sum_nsq_proj_le S hG J)
    have hK' : √(∑ x, ∑ μ : Fin 4, nsq fun k => piProj hG (K μ k x)) ≤ MK :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun μ _ =>
        Finset.sum_le_sum fun k _ => by
          rw [← hs_sq, ← hs_sq]; exact pow_le_pow_left₀ (hs_nonneg _) (hs_proj_le hG _) 2)
    have hmono : CsV S N δ0 α₁ c * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' *
          √(∑ x, nsq fun k => piProj hG (J k x)) + √(∑ x, ∑ μ : Fin 4, nsq fun k => piProj hG (K μ k x))) ≤
        CsV S N δ0 α₁ c * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' * MJ + MK) := by
      have : (S.L : ℝ) ^ jj y' * √(∑ x, nsq fun k => piProj hG (J k x)) ≤ (S.L : ℝ) ^ jj y' * MJ :=
        mul_le_mul_of_nonneg_left hJ' (by positivity)
      have hp : 0 ≤ CsV S N δ0 α₁ c * Real.exp (2 * δ₁) := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith) hp
    have hK1 : 0 ≤ 12 * S.L * (Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y')) * Hh) := by
      have : (0 : ℝ) ≤ S.L := by positivity
      positivity
    exact b.trans (mul_le_mul_of_nonneg_left (m.trans hmono) hK1)
  have key := Gs_decay_dir S hG X _ ha hGs J K _ ⟨hU, hprop⟩
  simp only [Pi.smul_apply] at key
  have hD : ∀ (a : ℂ) (f : Site NF → Mat) ν x, Dbw 1 (cfgX X) ν (a • f) x = a • Dbw 1 (cfgX X) ν f x :=
    fun a f ν x => by simp only [Dbw, Pi.smul_apply, Ad_smul, inv_one, one_smul, smul_sub]
  simp only [hD] at key
  have hns : ∀ (w : Fin 4 → Mat), (nsq fun k => ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ • w k) =
      ((SequenceAverages.a0 S ^ 2)⁻¹) ^ 2 * nsq w := fun w => by
    unfold nsq; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [RegularAverages.hs2_smul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha0.le]
  simp only [hns] at key
  have hpos : 0 < (SequenceAverages.a0 S ^ 2)⁻¹ := by positivity
  have hsc : ∀ (b : Site NF → ℝ), (∀ x, 0 ≤ b x) →
      √(∑ x, h x ^ 2 * (((SequenceAverages.a0 S ^ 2)⁻¹) ^ 2 * b x)) = (SequenceAverages.a0 S ^ 2)⁻¹ *
        √(∑ x, h x ^ 2 * b x) := fun b hb => by
    rw [show (∑ x, h x ^ 2 * (((SequenceAverages.a0 S ^ 2)⁻¹) ^ 2 * b x)) =
      ((SequenceAverages.a0 S ^ 2)⁻¹) ^ 2 * ∑ x, h x ^ 2 * b x by rw [Finset.mul_sum]; congr 1; funext x; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos.le]
  have k2' : √(∑ x, h x ^ 2 * ∑ ν : Fin 4, (((SequenceAverages.a0 S ^ 2)⁻¹) ^ 2 * nsq fun k =>
      Dbw 1 (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
        (J + DsU S X K) k) x)) = (SequenceAverages.a0 S ^ 2)⁻¹ * √(∑ x, h x ^ 2 * ∑ ν : Fin 4, nsq fun k =>
      Dbw 1 (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
        (J + DsU S X K) k) x) := by
    rw [← hsc _ (fun _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _)]
    congr 1; refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Finset.mul_sum]
  rw [k2', inv_mul_le_iff₀ (by positivity)] at key
  exact key

set_option maxHeartbeats 3200000 in
/-- **The interchanged source `G D_νK₁` for `G`, one direction, in the fine model**: for `K₁` supported in `Δ(y')`
and `h` supported in `Δ(y)`, the values, `∇`, and `∇^*` of `v = a₀^{-2}G(D_νK₁)` (by `DsU_srcFw`, `shift_ref`, and the
bounds of `prop:sf-bounds` for sources in `Δ̃(y'')`). -/
theorem Gs_fw_one_of_dir [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Fin 4 → Site NF → Mat}
    {α₁ η δ0 δ₁ c CN : ℝ} {ΩD : Set (Site NF)} (V : VecHypD S hG X (Wf S (cfgX X)) (QOpc S X) ΩD α₁ η δ0 δ₁ c CN)
    (hU : IsUnit (ckern (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X))))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X)))
    {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) (ν : Fin 4)
    {K1 : Fin 4 → Site NF → Mat} (hKs : ∀ k x, x ∉ Blk S.toDomSeq (jj y') y' → K1 k x = 0)
    {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
    (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) :
    (√(∑ x, h x ^ 2 * nsq fun k => (((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ • GsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
          ((0 : Fin 4 → Site NF → Mat) + DsU S X (srcFw S X ν K1))) k x) ≤
      (S.L : ℝ) ^ jj y * Real.exp (2 * δ₁) * (Real.exp (δ₁ * (S.L + 2)) * Real.exp (-(δ₁ * S.dF y y'))) * Hh *
        (4 * CsV S N δ0 α₁ c * √(∑ x, nsq fun k => K1 k x))) ∧
    (√(∑ x, h x ^ 2 * ∑ μ : Fin 4, nsq fun k => Dfw 1 (cfgX X) μ ((((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ •
        GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
          ((0 : Fin 4 → Site NF → Mat) + DsU S X (srcFw S X ν K1))) k) x) ≤
      3 * S.L * (Real.exp (2 * δ₁) * (Real.exp (δ₁ * (S.L + 2)) * Real.exp (-(δ₁ * S.dF y y'))) * Hh) *
        (4 * CsV S N δ0 α₁ c * √(∑ x, nsq fun k => K1 k x))) ∧
    (√(∑ x, h x ^ 2 * ∑ μ : Fin 4, nsq fun k => Dbw 1 (cfgX X) μ ((((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ •
        GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
          ((0 : Fin 4 → Site NF → Mat) + DsU S X (srcFw S X ν K1))) k) x) ≤
      12 * S.L * (Real.exp (2 * δ₁) * (Real.exp (δ₁ * (S.L + 2)) * Real.exp (-(δ₁ * S.dF y y'))) * Hh) *
        (4 * CsV S N δ0 α₁ c * √(∑ x, nsq fun k => K1 k x))) := by
  obtain ⟨y'', hy'', hsupp, hdist, -⟩ := shift_ref S hy' ν
  have hCs := V.CsV_ge_one
  have hδ := V.hδ₁0
  have hAd0 : ∀ (W' : (Matrix (Fin N) (Fin N) ℂ)ˣ), Ad W' (0 : Mat) = 0 := fun W' => by
    simpa using Ad_smul W' (0 : ℂ) (0 : Mat)
  set K' := srcFw S X ν K1 with hK'
  set MK := √(∑ x, nsq fun k => K1 k x)
  set Mg := √(∑ x, ∑ μ : Fin 4, nsq fun k => K' μ k x)
  have hKs'' : ∀ μ k x, (S.L : ℝ) ^ jj y'' ≤ (dinf x y'' : ℝ) → K' μ k x = 0 := fun μ k x hx => by
    simp only [hK', srcFw]
    rcases eq_or_ne μ ν with rfl | hne
    · simp only [Pi.single_eq_same]
      have : x + unit NF μ ∉ Blk S.toDomSeq (jj y') y' := fun hm => absurd (hsupp x hm) (not_lt.2 hx)
      rw [hKs _ _ this, hAd0, neg_zero]
    · rw [Pi.single_eq_of_ne hne]; rfl
  have hMg : Mg ≤ 2 * MK := by
    have e1 : ∑ x, ∑ μ : Fin 4, (nsq fun k => K' μ k x) =
        ∑ x, nsq fun k => -Ad (cfgX X ν x) (K1 k (x + unit NF ν)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single ν (fun μ _ hμ => by simp [hK', srcFw, Pi.single_apply, hμ, nsq, hs2, ntr])
        (fun h => absurd (Finset.mem_univ ν) h)]
      simp [hK', srcFw]
    have e2 : ∑ x, (nsq fun k => -Ad (cfgX X ν x) (K1 k (x + unit NF ν))) ≤ 2 ^ 2 * ∑ x, nsq fun k => K1 k x := by
      calc ∑ x, (nsq fun k => -Ad (cfgX X ν x) (K1 k (x + unit NF ν)))
          ≤ ∑ x, 2 ^ 2 * nsq fun k => K1 k (x + unit NF ν) := by
            refine Finset.sum_le_sum fun x _ => ?_
            unfold nsq
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun k _ => ?_
            rw [← hs_sq, ← hs_sq, SupportCont.hs_neg, ← mul_pow]
            exact pow_le_pow_left₀ (hs_nonneg _) (V.H.hs_Ad_fw ν x _) 2
        _ = 2 ^ 2 * ∑ x, nsq fun k => K1 k (x + unit NF ν) := by rw [Finset.mul_sum]
        _ = 2 ^ 2 * ∑ x, nsq fun k => K1 k x := by
            rw [sum_shift_site S (fun x => nsq fun k => K1 k x) (unit NF ν)]
    simp only [Mg, MK]
    rw [e1]
    refine (Real.sqrt_le_sqrt e2).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hKb : ∀ μ x, nsq (fun k => K' μ k x) ≤ Mg ^ 2 := fun μ x => by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _)]
    calc nsq (fun k => K' μ k x) ≤ ∑ μ' : Fin 4, nsq fun k => K' μ' k x :=
          Finset.single_le_sum (f := fun μ' => nsq fun k => K' μ' k x) (fun _ _ => nsq_nonneg _) (Finset.mem_univ μ)
      _ ≤ ∑ x', ∑ μ' : Fin 4, nsq fun k => K' μ' k x' :=
          Finset.single_le_sum (f := fun x' => ∑ μ' : Fin 4, nsq fun k => K' μ' k x')
            (fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _) (Finset.mem_univ x)
  have hE : Real.exp (-(δ₁ * S.dF y y'')) ≤ Real.exp (δ₁ * (S.L + 2)) * Real.exp (-(δ₁ * S.dF y y')) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have ht := S.dF_triangle y y'' y'
    nlinarith [mul_le_mul_of_nonneg_left hdist hδ.le, mul_le_mul_of_nonneg_left ht hδ.le]
  have hprop : ∀ v, SequenceOperators.piF1 hG ΩD v = v → SequenceOperators.piF1 hG ΩD (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X) v) =
      SequenceOperators.piF1 hG ΩD ((0 : Fin 4 → Site NF → Mat) + DsU S X K') →
      (√(∑ x, h x ^ 2 * nsq fun k => v k x) ≤
        (S.L : ℝ) ^ jj y * Real.exp (2 * δ₁) * (Real.exp (δ₁ * (S.L + 2)) * Real.exp (-(δ₁ * S.dF y y'))) * Hh *
          (4 * CsV S N δ0 α₁ c * MK)) ∧
      (√(∑ x, h x ^ 2 * ∑ μ : Fin 4, nsq fun k => Dfw 1 (cfgX X) μ (v k) x) ≤
        3 * S.L * (Real.exp (2 * δ₁) * (Real.exp (δ₁ * (S.L + 2)) * Real.exp (-(δ₁ * S.dF y y'))) * Hh) *
          (4 * CsV S N δ0 α₁ c * MK)) ∧
      (√(∑ x, h x ^ 2 * ∑ μ : Fin 4, nsq fun k => Dbw 1 (cfgX X) μ (v k) x) ≤
        12 * S.L * (Real.exp (2 * δ₁) * (Real.exp (δ₁ * (S.L + 2)) * Real.exp (-(δ₁ * S.dF y y'))) * Hh) *
          (4 * CsV S N δ0 α₁ c * MK)) := by
    intro v hv hT
    have Hb := V.sfbHyp_dir hy'' le_rfl (Real.sqrt_nonneg _) (fun k x _ => rfl) hKs''
      (fun x => by simp [nsq, hs2, ntr]) hKb hv hT
    have b1 := Hb.l2_values hy hHh hhs hhb
    have b2 := Hb.l2_grad hy hHh hhs hhb
    have b3 := Hb.l2_grad_bw hy hHh hhs hhb
    have m := Hb.wnorm_t
    have hz : (fun x => nsq fun k => piProj hG ((0 : Fin 4 → Site NF → Mat) k x)) = fun _ => 0 := by
      funext x; simp [V.proj_zero', nsq, hs2, ntr]
    have hg : √(∑ x, ∑ μ : Fin 4, nsq fun k => piProj hG (K' μ k x)) ≤ Mg :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun μ _ => V.nsq_proj_le _)
    have hz' : (nsq fun _ : Fin 4 => (0 : Mat)) = 0 := by simp [nsq, hs2, ntr]
    simp only [Pi.zero_apply, V.proj_zero', hz', Finset.sum_const_zero, Real.sqrt_zero, mul_zero, zero_add] at m
    have hW : √(dN S (eF S (phiY S δ₁ y'') v)) + √(wN S (eF S (phiY S δ₁ y'') v)) ≤ 4 * CsV S N δ0 α₁ c * MK := by
      calc _ ≤ 2 * CsV S N δ0 α₁ c * Mg := by
            have := mul_le_mul_of_nonneg_left hg (by positivity : (0 : ℝ) ≤ 2 * CsV S N δ0 α₁ c); linarith
        _ ≤ 2 * CsV S N δ0 α₁ c * (2 * MK) := by gcongr
        _ = _ := by ring
    have hd := Real.sqrt_nonneg (dN S (eF S (phiY S δ₁ y'') v))
    have hW0 : √(wN S (eF S (phiY S δ₁ y'') v)) ≤ 4 * CsV S N δ0 α₁ c * MK := by linarith
    have hL : (0 : ℝ) ≤ S.L := by positivity
    refine ⟨b1.trans ?_, b2.trans ?_, b3.trans ?_⟩
    · gcongr
    · gcongr
    · gcongr
  exact Gs_decay_dir S hG X _ ha hGs 0 K' _ ⟨hU, hprop⟩

set_option maxHeartbeats 3200000 in
/-- **(viii) with (vi), the interchanged source `G∇K = G(Σ_νD_νK_ν)` for `G`, in the fine model**: for `K = (K_ν)`
supported in `Δ(y')` and `h` supported in `Δ(y)`, the `L²`-bounds of the values, of `∇`, and of `∇^*` of `G∇K`, with
the differences at the spacing `1`. -/
theorem Gs_fw_of_dir [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Fin 4 → Site NF → Mat}
    {α₁ η δ0 δ₁ c CN : ℝ} {ΩD : Set (Site NF)} (V : VecHypD S hG X (Wf S (cfgX X)) (QOpc S X) ΩD α₁ η δ0 δ₁ c CN)
    (hU : IsUnit (ckern (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X))))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X)))
    {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    {K : Fin 4 → Fin 4 → Site NF → Mat} (hKs : ∀ ν k x, x ∉ Blk S.toDomSeq (jj y') y' → K ν k x = 0)
    {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
    (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) :
    (√(∑ x, h x ^ 2 * nsq fun k => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
        ΩD ha (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k x) ≤
      SequenceAverages.a0 S ^ 2 * (8 * ((S.L : ℝ) ^ jj y * Real.exp (2 * δ₁) *
        (Real.exp (δ₁ * (S.L + 2)) * Real.exp (-(δ₁ * S.dF y y'))) * Hh *
          (4 * CsV S N δ0 α₁ c * √(∑ x, ∑ ν : Fin 4, nsq fun k => K ν k x))))) ∧
    (√(∑ x, h x ^ 2 * ∑ μ : Fin 4, nsq fun k => Dfw 1 (cfgX X) μ (GsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
          (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k) x) ≤
      SequenceAverages.a0 S ^ 2 * (8 * (3 * S.L * (Real.exp (2 * δ₁) *
        (Real.exp (δ₁ * (S.L + 2)) * Real.exp (-(δ₁ * S.dF y y'))) * Hh) *
          (4 * CsV S N δ0 α₁ c * √(∑ x, ∑ ν : Fin 4, nsq fun k => K ν k x))))) ∧
    (√(∑ x, h x ^ 2 * ∑ μ : Fin 4, nsq fun k => Dbw 1 (cfgX X) μ (GsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
          (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k) x) ≤
      SequenceAverages.a0 S ^ 2 * (8 * (12 * S.L * (Real.exp (2 * δ₁) *
        (Real.exp (δ₁ * (S.L + 2)) * Real.exp (-(δ₁ * S.dF y y'))) * Hh) *
          (4 * CsV S N δ0 α₁ c * √(∑ x, ∑ ν : Fin 4, nsq fun k => K ν k x))))) := by
  have ha0 := SequenceAverages.a0_pos S
  have hCs := V.CsV_ge_one
  have hδ := V.hδ₁0
  have hL : (0 : ℝ) ≤ S.L := by positivity
  set Gop := GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
  set c2 : ℂ := (((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2
  have hc2 : c2 ≠ 0 := pow_ne_zero 2 ha
  have hnc : ‖c2‖ = SequenceAverages.a0 S ^ 2 := by
    simp only [c2, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha0.le]
  set w : Fin 4 → Fin 4 → Site NF → Mat := fun ν => c2⁻¹ • Gop ((0 : Fin 4 → Site NF → Mat) + DsU S X (srcFw S X ν (K ν)))
  have hsrc : (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) =
      ∑ ν, ((0 : Fin 4 → Site NF → Mat) + DsU S X (srcFw S X ν (K ν))) := by
    funext μ z
    simp only [Finset.sum_apply, zero_add, DsU_srcFw]
  have hGw : Gop (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) = c2 • ∑ ν, w ν := by
    rw [hsrc, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp only [w, smul_smul, mul_inv_cancel₀ hc2, one_smul]
  have hpt : ∀ k x, Gop (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k x = c2 • ∑ ν, w ν k x := fun k x => by
    rw [hGw]; simp only [Pi.smul_apply, Finset.sum_apply]
  have hDf : ∀ μ k x, Dfw 1 (cfgX X) μ (Gop (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k) x =
      c2 • ∑ ν, Dfw 1 (cfgX X) μ (w ν k) x := fun μ k x => by
    have : Gop (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k = c2 • ∑ ν, w ν k := by
      rw [hGw]; funext z; simp only [Pi.smul_apply, Finset.sum_apply]
    rw [this]
    simp only [Dfw, Pi.smul_apply, Finset.sum_apply, inv_one, one_smul, Ad_smul, Ad_sum, ← smul_sub,
      Finset.sum_sub_distrib]
  have hDb : ∀ μ k x, Dbw 1 (cfgX X) μ (Gop (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k) x =
      c2 • ∑ ν, Dbw 1 (cfgX X) μ (w ν k) x := fun μ k x => by
    have : Gop (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k = c2 • ∑ ν, w ν k := by
      rw [hGw]; funext z; simp only [Pi.smul_apply, Finset.sum_apply]
    rw [this]
    simp only [Dbw, Pi.smul_apply, Finset.sum_apply, inv_one, one_smul, Ad_smul, Ad_sum, ← smul_sub,
      Finset.sum_sub_distrib]
  have hns : ∀ (z : Fin 4 → Mat), (nsq fun k => c2 • z k) = (SequenceAverages.a0 S ^ 2) ^ 2 * nsq z := fun z => by
    unfold nsq; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [RegularAverages.hs2_smul, hnc]
  have hns4 : ∀ (z : Fin 4 → Fin 4 → Mat), (∑ μ : Fin 4, nsq fun k => c2 • z μ k) =
      (SequenceAverages.a0 S ^ 2) ^ 2 * ∑ μ : Fin 4, nsq fun k => z μ k := fun z => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun μ _ => hns _
  set MK := √(∑ x, ∑ ν : Fin 4, nsq fun k => K ν k x)
  have hMν : ∀ ν, √(∑ x, nsq fun k => K ν k x) ≤ MK := fun ν => Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ =>
    Finset.single_le_sum (f := fun ν' => nsq fun k => K ν' k x) (fun _ _ => nsq_nonneg _) (Finset.mem_univ ν))
  have hone := fun ν => Gs_fw_one_of_dir S V hU ha hGs hy hy' ν (K1 := K ν) (hKs ν) hHh hhs hhb
  have hw : ∀ x, 0 ≤ h x ^ 2 := fun x => sq_nonneg _
  have ha2 : 0 ≤ SequenceAverages.a0 S ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · simp only [hpt, hns]
    rw [sqrt_wsum_scale S _ _ ha2]
    refine mul_le_mul_of_nonneg_left ?_ ha2
    refine (l2_sum4_gen S _ hw _ (fun ν x => nsq fun k => w ν k x) (fun _ _ => nsq_nonneg _)
      (fun x => nsq_sum4_le (fun ν k => w ν k x))).trans ?_
    calc 2 * ∑ ν, √(∑ x, h x ^ 2 * nsq fun k => w ν k x)
        ≤ 2 * ∑ _ν : Fin 4, (S.L : ℝ) ^ jj y * Real.exp (2 * δ₁) *
          (Real.exp (δ₁ * (S.L + 2)) * Real.exp (-(δ₁ * S.dF y y'))) * Hh * (4 * CsV S N δ0 α₁ c * MK) := by
          gcongr with ν; exact (hone ν).1.trans (by gcongr; exact hMν ν)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · simp only [hDf, hns4]
    rw [sqrt_wsum_scale S _ _ ha2]
    refine mul_le_mul_of_nonneg_left ?_ ha2
    refine (l2_sum4_gen S _ hw _ (fun ν x => ∑ μ : Fin 4, nsq fun k => Dfw 1 (cfgX X) μ (w ν k) x)
      (fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _) (fun x => ?_)).trans ?_
    · calc (∑ μ : Fin 4, nsq fun k => ∑ ν, Dfw 1 (cfgX X) μ (w ν k) x)
          ≤ ∑ μ : Fin 4, 4 * ∑ ν, nsq fun k => Dfw 1 (cfgX X) μ (w ν k) x :=
            Finset.sum_le_sum fun μ _ => nsq_sum4_le (fun ν k => Dfw 1 (cfgX X) μ (w ν k) x)
        _ = 4 * ∑ ν, ∑ μ : Fin 4, nsq fun k => Dfw 1 (cfgX X) μ (w ν k) x := by
            rw [← Finset.mul_sum, Finset.sum_comm]
    · calc 2 * ∑ ν, √(∑ x, h x ^ 2 * ∑ μ : Fin 4, nsq fun k => Dfw 1 (cfgX X) μ (w ν k) x)
          ≤ 2 * ∑ _ν : Fin 4, 3 * S.L * (Real.exp (2 * δ₁) *
            (Real.exp (δ₁ * (S.L + 2)) * Real.exp (-(δ₁ * S.dF y y'))) * Hh) * (4 * CsV S N δ0 α₁ c * MK) := by
            gcongr with ν; exact (hone ν).2.1.trans (by gcongr; exact hMν ν)
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · simp only [hDb, hns4]
    rw [sqrt_wsum_scale S _ _ ha2]
    refine mul_le_mul_of_nonneg_left ?_ ha2
    refine (l2_sum4_gen S _ hw _ (fun ν x => ∑ μ : Fin 4, nsq fun k => Dbw 1 (cfgX X) μ (w ν k) x)
      (fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _) (fun x => ?_)).trans ?_
    · calc (∑ μ : Fin 4, nsq fun k => ∑ ν, Dbw 1 (cfgX X) μ (w ν k) x)
          ≤ ∑ μ : Fin 4, 4 * ∑ ν, nsq fun k => Dbw 1 (cfgX X) μ (w ν k) x :=
            Finset.sum_le_sum fun μ _ => nsq_sum4_le (fun ν k => Dbw 1 (cfgX X) μ (w ν k) x)
        _ = 4 * ∑ ν, ∑ μ : Fin 4, nsq fun k => Dbw 1 (cfgX X) μ (w ν k) x := by
            rw [← Finset.mul_sum, Finset.sum_comm]
    · calc 2 * ∑ ν, √(∑ x, h x ^ 2 * ∑ μ : Fin 4, nsq fun k => Dbw 1 (cfgX X) μ (w ν k) x)
          ≤ 2 * ∑ _ν : Fin 4, 12 * S.L * (Real.exp (2 * δ₁) *
            (Real.exp (δ₁ * (S.L + 2)) * Real.exp (-(δ₁ * S.dF y y'))) * Hh) * (4 * CsV S N δ0 α₁ c * MK) := by
            gcongr with ν; exact (hone ν).2.2.trans (by gcongr; exact hMν ν)
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **`thm:small-field`(viii) in the pointwise form, on the torus**: at `𝐔 = e^{iX}`, `𝖺 = 1`, under `ScalarHyp` at
`W_𝐔`, the hypotheses of `decay_U` and the smallness of `α₁` and of the rate `δ₁`, the operator `G` of the concrete
layer satisfies, for `J`, `K` supported in `Δ̃(y')` with `|J| ≤ F`, `|K_μ| ≤ Γ` and `z ∈ Δ(y)`,
`|G(J + D^*_𝐔K)(z)| ≤ a₀²C_ve^{-(7/8)δ₁d(y, y')}(a_j²F + a_jΓ)` and `|D_{𝐔,ν}GJ(z)| ≤ a₀C_ge^{-(7/8)δ₁d(y, y')}a_jF`
(spacings in the units of the fine lattice; `C_v`, `C_g` of `prop:sf-bounds` with `C_* = CsV`, `C_𝒩 = 864√8NL⁸`). -/
theorem Gs_bounds_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
    ∃ c Ko C Ko' C' : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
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
        (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0),
      (∀ {y y' z : Site NF}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq (jj y) y →
        ∀ {J : Fin 4 → Site NF → Mat} {K : Fin 4 → Fin 4 → Site NF → Mat} {F Γ : ℝ}, 0 ≤ F → 0 ≤ Γ →
        (∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → J k x = 0) →
        (∀ μ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → K μ k x = 0) →
        (∀ x, nsq (fun k => J k x) ≤ F ^ 2) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) →
        √(nsq fun k => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
            (J + DsU S X K) k z) ≤
          SequenceAverages.a0 S ^ 2 * (Cv S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁))
            (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
            ((S.L : ℝ) ^ (2 * jj y) * F + (S.L : ℝ) ^ jj y * Γ))) ∧
      (∀ {y y' z : Site NF}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq (jj y) y →
        ∀ {J : Fin 4 → Site NF → Mat} {F : ℝ}, 0 ≤ F →
        (∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → J k x = 0) →
        (∀ x, nsq (fun k => J k x) ≤ F ^ 2) → ∀ ν : Fin 4,
        √(nsq fun k => Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
            (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
              (J + DsU S X 0) k) z) ≤
          SequenceAverages.a0 S * (Cg S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁))
            (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
            ((S.L : ℝ) ^ jj y * F + 0))) := by
  obtain ⟨c1, hc1, hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hV⟩ := vecHyp_dir h₀ hh₀ G hGc hG hN
  refine ⟨min c1 c, Ko, C, Ko', C', lt_min hc1 hc', hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ ΩD H hwide hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  obtain ⟨V, hU⟩ := hV S rfl hRM2' hRM18 hRM11 hR1' hn hGG ΩD H hwide hsmallTb hXc (lt_of_lt_of_le hαc (min_le_right _ _)) (hKαc.trans (min_le_right _ _))
    (hKαc'.trans (min_le_right _ _)) hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0
  obtain ⟨-, -, -, hGs⟩ := hB S rfl hRM2' hn hGG ΩD H hwide hRMb hRMs4 hsmallTb hXc (lt_of_lt_of_le hαc (min_le_left _ _)) ha
  exact ⟨fun {_ _ _} hy hy' hz {_ _ _ _} hF hΓ hJs hKs hJb hKb => Gs_values_of_dir S V hU ha hGs hy hy' hz hF hΓ hJs hKs hJb hKb,
    fun {_ _ _} hy hy' hz {_ _} hF hJs hJb ν => Gs_gradient_of_dir S V hU ha hGs hy hy' hz hF hJs hJb ν⟩

set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(viii), the interchanged source `G∇K = G(Σ_νD_νK_ν)` on the torus**: with the hypotheses of
`Gs_bounds_dir`, for `K = (K_ν)` supported in `Δ(y')` and `h` supported in `Δ(y)`, the `L²`-norms of `hG∇K`,
`h∇G∇K`, and `h∇^*G∇K`, the differences at the spacing `1`. -/
theorem Gs_fw_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
    ∃ c Ko C Ko' C' : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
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
        (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0),
      ∀ {y y' : Site NF}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq →
        ∀ {K : Fin 4 → Fin 4 → Site NF → Mat}, (∀ ν k x, x ∉ Blk S.toDomSeq (jj y') y' → K ν k x = 0) →
        ∀ {h : Site NF → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) → (∀ x, |h x| ≤ Hh) →
        (√(∑ x, h x ^ 2 * nsq fun k => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k x) ≤
          SequenceAverages.a0 S ^ 2 * (8 * ((S.L : ℝ) ^ jj y * Real.exp (2 * δ₁) * (Real.exp (δ₁ * (S.L + 2)) * Real.exp (-(δ₁ * S.dF y y'))) * Hh * (4 * CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁) * √(∑ x, ∑ ν : Fin 4, nsq fun k => K ν k x))))) ∧
        (√(∑ x, h x ^ 2 * ∑ μ : Fin 4, nsq fun k => Dfw 1 (cfgX X) μ (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k) x) ≤
          SequenceAverages.a0 S ^ 2 * (8 * (3 * S.L * (Real.exp (2 * δ₁) * (Real.exp (δ₁ * (S.L + 2)) * Real.exp (-(δ₁ * S.dF y y'))) * Hh) * (4 * CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁) * √(∑ x, ∑ ν : Fin 4, nsq fun k => K ν k x))))) ∧
        (√(∑ x, h x ^ 2 * ∑ μ : Fin 4, nsq fun k => Dbw 1 (cfgX X) μ (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k) x) ≤
          SequenceAverages.a0 S ^ 2 * (8 * (12 * S.L * (Real.exp (2 * δ₁) * (Real.exp (δ₁ * (S.L + 2)) * Real.exp (-(δ₁ * S.dF y y'))) * Hh) * (4 * CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁) * √(∑ x, ∑ ν : Fin 4, nsq fun k => K ν k x))))) := by
  obtain ⟨c1, hc1, hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hV⟩ := vecHyp_dir h₀ hh₀ G hGc hG hN
  refine ⟨min c1 c, Ko, C, Ko', C', lt_min hc1 hc', hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ ΩD H hwide hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  obtain ⟨V, hU⟩ := hV S rfl hRM2' hRM18 hRM11 hR1' hn hGG ΩD H hwide hsmallTb hXc (lt_of_lt_of_le hαc (min_le_right _ _)) (hKαc.trans (min_le_right _ _))
    (hKαc'.trans (min_le_right _ _)) hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0
  obtain ⟨-, -, -, hGs⟩ := hB S rfl hRM2' hn hGG ΩD H hwide hRMb hRMs4 hsmallTb hXc (lt_of_lt_of_le hαc (min_le_left _ _)) ha
  exact fun {_ _} hy hy' {_} hKs {_ _} hHh hhs hhb => Gs_fw_of_dir S V hU ha hGs hy hy' hKs hHh hhs hhb

set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(viii) with (v), the interchanged form `‖ζ∇^*(GJ)_{k₀}‖_β` for `G`, on the torus**: with the
hypotheses of `Gs_bounds_dir`, for `J` supported in `Δ̃(y')` with `|J| ≤ F` and `ζ` supported in `Δ̃(y)`, the
backward difference at the spacing `a₀` (`VecHyp.holder_Dbw_K_dir`, `Gs_holder_transfer_bw_dir`). -/
theorem Gs_holder_Dbw_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
    ∃ c Ko C Ko' C' : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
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
        (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0),
      ∀ {y y' : Site NF}, y' ∈ detB S.toDomSeq →
        ∀ {J : Fin 4 → Site NF → Mat} {F : ℝ}, 0 ≤ F →
        (∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → J k x = 0) → (∀ x, nsq (fun k => J k x) ≤ F ^ 2) →
        ∀ {β : ℝ}, 0 < β → β < 1 → ∀ (k0 ν : Fin 4), ∀ (ζ : Site NF → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi →
        (∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) →
        (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β) →
        Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
            Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (GsD S hG (fun _ => True)
              (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha (J + DsU S X 0) k0) x) ≤
          SequenceAverages.a0 S * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
            (Khb S N δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (16 * (S.L : ℝ) ^ 4 * (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) *
              (S.L : ℝ) ^ jj y * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * F)))) := by
  obtain ⟨c1, hc1, hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hV⟩ := vecHyp_dir h₀ hh₀ G hGc hG hN
  refine ⟨min c1 c, Ko, C, Ko', C', lt_min hc1 hc', hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ ΩD H hwide hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  obtain ⟨V, hU⟩ := hV S rfl hRM2' hRM18 hRM11 hR1' hn hGG ΩD H hwide hsmallTb hXc (lt_of_lt_of_le hαc (min_le_right _ _)) (hKαc.trans (min_le_right _ _))
    (hKαc'.trans (min_le_right _ _)) hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0
  obtain ⟨-, -, -, hGs⟩ := hB S rfl hRM2' hn hGG ΩD H hwide hRMb hRMs4 hsmallTb hXc (lt_of_lt_of_le hαc (min_le_left _ _)) ha
  intro y y' hy' J F hF hJs hJb β hβ0 hβ1 k0 ν ζ Zβ Zi hZβ hZi hζs hζb hζm
  exact Gs_holder_transfer_bw_dir S hU ha hGs J 0 k0 ν ζ (fun v hv hT =>
    V.holder_Dbw_K_dir hy' hF hJs hJb hv hT hβ0 hβ1 k0 ν ζ hZβ hZi hζs hζb hζm ((S.toDomSeq).sc_le y))

set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(v) for `G`, on the torus** (`(viii)`, componentwise): with the hypotheses of
`Gs_bounds_dir`, for `ζ` supported in `Δ̃(y)` with the norms `Z_β`, `Z_∞` at the scale `j` and `0 < β < 1`,
`‖ζD_{𝐔,ν}(GJ)_{k₀}‖_β ≤ a₀(a_k/a_j)^β(Z_β + Z_∞)K_h·16L⁴C_*a_je^{-(7/8)δ₁d(y, y')}F` for `J` supported in `Δ̃(y')`
with `|J| ≤ F`; `‖ζ(GD^*_𝐔K)_{k₀}‖_β ≤ a₀²(a_k/a_j)^β(Z_β + Z_∞)K_v·16L³C_*a_je^{-(7/8)δ₁d(y, y')}Γ` and
`‖ζD_{𝐔,ν}(GD^*_𝐔K)_{k₀}‖_β ≤ a₀(a_k/a_j)^β(Z_β + Z_∞)√NK₂e^{-(7/8)δ₁d(y, y')}(Λ_m + Γ)` for `K` supported in
`Δ̃(y')` with `|K_μ| ≤ Γ` and the modulus `Λ_m` at the exponent `β` and the scale `j'` (`D^*_𝐔` at the spacing `1`, the
forward differences at the spacing `a₀`; `C_* = CsV`, `C_𝒩 = 864√8NL⁸`). -/
theorem Gs_holder_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
    ∃ c Ko C Ko' C' : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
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
        (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0),
      (∀ {y y' : Site NF}, y' ∈ detB S.toDomSeq →
        ∀ {J : Fin 4 → Site NF → Mat} {F : ℝ}, 0 ≤ F →
        (∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → J k x = 0) → (∀ x, nsq (fun k => J k x) ≤ F ^ 2) →
        ∀ {β : ℝ}, 0 < β → β < 1 → ∀ (k0 ν : Fin 4), ∀ (ζ : Site NF → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi →
        (∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) →
        (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β) →
        Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
            Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha (J + DsU S X 0) k0) x) ≤
          SequenceAverages.a0 S * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
            (Kh S N δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (16 * (S.L : ℝ) ^ 4 * (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) * (S.L : ℝ) ^ jj y *
              Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * F))))) ∧
      (∀ {y y' : Site NF}, y' ∈ detB S.toDomSeq →
        ∀ {K : Fin 4 → Fin 4 → Site NF → Mat} {Γ : ℝ}, 0 ≤ Γ →
        (∀ μ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) →
        ∀ {β : ℝ}, 0 < β → β < 1 → ∀ (k0 : Fin 4), ∀ (ζ : Site NF → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi →
        (∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) →
        (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β) →
        Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
            GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha (0 + DsU S X K) k0 x) ≤
          SequenceAverages.a0 S ^ 2 * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
            (Kv S N δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) β * (16 * (S.L : ℝ) ^ 3 * (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁))) * (S.L : ℝ) ^ jj y *
              Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * Γ)))) ∧
      (∀ {y y' : Site NF}, y' ∈ detB S.toDomSeq →
        ∀ {K : Fin 4 → Fin 4 → Site NF → Mat} {Γ Λm : ℝ}, 0 ≤ Γ → 0 ≤ Λm →
        (∀ μ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) →
        ∀ {β : ℝ}, 0 < β → β < 1 →
        (∀ μ k (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
          hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β) →
        ∀ (k0 ν : Fin 4), ∀ (ζ : Site NF → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi →
        (∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) →
        (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β) →
        Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
            Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha (0 + DsU S X K) k0) x) ≤
          SequenceAverages.a0 S * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
            (Real.sqrt N * (K2g S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * (Λm + Γ)))))) := by
  obtain ⟨c1, hc1, hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hV⟩ := vecHyp_dir h₀ hh₀ G hGc hG hN
  refine ⟨min c1 c, Ko, C, Ko', C', lt_min hc1 hc', hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ ΩD H hwide hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  obtain ⟨V, hU⟩ := hV S rfl hRM2' hRM18 hRM11 hR1' hn hGG ΩD H hwide hsmallTb hXc (lt_of_lt_of_le hαc (min_le_right _ _)) (hKαc.trans (min_le_right _ _))
    (hKαc'.trans (min_le_right _ _)) hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0
  obtain ⟨-, -, -, hGs⟩ := hB S rfl hRM2' hn hGG ΩD H hwide hRMb hRMs4 hsmallTb hXc (lt_of_lt_of_le hαc (min_le_left _ _)) ha
  refine ⟨fun {y y'} hy' {J F} hF hJs hJb {β} hβ0 hβ1 k0 ν ζ {Zβ Zi} hZβ hZi hζs hζb hζm => ?_,
    fun {y y'} hy' {K Γ} hΓ hKs hKb {β} hβ0 hβ1 k0 ζ {Zβ Zi} hZβ hZi hζs hζb hζm => ?_,
    fun {y y'} hy' {K Γ Λm} hΓ hΛm hKs hKb {β} hβ0 hβ1 hmod k0 ν ζ {Zβ Zi} hZβ hZi hζs hζb hζm => ?_⟩
  · exact Gs_holder_transfer_dir S hU ha hGs J 0 k0 ν ζ (fun v hv hT =>
      V.holder_grad_K_dir hy' hF hJs hJb hv hT hβ0 hβ1 k0 ν ζ hZβ hZi hζs hζb hζm ((S.toDomSeq).sc_le y))
  · exact Gs_holder_transfer_val_dir S hU ha hGs 0 K k0 ζ (fun v hv hT =>
      V.holder_Dstar_K_dir hy' hΓ hKs hKb hv hT hβ0 hβ1 k0 ζ hZβ hZi hζs hζb hζm ((S.toDomSeq).sc_le y))
  · exact Gs_holder_transfer_dir S hU ha hGs 0 K k0 ν ζ (fun v hv hT =>
      V.holder_second_K_dir hy' hΓ hΛm hKs hKb hv hT hβ0 hβ1 hmod k0 ν ζ hZβ hZi hζs hζb hζm ((S.toDomSeq).sc_le y))


set_option maxHeartbeats 6400000 in
/-- **`thm:small-field`(viii) with (v), the interchanged source `‖ζ(G∇K)_{k₀}‖_β` for `G`, on the torus**: with the
hypotheses of `Gs_bounds_dir`, for `K = (K_ν)` supported in `Δ̃(y')` with `|K_ν| ≤ Γ`, `∇K = Σ_νD_{𝐔,ν}K_ν` on the
components at the spacing `1`, and `ζ` supported in `Δ̃(y)` (the block decomposition of `K`, `DsU_srcFw`, `shift_ref`,
and `Gs_holder_dir`). -/
theorem Gs_holder_fw_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
    ∃ c Ko C Ko' C' : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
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
        (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0),
      ∀ {y y' : Site NF}, y' ∈ detB S.toDomSeq →
        ∀ {K : Fin 4 → Fin 4 → Site NF → Mat} {Γ : ℝ}, 0 ≤ Γ →
        (∀ ν k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → K ν k x = 0) → (∀ ν x, nsq (fun k => K ν k x) ≤ Γ ^ 2) →
        ∀ {β : ℝ}, 0 < β → β < 1 → ∀ (k0 : Fin 4), ∀ (ζ : Site NF → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi →
        (∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) →
        (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β) →
        Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
            GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k0 x) ≤
          Ncb S * (SequenceAverages.a0 S ^ 2 * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
            (Kv S N δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) β * (16 * (S.L : ℝ) ^ 3 * (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁))) * (S.L : ℝ) ^ jj y *
              (Real.exp (7 / 8 * δ₁ * (8 * (S.L : ℝ) ^ 2 + S.L + 4)) * Real.exp (-(7 / 8 * δ₁ * S.dF y y'))) *
                (2 * Γ))))) := by
  classical
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hGH⟩ := Gs_holder_dir h₀ hh₀ G hGc hG hN
  refine ⟨c, Ko, C, Ko', C', hc', hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ ΩD H hwide hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  obtain ⟨-, hD, -⟩ := hGH S rfl hRM2' hRM18 hRM11 hR1' hn hGG ΩD H hwide hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  intro y y' hy' K Γ hΓ hsupp hbd β hβ0 hβ1 k0 ζ Zβ Zi hZβ hZi hζs hζb hζm
  set Gop := GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
  have hδ0 := hδ₁0
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hAd0 : ∀ (W' : (Matrix (Fin N) (Fin N) ℂ)ˣ), Ad W' (0 : Mat) = 0 := fun W' => by
    simpa using Ad_smul W' (0 : ℂ) (0 : Mat)
  set Kw : Fin 4 → Site NF → Fin 4 → Site NF → Mat := fun ν w k x =>
    if x ∈ Blk S.toDomSeq (jj w) w then K ν k x else 0
  have hdec : ∀ ν k, K ν k = fun x => ∑ w ∈ nearB S y', Kw ν w k x := fun ν k => by
    have := sum_blk_restrict S y' (fun (p : Fin 4 × Fin 4) => K p.1 p.2) fun p x hx => hsupp p.1 p.2 x (by
      have h0 : (0 : ℝ) ≤ (S.L : ℝ) ^ jj y' := by positivity
      linarith)
    exact congrFun this (ν, k)
  have hDsum : ∀ ν (s : Finset (Site NF)) (g : Site NF → Site NF → Mat),
      Dfw 1 (cfgX X) ν (fun x => ∑ w ∈ s, g w x) = ∑ w ∈ s, Dfw 1 (cfgX X) ν (g w) := fun ν s g => by
    funext x
    simp only [Dfw, Finset.sum_apply, Ad_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
  have hsrc : (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) =
      ∑ p ∈ (Finset.univ : Finset (Fin 4)) ×ˢ nearB S y',
        ((0 : Fin 4 → Site NF → Mat) + DsU S X (srcFw S X p.1 (fun k => Kw p.1 p.2 k))) := by
    funext μ z
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_product]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [show K ν μ = fun x => ∑ w ∈ nearB S y', Kw ν w μ x from hdec ν μ, hDsum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Pi.add_apply, Pi.zero_apply, zero_add, DsU_srcFw]
  have hGsum : ∀ x, ((ζ x : ℝ) : ℂ) • Gop (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k0 x =
      ∑ p ∈ (Finset.univ : Finset (Fin 4)) ×ˢ nearB S y', ((ζ x : ℝ) : ℂ) •
        Gop ((0 : Fin 4 → Site NF → Mat) + DsU S X (srcFw S X p.1 (fun k => Kw p.1 p.2 k))) k0 x := by
    intro x
    rw [hsrc, map_sum, Finset.sum_apply, Finset.sum_apply, Finset.smul_sum]
  simp only [hGsum]
  refine (holderNorm_sum_le S _ _).trans ?_
  set T := SequenceAverages.a0 S ^ 2 * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
    (Kv S N δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) β * (16 * (S.L : ℝ) ^ 3 * (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁))) * (S.L : ℝ) ^ jj y *
      (Real.exp (7 / 8 * δ₁ * (8 * (S.L : ℝ) ^ 2 + S.L + 4)) * Real.exp (-(7 / 8 * δ₁ * S.dF y y'))) * (2 * Γ))))
  have hCs : 0 ≤ CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁) := by
    have h1 : 0 < cDec S N δ0 α₁ η C Ko δ₁ := hc
    have h2 := H.CPg_nonneg_dir (N := N) (δ := δ0); unfold CsV; positivity
  have hKv : 0 ≤ Kv S N δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) β * (16 * (S.L : ℝ) ^ 3 * (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁))) := by
    have h1 := SFLocal.KH_ge β hβ1
    have h2 := SFLocal.KD_ge β hβ0 hβ1
    have hcc : 0 ≤ (S.toContSeq).c1 (1 / 2) δ₁ := by unfold Summation.ContSeq.c1; positivity
    have hCF : 0 ≤ CF S δ₁ := by unfold CF; positivity
    unfold Kv C2 CTh SFLocal.Ksfb SFLocal.Ksf
    have : (0 : ℝ) ≤ S.L := by positivity
    positivity
  have hpiece : ∀ p ∈ (Finset.univ : Finset (Fin 4)) ×ˢ nearB S y',
      Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
        Gop ((0 : Fin 4 → Site NF → Mat) + DsU S X (srcFw S X p.1 (fun k => Kw p.1 p.2 k))) k0 x) ≤ T := by
    rintro ⟨ν, w⟩ hp
    have hw : w ∈ nearB S y' := (Finset.mem_product.1 hp).2
    have hwB : w ∈ detB S.toDomSeq := (mem_filter.1 hw).1
    obtain ⟨w'', hw''B, hsupp'', hdist'', -⟩ := shift_ref S hwB ν
    have hsuppF : ∀ μ k x, (S.L : ℝ) ^ jj w'' ≤ (dinf x w'' : ℝ) →
        srcFw S X ν (fun k => Kw ν w k) μ k x = 0 := fun μ k x hx => by
      simp only [srcFw]
      rcases eq_or_ne μ ν with rfl | hne
      · simp only [Pi.single_eq_same, Kw]
        have : x + unit NF μ ∉ Blk S.toDomSeq (jj w) w := fun hm => absurd (hsupp'' x hm) (not_lt.2 hx)
        rw [if_neg this, hAd0, neg_zero]
      · rw [Pi.single_eq_of_ne hne]; rfl
    have hbdF : ∀ μ x, nsq (fun k => srcFw S X ν (fun k => Kw ν w k) μ k x) ≤ (2 * Γ) ^ 2 := fun μ x => by
      simp only [srcFw]
      rcases eq_or_ne μ ν with rfl | hne
      · simp only [Pi.single_eq_same]
        have hb : (nsq fun k => Kw μ w k (x + unit NF μ)) ≤ Γ ^ 2 := by
          simp only [Kw]; split_ifs
          · exact hbd μ _
          · simp [nsq, hs2, ntr]; positivity
        unfold nsq at hb ⊢
        calc ∑ k, hs2 (-Ad (cfgX X μ x) (Kw μ w k (x + unit NF μ))) ≤ ∑ k, 4 * hs2 (Kw μ w k (x + unit NF μ)) := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [← hs_sq, ← hs_sq, SupportCont.hs_neg]
              have h := H.hs_Ad_fw μ x (Kw μ w k (x + unit NF μ))
              have h0 := hs_nonneg (Ad (cfgX X μ x) (Kw μ w k (x + unit NF μ)))
              nlinarith
          _ = 4 * ∑ k, hs2 (Kw μ w k (x + unit NF μ)) := by rw [Finset.mul_sum]
          _ ≤ (2 * Γ) ^ 2 := by nlinarith
      · rw [Pi.single_eq_of_ne hne]
        simp [nsq, hs2, ntr]; positivity
    have hb := hD hw''B (by positivity : (0 : ℝ) ≤ 2 * Γ) hsuppF hbdF hβ0 hβ1 k0 ζ hZβ hZi hζs hζb hζm
    refine hb.trans ?_
    have hd1 := dF_nearB S H.hRM8 hw
    have ht1 := S.dF_triangle y w'' y'
    have ht2 := S.dF_triangle w'' w y'
    have hE : Real.exp (-(7 / 8 * δ₁ * S.dF y w'')) ≤
        Real.exp (7 / 8 * δ₁ * (8 * (S.L : ℝ) ^ 2 + S.L + 4)) * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : S.dF y y' ≤ S.dF y w'' + (8 * (S.L : ℝ) ^ 2 + S.L + 4) := by linarith
      nlinarith
    have ha0 : 0 ≤ SequenceAverages.a0 S ^ 2 := by positivity
    simp only [T]
    gcongr
  calc ∑ p ∈ (Finset.univ : Finset (Fin 4)) ×ˢ nearB S y', Transports.holderNorm S.L S.k SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
          Gop ((0 : Fin 4 → Site NF → Mat) + DsU S X (srcFw S X p.1 (fun k => Kw p.1 p.2 k))) k0 x)
      ≤ ∑ _p ∈ (Finset.univ : Finset (Fin 4)) ×ˢ nearB S y', T := Finset.sum_le_sum hpiece
    _ = (4 * ((nearB S y').card : ℝ)) * T := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    _ ≤ Ncb S * T := by
        have hT0 : 0 ≤ T := by simp only [T]; positivity
        refine mul_le_mul_of_nonneg_right ?_ hT0
        have := card_blocks_near S H.hRM8 y'
        simp only [Ncb]; linarith


set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(viii) with (v), `eq:propagator-second-holder` for `G` with `∇^*` in the place of the left
`∇`, on the torus** (`VecHyp.holder_second_bw_K_dir`, `Gs_holder_transfer_bw_dir`). -/
theorem Gs_holder_second_bw_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
    ∃ c Ko C Ko' C' : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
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
            Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (GsD S hG (fun _ => True)
              (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha (0 + DsU S X K) k0) x) ≤
          SequenceAverages.a0 S * ((2 + 8 * α₁ * (S.L : ℝ) ^ 2) * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
            (Real.sqrt N * (K2g S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β *
              Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * (Λm + Γ)))))) := by
  obtain ⟨c1, hc1, hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hV⟩ := vecHyp_dir h₀ hh₀ G hGc hG hN
  refine ⟨min c1 c, Ko, C, Ko', C', lt_min hc1 hc', hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ ΩD H hwide hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  obtain ⟨V, hU⟩ := hV S rfl hRM2' hRM18 hRM11 hR1' hn hGG ΩD H hwide hsmallTb hXc (lt_of_lt_of_le hαc (min_le_right _ _)) (hKαc.trans (min_le_right _ _))
    (hKαc'.trans (min_le_right _ _)) hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0
  obtain ⟨-, -, -, hGs⟩ := hB S rfl hRM2' hn hGG ΩD H hwide hRMb hRMs4 hsmallTb hXc (lt_of_lt_of_le hαc (min_le_left _ _)) ha
  intro y y' hy' K Γ Λm hΓ hΛm hKs hKb β hβ0 hβ1 hmod k0 ν ζ Zβ Zi hZβ hZi hζs hζb hζm
  exact Gs_holder_transfer_bw_dir S hU ha hGs 0 K k0 ν ζ (fun v hv hT =>
    V.holder_second_bw_K_dir hy' hΓ hΛm hKs hKb hv hT hβ0 hβ1 hmod k0 ν ζ hZβ hZi hζs hζb hζm ((S.toDomSeq).sc_le y))

set_option maxHeartbeats 3200000 in
/-- **`thm:small-field`(viii) with (v), `eq:propagator-second-holder` for `G` with `∇^*` on the left and `∇` on the
source, on the torus** (FINDINGS F504; `srcG_fw_decomp`, `Gs_holder_second_bw_dir` for each piece). -/
theorem Gs_holder_second_bwfw_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
    ∃ c Ko C Ko' C' : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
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
            Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k0) x) ≤
          NW S * (SequenceAverages.a0 S * ((2 + 8 * α₁ * (S.L : ℝ) ^ 2) * ((((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
            (Real.sqrt N * (K2g S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (Real.exp (7 / 8 * δ₁ * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * δ₁ * S.dF y y'))) * (Lw S α₁ Γ Λm + 2 * Γ)))))))) := by
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hGH⟩ := Gs_holder_second_bw_dir h₀ hh₀ G hGc hG hN
  refine ⟨c, Ko, C, Ko', C', hc', hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ ΩD H hwide hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  
  intro y y' hy' K Γ Λm hΓ hΛm hKs hKb β hβ0 hβ1 hmod k0 ν ζ Zβ Zi hZβ hZi hζs hζb hζm
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hRML : (S.L : ℝ) < RMS := by linarith
  have hα := H.hα0
  have hLw0 : 0 ≤ Lw S α₁ Γ Λm := by unfold Lw; positivity
  have hCs : 0 ≤ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) := by
    have h1 : 0 < cDec S N δ0 α₁ η C Ko δ₁ := hc
    have h2 := H.CPg_nonneg_dir (N := N) (δ := δ0); unfold CsV; positivity
  have hK0 : 0 ≤ K2g S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β := K2g_nonneg S hδ₁0.le hCs (by positivity) H.hα0 hβ0 hβ1
  rw [srcG_fw_decomp S H.hRM8 X hKs, map_sum]
  simp only [Finset.sum_apply, Dbw_sum, Finset.smul_sum]
  refine (holderNorm_sum_le S _ _).trans ?_
  set T := SequenceAverages.a0 S * ((2 + 8 * α₁ * (S.L : ℝ) ^ 2) * ((((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
    (Real.sqrt N * (K2g S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (Real.exp (7 / 8 * δ₁ * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * δ₁ * S.dF y y'))) * (Lw S α₁ Γ Λm + 2 * Γ)))))))
  have hpiece : ∀ w ∈ Wset S y', Transports.holderNorm S.L S.k SmallPlaquettes.triv β
      (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha (0 + DsU S X (pcG S X K w)) k0) x) ≤ T := by
    intro w hw
    have hwB : w ∈ detB S.toDomSeq := (mem_filter.1 hw).1
    obtain ⟨hs1, hs2', hs3⟩ := pcG_hyps H.hRM8 hR1' hRML H.hX H.hα0 (fun μ x => H.normX_le μ x)
      (fun μ x Z => H.hs_Ad_fw μ x Z) hw hΓ hΛm hβ0 (by linarith) hKb hmod
    have hb := hGH S rfl hRM2' hRM18 hRM11 hR1' hn hGG ΩD H hwide hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha hwB (by positivity : (0 : ℝ) ≤ 2 * Γ) hLw0 hs1 hs2' hβ0 hβ1 hs3 k0 ν ζ hZβ hZi hζs hζb hζm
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
(FINDINGS F504; `srcG_fw_decomp`, the third conclusion of `Gs_holder_dir` for each piece). -/
theorem Gs_holder_second_fw_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
    ∃ c Ko C Ko' C' : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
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
            Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k0) x) ≤
          NW S * (SequenceAverages.a0 S * ((((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
            (Real.sqrt N * (K2g S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (Real.exp (7 / 8 * δ₁ * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * δ₁ * S.dF y y'))) * (Lw S α₁ Γ Λm + 2 * Γ))))))) := by
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hGH⟩ := Gs_holder_dir h₀ hh₀ G hGc hG hN
  refine ⟨c, Ko, C, Ko', C', hc', hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ ΩD H hwide hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  obtain ⟨-, -, hS2⟩ := hGH S rfl hRM2' hRM18 hRM11 hR1' hn hGG ΩD H hwide hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  intro y y' hy' K Γ Λm hΓ hΛm hKs hKb β hβ0 hβ1 hmod k0 ν ζ Zβ Zi hZβ hZi hζs hζb hζm
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hRML : (S.L : ℝ) < RMS := by linarith
  have hα := H.hα0
  have hLw0 : 0 ≤ Lw S α₁ Γ Λm := by unfold Lw; positivity
  have hCs : 0 ≤ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) := by
    have h1 : 0 < cDec S N δ0 α₁ η C Ko δ₁ := hc
    have h2 := H.CPg_nonneg_dir (N := N) (δ := δ0); unfold CsV; positivity
  have hK0 : 0 ≤ K2g S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β := K2g_nonneg S hδ₁0.le hCs (by positivity) H.hα0 hβ0 hβ1
  rw [srcG_fw_decomp S H.hRM8 X hKs, map_sum]
  simp only [Finset.sum_apply, Dfw_sum, Finset.smul_sum]
  refine (holderNorm_sum_le S _ _).trans ?_
  set T := SequenceAverages.a0 S * ((((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
    (Real.sqrt N * (K2g S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (Real.exp (7 / 8 * δ₁ * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * δ₁ * S.dF y y'))) * (Lw S α₁ Γ Λm + 2 * Γ))))))
  have hpiece : ∀ w ∈ Wset S y', Transports.holderNorm S.L S.k SmallPlaquettes.triv β
      (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha (0 + DsU S X (pcG S X K w)) k0) x) ≤ T := by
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

/-- **`thm:small-field`(viii), the interchanges, on the torus**: with the hypotheses of `Gs_bounds_dir`,
`|D^*_{𝐔,ν}GJ(z)| ≤ a₀·2Le^{(7/8)δ₁(L+4)}C_ge^{-(7/8)δ₁d(y, y')}a_jF` and
`|G(Σ_νD_{𝐔,ν}K_ν)(z)| ≤ a₀²·8e^{(7/8)δ₁(L+2)}C_ve^{-(7/8)δ₁d(y, y')}a_jΓ`. -/
theorem Gs_interchange_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
    ∃ c Ko C Ko' C' : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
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
        (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0),
      (∀ {y y' z : Site NF}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq (jj y) y →
        ∀ {J : Fin 4 → Site NF → Mat} {F : ℝ}, 0 ≤ F →
        (∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → J k x = 0) →
        (∀ x, nsq (fun k => J k x) ≤ F ^ 2) → ∀ ν : Fin 4,
        √(nsq fun k => Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
            (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
              (J + DsU S X 0) k) z) ≤
          SequenceAverages.a0 S * (2 * S.L * Real.exp (7 / 8 * δ₁ * (S.L + 4)) *
            Cg S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * ((S.L : ℝ) ^ jj y * F))) ∧
      (∀ {y y' z : Site NF}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq (jj y) y →
        ∀ {K : Fin 4 → Fin 4 → Site NF → Mat} {Γ : ℝ}, 0 ≤ Γ →
        (∀ ν k x, x ∉ Blk S.toDomSeq (jj y') y' → K ν k x = 0) → (∀ ν x, nsq (fun k => K ν k x) ≤ Γ ^ 2) →
        √(nsq fun k => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
            (fun μ x => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) x) k z) ≤
          SequenceAverages.a0 S ^ 2 * (8 * Real.exp (7 / 8 * δ₁ * (S.L + 2)) * Cv S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) *
            Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * ((S.L : ℝ) ^ jj y * Γ))) := by
  obtain ⟨c1, hc1, hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hV⟩ := vecHyp_dir h₀ hh₀ G hGc hG hN
  refine ⟨min c1 c, Ko, C, Ko', C', lt_min hc1 hc', hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ ΩD H hwide hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  obtain ⟨V, hU⟩ := hV S rfl hRM2' hRM18 hRM11 hR1' hn hGG ΩD H hwide hsmallTb hXc (lt_of_lt_of_le hαc (min_le_right _ _)) (hKαc.trans (min_le_right _ _))
    (hKαc'.trans (min_le_right _ _)) hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0
  obtain ⟨-, -, -, hGs⟩ := hB S rfl hRM2' hn hGG ΩD H hwide hRMb hRMs4 hsmallTb hXc (lt_of_lt_of_le hαc (min_le_left _ _)) ha
  exact ⟨fun {_ _ _} hy hy' hz {_ _} hF hJs hJb ν => Gs_Dbw_of_dir S V hU ha hGs hy hy' hz hF hJs hJb ν,
    fun {_ _ _} hy hy' hz {_ _} hΓ hKs hKb => Gs_Dfw_src_of_dir S V hU ha hGs hy hy' hz hΓ hKs hKb⟩

set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(vi), the interchanged first group `‖h∇^*G(J + D^*K)‖₂` for `G`, on the torus**: with the
hypotheses of `Gs_bounds_dir`, for `J`, `K` supported in `Δ(y')` and `h` supported in `Δ(y)`. -/
theorem Gs_l2_bw_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
    ∃ c Ko C Ko' C' : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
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
        (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0),
      ∀ {y y' : Site NF}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq →
        ∀ {J : Fin 4 → Site NF → Mat} {K : Fin 4 → Fin 4 → Site NF → Mat},
        (∀ k x, x ∉ Blk S.toDomSeq (jj y') y' → J k x = 0) → (∀ μ k x, x ∉ Blk S.toDomSeq (jj y') y' → K μ k x = 0) →
        ∀ {h : Site NF → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) → (∀ x, |h x| ≤ Hh) →
        √(∑ x, h x ^ 2 * ∑ ν : Fin 4, nsq fun k => Dbw 1 (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha (J + DsU S X K) k) x) ≤
          SequenceAverages.a0 S ^ 2 * (12 * S.L * (Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y')) * Hh) *
            (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁) * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' * √(∑ x, nsq fun k => J k x) +
              √(∑ x, ∑ μ : Fin 4, nsq fun k => K μ k x)))) := by
  obtain ⟨c1, hc1, hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hV⟩ := vecHyp_dir h₀ hh₀ G hGc hG hN
  refine ⟨min c1 c, Ko, C, Ko', C', lt_min hc1 hc', hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ ΩD H hwide hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  obtain ⟨V, hU⟩ := hV S rfl hRM2' hRM18 hRM11 hR1' hn hGG ΩD H hwide hsmallTb hXc (lt_of_lt_of_le hαc (min_le_right _ _)) (hKαc.trans (min_le_right _ _))
    (hKαc'.trans (min_le_right _ _)) hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0
  obtain ⟨-, -, -, hGs⟩ := hB S rfl hRM2' hn hGG ΩD H hwide hRMb hRMs4 hsmallTb hXc (lt_of_lt_of_le hαc (min_le_left _ _)) ha
  exact fun {_ _} hy hy' {_ _} hJs hKs {_ _} hHh hhs hhb => Gs_l2_bw_of_dir S V hU ha hGs hy hy' hJs hKs hHh hhs hhb

set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(vi), the second group with `∇^*` on the left for `G`, on the torus**: with the hypotheses of
`Gs_bounds_dir`, for `J` supported in `Δ(y')` and `h` supported in `Δ(y)`, `‖h∇^*∇GJ‖₂`, `‖h∇∇^*GJ‖₂`,
`‖h∇^*∇^*GJ‖₂ ≤ ‖h‖_∞K₂^{L²,b}e^{-(7/8)δ₁d(y, y')}‖J‖₂`. -/
theorem Gs_l2_second_bw_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
    ∃ c Ko C Ko' C' : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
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
        (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0),
      ∀ {y y' : Site NF}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq →
        ∀ {J : Fin 4 → Site NF → Mat}, (∀ k x, x ∉ Blk S.toDomSeq (jj y') y' → J k x = 0) →
        ∀ {h : Site NF → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) → (∀ x, |h x| ≤ Hh) →
        (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
            (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha (J + DsU S X 0) k)) x) ≤
          Hh * (K2Lb S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
            √(∑ x, nsq fun k => J k x))) ∧
        (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
            (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha (J + DsU S X 0) k)) x) ≤
          Hh * (K2Lb S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
            √(∑ x, nsq fun k => J k x))) ∧
        (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
            (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha (J + DsU S X 0) k)) x) ≤
          Hh * (K2Lb S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
            √(∑ x, nsq fun k => J k x))) := by
  obtain ⟨c1, hc1, hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hV⟩ := vecHyp_dir h₀ hh₀ G hGc hG hN
  refine ⟨min c1 c, Ko, C, Ko', C', lt_min hc1 hc', hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ ΩD H hwide hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  obtain ⟨V, hU⟩ := hV S rfl hRM2' hRM18 hRM11 hR1' hn hGG ΩD H hwide hsmallTb hXc (lt_of_lt_of_le hαc (min_le_right _ _)) (hKαc.trans (min_le_right _ _))
    (hKαc'.trans (min_le_right _ _)) hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0
  obtain ⟨-, -, -, hGs⟩ := hB S rfl hRM2' hn hGG ΩD H hwide hRMb hRMs4 hsmallTb hXc (lt_of_lt_of_le hαc (min_le_left _ _)) ha
  exact fun {_ _} hy hy' {_} hJs {_ _} hHh hhs hhb => Gs_l2_second_bw_of_dir S V hU ha hGs hy hy' hJs hHh hhs hhb

set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(vi), the second group, `‖h∇∇GJ‖₂`, for `G` on the torus**: with the hypotheses of
`Gs_bounds_dir`, for `J` supported in `Δ(y')` and `h` supported in `Δ(y)`,
`‖h∇∇GJ‖₂ ≤ ‖h‖_∞K₂^{L²}e^{-(7/8)δ₁d(y, y')}‖J‖₂`, the differences at the spacing `a₀`. -/
theorem Gs_l2_second_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
    ∃ c Ko C Ko' C' : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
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
        (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0),
      ∀ {y y' : Site NF}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq →
        ∀ {J : Fin 4 → Site NF → Mat}, (∀ k x, x ∉ Blk S.toDomSeq (jj y') y' → J k x = 0) →
        ∀ {h : Site NF → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) → (∀ x, |h x| ≤ Hh) →
        √(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
            (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha (J + DsU S X 0) k)) x) ≤
          Hh * (K2L S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
            √(∑ x, nsq fun k => J k x)) := by
  obtain ⟨c1, hc1, hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hV⟩ := vecHyp_dir h₀ hh₀ G hGc hG hN
  refine ⟨min c1 c, Ko, C, Ko', C', lt_min hc1 hc', hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ ΩD H hwide hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  obtain ⟨V, hU⟩ := hV S rfl hRM2' hRM18 hRM11 hR1' hn hGG ΩD H hwide hsmallTb hXc (lt_of_lt_of_le hαc (min_le_right _ _)) (hKαc.trans (min_le_right _ _))
    (hKαc'.trans (min_le_right _ _)) hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0
  obtain ⟨-, -, -, hGs⟩ := hB S rfl hRM2' hn hGG ΩD H hwide hRMb hRMs4 hsmallTb hXc (lt_of_lt_of_le hαc (min_le_left _ _)) ha
  exact fun {_ _} hy hy' {_} hJs {_ _} hHh hhs hhb => Gs_l2_second_of_dir S V hU ha hGs hy hy' hJs hHh hhs hhb

/-- **`thm:small-field`(vi), first group, for `G`, on the torus**: with the hypotheses of `Gs_bounds_dir`, for `J`,
`K` supported in `Δ(y')` and `h` supported in `Δ(y)`, `‖hG(J + D^*K)‖₂ ≤ a₀²a_je^{2δ₁}e^{-δ₁d}‖h‖_∞M₂` and
`‖h∇G(J + D^*K)‖₂ ≤ a₀²·3Le^{2δ₁}e^{-δ₁d}‖h‖_∞M₂`, `M₂ = C_*e^{2δ₁}(a_{j'}‖J‖₂ + ‖K‖₂)`. -/
theorem Gs_l2_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
    ∃ c Ko C Ko' C' : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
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
        (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0),
      ∀ {y y' : Site NF}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq →
        ∀ {J : Fin 4 → Site NF → Mat} {K : Fin 4 → Fin 4 → Site NF → Mat},
        (∀ k x, x ∉ Blk S.toDomSeq (jj y') y' → J k x = 0) → (∀ μ k x, x ∉ Blk S.toDomSeq (jj y') y' → K μ k x = 0) →
        ∀ {h : Site NF → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) → (∀ x, |h x| ≤ Hh) →
        √(∑ x, h x ^ 2 * nsq fun k => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha (J + DsU S X K) k x) ≤
          SequenceAverages.a0 S ^ 2 * ((S.L : ℝ) ^ jj y * Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y')) * Hh *
            (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁) * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' * √(∑ x, nsq fun k => J k x) +
              √(∑ x, ∑ μ : Fin 4, nsq fun k => K μ k x)))) ∧
        √(∑ x, h x ^ 2 * ∑ ν : Fin 4, nsq fun k => Dfw 1 (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha (J + DsU S X K) k) x) ≤
          SequenceAverages.a0 S ^ 2 * (3 * S.L * (Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y')) * Hh) *
            (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁) * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' * √(∑ x, nsq fun k => J k x) +
              √(∑ x, ∑ μ : Fin 4, nsq fun k => K μ k x)))) := by
  obtain ⟨c1, hc1, hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hV⟩ := vecHyp_dir h₀ hh₀ G hGc hG hN
  refine ⟨min c1 c, Ko, C, Ko', C', lt_min hc1 hc', hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ ΩD H hwide hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  obtain ⟨V, hU⟩ := hV S rfl hRM2' hRM18 hRM11 hR1' hn hGG ΩD H hwide hsmallTb hXc (lt_of_lt_of_le hαc (min_le_right _ _)) (hKαc.trans (min_le_right _ _))
    (hKαc'.trans (min_le_right _ _)) hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0
  obtain ⟨-, -, -, hGs⟩ := hB S rfl hRM2' hn hGG ΩD H hwide hRMb hRMs4 hsmallTb hXc (lt_of_lt_of_le hαc (min_le_left _ _)) ha
  exact fun {_ _} hy hy' {_ _} hJs hKs {_ _} hHh hhs hhb => Gs_l2_of_dir S V hU ha hGs hy hy' hJs hKs hHh hhs hhb

/-- **`thm:small-field`(v), `eq:propagator-second` for `G`, on the torus**: with the hypotheses of `Gs_bounds_dir`,
for `K` supported in `Δ̃(y')` with `|K_μ| ≤ Γ` and the modulus `Λ_m` of its components at the exponent `β ≤ 1/2` and
the scale `j'`, and `z ∈ Δ(y)`, `|D_{𝐔,ν}GD^*_𝐔K(z)| ≤ a₀C₂ₙe^{-(7/8)δ₁d(y, y')}(Λ_m + Γ)`. -/
theorem Gs_second_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
    ∃ c Ko C Ko' C' : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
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
        (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0),
      ∀ {y y' z : Site NF}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq (jj y) y →
        ∀ {K : Fin 4 → Fin 4 → Site NF → Mat} {Γ Λm β : ℝ}, 0 ≤ Γ → 0 ≤ Λm → 0 < β → β ≤ 1 / 2 →
        (∀ μ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) →
        (∀ μ k (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
          hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β) → ∀ ν : Fin 4,
        √(nsq fun k => Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha (0 + DsU S X K) k) z) ≤
          SequenceAverages.a0 S * (SFBHyp.C2nd S N 4 δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β *
            Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * (Λm + Γ)) := by
  obtain ⟨c1, hc1, hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hV⟩ := vecHyp_dir h₀ hh₀ G hGc hG hN
  refine ⟨min c1 c, Ko, C, Ko', C', lt_min hc1 hc', hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ ΩD H hwide hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  obtain ⟨V, hU⟩ := hV S rfl hRM2' hRM18 hRM11 hR1' hn hGG ΩD H hwide hsmallTb hXc (lt_of_lt_of_le hαc (min_le_right _ _)) (hKαc.trans (min_le_right _ _))
    (hKαc'.trans (min_le_right _ _)) hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0
  obtain ⟨-, -, -, hGs⟩ := hB S rfl hRM2' hn hGG ΩD H hwide hRMb hRMs4 hsmallTb hXc (lt_of_lt_of_le hαc (min_le_left _ _)) ha
  exact fun {_ _ _} hy hy' hz {_ _ _ _} hΓ hΛm hβ0 hβ1 hKs hKb hmod ν =>
    Gs_second_of_dir S V hU ha hGs hy hy' hz hΓ hΛm hβ0 hβ1 hKs hKb hmod ν

set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(v), `eq:propagator-second` for `G` with `∇^*` in the place of the left `∇`, on the
torus**: `|D^*_{𝐔,ν}GD^*_𝐔K(z)| ≤ 2e^{(7/8)δ₁(L+4)}a₀C₂ₙ(Λ_m + Γ)e^{-(7/8)δ₁d(y, y')}` (`Gs_second_dir` at
`z - e_ν`, `bw_of_fw_nsq`). -/
theorem Gs_second_bw_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
    ∃ c Ko C Ko' C' : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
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
        (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0),
      ∀ {y y' z : Site NF}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq (jj y) y →
        ∀ {K : Fin 4 → Fin 4 → Site NF → Mat} {Γ Λm β : ℝ}, 0 ≤ Γ → 0 ≤ Λm → 0 < β → β ≤ 1 / 2 →
        (∀ μ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) →
        (∀ μ k (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
          hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β) → ∀ ν : Fin 4,
        √(nsq fun k => Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha (0 + DsU S X K) k) z) ≤
          2 * Real.exp (7 / 8 * δ₁ * (S.L + 4)) * (SequenceAverages.a0 S * (SFBHyp.C2nd S N 4 δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (Λm + Γ))) *
            Real.exp (-(7 / 8 * δ₁ * S.dF y y')) := by
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hGS⟩ := Gs_second_dir h₀ hh₀ G hGc hG hN
  refine ⟨c, Ko, C, Ko', C', hc', hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ ΩD H hwide hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  intro y y' z hy hy' hz K Γ Λm β hΓ hΛm hβ0 hβ1 hKs hKb hmod ν
  exact bw_of_fw_nsq S hR1' hδ₁0.le _ (cfgX X) (fun μ x Z => H.hs_Ad_bw μ x Z) _ ν
    (fun y₁ hy₁ x₁ hx₁ => (hGS S rfl hRM2' hRM18 hRM11 hR1' hn hGG ΩD H hwide hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
      hy₁ hy' hx₁ hΓ hΛm hβ0 hβ1 hKs hKb hmod ν).trans (le_of_eq (by ring))) hy hz

set_option maxHeartbeats 3200000 in
/-- **`thm:small-field`(viii) with (v), `eq:propagator-second` for `G` with the source-side `∇`, on the torus**
(FINDINGS F504; `srcG_fw_decomp`, `Gs_second_dir` for each piece). -/
theorem Gs_second_fw_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
    ∃ c Ko C Ko' C' : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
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
        (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0),
      ∀ {y y' z : Site NF}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq (jj y) y →
        ∀ {K : Fin 4 → Fin 4 → Site NF → Mat} {Γ Λm β : ℝ}, 0 ≤ Γ → 0 ≤ Λm → 0 < β → β ≤ 1 / 2 →
        (∀ μ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) →
        (∀ μ k (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
          hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β) → ∀ ν : Fin 4,
        √(nsq fun k => Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k) z) ≤
          NW S * (SequenceAverages.a0 S * (SFBHyp.C2nd S N 4 δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (Real.exp (7 / 8 * δ₁ * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * δ₁ * S.dF y y'))) *
            (Lw S α₁ Γ Λm + 2 * Γ))) := by
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hGS⟩ := Gs_second_dir h₀ hh₀ G hGc hG hN
  refine ⟨c, Ko, C, Ko', C', hc', hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ ΩD H hwide hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  intro y y' z hy hy' hz K Γ Λm β hΓ hΛm hβ0 hβ1 hKs hKb hmod ν
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hRML : (S.L : ℝ) < RMS := by linarith
  have hα := H.hα0
  have hLw0 : 0 ≤ Lw S α₁ Γ Λm := by unfold Lw; positivity
  have hCs : 0 ≤ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) := by
    have h1 : 0 < cDec S N δ0 α₁ η C Ko δ₁ := hc
    have h2 := H.CPg_nonneg_dir (N := N) (δ := δ0); unfold CsV; positivity
  have hC0 : 0 ≤ SFBHyp.C2nd S N 4 δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β :=
    C2nd_nonneg S hδ₁0.le hCs (by positivity) H.hα0 hβ0 (by linarith) 4
  rw [srcG_fw_decomp S H.hRM8 X hKs, map_sum]
  simp only [Finset.sum_apply, Dfw_sum]
  refine (sqrt_nsq_fsum_le _ _).trans ?_
  set T := SequenceAverages.a0 S * (SFBHyp.C2nd S N 4 δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (Real.exp (7 / 8 * δ₁ * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * δ₁ * S.dF y y'))) * (Lw S α₁ Γ Λm + 2 * Γ))
  have hpiece : ∀ w ∈ Wset S y', √(nsq fun k => Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
      (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha (0 + DsU S X (pcG S X K w)) k) z) ≤ T := by
    intro w hw
    have hwB : w ∈ detB S.toDomSeq := (mem_filter.1 hw).1
    obtain ⟨hs1, hs2', hs3⟩ := pcG_hyps H.hRM8 hR1' hRML H.hX H.hα0 (fun μ x => H.normX_le μ x)
      (fun μ x Z => H.hs_Ad_fw μ x Z) hw hΓ hΛm hβ0 (by linarith) hKb hmod
    have hb := hGS S rfl hRM2' hRM18 hRM11 hR1' hn hGG ΩD H hwide hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha hy hwB hz (by positivity : (0 : ℝ) ≤ 2 * Γ) hLw0 hβ0 hβ1 hs1 hs2' hs3 ν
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
on the torus** (`Gs_second_fw_dir` at `z - e_ν`, `bw_of_fw_nsq`). -/
theorem Gs_second_bwfw_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
    ∃ c Ko C Ko' C' : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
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
        (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0),
      ∀ {y y' z : Site NF}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq (jj y) y →
        ∀ {K : Fin 4 → Fin 4 → Site NF → Mat} {Γ Λm β : ℝ}, 0 ≤ Γ → 0 ≤ Λm → 0 < β → β ≤ 1 / 2 →
        (∀ μ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) →
        (∀ μ k (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
          hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β) → ∀ ν : Fin 4,
        √(nsq fun k => Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k) z) ≤
          2 * Real.exp (7 / 8 * δ₁ * (S.L + 4)) * (NW S * (SequenceAverages.a0 S * (SFBHyp.C2nd S N 4 δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β *
            Real.exp (7 / 8 * δ₁ * (16 * (S.L : ℝ) ^ 2 + S.L)) * (Lw S α₁ Γ Λm + 2 * Γ)))) *
              Real.exp (-(7 / 8 * δ₁ * S.dF y y')) := by
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hGF⟩ := Gs_second_fw_dir h₀ hh₀ G hGc hG hN
  refine ⟨c, Ko, C, Ko', C', hc', hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ ΩD H hwide hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  intro y y' z hy hy' hz K Γ Λm β hΓ hΛm hβ0 hβ1 hKs hKb hmod ν
  exact bw_of_fw_nsq S hR1' hδ₁0.le _ (cfgX X) (fun μ x Z => H.hs_Ad_bw μ x Z) (fun k => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k) ν
    (fun y₁ hy₁ x₁ hx₁ => (hGF S rfl hRM2' hRM18 hRM11 hR1' hn hGG ΩD H hwide hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
      hy₁ hy' hx₁ hΓ hΛm hβ0 hβ1 hKs hKb hmod ν).trans (le_of_eq (by ring))) hy hz

end SFBounds
end CoreLean

end
