/-
`thm:small-field` for a Dirichlet domain `Ω_D` (BALABAN_CORE.tex, `def:dirichlet-domain`), the first part of the
torus theorems with the operators of the domain: the decay and the pointwise bounds of `G` from the compressed
fine-model inverse (`Gs_decay_dir`, `Gs_values_of_dir`, …, `Gs_second_of_dir`), the Hölder transfers of the vector
hypotheses (`VecHypD`), and the Hölder norms of `G` (`Gs_holder_transfer_dir`, …); the block-`L²` estimates and the
assembled theorems are in `SFDirichletTorus3`.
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

end SFBounds
end CoreLean

end
