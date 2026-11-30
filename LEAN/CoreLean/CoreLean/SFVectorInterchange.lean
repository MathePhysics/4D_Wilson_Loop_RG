/-
The interchange of the differences in the bounds (viii) of `thm:small-field` for the operator `G` on `1`-forms
(the remark after `thm:propagators`, the differences acting on the components), at the concrete operator on the
torus, from `Gs_gradient_of`, `Gs_values_of` and `eq:sf-interchange` (`Dbw_eq_Dfw`, `Dfw_eq_Dbw`).

* `Gs_Dbw_of`: `|D^*_{𝐔,ν}GJ(z)| ≤ a₀·2Le^{(7/8)δ₁(L+4)}C_ge^{-(7/8)δ₁d(y, y')}a_jF`;
* `Gs_Dfw_src_of`: `|G(Σ_νD_{𝐔,ν}K_ν)(z)| ≤ a₀²·8e^{(7/8)δ₁(L+2)}C_ve^{-(7/8)δ₁d(y, y')}a_jΓ` for `K` supported in
  `Δ(y')` (at `j(y') = 0` the sources are placed in the blocks of `y(y' - e_ν)`, as in F502).
-/
import CoreLean.SFVectorLap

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

omit S in
/-- `|v + w| ≤ |v| + |w|` for families. -/
lemma sqrt_nsq_add_le {m : ℕ} [NeZero N] (v w : Fin m → Mat) : √(nsq fun k => v k + w k) ≤ √(nsq v) + √(nsq w) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  have h := norm_add_le (vecOf (N := N) v) (vecOf (N := N) w)
  have e : (vecOf (N := N) fun k => v k + w k) = vecOf v + vecOf w := by ext p; rfl
  rw [← e, norm_vecOf_eq, norm_vecOf_eq, norm_vecOf_eq] at h
  have : Real.sqrt N * √(nsq fun k => v k + w k) ≤ Real.sqrt N * (√(nsq v) + √(nsq w)) := by linarith
  exact le_of_mul_le_mul_left this hsN

omit S in
lemma sqrt_nsq_sum_le {m : ℕ} [NeZero N] (w : Fin 4 → Fin m → Mat) :
    √(nsq fun k => ∑ ν, w ν k) ≤ ∑ ν, √(nsq (w ν)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  have h := norm_sum_le (univ : Finset (Fin 4)) fun ν => vecOf (N := N) (w ν)
  have e : (vecOf (N := N) fun k => ∑ ν, w ν k) = ∑ ν, vecOf (w ν) := vecOf_sumM _ _
  rw [← e, norm_vecOf_eq] at h
  simp only [norm_vecOf_eq, ← Finset.mul_sum] at h
  exact le_of_mul_le_mul_left h hsN

/-- `C₂`, `C_g`, `C_v` are nonnegative for nonnegative `C_*`, `C_𝒩`, `δ₁`, `α₁`. -/
lemma consts_nonneg {δ₁ Cs CN α₁ : ℝ} (hδ : 0 ≤ δ₁) (hCs : 0 ≤ Cs) (hCN : 0 ≤ CN) (hα : 0 ≤ α₁) :
    0 ≤ C2 S δ₁ Cs CN ∧ 0 ≤ Cg S δ₁ Cs CN α₁ ∧ 0 ≤ Cv S δ₁ Cs CN := by
  have hL : (0 : ℝ) ≤ S.L := by positivity
  have hc1 : 0 ≤ (S.toContSeq).c1 (1 / 2) δ₁ := by unfold Summation.ContSeq.c1; positivity
  have hCF : 0 ≤ CF S δ₁ := by unfold CF; positivity
  have hCTh : 0 ≤ CTh S δ₁ Cs := by
    unfold CTh
    have h1 : 0 ≤ Cs * CF S δ₁ * (S.L : ℝ) ^ 3 := mul_nonneg (mul_nonneg hCs hCF) (by positivity)
    have h2 : (0 : ℝ) ≤ 25 * S.L + (S.L : ℝ) ^ 6 + (S.L : ℝ) ^ 4 := by positivity
    exact mul_nonneg (by linarith) (Real.exp_pos _).le
  have hKsf : 0 ≤ Ksf CN := by unfold Ksf; linarith
  have hKH := KH_ge (1 / 2) (by norm_num)
  have hKD := KD_ge (1 / 2) (by norm_num) (by norm_num)
  have hKsfb : 0 ≤ Ksfb CN (1 / 2) := by
    unfold Ksfb; exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (by linarith)
  have hCd : 0 ≤ Cd S δ₁ Cs CN := by unfold Cd; exact add_nonneg (by positivity) (mul_nonneg hKsfb hCTh)
  have hC2 : 0 ≤ C2 S δ₁ Cs CN := by unfold C2; exact add_nonneg (by positivity) (mul_nonneg hKsf hCTh)
  refine ⟨hC2, ?_, ?_⟩
  · unfold Cg
    exact mul_nonneg (mul_nonneg (by positivity) hCs)
      (add_nonneg hCd (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hα) (by positivity)) hC2))
  · unfold Cv
    exact mul_nonneg (mul_nonneg (by positivity) hCs) hC2

/-- **`∇^*G` at the concrete operator** (`thm:small-field`(viii), interchange): with the backward difference at the
spacing `a₀`, `|D^*_{𝐔,ν}GJ(z)| ≤ a₀·2Le^{(7/8)δ₁(L+4)}C_ge^{-(7/8)δ₁d(y, y')}a_jF`. -/
theorem Gs_Dbw_of [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Fin 4 → Site NF → Mat}
    {α₁ η δ0 δ₁ c CN : ℝ} (V : VecHyp S hG X (Wf S (cfgX X)) (QOpc S X) α₁ η δ0 δ₁ c CN)
    (hU : IsUnit (ckern (piF1 hG Set.univ) (TU S hG X (Wf S (cfgX X)) (QOpc S X))))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (piF1 hG Set.univ) (TU S hG X (Wf S (cfgX X)) (QOpc S X)))
    {y y' z : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    (hz : z ∈ Blk S.toDomSeq (jj y) y) {J : Fin 4 → Site NF → Mat} {F : ℝ} (hF : 0 ≤ F)
    (hJs : ∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → J k x = 0)
    (hJb : ∀ x, nsq (fun k => J k x) ≤ F ^ 2) (ν : Fin 4) :
    √(nsq fun k => Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
        (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
          (J + DsU S X 0) k) z) ≤
      SequenceAverages.a0 S * (2 * S.L * Real.exp (7 / 8 * δ₁ * (S.L + 4)) *
        Cg S δ₁ (CsV S N δ0 α₁ c) CN α₁ * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * ((S.L : ℝ) ^ jj y * F)) := by
  have hRM1 : 1 ≤ S.R * S.L ^ S.mM := by have := Nat.one_le_pow S.mM S.L S.Lpos; nlinarith [S.one_le_R]
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ha0 := SequenceAverages.a0_pos S
  have hδ := V.hδ₁0
  set z₁ := z - unit NF ν with hz₁
  set y₁ := bc S.toDomSeq z₁
  set Gv := Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
    (J + DsU S X 0)
  have hg := Gs_gradient_of S V hU ha hGs (bc_mem_detB S z₁) hy' (mem_blk_bc S z₁) hF hJs hJb ν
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
theorem Gs_Dfw_src_of [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Fin 4 → Site NF → Mat}
    {α₁ η δ0 δ₁ c CN : ℝ} (V : VecHyp S hG X (Wf S (cfgX X)) (QOpc S X) α₁ η δ0 δ₁ c CN)
    (hU : IsUnit (ckern (piF1 hG Set.univ) (TU S hG X (Wf S (cfgX X)) (QOpc S X))))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (piF1 hG Set.univ) (TU S hG X (Wf S (cfgX X)) (QOpc S X)))
    {y y' z : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    (hz : z ∈ Blk S.toDomSeq (jj y) y) {K : Fin 4 → Fin 4 → Site NF → Mat} {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (hKs : ∀ ν k x, x ∉ Blk S.toDomSeq (jj y') y' → K ν k x = 0) (hKb : ∀ ν x, nsq (fun k => K ν k x) ≤ Γ ^ 2) :
    √(nsq fun k => Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
        (fun μ x => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) x) k z) ≤
      SequenceAverages.a0 S ^ 2 * (8 * Real.exp (7 / 8 * δ₁ * (S.L + 2)) * Cv S δ₁ (CsV S N δ0 α₁ c) CN *
        Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * ((S.L : ℝ) ^ jj y * Γ)) := by
  have hRM1 : 1 ≤ S.R * S.L ^ S.mM := by have := Nat.one_le_pow S.mM S.L S.Lpos; nlinarith [S.one_le_R]
  have ha0 := SequenceAverages.a0_pos S
  have hδ := V.hδ₁0
  have hCv : 0 ≤ Cv S δ₁ (CsV S N δ0 α₁ c) CN :=
    (consts_nonneg S hδ.le (zero_le_one.trans V.CsV_ge_one) V.hCN V.H.hα0).2.2
  set K' : Fin 4 → Fin 4 → Site NF → Mat := fun ν μ x => -Ad (cfgX X ν x) (K ν μ (x + unit _ ν)) with hK'
  set Gop := Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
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
      have h := Gs_values_of S V hU ha hGs hy (bc_mem_detB S _) hz le_rfl h2Γ (fun _ _ _ => rfl) hsupp''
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
      have h := Gs_values_of S V hU ha hGs hy hy' hz le_rfl h2Γ hJ0 hsupp' (fun x => by simp [nsq, hs2, ntr]) hb2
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

/-- **`thm:small-field`(viii), the interchanges, on the torus**: with the hypotheses of `Gs_bounds_torus`,
`|D^*_{𝐔,ν}GJ(z)| ≤ a₀·2Le^{(7/8)δ₁(L+4)}C_ge^{-(7/8)δ₁d(y, y')}a_jF` and
`|G(Σ_νD_{𝐔,ν}K_ν)(z)| ≤ a₀²·8e^{(7/8)δ₁(L+2)}C_ve^{-(7/8)δ₁d(y, y')}a_jΓ`. -/
theorem Gs_interchange_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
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
        ∀ {J : Fin 4 → Site NF → Mat} {F : ℝ}, 0 ≤ F →
        (∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → J k x = 0) →
        (∀ x, nsq (fun k => J k x) ≤ F ^ 2) → ∀ ν : Fin 4,
        √(nsq fun k => Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
            (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
              (J + DsU S X 0) k) z) ≤
          SequenceAverages.a0 S * (2 * S.L * Real.exp (7 / 8 * δ₁ * (S.L + 4)) *
            Cg S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * ((S.L : ℝ) ^ jj y * F))) ∧
      (∀ {y y' z : Site NF}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq (jj y) y →
        ∀ {K : Fin 4 → Fin 4 → Site NF → Mat} {Γ : ℝ}, 0 ≤ Γ →
        (∀ ν k x, x ∉ Blk S.toDomSeq (jj y') y' → K ν k x = 0) → (∀ ν x, nsq (fun k => K ν k x) ≤ Γ ^ 2) →
        √(nsq fun k => Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
            (fun μ x => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) x) k z) ≤
          SequenceAverages.a0 S ^ 2 * (8 * Real.exp (7 / 8 * δ₁ * (S.L + 2)) * Cv S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) *
            Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * ((S.L : ℝ) ^ jj y * Γ))) := by
  obtain ⟨c1, hc1, hB⟩ := ops_bridge_torus h₀ hh₀ G hGc hG
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hV⟩ := vecHyp_torus h₀ hh₀ G hGc hG hN
  refine ⟨min c1 c, Ko, C, Ko', C', lt_min hc1 hc', hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ H hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  obtain ⟨V, hU⟩ := hV S rfl hRM2' hRM18 hRM11 hR1' hn hGG H hsmallTb hXc (lt_of_lt_of_le hαc (min_le_right _ _)) (hKαc.trans (min_le_right _ _))
    (hKαc'.trans (min_le_right _ _)) hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0
  obtain ⟨-, -, hGs⟩ := hB S rfl hRM2' hn hGG H hRMb hRMs4 hsmallTb hXc (lt_of_lt_of_le hαc (min_le_left _ _)) ha
  exact ⟨fun {_ _ _} hy hy' hz {_ _} hF hJs hJb ν => Gs_Dbw_of S V hU ha hGs hy hy' hz hF hJs hJb ν,
    fun {_ _ _} hy hy' hz {_ _} hΓ hKs hKb => Gs_Dfw_src_of S V hU ha hGs hy hy' hz hΓ hKs hKb⟩

end SFBounds
end CoreLean

end
