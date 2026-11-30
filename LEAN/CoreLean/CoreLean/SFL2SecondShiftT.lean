/-
`thm:small-field`(vi), the second group with `∇^*` in the places of `∇` on the left, at the concrete operators:
`‖h∇^*∇G'λ‖₂`, `‖h∇∇^*G'λ‖₂`, `‖h∇^*∇^*G'λ‖₂` on the torus (`Gp_l2_second_bw_torus`), and the same for `G` from
`VecHyp` (`Gs_l2_second_bw_of`), from `SFBHyp.l2_second_bw_f`.
-/
import CoreLean.SFL2SecondShift

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  PartitionUnity RegularAverages AxialStraightLattice BoxGeometry ConcretePairing SFLocal SequenceOperators
  CompressedInverse

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option hygiene false in
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
set_option hygiene false in
local notation "jj" => (S.toDomSeq).sc

set_option maxHeartbeats 3200000 in
/-- **`thm:small-field`(vi), the second group with `∇^*` on the left, for `G'` on the torus**: for `λ` supported in
`Δ(y')` and `h` supported in `Δ(y)`, `‖h∇^*∇G'λ‖₂`, `‖h∇∇^*G'λ‖₂`, `‖h∇^*∇^*G'λ‖₂ ≤
‖h‖_∞K₂^{L²,b}e^{-(7/8)δd(y, y')}‖λ‖₂`, the differences at the spacing `a₀`. -/
theorem Gp_l2_second_bw_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η Set.univ δ)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
      {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
      (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh)
      {lam : Site NF → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ x, x ∉ Blk S.toDomSeq (jj y') y' → lam x = 0),
      (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
          (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ lam)) x)) ≤
        Hh * (K2Lb S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * S.dF y y')) *
          √(∑ x, hs2 (lam x)))) ∧
      (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
          (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ lam)) x)) ≤
        Hh * (K2Lb S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * S.dF y y')) *
          √(∑ x, hs2 (lam x)))) ∧
      (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
          (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ lam)) x)) ≤
        Hh * (K2Lb S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * S.dF y y')) *
          √(∑ x, hs2 (lam x)))) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_torus h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ H hRMb hRMs4 hsmallT hXc hαc y y' hy hy' h Hh hHh hhs hhb lam hls => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  obtain ⟨hGp, -, -⟩ := hB S rfl hRM hn hGG H hRMb hRMs4 hsmallT hXc hαc ha
  have hUc := cfgX_mem_Gc S hXc
  have hsuppΔ : ∀ x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → x ∉ Blk S.toDomSeq (jj y') y' :=
    fun x hx hm => absurd (dinf_lt_of_blk S hm) (not_lt.2 hx)
  have Hb1 := H.sfbHyp hy' (f := lam) (g := 0) (F := √(∑ x, hs2 (lam x))) (G := 0) (Real.sqrt_nonneg _) le_rfl
    (fun x hx => hls x (hsuppΔ x hx)) (fun μ x _ => rfl)
    (fun x => by
      rw [hs]; exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun x => hs2 (lam x)) (fun _ _ => hs2_nonneg _)
        (Finset.mem_univ x)))
    (fun μ x => by simp [hs, hs2, ntr])
  obtain ⟨b1, b2, b3⟩ := Hb1.l2_second_bw_f (fun k μ x => rfl) hy (fun k x hx => hls x hx) hHh hhs hhb
  simp only [nsq_one, map_zero, add_zero] at b1 b2 b3
  set u1 := Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) Set.univ lam
  have hπx : ∀ (g : Site NF → Mat) x, SequenceOperators.piF0 hG Set.univ g x = piProj hG (g x) := fun g x => by
    simp [SequenceOperators.piF0]
  have hproj2 : ∀ Z : Mat, hs2 (piProj hG Z) ≤ hs2 Z := fun Z => by
    rw [← hs_sq, ← hs_sq]; exact pow_le_pow_left₀ (hs_nonneg _) (hs_proj_le hG Z) 2
  have hDp : ∀ (w : Site NF → Mat) (μ : Fin 4), Dfw 1 (cfgX X) μ (SequenceOperators.piF0 hG Set.univ w) =
      SequenceOperators.piF0 hG Set.univ (Dfw 1 (cfgX X) μ w) := fun w μ => by
    funext z; rw [Dfw_comm_pi S hG (cfgX X) hUc μ w z, hπx]
  have hDpb : ∀ (w : Site NF → Mat) (μ : Fin 4), Dbw 1 (cfgX X) μ (SequenceOperators.piF0 hG Set.univ w) =
      SequenceOperators.piF0 hG Set.univ (Dbw 1 (cfgX X) μ w) := fun w μ => by
    funext z; rw [Dbw_comm_pi S hG (cfgX X) hUc μ w z, hπx]
  have e : SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
      Set.univ lam = (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • SequenceOperators.piF0 hG Set.univ u1 := by
    rw [hGp]; rfl
  have h1 : (((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ * ((((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ *
      ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) = 1 := by field_simp
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)) b1
    have e5 : ∀ κ ν, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
        (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ lam)) x =
        piProj hG (Dbw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν u1) x) := fun κ ν => by
      rw [e]
      simp only [Dbw_scale (((SequenceAverages.a0 S : ℝ) : ℂ)), Dfw_scale (((SequenceAverages.a0 S : ℝ) : ℂ)),
        Dfw_one_smul, Dbw_one_smul, hDp, hDpb, Pi.smul_apply, smul_smul]
      rw [hπx, h1, one_smul]
    simp only [e5]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun ν _ => hproj2 _) (sq_nonneg _)
  · refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)) b2
    have e5 : ∀ κ ν, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
        (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ lam)) x =
        piProj hG (Dfw 1 (cfgX X) κ (Dbw 1 (cfgX X) ν u1) x) := fun κ ν => by
      rw [e]
      simp only [Dbw_scale (((SequenceAverages.a0 S : ℝ) : ℂ)), Dfw_scale (((SequenceAverages.a0 S : ℝ) : ℂ)),
        Dfw_one_smul, Dbw_one_smul, hDp, hDpb, Pi.smul_apply, smul_smul]
      rw [hπx, h1, one_smul]
    simp only [e5]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun ν _ => hproj2 _) (sq_nonneg _)
  · refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)) b3
    have e5 : ∀ κ ν, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
        (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ lam)) x =
        piProj hG (Dbw 1 (cfgX X) κ (Dbw 1 (cfgX X) ν u1) x) := fun κ ν => by
      rw [e]
      simp only [Dbw_scale (((SequenceAverages.a0 S : ℝ) : ℂ)), Dbw_one_smul, hDpb, Pi.smul_apply, smul_smul]
      rw [hπx, h1, one_smul]
    simp only [e5]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun ν _ => hproj2 _) (sq_nonneg _)

set_option maxHeartbeats 3200000 in
/-- **The second group with `∇^*` on the left for `G`** from `VecHyp`: for `J` supported in `Δ(y')` and `h`
supported in `Δ(y)`, `‖h∇^*∇GJ‖₂`, `‖h∇∇^*GJ‖₂`, `‖h∇^*∇^*GJ‖₂ ≤ ‖h‖_∞K₂^{L²,b}e^{-(7/8)δ₁d(y, y')}‖J‖₂`, the
differences at the spacing `a₀`. -/
theorem Gs_l2_second_bw_of [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Fin 4 → Site NF → Mat}
    {α₁ η δ0 δ₁ c CN : ℝ} (V : VecHyp S hG X (Wf S (cfgX X)) (QOpc S X) α₁ η δ0 δ₁ c CN)
    (hU : IsUnit (ckern (piF1 hG Set.univ) (TU S hG X (Wf S (cfgX X)) (QOpc S X))))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (piF1 hG Set.univ) (TU S hG X (Wf S (cfgX X)) (QOpc S X)))
    {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) {J : Fin 4 → Site NF → Mat}
    (hJs : ∀ k x, x ∉ Blk S.toDomSeq (jj y') y' → J k x = 0)
    {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
    (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) :
    (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
        (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
          (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
            (J + DsU S X 0) k)) x) ≤
      Hh * (K2Lb S δ₁ (CsV S N δ0 α₁ c) CN * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
        √(∑ x, nsq fun k => J k x))) ∧
    (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
        (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
          (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
            (J + DsU S X 0) k)) x) ≤
      Hh * (K2Lb S δ₁ (CsV S N δ0 α₁ c) CN * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
        √(∑ x, nsq fun k => J k x))) ∧
    (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
        (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
          (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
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
  have key := Gs_decay S hG X _ ha hGs J 0
    (fun v => (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dbw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (v k)) x) ≤
        Hh * K) ∧
      (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dfw 1 (cfgX X) κ (Dbw 1 (cfgX X) ν (v k)) x) ≤
        Hh * K) ∧
      (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dbw 1 (cfgX X) κ (Dbw 1 (cfgX X) ν (v k)) x) ≤
        Hh * K))
    ⟨hU, fun v hv hT => by
      have Hb := V.sfbHyp hy' (F := √(∑ x, nsq fun k => J k x)) (Real.sqrt_nonneg _) le_rfl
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
  set Gv := Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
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

section SecondBwTorusG

open SequenceOperators CompressedInverse

set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(vi), the second group with `∇^*` on the left for `G`, on the torus**: with the hypotheses of
`Gs_bounds_torus`, for `J` supported in `Δ(y')` and `h` supported in `Δ(y)`, `‖h∇^*∇GJ‖₂`, `‖h∇∇^*GJ‖₂`,
`‖h∇^*∇^*GJ‖₂ ≤ ‖h‖_∞K₂^{L²,b}e^{-(7/8)δ₁d(y, y')}‖J‖₂`. -/
theorem Gs_l2_second_bw_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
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
        ∀ {J : Fin 4 → Site NF → Mat}, (∀ k x, x ∉ Blk S.toDomSeq (jj y') y' → J k x = 0) →
        ∀ {h : Site NF → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) → (∀ x, |h x| ≤ Hh) →
        (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
            (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha (J + DsU S X 0) k)) x) ≤
          Hh * (K2Lb S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
            √(∑ x, nsq fun k => J k x))) ∧
        (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
            (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha (J + DsU S X 0) k)) x) ≤
          Hh * (K2Lb S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
            √(∑ x, nsq fun k => J k x))) ∧
        (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
            (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha (J + DsU S X 0) k)) x) ≤
          Hh * (K2Lb S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
            √(∑ x, nsq fun k => J k x))) := by
  obtain ⟨c1, hc1, hB⟩ := ops_bridge_torus h₀ hh₀ G hGc hG
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hV⟩ := vecHyp_torus h₀ hh₀ G hGc hG hN
  refine ⟨min c1 c, Ko, C, Ko', C', lt_min hc1 hc', hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ H hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  obtain ⟨V, hU⟩ := hV S rfl hRM2' hRM18 hRM11 hR1' hn hGG H hsmallTb hXc (lt_of_lt_of_le hαc (min_le_right _ _)) (hKαc.trans (min_le_right _ _))
    (hKαc'.trans (min_le_right _ _)) hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0
  obtain ⟨-, -, hGs⟩ := hB S rfl hRM2' hn hGG H hRMb hRMs4 hsmallTb hXc (lt_of_lt_of_le hαc (min_le_left _ _)) ha
  exact fun {_ _} hy hy' {_} hJs {_ _} hHh hhs hhb => Gs_l2_second_bw_of S V hU ha hGs hy hy' hJs hHh hhs hhb

end SecondBwTorusG

end SFBounds
end CoreLean

end
