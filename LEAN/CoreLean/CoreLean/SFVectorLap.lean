/-
`thm:small-field`(viii) for `Δ_𝐔G` (the last bound of (iv) for `G`), in the fine model and at the concrete operator:
`lap_bound` of `prop:sf-bounds` needs the pointwise bound `|𝒵u(z)| + |𝒩u(z)| ≤ C_*a_{j(z)}^{-2}|u(z')|` at a site
`z'` within `2a_{j(z)+1}` of `z`, which holds with `z'` a maximiser of `|u|` on that ball.

* `SFBHyp.mono_Cs`: the hypotheses of `prop:sf-bounds` hold for every larger `C_*`;
* `norm_vecOf_eq`: `‖v‖ = √N|v|`; `Zop_pt`: `|𝒵u(z)| ≤ 81C_𝒵α₁L⁴a_{j(z)}^{-2}max_{|z'' - z|_∞ ≤ 1}|u(z'')|`;
* `VecHyp.lap`: the bound of `Δ_𝐔G J` under a pointwise bound of the constraint term (`hQpt`);
* `hQpt_concrete`: that bound at the concrete constraint operator, `C = 6912NL²`.
-/
module

public import CoreLean.SFVectorTorus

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

namespace SFBHyp

variable {S} {m : ℕ} {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {ΩD : Set (Site (SequenceAverages.N0 S))} {δ₁ Cs CN : ℝ}
  {u f : Fin m → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {g : Fin m → Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {Zu Nu Fu : Fin m → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {Zc : Site (SequenceAverages.N0 S) → (Fin 4 → ℤ) → (VS N m →L[ℝ] VS N m)} {y' : Site (SequenceAverages.N0 S)}
  {F G : ℝ}

/-- The hypotheses of `prop:sf-bounds` hold for every larger `C_*`. -/
theorem mono_Cs (H : SFBHyp S X α₁ ΩD δ₁ Cs CN u f g Zu Nu Fu Zc y' F G) {Cs' : ℝ} (h : Cs ≤ Cs') :
    SFBHyp S X α₁ ΩD δ₁ Cs' CN u f g Zu Nu Fu Zc y' F G := by
  refine ⟨H.hX, H.hα0, H.hα, H.hRM8, H.hRMs, H.hRM1, H.hδ0, H.hδ, H.hD, H.hCs.trans h, H.hCN, H.hy', H.hF, H.hG,
    H.hfs, H.hgs, H.hfb, H.hgb, fun ph hph => ?_, H.H2, H.hZs, H.hN1, fun z => ?_⟩
  · exact (H.H1 ph hph).trans (mul_le_mul_of_nonneg_right h (by positivity))
  · refine (H.hFu z).trans ?_
    have h0 : 0 ≤ ∑ x', ((S.L : ℝ) ^ (4 * jj x'))⁻¹ * Real.exp (-(2 * δ₁ * S.dF z x')) *
        Real.sqrt (nsq fun k => u k x') := sum_nonneg fun _ _ => by positivity
    have h1 : 0 ≤ ((S.L : ℝ) ^ (2 * jj z))⁻¹ := by positivity
    calc Cs * ((S.L : ℝ) ^ (2 * jj z))⁻¹ * ∑ x', ((S.L : ℝ) ^ (4 * jj x'))⁻¹ * Real.exp (-(2 * δ₁ * S.dF z x')) *
          Real.sqrt (nsq fun k => u k x')
        ≤ Cs' * ((S.L : ℝ) ^ (2 * jj z))⁻¹ * ∑ x', ((S.L : ℝ) ^ (4 * jj x'))⁻¹ *
          Real.exp (-(2 * δ₁ * S.dF z x')) * Real.sqrt (nsq fun k => u k x') := by gcongr

end SFBHyp

omit S in
/-- `‖v‖ = √N|v|`. -/
lemma norm_vecOf_eq {m : ℕ} (w : Fin m → Mat) : ‖(vecOf w : VS N m)‖ = Real.sqrt N * √(nsq w) := by
  have h := normV_sq (vecOf (N := N) w)
  simp only [matOf_vecOf] at h
  rw [← Real.sqrt_mul (Nat.cast_nonneg _), show nsq w = ∑ k, hs2 (w k) from rfl, ← h,
    Real.sqrt_sq (norm_nonneg _)]

/-- **The pointwise bound of `𝒵`**: `|𝒵u(z)| ≤ 81C_𝒵α₁L⁴a_{j(z)}^{-2}M` when `|u| ≤ M` at the sites `z + e`. -/
theorem Zop_pt (G : GaugeGroup N) [NeZero N] (hG : G.LieInput) (hRML : (S.L : ℝ) < RMS)
    {X : Fin 4 → Site NF → Mat} {α₁ : ℝ} (hX : RegField S X α₁) (hα0 : 0 ≤ α₁) (hα : α₁ ≤ 1 / 512)
    (hω : 480 * (S.L : ℝ) ^ 4 * α₁ ≤ 1) (u : Fin 4 → Site NF → Mat) (z : Site NF) {M : ℝ}
    (hM : ∀ e ∈ (Eoff : Finset (Fin 4 → ℤ)), √(nsq fun k => u k (z + castS (n := NF) e)) ≤ M) :
    √(nsq fun k => Zop S hG X u k z) ≤ 81 * CZ N * α₁ * (S.L : ℝ) ^ 4 * ((S.L : ℝ) ^ (2 * jj z))⁻¹ * M := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans (hM 0 CoreLean.LocalLaplacian.zero_mem_Eoff)
  have hrep := Zop_rep S hG X u z
  have h1 : ‖(vecOf fun k => Zop S hG X u k z : VS N 4)‖ ≤
      ∑ e ∈ (Eoff : Finset (Fin 4 → ℤ)), CZ N * α₁ * (S.L : ℝ) ^ 4 * ((S.L : ℝ) ^ (2 * jj z))⁻¹ *
        (Real.sqrt N * M) := by
    rw [hrep]
    -- With the index set abstracted, the sum instances are compared without evaluating the sum.
    generalize hs : (Eoff : Finset (Fin 4 → ℤ)) = s
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun e he => ?_
    rw [← hs] at he
    refine (ContinuousLinearMap.le_opNorm (Zc S hG X z e) (vecOf fun k => u k (z + castS e))).trans ?_
    have hc := Zc_norm_le S G hG hRML hX hα0 hα hω z e
    have hv : ‖(vecOf fun k => u k (z + castS e) : VS N 4)‖ ≤ Real.sqrt N * M := by
      rw [norm_vecOf_eq]; exact mul_le_mul_of_nonneg_left (hM e he) hsN.le
    have hpow : (((S.L : ℝ) ^ jj z)⁻¹) ^ 2 = ((S.L : ℝ) ^ (2 * jj z))⁻¹ := by rw [inv_pow, ← pow_mul, mul_comm]
    have hc' : ‖Zc S hG X z e‖ ≤ CZ N * α₁ * (S.L : ℝ) ^ 4 * ((S.L : ℝ) ^ (2 * jj z))⁻¹ := by
      rw [← hpow]; unfold CZ; linarith
    exact mul_le_mul hc' hv (norm_nonneg _) (by unfold CZ; positivity)
  rw [Finset.sum_const, CoreLean.LocalLaplacian.card_Eoff, nsmul_eq_mul, norm_vecOf_eq] at h1
  have h2 : Real.sqrt N * √(nsq fun k => Zop S hG X u k z) ≤
      Real.sqrt N * (81 * CZ N * α₁ * (S.L : ℝ) ^ 4 * ((S.L : ℝ) ^ (2 * jj z))⁻¹ * M) := by
    calc Real.sqrt N * √(nsq fun k => Zop S hG X u k z)
        ≤ ((81 : ℕ) : ℝ) * (CZ N * α₁ * (S.L : ℝ) ^ 4 * ((S.L : ℝ) ^ (2 * jj z))⁻¹ * (Real.sqrt N * M)) := h1
      _ = _ := by push_cast; ring
  exact le_of_mul_le_mul_left h2 hsN

lemma dinf_add_castS_le (z : Site NF) {e : Fin 4 → ℤ} (he : e ∈ (Eoff : Finset (Fin 4 → ℤ))) :
    dinf (z + castS (n := NF) e) z ≤ 1 := by
  refine Finset.sup_le fun ν _ => ?_
  rw [Pi.add_apply, add_sub_cancel_left]
  have hb := Fintype.mem_piFinset.1 he ν
  simp only [Finset.mem_Icc] at hb
  have h := cd_intCast_le (N := NF) (e ν)
  simp only [castS]
  have : (e ν).natAbs ≤ 1 := by omega
  omega

namespace VecHyp

variable {S} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
  {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {W : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {QOp : Module.End ℂ (Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)}
  {α₁ η δ0 δ₁ c CN : ℝ} (V : VecHyp S hG X W QOp α₁ η δ0 δ₁ c CN)
include V

/-- **`thm:small-field`(viii), `Δ_𝐔G`** in the fine model: under a pointwise bound of the constraint term by the
maximum of `|u|` on the ball of the radius `2a_{j(z)+1}`, `|Δ_𝐔GJ(z)| ≤ C_Δe^{-(7/8)δ₁d(y, y')}F` for `J` supported
in `Δ̃(y')`, `|J| ≤ F`, `z ∈ Δ(y)`, with `C_* = CsV + 81C_𝒵α₁L⁴ + C_p`. -/
theorem lap {CNp : ℝ} (hCNp : 0 ≤ CNp)
    (hQpt : ∀ (u : Fin 4 → Site NF → Mat) (z : Site NF) (M : ℝ),
      (∀ z'', (dinf z'' z : ℝ) ≤ 2 * (S.L : ℝ) ^ (jj z + 1) → √(nsq fun k => u k z'') ≤ M) →
        √(nsq fun k => piProj hG (QOp u k z)) ≤ CNp * ((S.L : ℝ) ^ (2 * jj z))⁻¹ * M)
    {y y' z : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    (hz : z ∈ Blk S.toDomSeq (jj y) y) {J : Fin 4 → Site NF → Mat} {F : ℝ} (hF : 0 ≤ F)
    (hJs : ∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → J k x = 0)
    (hJb : ∀ x, nsq (fun k => J k x) ≤ F ^ 2)
    {v : Fin 4 → Site NF → Mat} (hv : piF1 hG Set.univ v = v)
    (hT : piF1 hG Set.univ (TU S hG X W QOp v) = piF1 hG Set.univ (J + DsU S X 0)) :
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
  have Hb := (V.sfbHyp hy' hF le_rfl hJs (fun μ k x _ => rfl) hJb (fun μ x => by simp [nsq, hs2, ntr]) hv hT).mono_Cs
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
  exact Hb.lap_bound (fun k μ x => V.proj_zero') hy hz (Set.mem_univ z) hz'd hZN

end VecHyp

/-- **The pointwise bound of the constraint term at the concrete operator**: `|πQ_𝖺u(z)| ≤ 6912NL²a_{j(z)}^{-2}M`
when `|u| ≤ M` on the ball of the radius `2a_{j(z)+1}` about `z`. -/
theorem hQpt_concrete (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) :
    ∃ c Ko C : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
      ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ RMS) (hRM11 : 11 * (S.L : ℝ) ≤ RMS) (hRMn : 2 * S.L ≤ S.R * S.L ^ S.mM)
        (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
        {X : Fin 4 → Site NF → Mat} {α₁ : ℝ} (hX : RegField S X α₁) (hα0 : 0 ≤ α₁)
        (hαc : α₁ * S.L ≤ c) (hKαc : Ko * (α₁ * S.L) ≤ c)
        (hε : Real.exp (4 * (S.L : ℝ) ^ 3 * C * (Ko * (α₁ * S.L))) - 1 ≤ 1)
        (hG : G.LieInput) {aa : ℂ} (haa : aa ≠ 0) (u : Fin 4 → Site NF → Mat) (z : Site NF) (M : ℝ),
      (∀ z'', (dinf z'' z : ℝ) ≤ 2 * (S.L : ℝ) ^ (jj z + 1) → √(nsq fun k => u k z'') ≤ M) →
        √(nsq fun k => piProj hG ((((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 * aa⁻¹) •
            SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
              (cfgX X) aa) u k z)) ≤ 6912 * N * (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ (2 * jj z))⁻¹ * M := by
  classical
  obtain ⟨c, Ko, C, hc, hKo, hC, hQ⟩ := Qat_le h₀ hh₀ G hGc hN
  refine ⟨c, Ko, C, hc, hKo, hC, fun S hSL hRM hRM11 hRMn hn X α₁ hX hα0 hαc hKαc hε hG aa haa u z M hM => ?_⟩
  subst hSL
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans (hM z (by rw [dinf_self'', Nat.cast_zero]; positivity))
  set ε := Real.exp (4 * (S.L : ℝ) ^ 3 * C * (Ko * (α₁ * S.L))) - 1
  set KQ := 2 + ε
  have hε0 : -1 < ε := by have := Real.exp_pos (4 * (S.L : ℝ) ^ 3 * C * (Ko * (α₁ * S.L))); simp only [ε]; linarith
  have hKQ0 : 0 ≤ KQ := by simp only [KQ]; linarith
  have hKQ3 : KQ ≤ 3 := by simp only [KQ]; linarith
  have hk : ∀ (B : Fin 4 → Site NF → Mat) (q : ℕ × Site NF × Fin 4), q ∈ QB S →
      ‖Qat S (cfgX X) B q‖ ≤ KQ * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖B b.2 b.1‖ :=
    fun B q hq => hQ S rfl hRM hn hX hα0 hαc hKαc B hq
  set j := jj z
  have hpj : (0 : ℝ) < (S.L : ℝ) ^ j := by positivity
  -- one box
  have hq_term : ∀ k, ∀ q ∈ (QB S).filter (fun q => (z, k) ∈ Bq S q.1 q.2.1 q.2.2),
      (((S.L : ℝ) ^ q.1) ^ 6)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖u b.2 b.1‖ ≤
        8 * Real.sqrt N * (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ (2 * j))⁻¹ * M := by
    intro k q hqf
    obtain ⟨hq, hb⟩ := Finset.mem_filter.1 hqf
    have hq' := (PartitionUnity.mem_QB_iff (T := S) _).1 hq
    obtain ⟨hjk, hlat, -⟩ := hq'
    have hzX : z ∈ Xc S q.1 q.2.1 q.2.2 := by
      simp only [Bq, mem_filter, mem_product, mem_univ, true_and] at hb; exact hb.1
    have hlo : jj z ≤ q.1 + 1 := (card_QB_bond S hRMn (z, k)).2 q hq hb
    have hhi : q.1 ≤ jj z + 1 := by
      have hz0 : InQr ((S.L : ℝ) ^ jj z)⁻¹ (xbar z) 8 (xbar z) := fun ν => by
        unfold tc; simp
      have := sc_q_le S hRM11 hz0 hq (by rw [castS_xbar]; exact hzX)
      exact this
    have hpq : (0 : ℝ) < (S.L : ℝ) ^ q.1 := by positivity
    have hcard : ((Bq S q.1 q.2.1 q.2.2).card : ℝ) ≤ 8 * ((S.L : ℝ) ^ q.1) ^ 4 := by
      have := card_Bq S (by omega) hlat q.2.2
      exact_mod_cast this
    have hub : ∀ b ∈ Bq S q.1 q.2.1 q.2.2, ‖u b.2 b.1‖ ≤ Real.sqrt N * M := by
      intro b hb'
      have hbX : b.1 ∈ Xc S q.1 q.2.1 q.2.2 := by
        simp only [Bq, mem_filter, mem_product, mem_univ, true_and] at hb'; exact hb'.1
      have hd := dinf_Xc_pair S hbX hzX
      have hball : (dinf b.1 z : ℝ) ≤ 2 * (S.L : ℝ) ^ (jj z + 1) := by
        have : (dinf b.1 z : ℝ) ≤ 2 * (S.L : ℝ) ^ q.1 := by exact_mod_cast hd
        have hp : (S.L : ℝ) ^ q.1 ≤ (S.L : ℝ) ^ (jj z + 1) := pow_le_pow_right₀ hL1 hhi
        linarith
      have h1 := opNorm_le_sqrt_mul_hs (u b.2 b.1)
      have h2 : hs (u b.2 b.1) ≤ √(nsq fun k => u k b.1) := by
        rw [hs]; refine Real.sqrt_le_sqrt ?_
        exact Finset.single_le_sum (f := fun k => hs2 (u k b.1)) (fun k _ => hs2_nonneg _) (Finset.mem_univ b.2)
      calc ‖u b.2 b.1‖ ≤ Real.sqrt N * hs (u b.2 b.1) := h1
        _ ≤ Real.sqrt N * M := mul_le_mul_of_nonneg_left (h2.trans (hM _ hball)) hsN.le
    have hsum : ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖u b.2 b.1‖ ≤ 8 * ((S.L : ℝ) ^ q.1) ^ 4 * (Real.sqrt N * M) := by
      refine (Finset.sum_le_sum hub).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    have hscale : ((S.L : ℝ) ^ q.1)⁻¹ ^ 2 ≤ (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ (2 * j))⁻¹ := by
      rw [inv_pow, ← pow_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity),
        ← pow_add]
      exact pow_le_pow_right₀ hL1 (by omega)
    calc (((S.L : ℝ) ^ q.1) ^ 6)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖u b.2 b.1‖
        ≤ (((S.L : ℝ) ^ q.1) ^ 6)⁻¹ * (8 * ((S.L : ℝ) ^ q.1) ^ 4 * (Real.sqrt N * M)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 8 * Real.sqrt N * ((S.L : ℝ) ^ q.1)⁻¹ ^ 2 * M := by field_simp
      _ ≤ 8 * Real.sqrt N * ((S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ (2 * j))⁻¹) * M := by gcongr
      _ = _ := by ring
  have hW : ∀ k, hs ((((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 * aa⁻¹) •
      SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
        (cfgX X) aa) u k z) ≤ Real.sqrt N * KQ ^ 2 * (24 * (8 * Real.sqrt N * (S.L : ℝ) ^ 2 *
          ((S.L : ℝ) ^ (2 * j))⁻¹ * M)) := by
    intro k
    refine (hs_constraint_le S (cfgX X) haa hKQ0 hk u k z).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.sum_le_sum (hq_term k)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hc24 := (card_QB_bond S hRMn (z, k)).1
    have : ((QB S).filter (fun q => (z, k) ∈ Bq S q.1 q.2.1 q.2.2)).card ≤ 24 := by convert hc24
    exact_mod_cast this
  refine (sqrt_nsq_le_sum _).trans ?_
  refine (Finset.sum_le_sum fun k _ => (hs_proj_le hG _).trans (hW k)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hKQ2 : KQ ^ 2 ≤ 9 := by nlinarith
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  calc ((4 : ℕ) : ℝ) * (Real.sqrt N * KQ ^ 2 * (24 * (8 * Real.sqrt N * (S.L : ℝ) ^ 2 *
        ((S.L : ℝ) ^ (2 * j))⁻¹ * M)))
      = 768 * (Real.sqrt N * Real.sqrt N) * KQ ^ 2 * (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ (2 * j))⁻¹ * M := by
        push_cast; ring
    _ ≤ 768 * N * 9 * (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ (2 * j))⁻¹ * M := by rw [hsq]; gcongr
    _ = _ := by ring

lemma Lap_smul_fun (U : Config N NF) (a : ℂ) (f : Site NF → Mat) (x : Site NF) :
    Lap 1 U (a • f) x = a • Lap 1 U f x := by
  simp only [Lap, Dfw, Dbw, Pi.smul_apply, Ad_smul, inv_one, one_smul, ← smul_sub, Finset.smul_sum]

lemma Lap_scale' (a : ℂ) (U : Config N NF) (f : Site NF → Mat) (x : Site NF) :
    Lap a U f x = (a ^ 2)⁻¹ • Lap 1 U f x := by
  simp only [Lap, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Dfw_scale, Dbw_scale]
  simp only [Dbw, Pi.smul_apply, Ad_smul, inv_one, one_smul, ← smul_sub, smul_smul]
  congr 1; ring

/-- **`Δ_𝐔G` at the concrete operator** from `VecHyp`, the invertibility, the bridge, and the pointwise bound of the
constraint term: `|Δ_𝐔GJ(z)| ≤ C_Δe^{-(7/8)δ₁d(y, y')}F`, the Laplacian at the spacing `a₀`. -/
theorem Gs_lap_of [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Fin 4 → Site NF → Mat}
    {α₁ η δ0 δ₁ c CN : ℝ} (V : VecHyp S hG X (Wf S (cfgX X)) (QOpc S X) α₁ η δ0 δ₁ c CN)
    (hU : IsUnit (ckern (piF1 hG Set.univ) (TU S hG X (Wf S (cfgX X)) (QOpc S X))))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (piF1 hG Set.univ) (TU S hG X (Wf S (cfgX X)) (QOpc S X)))
    {CNp : ℝ} (hCNp : 0 ≤ CNp)
    (hQpt : ∀ (u : Fin 4 → Site NF → Mat) (z : Site NF) (M : ℝ),
      (∀ z'', (dinf z'' z : ℝ) ≤ 2 * (S.L : ℝ) ^ (jj z + 1) → √(nsq fun k => u k z'') ≤ M) →
        √(nsq fun k => piProj hG (QOpc S X u k z)) ≤ CNp * ((S.L : ℝ) ^ (2 * jj z))⁻¹ * M)
    {y y' z : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    (hz : z ∈ Blk S.toDomSeq (jj y) y) {J : Fin 4 → Site NF → Mat} {F : ℝ} (hF : 0 ≤ F)
    (hJs : ∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → J k x = 0)
    (hJb : ∀ x, nsq (fun k => J k x) ≤ F ^ 2) :
    √(nsq fun k => Lap (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X)
        (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
          (J + DsU S X 0) k) z) ≤
      CDel S δ₁ (CsV S N δ0 α₁ c + 81 * CZ N * α₁ * (S.L : ℝ) ^ 4 + CNp) CN *
        Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * (F + ((S.L : ℝ) ^ jj y)⁻¹ * 0) := by
  have key := Gs_decay S hG X _ ha hGs J 0
    (fun v => √(nsq fun k => Lap 1 (cfgX X) (v k) z) ≤
      CDel S δ₁ (CsV S N δ0 α₁ c + 81 * CZ N * α₁ * (S.L : ℝ) ^ 4 + CNp) CN *
        Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * (F + ((S.L : ℝ) ^ jj y)⁻¹ * 0))
    ⟨hU, fun v hv hT => V.lap hCNp hQpt hy hy' hz hF hJs hJb hv hT⟩
  simp only [Pi.smul_apply, Lap_smul_fun] at key
  have e : ∀ f : Site NF → Mat, Lap (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) f z =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ • Lap 1 (cfgX X) f z := fun f => Lap_scale' S _ _ f z
  simp only [e]
  exact key

/-- **`thm:small-field`(viii) for `Δ_𝐔G`, on the torus**: with the hypotheses of `Gs_bounds_torus`,
`|Δ_𝐔GJ(z)| ≤ C_Δe^{-(7/8)δ₁d(y, y')}F` for `J` supported in `Δ̃(y')`, `|J| ≤ F`, `z ∈ Δ(y)`, with
`C_* = CsV + 81C_𝒵α₁L⁴ + 6912NL²`. -/
theorem Gs_lap_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
    ∃ c Ko C Ko' C' Ko'' C'' : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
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
        (hKαc'' : Ko'' * (α₁ * S.L) ≤ c) (hε'' : Real.exp (4 * (S.L : ℝ) ^ 3 * C'' * (Ko'' * (α₁ * S.L))) - 1 ≤ 1)
        (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0),
      ∀ {y y' z : Site NF}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq (jj y) y →
        ∀ {J : Fin 4 → Site NF → Mat} {F : ℝ}, 0 ≤ F →
        (∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → J k x = 0) →
        (∀ x, nsq (fun k => J k x) ≤ F ^ 2) →
        √(nsq fun k => Lap (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X)
            (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
              (J + DsU S X 0) k) z) ≤
          CDel S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁) + 81 * CZ N * α₁ * (S.L : ℝ) ^ 4 +
            6912 * N * (S.L : ℝ) ^ 2) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) *
            Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * (F + ((S.L : ℝ) ^ jj y)⁻¹ * 0) := by
  obtain ⟨c1, hc1, hB⟩ := ops_bridge_torus h₀ hh₀ G hGc hG
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hV⟩ := vecHyp_torus h₀ hh₀ G hGc hG hN
  obtain ⟨c4, Ko'', C'', hc4, -, -, hQp⟩ := hQpt_concrete h₀ hh₀ G hGc hN
  refine ⟨min c1 (min c c4), Ko, C, Ko', C', Ko'', C'', lt_min hc1 (lt_min hc' hc4), hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ H hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 hKαc'' hε'' ha
  obtain ⟨V, hU⟩ := hV S rfl hRM2' hRM18 hRM11 hR1' hn hGG H hsmallTb hXc (lt_of_lt_of_le hαc (le_trans (min_le_right _ _) (min_le_left _ _))) (hKαc.trans (le_trans (min_le_right _ _) (min_le_left _ _)))
    (hKαc'.trans (le_trans (min_le_right _ _) (min_le_left _ _))) hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0
  obtain ⟨-, -, hGs⟩ := hB S rfl hRM2' hn hGG H hRMb hRMs4 hsmallTb hXc (lt_of_lt_of_le hαc (min_le_left _ _)) ha
  have hQpt := fun u z M hM => hQp S rfl hRM2 hRM11 hRMn hn H.hX H.hα0
    ((hαc.le.trans (min_le_right _ _)).trans (min_le_right _ _))
    (hKαc''.trans ((min_le_right _ _).trans (min_le_right _ _))) hε'' hG (aa := ((1 : ℝ) : ℂ)) (by simp) u z M hM
  exact fun {_ _ _} hy hy' hz {_ _} hF hJs hJb =>
    Gs_lap_of S V hU ha hGs (by positivity) hQpt hy hy' hz hF hJs hJb

end SFBounds
end CoreLean

end
