/-
`thm:small-field`(v), `eq:propagator-holder` for `∇G'λ` at the concrete operators on the torus (`𝐔 = e^{iX}`,
`𝖺 = 1`), with the Hölder norms of the trivial gauge field: for `λ` supported in `Δ̃(y')` with `|λ| ≤ F`, `ζ`
supported in `Δ̃(y)` with `|ζ| ≤ Z_∞` and the modulus `Z_β` at the scale `j`, and `0 < β < 1`,
`‖ζD_{𝐔,ν}G'λ‖_β ≤ a₀(a_k/a_j)^β(Z_β + Z_∞)K_hL^je^{-(7/8)δd(y, y')}F`, i.e. `B a_j^{1-β}(…)e^{-(7/8)δd}‖λ‖_∞`.

* `holderNorm_smul_proj`: `‖ζ·cπw‖_β ≤ |c|√N‖ζw‖_β`;
* `scale_shift_exp`: `a_j^{-2}a_{j'}³e^{-δd} ≤ L³a_je^{-(7/8)δd}` for `RM ≥ 32 log L/δ`;
* `Gp_holder_grad_torus`.
-/
import CoreLean.SFHolderGrad

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  PartitionUnity RegularAverages AxialStraightLattice BoxGeometry ConcretePairing SFLocal

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option hygiene false in
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
set_option hygiene false in
local notation "jj" => (S.toDomSeq).sc

/-- `‖ζ·cπw‖^{(k)}_β ≤ |c|√N‖ζw‖^{(k)}_β` at the trivial transports. -/
lemma holderNorm_smul_proj [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L k : ℕ} {β : ℝ} (c : ℂ)
    (ζ : Site NF → ℝ) (w : Site NF → Mat) :
    Transports.holderNorm L k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • (c • piProj hG (w x))) ≤
      ‖c‖ * Real.sqrt N * Transports.holderNorm L k SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • w x) := by
  have h0 : 0 ≤ ‖c‖ * Real.sqrt N * Transports.holderNorm L k SmallPlaquettes.triv β
      (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • w x) := by
    have := Transports.holderNorm_nonneg (L := L) (j := k) (U := (SmallPlaquettes.triv : Config N NF)) (β := β)
      (f := fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • w x)
    positivity
  rw [Transports.holderNorm_le_iff h0]
  intro i x x' γ hne hd hγ
  have hle := Transports.le_holderNorm (f := fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • w x) (U := SmallPlaquettes.triv)
    (L := L) (j := k) (β := β) i hne hd hγ
  rw [hol_triv, Ad_one] at hle ⊢
  have hlin : ∀ (a b : ℂ) (P Q : Mat), piProj hG (a • P - b • Q) = a • piProj hG P - b • piProj hG Q := by
    intro a b P Q
    rw [sub_eq_add_neg, proj_add, ← neg_smul, proj_smul, proj_smul, neg_smul, ← sub_eq_add_neg]
  have e : ((ζ x' : ℝ) : ℂ) • (c • piProj hG (w x')) - ((ζ x : ℝ) : ℂ) • (c • piProj hG (w x)) =
      c • piProj hG (((ζ x' : ℝ) : ℂ) • w x' - ((ζ x : ℝ) : ℂ) • w x) := by
    rw [hlin]; module
  rw [e, norm_smul]
  have hp := opNorm_proj_le hG (((ζ x' : ℝ) : ℂ) • w x' - ((ζ x : ℝ) : ℂ) • w x)
  have hr : 0 ≤ ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ k) ^ (-β) := by positivity
  calc ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ k) ^ (-β) *
        (‖c‖ * ‖piProj hG (((ζ x' : ℝ) : ℂ) • w x' - ((ζ x : ℝ) : ℂ) • w x)‖)
      ≤ ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ k) ^ (-β) *
        (‖c‖ * (Real.sqrt N * ‖((ζ x' : ℝ) : ℂ) • w x' - ((ζ x : ℝ) : ℂ) • w x‖)) := by gcongr
    _ = ‖c‖ * Real.sqrt N * (((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ k) ^ (-β) *
        ‖((ζ x' : ℝ) : ℂ) • w x' - ((ζ x : ℝ) : ℂ) • w x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)

/-- **The scale shift**: `a_j^{-2}a_{j'}³e^{-δd(y, y')} ≤ L³a_je^{-(7/8)δd(y, y')}` for `RM ≥ 32 log L/δ`. -/
lemma scale_shift_exp {δ : ℝ} (hδ : 0 < δ) (hRMs : 32 * Real.log S.L / δ ≤ RMS) (y y' : Site NF) :
    ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * (S.L : ℝ) ^ (3 * jj y') * Real.exp (-(δ * S.dF y y')) ≤
      (S.L : ℝ) ^ 3 * (S.L : ℝ) ^ jj y * Real.exp (-(7 / 8 * δ * S.dF y y')) := by
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hP := pow_sc_le S y' y
  rw [S.dF_comm y' y] at hP
  set d := S.dF y y'
  have hd0 : 0 ≤ d := S.dF_nonneg _ _
  have hRM : (0 : ℝ) < RMS := by
    have : 0 < S.R * S.L ^ S.mM := Nat.mul_pos (by have := S.one_le_R; omega) (pow_pos S.Lpos _)
    exact_mod_cast this
  have hlog : Real.log S.L / RMS ≤ δ / 32 := by
    rw [div_le_iff₀ hRM]; rw [div_le_iff₀ hδ] at hRMs; nlinarith
  set t := Real.log S.L / RMS * d
  have ht : t ≤ δ / 32 * d := mul_le_mul_of_nonneg_right hlog hd0
  have hpy : (0 : ℝ) < (S.L : ℝ) ^ jj y := by positivity
  have h3 : (S.L : ℝ) ^ (3 * jj y') ≤ ((S.L : ℝ) ^ jj y * S.L * Real.exp t) ^ 3 := by
    rw [pow_mul']
    exact pow_le_pow_left₀ (by positivity) hP 3
  have he : Real.exp t ^ 3 * Real.exp (-(δ * d)) ≤ Real.exp (-(7 / 8 * δ * d)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; exact Real.exp_le_exp.2 (by push_cast; nlinarith)
  calc ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * (S.L : ℝ) ^ (3 * jj y') * Real.exp (-(δ * d))
      ≤ ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * ((S.L : ℝ) ^ jj y * S.L * Real.exp t) ^ 3 * Real.exp (-(δ * d)) := by gcongr
    _ = (S.L : ℝ) ^ 3 * (S.L : ℝ) ^ jj y * (Real.exp t ^ 3 * Real.exp (-(δ * d))) := by
        field_simp
    _ ≤ (S.L : ℝ) ^ 3 * (S.L : ℝ) ^ jj y * Real.exp (-(7 / 8 * δ * d)) := by gcongr

/-- The number `K_h` of `eq:propagator-holder` for `∇G'`. -/
def Kh (S : SeqDom) (N : ℕ) (δ Cs CN α₁ β : ℝ) : ℝ :=
  Real.sqrt N * ((2 + 2 * S.L) * (Cd S δ Cs CN + 24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ Cs CN) * (S.L : ℝ) ^ 2 *
    Real.exp (8 * S.L * δ) + (Ksfb CN β * CTh S δ Cs * (1 + 6 * α₁ * S.L) + 16 * α₁ * (S.L : ℝ) ^ 4 *
      C2 S δ Cs CN * Real.exp (8 * S.L * δ)))

set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(v), `eq:propagator-holder` for `∇G'`, on the torus.** -/
theorem Gp_holder_grad_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η Set.univ δ)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' : Site NF} (hy' : y' ∈ detB S.toDomSeq) {lam : Site NF → Matrix (Fin N) (Fin N) ℂ} {F : ℝ}
      (hF : 0 ≤ F) (hsupp : ∀ x', (S.L : ℝ) ^ jj y' ≤ (dinf x' y' : ℝ) → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ F)
      {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site NF → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
      (hζs : ∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
      (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β)
      (ν : Fin 4),
      Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
          Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ lam) x) ≤
        SequenceAverages.a0 S * Real.sqrt N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
          (Kh S N δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β * (16 * (S.L : ℝ) ^ 4 * Csc S N) * (S.L : ℝ) ^ jj y *
            Real.exp (-(7 / 8 * δ * S.dF y y')) * F))) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_torus h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ H hRMb hRMs4 hsmallT hXc hαc y y' hy' lam F hF hsupp hbd β hβ0 hβ1 ζ Zβ Zi
    hZβ hZi hζs hζb hζm ν => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  have ha0 := SequenceAverages.a0_pos S
  obtain ⟨hGp, -, -⟩ := hB S rfl hRM hn hGG H hRMb hRMs4 hsmallT hXc hαc ha
  have hUc := cfgX_mem_Gc S hXc
  set u1 := Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) Set.univ lam
  have e2 : ∀ x, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
      (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
        lam) x = ((SequenceAverages.a0 S : ℝ) : ℂ) • piProj hG (Dfw 1 (cfgX X) ν u1 x) := fun x => by
    have e : SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
        Set.univ lam = (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • SequenceOperators.piF0 hG Set.univ u1 := by
      rw [hGp]; rfl
    rw [e, Dfw_scale, ← Dfw_comm_pi S hG (cfgX X) hUc ν u1 x]
    simp only [Dfw, Pi.smul_apply, Ad_smul, inv_one, one_smul, ← smul_sub, smul_smul]
    congr 1; field_simp
  simp only [e2]
  refine (holderNorm_smul_proj S hG _ ζ (fun x => Dfw 1 (cfgX X) ν u1 x)).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]
  -- the fine model
  have Hb := H.sfbHyp hy' (f := lam) (g := 0) (F := F) (G := 0) hF le_rfl hsupp (fun μ x _ => rfl) hbd
    (fun μ x => by simp [hs, hs2, ntr])
  have hgrad := Hb.holder_grad (fun k μ x => rfl) hβ0 hβ1 (k0 := 0) ν ζ hZβ hZi hζs hζb hζm (kk := S.k)
    ((S.toDomSeq).sc_le y)
  simp only [map_zero, add_zero] at hgrad
  refine mul_le_mul_of_nonneg_left (hgrad.trans ?_) (by positivity)
  -- the constants
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hδ := H.hδ0
  have hss := scale_shift_exp S hδ H.hRMs y y'
  have hM0 : M0 S (Csc S N) y' F 0 = 16 * S.L * Csc S N * ((S.L : ℝ) ^ (3 * jj y') * F) := by unfold M0; ring
  have hKh : 0 ≤ Kh S N δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β := by
    have hcs : 0 ≤ Csc S N := by unfold Csc; positivity
    obtain ⟨hC2, -, -⟩ := consts_nonneg S hδ.le hcs (by positivity : (0 : ℝ) ≤ 4 * N * (S.L : ℝ) ^ 4) H.hα0
    have hKb : 0 ≤ Ksfb (4 * N * (S.L : ℝ) ^ 4) β := by
      unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; positivity
    have hCTh : 0 ≤ CTh S δ (Csc S N) := by
      unfold CTh CF; have : 0 ≤ (S.toContSeq).c1 (1 / 2) δ := by unfold Summation.ContSeq.c1; positivity
      positivity
    have hcg : 0 ≤ Cd S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) +
        24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) := by
      have hKb2 : 0 ≤ Ksfb (4 * N * (S.L : ℝ) ^ 4) (1 / 2) := by
        unfold Ksfb; have := KH_ge (1 / 2) (by norm_num); have := KD_ge (1 / 2) (by norm_num) (by norm_num)
        positivity
      have := H.hα0
      unfold Cd; positivity
    have := H.hα0
    unfold Kh; positivity
  have hcs : 0 ≤ Csc S N := by unfold Csc; positivity
  set E := Real.exp (-phiY S δ y' y)
  have hE : E = Real.exp (-(δ * S.dF y y')) := rfl
  have hr : 0 ≤ ((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hr
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [hM0]
  have key : ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * E * (16 * S.L * Csc S N * ((S.L : ℝ) ^ (3 * jj y') * F)) ≤
      16 * (S.L : ℝ) ^ 4 * Csc S N * (S.L : ℝ) ^ jj y * Real.exp (-(7 / 8 * δ * S.dF y y')) * F := by
    rw [hE]
    calc ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * Real.exp (-(δ * S.dF y y')) * (16 * S.L * Csc S N * ((S.L : ℝ) ^ (3 * jj y') * F))
        = 16 * S.L * Csc S N * F * (((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * (S.L : ℝ) ^ (3 * jj y') *
          Real.exp (-(δ * S.dF y y'))) := by ring
      _ ≤ 16 * S.L * Csc S N * F * ((S.L : ℝ) ^ 3 * (S.L : ℝ) ^ jj y * Real.exp (-(7 / 8 * δ * S.dF y y'))) := by
          gcongr
      _ = _ := by ring
  have hlhs : 2 * (Real.sqrt N * ((Cd S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) +
      24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4)) *
        ((S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ jj y)⁻¹ ^ 2) * (Real.exp (8 * S.L * δ) * E) *
          (16 * S.L * Csc S N * ((S.L : ℝ) ^ (3 * jj y') * F)))) +
      (Real.sqrt N * ((Ksfb (4 * N * (S.L : ℝ) ^ 4) β * CTh S δ (Csc S N) * (1 + 6 * α₁ * S.L) +
        16 * α₁ * (S.L : ℝ) ^ 4 * C2 S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (8 * S.L * δ)) *
          ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * E * (16 * S.L * Csc S N * ((S.L : ℝ) ^ (3 * jj y') * F))) +
        2 * S.L * (Real.sqrt N * ((Cd S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) +
          24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4)) *
            ((S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ jj y)⁻¹ ^ 2) * (Real.exp (8 * S.L * δ) * E) *
              (16 * S.L * Csc S N * ((S.L : ℝ) ^ (3 * jj y') * F))))) =
      Kh S N δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β *
        (((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * E * (16 * S.L * Csc S N * ((S.L : ℝ) ^ (3 * jj y') * F))) := by
    unfold Kh; ring
  rw [hlhs]
  calc Kh S N δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β *
        (((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * E * (16 * S.L * Csc S N * ((S.L : ℝ) ^ (3 * jj y') * F)))
      ≤ Kh S N δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β *
        (16 * (S.L : ℝ) ^ 4 * Csc S N * (S.L : ℝ) ^ jj y * Real.exp (-(7 / 8 * δ * S.dF y y')) * F) :=
        mul_le_mul_of_nonneg_left key hKh
    _ = _ := by ring

/-- **The scale shift for `a_{j'}²`**: `a_j^{-1}a_{j'}²e^{-δd(y, y')} ≤ L²a_je^{-(7/8)δd(y, y')}`. -/
lemma scale_shift_exp2 {δ : ℝ} (hδ : 0 < δ) (hRMs : 32 * Real.log S.L / δ ≤ RMS) (y y' : Site NF) :
    ((S.L : ℝ) ^ jj y)⁻¹ * (S.L : ℝ) ^ (2 * jj y') * Real.exp (-(δ * S.dF y y')) ≤
      (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ jj y * Real.exp (-(7 / 8 * δ * S.dF y y')) := by
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hP := pow_sc_le S y' y
  rw [S.dF_comm y' y] at hP
  set d := S.dF y y'
  have hd0 : 0 ≤ d := S.dF_nonneg _ _
  have hRM : (0 : ℝ) < RMS := by
    have : 0 < S.R * S.L ^ S.mM := Nat.mul_pos (by have := S.one_le_R; omega) (pow_pos S.Lpos _)
    exact_mod_cast this
  have hlog : Real.log S.L / RMS ≤ δ / 32 := by
    rw [div_le_iff₀ hRM]; rw [div_le_iff₀ hδ] at hRMs; nlinarith
  set t := Real.log S.L / RMS * d
  have ht : t ≤ δ / 32 * d := mul_le_mul_of_nonneg_right hlog hd0
  have hpy : (0 : ℝ) < (S.L : ℝ) ^ jj y := by positivity
  have h2 : (S.L : ℝ) ^ (2 * jj y') ≤ ((S.L : ℝ) ^ jj y * S.L * Real.exp t) ^ 2 := by
    rw [pow_mul']
    exact pow_le_pow_left₀ (by positivity) hP 2
  have he : Real.exp t ^ 2 * Real.exp (-(δ * d)) ≤ Real.exp (-(7 / 8 * δ * d)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; exact Real.exp_le_exp.2 (by push_cast; nlinarith)
  calc ((S.L : ℝ) ^ jj y)⁻¹ * (S.L : ℝ) ^ (2 * jj y') * Real.exp (-(δ * d))
      ≤ ((S.L : ℝ) ^ jj y)⁻¹ * ((S.L : ℝ) ^ jj y * S.L * Real.exp t) ^ 2 * Real.exp (-(δ * d)) := by gcongr
    _ = (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ jj y * (Real.exp t ^ 2 * Real.exp (-(δ * d))) := by field_simp
    _ ≤ (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ jj y * Real.exp (-(7 / 8 * δ * d)) := by gcongr

/-- The number `K_v` of `eq:propagator-holder` for `G'∇^*`. -/
def Kv (S : SeqDom) (N : ℕ) (δ Cs CN β : ℝ) : ℝ :=
  Real.sqrt N * ((2 + 2 * S.L) * C2 S δ Cs CN * S.L * Real.exp (8 * S.L * δ) + Ksfb CN β * CTh S δ Cs)

set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(v), `eq:propagator-holder` for `G'∇^*`, on the torus**: for `λ = (λ_μ)` supported in
`Δ̃(y')` with `|λ_μ| ≤ Γ`, `‖ζG'D^*_𝐔λ‖_β ≤ a₀√N(a_k/a_j)^β(Z_β + Z_∞)K_v·16L³C_*a_je^{-(7/8)δd(y, y')}Γ`. -/
theorem Gp_holder_Dstar_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η Set.univ δ)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' : Site NF} (hy' : y' ∈ detB S.toDomSeq) {lam : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {Γ : ℝ}
      (hΓ : 0 ≤ Γ) (hsupp : ∀ μ x', (S.L : ℝ) ^ jj y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0)
      (hbd : ∀ μ x', hs (lam μ x') ≤ Γ)
      {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site NF → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
      (hζs : ∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
      (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β),
      Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
          SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
            Set.univ (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam) x) ≤
        SequenceAverages.a0 S * Real.sqrt N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
          (Kv S N δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) β * (16 * (S.L : ℝ) ^ 3 * Csc S N) * (S.L : ℝ) ^ jj y *
            Real.exp (-(7 / 8 * δ * S.dF y y')) * Γ))) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_torus h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ H hRMb hRMs4 hsmallT hXc hαc y y' hy' lam Γ hΓ hsupp hbd β hβ0 hβ1 ζ Zβ Zi
    hZβ hZi hζs hζb hζm => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  have ha0 := SequenceAverages.a0_pos S
  obtain ⟨hGp, -, -⟩ := hB S rfl hRM hn hGG H hRMb hRMs4 hsmallT hXc hαc ha
  set u2 := Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) Set.univ (SequenceOperators.Ds1L a1 (cfgX X) lam)
  have hπx : ∀ (g : Site NF → Matrix (Fin N) (Fin N) ℂ) x, SequenceOperators.piF0 hG Set.univ g x = piProj hG (g x) :=
    fun g x => by simp [SequenceOperators.piF0, Set.indicator_apply]
  have e3 : ∀ x, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X)
      1 Set.univ (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam) x =
      ((SequenceAverages.a0 S : ℝ) : ℂ) • piProj hG (u2 x) := fun x => by
    rw [hGp, Ds1L_scale]
    simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smul, Pi.smul_apply, smul_smul]
    rw [hπx]
    congr 1; field_simp
  simp only [e3]
  refine (holderNorm_smul_proj S hG _ ζ u2).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]
  have Hb := H.sfbHyp hy' (f := 0) (g := lam) (F := 0) (G := Γ) le_rfl hΓ (fun x _ => rfl) hsupp
    (fun x => by simp [hs, hs2, ntr]) hbd
  have hval := Hb.holder_val hβ0 hβ1 (k0 := 0) ζ hZβ hZi hζs hζb hζm (kk := S.k) ((S.toDomSeq).sc_le y)
  simp only [zero_add] at hval
  refine mul_le_mul_of_nonneg_left (hval.trans ?_) (by positivity)
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hδ := H.hδ0
  have hss := scale_shift_exp2 S hδ H.hRMs y y'
  have hM0 : M0 S (Csc S N) y' 0 Γ = 16 * S.L * Csc S N * ((S.L : ℝ) ^ (2 * jj y') * Γ) := by unfold M0; ring
  have hcs : 0 ≤ Csc S N := by unfold Csc; positivity
  have hKv : 0 ≤ Kv S N δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) β := by
    obtain ⟨hC2, -, -⟩ := consts_nonneg S hδ.le hcs (by positivity : (0 : ℝ) ≤ 4 * N * (S.L : ℝ) ^ 4) H.hα0
    have hKb : 0 ≤ Ksfb (4 * N * (S.L : ℝ) ^ 4) β := by
      unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; positivity
    have hCTh : 0 ≤ CTh S δ (Csc S N) := by
      unfold CTh CF; have : 0 ≤ (S.toContSeq).c1 (1 / 2) δ := by unfold Summation.ContSeq.c1; positivity
      positivity
    unfold Kv; positivity
  set E := Real.exp (-phiY S δ y' y)
  have hE : E = Real.exp (-(δ * S.dF y y')) := rfl
  have hr : 0 ≤ ((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hr
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [hM0]
  have key : ((S.L : ℝ) ^ jj y)⁻¹ * E * (16 * S.L * Csc S N * ((S.L : ℝ) ^ (2 * jj y') * Γ)) ≤
      16 * (S.L : ℝ) ^ 3 * Csc S N * (S.L : ℝ) ^ jj y * Real.exp (-(7 / 8 * δ * S.dF y y')) * Γ := by
    rw [hE]
    calc ((S.L : ℝ) ^ jj y)⁻¹ * Real.exp (-(δ * S.dF y y')) * (16 * S.L * Csc S N * ((S.L : ℝ) ^ (2 * jj y') * Γ))
        = 16 * S.L * Csc S N * Γ * (((S.L : ℝ) ^ jj y)⁻¹ * (S.L : ℝ) ^ (2 * jj y') *
          Real.exp (-(δ * S.dF y y'))) := by ring
      _ ≤ 16 * S.L * Csc S N * Γ * ((S.L : ℝ) ^ 2 * (S.L : ℝ) ^ jj y * Real.exp (-(7 / 8 * δ * S.dF y y'))) := by
          gcongr
      _ = _ := by ring
  have hlhs : 2 * (Real.sqrt N * (C2 S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * (S.L * ((S.L : ℝ) ^ jj y)⁻¹) *
      (Real.exp (8 * S.L * δ) * E) * (16 * S.L * Csc S N * ((S.L : ℝ) ^ (2 * jj y') * Γ)))) +
      (Real.sqrt N * (Ksfb (4 * N * (S.L : ℝ) ^ 4) β * (CTh S δ (Csc S N) * ((S.L : ℝ) ^ jj y)⁻¹ * E *
        (16 * S.L * Csc S N * ((S.L : ℝ) ^ (2 * jj y') * Γ)))) +
        2 * S.L * (Real.sqrt N * (C2 S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * (S.L * ((S.L : ℝ) ^ jj y)⁻¹) *
          (Real.exp (8 * S.L * δ) * E) * (16 * S.L * Csc S N * ((S.L : ℝ) ^ (2 * jj y') * Γ))))) =
      Kv S N δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) β *
        (((S.L : ℝ) ^ jj y)⁻¹ * E * (16 * S.L * Csc S N * ((S.L : ℝ) ^ (2 * jj y') * Γ))) := by
    unfold Kv; ring
  rw [hlhs]
  calc Kv S N δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) β *
        (((S.L : ℝ) ^ jj y)⁻¹ * E * (16 * S.L * Csc S N * ((S.L : ℝ) ^ (2 * jj y') * Γ)))
      ≤ Kv S N δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) β *
        (16 * (S.L : ℝ) ^ 3 * Csc S N * (S.L : ℝ) ^ jj y * Real.exp (-(7 / 8 * δ * S.dF y y')) * Γ) :=
        mul_le_mul_of_nonneg_left key hKv
    _ = _ := by ring

end SFBounds
end CoreLean

end
