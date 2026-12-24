/-
`thm:small-field`(v), the interchanged form `‖ζG'∇λ‖_β` of `eq:propagator-holder` (the source-side `∇` in the place
of `∇^*`): `λ` supported in `Δ̃(y')` is the sum of its restrictions to the blocks near `y'` (`sum_blk_restrict`, at
most `16(L + 3)⁴L⁴` of them, `card_blocks_near`); on each block `D_μ = D^*_μ` after the shift of the source
(`Dfw_eq_Dbw`), which lands in `Δ̃(y'')` with `d(y'', y') ≤ L + 2` (`shift_ref`); `Gp_holder_Dstar_torus` bounds each
piece, the Hölder seminorm is subadditive (`holderNorm_sum_le`), and `d(y, y'') ≥ d(y, y') - (8L² + L + 4)`.
-/
module

public import CoreLean.SFBlockCount
public import CoreLean.SFL2Tilde

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  PartitionUnity RegularAverages AxialStraightLattice BoxGeometry ConcretePairing SequenceOperators SFLocal

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option hygiene false in
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
set_option hygiene false in
local notation "jj" => (S.toDomSeq).sc

/-- The number of the pieces of the source in `Gp_holder_fw_torus`. -/
def Ncb (S : SeqDom) : ℝ := 4 * (16 * ((S.L : ℝ) + 3) ^ 4 * (S.L : ℝ) ^ 4)

lemma Kv_nonneg {δ β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 ≤ Kv S N δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) β := by
  have h1 := SFLocal.KH_ge β hβ1
  have h2 := SFLocal.KD_ge β hβ0 hβ1
  have hc : 0 ≤ (S.toContSeq).c1 (1 / 2) δ := by unfold Summation.ContSeq.c1; positivity
  have hCF : 0 ≤ CF S δ := by unfold CF; positivity
  have hCs : 0 ≤ Csc S N := by unfold Csc; positivity
  unfold Kv C2 CTh Ksfb Ksf
  have : (0 : ℝ) ≤ S.L := by positivity
  positivity

/-- **`thm:small-field`(v), the interchanged form `‖ζG'∇λ‖_β`, on the torus**: for `λ = (λ_μ)` supported in `Δ̃(y')`
with `|λ_μ| ≤ Γ`, `∇λ = Σ_μD_{𝐔,μ}λ_μ` at the spacing `a₀`, and `ζ` supported in `Δ̃(y)`,
`‖ζG'∇λ‖_β ≤ N_{cb}a₀√N(a_k/a_j)^β(Z_β + Z_∞)K_v·16L³C_*a_je^{(7/8)δ(8L² + L + 4)}e^{-(7/8)δd(y, y')}·2Γ`. -/
theorem Gp_holder_fw_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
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
            Set.univ (∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ)) x) ≤
        Ncb S * (SequenceAverages.a0 S * Real.sqrt N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
          (Kv S N δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) β * (16 * (S.L : ℝ) ^ 3 * Csc S N) * (S.L : ℝ) ^ jj y *
            (Real.exp (7 / 8 * δ * (8 * (S.L : ℝ) ^ 2 + S.L + 4)) * Real.exp (-(7 / 8 * δ * S.dF y y'))) *
              (2 * Γ))))) := by
  classical
  obtain ⟨c, hc, hB⟩ := Gp_holder_Dstar_torus h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ H hRMb hRMs4 hsmallT hXc hαc y y' hy' lam Γ hΓ hsupp hbd β hβ0 hβ1 ζ Zβ Zi
    hZβ hZi hζs hζb hζm => ?_⟩
  subst hSL
  set a : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  set Gop := SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
    Set.univ
  have hδ0 := H.hδ0
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hAd0 : ∀ (W' : (Matrix (Fin N) (Fin N) ℂ)ˣ), Ad W' (0 : Mat) = 0 := fun W' => by
    simpa using Ad_smul W' (0 : ℂ) (0 : Mat)
  -- the pieces of the source
  set lamw : Fin 4 → Site NF → Site NF → Mat := fun μ w x => if x ∈ Blk S.toDomSeq (jj w) w then lam μ x else 0
  have hdec : lam = fun μ x => ∑ w ∈ nearB S y', lamw μ w x :=
    sum_blk_restrict S y' lam fun μ x hx => hsupp μ x (by
      have h0 : (0 : ℝ) ≤ (S.L : ℝ) ^ jj y' := by positivity
      linarith)
  have hDsum : ∀ μ (s : Finset (Site NF)) (g : Site NF → Site NF → Mat),
      Dfw a (cfgX X) μ (fun x => ∑ w ∈ s, g w x) = ∑ w ∈ s, Dfw a (cfgX X) μ (g w) := fun μ s g => by
    funext x
    simp only [Dfw, Finset.sum_apply, Ad_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
  have hsrc : ∑ μ, Dfw a (cfgX X) μ (lam μ) = ∑ p ∈ (Finset.univ : Finset (Fin 4)) ×ˢ nearB S y',
      Dfw a (cfgX X) p.1 (lamw p.1 p.2) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun μ _ => ?_
    conv_lhs => rw [show lam μ = fun x => ∑ w ∈ nearB S y', lamw μ w x from congrFun hdec μ]
    rw [hDsum]
  have hGsum : ∀ x, ((ζ x : ℝ) : ℂ) • Gop (∑ μ, Dfw a (cfgX X) μ (lam μ)) x =
      ∑ p ∈ (Finset.univ : Finset (Fin 4)) ×ˢ nearB S y', ((ζ x : ℝ) : ℂ) • Gop (Dfw a (cfgX X) p.1 (lamw p.1 p.2)) x := by
    intro x
    rw [hsrc, map_sum, Finset.sum_apply, Finset.smul_sum]
  simp only [hGsum]
  refine (holderNorm_sum_le S _ _).trans ?_
  -- the bound of one piece
  set T := SequenceAverages.a0 S * Real.sqrt N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
    (Kv S N δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) β * (16 * (S.L : ℝ) ^ 3 * Csc S N) * (S.L : ℝ) ^ jj y *
      (Real.exp (7 / 8 * δ * (8 * (S.L : ℝ) ^ 2 + S.L + 4)) * Real.exp (-(7 / 8 * δ * S.dF y y'))) * (2 * Γ))))
  have hpiece : ∀ p ∈ (Finset.univ : Finset (Fin 4)) ×ˢ nearB S y',
      Transports.holderNorm S.L S.k SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Gop (Dfw a (cfgX X) p.1 (lamw p.1 p.2)) x) ≤ T := by
    rintro ⟨μ, w⟩ hp
    have hw : w ∈ nearB S y' := (Finset.mem_product.1 hp).2
    have hwB : w ∈ detB S.toDomSeq := (mem_filter.1 hw).1
    obtain ⟨w'', hw''B, hsupp'', hdist'', -⟩ := shift_ref S hwB μ
    set f' : Site NF → Mat := fun z => -Ad (cfgX X μ z) (lamw μ w (z + unit NF μ))
    set F : Fin 4 → Site NF → Mat := Pi.single μ f'
    have hF : Dfw a (cfgX X) μ (lamw μ w) = SequenceOperators.Ds1L a (cfgX X) F := by
      funext x
      rw [SequenceOperators.Ds1L_apply]
      simp only [Ds1, F]
      rw [Finset.sum_eq_single μ (fun ν _ hν => by simp [Pi.single_apply, hν]; simp [Dbw, hAd0])
        (fun h => absurd (Finset.mem_univ μ) h)]
      simp only [Pi.single_eq_same]
      rw [Dfw_scale, Dbw_scale, Dfw_eq_Dbw S (cfgX X) μ (lamw μ w)]
    have hsuppF : ∀ ν x', (S.L : ℝ) ^ jj w'' ≤ (dinf x' w'' : ℝ) → F ν x' = 0 := fun ν x' hx => by
      simp only [F]
      by_cases hν : ν = μ
      · subst hν
        simp only [Pi.single_eq_same, f', lamw]
        have : x' + unit NF ν ∉ Blk S.toDomSeq (jj w) w := fun hm => absurd (hsupp'' x' hm) (not_lt.2 hx)
        rw [if_neg this, hAd0, neg_zero]
      · simp [Pi.single_apply, hν]
    have hbdF : ∀ ν x', hs (F ν x') ≤ 2 * Γ := fun ν x' => by
      simp only [F]
      by_cases hν : ν = μ
      · subst hν
        simp only [Pi.single_eq_same, f']
        rw [SupportCont.hs_neg]
        refine (H.hs_Ad_fw ν x' _).trans ?_
        have : hs (lamw ν w (x' + unit NF ν)) ≤ Γ := by
          simp only [lamw]; split_ifs
          · exact hbd ν _
          · simpa [hs, hs2, ntr] using hΓ
        linarith
      · simp only [Pi.single_apply, hν, if_false, Pi.zero_apply]
        have : hs (0 : Mat) = 0 := by simp [hs, hs2, ntr]
        rw [this]; positivity
    have hb := hB S rfl hRM hn hGG H hRMb hRMs4 hsmallT hXc hαc (y := y) hw''B (lam := F) (Γ := 2 * Γ) (by positivity)
      hsuppF hbdF hβ0 hβ1 ζ hZβ hZi hζs hζb hζm
    simp only [Gop]
    rw [hF]
    refine hb.trans ?_
    -- the distance
    have hd1 := dF_nearB S H.hRM8 hw
    have ht1 := S.dF_triangle y w'' y'
    have ht2 := S.dF_triangle w'' w y'
    have hE : Real.exp (-(7 / 8 * δ * S.dF y w'')) ≤
        Real.exp (7 / 8 * δ * (8 * (S.L : ℝ) ^ 2 + S.L + 4)) * Real.exp (-(7 / 8 * δ * S.dF y y')) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : S.dF y y' ≤ S.dF y w'' + (8 * (S.L : ℝ) ^ 2 + S.L + 4) := by linarith
      nlinarith
    have hK : 0 ≤ Kv S N δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) β * (16 * (S.L : ℝ) ^ 3 * Csc S N) := by
      have := Kv_nonneg S (N := N) (δ := δ) hβ0 hβ1
      have hCs : 0 ≤ Csc S N := by unfold Csc; positivity
      positivity
    have ha0 : 0 ≤ SequenceAverages.a0 S * Real.sqrt N := by have := SequenceAverages.a0_pos S; positivity
    simp only [T]
    gcongr
  calc ∑ p ∈ (Finset.univ : Finset (Fin 4)) ×ˢ nearB S y', Transports.holderNorm S.L S.k SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Gop (Dfw a (cfgX X) p.1 (lamw p.1 p.2)) x)
      ≤ ∑ _p ∈ (Finset.univ : Finset (Fin 4)) ×ˢ nearB S y', T := Finset.sum_le_sum hpiece
    _ = (4 * ((nearB S y').card : ℝ)) * T := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    _ ≤ Ncb S * T := by
        have hT0 : 0 ≤ T := by
          have := Kv_nonneg S (N := N) (δ := δ) hβ0 hβ1
          have hCs : 0 ≤ Csc S N := by unfold Csc; positivity
          have ha0 := SequenceAverages.a0_pos S
          simp only [T]; positivity
        refine mul_le_mul_of_nonneg_right ?_ hT0
        have := card_blocks_near S H.hRM8 y'
        simp only [Ncb]; linarith

/-- **`thm:small-field`(viii) with (v), the interchanged source `‖ζ(G∇K)_{k₀}‖_β` for `G`, on the torus**: with the
hypotheses of `Gs_bounds_torus`, for `K = (K_ν)` supported in `Δ̃(y')` with `|K_ν| ≤ Γ`, `∇K = Σ_νD_{𝐔,ν}K_ν` on the
components at the spacing `1`, and `ζ` supported in `Δ̃(y)` (the block decomposition of `K`, `DsU_srcFw`, `shift_ref`,
and `Gs_holder_torus`). -/
theorem Gs_holder_fw_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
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
        ∀ {K : Fin 4 → Fin 4 → Site NF → Mat} {Γ : ℝ}, 0 ≤ Γ →
        (∀ ν k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → K ν k x = 0) → (∀ ν x, nsq (fun k => K ν k x) ≤ Γ ^ 2) →
        ∀ {β : ℝ}, 0 < β → β < 1 → ∀ (k0 : Fin 4), ∀ (ζ : Site NF → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi →
        (∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) →
        (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β) →
        Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
            Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k0 x) ≤
          Ncb S * (SequenceAverages.a0 S ^ 2 * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
            (Kv S N δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) β * (16 * (S.L : ℝ) ^ 3 * (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁))) * (S.L : ℝ) ^ jj y *
              (Real.exp (7 / 8 * δ₁ * (8 * (S.L : ℝ) ^ 2 + S.L + 4)) * Real.exp (-(7 / 8 * δ₁ * S.dF y y'))) *
                (2 * Γ))))) := by
  classical
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hGH⟩ := Gs_holder_torus h₀ hh₀ G hGc hG hN
  refine ⟨c, Ko, C, Ko', C', hc', hKo, hC, ?_⟩
  intro S hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ H hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  obtain ⟨-, hD, -⟩ := hGH S hSL hRM2' hRM18 hRM11 hR1' hn hGG H hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  intro y y' hy' K Γ hΓ hsupp hbd β hβ0 hβ1 k0 ζ Zβ Zi hZβ hZi hζs hζb hζm
  set Gop := Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
  have hδ0 := hδ₁0
  have hL : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
  have hAd0 : ∀ (W' : (Matrix (Fin N) (Fin N) ℂ)ˣ), Ad W' (0 : Mat) = 0 := fun W' => by
    simpa using Ad_smul W' (0 : ℂ) (0 : Mat)
  set Kw : Fin 4 → Site NF → Fin 4 → Site NF → Mat := fun ν w k x =>
    if x ∈ Blk S.toDomSeq (jj w) w then K ν k x else 0
  have hdec : ∀ ν k, K ν k = fun x => ∑ w ∈ nearB S y', Kw ν w k x := fun ν k => by
    have := sum_blk_restrict S y' (fun (p : Fin 4 × Fin 4) => K p.1 p.2) fun p x hx => hsupp p.1 p.2 x (by
      exact (le_mul_of_one_le_left (pow_nonneg hL _) (by norm_num)).trans hx.le)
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
    have h2 := H.CPg_nonneg (N := N) (δ := δ0); unfold CsV; positivity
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
              let Z := Kw μ w k (x + unit NF μ)
              have hn := H.hs_Ad_fw μ x Z
              calc hs2 (-Ad (cfgX X μ x) Z) = hs (Ad (cfgX X μ x) Z) ^ 2 := by
                    rw [← hs_sq, SupportCont.hs_neg]
                _ ≤ (2 * hs Z) ^ 2 := pow_le_pow_left₀ (hs_nonneg _) hn 2
                _ = 4 * hs2 Z := by rw [← hs_sq, mul_pow]; norm_num
          _ = 4 * ∑ k, hs2 (Kw μ w k (x + unit NF μ)) := by rw [Finset.mul_sum]
          _ ≤ (2 * Γ) ^ 2 := by
              rw [mul_pow, show (2 : ℝ)^2 = 4 by norm_num]
              exact mul_le_mul_of_nonneg_left hb (by norm_num)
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
      have hdist : S.dF y y' ≤ S.dF y w'' + (8 * (S.L : ℝ) ^ 2 + S.L + 4) := by
        linarith only [ht1, ht2, hd1, hdist'']
      let r : ℝ := 7 / 8 * δ₁
      let B : ℝ := 8 * (S.L : ℝ) ^ 2 + S.L + 4
      change -(r * S.dF y w'') ≤ r * B + -(r * S.dF y y')
      calc -(r * S.dF y w'') = (-r) * S.dF y w'' := (neg_mul _ _).symm
        _ ≤ (-r) * (S.dF y y' - B) :=
          mul_le_mul_of_nonpos_left (sub_le_iff_le_add.mpr hdist) (neg_nonpos.mpr (by positivity))
        _ = r * B + -(r * S.dF y y') := by rw [mul_sub, neg_mul, neg_mul, sub_neg_eq_add, add_comm]
    have hscale : 0 ≤ ((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β :=
      Real.rpow_nonneg (div_nonneg (pow_nonneg hL _) (pow_nonneg hL _)) _
    have hDecay := mul_le_mul_of_nonneg_left hE (mul_nonneg hKv (pow_nonneg hL (jj y)))
    have hSource := mul_le_mul_of_nonneg_right hDecay (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hΓ)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSource (add_nonneg hZβ hZi)) hscale)
      (sq_nonneg (SequenceAverages.a0 S))
  calc ∑ p ∈ (Finset.univ : Finset (Fin 4)) ×ˢ nearB S y', Transports.holderNorm S.L S.k SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
          Gop ((0 : Fin 4 → Site NF → Mat) + DsU S X (srcFw S X p.1 (fun k => Kw p.1 p.2 k))) k0 x)
      ≤ ∑ _p ∈ (Finset.univ : Finset (Fin 4)) ×ˢ nearB S y', T := Finset.sum_le_sum hpiece
    _ = (4 * ((nearB S y').card : ℝ)) * T := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    _ ≤ Ncb S * T := by
        have hT0 : 0 ≤ T := by simp only [T]; positivity
        refine mul_le_mul_of_nonneg_right ?_ hT0
        exact mul_le_mul_of_nonneg_left (card_blocks_near S H.hRM8 y') (by norm_num)
