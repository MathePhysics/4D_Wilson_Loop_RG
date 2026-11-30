/-
`thm:small-field` for a Dirichlet domain `Ω_D` (BALABAN_CORE.tex, `def:dirichlet-domain`): the torus theorems with the
operators of the domain (`PsD`, `GsD`, `RsD`, `DeltaAD`, the block inverse on `𝐁_D`), the scalar hypotheses with the
domain `Ω_D`, and `Ω_1 ⊂ Ω_D⁻` (`hwide`); the proofs are those of the torus with the bridges `ops_bridge_dir` and
`vecHyp_dir`.
-/
import CoreLean.SFDirichletOps
import CoreLean.SFDirichletVec
import CoreLean.SFHolderBw
import CoreLean.SFHolderFw
import CoreLean.SFHolderSecond
import CoreLean.SFHolderSecondBw
import CoreLean.SFHolderTorus
import CoreLean.SFInterchange
import CoreLean.SFL2Dual
import CoreLean.SFL2DualB
import CoreLean.SFL2Second
import CoreLean.SFL2SecondShiftT
import CoreLean.SFL2Tilde
import CoreLean.SFL2Torus
import CoreLean.SFSecond
import CoreLean.SFSecondBw
import CoreLean.SFSecondFw

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open AxialStraightLattice Blocks BoxGeometry CompressedInverse ConcretePairing InteriorSchauder Lattices LocalLaplacian PartitionUnity RegularAverages SFBox SFBox.SeqDomBox SFLocal SeqDom SequenceOperators SmallFieldBlocks SmallFieldCoercivity SmallFieldDecay Transports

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

/-- **`thm:small-field`(iv) for `∇^*G'`, on the torus**: at `𝐔 = e^{iX}`, `𝖺 = 1`, for `λ` supported in the block of
`y'` with `|λ| ≤ Λ` and `x` in the block of `y`, the backward difference at the spacing `a₀` of `G'λ` satisfies
`|(D^*_{𝐔,ν}G'λ)(x)| ≤ a₀·2Le^{(7/8)δ(L+4)}C_gL^{j(y)}e^{-(7/8)δd(y, y')}Λ`
(`ops_bridge_dir`, `ScalarHyp.Dbw_gradient`, `Dbw_scale`, `Dbw_comm_pi`). -/
theorem Gp_Dbw_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' x : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
      (hx : x ∈ Blk S.toDomSeq (jj y) y) {lam : Site NF → Matrix (Fin N) (Fin N) ℂ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
      (hsupp : ∀ x', x' ∉ Blk S.toDomSeq (jj y') y' → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ Λ) (ν : Fin 4),
      hs (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD lam) x) ≤
        SequenceAverages.a0 S * (2 * S.L * Real.exp (7 / 8 * δ * (S.L + 4)) *
          Cg S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ *
          Real.exp (-(7 / 8 * δ * S.dF y y')) * ((S.L : ℝ) ^ jj y * Λ)) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ ΩD H hwide hRMb hRMs4 hsmallT hXc hαc y y' x hy hy' hx lam Λ hΛ hsupp hbd ν => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  obtain ⟨hGp, -, -, -⟩ := hB S rfl hRM hn hGG ΩD H hwide hRMb hRMs4 hsmallT hXc hαc ha
  have hv := H.Dbw_gradient hy hy' hx hΛ hsupp hbd ν
  have hUc := cfgX_mem_Gc S hXc
  set g := Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) ΩD lam
  have e : SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
      ΩD lam = (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • SequenceOperators.piF0 hG Set.univ g := by
    rw [hGp]; rfl
  have hD : Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
      ((((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • SequenceOperators.piF0 hG Set.univ g) x =
      ((SequenceAverages.a0 S : ℝ) : ℂ) • piProj hG (Dbw 1 (cfgX X) ν g x) := by
    rw [Dbw_scale, ← Dbw_comm_pi S hG (cfgX X) hUc ν g x]
    simp only [Dbw, Pi.smul_apply, Ad_smul, inv_one, one_smul, ← smul_sub, smul_smul]
    congr 1
    field_simp
  rw [e, hD, hs_smul, Complex.norm_real, Real.norm_of_nonneg (SequenceAverages.a0_pos S).le]
  exact mul_le_mul_of_nonneg_left ((hs_proj_le hG _).trans hv) (SequenceAverages.a0_pos S).le

/-- **`thm:small-field`(iv) for `G'∇`, on the torus**: at `𝐔 = e^{iX}`, `𝖺 = 1`, for `f = (f_μ)` supported in the
block of `y'` with `|f_μ| ≤ Λ` and `x` in the block of `y`, with the forward differences at the spacing `a₀`,
`|(G'Σ_μD_{𝐔,μ}f_μ)(x)| ≤ a₀·8e^{(7/8)δ(L+2)}C_vL^{j(y)}e^{-(7/8)δd(y, y')}Λ`
(`ops_bridge_dir`, `ScalarHyp.Gp_grad_values`, `Dfw_scale`). -/
theorem Gp_grad_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' x : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
      (hx : x ∈ Blk S.toDomSeq (jj y) y) {f : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
      (hsupp : ∀ μ x', x' ∉ Blk S.toDomSeq (jj y') y' → f μ x' = 0) (hbd : ∀ μ x', hs (f μ x') ≤ Λ),
      hs (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
          ΩD (fun z => ∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (f μ) z) x) ≤
        SequenceAverages.a0 S * (8 * Real.exp (7 / 8 * δ * (S.L + 2)) * Cv S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) *
          Real.exp (-(7 / 8 * δ * S.dF y y')) * ((S.L : ℝ) ^ jj y * Λ)) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ ΩD H hwide hRMb hRMs4 hsmallT hXc hαc y y' x hy hy' hx f Λ hΛ hsupp hbd => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  obtain ⟨hGp, -, -, -⟩ := hB S rfl hRM hn hGG ΩD H hwide hRMb hRMs4 hsmallT hXc hαc ha
  have hv := H.Gp_grad_values hy hy' hx hΛ hsupp hbd
  have hπx : ∀ g : Site NF → Matrix (Fin N) (Fin N) ℂ,
      SequenceOperators.piF0 hG Set.univ g x = piProj hG (g x) := fun g => by
    simp [SequenceOperators.piF0, Set.indicator_apply]
  have hsrc : (fun z => ∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (f μ) z) =
      (((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • (fun z => ∑ μ, Dfw 1 (cfgX X) μ (f μ) z) := by
    funext z
    simp only [Pi.smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun μ _ => by rw [Dfw_scale]; rfl
  rw [hGp, hsrc]
  simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smul, Pi.smul_apply, smul_smul]
  rw [hπx, hs_smul]
  have hn : ‖(((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ * ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2‖ = SequenceAverages.a0 S := by
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (SequenceAverages.a0_pos S).le]
    have := (SequenceAverages.a0_pos S).ne'
    field_simp
  rw [hn]
  exact mul_le_mul_of_nonneg_left ((hs_proj_le hG _).trans hv) (SequenceAverages.a0_pos S).le

set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(v), `eq:propagator-holder` with `∇^*` in the place of `∇` (`‖ζ∇^*G'λ‖_β`), on the
torus** (`SFBHyp.holder_Dbw`, `Dbw_scale`, `Dbw_comm_pi`). -/
theorem Gp_holder_Dbw_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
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
          Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD lam) x) ≤
        SequenceAverages.a0 S * Real.sqrt N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
          (Khb S N δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β * (16 * (S.L : ℝ) ^ 4 * Csc S N) * (S.L : ℝ) ^ jj y *
            Real.exp (-(7 / 8 * δ * S.dF y y')) * F))) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ ΩD H hwide hRMb hRMs4 hsmallT hXc hαc y y' hy' lam F hF hsupp hbd β hβ0 hβ1 ζ Zβ Zi
    hZβ hZi hζs hζb hζm ν => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  have ha0 := SequenceAverages.a0_pos S
  obtain ⟨hGp, -, -, -⟩ := hB S rfl hRM hn hGG ΩD H hwide hRMb hRMs4 hsmallT hXc hαc ha
  have hUc := cfgX_mem_Gc S hXc
  set u1 := Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) ΩD lam
  have e2 : ∀ x, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
      (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
        lam) x = ((SequenceAverages.a0 S : ℝ) : ℂ) • piProj hG (Dbw 1 (cfgX X) ν u1 x) := fun x => by
    have e : SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
        ΩD lam = (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • SequenceOperators.piF0 hG Set.univ u1 := by
      rw [hGp]; rfl
    rw [e, Dbw_scale, ← Dbw_comm_pi S hG (cfgX X) hUc ν u1 x]
    simp only [Dbw, Pi.smul_apply, Ad_smul, inv_one, one_smul, ← smul_sub, smul_smul]
    congr 1; field_simp
  simp only [e2]
  refine (holderNorm_smul_proj S hG _ ζ (fun x => Dbw 1 (cfgX X) ν u1 x)).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]
  -- the fine model
  have Hb := H.sfbHyp hy' (f := lam) (g := 0) (F := F) (G := 0) hF le_rfl hsupp (fun μ x _ => rfl) hbd
    (fun μ x => by simp [hs, hs2, ntr])
  have hgrad := Hb.holder_Dbw (fun k μ x => rfl) hβ0 hβ1 (k0 := 0) ν ζ hZβ hZi hζs hζb hζm (kk := S.k)
    ((S.toDomSeq).sc_le y)
  simp only [map_zero, add_zero] at hgrad
  refine mul_le_mul_of_nonneg_left (hgrad.trans ?_) (by positivity)
  -- the constants
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hδ := H.hδ0
  have hss := scale_shift_exp S hδ H.hRMs y y'
  have hM0 : M0 S (Csc S N) y' F 0 = 16 * S.L * Csc S N * ((S.L : ℝ) ^ (3 * jj y') * F) := by unfold M0; ring
  have hKh : 0 ≤ Khb S N δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β := by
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
    unfold Khb; positivity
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
  calc Khb S N δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β *
        (((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * E * (16 * S.L * Csc S N * ((S.L : ℝ) ^ (3 * jj y') * F)))
      ≤ Khb S N δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β *
        (16 * (S.L : ℝ) ^ 4 * Csc S N * (S.L : ℝ) ^ jj y * Real.exp (-(7 / 8 * δ * S.dF y y')) * F) :=
        mul_le_mul_of_nonneg_left key hKh
    _ = _ := by ring



open PartitionUnity RegularAverages AxialStraightLattice BoxGeometry ConcretePairing SequenceOperators
  CompressedInverse

set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(v), `eq:propagator-holder` for `G'∇^*`, on the torus**: for `λ = (λ_μ)` supported in
`Δ̃(y')` with `|λ_μ| ≤ Γ`, `‖ζG'D^*_𝐔λ‖_β ≤ a₀√N(a_k/a_j)^β(Z_β + Z_∞)K_v·16L³C_*a_je^{-(7/8)δd(y, y')}Γ`. -/
theorem Gp_holder_Dstar_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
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
            ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam) x) ≤
        SequenceAverages.a0 S * Real.sqrt N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
          (Kv S N δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) β * (16 * (S.L : ℝ) ^ 3 * Csc S N) * (S.L : ℝ) ^ jj y *
            Real.exp (-(7 / 8 * δ * S.dF y y')) * Γ))) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ ΩD H hwide hRMb hRMs4 hsmallT hXc hαc y y' hy' lam Γ hΓ hsupp hbd β hβ0 hβ1 ζ Zβ Zi
    hZβ hZi hζs hζb hζm => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  have ha0 := SequenceAverages.a0_pos S
  obtain ⟨hGp, -, -, -⟩ := hB S rfl hRM hn hGG ΩD H hwide hRMb hRMs4 hsmallT hXc hαc ha
  set u2 := Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) ΩD (SequenceOperators.Ds1L a1 (cfgX X) lam)
  have hπx : ∀ (g : Site NF → Matrix (Fin N) (Fin N) ℂ) x, SequenceOperators.piF0 hG Set.univ g x = piProj hG (g x) :=
    fun g x => by simp [SequenceOperators.piF0, Set.indicator_apply]
  have e3 : ∀ x, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X)
      1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam) x =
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

set_option maxHeartbeats 6400000 in
/-- **`thm:small-field`(v), the interchanged form `‖ζG'∇λ‖_β`, on the torus**: for `λ = (λ_μ)` supported in `Δ̃(y')`
with `|λ_μ| ≤ Γ`, `∇λ = Σ_μD_{𝐔,μ}λ_μ` at the spacing `a₀`, and `ζ` supported in `Δ̃(y)`,
`‖ζG'∇λ‖_β ≤ N_{cb}a₀√N(a_k/a_j)^β(Z_β + Z_∞)K_v·16L³C_*a_je^{(7/8)δ(8L² + L + 4)}e^{-(7/8)δd(y, y')}·2Γ`. -/
theorem Gp_holder_fw_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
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
            ΩD (∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ)) x) ≤
        Ncb S * (SequenceAverages.a0 S * Real.sqrt N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
          (Kv S N δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) β * (16 * (S.L : ℝ) ^ 3 * Csc S N) * (S.L : ℝ) ^ jj y *
            (Real.exp (7 / 8 * δ * (8 * (S.L : ℝ) ^ 2 + S.L + 4)) * Real.exp (-(7 / 8 * δ * S.dF y y'))) *
              (2 * Γ))))) := by
  classical
  obtain ⟨c, hc, hB⟩ := Gp_holder_Dstar_dir h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ ΩD H hwide hRMb hRMs4 hsmallT hXc hαc y y' hy' lam Γ hΓ hsupp hbd β hβ0 hβ1 ζ Zβ Zi
    hZβ hZi hζs hζb hζm => ?_⟩
  subst hSL
  set a : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  set Gop := SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
    ΩD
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
    have hb := hB S rfl hRM hn hGG ΩD H hwide hRMb hRMs4 hsmallT hXc hαc (y := y) hw''B (lam := F) (Γ := 2 * Γ) (by positivity)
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

set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(v), `eq:propagator-holder` for `∇G'`, on the torus.** -/
theorem Gp_holder_grad_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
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
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD lam) x) ≤
        SequenceAverages.a0 S * Real.sqrt N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
          (Kh S N δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β * (16 * (S.L : ℝ) ^ 4 * Csc S N) * (S.L : ℝ) ^ jj y *
            Real.exp (-(7 / 8 * δ * S.dF y y')) * F))) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ ΩD H hwide hRMb hRMs4 hsmallT hXc hαc y y' hy' lam F hF hsupp hbd β hβ0 hβ1 ζ Zβ Zi
    hZβ hZi hζs hζb hζm ν => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  have ha0 := SequenceAverages.a0_pos S
  obtain ⟨hGp, -, -, -⟩ := hB S rfl hRM hn hGG ΩD H hwide hRMb hRMs4 hsmallT hXc hαc ha
  have hUc := cfgX_mem_Gc S hXc
  set u1 := Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) ΩD lam
  have e2 : ∀ x, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
      (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
        lam) x = ((SequenceAverages.a0 S : ℝ) : ℂ) • piProj hG (Dfw 1 (cfgX X) ν u1 x) := fun x => by
    have e : SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
        ΩD lam = (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • SequenceOperators.piF0 hG Set.univ u1 := by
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

set_option maxHeartbeats 3200000 in
/-- **`thm:small-field`(v), `eq:propagator-second-holder` for `G'`, on the torus**: for `λ = (λ_μ)` supported in
`Δ̃(y')` with `|λ| ≤ Γ` and the modulus `Λ_m` at the exponent `β` and the scale `j'`, with the differences at the
spacing `a₀`, `‖ζD_{𝐔,ν}G'D^*_𝐔λ‖_β ≤ N(a_k/a_j)^β(Z_β + Z_∞)K₂e^{-(7/8)δd(y, y')}(Λ_m + Γ)`. -/
theorem Gp_holder_second_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' : Site NF} (hy' : y' ∈ detB S.toDomSeq) {lam : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ}
      {Γ Λm β : ℝ} (hΓ : 0 ≤ Γ) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β < 1)
      (hsupp : ∀ μ x', (S.L : ℝ) ^ jj y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Γ)
      (hmod : ∀ μ (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
        hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β)
      (ζ : Site NF → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
      (hζs : ∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
      (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β)
      (ν : Fin 4),
      Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
          Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
              (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam)) x) ≤
        N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
          (K2h S N δ α₁ β * Real.exp (-(7 / 8 * δ * S.dF y y')) * (Λm + Γ)))) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ ΩD H hwide hRMb hRMs4 hsmallT hXc hαc y y' hy' lam Γ Λm β hΓ hΛm hβ0 hβ1 hsupp hbd
    hmod ζ Zβ Zi hZβ hZi hζs hζb hζm ν => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  obtain ⟨hGp, -, -, -⟩ := hB S rfl hRM hn hGG ΩD H hwide hRMb hRMs4 hsmallT hXc hαc ha
  have hUc := cfgX_mem_Gc S hXc
  set u2 := Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) ΩD (SequenceOperators.Ds1L a1 (cfgX X) lam)
  have e4 : ∀ x, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
      (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
        (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam)) x =
      (1 : ℂ) • piProj hG (Dfw 1 (cfgX X) ν u2 x) := fun x => by
    have e : SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
        ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam) =
        ((SequenceAverages.a0 S : ℝ) : ℂ) • SequenceOperators.piF0 hG Set.univ u2 := by
      rw [hGp, Ds1L_scale]
      simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smul, smul_smul]
      congr 1; field_simp
    rw [e, Dfw_scale, ← Dfw_comm_pi S hG (cfgX X) hUc ν u2 x]
    simp only [Dfw, Pi.smul_apply, Ad_smul, inv_one, one_smul, ← smul_sub, smul_smul]
    rw [one_mul, inv_mul_cancel₀ ha, one_smul]
  simp only [e4]
  refine (holderNorm_smul_proj S hG _ ζ (fun x => Dfw 1 (cfgX X) ν u2 x)).trans ?_
  rw [norm_one, one_mul]
  have Hb := H.sfbHyp hy' (f := 0) (g := lam) (F := 0) (G := Γ) le_rfl hΓ (fun x _ => rfl) hsupp
    (fun x => by simp [hs, hs2, ntr]) hbd
  have hsec := Hb.holder_second hβ0 hβ1 hΛm (fun k μ a b hab => hmod μ a b hab) (k0 := 0) ν ζ hZβ hZi hζs hζb hζm
    (kk := S.k) ((S.toDomSeq).sc_le y)
  simp only [zero_add] at hsec
  have hN0 : (0 : ℝ) ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hNN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg _)
  -- the constants
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hδ := H.hδ0
  have hss := scale_shift_exp0 S hδ H.hRMs y y'
  have hM0 : M0 S (Csc S N) y' 0 Γ = 16 * S.L * Csc S N * ((S.L : ℝ) ^ (2 * jj y') * Γ) := by unfold M0; ring
  set E := Real.exp (-phiY S δ y' y)
  have hE : E = Real.exp (-(δ * S.dF y y')) := rfl
  have hE7 : E ≤ Real.exp (-(7 / 8 * δ * S.dF y y')) := by
    rw [hE]; exact Real.exp_le_exp.2 (by have := S.dF_nonneg y y'; nlinarith)
  set E7 := Real.exp (-(7 / 8 * δ * S.dF y y'))
  have hcs : 0 ≤ Csc S N := by unfold Csc; positivity
  obtain ⟨hC2, -, -⟩ := consts_nonneg S hδ.le hcs (by positivity : (0 : ℝ) ≤ 4 * N * (S.L : ℝ) ^ 4) H.hα0
  have hβ' : 0 < min β (1 / 2) := lt_min hβ0 (by norm_num)
  have hKb : 0 ≤ Ksfb (4 * N * (S.L : ℝ) ^ 4) β := by
    unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; positivity
  have hKb' : 0 ≤ Ksfb (4 * N * (S.L : ℝ) ^ 4) (min β (1 / 2)) := by
    unfold Ksfb; have := KH_ge (min β (1 / 2)) (by have := min_le_right β (1 / 2); linarith)
    have := KD_ge (min β (1 / 2)) hβ' (by have := min_le_right β (1 / 2); linarith); positivity
  have hCTh : 0 ≤ CTh S δ (Csc S N) := by
    unfold CTh CF; have : 0 ≤ (S.toContSeq).c1 (1 / 2) δ := by unfold Summation.ContSeq.c1; positivity
    positivity
  have hα0 := H.hα0
  -- `a_j^{-2}e^{-φ(y)}M₀ ≤ 16L³C_*e^{-(7/8)δd}Γ`
  have hkey : ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * E * (16 * S.L * Csc S N * ((S.L : ℝ) ^ (2 * jj y') * Γ)) ≤
      16 * (S.L : ℝ) ^ 3 * Csc S N * E7 * Γ := by
    rw [hE]
    calc ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * Real.exp (-(δ * S.dF y y')) * (16 * S.L * Csc S N * ((S.L : ℝ) ^ (2 * jj y') * Γ))
        = 16 * S.L * Csc S N * Γ * (((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * (S.L : ℝ) ^ (2 * jj y') *
          Real.exp (-(δ * S.dF y y'))) := by ring
      _ ≤ 16 * S.L * Csc S N * Γ * ((S.L : ℝ) ^ 2 * E7) := by gcongr
      _ = _ := by ring
  have hΓE : (Λm + 2 * Γ) * E ≤ 2 * ((Λm + Γ) * E7) := by
    have : (Λm + 2 * Γ) ≤ 2 * (Λm + Γ) := by linarith
    have hE0 : 0 ≤ E := Real.exp_pos _ |>.le
    calc (Λm + 2 * Γ) * E ≤ 2 * (Λm + Γ) * E7 := mul_le_mul this hE7 hE0 (by positivity)
      _ = _ := by ring
  have hΓ7 : Γ * E7 ≤ (Λm + Γ) * E7 := by
    have := Real.exp_pos (-(7 / 8 * δ * S.dF y y')); nlinarith
  refine le_trans (mul_le_mul_of_nonneg_left hsec hN0) ?_
  rw [hM0]
  have hr : 0 ≤ ((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β := by positivity
  -- reorganise and bound
  set A1 := 3 * (S.L : ℝ) ^ 4 + Ksfb (4 * N * (S.L : ℝ) ^ 4) (min β (1 / 2)) * CTh S δ (Csc S N) +
    24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4)
  set A2 := Ksfb (4 * N * (S.L : ℝ) ^ 4) β * CTh S δ (Csc S N) * (1 + 6 * α₁ * S.L) + 16 * α₁ * (S.L : ℝ) ^ 4 *
    C2 S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (8 * S.L * δ)
  set Kb' := Ksfb (4 * N * (S.L : ℝ) ^ 4) (min β (1 / 2))
  set Kb := Ksfb (4 * N * (S.L : ℝ) ^ 4) β
  set Mt := ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * E * (16 * S.L * Csc S N * ((S.L : ℝ) ^ (2 * jj y') * Γ))
  have hA1 : 0 ≤ A1 := by positivity
  have hA2 : 0 ≤ A2 := by positivity
  have e8 := Real.exp_pos (8 * S.L * δ)
  have eL := Real.exp_pos (S.L : ℝ)
  have hexpr : (2 * (Real.sqrt N * (A1 * ((S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ jj y)⁻¹ ^ 2) * (Real.exp (8 * S.L * δ) * E) *
        (16 * S.L * Csc S N * ((S.L : ℝ) ^ (2 * jj y') * Γ)) + Kb' * ((1 : ℕ) : ℝ) * S.L * Real.exp S.L *
          (Λm + 2 * Γ) * (Real.exp (8 * S.L * δ) * E))) +
      (Real.sqrt N * (A2 * ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * E * (16 * S.L * Csc S N * ((S.L : ℝ) ^ (2 * jj y') * Γ)) +
        Kb * (((1 : ℕ) : ℝ) * (S.L : ℝ) ^ 2 * Real.exp S.L * (Λm + 2 * Γ) * E)) +
        2 * S.L * (Real.sqrt N * (A1 * ((S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ jj y)⁻¹ ^ 2) * (Real.exp (8 * S.L * δ) * E) *
          (16 * S.L * Csc S N * ((S.L : ℝ) ^ (2 * jj y') * Γ)) + Kb' * ((1 : ℕ) : ℝ) * S.L * Real.exp S.L *
            (Λm + 2 * Γ) * (Real.exp (8 * S.L * δ) * E))))) =
      Real.sqrt N * ((2 + 2 * S.L) * (A1 * (S.L : ℝ) ^ 2 * Real.exp (8 * S.L * δ) * Mt +
        Kb' * S.L * Real.exp S.L * Real.exp (8 * S.L * δ) * ((Λm + 2 * Γ) * E)) +
        A2 * Mt + Kb * (S.L : ℝ) ^ 2 * Real.exp S.L * ((Λm + 2 * Γ) * E)) := by
    simp only [Mt]; push_cast; ring
  rw [hexpr]
  have hbound : (2 + 2 * S.L) * (A1 * (S.L : ℝ) ^ 2 * Real.exp (8 * S.L * δ) * Mt +
      Kb' * S.L * Real.exp S.L * Real.exp (8 * S.L * δ) * ((Λm + 2 * Γ) * E)) + A2 * Mt +
      Kb * (S.L : ℝ) ^ 2 * Real.exp S.L * ((Λm + 2 * Γ) * E) ≤ K2h S N δ α₁ β * E7 * (Λm + Γ) := by
    have hMt : Mt ≤ 16 * (S.L : ℝ) ^ 3 * Csc S N * ((Λm + Γ) * E7) := by
      calc Mt ≤ 16 * (S.L : ℝ) ^ 3 * Csc S N * E7 * Γ := hkey
        _ = 16 * (S.L : ℝ) ^ 3 * Csc S N * (Γ * E7) := by ring
        _ ≤ 16 * (S.L : ℝ) ^ 3 * Csc S N * ((Λm + Γ) * E7) := by gcongr
    have hc1 : 0 ≤ A1 * (S.L : ℝ) ^ 2 * Real.exp (8 * S.L * δ) := by positivity
    have hc2 : 0 ≤ Kb' * S.L * Real.exp S.L * Real.exp (8 * S.L * δ) := by positivity
    have hc3 : 0 ≤ Kb * (S.L : ℝ) ^ 2 * Real.exp S.L := by positivity
    have hL2 : (0 : ℝ) ≤ 2 + 2 * S.L := by positivity
    calc (2 + 2 * S.L) * (A1 * (S.L : ℝ) ^ 2 * Real.exp (8 * S.L * δ) * Mt +
          Kb' * S.L * Real.exp S.L * Real.exp (8 * S.L * δ) * ((Λm + 2 * Γ) * E)) + A2 * Mt +
          Kb * (S.L : ℝ) ^ 2 * Real.exp S.L * ((Λm + 2 * Γ) * E)
        ≤ (2 + 2 * S.L) * (A1 * (S.L : ℝ) ^ 2 * Real.exp (8 * S.L * δ) *
            (16 * (S.L : ℝ) ^ 3 * Csc S N * ((Λm + Γ) * E7)) +
          Kb' * S.L * Real.exp S.L * Real.exp (8 * S.L * δ) * (2 * ((Λm + Γ) * E7))) +
          A2 * (16 * (S.L : ℝ) ^ 3 * Csc S N * ((Λm + Γ) * E7)) +
          Kb * (S.L : ℝ) ^ 2 * Real.exp S.L * (2 * ((Λm + Γ) * E7)) := by gcongr
      _ = K2h S N δ α₁ β * E7 * (Λm + Γ) := by
          simp only [K2h, A1, A2, Kb, Kb']; ring
  calc Real.sqrt N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
        (Real.sqrt N * ((2 + 2 * S.L) * (A1 * (S.L : ℝ) ^ 2 * Real.exp (8 * S.L * δ) * Mt +
          Kb' * S.L * Real.exp S.L * Real.exp (8 * S.L * δ) * ((Λm + 2 * Γ) * E)) + A2 * Mt +
          Kb * (S.L : ℝ) ^ 2 * Real.exp S.L * ((Λm + 2 * Γ) * E)))))
      ≤ Real.sqrt N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
        (Real.sqrt N * (K2h S N δ α₁ β * E7 * (Λm + Γ))))) := by gcongr
    _ = N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) * (K2h S N δ α₁ β * E7 * (Λm + Γ)))) := by
        linear_combination (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
          (K2h S N δ α₁ β * E7 * (Λm + Γ)))) * hNN

set_option maxHeartbeats 3200000 in
/-- **`thm:small-field`(v), `eq:propagator-second-holder` for `G'` with `∇^*` in the place of the left `∇`, on
the torus** (`(2 + 8α₁L²)` times the bound of `Gp_holder_second_dir`; `SFBHyp.holder_second_bw`): for `λ = (λ_μ)` supported in
`Δ̃(y')` with `|λ| ≤ Γ` and the modulus `Λ_m` at the exponent `β` and the scale `j'`, with the differences at the
spacing `a₀`, `‖ζD_{𝐔,ν}G'D^*_𝐔λ‖_β ≤ N(a_k/a_j)^β(Z_β + Z_∞)K₂e^{-(7/8)δd(y, y')}(Λ_m + Γ)`. -/
theorem Gp_holder_second_bw_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' : Site NF} (hy' : y' ∈ detB S.toDomSeq) {lam : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ}
      {Γ Λm β : ℝ} (hΓ : 0 ≤ Γ) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β < 1)
      (hsupp : ∀ μ x', (S.L : ℝ) ^ jj y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Γ)
      (hmod : ∀ μ (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
        hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β)
      (ζ : Site NF → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
      (hζs : ∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
      (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β)
      (ν : Fin 4),
      Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
          Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
              (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam)) x) ≤
        (2 + 8 * α₁ * (S.L : ℝ) ^ 2) * (N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
          (K2h S N δ α₁ β * Real.exp (-(7 / 8 * δ * S.dF y y')) * (Λm + Γ))))) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ ΩD H hwide hRMb hRMs4 hsmallT hXc hαc y y' hy' lam Γ Λm β hΓ hΛm hβ0 hβ1 hsupp hbd
    hmod ζ Zβ Zi hZβ hZi hζs hζb hζm ν => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  obtain ⟨hGp, -, -, -⟩ := hB S rfl hRM hn hGG ΩD H hwide hRMb hRMs4 hsmallT hXc hαc ha
  have hUc := cfgX_mem_Gc S hXc
  set u2 := Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) ΩD (SequenceOperators.Ds1L a1 (cfgX X) lam)
  have e4 : ∀ x, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
      (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
        (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam)) x =
      (1 : ℂ) • piProj hG (Dbw 1 (cfgX X) ν u2 x) := fun x => by
    have e : SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
        ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam) =
        ((SequenceAverages.a0 S : ℝ) : ℂ) • SequenceOperators.piF0 hG Set.univ u2 := by
      rw [hGp, Ds1L_scale]
      simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smul, smul_smul]
      congr 1; field_simp
    rw [e, Dbw_scale, ← Dbw_comm_pi S hG (cfgX X) hUc ν u2 x]
    simp only [Dbw, Pi.smul_apply, Ad_smul, inv_one, one_smul, ← smul_sub, smul_smul]
    rw [one_mul, inv_mul_cancel₀ ha, one_smul]
  simp only [e4]
  refine (holderNorm_smul_proj S hG _ ζ (fun x => Dbw 1 (cfgX X) ν u2 x)).trans ?_
  rw [norm_one, one_mul]
  have Hb := H.sfbHyp hy' (f := 0) (g := lam) (F := 0) (G := Γ) le_rfl hΓ (fun x _ => rfl) hsupp
    (fun x => by simp [hs, hs2, ntr]) hbd
  have hsec := Hb.holder_second_bw hβ0 hβ1 hΛm (fun k μ a b hab => hmod μ a b hab) (k0 := 0) ν ζ hZβ hZi hζs hζb hζm
    (kk := S.k) ((S.toDomSeq).sc_le y)
  simp only [zero_add] at hsec
  have hN0 : (0 : ℝ) ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hNN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg _)
  -- the constants
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hδ := H.hδ0
  have hss := scale_shift_exp0 S hδ H.hRMs y y'
  have hM0 : M0 S (Csc S N) y' 0 Γ = 16 * S.L * Csc S N * ((S.L : ℝ) ^ (2 * jj y') * Γ) := by unfold M0; ring
  set E := Real.exp (-phiY S δ y' y)
  have hE : E = Real.exp (-(δ * S.dF y y')) := rfl
  have hE7 : E ≤ Real.exp (-(7 / 8 * δ * S.dF y y')) := by
    rw [hE]; exact Real.exp_le_exp.2 (by have := S.dF_nonneg y y'; nlinarith)
  set E7 := Real.exp (-(7 / 8 * δ * S.dF y y'))
  have hcs : 0 ≤ Csc S N := by unfold Csc; positivity
  obtain ⟨hC2, -, -⟩ := consts_nonneg S hδ.le hcs (by positivity : (0 : ℝ) ≤ 4 * N * (S.L : ℝ) ^ 4) H.hα0
  have hβ' : 0 < min β (1 / 2) := lt_min hβ0 (by norm_num)
  have hKb : 0 ≤ Ksfb (4 * N * (S.L : ℝ) ^ 4) β := by
    unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; positivity
  have hKb' : 0 ≤ Ksfb (4 * N * (S.L : ℝ) ^ 4) (min β (1 / 2)) := by
    unfold Ksfb; have := KH_ge (min β (1 / 2)) (by have := min_le_right β (1 / 2); linarith)
    have := KD_ge (min β (1 / 2)) hβ' (by have := min_le_right β (1 / 2); linarith); positivity
  have hCTh : 0 ≤ CTh S δ (Csc S N) := by
    unfold CTh CF; have : 0 ≤ (S.toContSeq).c1 (1 / 2) δ := by unfold Summation.ContSeq.c1; positivity
    positivity
  have hα0 := H.hα0
  -- `a_j^{-2}e^{-φ(y)}M₀ ≤ 16L³C_*e^{-(7/8)δd}Γ`
  have hkey : ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * E * (16 * S.L * Csc S N * ((S.L : ℝ) ^ (2 * jj y') * Γ)) ≤
      16 * (S.L : ℝ) ^ 3 * Csc S N * E7 * Γ := by
    rw [hE]
    calc ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * Real.exp (-(δ * S.dF y y')) * (16 * S.L * Csc S N * ((S.L : ℝ) ^ (2 * jj y') * Γ))
        = 16 * S.L * Csc S N * Γ * (((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * (S.L : ℝ) ^ (2 * jj y') *
          Real.exp (-(δ * S.dF y y'))) := by ring
      _ ≤ 16 * S.L * Csc S N * Γ * ((S.L : ℝ) ^ 2 * E7) := by gcongr
      _ = _ := by ring
  have hΓE : (Λm + 2 * Γ) * E ≤ 2 * ((Λm + Γ) * E7) := by
    have : (Λm + 2 * Γ) ≤ 2 * (Λm + Γ) := by linarith
    have hE0 : 0 ≤ E := Real.exp_pos _ |>.le
    calc (Λm + 2 * Γ) * E ≤ 2 * (Λm + Γ) * E7 := mul_le_mul this hE7 hE0 (by positivity)
      _ = _ := by ring
  have hΓ7 : Γ * E7 ≤ (Λm + Γ) * E7 := by
    have := Real.exp_pos (-(7 / 8 * δ * S.dF y y')); nlinarith
  refine le_trans (mul_le_mul_of_nonneg_left hsec hN0) ?_
  refine le_trans (le_of_eq (mul_left_comm _ _ _)) ?_
  refine mul_le_mul_of_nonneg_left ?_ (by have := H.hα0; positivity)
  rw [hM0]
  have hr : 0 ≤ ((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β := by positivity
  -- reorganise and bound
  set A1 := 3 * (S.L : ℝ) ^ 4 + Ksfb (4 * N * (S.L : ℝ) ^ 4) (min β (1 / 2)) * CTh S δ (Csc S N) +
    24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4)
  set A2 := Ksfb (4 * N * (S.L : ℝ) ^ 4) β * CTh S δ (Csc S N) * (1 + 6 * α₁ * S.L) + 16 * α₁ * (S.L : ℝ) ^ 4 *
    C2 S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (8 * S.L * δ)
  set Kb' := Ksfb (4 * N * (S.L : ℝ) ^ 4) (min β (1 / 2))
  set Kb := Ksfb (4 * N * (S.L : ℝ) ^ 4) β
  set Mt := ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * E * (16 * S.L * Csc S N * ((S.L : ℝ) ^ (2 * jj y') * Γ))
  have hA1 : 0 ≤ A1 := by positivity
  have hA2 : 0 ≤ A2 := by positivity
  have e8 := Real.exp_pos (8 * S.L * δ)
  have eL := Real.exp_pos (S.L : ℝ)
  have hexpr : (2 * (Real.sqrt N * (A1 * ((S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ jj y)⁻¹ ^ 2) * (Real.exp (8 * S.L * δ) * E) *
        (16 * S.L * Csc S N * ((S.L : ℝ) ^ (2 * jj y') * Γ)) + Kb' * ((1 : ℕ) : ℝ) * S.L * Real.exp S.L *
          (Λm + 2 * Γ) * (Real.exp (8 * S.L * δ) * E))) +
      (Real.sqrt N * (A2 * ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * E * (16 * S.L * Csc S N * ((S.L : ℝ) ^ (2 * jj y') * Γ)) +
        Kb * (((1 : ℕ) : ℝ) * (S.L : ℝ) ^ 2 * Real.exp S.L * (Λm + 2 * Γ) * E)) +
        2 * S.L * (Real.sqrt N * (A1 * ((S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ jj y)⁻¹ ^ 2) * (Real.exp (8 * S.L * δ) * E) *
          (16 * S.L * Csc S N * ((S.L : ℝ) ^ (2 * jj y') * Γ)) + Kb' * ((1 : ℕ) : ℝ) * S.L * Real.exp S.L *
            (Λm + 2 * Γ) * (Real.exp (8 * S.L * δ) * E))))) =
      Real.sqrt N * ((2 + 2 * S.L) * (A1 * (S.L : ℝ) ^ 2 * Real.exp (8 * S.L * δ) * Mt +
        Kb' * S.L * Real.exp S.L * Real.exp (8 * S.L * δ) * ((Λm + 2 * Γ) * E)) +
        A2 * Mt + Kb * (S.L : ℝ) ^ 2 * Real.exp S.L * ((Λm + 2 * Γ) * E)) := by
    simp only [Mt]; push_cast; ring
  rw [hexpr]
  have hbound : (2 + 2 * S.L) * (A1 * (S.L : ℝ) ^ 2 * Real.exp (8 * S.L * δ) * Mt +
      Kb' * S.L * Real.exp S.L * Real.exp (8 * S.L * δ) * ((Λm + 2 * Γ) * E)) + A2 * Mt +
      Kb * (S.L : ℝ) ^ 2 * Real.exp S.L * ((Λm + 2 * Γ) * E) ≤ K2h S N δ α₁ β * E7 * (Λm + Γ) := by
    have hMt : Mt ≤ 16 * (S.L : ℝ) ^ 3 * Csc S N * ((Λm + Γ) * E7) := by
      calc Mt ≤ 16 * (S.L : ℝ) ^ 3 * Csc S N * E7 * Γ := hkey
        _ = 16 * (S.L : ℝ) ^ 3 * Csc S N * (Γ * E7) := by ring
        _ ≤ 16 * (S.L : ℝ) ^ 3 * Csc S N * ((Λm + Γ) * E7) := by gcongr
    have hc1 : 0 ≤ A1 * (S.L : ℝ) ^ 2 * Real.exp (8 * S.L * δ) := by positivity
    have hc2 : 0 ≤ Kb' * S.L * Real.exp S.L * Real.exp (8 * S.L * δ) := by positivity
    have hc3 : 0 ≤ Kb * (S.L : ℝ) ^ 2 * Real.exp S.L := by positivity
    have hL2 : (0 : ℝ) ≤ 2 + 2 * S.L := by positivity
    calc (2 + 2 * S.L) * (A1 * (S.L : ℝ) ^ 2 * Real.exp (8 * S.L * δ) * Mt +
          Kb' * S.L * Real.exp S.L * Real.exp (8 * S.L * δ) * ((Λm + 2 * Γ) * E)) + A2 * Mt +
          Kb * (S.L : ℝ) ^ 2 * Real.exp S.L * ((Λm + 2 * Γ) * E)
        ≤ (2 + 2 * S.L) * (A1 * (S.L : ℝ) ^ 2 * Real.exp (8 * S.L * δ) *
            (16 * (S.L : ℝ) ^ 3 * Csc S N * ((Λm + Γ) * E7)) +
          Kb' * S.L * Real.exp S.L * Real.exp (8 * S.L * δ) * (2 * ((Λm + Γ) * E7))) +
          A2 * (16 * (S.L : ℝ) ^ 3 * Csc S N * ((Λm + Γ) * E7)) +
          Kb * (S.L : ℝ) ^ 2 * Real.exp S.L * (2 * ((Λm + Γ) * E7)) := by gcongr
      _ = K2h S N δ α₁ β * E7 * (Λm + Γ) := by
          simp only [K2h, A1, A2, Kb, Kb']; ring
  calc Real.sqrt N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
        (Real.sqrt N * ((2 + 2 * S.L) * (A1 * (S.L : ℝ) ^ 2 * Real.exp (8 * S.L * δ) * Mt +
          Kb' * S.L * Real.exp S.L * Real.exp (8 * S.L * δ) * ((Λm + 2 * Γ) * E)) + A2 * Mt +
          Kb * (S.L : ℝ) ^ 2 * Real.exp S.L * ((Λm + 2 * Γ) * E)))))
      ≤ Real.sqrt N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
        (Real.sqrt N * (K2h S N δ α₁ β * E7 * (Λm + Γ))))) := by gcongr
    _ = N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) * (K2h S N δ α₁ β * E7 * (Λm + Γ)))) := by
        linear_combination (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
          (K2h S N δ α₁ β * E7 * (Λm + Γ)))) * hNN

set_option maxHeartbeats 3200000 in
/-- **`thm:small-field`(v), `eq:propagator-second-holder` with the source-side `∇` in the place of `∇^*`, on the
torus**: `‖ζD_{𝐔,ν}G'Σ_μD_{𝐔,μ}λ_μ‖_β ≤ N_W·N(a_k/a_j)^β(Z_β + Z_∞)K₂e^{(7/8)δ(16L² + L)}e^{-(7/8)δd(y, y')}
(Λ_w + 2G_b)` (FINDINGS F504; `src_fw_decomp`, `Gp_holder_second_dir` for each piece). -/
theorem Gp_holder_second_fw_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' : Site NF} (hy' : y' ∈ detB S.toDomSeq) {lam : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ}
      {Γ Λm β : ℝ} (hΓ : 0 ≤ Γ) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β < 1)
      (hsupp : ∀ μ x', (S.L : ℝ) ^ jj y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Γ)
      (hmod : ∀ μ (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
        hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β)
      (ζ : Site NF → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
      (hζs : ∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
      (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β)
      (ν : Fin 4),
      Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
          Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
              (fun z => ∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ) z)) x) ≤
        NW S * (N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
          (K2h S N δ α₁ β * (Real.exp (7 / 8 * δ * (16 * (S.L : ℝ) ^ 2 + S.L)) *
            Real.exp (-(7 / 8 * δ * S.dF y y'))) * (Lw S α₁ Γ Λm + 2 * Γ))))) := by
  obtain ⟨c, hc, h⟩ := Gp_holder_second_dir h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ ΩD H hwide hRMb hRMs4 hsmallT hXc hαc y y' hy' lam Γ Λm β hΓ hΛm hβ0 hβ1 hsupp hbd
    hmod ζ Zβ Zi hZβ hZi hζs hζb hζm ν => ?_⟩
  subst hSL
  have hRM1 : 1 ≤ S.R * S.L ^ S.mM := by have := Nat.one_le_pow S.mM S.L S.Lpos; nlinarith [S.one_le_R]
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hRML : (S.L : ℝ) < RMS := by linarith
  have hδ := H.hδ0
  set a0c : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  set P : Site NF → Fin 4 → Site NF → Mat := fun w μ z => ((ζp w z : ℝ) : ℂ) • shf S X μ (lam μ) z with hP
  rw [src_fw_decomp S H.hRM8 a0c X hsupp, map_sum, Dfw_sum]
  simp only [Finset.sum_apply, Finset.smul_sum]
  refine (holderNorm_sum_le S _ _).trans ?_
  have hLw0 : 0 ≤ Lw S α₁ Γ Λm := by unfold Lw; have := H.hα0; positivity
  have hK0 := K2h_nonneg S (N := N) hδ.le H.hα0 hβ0 hβ1
  set T := N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
    (K2h S N δ α₁ β * (Real.exp (7 / 8 * δ * (16 * (S.L : ℝ) ^ 2 + S.L)) *
      Real.exp (-(7 / 8 * δ * S.dF y y'))) * (Lw S α₁ Γ Λm + 2 * Γ))))
  have hpiece : ∀ w ∈ Wset S y', Transports.holderNorm S.L S.k SmallPlaquettes.triv β
      (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dfw a0c (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
          (SequenceOperators.Ds1L a0c (cfgX X) (P w))) x) ≤ T := by
    intro w hw
    have hwB : w ∈ detB S.toDomSeq := (mem_filter.1 hw).1
    have hb := h S rfl hRM hn hGG ΩD H hwide hRMb hRMs4 hsmallT hXc hαc hwB (lam := P w) (Γ := 2 * Γ)
      (Λm := Lw S α₁ Γ Λm) (by positivity) hLw0 hβ0 hβ1
      (fun μ x' hx' => pc_supp S H.hRM8 _ x' hx')
      (fun μ x' => (pc_bound H.hRM8 (fun μ x Z => H.hs_Ad_fw μ x Z) μ hwB x').trans
        (by linarith [hbd μ (x' + unit _ μ)]))
      (fun μ a b hab => pc_mod H.hRM8 hRM1 hRML H.hX H.hα0 (fun μ x => H.normX_le μ x)
        (fun μ x Z => H.hs_Ad_fw μ x Z) μ hw hΓ hΛm hβ0 hβ1.le (hbd μ) (hmod μ) a b hab) ζ hZβ hZi hζs hζb hζm ν
    refine hb.trans ?_
    have hd := Wset_dist S H.hRM8 hRM1 hw
    have t := S.dF_triangle y w y'
    have hE : Real.exp (-(7 / 8 * δ * S.dF y w)) ≤
        Real.exp (7 / 8 * δ * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * δ * S.dF y y')) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    have : 0 ≤ Lw S α₁ Γ Λm + 2 * Γ := by positivity
    simp only [T]
    gcongr
  have hT0 : 0 ≤ T := by simp only [T]; positivity
  refine (Finset.sum_le_sum hpiece).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_Wset S H.hRM8 hRM1 y') hT0


set_option maxHeartbeats 3200000 in
/-- **`thm:small-field`(v), `eq:propagator-second-holder` with `∇^*` on the left and `∇` on the source, on the
torus** (`(2 + 8α₁L²)` times the bound of `Gp_holder_second_fw_dir`; `Gp_holder_second_bw_dir` for each piece): `‖ζD_{𝐔,ν}G'Σ_μD_{𝐔,μ}λ_μ‖_β ≤ N_W·N(a_k/a_j)^β(Z_β + Z_∞)K₂e^{(7/8)δ(16L² + L)}e^{-(7/8)δd(y, y')}
(Λ_w + 2G_b)` (FINDINGS F504; `src_fw_decomp`, `Gp_holder_second_dir` for each piece). -/
theorem Gp_holder_second_bwfw_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' : Site NF} (hy' : y' ∈ detB S.toDomSeq) {lam : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ}
      {Γ Λm β : ℝ} (hΓ : 0 ≤ Γ) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β < 1)
      (hsupp : ∀ μ x', (S.L : ℝ) ^ jj y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Γ)
      (hmod : ∀ μ (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
        hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β)
      (ζ : Site NF → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
      (hζs : ∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
      (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β)
      (ν : Fin 4),
      Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
          Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
              (fun z => ∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ) z)) x) ≤
        NW S * ((2 + 8 * α₁ * (S.L : ℝ) ^ 2) * (N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
          (K2h S N δ α₁ β * (Real.exp (7 / 8 * δ * (16 * (S.L : ℝ) ^ 2 + S.L)) *
            Real.exp (-(7 / 8 * δ * S.dF y y'))) * (Lw S α₁ Γ Λm + 2 * Γ)))))) := by
  obtain ⟨c, hc, h⟩ := Gp_holder_second_bw_dir h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ ΩD H hwide hRMb hRMs4 hsmallT hXc hαc y y' hy' lam Γ Λm β hΓ hΛm hβ0 hβ1 hsupp hbd
    hmod ζ Zβ Zi hZβ hZi hζs hζb hζm ν => ?_⟩
  subst hSL
  have hRM1 : 1 ≤ S.R * S.L ^ S.mM := by have := Nat.one_le_pow S.mM S.L S.Lpos; nlinarith [S.one_le_R]
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hRML : (S.L : ℝ) < RMS := by linarith
  have hδ := H.hδ0
  set a0c : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  set P : Site NF → Fin 4 → Site NF → Mat := fun w μ z => ((ζp w z : ℝ) : ℂ) • shf S X μ (lam μ) z with hP
  rw [src_fw_decomp S H.hRM8 a0c X hsupp, map_sum, Dbw_sum]
  simp only [Finset.sum_apply, Finset.smul_sum]
  refine (holderNorm_sum_le S _ _).trans ?_
  have hLw0 : 0 ≤ Lw S α₁ Γ Λm := by unfold Lw; have := H.hα0; positivity
  have hK0 := K2h_nonneg S (N := N) hδ.le H.hα0 hβ0 hβ1
  have hα := H.hα0
  set T := (2 + 8 * α₁ * (S.L : ℝ) ^ 2) * (N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
    (K2h S N δ α₁ β * (Real.exp (7 / 8 * δ * (16 * (S.L : ℝ) ^ 2 + S.L)) *
      Real.exp (-(7 / 8 * δ * S.dF y y'))) * (Lw S α₁ Γ Λm + 2 * Γ)))))
  have hpiece : ∀ w ∈ Wset S y', Transports.holderNorm S.L S.k SmallPlaquettes.triv β
      (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dbw a0c (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
          (SequenceOperators.Ds1L a0c (cfgX X) (P w))) x) ≤ T := by
    intro w hw
    have hwB : w ∈ detB S.toDomSeq := (mem_filter.1 hw).1
    have hb := h S rfl hRM hn hGG ΩD H hwide hRMb hRMs4 hsmallT hXc hαc hwB (lam := P w) (Γ := 2 * Γ)
      (Λm := Lw S α₁ Γ Λm) (by positivity) hLw0 hβ0 hβ1
      (fun μ x' hx' => pc_supp S H.hRM8 _ x' hx')
      (fun μ x' => (pc_bound H.hRM8 (fun μ x Z => H.hs_Ad_fw μ x Z) μ hwB x').trans
        (by linarith [hbd μ (x' + unit _ μ)]))
      (fun μ a b hab => pc_mod H.hRM8 hRM1 hRML H.hX H.hα0 (fun μ x => H.normX_le μ x)
        (fun μ x Z => H.hs_Ad_fw μ x Z) μ hw hΓ hΛm hβ0 hβ1.le (hbd μ) (hmod μ) a b hab) ζ hZβ hZi hζs hζb hζm ν
    refine hb.trans ?_
    have hd := Wset_dist S H.hRM8 hRM1 hw
    have t := S.dF_triangle y w y'
    have hE : Real.exp (-(7 / 8 * δ * S.dF y w)) ≤
        Real.exp (7 / 8 * δ * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * δ * S.dF y y')) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    have : 0 ≤ Lw S α₁ Γ Λm + 2 * Γ := by positivity
    simp only [T]
    gcongr
  have hT0 : 0 ≤ T := by simp only [T]; positivity
  refine (Finset.sum_le_sum hpiece).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_Wset S H.hRM8 hRM1 y') hT0

set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(vi), the interchanged first group `‖h∇^*G'λ‖₂`, `‖h∇^*G'∇^*λ'‖₂`, on the torus**, the
differences at the spacing `a₀`. -/
theorem Gp_l2_bw_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
      {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
      (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh)
      {lam : Site NF → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ x, x ∉ Blk S.toDomSeq (jj y') y' → lam x = 0)
      {lam' : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ}
      (hls' : ∀ μ x, x ∉ Blk S.toDomSeq (jj y') y' → lam' μ x = 0),
      √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
          (SequenceOperators.Gp S hG (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD lam) x)) ≤
        SequenceAverages.a0 S * (12 * S.L * (Real.exp (2 * δ) * Real.exp (-(δ * S.dF y y')) * Hh) *
          (Csc S N * Real.exp (2 * δ) * ((S.L : ℝ) ^ jj y' * √(∑ x, hs2 (lam x))))) ∧
      √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
          (SequenceOperators.Gp S hG (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
              (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam')) x)) ≤
        12 * S.L * (Real.exp (2 * δ) * Real.exp (-(δ * S.dF y y')) * Hh) *
          (Csc S N * Real.exp (2 * δ) * √(∑ x, ∑ μ : Fin 4, hs2 (lam' μ x))) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ ΩD H hwide hRMb hRMs4 hsmallT hXc hαc y y' hy hy' h Hh hHh hhs hhb lam hls lam'
    hls' => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  have ha0 := SequenceAverages.a0_pos S
  obtain ⟨hGp, -, -, -⟩ := hB S rfl hRM hn hGG ΩD H hwide hRMb hRMs4 hsmallT hXc hαc ha
  have hUc := cfgX_mem_Gc S hXc
  have hsuppΔ : ∀ x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → x ∉ Blk S.toDomSeq (jj y') y' :=
    fun x hx hm => absurd (dinf_lt_of_blk S hm) (not_lt.2 hx)
  have Hb1 := H.sfbHyp hy' (f := lam) (g := 0) (F := √(∑ x, hs2 (lam x))) (G := 0) (Real.sqrt_nonneg _) le_rfl
    (fun x hx => hls x (hsuppΔ x hx)) (fun μ x _ => rfl)
    (fun x => by
      rw [hs]; exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun x => hs2 (lam x)) (fun _ _ => hs2_nonneg _)
        (Finset.mem_univ x)))
    (fun μ x => by simp [hs, hs2, ntr])
  have Hb2 := H.sfbHyp hy' (f := 0) (g := lam') (F := 0) (G := √(∑ x, ∑ μ : Fin 4, hs2 (lam' μ x))) le_rfl
    (Real.sqrt_nonneg _) (fun x _ => rfl) (fun μ x hx => hls' μ x (hsuppΔ x hx))
    (fun x => by simp [hs, hs2, ntr])
    (fun μ x => by
      rw [hs]; refine Real.sqrt_le_sqrt ?_
      calc hs2 (lam' μ x) ≤ ∑ μ' : Fin 4, hs2 (lam' μ' x) :=
            Finset.single_le_sum (f := fun μ' => hs2 (lam' μ' x)) (fun _ _ => hs2_nonneg _) (Finset.mem_univ μ)
        _ ≤ ∑ x', ∑ μ' : Fin 4, hs2 (lam' μ' x') :=
            Finset.single_le_sum (f := fun x' => ∑ μ' : Fin 4, hs2 (lam' μ' x'))
              (fun _ _ => Finset.sum_nonneg fun _ _ => hs2_nonneg _) (Finset.mem_univ x))
  have b1 := Hb1.l2_grad_bw hy hHh hhs hhb
  have m1 := Hb1.wnorm_blk (fun k x hx => hls x hx) (fun k μ x _ => rfl)
  have b2 := Hb2.l2_grad_bw hy hHh hhs hhb
  have m2 := Hb2.wnorm_blk (fun k x _ => rfl) (fun k μ x hx => hls' μ x hx)
  simp only [nsq_one, Pi.zero_apply, map_zero, add_zero, zero_add] at b1 b2 m1 m2
  have hz2 : (hs2 (0 : Mat)) = 0 := by simp [hs2, ntr]
  simp only [hz2, Finset.sum_const_zero, Real.sqrt_zero, mul_zero, add_zero, zero_add] at m1 m2
  set u1 := Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) ΩD lam
  set u2 := Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) ΩD (SequenceOperators.Ds1L a1 (cfgX X) lam')
  have hproj2 : ∀ Z : Mat, hs2 (piProj hG Z) ≤ hs2 Z := fun Z => by
    rw [← hs_sq, ← hs_sq]; exact pow_le_pow_left₀ (hs_nonneg _) (hs_proj_le hG Z) 2
  have hsmul2 : ∀ (a : ℂ) (Z : Mat), hs2 (a • Z) = ‖a‖ ^ 2 * hs2 Z := RegularAverages.hs2_smul
  have hn1 : ‖((SequenceAverages.a0 S : ℝ) : ℂ)‖ = SequenceAverages.a0 S := by
    rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]
  have e2 : ∀ ν x, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
      (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
        lam) x = ((SequenceAverages.a0 S : ℝ) : ℂ) • piProj hG (Dbw 1 (cfgX X) ν u1 x) := fun ν x => by
    have e : SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
        ΩD lam = (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • SequenceOperators.piF0 hG Set.univ u1 := by
      rw [hGp]; rfl
    rw [e, Dbw_scale, ← Dbw_comm_pi S hG (cfgX X) hUc ν u1 x]
    simp only [Dbw, Pi.smul_apply, Ad_smul, inv_one, one_smul, ← smul_sub, smul_smul]
    congr 1; field_simp
  have e4 : ∀ ν x, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
      (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
        (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam')) x =
      piProj hG (Dbw 1 (cfgX X) ν u2 x) := fun ν x => by
    have e : SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
        ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam') =
        ((SequenceAverages.a0 S : ℝ) : ℂ) • SequenceOperators.piF0 hG Set.univ u2 := by
      rw [hGp, Ds1L_scale]
      simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smul, smul_smul]
      congr 1; field_simp
    rw [e, Dbw_scale, ← Dbw_comm_pi S hG (cfgX X) hUc ν u2 x]
    simp only [Dbw, Pi.smul_apply, Ad_smul, inv_one, one_smul, ← smul_sub, smul_smul]
    rw [one_mul, inv_mul_cancel₀ ha, one_smul]
  have hK1 : 0 ≤ 12 * S.L * (Real.exp (2 * δ) * Real.exp (-(δ * S.dF y y')) * Hh) := by
    have : (0 : ℝ) ≤ S.L := by positivity
    positivity
  refine ⟨?_, ?_⟩
  · refine (sqrt_sum_le_of_pointwise _ (c := SequenceAverages.a0 S)
      (b := fun x => h x ^ 2 * ∑ ν : Fin 4, hs2 (Dbw 1 (cfgX X) ν u1 x)) ha0.le (fun x _ => ?_)
      (fun x _ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => hs2_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (b1.trans (mul_le_mul_of_nonneg_left m1 hK1)) ha0.le)
    simp only [e2, hsmul2, hn1]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun ν _ => ?_
    have := hproj2 (Dbw 1 (cfgX X) ν u1 x)
    calc h x ^ 2 * (SequenceAverages.a0 S ^ 2 * hs2 (piProj hG (Dbw 1 (cfgX X) ν u1 x)))
        ≤ h x ^ 2 * (SequenceAverages.a0 S ^ 2 * hs2 (Dbw 1 (cfgX X) ν u1 x)) := by gcongr
      _ = SequenceAverages.a0 S ^ 2 * (h x ^ 2 * hs2 (Dbw 1 (cfgX X) ν u1 x)) := by ring
  · refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)) (b2.trans (mul_le_mul_of_nonneg_left m2 hK1))
    simp only [e4]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ν _ => hproj2 _) (sq_nonneg _)

set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(vi), the interchanged form `‖hG'∇^*∇λ‖₂`, on the torus**: for `λ = (λ_{κν})` supported in
`Δ(y')` and `h` supported in `Δ(y)`, the differences at the spacing `a₀`. -/
theorem Gp_l2_dual_bwfw_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
      {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
      (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh)
      {lam : Fin 4 → Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ}
      (hls : ∀ κ ν x, x ∉ Blk S.toDomSeq (jj y') y' → lam κ ν x = 0),
      √(∑ x, h x ^ 2 * hs2 (SequenceOperators.Gp S hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
            (∑ κ : Fin 4, ∑ ν : Fin 4, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
              (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (lam κ ν))) x)) ≤
        Hh * (K2Lb S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * S.dF y y')) *
          √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (lam κ ν x))) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ ΩD H hwide hRMb hRMs4 hsmallT hXc hαc y y' hy hy' h Hh hHh hhs hhb lam hls => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  obtain ⟨hGp, -, -, -⟩ := hB S rfl hRM hn hGG ΩD H hwide hRMb hRMs4 hsmallT hXc hαc ha
  have b := H.l2_dual_bwfw hy hy' hHh hhs hhb hls
  have hπx : ∀ (g : Site NF → Mat) x, SequenceOperators.piF0 hG Set.univ g x = piProj hG (g x) := fun g x => by
    simp [SequenceOperators.piF0]
  have hproj2 : ∀ Z : Mat, hs2 (piProj hG Z) ≤ hs2 Z := fun Z => by
    rw [← hs_sq, ← hs_sq]; exact pow_le_pow_left₀ (hs_nonneg _) (hs_proj_le hG Z) 2
  set F1 : Site NF → Mat := ∑ κ : Fin 4, ∑ ν : Fin 4, Dbw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (lam κ ν))
  have eF : (∑ κ : Fin 4, ∑ ν : Fin 4, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
      (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (lam κ ν))) =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ • F1 := by
    simp only [F1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun ν _ => ?_
    simp only [Dbw_scale (((SequenceAverages.a0 S : ℝ) : ℂ)), Dfw_scale (((SequenceAverages.a0 S : ℝ) : ℂ)),
      Dbw_one_smul, Dfw_one_smul, smul_smul]
    congr 1; field_simp
  have e : ∀ x, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
      ΩD (∑ κ : Fin 4, ∑ ν : Fin 4, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
        (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (lam κ ν))) x =
      piProj hG (Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) ΩD F1 x) := fun x => by
    rw [eF, hGp]
    simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smul, Pi.smul_apply, smul_smul]
    rw [hπx]
    have h1 : ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ * (((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 = 1 := by
      field_simp
    rw [h1, one_smul]
  refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)) b
  rw [e]
  exact mul_le_mul_of_nonneg_left (hproj2 _) (sq_nonneg _)


set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(vi), the interchanged form `‖hG'∇∇^*λ‖₂`, on the torus**: for `λ = (λ_{κν})` supported in
`Δ(y')` and `h` supported in `Δ(y)`, the differences at the spacing `a₀`. -/
theorem Gp_l2_dual_fwbw_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
      {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
      (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh)
      {lam : Fin 4 → Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ}
      (hls : ∀ κ ν x, x ∉ Blk S.toDomSeq (jj y') y' → lam κ ν x = 0),
      √(∑ x, h x ^ 2 * hs2 (SequenceOperators.Gp S hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
            (∑ κ : Fin 4, ∑ ν : Fin 4, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
              (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (lam κ ν))) x)) ≤
        Hh * (K2Lb S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * S.dF y y')) *
          √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (lam κ ν x))) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ ΩD H hwide hRMb hRMs4 hsmallT hXc hαc y y' hy hy' h Hh hHh hhs hhb lam hls => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  obtain ⟨hGp, -, -, -⟩ := hB S rfl hRM hn hGG ΩD H hwide hRMb hRMs4 hsmallT hXc hαc ha
  have b := H.l2_dual_fwbw hy hy' hHh hhs hhb hls
  have hπx : ∀ (g : Site NF → Mat) x, SequenceOperators.piF0 hG Set.univ g x = piProj hG (g x) := fun g x => by
    simp [SequenceOperators.piF0]
  have hproj2 : ∀ Z : Mat, hs2 (piProj hG Z) ≤ hs2 Z := fun Z => by
    rw [← hs_sq, ← hs_sq]; exact pow_le_pow_left₀ (hs_nonneg _) (hs_proj_le hG Z) 2
  set F1 : Site NF → Mat := ∑ κ : Fin 4, ∑ ν : Fin 4, Dfw 1 (cfgX X) κ (Dbw 1 (cfgX X) ν (lam κ ν))
  have eF : (∑ κ : Fin 4, ∑ ν : Fin 4, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
      (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (lam κ ν))) =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ • F1 := by
    simp only [F1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun ν _ => ?_
    simp only [Dbw_scale (((SequenceAverages.a0 S : ℝ) : ℂ)), Dfw_scale (((SequenceAverages.a0 S : ℝ) : ℂ)),
      Dbw_one_smul, Dfw_one_smul, smul_smul]
    congr 1; field_simp
  have e : ∀ x, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
      ΩD (∑ κ : Fin 4, ∑ ν : Fin 4, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
        (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (lam κ ν))) x =
      piProj hG (Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) ΩD F1 x) := fun x => by
    rw [eF, hGp]
    simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smul, Pi.smul_apply, smul_smul]
    rw [hπx]
    have h1 : ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ * (((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 = 1 := by
      field_simp
    rw [h1, one_smul]
  refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)) b
  rw [e]
  exact mul_le_mul_of_nonneg_left (hproj2 _) (sq_nonneg _)


set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(vi), the interchanged form `‖hG'∇∇λ‖₂`, on the torus**: for `λ = (λ_{κν})` supported in
`Δ(y')` and `h` supported in `Δ(y)`, the differences at the spacing `a₀`. -/
theorem Gp_l2_dual_fwfw_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
      {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
      (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh)
      {lam : Fin 4 → Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ}
      (hls : ∀ κ ν x, x ∉ Blk S.toDomSeq (jj y') y' → lam κ ν x = 0),
      √(∑ x, h x ^ 2 * hs2 (SequenceOperators.Gp S hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
            (∑ κ : Fin 4, ∑ ν : Fin 4, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
              (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (lam κ ν))) x)) ≤
        Hh * (K2Lb S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * S.dF y y')) *
          √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (lam κ ν x))) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ ΩD H hwide hRMb hRMs4 hsmallT hXc hαc y y' hy hy' h Hh hHh hhs hhb lam hls => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  obtain ⟨hGp, -, -, -⟩ := hB S rfl hRM hn hGG ΩD H hwide hRMb hRMs4 hsmallT hXc hαc ha
  have b := H.l2_dual_fwfw hy hy' hHh hhs hhb hls
  have hπx : ∀ (g : Site NF → Mat) x, SequenceOperators.piF0 hG Set.univ g x = piProj hG (g x) := fun g x => by
    simp [SequenceOperators.piF0]
  have hproj2 : ∀ Z : Mat, hs2 (piProj hG Z) ≤ hs2 Z := fun Z => by
    rw [← hs_sq, ← hs_sq]; exact pow_le_pow_left₀ (hs_nonneg _) (hs_proj_le hG Z) 2
  set F1 : Site NF → Mat := ∑ κ : Fin 4, ∑ ν : Fin 4, Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (lam κ ν))
  have eF : (∑ κ : Fin 4, ∑ ν : Fin 4, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
      (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (lam κ ν))) =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ • F1 := by
    simp only [F1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun ν _ => ?_
    simp only [Dbw_scale (((SequenceAverages.a0 S : ℝ) : ℂ)), Dfw_scale (((SequenceAverages.a0 S : ℝ) : ℂ)),
      Dbw_one_smul, Dfw_one_smul, smul_smul]
    congr 1; field_simp
  have e : ∀ x, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
      ΩD (∑ κ : Fin 4, ∑ ν : Fin 4, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
        (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (lam κ ν))) x =
      piProj hG (Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) ΩD F1 x) := fun x => by
    rw [eF, hGp]
    simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smul, Pi.smul_apply, smul_smul]
    rw [hπx]
    have h1 : ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ * (((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 = 1 := by
      field_simp
    rw [h1, one_smul]
  refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)) b
  rw [e]
  exact mul_le_mul_of_nonneg_left (hproj2 _) (sq_nonneg _)

set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(vi), the second group, `‖hG'∇^*∇^*λ‖₂`, on the torus**: for `λ = (λ_{κν})` supported in
`Δ(y')` and `h` supported in `Δ(y)`, `‖hG'Σ_{κ,ν}D^*_κD^*_νλ_{κν}‖₂ ≤ ‖h‖_∞K₂^{L²}e^{-(7/8)δd(y, y')}‖λ‖₂`, the
differences at the spacing `a₀`. -/
theorem Gp_l2_dual_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
      {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
      (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh)
      {lam : Fin 4 → Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ}
      (hls : ∀ κ ν x, x ∉ Blk S.toDomSeq (jj y') y' → lam κ ν x = 0),
      √(∑ x, h x ^ 2 * hs2 (SequenceOperators.Gp S hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
            (∑ κ : Fin 4, ∑ ν : Fin 4, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
              (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (lam κ ν))) x)) ≤
        Hh * (K2L S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * S.dF y y')) *
          √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (lam κ ν x))) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ ΩD H hwide hRMb hRMs4 hsmallT hXc hαc y y' hy hy' h Hh hHh hhs hhb lam hls => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  obtain ⟨hGp, -, -, -⟩ := hB S rfl hRM hn hGG ΩD H hwide hRMb hRMs4 hsmallT hXc hαc ha
  have b := H.l2_dual hy hy' hHh hhs hhb hls
  have hπx : ∀ (g : Site NF → Mat) x, SequenceOperators.piF0 hG Set.univ g x = piProj hG (g x) := fun g x => by
    simp [SequenceOperators.piF0]
  have hproj2 : ∀ Z : Mat, hs2 (piProj hG Z) ≤ hs2 Z := fun Z => by
    rw [← hs_sq, ← hs_sq]; exact pow_le_pow_left₀ (hs_nonneg _) (hs_proj_le hG Z) 2
  set F1 : Site NF → Mat := ∑ κ : Fin 4, ∑ ν : Fin 4, Dbw 1 (cfgX X) κ (Dbw 1 (cfgX X) ν (lam κ ν))
  have eF : (∑ κ : Fin 4, ∑ ν : Fin 4, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
      (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (lam κ ν))) =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ • F1 := by
    simp only [F1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun ν _ => ?_
    simp only [Dbw_scale (((SequenceAverages.a0 S : ℝ) : ℂ)), Dbw_one_smul, smul_smul]
    congr 1; field_simp
  have e : ∀ x, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
      ΩD (∑ κ : Fin 4, ∑ ν : Fin 4, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
        (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (lam κ ν))) x =
      piProj hG (Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) ΩD F1 x) := fun x => by
    rw [eF, hGp]
    simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smul, Pi.smul_apply, smul_smul]
    rw [hπx]
    have h1 : ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ * (((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 = 1 := by
      field_simp
    rw [h1, one_smul]
  refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)) b
  rw [e]
  exact mul_le_mul_of_nonneg_left (hproj2 _) (sq_nonneg _)

set_option maxHeartbeats 3200000 in
/-- **`thm:small-field`(vi), the interchanged form `‖h∇^*G'∇λ‖₂` on the torus**: for `λ = (λ_μ)` supported in
`Δ(y')`, `∇λ = Σ_μD_{𝐔,μ}λ_μ` and `∇^*u = (D^*_{𝐔,ν}u)_ν` at the spacing `a₀`, and `h` supported in `Δ(y)`. -/
theorem Gp_l2_fw_bw_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
      {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
      (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh)
      {lam : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ μ x, x ∉ Blk S.toDomSeq (jj y') y' → lam μ x = 0),
      √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
          (SequenceOperators.Gp S hG (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
              (∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ))) x)) ≤
        8 * (12 * S.L * (Real.exp (2 * δ) * (Real.exp (δ * (S.L + 2)) * Real.exp (-(δ * S.dF y y'))) * Hh) *
          (4 * Csc S N * √(∑ x, ∑ μ : Fin 4, hs2 (lam μ x)))) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ ΩD H hwide hRMb hRMs4 hsmallT hXc hαc y y' hy hy' h Hh hHh hhs hhb lam hls => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  obtain ⟨hGp, -, -, -⟩ := hB S rfl hRM hn hGG ΩD H hwide hRMb hRMs4 hsmallT hXc hαc ha
  have hUc := cfgX_mem_Gc S hXc
  have b2 := H.l2_fw_bw hy hy' hls hHh hhs hhb
  set F := ∑ μ, Dfw 1 (cfgX X) μ (lam μ)
  set u := Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) ΩD F
  have hproj2 : ∀ Z : Mat, hs2 (piProj hG Z) ≤ hs2 Z := fun Z => by
    rw [← hs_sq, ← hs_sq]; exact pow_le_pow_left₀ (hs_nonneg _) (hs_proj_le hG Z) 2
  have eF : ∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ) = (((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • F := by
    simp only [F, Finset.smul_sum, Dfw_scale (((SequenceAverages.a0 S : ℝ) : ℂ))]
  have eG : SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
      (∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ)) =
      ((SequenceAverages.a0 S : ℝ) : ℂ) • SequenceOperators.piF0 hG Set.univ u := by
    rw [eF, hGp]
    simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smul, smul_smul]
    congr 1; field_simp
  have e2 : ∀ ν x, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
      (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
        (∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ))) x =
      piProj hG (Dbw 1 (cfgX X) ν u x) := fun ν x => by
    rw [eG, Dbw_scale, ← Dbw_comm_pi S hG (cfgX X) hUc ν u x]
    simp only [Dbw, Pi.smul_apply, Ad_smul, inv_one, one_smul, ← smul_sub, smul_smul]
    rw [one_mul, inv_mul_cancel₀ ha, one_smul]
  refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)) b2
  simp only [e2]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ν _ => hproj2 _) (sq_nonneg _)

set_option maxHeartbeats 3200000 in
/-- **`thm:small-field`(vi), the interchanged source `‖hG'∇λ‖₂`, `‖h∇G'∇λ‖₂`, on the torus**: for `λ = (λ_μ)`
supported in `Δ(y')`, `∇λ = Σ_μD_{𝐔,μ}λ_μ` at the spacing `a₀`, and `h` supported in `Δ(y)`. -/
theorem Gp_l2_fw_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
      {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
      (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh)
      {lam : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ μ x, x ∉ Blk S.toDomSeq (jj y') y' → lam μ x = 0),
      √(∑ x, h x ^ 2 * hs2 (SequenceOperators.Gp S hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
            (∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ)) x)) ≤
        SequenceAverages.a0 S * (8 * ((S.L : ℝ) ^ jj y * Real.exp (2 * δ) *
          (Real.exp (δ * (S.L + 2)) * Real.exp (-(δ * S.dF y y'))) * Hh *
            (4 * Csc S N * √(∑ x, ∑ μ : Fin 4, hs2 (lam μ x))))) ∧
      √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
          (SequenceOperators.Gp S hG (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
              (∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ))) x)) ≤
        8 * (3 * S.L * (Real.exp (2 * δ) * (Real.exp (δ * (S.L + 2)) * Real.exp (-(δ * S.dF y y'))) * Hh) *
          (4 * Csc S N * √(∑ x, ∑ μ : Fin 4, hs2 (lam μ x)))) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ ΩD H hwide hRMb hRMs4 hsmallT hXc hαc y y' hy hy' h Hh hHh hhs hhb lam hls => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  have ha0 := SequenceAverages.a0_pos S
  obtain ⟨hGp, -, -, -⟩ := hB S rfl hRM hn hGG ΩD H hwide hRMb hRMs4 hsmallT hXc hαc ha
  have hUc := cfgX_mem_Gc S hXc
  obtain ⟨b1, b2⟩ := H.l2_fw hy hy' hls hHh hhs hhb
  set F := ∑ μ, Dfw 1 (cfgX X) μ (lam μ)
  set u := Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) ΩD F
  have hπx : ∀ (g : Site NF → Mat) x, SequenceOperators.piF0 hG Set.univ g x = piProj hG (g x) := fun g x => by
    simp [SequenceOperators.piF0]
  have hproj2 : ∀ Z : Mat, hs2 (piProj hG Z) ≤ hs2 Z := fun Z => by
    rw [← hs_sq, ← hs_sq]; exact pow_le_pow_left₀ (hs_nonneg _) (hs_proj_le hG Z) 2
  have hsmul2 : ∀ (a : ℂ) (Z : Mat), hs2 (a • Z) = ‖a‖ ^ 2 * hs2 Z := RegularAverages.hs2_smul
  have hn1 : ‖((SequenceAverages.a0 S : ℝ) : ℂ)‖ = SequenceAverages.a0 S := by
    rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]
  have eF : ∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ) = (((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • F := by
    simp only [F, Finset.smul_sum, Dfw_scale (((SequenceAverages.a0 S : ℝ) : ℂ))]
  have eG : SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
      (∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ)) =
      ((SequenceAverages.a0 S : ℝ) : ℂ) • SequenceOperators.piF0 hG Set.univ u := by
    rw [eF, hGp]
    simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smul, smul_smul]
    congr 1; field_simp
  have e1 : ∀ x, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
      ΩD (∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ)) x =
      ((SequenceAverages.a0 S : ℝ) : ℂ) • piProj hG (u x) := fun x => by
    rw [eG, Pi.smul_apply, hπx]
  have e2 : ∀ ν x, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
      (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
        (∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ))) x =
      piProj hG (Dfw 1 (cfgX X) ν u x) := fun ν x => by
    rw [eG, Dfw_scale, ← Dfw_comm_pi S hG (cfgX X) hUc ν u x]
    simp only [Dfw, Pi.smul_apply, Ad_smul, inv_one, one_smul, ← smul_sub, smul_smul]
    rw [one_mul, inv_mul_cancel₀ ha, one_smul]
  refine ⟨?_, ?_⟩
  · refine (sqrt_sum_le_of_pointwise _ (c := SequenceAverages.a0 S) (b := fun x => h x ^ 2 * hs2 (u x)) ha0.le
      (fun x _ => ?_) (fun x _ => mul_nonneg (sq_nonneg _) (hs2_nonneg _))).trans
      (mul_le_mul_of_nonneg_left b1 ha0.le)
    beta_reduce
    rw [e1, hsmul2, hn1]
    have := hproj2 (u x)
    calc h x ^ 2 * (SequenceAverages.a0 S ^ 2 * hs2 (piProj hG (u x)))
        ≤ h x ^ 2 * (SequenceAverages.a0 S ^ 2 * hs2 (u x)) := by gcongr
      _ = SequenceAverages.a0 S ^ 2 * (h x ^ 2 * hs2 (u x)) := by ring
  · refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)) b2
    simp only [e2]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ν _ => hproj2 _) (sq_nonneg _)

set_option maxHeartbeats 3200000 in
/-- **`thm:small-field`(vi), the second group with `∇^*` on the left, for `G'` on the torus**: for `λ` supported in
`Δ(y')` and `h` supported in `Δ(y)`, `‖h∇^*∇G'λ‖₂`, `‖h∇∇^*G'λ‖₂`, `‖h∇^*∇^*G'λ‖₂ ≤
‖h‖_∞K₂^{L²,b}e^{-(7/8)δd(y, y')}‖λ‖₂`, the differences at the spacing `a₀`. -/
theorem Gp_l2_second_bw_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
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
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD lam)) x)) ≤
        Hh * (K2Lb S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * S.dF y y')) *
          √(∑ x, hs2 (lam x)))) ∧
      (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
          (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD lam)) x)) ≤
        Hh * (K2Lb S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * S.dF y y')) *
          √(∑ x, hs2 (lam x)))) ∧
      (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
          (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD lam)) x)) ≤
        Hh * (K2Lb S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * S.dF y y')) *
          √(∑ x, hs2 (lam x)))) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ ΩD H hwide hRMb hRMs4 hsmallT hXc hαc y y' hy hy' h Hh hHh hhs hhb lam hls => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  obtain ⟨hGp, -, -, -⟩ := hB S rfl hRM hn hGG ΩD H hwide hRMb hRMs4 hsmallT hXc hαc ha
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
  set u1 := Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) ΩD lam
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
      ΩD lam = (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • SequenceOperators.piF0 hG Set.univ u1 := by
    rw [hGp]; rfl
  have h1 : (((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ * ((((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ *
      ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) = 1 := by field_simp
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)) b1
    have e5 : ∀ κ ν, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
        (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD lam)) x =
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
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD lam)) x =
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
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD lam)) x =
        piProj hG (Dbw 1 (cfgX X) κ (Dbw 1 (cfgX X) ν u1) x) := fun κ ν => by
      rw [e]
      simp only [Dbw_scale (((SequenceAverages.a0 S : ℝ) : ℂ)), Dbw_one_smul, hDpb, Pi.smul_apply, smul_smul]
      rw [hπx, h1, one_smul]
    simp only [e5]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun ν _ => hproj2 _) (sq_nonneg _)

set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(vi), the second group, `‖h∇∇G'λ‖₂`, on the torus**: for `λ` supported in `Δ(y')` and `h`
supported in `Δ(y)` with `|h| ≤ ‖h‖_∞`, `‖h∇∇G'λ‖₂ ≤ ‖h‖_∞K₂^{L²}e^{-(7/8)δd(y, y')}‖λ‖₂`, the differences at the
spacing `a₀` (`C_* = 4NL⁴ + 72L`, `C_𝒩 = 4NL⁴`). -/
theorem Gp_l2_second_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
      {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
      (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh)
      {lam : Site NF → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ x, x ∉ Blk S.toDomSeq (jj y') y' → lam x = 0),
      √(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
          (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD lam)) x)) ≤
        Hh * (K2L S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * S.dF y y')) *
          √(∑ x, hs2 (lam x))) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ ΩD H hwide hRMb hRMs4 hsmallT hXc hαc y y' hy hy' h Hh hHh hhs hhb lam hls => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  obtain ⟨hGp, -, -, -⟩ := hB S rfl hRM hn hGG ΩD H hwide hRMb hRMs4 hsmallT hXc hαc ha
  have hUc := cfgX_mem_Gc S hXc
  have hsuppΔ : ∀ x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → x ∉ Blk S.toDomSeq (jj y') y' :=
    fun x hx hm => absurd (dinf_lt_of_blk S hm) (not_lt.2 hx)
  have Hb1 := H.sfbHyp hy' (f := lam) (g := 0) (F := √(∑ x, hs2 (lam x))) (G := 0) (Real.sqrt_nonneg _) le_rfl
    (fun x hx => hls x (hsuppΔ x hx)) (fun μ x _ => rfl)
    (fun x => by
      rw [hs]; exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun x => hs2 (lam x)) (fun _ _ => hs2_nonneg _)
        (Finset.mem_univ x)))
    (fun μ x => by simp [hs, hs2, ntr])
  have b := Hb1.l2_second_f (fun k μ x => rfl) hy (fun k x hx => hls x hx) hHh hhs hhb
  simp only [nsq_one, map_zero, add_zero] at b
  set u1 := Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) ΩD lam
  have hπx : ∀ (g : Site NF → Mat) x, SequenceOperators.piF0 hG Set.univ g x = piProj hG (g x) := fun g x => by
    simp [SequenceOperators.piF0]
  have hproj2 : ∀ Z : Mat, hs2 (piProj hG Z) ≤ hs2 Z := fun Z => by
    rw [← hs_sq, ← hs_sq]; exact pow_le_pow_left₀ (hs_nonneg _) (hs_proj_le hG Z) 2
  have hDp : ∀ (w : Site NF → Mat) (μ : Fin 4), Dfw 1 (cfgX X) μ (SequenceOperators.piF0 hG Set.univ w) =
      SequenceOperators.piF0 hG Set.univ (Dfw 1 (cfgX X) μ w) := fun w μ => by
    funext z; rw [Dfw_comm_pi S hG (cfgX X) hUc μ w z, hπx]
  have e : SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
      ΩD lam = (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • SequenceOperators.piF0 hG Set.univ u1 := by
    rw [hGp]; rfl
  have e5 : ∀ κ ν x, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
      (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD lam)) x =
      piProj hG (Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν u1) x) := by
    intro κ ν x
    rw [e]
    simp only [Dfw_scale (((SequenceAverages.a0 S : ℝ) : ℂ)), Dfw_one_smul, hDp, Pi.smul_apply, smul_smul]
    rw [hπx]
    have h1 : (((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ * ((((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ *
        ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) = 1 := by field_simp
    rw [h1, one_smul]
  refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)) b
  simp only [e5]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun ν _ => hproj2 _) (sq_nonneg _)

/-- **`thm:small-field`(vi), first group, for `G'`, on the torus.** -/
theorem Gp_l2_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
      {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
      (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh)
      {lam : Site NF → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ x, x ∉ Blk S.toDomSeq (jj y') y' → lam x = 0)
      {lam' : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ}
      (hls' : ∀ μ x, x ∉ Blk S.toDomSeq (jj y') y' → lam' μ x = 0),
      √(∑ x, h x ^ 2 * hs2 (SequenceOperators.Gp S hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD lam x)) ≤
        SequenceAverages.a0 S ^ 2 * ((S.L : ℝ) ^ jj y * Real.exp (2 * δ) * Real.exp (-(δ * S.dF y y')) * Hh *
          (Csc S N * Real.exp (2 * δ) * ((S.L : ℝ) ^ jj y' * √(∑ x, hs2 (lam x))))) ∧
      √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
          (SequenceOperators.Gp S hG (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD lam) x)) ≤
        SequenceAverages.a0 S * (3 * S.L * (Real.exp (2 * δ) * Real.exp (-(δ * S.dF y y')) * Hh) *
          (Csc S N * Real.exp (2 * δ) * ((S.L : ℝ) ^ jj y' * √(∑ x, hs2 (lam x))))) ∧
      √(∑ x, h x ^ 2 * hs2 (SequenceOperators.Gp S hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
            (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam') x)) ≤
        SequenceAverages.a0 S * ((S.L : ℝ) ^ jj y * Real.exp (2 * δ) * Real.exp (-(δ * S.dF y y')) * Hh *
          (Csc S N * Real.exp (2 * δ) * √(∑ x, ∑ μ : Fin 4, hs2 (lam' μ x)))) ∧
      √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
          (SequenceOperators.Gp S hG (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
              (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam')) x)) ≤
        3 * S.L * (Real.exp (2 * δ) * Real.exp (-(δ * S.dF y y')) * Hh) *
          (Csc S N * Real.exp (2 * δ) * √(∑ x, ∑ μ : Fin 4, hs2 (lam' μ x))) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ ΩD H hwide hRMb hRMs4 hsmallT hXc hαc y y' hy hy' h Hh hHh hhs hhb lam hls lam'
    hls' => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  have ha0 := SequenceAverages.a0_pos S
  obtain ⟨hGp, -, -, -⟩ := hB S rfl hRM hn hGG ΩD H hwide hRMb hRMs4 hsmallT hXc hαc ha
  have hUc := cfgX_mem_Gc S hXc
  have hblk : ∀ x, x ∉ Blk S.toDomSeq (jj y') y' → ∀ t : ℝ, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → True :=
    fun _ _ _ _ => trivial
  -- the hypotheses of `prop:sf-bounds` for `G'λ` and for `G'D^*λ'`
  have hsuppΔ : ∀ x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → x ∉ Blk S.toDomSeq (jj y') y' :=
    fun x hx hm => absurd (dinf_lt_of_blk S hm) (not_lt.2 hx)
  have Hb1 := H.sfbHyp hy' (f := lam) (g := 0) (F := √(∑ x, hs2 (lam x))) (G := 0) (Real.sqrt_nonneg _) le_rfl
    (fun x hx => hls x (hsuppΔ x hx)) (fun μ x _ => rfl)
    (fun x => by
      rw [hs]; exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun x => hs2 (lam x)) (fun _ _ => hs2_nonneg _)
        (Finset.mem_univ x)))
    (fun μ x => by simp [hs, hs2, ntr])
  have Hb2 := H.sfbHyp hy' (f := 0) (g := lam') (F := 0) (G := √(∑ x, ∑ μ : Fin 4, hs2 (lam' μ x))) le_rfl
    (Real.sqrt_nonneg _) (fun x _ => rfl) (fun μ x hx => hls' μ x (hsuppΔ x hx))
    (fun x => by simp [hs, hs2, ntr])
    (fun μ x => by
      rw [hs]; refine Real.sqrt_le_sqrt ?_
      calc hs2 (lam' μ x) ≤ ∑ μ' : Fin 4, hs2 (lam' μ' x) :=
            Finset.single_le_sum (f := fun μ' => hs2 (lam' μ' x)) (fun _ _ => hs2_nonneg _) (Finset.mem_univ μ)
        _ ≤ ∑ x', ∑ μ' : Fin 4, hs2 (lam' μ' x') :=
            Finset.single_le_sum (f := fun x' => ∑ μ' : Fin 4, hs2 (lam' μ' x'))
              (fun _ _ => Finset.sum_nonneg fun _ _ => hs2_nonneg _) (Finset.mem_univ x))
  obtain ⟨b1, b2⟩ := Hb1.l2_bounds hy (fun k x hx => hls x hx) (fun k μ x _ => rfl) hHh hhs hhb
  obtain ⟨b3, b4⟩ := Hb2.l2_bounds hy (fun k x _ => rfl) (fun k μ x hx => hls' μ x hx) hHh hhs hhb
  simp only [nsq_one, Pi.zero_apply, map_zero, add_zero, zero_add] at b1 b2 b3 b4
  have hz2 : (hs2 (0 : Mat)) = 0 := by simp [hs2, ntr]
  simp only [hz2, Finset.sum_const_zero, Real.sqrt_zero, mul_zero, add_zero, zero_add] at b1 b2 b3 b4
  -- the scalings
  set u1 := Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) ΩD lam
  set u2 := Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) ΩD (SequenceOperators.Ds1L a1 (cfgX X) lam')
  have hπx : ∀ (g : Site NF → Mat) x, SequenceOperators.piF0 hG Set.univ g x = piProj hG (g x) := fun g x => by
    simp [SequenceOperators.piF0, Set.indicator_apply]
  have hproj2 : ∀ Z : Mat, hs2 (piProj hG Z) ≤ hs2 Z := fun Z => by
    rw [← hs_sq, ← hs_sq]; exact pow_le_pow_left₀ (hs_nonneg _) (hs_proj_le hG Z) 2
  have hsmul2 : ∀ (a : ℂ) (Z : Mat), hs2 (a • Z) = ‖a‖ ^ 2 * hs2 Z := RegularAverages.hs2_smul
  have e1 : ∀ x, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      (cfgX X) 1 ΩD lam x = (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • piProj hG (u1 x) := fun x => by
    rw [hGp]; simp only [LinearMap.smul_apply, Module.End.mul_apply, Pi.smul_apply]; rw [hπx]
  have e2 : ∀ ν x, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
      (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
        lam) x = ((SequenceAverages.a0 S : ℝ) : ℂ) • piProj hG (Dfw 1 (cfgX X) ν u1 x) := fun ν x => by
    have e : SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
        ΩD lam = (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • SequenceOperators.piF0 hG Set.univ u1 := by
      rw [hGp]; rfl
    rw [e, Dfw_scale, ← Dfw_comm_pi S hG (cfgX X) hUc ν u1 x]
    simp only [Dfw, Pi.smul_apply, Ad_smul, inv_one, one_smul, ← smul_sub, smul_smul]
    congr 1; field_simp
  have e3 : ∀ x, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X)
      1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam') x =
      ((SequenceAverages.a0 S : ℝ) : ℂ) • piProj hG (u2 x) := fun x => by
    rw [hGp, Ds1L_scale]
    simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smul, Pi.smul_apply, smul_smul]
    rw [hπx]
    congr 1; field_simp
  have e4 : ∀ ν x, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
      (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
        (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam')) x =
      piProj hG (Dfw 1 (cfgX X) ν u2 x) := fun ν x => by
    have e : SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
        ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam') =
        ((SequenceAverages.a0 S : ℝ) : ℂ) • SequenceOperators.piF0 hG Set.univ u2 := by
      rw [hGp, Ds1L_scale]
      simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smul, smul_smul]
      congr 1; field_simp
    rw [e, Dfw_scale, ← Dfw_comm_pi S hG (cfgX X) hUc ν u2 x]
    simp only [Dfw, Pi.smul_apply, Ad_smul, inv_one, one_smul, ← smul_sub, smul_smul]
    rw [one_mul, inv_mul_cancel₀ ha, one_smul]
  have hn1 : ‖((SequenceAverages.a0 S : ℝ) : ℂ)‖ = SequenceAverages.a0 S := by
    rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (sqrt_sum_le_of_pointwise _ (c := SequenceAverages.a0 S ^ 2) (b := fun x => h x ^ 2 * hs2 (u1 x))
      (by positivity) (fun x _ => ?_)
      (fun x _ => mul_nonneg (sq_nonneg _) (hs2_nonneg _))).trans (mul_le_mul_of_nonneg_left b1 (by positivity))
    beta_reduce
    rw [e1, hsmul2, norm_pow, hn1, ← pow_mul]
    have := hproj2 (u1 x)
    calc h x ^ 2 * (SequenceAverages.a0 S ^ (2 * 2) * hs2 (piProj hG (u1 x)))
        ≤ h x ^ 2 * (SequenceAverages.a0 S ^ (2 * 2) * hs2 (u1 x)) := by gcongr
      _ = SequenceAverages.a0 S ^ (2 * 2) * (h x ^ 2 * hs2 (u1 x)) := by ring
  · refine (sqrt_sum_le_of_pointwise _ (c := SequenceAverages.a0 S)
      (b := fun x => h x ^ 2 * ∑ ν : Fin 4, hs2 (Dfw 1 (cfgX X) ν u1 x)) ha0.le (fun x _ => ?_)
      (fun x _ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => hs2_nonneg _))).trans
      (mul_le_mul_of_nonneg_left b2 ha0.le)
    simp only [e2, hsmul2, hn1]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun ν _ => ?_
    have := hproj2 (Dfw 1 (cfgX X) ν u1 x)
    calc h x ^ 2 * (SequenceAverages.a0 S ^ 2 * hs2 (piProj hG (Dfw 1 (cfgX X) ν u1 x)))
        ≤ h x ^ 2 * (SequenceAverages.a0 S ^ 2 * hs2 (Dfw 1 (cfgX X) ν u1 x)) := by gcongr
      _ = SequenceAverages.a0 S ^ 2 * (h x ^ 2 * hs2 (Dfw 1 (cfgX X) ν u1 x)) := by ring
  · refine (sqrt_sum_le_of_pointwise _ (c := SequenceAverages.a0 S) (b := fun x => h x ^ 2 * hs2 (u2 x)) ha0.le
      (fun x _ => ?_)
      (fun x _ => mul_nonneg (sq_nonneg _) (hs2_nonneg _))).trans (mul_le_mul_of_nonneg_left b3 ha0.le)
    beta_reduce
    rw [e3, hsmul2, hn1]
    have := hproj2 (u2 x)
    calc h x ^ 2 * (SequenceAverages.a0 S ^ 2 * hs2 (piProj hG (u2 x)))
        ≤ h x ^ 2 * (SequenceAverages.a0 S ^ 2 * hs2 (u2 x)) := by gcongr
      _ = SequenceAverages.a0 S ^ 2 * (h x ^ 2 * hs2 (u2 x)) := by ring
  · refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)) b4
    simp only [e4]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ν _ => hproj2 _) (sq_nonneg _)

/-- **`thm:small-field`(v), `eq:propagator-second` for `G'`, on the torus**: at `𝐔 = e^{iX}`, `𝖺 = 1`, for
`λ = (λ_μ)` supported in `Δ̃(y')` with `|λ| ≤ G` and the modulus `|λ(a) - λ(b)| ≤ Λ_m(|a - b|₁/a_{j'})^β` at the
distances `|a - b|₁ ≤ a_{j'}` (`0 < β ≤ 1/2`), and `x ∈ Δ(y)`, with the differences at the spacing `a₀`,
`|(D_{𝐔,ν}G'D^*_𝐔λ)(x)| ≤ C e^{-(7/8)δd(y, y')}(Λ_m + G)`. -/
theorem Gp_second_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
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
      hs (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
            (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam)) x) ≤
        SFBHyp.C2nd S N 1 δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β * Real.exp (-(7 / 8 * δ * S.dF y y')) *
          (Λm + Gb) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ ΩD H hwide hRMb hRMs4 hsmallT hXc hαc y y' x hy hy' hx lam Gb Λm β hGb hΛm hβ0 hβ1
    hsupp hbd hmod ν => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  obtain ⟨hGp, -, -, -⟩ := hB S rfl hRM hn hGG ΩD H hwide hRMb hRMs4 hsmallT hXc hαc ha
  have hUc := cfgX_mem_Gc S hXc
  set u2 := Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) ΩD (SequenceOperators.Ds1L a1 (cfgX X) lam)
  have e4 : Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
      (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
        (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam)) x =
      piProj hG (Dfw 1 (cfgX X) ν u2 x) := by
    have e : SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
        ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam) =
        ((SequenceAverages.a0 S : ℝ) : ℂ) • SequenceOperators.piF0 hG Set.univ u2 := by
      rw [hGp, Ds1L_scale]
      simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smul, smul_smul]
      congr 1; field_simp
    rw [e, Dfw_scale, ← Dfw_comm_pi S hG (cfgX X) hUc ν u2 x]
    simp only [Dfw, Pi.smul_apply, Ad_smul, inv_one, one_smul, ← smul_sub, smul_smul]
    rw [one_mul, inv_mul_cancel₀ ha, one_smul]
  have Hb := H.sfbHyp hy' (f := 0) (g := lam) (F := 0) (G := Gb) le_rfl hGb (fun x _ => rfl) hsupp
    (fun x => by simp [hs, hs2, ntr]) hbd
  have h2 := Hb.second rfl hβ0 hβ1 hΛm (fun k μ a b hab => hmod μ a b hab) hy hx ν
  simp only [nsq_one, zero_add] at h2
  rw [e4]
  refine (hs_proj_le hG _).trans ?_
  rw [hs]; exact h2

set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(v), `eq:propagator-second` with `∇^*` in the place of the left `∇`, on the torus**:
`|(D^*_{𝐔,ν}G'∇^*λ)(x)| ≤ 2e^{(7/8)δ(L+4)}C₂ₙ(Λ_m + G_b)e^{-(7/8)δd(y, y')}` (`Gp_second_dir` at `x - e_ν`,
`bw_of_fw_hs`). -/
theorem Gp_second_bw_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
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
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
            (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam)) x) ≤
        2 * Real.exp (7 / 8 * δ * (S.L + 4)) * (SFBHyp.C2nd S N 1 δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β * (Λm + Gb)) *
          Real.exp (-(7 / 8 * δ * S.dF y y')) := by
  obtain ⟨c, hc, h⟩ := Gp_second_dir h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ ΩD H hwide hRMb hRMs4 hsmallT hXc hαc y y' x hy hy' hx lam Gb Λm β hGb hΛm hβ0 hβ1
    hsupp hbd hmod ν => ?_⟩
  subst hSL
  have hRM1 : 1 ≤ S.R * S.L ^ S.mM := by have := Nat.one_le_pow S.mM S.L S.Lpos; nlinarith [S.one_le_R]
  exact bw_of_fw_hs S hRM1 H.hδ0.le _ (cfgX X) (fun μ x Z => H.hs_Ad_bw μ x Z) _ ν
    (fun y₁ hy₁ x₁ hx₁ => (h S rfl hRM hn hGG ΩD H hwide hRMb hRMs4 hsmallT hXc hαc hy₁ hy' hx₁ hGb hΛm hβ0 hβ1 hsupp hbd hmod
      ν).trans (le_of_eq (by ring))) hy hx

set_option maxHeartbeats 3200000 in
/-- **`thm:small-field`(v), `eq:propagator-second` with the source-side `∇` in the place of `∇^*`, on the torus**:
for `λ = (λ_μ)` supported in `Δ̃(y')` with `|λ| ≤ G_b` and the modulus `Λ_m` at the exponent `β ≤ 1/2` and the scale
`j'`, and `x ∈ Δ(y)`, with the differences at the spacing `a₀`,
`|(D_{𝐔,ν}G'Σ_μD_{𝐔,μ}λ_μ)(x)| ≤ N_WC₂ₙe^{(7/8)δ(16L² + L)}e^{-(7/8)δd(y, y')}(Λ_w + 2G_b)` (FINDINGS F504:
`Dfw_eq_Dbw_shf`, the pieces `ζ_wλ'` of `shf_decomp`, `Gp_second_dir` for each). -/
theorem Gp_second_fw_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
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
      hs (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
            (fun z => ∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ) z)) x) ≤
        NW S * (SFBHyp.C2nd S N 1 δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β *
          (Real.exp (7 / 8 * δ * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * δ * S.dF y y'))) *
            (Lw S α₁ Gb Λm + 2 * Gb)) := by
  obtain ⟨c, hc, h⟩ := Gp_second_dir h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ ΩD H hwide hRMb hRMs4 hsmallT hXc hαc y y' x hy hy' hx lam Gb Λm β hGb hΛm hβ0 hβ1
    hsupp hbd hmod ν => ?_⟩
  subst hSL
  have hRM1 : 1 ≤ S.R * S.L ^ S.mM := by have := Nat.one_le_pow S.mM S.L S.Lpos; nlinarith [S.one_le_R]
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hRML : (S.L : ℝ) < RMS := by linarith
  have hδ := H.hδ0
  set a0c : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  set P : Site NF → Fin 4 → Site NF → Mat := fun w μ z => ((ζp w z : ℝ) : ℂ) • shf S X μ (lam μ) z with hP
  have hA : (fun μ => shf S X μ (lam μ)) = ∑ w ∈ Wset S y', P w := by
    funext μ z
    rw [Finset.sum_apply, Finset.sum_apply]
    exact shf_decomp S H.hRM8 X μ (hsupp μ) z
  have hsrc : (fun z => ∑ μ, Dfw a0c (cfgX X) μ (lam μ) z) =
      SequenceOperators.Ds1L a0c (cfgX X) (fun μ => shf S X μ (lam μ)) := by
    funext z
    simp only [SequenceOperators.Ds1L_apply, Ds1, Dfw_eq_Dbw_shf S]
  rw [hsrc, hA, map_sum, map_sum, Dfw_sum, Finset.sum_apply]
  refine (RegularAverages.hs_sum_le _ _).trans ?_
  have hLw0 : 0 ≤ Lw S α₁ Gb Λm := by unfold Lw; have := H.hα0; positivity
  have hC0 : 0 ≤ SFBHyp.C2nd S N 1 δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β :=
    C2nd_nonneg S hδ.le (by unfold Csc; positivity) (by positivity) H.hα0 hβ0 (by linarith) 1
  set T := SFBHyp.C2nd S N 1 δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β *
    (Real.exp (7 / 8 * δ * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * δ * S.dF y y'))) *
      (Lw S α₁ Gb Λm + 2 * Gb)
  have hpiece : ∀ w ∈ Wset S y', hs (Dfw a0c (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
        (SequenceOperators.Ds1L a0c (cfgX X) (P w))) x) ≤ T := by
    intro w hw
    have hwB : w ∈ detB S.toDomSeq := (mem_filter.1 hw).1
    have hb := h S rfl hRM hn hGG ΩD H hwide hRMb hRMs4 hsmallT hXc hαc hy hwB hx (lam := P w) (Gb := 2 * Gb)
      (Λm := Lw S α₁ Gb Λm) (by positivity) hLw0 hβ0 hβ1
      (fun μ x' hx' => pc_supp S H.hRM8 _ x' hx')
      (fun μ x' => (pc_bound H.hRM8 (fun μ x Z => H.hs_Ad_fw μ x Z) μ hwB x').trans
        (by linarith [hbd μ (x' + unit _ μ)]))
      (fun μ a b hab => pc_mod H.hRM8 hRM1 hRML H.hX H.hα0 (fun μ x => H.normX_le μ x)
        (fun μ x Z => H.hs_Ad_fw μ x Z) μ hw hGb hΛm hβ0 (by linarith) (hbd μ) (hmod μ) a b hab) ν
    refine hb.trans ?_
    have hd := Wset_dist S H.hRM8 hRM1 hw
    have t := S.dF_triangle y w y'
    have hE : Real.exp (-(7 / 8 * δ * S.dF y w)) ≤
        Real.exp (7 / 8 * δ * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * δ * S.dF y y')) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    simp only [T]
    have : 0 ≤ Lw S α₁ Gb Λm + 2 * Gb := by positivity
    gcongr
  have hT0 : 0 ≤ T := by simp only [T]; positivity
  calc ∑ w ∈ Wset S y', hs (Dfw a0c (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
          (SequenceOperators.Ds1L a0c (cfgX X) (P w))) x)
      ≤ ∑ _w ∈ Wset S y', T := Finset.sum_le_sum hpiece
    _ = ((Wset S y').card : ℝ) * T := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ NW S * T := mul_le_mul_of_nonneg_right (card_Wset S H.hRM8 hRM1 y') hT0



set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(v), `eq:propagator-second` with `∇^*` on the left and `∇` on the source, on the torus**
(`Gp_second_fw_dir` at `x - e_ν`, `bw_of_fw_hs`). -/
theorem Gp_second_bwfw_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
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
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
            (fun z => ∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ) z)) x) ≤
        2 * Real.exp (7 / 8 * δ * (S.L + 4)) * (NW S * SFBHyp.C2nd S N 1 δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β *
          Real.exp (7 / 8 * δ * (16 * (S.L : ℝ) ^ 2 + S.L)) * (Lw S α₁ Gb Λm + 2 * Gb)) *
            Real.exp (-(7 / 8 * δ * S.dF y y')) := by
  obtain ⟨c, hc, h⟩ := Gp_second_fw_dir h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ ΩD H hwide hRMb hRMs4 hsmallT hXc hαc y y' x hy hy' hx lam Gb Λm β hGb hΛm hβ0 hβ1
    hsupp hbd hmod ν => ?_⟩
  subst hSL
  have hRM1 : 1 ≤ S.R * S.L ^ S.mM := by have := Nat.one_le_pow S.mM S.L S.Lpos; nlinarith [S.one_le_R]
  exact bw_of_fw_hs S hRM1 H.hδ0.le _ (cfgX X) (fun μ x Z => H.hs_Ad_bw μ x Z) _ ν
    (fun y₁ hy₁ x₁ hx₁ => (h S rfl hRM hn hGG ΩD H hwide hRMb hRMs4 hsmallT hXc hαc hy₁ hy' hx₁ hGb hΛm hβ0 hβ1 hsupp hbd hmod
      ν).trans (le_of_eq (by ring))) hy hx

end SFBounds
end CoreLean

end
