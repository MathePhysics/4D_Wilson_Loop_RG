/-
`thm:small-field` for a Dirichlet domain `Ω_D` (BALABAN_CORE.tex, `def:dirichlet-domain`): the torus theorems with the
operators of the domain (`PsD`, `GsD`, `RsD`, `DeltaAD`, the block inverse on `𝐁_D`), the scalar hypotheses with the
domain `Ω_D`, and `Ω_1 ⊂ Ω_D⁻` (`hwide`); the proofs are those of the torus with the bridges `ops_bridge_dir` and
`vecHyp_dir`.
-/
import CoreLean.SFDirichletExist
import CoreLean.SFDirichletBlock
import CoreLean.SFAnalyticGp
import CoreLean.SFWfReal

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open AverageHolo AxialReference AxialStraightLattice BlockPaths Blocks BoxGeometry CompressedInverse ConcretePairing LatticeKappa LatticePaths Lattices MeanTransports MultiscaleAverages NormedSpace PartitionUnity RegularAverages RelativeAverage SFAnalytic SFBox SFBox.SeqDomBox SFLocal SeqDom SmallFieldBlocks SmallFieldCoercivity SmallFieldDecay StraightExtension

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

set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(i), `Δ'_𝖺` is symmetric and positive definite for a gauge field, on the torus**: for a real
regular field `X` with `α₁L` small and the hypotheses `ScalarHyp` of the fine model, `⟨Δ'_𝖺λ, λ⟩` is real and positive
for every nonzero `0`-form `λ` with values in `𝔤`. -/
theorem DeltaP_pos_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ RMS)
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ} (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
      (hXr : ∀ μ x, X μ x ∈ G.lie) (hαc : α₁ * S.L < c)
      (lam : Site NF → Matrix (Fin N) (Fin N) ℂ), (∀ x, lam x ∈ G.lie) → lam ≠ 0 →
      (SequenceOperators.pairForm0 (((SequenceAverages.a0 S : ℝ) : ℂ))
          (SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 lam)
          lam).im = 0 ∧
      0 < (SequenceOperators.pairForm0 (((SequenceAverages.a0 S : ℝ) : ℂ))
          (SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 lam)
          lam).re := by
  obtain ⟨c, hc, hWu⟩ := Wf_unitary h₀ hh₀ G hGc hN
  refine ⟨c, hc, fun S hSL hRM hn X α₁ η δ ΩD H hwide hXr hαc lam hl hl0 => ?_⟩
  subst hSL
  have hWU := hWu S rfl hRM hn H.hX H.hα0 hXr hαc
  have hU : ∀ μ x, ((cfgX X μ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun μ x => G.unitary _ (RelativeAverage.exp_mem_of_lie G (hXr μ x))
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hα32 : α₁ ≤ 1 / 32 := by nlinarith [H.hα, H.hα0]
  have hE : ∀ x μ, ∀ Z : Matrix (Fin N) (Fin N) ℂ, hs (Ad (cfgX X μ x) Z - Z) ≤
      (6 * α₁) * (S.toDomSeq).L * (((S.toDomSeq).L : ℝ) ^ (S.toDomSeq).sc (x + unit _ μ))⁻¹ * hs Z :=
    fun x μ Z => hE_of_reg S H.hX H.hα0 hα32 x μ Z
  have hsm : (4 * (6 * α₁) + (6 * α₁) ^ 2) * (6 * ((S.toDomSeq).L : ℝ) ^ 2) + 6 * Real.sqrt N * η ≤ 1 / 8 := by
    simpa only [toDomSeq_L] using H.hsmall
  have hcs : cstar lam = lam := by funext x; exact (hl x).1
  obtain ⟨him, hre⟩ := DeltaS_pos S.toDomSeq (cfgX X) (Wf S (cfgX X)) ΩD (6 * α₁) η (by linarith [H.hα0]) H.hη hE
    H.hW1 (fun y hy x hx Z => (H.hW y hy x hx Z).1) hsm hU hWU lam hcs hl0
  rw [pairForm0_eq_P0, DeltaP_eq, LinearMap.smul_apply, P0_smul_left]
  set a : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  set z := P0 (DeltaS S.toDomSeq (cfgX X) (Wf S (cfgX X)) lam) lam
  have ha0 := SequenceAverages.a0_pos S
  have e : a ^ 4 * ((a ^ 2)⁻¹ * z) = ((SequenceAverages.a0 S ^ 2 : ℝ) : ℂ) * z := by
    have ha : a ≠ 0 := Complex.ofReal_ne_zero.2 ha0.ne'
    simp only [a]; push_cast; field_simp
  rw [e, Complex.re_ofReal_mul, Complex.im_ofReal_mul, him, mul_zero]
  exact ⟨rfl, mul_pos (by positivity) hre⟩


set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(i), `G'` is symmetric and positive definite for a gauge field, on the torus**: for a real
regular field `X` with `α₁L` small and the hypotheses of the operator bridge, `⟨G'λ, λ⟩` is real and positive for
every nonzero `0`-form `λ` with values in `𝔤`. -/
theorem Gp_pos_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ RMS)
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ} (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ RMS)
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ RMS)
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXr : ∀ μ x, X μ x ∈ G.lie) (hαc : α₁ * S.L < c)
      (lam : Site NF → Matrix (Fin N) (Fin N) ℂ), (∀ x, lam x ∈ G.lie) → piD ΩD lam = lam → lam ≠ 0 →
      (SequenceOperators.pairForm0 (((SequenceAverages.a0 S : ℝ) : ℂ))
          (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
            ΩD lam) lam).im = 0 ∧
      0 < (SequenceOperators.pairForm0 (((SequenceAverages.a0 S : ℝ) : ℂ))
          (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
            ΩD lam) lam).re := by
  obtain ⟨c, hc, hWu⟩ := Wf_unitary h₀ hh₀ G hGc hN
  obtain ⟨c', hc', hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  refine ⟨min c c', lt_min hc hc', fun S hSL hRM hn hGG X α₁ η δ ΩD H hwide hRMb hRMs4 hsmallT hXr hαc lam hl hlD hl0 => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  have hXc : ∀ μ x, X μ x ∈ G.lieC := fun μ x => AverageHolo.lie_subset_lieC' (hXr μ x)
  obtain ⟨hGp, -, -, -⟩ := hB S rfl hRM hn hGG ΩD H hwide hRMb hRMs4 hsmallT hXc (lt_of_lt_of_le hαc (min_le_right _ _)) ha
  have hWU := hWu S rfl hRM hn H.hX H.hα0 hXr (lt_of_lt_of_le hαc (min_le_left _ _))
  have hU : ∀ μ x, ((cfgX X μ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun μ x => G.unitary _ (RelativeAverage.exp_mem_of_lie G (hXr μ x))
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hα32 : α₁ ≤ 1 / 32 := by nlinarith [H.hα, H.hα0]
  have hE : ∀ x μ, ∀ Z : Matrix (Fin N) (Fin N) ℂ, hs (Ad (cfgX X μ x) Z - Z) ≤
      (6 * α₁) * (S.toDomSeq).L * (((S.toDomSeq).L : ℝ) ^ (S.toDomSeq).sc (x + unit _ μ))⁻¹ * hs Z :=
    fun x μ Z => hE_of_reg S H.hX H.hα0 hα32 x μ Z
  have hsm : (4 * (6 * α₁) + (6 * α₁) ^ 2) * (6 * ((S.toDomSeq).L : ℝ) ^ 2) + 6 * Real.sqrt N * η ≤ 1 / 8 := by
    simpa only [toDomSeq_L] using H.hsmall
  have hcs : cstar lam = lam := by funext x; exact (hl x).1
  have hP : piD ΩD lam = lam := hlD
  obtain ⟨him, hre⟩ := Gp'_pos S.toDomSeq (cfgX X) (Wf S (cfgX X)) ΩD (6 * α₁) η (by linarith [H.hα0]) H.hη hE
    H.hW1 (fun y hy x hx Z => (H.hW y hy x hx Z).1) hsm hU hWU lam hcs hP hl0
  -- `⟨πv, λ⟩ = ⟨v, λ⟩` for `λ` with values in `𝔤^c`
  have hpi : ∀ v : Site NF → Matrix (Fin N) (Fin N) ℂ, P0 (SequenceOperators.piF0 hG Set.univ v) lam = P0 v lam :=
    fun v => by
      rw [P0_apply', P0_apply']
      refine Finset.sum_congr rfl fun x _ => ?_
      have hx : SequenceOperators.piF0 hG Set.univ v x = piProj hG (v x) := by simp [SequenceOperators.piF0]
      rw [hx, ntr_proj_symm hG, RelativeAverage.piProj_self hG (AverageHolo.lie_subset_lieC' (hl x))]
  rw [pairForm0_eq_P0, hGp, LinearMap.smul_apply, P0_smul_left, Module.End.mul_apply, hpi]
  set a : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  set z := P0 (Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) ΩD lam) lam
  have ha0 := SequenceAverages.a0_pos S
  have e : a ^ 4 * (a ^ 2 * z) = ((SequenceAverages.a0 S ^ 6 : ℝ) : ℂ) * z := by
    simp only [a]; push_cast; ring
  rw [e, Complex.re_ofReal_mul, Complex.im_ofReal_mul, him, mul_zero]
  exact ⟨rfl, mul_pos (by positivity) hre⟩

set_option maxHeartbeats 3200000 in
/-- **`thm:small-field`(ii) for `G'`, on the torus**: `X ↦ G'(e^{iX})f` is analytic at every regular `X₀` with `α₁L`
small (`Δ'_𝖺` analytic through the links and the transports, `cinv_analyticAt` at the unit of `Gp_exists_dir`). -/
theorem Gp_analyticAt_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ RMS)
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Mat} {α₁ η δ : ℝ} (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c) (f : Site NF → Mat),
      AnalyticAt ℂ (fun X' => SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X') 1
        ΩD f) X := by
  obtain ⟨cW, hcW, hWan⟩ := Wf_analyticAt_torus h₀ hh₀ G hGc hN
  obtain ⟨cG, hcG, hWG⟩ := Wf_mem_Gc h₀ hh₀ G hGc
  refine ⟨min cW cG, lt_min hcW hcG, fun S hSL hRM hn hGG X α₁ η δ ΩD H hwide hXc hαc f => ?_⟩
  subst hSL
  have hWa := hWan S rfl hRM hn H.hX H.hα0 ((lt_of_lt_of_le hαc (min_le_left _ _)).le)
  have hWc := hWG S rfl hRM hn hGG H.hX H.hα0 hXc (lt_of_lt_of_le hαc (min_le_right _ _))
  have hUc := cfgX_mem_Gc S hXc
  have hcomm := DeltaS_comm_pi S hG (cfgX X) (Wf S (cfgX X)) (fun μ x Z => proj_Ad hG (hUc μ x) Z)
    (fun y hy x hx Z => proj_Ad hG (hWc y hy x hx) Z)
  have hUG := Gp_exists_dir S hG (cfgX X) ΩD hcomm (H.hK (N := N))
  have hid : ∀ μ z, AnalyticAt ℂ (fun X' : Fin 4 → Site NF → Mat => X' μ z) X := fun μ z =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site NF => Mat) z).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site NF → Mat) μ)).analyticAt X
  have hDP : ∀ f', AnalyticAt ℂ (fun X' => SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Mat))
      (cfgX X') 1 f') X := by
    intro f'
    have e : ∀ X' : Fin 4 → Site NF → Mat, SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X') 1 f' =
        Ds1 (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X') (D0 (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X') f') +
          SequenceOperators.constraintOp0 S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X')
            1 f' := fun X' => rfl
    simp only [e]
    refine pi_analyticAt fun x => AnalyticAt.add ?_ ?_
    · have hs : ∀ μ, AnalyticAt ℂ (fun X' : Fin 4 → Site NF → Mat => Dbw (((SequenceAverages.a0 S : ℝ) : ℂ))
          (cfgX X') μ (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X') μ f') x) X := fun μ =>
        Dbw_cfgX_analyticAt (g := fun p => p) (f := fun p => Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX p) μ f') _
          hid (fun z => Dfw_cfgX_analyticAt (g := fun p => p) (f := fun _ => f') _ hid (fun _ => analyticAt_const) μ z)
          μ x
      exact Finset.analyticAt_fun_sum _ fun μ _ => hs μ
    · refine QpseqStar_analyticAt S hWa (μ := fun X' => mulW (fun y : SequenceIndex.BPt S =>
        ((SequenceOperators.aseq 1 S.L y.1.1 : ℝ) : ℂ) * (((y.ay : ℝ) : ℂ) ^ 2)⁻¹)
          (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X') f'))
        (fun b => (Qpseq_analyticAt S hWa f' b).fun_const_smul) x
  exact cinv_analyticAt _ hDP hUG f

set_option maxHeartbeats 6400000 in
/-- **`thm:small-field`(ii) for `(Q'G'²Q'^*)^{-1}`, `P`, and `R`, on the torus**: at every regular `X₀` with `α₁L` small,
`X ↦ (Q'G'²Q'^*)^{-1}(e^{iX})μ`, `X ↦ P(e^{iX})f`, and `X ↦ R(e^{iX})f` are analytic (`Gp_analyticAt_dir`, the
analyticity of `Q'`, `Q'^*` through the transports, `cinv_analyticAt` at the unit of `blockInv_isUnit`). -/
theorem PR_analyticAt_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ RMS)
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Mat} {α₁ η δ : ℝ} (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ RMS)
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ RMS)
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c),
      (∀ (μ : SequenceIndex.BPt S → Mat) b, AnalyticAt ℂ (fun X' => CompressedInverse.cinv (piB S hG ΩD)
        (Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X') 1 ΩD)
          (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X'))
          (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X'))) μ b) X) ∧
      (∀ (f : Site NF → Mat) z, AnalyticAt ℂ (fun X' => PsD S hG (fun _ => True)
        (fun W => LogM (W : Mat)) (cfgX X') 1 ΩD f z) X) ∧
      (∀ (f : Site NF → Mat) z, AnalyticAt ℂ (fun X' => RsD S hG (fun _ => True)
        (fun W => LogM (W : Mat)) (cfgX X') 1 ΩD f z) X) := by
  obtain ⟨cW, hcW, hWan⟩ := Wf_analyticAt_torus h₀ hh₀ G hGc hN
  obtain ⟨cG, hcG, hWG⟩ := Wf_mem_Gc h₀ hh₀ G hGc
  obtain ⟨cP, hcP, hGpa⟩ := Gp_analyticAt_dir h₀ hh₀ G hGc hN hG
  refine ⟨min cW (min cG cP), lt_min hcW (lt_min hcG hcP), fun S hSL hRM hn hGG X α₁ η δ ΩD H hwide hRMb hRMs4 hsmallT hXc hαc => ?_⟩
  subst hSL
  have hWa := hWan S rfl hRM hn H.hX H.hα0 ((lt_of_lt_of_le hαc (min_le_left _ _)).le)
  have hWc := hWG S rfl hRM hn hGG H.hX H.hα0 hXc (lt_of_lt_of_le hαc ((min_le_right _ _).trans (min_le_left _ _)))
  have hGp := hGpa S rfl hRM hn hGG ΩD H hwide hXc (lt_of_lt_of_le hαc ((min_le_right _ _).trans (min_le_right _ _)))
  have hUc := cfgX_mem_Gc S hXc
  have hU' : ∀ μ x Z, piProj hG (Ad (cfgX X μ x) Z) = Ad (cfgX X μ x) (piProj hG Z) := fun μ x Z =>
    proj_Ad hG (hUc μ x) Z
  have hW' : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (jj y) y, ∀ Z,
      piProj hG (Ad (Wf S (cfgX X) y x) Z) = Ad (Wf S (cfgX X) y x) (piProj hG Z) := fun y hy x hx Z =>
    proj_Ad hG (hWc y hy x hx) Z
  have hK := H.hK (N := N)
  have hT := (H.block_inverse hRMb hRMs4 hsmallT).1
  have hKM := (PsD_eq S hG X ΩD hU' hW' hK hT).1
  -- `G'` applied to an analytic family
  have hGcl : AnalyticAt ℂ (fun X' => eclm (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat))
      (cfgX X') 1 ΩD)) X := eclm_analyticAt hGp
  have hGapp : ∀ {v : (Fin 4 → Site NF → Mat) → Site NF → Mat}, AnalyticAt ℂ v X →
      AnalyticAt ℂ (fun X' => SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat))
        (cfgX X') 1 ΩD (v X')) X := fun hv => clm_apply_analyticAt hGcl hv
  -- `Q'` applied to an analytic family
  have hQapp : ∀ {v : (Fin 4 → Site NF → Mat) → Site NF → Mat}, AnalyticAt ℂ v X → ∀ b,
      AnalyticAt ℂ (fun X' => SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X') (v X') b)
        X := fun {v} hv b => by
    have hvz : ∀ z, AnalyticAt ℂ (fun X' => v X' z) X := fun z =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site NF => Mat) z).analyticAt _).comp_of_eq hv rfl
    have e : ∀ X' : Fin 4 → Site NF → Mat, SequenceOperators.Qpseq S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X') (v X') b =
        avgW S.toDomSeq (Wf S (cfgX X')) (ptOfBP S b) (v X') := fun X' => Qpseq_eq S (cfgX X') (v X') b
    simp only [e, avgW]
    obtain ⟨hb, -⟩ := ptOfBP_spec S b
    exact AnalyticAt.fun_const_smul (Finset.analyticAt_fun_sum _ fun o _ => Ad_analyticAt (hWa _ hb _) (hvz _))
  -- `Q'^*` applied to an analytic family
  have hQsapp : ∀ {μ : (Fin 4 → Site NF → Mat) → SequenceIndex.BPt S → Mat}, AnalyticAt ℂ μ X →
      AnalyticAt ℂ (fun X' => SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X')
        (μ X')) X := fun {μ} hμ =>
    pi_analyticAt fun x => QpseqStar_analyticAt S hWa (fun b =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : SequenceIndex.BPt S => Mat) b).analyticAt _).comp_of_eq hμ rfl) x
  -- the block operator and its inverse
  have hMop : ∀ μ : SequenceIndex.BPt S → Mat, AnalyticAt ℂ (fun X' => Mop
      (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X') 1 ΩD)
      (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X'))
      (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X')) μ) X := fun μ =>
    pi_analyticAt fun b => hQapp (hGapp (hGapp (hQsapp analyticAt_const))) b
  have hBinv := cinv_analyticAt (piB S hG ΩD) hMop hKM
  have hBinv' : ∀ {μ : (Fin 4 → Site NF → Mat) → SequenceIndex.BPt S → Mat}, AnalyticAt ℂ μ X →
      AnalyticAt ℂ (fun X' => CompressedInverse.cinv (piB S hG ΩD) (Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X') 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X'))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X'))) (μ X')) X :=
    fun hμ => clm_apply_analyticAt (eclm_analyticAt hBinv) hμ
  have hP : ∀ f : Site NF → Mat, AnalyticAt ℂ (fun X' => PsD S hG (fun _ => True)
      (fun W => LogM (W : Mat)) (cfgX X') 1 ΩD f) X := fun f =>
    hGapp (hQsapp (hBinv' (pi_analyticAt fun b => hQapp (hGp f) b)))
  refine ⟨fun μ b => ?_, fun f z => ?_, fun f z => ?_⟩
  · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : SequenceIndex.BPt S => Mat) b).analyticAt _).comp_of_eq
      (hBinv μ) rfl
  · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site NF => Mat) z).analyticAt _).comp_of_eq (hP f) rfl
  · show AnalyticAt ℂ (fun X' => SequenceOperators.piF0 hG ΩD f z - PsD S hG (fun _ => True)
      (fun W => LogM (W : Mat)) (cfgX X') 1 ΩD f z) X
    exact analyticAt_const.sub
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site NF => Mat) z).analyticAt _).comp_of_eq (hP f) rfl)

end SFBounds
end CoreLean

end
