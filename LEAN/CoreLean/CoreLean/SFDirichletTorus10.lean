/-
`thm:small-field` for a Dirichlet domain `Ω_D` (BALABAN_CORE.tex, `def:dirichlet-domain`): the torus theorems with the
operators of the domain (`PsD`, `GsD`, `RsD`, `DeltaAD`, the block inverse on `𝐁_D`), the scalar hypotheses with the
domain `Ω_D`, and `Ω_1 ⊂ Ω_D⁻` (`hwide`); the proofs are those of the torus with the bridges `ops_bridge_dir` and
`vecHyp_dir`.
-/
module

public import CoreLean.SFDirichletTorus9
public import CoreLean.SFPosVec

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open AxialStraightLattice Blocks BoxGeometry CompressedInverse ConcretePairing Lattices PartitionUnity RegularAverages SFBox SFBox.SeqDomBox SFLocal SeqDom SequenceOperators SmallFieldBlocks SmallFieldCoercivity SmallFieldDecay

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
/-- **`thm:small-field`(i), `Δ_{𝖺,D}` and `G_D` are positive definite for a gauge field, on a Dirichlet domain**: with
the hypotheses of `Gs_bounds_dir` and `X` with values in `𝔤`, for every nonzero `1`-form `J` with values in `𝔤` and
`π_DJ = J` (supported on the bonds of `Ω_D`), `⟨Δ_{𝖺,D}J, J⟩` and `⟨G_DJ, J⟩` are real and positive, and `G_D` maps such
forms to forms with values in `𝔤` (the symmetry on the compressed forms is `DAD_symm`, `Gs_symm_of_dir`). -/
theorem DeltaA_Gs_pos_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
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
      (∀ μ x, X μ x ∈ G.lie) → ∀ J : Fin 4 → Site NF → Mat, (∀ μ x, J μ x ∈ G.lie) →
        SequenceOperators.piF1 hG ΩD J = J → J ≠ 0 →
        ((pairForm1 ((SequenceAverages.a0 S : ℝ) : ℂ) (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha J) J).im = 0 ∧
          0 < (pairForm1 ((SequenceAverages.a0 S : ℝ) : ℂ) (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha J) J).re) ∧
        (∀ μ x, GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha J μ x ∈ G.lie) ∧
        ((pairForm1 ((SequenceAverages.a0 S : ℝ) : ℂ) (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha J) J).im = 0 ∧
          0 < (pairForm1 ((SequenceAverages.a0 S : ℝ) : ℂ) (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha J) J).re) := by
  obtain ⟨cT, Ko, C, Ko', C', hcT, hKo, hC, hTU⟩ := TU_pos_dir h₀ hh₀ G hGc hG hN
  obtain ⟨cW, hcW, hWG⟩ := Wf_mem_Gc h₀ hh₀ G hGc
  refine ⟨min cT cW, Ko, C, Ko', C', lt_min hcT hcW, hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ ΩD H hwide hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  intro hXr
  obtain ⟨hUu, hpos⟩ := hTU S rfl hRM2' hRM18 hRM11 hR1' hn hGG ΩD H hwide hsmallTb hXc (lt_of_lt_of_le hαc (min_le_left _ _)) (hKαc.trans (min_le_left _ _)) (hKαc'.trans (min_le_left _ _)) hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0
  have hUc := cfgX_mem_Gc S hXc
  have hWc := hWG S rfl hRM2' hn hGG H.hX H.hα0 hXc (lt_of_lt_of_le hαc (min_le_right _ _))
  have hU' : ∀ μ x Z, piProj hG (Ad (cfgX X μ x) Z) = Ad (cfgX X μ x) (piProj hG Z) := fun μ x Z =>
    proj_Ad hG (hUc μ x) Z
  have hW' : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (jj y) y, ∀ Z,
      piProj hG (Ad (Wf S (cfgX X) y x) Z) = Ad (Wf S (cfgX X) y x) (piProj hG Z) := fun y hy x hx Z =>
    proj_Ad hG (hWc y hy x hx) Z
  have hK := H.hK (N := N)
  have hT := (H.block_inverse hRMb hRMs4 hsmallTb).1
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set a : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  have ha0 := SequenceAverages.a0_pos S
  set Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
  -- the compression `π_D` keeps the forms with values in `𝔤`
  have hπl : ∀ K : Fin 4 → Site NF → Mat, (∀ μ x, K μ x ∈ G.lie) →
      ∀ μ x, SequenceOperators.piF1 hG ΩD K μ x ∈ G.lie := fun K hK μ x => by
    classical
    show (SequenceOperators.bondsOf ΩD μ).indicator (fun x => piProj hG (K μ x)) x ∈ G.lie
    by_cases hx : x ∈ SequenceOperators.bondsOf ΩD μ
    · rw [Set.indicator_of_mem hx, RelativeAverage.piProj_self hG (CoreLean.GaugeGroup.lie_subset_lieC (hK μ x))]
      exact hK μ x
    · rw [Set.indicator_apply, if_neg hx]
      exact G.zero_mem_lie
  -- `π_DΔ_{𝖺,D}π_D = π_D a₀^{-2}T_D(𝐔)π_D`, from the equality of the compressed kernels
  have hkey : ∀ A, SequenceOperators.piF1 hG ΩD (Δ (SequenceOperators.piF1 hG ΩD A)) =
      SequenceOperators.piF1 hG ΩD (((a ^ 2)⁻¹ • TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X))
        (SequenceOperators.piF1 hG ΩD A)) := fun A => by
    have h := LinearMap.congr_fun (DeltaAD_ckern_eq S hG X ΩD hUc hW' hK hT ha) A
    rw [ckern_apply, ckern_apply] at h
    exact add_right_cancel h
  have hΔJ : ∀ J, SequenceOperators.piF1 hG ΩD J = J →
      pairForm1 a (Δ J) J = pairForm1 a ((a ^ 2)⁻¹ • TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X) J) J := fun J hJP => by
    calc pairForm1 a (Δ J) J = pairForm1 a (Δ J) (SequenceOperators.piF1 hG ΩD J) := by rw [hJP]
      _ = pairForm1 a (SequenceOperators.piF1 hG ΩD (Δ (SequenceOperators.piF1 hG ΩD J))) J := by
          rw [← CriticalSequence.piF1_symm hG ΩD a, hJP]
      _ = pairForm1 a (SequenceOperators.piF1 hG ΩD (((a ^ 2)⁻¹ • TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X))
            (SequenceOperators.piF1 hG ΩD J))) J := by rw [hkey]
      _ = _ := by rw [CriticalSequence.piF1_symm hG ΩD a, hJP]; rfl
  -- `Δ_{𝖺,D}` on the forms with values in `𝔤` supported on the bonds of `Ω_D`
  have hΔpos : ∀ J, (∀ μ x, J μ x ∈ G.lie) → SequenceOperators.piF1 hG ΩD J = J → J ≠ 0 →
      (pairForm1 a (Δ J) J).im = 0 ∧ 0 < (pairForm1 a (Δ J) J).re := by
    intro J hJ hJP hJ0
    have hJh : ∀ μ x, (J μ x)ᴴ = J μ x := fun μ x => (hJ μ x).1
    obtain ⟨him, hre⟩ := hpos hXr J hJ hJ0
    have e : pairForm1 a (Δ J) J = ((SequenceAverages.a0 S ^ 2 / N : ℝ) : ℂ) * pair1V S J (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X) J) := by
      rw [hΔJ J hJP, map_smul, LinearMap.smul_apply, smul_eq_mul, pairForm1_eq_pair1, pair1_comm' 1 _ J,
        pair1V_eq_pair1 S hJh]
      simp only [a]; push_cast; field_simp
    rw [e, Complex.im_ofReal_mul, Complex.re_ofReal_mul, him, mul_zero]
    exact ⟨rfl, mul_pos (by positivity) hre⟩
  -- the symmetry of `Δ_{𝖺,D}` on the compressed forms, and the reality of the pairings by polarisation
  let d : PairConcrete.Data S N := ⟨fun _ => True, fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ), cfgX X, 0, 1, ΩD⟩
  have hcomm := DeltaS_comm_pi S hG (cfgX X) (Wf S (cfgX X)) hU' hW'
  have hK0 : SequenceSymmetry.UnitG' S hG d := Gp_exists_dir S hG (cfgX X) ΩD hcomm hK
  have hKM : UnitMD S hG d := (PsD_eq S hG X ΩD hU' hW' hK hT).1
  have hDsym : ∀ A B, SequenceOperators.piF1 hG ΩD A = A → SequenceOperators.piF1 hG ΩD B = B →
      pairForm1 a (Δ A) B = pairForm1 a A (Δ B) := fun A B hA hB => DAD_symm S hG d hK0 hKM A B hA hB
  have hq : ∀ Z, (∀ μ x, Z μ x ∈ G.lie) → SequenceOperators.piF1 hG ΩD Z = Z →
      (pairForm1 a (Δ Z) Z).im = 0 := fun Z hZ hZP => by
    by_cases hZ0 : Z = 0
    · rw [hZ0, map_zero]; simp
    · exact (hΔpos Z hZ hZP hZ0).1
  have hbil : ∀ J K, (∀ μ x, J μ x ∈ G.lie) → (∀ μ x, K μ x ∈ G.lie) → SequenceOperators.piF1 hG ΩD J = J →
      SequenceOperators.piF1 hG ΩD K = K → (pairForm1 a (Δ J) K).im = 0 := by
    intro J K hJ hK' hJP hKP
    have h1 := hq (J + K) (fun μ x => hG.add_mem _ (hJ μ x) _ (hK' μ x)) (by rw [map_add, hJP, hKP])
    have h2 := hq J hJ hJP
    have h3 := hq K hK' hKP
    have hs : pairForm1 a (Δ K) J = pairForm1 a (Δ J) K := by
      rw [hDsym K J hKP hJP, pairForm1_symm]
    simp only [map_add, LinearMap.add_apply] at h1
    rw [hs] at h1
    simp only [Complex.add_im] at h1
    linarith
  have hpres : ∀ J, (∀ μ x, J μ x ∈ G.lie) → SequenceOperators.piF1 hG ΩD J = J →
      ∀ μ x, SequenceOperators.piF1 hG ΩD (Δ J) μ x ∈ G.lie := fun J hJ hJP =>
    lie_of_pair_real S hG (fun μ x => QLieC.piF1_mem hG _ _ μ x) fun K hK => by
      rw [CriticalSequence.piF1_symm hG _ _ (Δ J) K]
      exact hbil J _ hJ (hπl K hK) hJP (piF1_idem hG ΩD K)
  -- `G_D`
  have hKG : IsUnit (ckern (SequenceOperators.piF1 hG ΩD) Δ) := Gs_exists_dir S hG X ΩD hUc hW' hK hT ha hUu
  have hP := piF1_idem hG ΩD
  intro J hJ hJP hJ0
  set v := GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha J
  have hv : v = cinv (SequenceOperators.piF1 hG ΩD) Δ J := rfl
  have hvP : SequenceOperators.piF1 hG ΩD v = v := by rw [hv]; exact P_cinv hP J
  have hΔv : SequenceOperators.piF1 hG ΩD (Δ v) = J := by rw [hv, P_T_cinv hP hKG, hJP]
  have hvc : ∀ μ x, v μ x ∈ G.lieC := fun μ x => by rw [← hvP]; exact QLieC.piF1_mem hG _ _ μ x
  choose A hA B hB hAB _ _ using fun μ x => RelativeAverage.lieC_parts (hvc μ x)
  have hvAB0 : v = (fun μ x => A μ x) + Complex.I • (fun μ x => B μ x) := by
    funext μ x; simp only [Pi.add_apply, Pi.smul_apply]; exact hAB μ x
  obtain ⟨A', hA'd⟩ : ∃ A', A' = SequenceOperators.piF1 hG ΩD (fun μ x => A μ x) := ⟨_, rfl⟩
  obtain ⟨B', hB'd⟩ : ∃ B', B' = SequenceOperators.piF1 hG ΩD (fun μ x => B μ x) := ⟨_, rfl⟩
  have hA' : ∀ μ x, A' μ x ∈ G.lie := by rw [hA'd]; exact hπl _ hA
  have hB' : ∀ μ x, B' μ x ∈ G.lie := by rw [hB'd]; exact hπl _ hB
  have hA'P : SequenceOperators.piF1 hG ΩD A' = A' := by rw [hA'd]; exact hP _
  have hB'P : SequenceOperators.piF1 hG ΩD B' = B' := by rw [hB'd]; exact hP _
  have hvAB : v = A' + Complex.I • B' := by
    calc v = SequenceOperators.piF1 hG ΩD v := hvP.symm
      _ = _ := by rw [hvAB0, map_add, map_smul, ← hA'd, ← hB'd]
  have hdec : ∀ μ x, J μ x = SequenceOperators.piF1 hG ΩD (Δ A') μ x +
      Complex.I • SequenceOperators.piF1 hG ΩD (Δ B') μ x := fun μ x => by
    rw [← hΔv, hvAB, map_add, map_smul, map_add, map_smul]
    rfl
  have hB0 : SequenceOperators.piF1 hG ΩD (Δ B') = 0 := by
    funext μ x
    exact herm_decomp_unique (hpres _ hA' hA'P μ x).1 (hpres _ hB' hB'P μ x).1 (hJ μ x).1 (hdec μ x).symm
  have hBz : B' = 0 := by
    have hk : ckern (SequenceOperators.piF1 hG ΩD) Δ B' = 0 := by
      rw [ckern_apply, hB'P, hB0, zero_add, sub_self]
    exact ((Module.End.isUnit_iff _).1 hKG).1 (by rw [hk, map_zero])
  have hvl : ∀ μ x, v μ x ∈ G.lie := by
    rw [hvAB, hBz, smul_zero, add_zero]
    exact hA'
  have hv0 : v ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_zero] at hΔv
    exact hJ0 hΔv.symm
  refine ⟨hΔpos J hJ hJP hJ0, hvl, ?_⟩
  have e : pairForm1 a v J = pairForm1 a (Δ v) v := by
    conv_lhs => rw [← hΔv]
    rw [← CriticalSequence.piF1_symm hG _ _ v (Δ v), hvP, pairForm1_symm]
  rw [e]
  exact hΔpos v hvl hvP hv0

end SFBounds
end CoreLean

end
