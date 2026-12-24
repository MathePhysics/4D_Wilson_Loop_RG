/-
`thm:small-field`(i), `Δ_𝖺` and `G` are symmetric and positive definite on the `1`-forms with values in `𝔤`, for a real
small field on the torus (BALABAN_CORE.tex, the conclusion of `lem:sf-vector-decay` and `thm:propagators`(i)).

On the compressed forms `Δ_𝖺 = a₀^{-2}T(𝐔)` (`DeltaA_piF1`), so `⟨Δ_𝖺J, J⟩ = a₀²N^{-1}⟨J, T(𝐔)J⟩_{herm}` is real and
positive for `J ≠ 0` with values in `𝔤` (`TU_pos_torus`). By polarisation and the symmetry of `Δ_𝖺` (`ops_symm_of`),
`⟨Δ_𝖺J, K⟩` is real for `J`, `K` with values in `𝔤`, so that `πΔ_𝖺J` has values in `𝔤` (`lie_of_pair_real`); hence
`GJ` has values in `𝔤` (its imaginary part is in the kernel of the compressed `Δ_𝖺`), and `⟨GJ, J⟩ = ⟨v, Δ_𝖺v⟩` with
`v = GJ ≠ 0` is positive.

* `piF1_lie`, `lie_decomp_unique`, `lie_of_pair_real`;
* `DeltaA_Gs_pos_torus`.
-/
module

public import CoreLean.SFTUReal

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity SFLocal
  SequenceOperators CompressedInverse ConcretePairing PartitionUnity RegularAverages AxialStraightLattice BoxGeometry

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option hygiene false in
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
set_option hygiene false in
local notation "jj" => (S.toDomSeq).sc

lemma piF1_lie [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {J : Form1 N NF} (hJ : ∀ μ x, J μ x ∈ G.lieC) :
    piF1 hG Set.univ J = J := by
  funext μ x
  simp only [piF1, LinearMap.coe_mk, AddHom.coe_mk, bondsOf, Set.mem_univ, and_self, Set.setOf_true,
    Set.indicator_univ]
  exact RelativeAverage.piProj_self hG (hJ μ x)

omit S in
/-- `A + iB = C` with hermitian `A`, `B`, `C` forces `B = 0`. -/
lemma herm_decomp_unique {A B C : Mat} (hA : Aᴴ = A) (hB : Bᴴ = B) (hC : Cᴴ = C) (h : A + Complex.I • B = C) : B = 0 := by
  have h2 := congrArg Matrix.conjTranspose h
  rw [conjTranspose_add, conjTranspose_smul, hA, hB, hC, Complex.star_def, Complex.conj_I, neg_smul] at h2
  have h3 : (2 * Complex.I) • B = 0 := by
    rw [mul_smul, two_smul]
    have := congrArg₂ (· - ·) h h2
    simp only [add_sub_add_left_eq_sub, sub_self, sub_neg_eq_add] at this
    exact this
  exact (smul_eq_zero.1 h3).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)

/-- **A form with values in `𝔤^c` whose pairings with the forms with values in `𝔤` are real has values in `𝔤`.** -/
lemma lie_of_pair_real [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {Y : Form1 N NF}
    (hY : ∀ μ x, Y μ x ∈ G.lieC) (hre : ∀ K : Form1 N NF, (∀ μ x, K μ x ∈ G.lie) →
      (pairForm1 ((SequenceAverages.a0 S : ℝ) : ℂ) Y K).im = 0) : ∀ μ x, Y μ x ∈ G.lie := by
  choose A hA B hB hAB _ _ using fun μ x => RelativeAverage.lieC_parts (hY μ x)
  have hBK := hre B hB
  rw [pairForm1_eq_pair1] at hBK
  have ha4 : (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 4) = ((SequenceAverages.a0 S ^ 4 : ℝ) : ℂ) := by push_cast; ring
  rw [ha4, Complex.im_ofReal_mul] at hBK
  have hpos : (0 : ℝ) < SequenceAverages.a0 S ^ 4 := by have := SequenceAverages.a0_pos S; positivity
  have hsum : (pair1 1 Y B).im = ∑ μ, ∑ x, hs2 (B μ x) := by
    unfold pair1 pair0
    simp only [one_pow, one_mul, Complex.im_sum]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun x _ => ?_
    rw [hAB μ x, add_mul, ntr_add', Complex.add_im, ntr_herm_im (hA μ x).1 (hB μ x).1, zero_add, smul_mul_assoc,
      ntr_smul, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
    conv_lhs => arg 1; arg 1; arg 1; rw [← (hB μ x).1]
    rw [ntr_self_eq, Complex.ofReal_re]
  have h0 : ∑ μ, ∑ x, hs2 (B μ x) = 0 := by
    rw [← hsum]
    rcases mul_eq_zero.1 hBK with h | h
    · exact absurd h hpos.ne'
    · exact h
  have hB0 : ∀ μ x, B μ x = 0 := fun μ x => by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun μ _ => Finset.sum_nonneg fun x _ => hs2_nonneg (B μ x))).1 h0 μ
      (mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hs2_nonneg (B μ x))).1 h1 x (mem_univ _)
    apply eq_zero_of_hs; rw [hs, h2, Real.sqrt_zero]
  intro μ x
  rw [hAB μ x, hB0 μ x, smul_zero, add_zero]
  exact hA μ x
/-- **`thm:small-field`(i), `Δ_𝖺` and `G` are symmetric and positive definite for a gauge field, on the torus**: with the
hypotheses of `Gs_bounds_torus` and `X` with values in `𝔤`, for every nonzero `1`-form `J` with values in `𝔤`,
`⟨Δ_𝖺J, J⟩` and `⟨GJ, J⟩` are real and positive, and `G` maps the forms with values in `𝔤` to such forms (the symmetry
is `ops_symm_of`, `Gs_symm_of`). -/
theorem DeltaA_Gs_pos_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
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
      (∀ μ x, X μ x ∈ G.lie) → ∀ J : Fin 4 → Site NF → Mat, (∀ μ x, J μ x ∈ G.lie) → J ≠ 0 →
        ((pairForm1 ((SequenceAverages.a0 S : ℝ) : ℂ) (DeltaA S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha J) J).im = 0 ∧
          0 < (pairForm1 ((SequenceAverages.a0 S : ℝ) : ℂ) (DeltaA S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha J) J).re) ∧
        (∀ μ x, Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha J μ x ∈ G.lie) ∧
        ((pairForm1 ((SequenceAverages.a0 S : ℝ) : ℂ) (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha J) J).im = 0 ∧
          0 < (pairForm1 ((SequenceAverages.a0 S : ℝ) : ℂ) (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha J) J).re) := by
  obtain ⟨cT, Ko, C, Ko', C', hcT, hKo, hC, hTU⟩ := TU_pos_torus h₀ hh₀ G hGc hG hN
  obtain ⟨cW, hcW, hWG⟩ := Wf_mem_Gc h₀ hh₀ G hGc
  refine ⟨min cT cW, Ko, C, Ko', C', lt_min hcT hcW, hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ H hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  intro hXr
  obtain ⟨hUu, hpos⟩ := hTU S rfl hRM2' hRM18 hRM11 hR1' hn hGG H hsmallTb hXc (lt_of_lt_of_le hαc (min_le_left _ _)) (hKαc.trans (min_le_left _ _)) (hKαc'.trans (min_le_left _ _)) hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0
  have hUc := cfgX_mem_Gc S hXc
  have hWc := hWG S rfl hRM2' hn hGG H.hX H.hα0 hXc (lt_of_lt_of_le hαc (min_le_right _ _))
  have hW' : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (jj y) y, ∀ Z,
      piProj hG (Ad (Wf S (cfgX X) y x) Z) = Ad (Wf S (cfgX X) y x) (piProj hG Z) := fun y hy x hx Z =>
    proj_Ad hG (hWc y hy x hx) Z
  have hK := H.hK (N := N)
  have hT := (H.block_inverse hRMb hRMs4 hsmallTb).1
  have hM := Mc_isUnit S X (Wf S (cfgX X)) hT
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set a : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  have ha0 := SequenceAverages.a0_pos S
  set Δ := DeltaA S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
  have hΔ : ∀ A, (∀ μ x, A μ x ∈ G.lieC) → Δ A = (a ^ 2)⁻¹ • TU S hG X (Wf S (cfgX X)) (QOpc S X) A := fun A hA => by
    have := DeltaA_piF1 S hG X hUc hW' hK hT hM ha A
    rwa [piF1_lie S hG hA] at this
  -- `Δ_𝖺` on the forms with values in `𝔤`
  have hΔpos : ∀ J, (∀ μ x, J μ x ∈ G.lie) → J ≠ 0 →
      (pairForm1 a (Δ J) J).im = 0 ∧ 0 < (pairForm1 a (Δ J) J).re := by
    intro J hJ hJ0
    have hJc : ∀ μ x, J μ x ∈ G.lieC := fun μ x => CoreLean.GaugeGroup.lie_subset_lieC (hJ μ x)
    have hJh : ∀ μ x, (J μ x)ᴴ = J μ x := fun μ x => (hJ μ x).1
    obtain ⟨him, hre⟩ := hpos hXr J hJ hJ0
    have e : pairForm1 a (Δ J) J = ((SequenceAverages.a0 S ^ 2 / N : ℝ) : ℂ) * pair1V S J (TU S hG X (Wf S (cfgX X)) (QOpc S X) J) := by
      rw [hΔ J hJc, map_smul, LinearMap.smul_apply, smul_eq_mul, pairForm1_eq_pair1, pair1_comm' 1 _ J,
        pair1V_eq_pair1 S hJh]
      simp only [a]; push_cast; field_simp
    rw [e, Complex.im_ofReal_mul, Complex.re_ofReal_mul, him, mul_zero]
    exact ⟨rfl, mul_pos (by positivity) hre⟩
  -- the symmetry, and the reality of the pairings by polarisation
  have hsym := (ops_symm_of S hG X hUc hW' hK hT hM).2.2
  have hq : ∀ Z, (∀ μ x, Z μ x ∈ G.lie) → (pairForm1 a (Δ Z) Z).im = 0 := fun Z hZ => by
    by_cases hZ0 : Z = 0
    · rw [hZ0, map_zero]; simp
    · exact (hΔpos Z hZ hZ0).1
  have hbil : ∀ J K, (∀ μ x, J μ x ∈ G.lie) → (∀ μ x, K μ x ∈ G.lie) → (pairForm1 a (Δ J) K).im = 0 := by
    intro J K hJ hK'
    have hJc : ∀ μ x, J μ x ∈ G.lieC := fun μ x => CoreLean.GaugeGroup.lie_subset_lieC (hJ μ x)
    have hKc : ∀ μ x, K μ x ∈ G.lieC := fun μ x => CoreLean.GaugeGroup.lie_subset_lieC (hK' μ x)
    have h1 := hq (J + K) (fun μ x => hG.add_mem _ (hJ μ x) _ (hK' μ x))
    have h2 := hq J hJ
    have h3 := hq K hK'
    have hs : pairForm1 a (Δ K) J = pairForm1 a (Δ J) K := by
      rw [hsym K J (piF1_lie S hG hKc) (piF1_lie S hG hJc), pairForm1_symm]
    simp only [map_add, LinearMap.add_apply] at h1
    rw [hs] at h1
    simp only [Complex.add_im] at h1
    linarith
  have hpres : ∀ J, (∀ μ x, J μ x ∈ G.lie) → ∀ μ x, piF1 hG Set.univ (Δ J) μ x ∈ G.lie := fun J hJ =>
    lie_of_pair_real S hG (fun μ x => QLieC.piF1_mem hG _ _ μ x) fun K hK => by
      rw [CriticalSequence.piF1_symm hG _ _ (Δ J) K,
        piF1_lie S hG (fun μ x => CoreLean.GaugeGroup.lie_subset_lieC (hK μ x))]
      exact hbil J K hJ hK
  -- `G`
  have hKG : IsUnit (ckern (piF1 hG Set.univ) Δ) := Gs_exists S hG X hUc hW' hK hT hM ha hUu
  have hP := piF1_idem hG (Set.univ : Set (Site NF))
  intro J hJ hJ0
  have hJc : ∀ μ x, J μ x ∈ G.lieC := fun μ x => CoreLean.GaugeGroup.lie_subset_lieC (hJ μ x)
  set v := Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha J
  have hv : v = cinv (piF1 hG Set.univ) Δ J := rfl
  have hvP : piF1 hG Set.univ v = v := by rw [hv]; exact P_cinv hP J
  have hΔv : piF1 hG Set.univ (Δ v) = J := by rw [hv, P_T_cinv hP hKG, piF1_lie S hG hJc]
  have hvc : ∀ μ x, v μ x ∈ G.lieC := fun μ x => by rw [← hvP]; exact QLieC.piF1_mem hG _ _ μ x
  choose A hA B hB hAB _ _ using fun μ x => RelativeAverage.lieC_parts (hvc μ x)
  have hvAB : v = (fun μ x => A μ x) + Complex.I • (fun μ x => B μ x) := by
    funext μ x; simp only [Pi.add_apply, Pi.smul_apply]; exact hAB μ x
  have hBc : ∀ μ x, B μ x ∈ G.lieC := fun μ x => CoreLean.GaugeGroup.lie_subset_lieC (hB μ x)
  have hdec : ∀ μ x, J μ x = piF1 hG Set.univ (Δ (fun μ x => A μ x)) μ x +
      Complex.I • piF1 hG Set.univ (Δ (fun μ x => B μ x)) μ x := fun μ x => by
    rw [← hΔv, hvAB, map_add, map_smul, map_add, map_smul]
    rfl
  have hB0 : piF1 hG Set.univ (Δ (fun μ x => B μ x)) = 0 := by
    funext μ x
    exact herm_decomp_unique (hpres _ hA μ x).1 (hpres _ hB μ x).1 (hJ μ x).1 (hdec μ x).symm
  have hBz : (fun μ x => B μ x) = 0 := by
    have hk : ckern (piF1 hG Set.univ) Δ (fun μ x => B μ x) = 0 := by
      rw [ckern_apply, piF1_lie S hG hBc, hB0, zero_add, sub_self]
    exact ((Module.End.isUnit_iff _).1 hKG).1 (by rw [hk, map_zero])
  have hvl : ∀ μ x, v μ x ∈ G.lie := fun μ x => by
    rw [hAB μ x, show B μ x = 0 from congrFun (congrFun hBz μ) x, smul_zero, add_zero]
    exact hA μ x
  have hv0 : v ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_zero] at hΔv
    exact hJ0 hΔv.symm
  refine ⟨hΔpos J hJ hJ0, hvl, ?_⟩
  have e : pairForm1 a v J = pairForm1 a (Δ v) v := by
    conv_lhs => rw [← hΔv]
    rw [← CriticalSequence.piF1_symm hG _ _ v (Δ v), hvP, pairForm1_symm]
  rw [e]
  exact hΔpos v hvl hv0

end SFBounds
end CoreLean

end
