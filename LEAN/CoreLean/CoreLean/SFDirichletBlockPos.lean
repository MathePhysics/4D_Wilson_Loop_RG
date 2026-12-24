/-
`thm:small-field`(i) for a Dirichlet domain `Ω_D`, the positivity of `Q'G'_D²Q'^*` for a gauge field on the functions
on `𝐁_D` (`π_Bμ = μ`): the proof of `Mop_pos_torus` with `G'_D`, whose symmetry is that of `SequenceSymmetry` and whose
existence is `Gp_exists_dir`; at a point `y` of `𝐁_D` with `μ(y) ≠ 0` the block of `y` lies in `Ω_D`, so `y ∈ Ω_D`
and `π_DQ'^*μ = 0` reads `Ad_{W(y, y)}^{-1}πμ(y) = 0` as on the torus.

* `Mop_pos_dir`.
-/
module

public import CoreLean.SFPosBlock
public import CoreLean.SFDirichletSymm
public import CoreLean.SFDirichletExist

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SFLocal LocalLaplacian InteriorSchauder
  SmallFieldDecay SmallFieldCoercivity CompressedInverse PartitionUnity RegularAverages
  AxialStraightLattice BoxGeometry ConcretePairing

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option hygiene false in
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
set_option hygiene false in
local notation "jj" => (S.toDomSeq).sc
/-- **`thm:small-field`(i), `Q'G'_D²Q'^*` is positive definite for a gauge field on the functions on `𝐁_D`**: with the
hypotheses of `Mop_pos_torus` for the domain `Ω_D`, for every nonzero `μ` with values in `𝔤` and `π_Bμ = μ`,
`⟨Q'G'_D²Q'^*μ, μ⟩` is real and positive. -/
theorem Mop_pos_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ RMS)
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ} (ΩD : Set (Site NF))
      (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ)
      (hXr : ∀ μ x, X μ x ∈ G.lie) (hαc : α₁ * S.L < c)
      (μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ), (∀ b, μ b ∈ G.lie) → piB S hG ΩD μ = μ → μ ≠ 0 →
      (SequenceIndex.pairB S N (Mop (SequenceOperators.Gp S hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD)
          (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X))
          (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X))
          μ) μ).im = 0 ∧
      0 < (SequenceIndex.pairB S N (Mop (SequenceOperators.Gp S hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD)
          (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X))
          (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X))
          μ) μ).re := by
  obtain ⟨c, hc, hWu⟩ := Wf_unitary h₀ hh₀ G hGc hN
  obtain ⟨c', hc', hWG⟩ := Wf_mem_Gc h₀ hh₀ G hGc
  refine ⟨min c c', lt_min hc hc', fun S hSL hRM hn hGG X α₁ η δ ΩD H hXr hαc μ hμ hμP hμ0 => ?_⟩
  subst hSL
  have hXc : ∀ μ x, X μ x ∈ G.lieC := fun μ x => CoreLean.GaugeGroup.lie_subset_lieC (hXr μ x)
  have hUc := cfgX_mem_Gc S hXc
  have hWc := hWG S rfl hRM hn hGG H.hX H.hα0 hXc (lt_of_lt_of_le hαc (min_le_right _ _))
  have hWU := hWu S rfl hRM hn H.hX H.hα0 hXr (lt_of_lt_of_le hαc (min_le_left _ _))
  have hUu : ∀ μ x, ((cfgX X μ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun μ x => G.unitary _ (RelativeAverage.exp_mem_of_lie G (hXr μ x))
  have hU' : ∀ μ x Z, piProj hG (Ad (cfgX X μ x) Z) = Ad (cfgX X μ x) (piProj hG Z) := fun μ x Z =>
    proj_Ad hG (hUc μ x) Z
  have hW' : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (jj y) y, ∀ Z,
      piProj hG (Ad (Wf S (cfgX X) y x) Z) = Ad (Wf S (cfgX X) y x) (piProj hG Z) := fun y hy x hx Z =>
    proj_Ad hG (hWc y hy x hx) Z
  have hcomm := DeltaS_comm_pi S hG (cfgX X) (Wf S (cfgX X)) hU' hW'
  have hK := H.hK (N := N)
  have hGp := Gp_eq_Gc S hG hXc ΩD hWc hK
  have hUG := Gp_exists_dir S hG (cfgX X) ΩD hcomm hK
  let d : PairConcrete.Data S N := ⟨fun _ => True, fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ), cfgX X, 0, 1, ΩD⟩
  have hGsym : ∀ f g, SequenceOperators.pairForm0 ((SequenceAverages.a0 S : ℝ) : ℂ)
      (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD f) g =
      SequenceOperators.pairForm0 ((SequenceAverages.a0 S : ℝ) : ℂ) f
      (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD g) :=
    fun f g => SequenceSymmetry.Gp_symm S hG d hUG f g
  set a : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  set Gq := SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
  set Qp := SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X)
  set Qps := SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X)
  set π := SequenceOperators.piF0 hG (Set.univ : Set (Site NF))
  -- the pairing
  have hE : SequenceIndex.pairB S N (Mop Gq Qp Qps μ) μ = SequenceOperators.pairForm0 a (Gq (Qps μ)) (Gq (Qps μ)) := by
    show SequenceIndex.pairB S N (Qp (Gq (Gq (Qps μ)))) μ = _
    calc SequenceIndex.pairB S N (Qp (Gq (Gq (Qps μ)))) μ = SequenceIndex.pairB S N μ (Qp (Gq (Gq (Qps μ)))) :=
          wpair_symm _ _ _
      _ = SequenceOperators.pairForm0 a (Qps μ) (Gq (Gq (Qps μ))) := (SequenceOperators.QpseqStar_spec S _ _ _ _ _).symm
      _ = SequenceOperators.pairForm0 a (Gq (Qps μ)) (Gq (Qps μ)) := (hGsym _ _).symm
  -- hermitian values
  have hext : cstar (extB S μ) = extB S μ := by
    funext y
    simp only [cstar, extB]
    split_ifs with hy
    · exact (hμ _).1
    · simp
  have hQs : cstar (Qps μ) = Qps μ := by
    rw [show Qps μ = QpStar S (Wf S (cfgX X)) (extB S μ) from QpseqStar_eq S (cfgX X) μ, QpStar_cstar S _ hWU, hext]
  have hGcs : ∀ f, cstar f = f → cstar (Gq f) = Gq f := fun f hf => by
    have e : Gq f = (a ^ 2) • π (Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) ΩD f) := by
      simp only [Gq, hGp, LinearMap.smul_apply, Module.End.mul_apply]
    rw [e]
    funext x
    have h1 := congrFun (piF0_cstar S hG (Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) ΩD f)) x
    have h2 := Gp'_cstar S.toDomSeq (cfgX X) (Wf S (cfgX X)) ΩD hUu hWU hK f
    rw [hf] at h2
    simp only [cstar, Pi.smul_apply, conjTranspose_smul] at h1 ⊢
    rw [h1, ← h2]
    simp only [a]
    congr 1
    · simp [Complex.conj_ofReal]
  set w := Gq (Qps μ)
  have hw : cstar w = w := hGcs _ hQs
  -- `w ≠ 0`
  have hw0 : w ≠ 0 := by
    intro h0
    have hP : SequenceOperators.piF0 hG ΩD (Qps μ) = 0 := by
      have := P_T_cinv (SequenceOperators.piF0_idem hG ΩD) hUG (Qps μ)
      have e0 : SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
          (cinv (SequenceOperators.piF0 hG ΩD)
            (SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1)
            (Qps μ)) = 0 := by
        show SequenceOperators.DeltaP S _ _ (cfgX X) 1 (Gq (Qps μ)) = 0
        rw [show Gq (Qps μ) = w from rfl, h0, map_zero]
      rw [e0, map_zero] at this
      exact this.symm
    obtain ⟨b, hb⟩ : ∃ b, μ b ≠ 0 := by
      by_contra hcon; push Not at hcon; exact hμ0 (funext hcon)
    obtain ⟨hy, hyb⟩ := ptOfBP_spec S b
    set y := ptOfBP S b
    have hbc := bc_of_detB S hy
    have hyB : y ∈ Blk S.toDomSeq (jj y) y := by
      have := mem_blk_bc S y; rwa [hbc] at this
    -- `μ(b) ≠ 0` and `π_Bμ = μ` put `y` in `𝐁_D`, whose blocks lie in `Ω_D`
    have hyBD : y ∈ BD S ΩD := by
      by_contra hn
      apply hb
      rw [← hμP, piB_apply, if_neg hn]
    have hyD : y ∈ ΩD := ((mem_BD S).1 hyBD).2 y hyB
    have hval := congrFun hP y
    rw [show Qps μ = QpStar S (Wf S (cfgX X)) (extB S μ) from QpseqStar_eq S (cfgX X) μ] at hval
    simp only [SequenceOperators.piF0, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_mem hyD,
      QpStar, hbc, extB, dif_pos hy, hyb, Pi.zero_apply] at hval
    rw [hyb] at hval
    have hWi : (Wf S (cfgX X) y y)⁻¹ ∈ G.complexified := G.complexified.inv_mem (hWc y hy y hyB)
    rw [proj_Ad hG hWi, RelativeAverage.piProj_self hG (CoreLean.GaugeGroup.lie_subset_lieC (hμ b))] at hval
    have : μ b = Ad (Wf S (cfgX X) y y) (Ad (Wf S (cfgX X) y y)⁻¹ (μ b)) := by rw [← Ad_mul, mul_inv_cancel, Ad_one]
    exact hb (by rw [this, hval]; simpa using Ad_smul (Wf S (cfgX X) y y) (0 : ℂ) (0 : Mat))
  -- the value of the pairing
  have hP0 := P0_self_eq S w hw
  have hpos : 0 < ∑ x, hs2 (w x) := by
    obtain ⟨x, hx⟩ : ∃ x, w x ≠ 0 := by
      by_contra hcon; push Not at hcon; exact hw0 (funext hcon)
    have hx2 : 0 < hs2 (w x) := by
      rcases (hs2_nonneg (w x)).lt_or_eq with h | h
      · exact h
      · exfalso; apply hx; apply eq_zero_of_hs; rw [hs, ← h, Real.sqrt_zero]
    exact lt_of_lt_of_le hx2 (Finset.single_le_sum (f := fun x => hs2 (w x)) (fun _ _ => hs2_nonneg _) (mem_univ x))
  rw [hE, pairForm0_eq_P0, hP0]
  have ha0 := SequenceAverages.a0_pos S
  have e : a ^ 4 * ((∑ x, hs2 (w x) : ℝ) : ℂ) = ((SequenceAverages.a0 S ^ 4 * ∑ x, hs2 (w x) : ℝ) : ℂ) := by
    simp only [a]; push_cast; ring
  rw [e, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, mul_pos (by positivity) hpos⟩

end SFBounds
end CoreLean

end
