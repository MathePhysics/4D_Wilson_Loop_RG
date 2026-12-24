/-
`thm:small-field`(i), the positivity of `Q'G'²Q'^*` for a gauge field, on the torus (`𝐔 = e^{iX}` with `X` real,
`𝖺 = 1`): for `μ ≠ 0` with values in `𝔤`, `⟨Q'G'²Q'^*μ, μ⟩ = ⟨G'Q'^*μ, G'Q'^*μ⟩` (`QpseqStar_spec`, `Gp_symm`), and
`w = G'Q'^*μ` is hermitian (`G'` and `Q'^*` commute with `λ ↦ λ^*` when the links and the transports are unitary), so
that `⟨w, w⟩ = a₀⁴Σ_x|w(x)|²`; and `w ≠ 0`, since `G'Q'^*μ = 0` gives `πQ'^*μ = 0`, which at a point `y` of `𝐁` with
`μ(y) ≠ 0` reads `Ad_{W(y, y)}^{-1}πμ(y) = 0`.

* `ntr_self_eq`, `P0_self_eq`: `tr X^*X = |X|²`, `P₀(w, w) = Σ_x|w(x)|²` for a hermitian `w`;
* `bc_of_detB`, `QpStar_cstar`, `piF0_cstar`;
* `Mop_pos_torus`.
-/
module

public import CoreLean.SFSecondFwG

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

omit S in
/-- `tr X^*X = |X|²` (normalised trace). -/
lemma ntr_self_eq (X : Mat) : ntr (Xᴴ * X) = ((hs2 X : ℝ) : ℂ) := by
  have h : ntr (Xᴴ * X) = (((N : ℝ)⁻¹ * ∑ i, ∑ j, Complex.normSq (X j i) : ℝ) : ℂ) := by
    unfold ntr; rw [trace_conjTranspose_mul_self]; push_cast; ring
  rw [h, hs2_eq_sum]

/-- `P₀(w, w) = Σ_x|w(x)|²` for a hermitian `w`. -/
lemma P0_self_eq (w : Site NF → Mat) (hw : cstar w = w) : P0 w w = ((∑ x, hs2 (w x) : ℝ) : ℂ) := by
  rw [P0_apply']
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : (w x)ᴴ = w x := congrFun hw x
  conv_lhs => rw [← hx]
  rw [hx]
  conv_lhs => arg 1; arg 1; rw [← hx]
  exact ntr_self_eq _

/-- A point of `𝐁` is its own block point. -/
lemma bc_of_detB {y : Site NF} (hy : y ∈ detB S.toDomSeq) : bc S.toDomSeq y = y := by
  have hl := (mem_detB_iff_inLat S y).1 hy
  funext ν
  show cen1 S.L ((S.toDomSeq).sc y) (y ν) = y ν
  exact (eq_cen1 S.L_odd ((S.toDomSeq).dvd_N ((S.toDomSeq).sc_le y)) (hl ν)
    (by rw [sub_self, cd_zero]; exact Nat.zero_le _)).symm

/-- `Q'^*` of the fine model commutes with `λ ↦ λ^*` for unitary transports. -/
lemma QpStar_cstar (W : Site NF → Site NF → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hW : ∀ y x, (W y x : Mat) ∈ unitaryGroup (Fin N) ℂ) (μ : Site NF → Mat) :
    cstar (QpStar S W μ) = QpStar S W (cstar μ) := by
  funext x
  simp only [cstar, QpStar]
  have hWi : ((W (bc S.toDomSeq x) x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ).val ∈ unitaryGroup (Fin N) ℂ := by
    rw [inv_coe_unitary (hW _ _), ← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem (hW _ _)
  exact Ad_conjTranspose hWi _

/-- The compression `π` of `0`-forms on the torus commutes with `λ ↦ λ^*`. -/
lemma piF0_cstar [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (f : Site NF → Mat) :
    cstar (SequenceOperators.piF0 hG Set.univ f) = SequenceOperators.piF0 hG Set.univ (cstar f) := by
  funext x
  simp only [cstar, SequenceOperators.piF0, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_apply, Set.mem_univ,
    if_true]
  exact (proj_conjTranspose hG _).symm
/-- **`thm:small-field`(i), `Q'G'²Q'^*` is symmetric and positive definite for a gauge field, on the torus**: for a real
regular field `X` with `α₁L` small and the hypotheses `ScalarHyp` of the fine model, `⟨Q'G'²Q'^*μ, μ⟩` is real and
positive for every nonzero function `μ` on `𝐁` with values in `𝔤` (the symmetry is `SequenceSymmetry.Mop_symm`). -/
theorem Mop_pos_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ RMS)
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ} (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η Set.univ δ)
      (hXr : ∀ μ x, X μ x ∈ G.lie) (hαc : α₁ * S.L < c)
      (μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ), (∀ b, μ b ∈ G.lie) → μ ≠ 0 →
      (SequenceIndex.pairB S N (Mop (SequenceOperators.Gp S hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ)
          (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X))
          (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X))
          μ) μ).im = 0 ∧
      0 < (SequenceIndex.pairB S N (Mop (SequenceOperators.Gp S hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ)
          (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X))
          (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X))
          μ) μ).re := by
  obtain ⟨c, hc, hWu⟩ := Wf_unitary h₀ hh₀ G hGc hN
  obtain ⟨c', hc', hWG⟩ := Wf_mem_Gc h₀ hh₀ G hGc
  refine ⟨min c c', lt_min hc hc', fun S hSL hRM hn hGG X α₁ η δ H hXr hαc μ hμ hμ0 => ?_⟩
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
  have hGp := Gp_eq_Gc S hG hXc Set.univ hWc hK
  have hGsym := Gp_symm S hG (cfgX X) hcomm hK
  have hUG := Gp_exists S hG (cfgX X) hcomm hK
  set a : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  set Gq := SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
    Set.univ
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
    have e : Gq f = (a ^ 2) • π (Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) Set.univ f) := by
      simp only [Gq, hGp, LinearMap.smul_apply, Module.End.mul_apply]
    rw [e]
    funext x
    have h1 := congrFun (piF0_cstar S hG (Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) Set.univ f)) x
    have h2 := Gp'_cstar S.toDomSeq (cfgX X) (Wf S (cfgX X)) Set.univ hUu hWU hK f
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
    have hP : π (Qps μ) = 0 := by
      have := P_T_cinv (SequenceOperators.piF0_idem hG Set.univ) hUG (Qps μ)
      have e0 : SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
          (cinv π (SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1)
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
    have hval := congrFun hP y
    rw [show Qps μ = QpStar S (Wf S (cfgX X)) (extB S μ) from QpseqStar_eq S (cfgX X) μ] at hval
    simp only [π, SequenceOperators.piF0, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_apply, Set.mem_univ, if_true,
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
