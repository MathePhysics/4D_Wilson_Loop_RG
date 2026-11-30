/-
`thm:small-field`(vii) for a Dirichlet domain `Ω_D`, the block inverse: its value on the functions on `𝐁_D`
(`blockInvD_apply`, from the identity of `PsD_eq` and `cinv_eq_of`) and the bound of its kernel (`blockInv_kernel_dir`,
from the kernel of `T̂⁻¹` on `𝐁_D` in `block_inverse`).

* `blockInvD_apply`, `blkL_extB_single_dir`, `blkL_extB_single_out`, `blockInv_kernel_dir`.
-/
import CoreLean.SFDirichletOps
import CoreLean.SFVecBridge

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SequenceOperators CompressedInverse SequenceIndex
  SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity PartitionUnity RegularAverages AxialStraightLattice
  BoxGeometry ConcretePairing SFLocal

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option quotPrecheck false in
set_option hygiene false in
local notation "jj" => (S.toDomSeq).sc

set_option maxHeartbeats 3200000 in
open scoped Classical in
/-- **The block inverse on `𝐁_D`**: `(Q'G'²Q'^*)^{-1}μ = a₀^{-4}π_B Rp unblk T̂⁻¹ blk(extB μ)`. -/
theorem blockInvD_apply [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ)
    (ΩD : Set (Site NF))
    (hU : ∀ μ x Z, piProj hG (Ad (cfgX X μ x) Z) = Ad (cfgX X μ x) (piProj hG Z))
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z,
      piProj hG (Ad (Wf S (cfgX X) y x) Z) = Ad (Wf S (cfgX X) y x) (piProj hG Z))
    (hK : IsUnit (ckern (piD ΩD) (DeltaS S.toDomSeq (cfgX X) (Wf S (cfgX X)))))
    (hT : Function.Bijective (kerLin (kerT S (Subtype.val : BD S ΩD → Site NF) X (Wf S (cfgX X)) ΩD)))
    (μ : BPt S → Matrix (Fin N) (Fin N) ℂ) :
    cinv (piB S hG ΩD) (Mop (Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
        (cfgX X) 1 ΩD) (Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X))
        (QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X))) μ =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 * (((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ •
        piB S hG ΩD (RpL S (unblkL S ΩD (Tinv S X (Wf S (cfgX X)) ΩD (blkL S ΩD (extBL S μ))))) := by
  set W := Wf S (cfgX X)
  set a : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  set π := piF0 hG (Set.univ : Set (Site NF))
  set πF := piFun hG (BPt S)
  set πB := piB S hG ΩD
  set G' := Gp' S.toDomSeq (cfgX X) W ΩD
  have hcomm := DeltaS_comm_pi S hG (cfgX X) W hU hW
  have hπx : ∀ (g : Site NF → Matrix (Fin N) (Fin N) ℂ) x, π g x = piProj hG (g x) := fun g x => by
    simp [π, piF0, Set.indicator_apply]
  have hπ : ∀ f, π (π f) = π f := fun f => piF0_idem hG _ f
  have hπB : ∀ μ, πB (πB μ) = πB μ := fun μ => piB_idem S hG ΩD μ
  have hp0 : piProj hG (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by simpa using proj_smul hG 0 (0 : Matrix (Fin N) (Fin N) ℂ)
  have hGp : ∀ f, Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      (cfgX X) 1 ΩD f = a ^ 2 • π (G' f) := fun f => by
    rw [Gp_eq S hG (cfgX X) ΩD hcomm hK]; rfl
  have hπD : ∀ f, π (piD ΩD f) = piD ΩD (π f) := fun f => by
    funext x
    by_cases hx : x ∈ ΩD <;> simp [piD_apply, hπx, Set.indicator_apply, hx, hp0]
  have hπG : ∀ f, π (G' f) = G' (π f) := fun f => commute_cinv π _ _ hπD hcomm hK f
  have hQ : ∀ f, Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      (cfgX X) f = RpL S (avgL S W f) := fun f => funext fun b => Qpseq_eq S (cfgX X) f b
  have hQs : ∀ μ, QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      (cfgX X) μ = QpL S W (extBL S μ) := fun μ => QpseqStar_eq S (cfgX X) μ
  have hR : ∀ f, RpL S (avgL S W (π f)) = πF (RpL S (avgL S W f)) := fun f => by
    funext b
    obtain ⟨hb, -⟩ := ptOfBP_spec S b
    obtain ⟨hlat, hjk, -⟩ := detB_facts S hb
    simp only [RpL, LinearMap.coe_mk, AddHom.coe_mk, πF, piFun, avgL, avgW]
    rw [proj_smul, proj_sum]
    congr 1
    refine Finset.sum_congr rfl fun o ho => ?_
    rw [hπx, hW _ hb _ (phi_mem (S := S.toDomSeq) _ hjk hlat ho)]
  have hWi : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z,
      piProj hG (Ad (W y x)⁻¹ Z) = Ad (W y x)⁻¹ (piProj hG Z) := fun y hy x hx Z => by
    have h := hW y hy x hx (Ad (W y x)⁻¹ Z)
    rw [← Ad_mul, mul_inv_cancel, BlockAverageTransports.Ad_one] at h
    have h2 := congrArg (Ad (W y x)⁻¹) h
    rw [← Ad_mul, inv_mul_cancel, BlockAverageTransports.Ad_one] at h2
    exact h2.symm
  have hE : ∀ μ, QpL S W (extBL S (πF μ)) = π (QpL S W (extBL S μ)) := fun μ => by
    funext x
    rw [hπx]
    simp only [QpL, LinearMap.coe_mk, AddHom.coe_mk, QpStar, extBL, extB, πF, piFun]
    have hbc := bc_mem_detB S x
    rw [dif_pos hbc, dif_pos hbc, hWi _ hbc _ (mem_blk_bc S x)]
  -- `π_B = 1_{𝐁_D}π_F`
  have hπBF : ∀ μ, πB (πF μ) = πB μ := fun μ => by
    funext b; rw [piB_apply, piB_apply]; split_ifs
    · exact piProj_idem hG _
    · rfl
  -- the source of the fine model and the key identity
  set w : (Site NF → Matrix (Fin N) (Fin N) ℂ) → Site NF → Matrix (Fin N) (Fin N) ℂ :=
    fun f => unblkL S ΩD (Tinv S X W ΩD (blkL S ΩD f)) with hw
  have hF3 : ∀ f, blkL S ΩD (avgL S W (G' (G' (QpL S W (w f))))) = blkL S ΩD f := fun f => by
    have h1 := kerApply_Tinv S X W ΩD hT (blkL S ΩD f)
    rw [kerApply_kerT] at h1
    exact h1
  have hMop : ∀ μ, Mop (Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD)
      (Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X))
      (QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X)) μ =
      (a ^ 2 * a ^ 2) • πF (RpL S (avgL S W (G' (G' (QpL S W (extBL S μ)))))) := fun μ => by
    simp only [Mop, LinearMap.comp_apply, hQs, hGp, hQ, map_smul, smul_smul]
    congr 1
    rw [← hπG (G' (QpL S W (extBL S μ))), hπ, hR]
  have hK1 : ∀ f, πB (Mop (Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD)
      (Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X))
      (QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X)) (πB (RpL S (w f)))) =
      (a ^ 2 * a ^ 2) • πB (RpL S f) := fun f => by
    rw [hMop, map_smul, hπBF]
    congr 1
    -- `extB(π_BRp w) = π(w)` on the blocks, and `w` lives on `𝐁_D`
    have hext : QpL S W (extBL S (πB (RpL S (w f)))) = π (QpL S W (w f)) := by
      have e1 : πB (RpL S (w f)) = πF (RpL S (w f)) := by
        funext b
        rw [piB_apply]
        show _ = piProj hG (w f (ptOfBP S b))
        split_ifs with hb
        · rfl
        · have : w f (ptOfBP S b) = 0 := by
            simp only [w, unblkL, LinearMap.coe_mk, AddHom.coe_mk, extBD, dif_neg hb]
          rw [this, hp0]
      rw [e1, hE, extBL_RpL_unblk]
    rw [hext, ← hπG, ← hπG, hR, hπBF]
    funext b
    rw [piB_apply, piB_apply]
    split_ifs with hb
    · have := congrArg (fun v : L2 (BD S ΩD) (VS N 1) => proj (v.ofLp ⟨ptOfBP S b, hb⟩)) (hF3 f)
      simp only [blkL, proj_emb, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp] at this
      simp only [RpL, LinearMap.coe_mk, AddHom.coe_mk]
      rw [this]
    · rfl
  have hKB := (PsD_eq S hG X ΩD hU hW hK hT).1
  refine cinv_eq_of hπB hKB ?_ ?_
  · rw [map_smul, hπB]
  · rw [map_smul, map_smul, hK1, smul_smul, inv_mul_cancel₀ (by positivity), one_smul, RpL_extBL]


open scoped Classical in
lemma blkL_extB_single_dir (ΩD : Set (Site NF)) (b' : BPt S) (Z : Matrix (Fin N) (Fin N) ℂ)
    (hb'D : ptOfBP S b' ∈ BD S ΩD) :
    blkL S ΩD (extBL S (Pi.single b' Z)) = CoreLean.single ⟨ptOfBP S b', hb'D⟩ (emb (N := N) Z) := by
  obtain ⟨hb', hbb'⟩ := ptOfBP_spec S b'
  refine PiLp.ext fun c => ?_
  have hc : c.1 ∈ detB S.toDomSeq := BD_sub S ΩD c.2
  simp only [blkL, extBL, extB, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, CoreLean.single, dif_pos hc]
  by_cases h : c = ⟨ptOfBP S b', hb'D⟩
  · subst h
    simp only [Pi.single_eq_same]
    congr 1
    rw [show toBP S (ptOfBP S b') hc = b' from hbb', Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h]
    have hne : toBP S c.1 hc ≠ b' := fun he => h (Subtype.ext (by
      rw [← ptOfBP_toBP S c.1 hc, he]))
    rw [Pi.single_eq_of_ne hne]
    ext p; rfl

open scoped Classical in
lemma blkL_extB_single_out (ΩD : Set (Site NF)) (b' : BPt S) (Z : Matrix (Fin N) (Fin N) ℂ)
    (hb'D : ptOfBP S b' ∉ BD S ΩD) : blkL S ΩD (extBL S (Pi.single b' Z)) = 0 := by
  obtain ⟨hb', hbb'⟩ := ptOfBP_spec S b'
  refine PiLp.ext fun c => ?_
  have hc : c.1 ∈ detB S.toDomSeq := BD_sub S ΩD c.2
  simp only [blkL, extBL, extB, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, dif_pos hc]
  have hne : toBP S c.1 hc ≠ b' := fun he => hb'D (by rw [← he, ptOfBP_toBP]; exact c.2)
  rw [Pi.single_eq_of_ne hne]
  ext p; rfl

open scoped Classical in
set_option maxHeartbeats 3200000 in
/-- **`thm:small-field`(vii), the block inverse, for a Dirichlet domain `Ω_D`**: the block inverse on the functions on
`𝐁_D` maps the function `Z` at `b'` to a function whose value at `b` is at most
`a₀^{-4}a_{j(b)}^{-4}(2/γ)e^{-θd(y_b, y_{b'})}|Z|` (`blockInvD_apply`, `block_inverse` on `𝐁_D`). -/
theorem blockInv_kernel_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c) (b b' : SequenceIndex.BPt S)
      (Z : Matrix (Fin N) (Fin N) ℂ),
      hs (CompressedInverse.cinv (piB S hG ΩD)
          (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD)
            (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X))
            (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X)))
          (Pi.single b' Z) b) ≤
        ((SequenceAverages.a0 S) ^ 4)⁻¹ * ((((S.L : ℝ) ^ (4 * jj (ptOfBP S b))) : ℝ)⁻¹ *
          (2 / ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 *
            Real.exp (-(min (1 / 64 * δ) (min (1 / 4 * δ / 2) (((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 * (1 / 4 * δ) /
              (6 * (kappaB S N δ + 1) * ((S.toContSeq).c1 (1 / 2) (1 / 8 * δ) + 1))))) *
              S.dF (ptOfBP S b) (ptOfBP S b')) * hs Z))  := by
  obtain ⟨c, hc, hWG⟩ := Wf_mem_Gc h₀ hh₀ G hGc
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ ΩD H hRMb hRMs4 hsmallT hXc hαc b b' Z => ?_⟩
  subst hSL
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN0)
  have hWc := hWG S rfl hRM hn hGG H.hX H.hα0 hXc hαc
  have hUc := cfgX_mem_Gc S hXc
  have hU : ∀ μ x Z, piProj hG (Ad (cfgX X μ x) Z) = Ad (cfgX X μ x) (piProj hG Z) := fun μ x Z =>
    proj_Ad hG (hUc μ x) Z
  have hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (jj y) y, ∀ Z,
      piProj hG (Ad (Wf S (cfgX X) y x) Z) = Ad (Wf S (cfgX X) y x) (piProj hG Z) := fun y hy x hx Z =>
    proj_Ad hG (hWc y hy x hx) Z
  have hK := H.hK (N := N)
  obtain ⟨hT, hsol⟩ := H.block_inverse hRMb hRMs4 hsmallT
  have hp0 : piProj hG (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by simpa using proj_smul hG 0 (0 : Matrix (Fin N) (Fin N) ℂ)
  have hR0 : 0 ≤ ((SequenceAverages.a0 S) ^ 4)⁻¹ * ((((S.L : ℝ) ^ (4 * jj (ptOfBP S b))) : ℝ)⁻¹ *
      (2 / ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 *
        Real.exp (-(min (1 / 64 * δ) (min (1 / 4 * δ / 2) (((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 * (1 / 4 * δ) /
          (6 * (kappaB S N δ + 1) * ((S.toContSeq).c1 (1 / 2) (1 / 8 * δ) + 1))))) *
          S.dF (ptOfBP S b) (ptOfBP S b')) * hs Z)) := by
    have := hs_nonneg Z; positivity
  rw [blockInvD_apply S hG X ΩD hU hW hK hT]
  simp only [LinearMap.smul_apply, Pi.smul_apply]
  rw [piB_apply]
  by_cases hbD : ptOfBP S b ∈ BD S ΩD
  swap
  · rw [if_neg hbD, smul_zero, hs_zero']; exact hR0
  rw [if_pos hbD]
  by_cases hb'D : ptOfBP S b' ∈ BD S ΩD
  swap
  · rw [blkL_extB_single_out S ΩD b' Z hb'D, map_zero, map_zero]
    simp only [RpL, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, hp0, smul_zero, hs_zero']
    exact hR0
  rw [blkL_extB_single_dir S ΩD b' Z hb'D]
  set u := Tinv S X (Wf S (cfgX X)) ΩD (CoreLean.single ⟨ptOfBP S b', hb'D⟩ (emb (N := N) Z))
  have hTu := kerApply_Tinv S X (Wf S (cfgX X)) ΩD hT (CoreLean.single ⟨ptOfBP S b', hb'D⟩ (emb (N := N) Z))
  have hub := hsol ⟨ptOfBP S b, hbD⟩ ⟨ptOfBP S b', hb'D⟩ u (emb (N := N) Z) hTu
  have hval : RpL S (unblkL S ΩD u) b =
      ((((S.L : ℝ) ^ (4 * jj (ptOfBP S b))) : ℝ) : ℂ)⁻¹ • proj (u.ofLp ⟨ptOfBP S b, hbD⟩) := by
    simp only [RpL, unblkL, LinearMap.coe_mk, AddHom.coe_mk, extBD, dif_pos hbD]
  rw [hval, hs_smul, proj_smul, hs_smul]
  have hproj : hs (piProj hG (proj (u.ofLp ⟨ptOfBP S b, hbD⟩))) ≤ ‖u.ofLp ⟨ptOfBP S b, hbD⟩‖ / Real.sqrt N := by
    refine (hs_proj_le hG _).trans (le_of_eq ?_)
    have := norm_emb (N := N) (proj (u.ofLp ⟨ptOfBP S b, hbD⟩))
    rw [emb_proj] at this
    rw [this]; field_simp
  have hZ : ‖emb (N := N) Z‖ = Real.sqrt N * hs Z := norm_emb Z
  rw [hZ] at hub
  have hn1 : ‖((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 * (((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹‖ =
      ((SequenceAverages.a0 S) ^ 4)⁻¹ := by
    rw [norm_inv, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (SequenceAverages.a0_pos S).le]; ring
  have hn2 : ‖((((S.L : ℝ) ^ (4 * jj (ptOfBP S b))) : ℝ) : ℂ)⁻¹‖ = (((S.L : ℝ) ^ (4 * jj (ptOfBP S b))) : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hn1, hn2]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hproj.trans ?_) (by positivity)) (by positivity)
  rw [div_le_iff₀ hsN]
  calc ‖u.ofLp ⟨ptOfBP S b, hbD⟩‖ ≤ _ := hub
    _ = _ := by ring

end SFBounds
end CoreLean

end
