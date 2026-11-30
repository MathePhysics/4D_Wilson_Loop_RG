/-
`def:operators`(iii) of BALABAN_CORE.tex for a Dirichlet domain `Ω_D`: the block operator `Q'G'²Q'^*` is inverted on
the functions on `𝐁_D`, the points of `𝐁` whose blocks lie in `Ω_D` (`thm:small-field`(i), proof: for a wide domain
these are the points of `𝐁` in `Ω_D`). The operators `P`, `R`, `Δ_𝖺`, `G` with this compression; for `Ω_D = 𝕋` they are
`Ps`, `Rs`, `DeltaA`, `Gs` of `SequenceOperators`.

* `piB`, `piB_univ`;
* `PsD`, `RsD`, `DeltaAD`, `GsD`, `blockInvD`, and `PsD_univ`, `RsD_univ`, `DeltaAD_univ`, `GsD_univ`;
* `cinv_eq_of`, `ckern_isUnit_of`, `PsD_eq` (bridge (B3) for the projection with the domain `Ω_D`);
* `piF1_D0L_mask`, `GsD_eq` (bridge (B3) for `G` with the domain `Ω_D`), `ops_bridge_dir`.
-/
import CoreLean.SFProjBridge
import CoreLean.SFDirichletConj
import CoreLean.SFVecBridge
import CoreLean.SFDirichletVec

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
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option quotPrecheck false in
set_option hygiene false in
local notation "jj" => (S.toDomSeq).sc

open Classical in
/-- **The compression onto the functions on `𝐁_D`** with values in `𝔤^c`. -/
def piB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (ΩD : Set (Site NF)) : Module.End ℂ (BPt S → Mat) where
  toFun f y := if ptOfBP S y ∈ BD S ΩD then piProj hG (f y) else 0
  map_add' f g := by
    funext y
    by_cases hy : ptOfBP S y ∈ BD S ΩD <;> simp [hy, proj_add]
  map_smul' c f := by
    funext y
    by_cases hy : ptOfBP S y ∈ BD S ΩD <;> simp [hy, proj_smul]

/-- For the torus `𝐁_D = 𝐁`. -/
theorem piB_univ [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) : piB S hG Set.univ = piFun hG (BPt S) := by
  refine LinearMap.ext fun f => funext fun y => ?_
  obtain ⟨hb, -⟩ := ptOfBP_spec S y
  have hy : ptOfBP S y ∈ BD S Set.univ := (mem_BD S).2 ⟨hb, fun _ _ => Set.mem_univ _⟩
  simp [piB, piFun, hy]

/-- **`P_D = G'Q'^*(Q'G'^2Q'^*)^{-1}Q'G'`** with the inverse compressed on `𝐁_D`. -/
def PsD [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (inN : GLN → Prop) (log : GLN → Mat)
    (U : Config N NF) (aa : ℝ) (ΩD : Set (Site NF)) : Module.End ℂ (Site NF → Mat) :=
  Xop (piB S hG ΩD) (Gp S hG inN log U aa ΩD) (Qpseq S inN log U) (QpseqStar S inN log U)

/-- **`R_D = I - P_D`**. -/
def RsD [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (inN : GLN → Prop) (log : GLN → Mat)
    (U : Config N NF) (aa : ℝ) (ΩD : Set (Site NF)) : Module.End ℂ (Site NF → Mat) :=
  Rop (piF0 hG ΩD) (piB S hG ΩD) (Gp S hG inN log U aa ΩD) (Qpseq S inN log U) (QpseqStar S inN log U)

/-- **`Δ_{𝖺,D} = Δ(U) + DR_DD^* + Q^*𝖺Q`** on `1`-forms. -/
def DeltaAD [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (inN : GLN → Prop) (log : GLN → Mat)
    (U : Config N NF) (aa : ℝ) (ΩD : Set (Site NF)) (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0) :
    Module.End ℂ (Form1 N NF) :=
  hessLin ((SequenceAverages.a0 S : ℝ) : ℂ) hG ha U +
    D0L ((SequenceAverages.a0 S : ℝ) : ℂ) U ∘ₗ RsD S hG inN log U aa ΩD ∘ₗ Ds1L ((SequenceAverages.a0 S : ℝ) : ℂ) U +
    SequenceAverages.constraintOp S inN log U (aa : ℂ)

/-- **`G_D = (Δ_{𝖺,D})^{-1}`** on the compressed `1`-forms. -/
def GsD [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (inN : GLN → Prop) (log : GLN → Mat)
    (U : Config N NF) (aa : ℝ) (ΩD : Set (Site NF)) (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0) :
    Module.End ℂ (Form1 N NF) :=
  cinv (piF1 hG ΩD) (DeltaAD S hG inN log U aa ΩD ha)

/-- **The block inverse `(Q'G'²Q'^*)^{-1}` on the functions on `𝐁_D`**. -/
def blockInvD [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (inN : GLN → Prop) (log : GLN → Mat)
    (U : Config N NF) (aa : ℝ) (ΩD : Set (Site NF)) : Module.End ℂ (BPt S → Mat) :=
  cinv (piB S hG ΩD) (Mop (Gp S hG inN log U aa ΩD) (Qpseq S inN log U) (QpseqStar S inN log U))

theorem PsD_univ [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (inN : GLN → Prop) (log : GLN → Mat)
    (U : Config N NF) (aa : ℝ) : PsD S hG inN log U aa Set.univ = Ps S hG inN log U aa Set.univ := by
  unfold PsD Ps; rw [piB_univ]

theorem RsD_univ [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (inN : GLN → Prop) (log : GLN → Mat)
    (U : Config N NF) (aa : ℝ) : RsD S hG inN log U aa Set.univ = Rs S hG inN log U aa Set.univ := by
  unfold RsD Rs; rw [piB_univ]

theorem DeltaAD_univ [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (inN : GLN → Prop) (log : GLN → Mat)
    (U : Config N NF) (aa : ℝ) (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0) :
    DeltaAD S hG inN log U aa Set.univ ha = DeltaA S hG inN log U aa Set.univ ha := by
  unfold DeltaAD DeltaA; rw [RsD_univ]

theorem GsD_univ [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (inN : GLN → Prop) (log : GLN → Mat)
    (U : Config N NF) (aa : ℝ) (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0) :
    GsD S hG inN log U aa Set.univ ha = Gs S hG inN log U aa Set.univ ha := by
  unfold GsD Gs; rw [DeltaAD_univ]

theorem blockInvD_univ [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (inN : GLN → Prop) (log : GLN → Mat)
    (U : Config N NF) (aa : ℝ) :
    blockInvD S hG inN log U aa Set.univ =
      cinv (piFun hG (BPt S)) (Mop (Gp S hG inN log U aa Set.univ) (Qpseq S inN log U) (QpseqStar S inN log U)) := by
  unfold blockInvD; rw [piB_univ]

/-! ### The projection of the concrete layer and of the fine model -/

/-- **The compressed inverse is characterised by the compressed equation**: if `ckern P T` is a unit, `Py = y` and
`P(Ty) = Px`, then `cinv P T x = y`. -/
lemma cinv_eq_of {V : Type*} [AddCommGroup V] [Module ℂ V] {P T : Module.End ℂ V} (hP : ∀ x, P (P x) = P x)
    (hK : IsUnit (ckern P T)) {x y : V} (hy : P y = y) (hTy : P (T y) = P x) : cinv P T x = y := by
  rw [← cinv_P hP, ← hTy, cinv_P hP, ← hy, cinv_T_P hP hK, hy]

/-- A surjective compressed kernel on a space of finite dimension is a unit. -/
lemma ckern_isUnit_of {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {P T : Module.End ℂ V}
    (hP : ∀ x, P (P x) = P x) (hs : ∀ x, ∃ y, P y = y ∧ P (T y) = P x) : IsUnit (ckern P T) := by
  have hsurj : Function.Surjective (ckern P T) := fun x => by
    obtain ⟨y, hy, hTy⟩ := hs x
    refine ⟨y + (x - P x), ?_⟩
    have hz : P (y + (x - P x)) = y := by rw [map_add, map_sub, hP, sub_self, add_zero, hy]
    rw [ckern_apply, hz, hTy]
    abel
  exact (Module.End.isUnit_iff _).2 ⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩

lemma piB_apply [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (ΩD : Set (Site NF)) (μ : BPt S → Mat) (b : BPt S) :
    piB S hG ΩD μ b = if ptOfBP S b ∈ BD S ΩD then piProj hG (μ b) else 0 := rfl

lemma piB_idem [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (ΩD : Set (Site NF)) (μ : BPt S → Mat) :
    piB S hG ΩD (piB S hG ΩD μ) = piB S hG ΩD μ := by
  funext b
  rw [piB_apply, piB_apply]
  split_ifs with h
  · exact piProj_idem hG _
  · rfl

open scoped Classical in
/-- The block form of a function which vanishes outside `𝐁_D` is supported on `𝐁`, and `extB` of its restriction is
the function. -/
lemma extBL_RpL_unblk (ΩD : Set (Site NF)) (u : L2 (BD S ΩD) (VS N 1)) :
    extBL S (RpL S (unblkL S ΩD u)) = unblkL S ΩD u := by
  funext y
  simp only [extBL, extB, RpL, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hy : y ∈ detB S.toDomSeq
  · rw [dif_pos hy, ptOfBP_toBP]
  · rw [dif_neg hy]
    have hyD : y ∉ BD S ΩD := fun h => hy ((BD_sub S ΩD) h)
    simp only [unblkL, LinearMap.coe_mk, AddHom.coe_mk, extBD, dif_neg hyD]

set_option maxHeartbeats 3200000 in
open scoped Classical in
/-- **`P_D = πP_fine` for a Dirichlet domain** (bridge (B3) for the projection): at `𝐔 = e^{iX}`, `𝖺 = 1`, if the maps
`Ad` of the links and of the transports commute with `π`, and the compressed kernel of `Δ'_𝖺(𝐔)` on `Ω_D` and `T̂` on
`𝐁_D` are invertible, then the compressed kernel of `Q'G'²Q'^*` on the functions on `𝐁_D` is invertible and `P_D` of
the concrete layer is `π` after `Pop` of the fine model with the domain `Ω_D`. -/
theorem PsD_eq [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ)
    (ΩD : Set (Site NF))
    (hU : ∀ μ x Z, piProj hG (Ad (cfgX X μ x) Z) = Ad (cfgX X μ x) (piProj hG Z))
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z,
      piProj hG (Ad (Wf S (cfgX X) y x) Z) = Ad (Wf S (cfgX X) y x) (piProj hG Z))
    (hK : IsUnit (ckern (piD ΩD) (DeltaS S.toDomSeq (cfgX X) (Wf S (cfgX X)))))
    (hT : Function.Bijective (kerLin (kerT S (Subtype.val : BD S ΩD → Site NF) X (Wf S (cfgX X)) ΩD))) :
    IsUnit (ckern (piB S hG ΩD) (Mop (Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
        (cfgX X) 1 ΩD) (Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X))
        (QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X)))) ∧
      PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD =
        piF0 hG Set.univ * Pop S X (Wf S (cfgX X)) ΩD := by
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
  -- the compressed kernel is a unit
  have hKB : IsUnit (ckern πB (Mop (Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      (cfgX X) 1 ΩD) (Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X))
      (QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X)))) := by
    refine ckern_isUnit_of hπB fun μ => ⟨(a ^ 2 * a ^ 2)⁻¹ • πB (RpL S (w (extBL S μ))), ?_, ?_⟩
    · rw [map_smul, hπB]
    · rw [map_smul, map_smul, hK1, smul_smul, inv_mul_cancel₀ (by positivity), one_smul, RpL_extBL]
  refine ⟨hKB, LinearMap.ext fun ν => ?_⟩
  -- the block inverse at `Q'G'ν`
  set g := avgL S W (G' ν)
  have hsrc : Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X)
      (Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ν) =
      a ^ 2 • πF (RpL S g) := by
    rw [hGp, map_smul, hQ, hR]
  have hcinv : cinv πB (Mop (Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD)
      (Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X))
      (QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X)))
      (Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X)
        (Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ν)) =
      (a ^ 2)⁻¹ • πB (RpL S (w g)) := by
    refine cinv_eq_of hπB hKB ?_ ?_
    · rw [map_smul, hπB]
    · rw [map_smul, map_smul, hK1, hsrc, map_smul, hπBF, smul_smul]
      congr 1
      field_simp
  -- `P_Dν = G'Q'^*(…)`
  rw [PsD, Xop_apply, hcinv]
  simp only [hQs, hGp, map_smul, smul_smul, Module.End.mul_apply]
  have hext : QpL S W (extBL S (πB (RpL S (w g)))) = π (QpL S W (w g)) := by
    have e1 : πB (RpL S (w g)) = πF (RpL S (w g)) := by
      funext b
      rw [piB_apply]
      show _ = piProj hG (w g (ptOfBP S b))
      split_ifs with hb
      · rfl
      · have : w g (ptOfBP S b) = 0 := by
          simp only [w, unblkL, LinearMap.coe_mk, AddHom.coe_mk, extBD, dif_neg hb]
        rw [this, hp0]
    rw [e1, hE, extBL_RpL_unblk]
  rw [hext, ← hπG, hπ]
  have hs : a ^ 2 * (a ^ 2)⁻¹ = 1 := by field_simp
  rw [hs, one_smul]
  rfl

/-! ### The operator `G_D` of the concrete layer and of the fine model -/

/-- **Under `π_D`, `D_𝐔` sees the values of a `0`-form in `Ω_D` and in `𝔤^c` only**: for `Ω_D ⊂ Ω'` and links in
`G^c`, `π_DD_𝐔(π_{Ω'}g) = π_DD_𝐔g`. -/
lemma piF1_D0L_mask [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N NF)
    (hU : ∀ μ x, U μ x ∈ G.complexified) {ΩD Ω' : Set (Site NF)} (hΩ : ΩD ⊆ Ω') (g : Site NF → Mat) :
    piF1 hG ΩD (D0L 1 U (piF0 hG Ω' g)) = piF1 hG ΩD (D0L 1 U g) := by
  funext μ x
  by_cases hx : x ∈ bondsOf ΩD μ
  · obtain ⟨hx1, hx2⟩ := hx
    simp only [piF1, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_mem (show x ∈ bondsOf ΩD μ from ⟨hx1, hx2⟩)]
    have hagree : Dfw 1 U μ (piF0 hG Ω' g) x = Dfw 1 U μ (piF0 hG Set.univ g) x := by
      simp only [Dfw, piF0, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_mem (hΩ hx1),
        Set.indicator_of_mem (hΩ hx2), Set.indicator_of_mem (Set.mem_univ _)]
    have e1 : D0L 1 U (piF0 hG Ω' g) μ x = Dfw 1 U μ (piF0 hG Ω' g) x := by simp [D0L_apply, D0]
    have e2 : D0L 1 U g μ x = Dfw 1 U μ g x := by simp [D0L_apply, D0]
    rw [e1, e2, hagree, Dfw_comm_pi S hG U hU μ g x, piProj_idem]
  · simp only [piF1, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_notMem hx]

set_option maxHeartbeats 3200000 in
/-- **`G_D = a₀²cinv π_DT_D(𝐔)`** (bridge (B3) for `G` with the domain `Ω_D`, `𝖺 = 1`): with the hypotheses of `PsD_eq`
and links in `G^c`, `π_DΔ_{𝖺,D}π_D = a₀^{-2}π_DT_D(𝐔)π_D` (the projection term by `PsD_eq` and `piF1_D0L_mask`), so the
compressed inverses agree up to `a₀²`. -/
theorem GsD_eq [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ)
    (ΩD : Set (Site NF)) (hUc : ∀ μ x, cfgX X μ x ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z,
      piProj hG (Ad (Wf S (cfgX X) y x) Z) = Ad (Wf S (cfgX X) y x) (piProj hG Z))
    (hK : IsUnit (ckern (piD ΩD) (DeltaS S.toDomSeq (cfgX X) (Wf S (cfgX X)))))
    (hT : Function.Bijective (kerLin (kerT S (Subtype.val : BD S ΩD → Site NF) X (Wf S (cfgX X)) ΩD)))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0) :
    GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X)) := by
  set a : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  have hU : ∀ μ x Z, piProj hG (Ad (cfgX X μ x) Z) = Ad (cfgX X μ x) (piProj hG Z) := fun μ x Z =>
    proj_Ad hG (hUc μ x) Z
  have hPs := (PsD_eq S hG X ΩD hU hW hK hT).2
  set π₁ := piF1 hG ΩD
  set PD := Pop S X (Wf S (cfgX X)) ΩD
  have hRs : ∀ f, RsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD f =
      piF0 hG ΩD f - piF0 hG Set.univ (PD f) := fun f => by
    show piF0 hG ΩD f - PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD f = _
    rw [hPs]; rfl
  have hkey : ∀ A, π₁ (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
      (π₁ A)) = π₁ ((a ^ 2)⁻¹ • TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X) (π₁ A)) := fun A => by
    set B := π₁ A
    set f := Ds1L 1 (cfgX X) B
    have hD : DeltaAD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha B =
        hessLin a hG ha (cfgX X) B + D0L a (cfgX X) (RsD S hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Ds1L a (cfgX X) B)) +
        SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X)
          ((1 : ℝ) : ℂ) B := rfl
    have hTU : TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X) B =
        hessLin 1 hG (one_ne_zero : (1 : ℂ) ≠ 0) (cfgX X) B + D0L 1 (cfgX X) ((1 - PD) f) +
          QOpc S X B := rfl
    rw [hD, hTU, hessLin_scale hG ha (one_ne_zero : (1 : ℂ) ≠ 0), D0L_scale, Ds1L_scale]
    simp only [LinearMap.smul_apply, map_smul, map_add, smul_add]
    -- the projection terms
    have hP1 : π₁ (D0L 1 (cfgX X) (RsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
        (cfgX X) 1 ΩD f)) = π₁ (D0L 1 (cfgX X) ((1 - PD) f)) := by
      rw [hRs, map_sub, map_sub, piF1_D0L_mask S hG (cfgX X) hUc le_rfl,
        piF1_D0L_mask S hG (cfgX X) hUc (Set.subset_univ _), LinearMap.sub_apply, Module.End.one_apply, map_sub,
        map_sub]
    rw [hP1]
    simp only [QOpc, LinearMap.smul_apply, map_smul, smul_smul]
    congr 1
    · congr 1
      rw [← pow_two, inv_pow]
    · have ha2 : (a ^ 2)⁻¹ * (a ^ 2 * (((1 : ℝ) : ℂ))⁻¹) = 1 := by field_simp; simp
      rw [ha2, one_smul]
  have hk : ckern π₁ (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha) =
      ckern π₁ ((a ^ 2)⁻¹ • TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X)) := by
    refine LinearMap.ext fun x => ?_
    simp only [ckern_apply]
    rw [hkey]; rfl
  have hP : ∀ x : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ, π₁ (π₁ x) = π₁ x := fun x => piF1_idem hG _ x
  have ha2 : (a ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 ha)
  unfold GsD
  rw [show cinv π₁ (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha) =
      cinv π₁ ((a ^ 2)⁻¹ • TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X)) by unfold cinv; rw [hk],
    cinv_smul _ _ hP ha2, inv_inv]

set_option maxHeartbeats 3200000 in
/-- **(Dirichlet domain `Ω_D`)** The operators of the concrete layer at a small field, on the torus** (bridges (B2), (B3), `𝖺 = 1`): there is
`c > 0` such that for a regular field `X` with values in `𝔤^c`, `α₁L < c`, `G ⊂ G^c`, and the hypotheses `ScalarHyp`
of the fine model at the transports `W_𝐔` with the smallness of `block_inverse`,
`G' = a₀²πGp'(𝐔, W_𝐔)`, `P = πPop`, and `G = a₀²cinv π₁T(𝐔)` with `Q_𝖺 = a₀²Q^*𝖺Q`. -/
theorem ops_bridge_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ)
      (_hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c) (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0),
      SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD =
          (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) •
            (SequenceOperators.piF0 hG Set.univ * Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) ΩD) ∧
        IsUnit (ckern (piB S hG ΩD) (Mop (Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
          (cfgX X) 1 ΩD) (Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X))
          (QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X)))) ∧
        PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
            ΩD = SequenceOperators.piF0 hG Set.univ * Pop S X (Wf S (cfgX X)) ΩD ∧
        GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
            ΩD ha = ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) •
          CompressedInverse.cinv (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X)) := by
  obtain ⟨c, hc, hWG⟩ := Wf_mem_Gc h₀ hh₀ G hGc
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ ΩD H _ hRMb hRMs4 hsmallT hXc hαc ha => ?_⟩
  subst hSL
  have hWc := hWG S rfl hRM hn hGG H.hX H.hα0 hXc hαc
  have hUc := cfgX_mem_Gc S hXc
  have hU : ∀ μ x Z, piProj hG (Ad (cfgX X μ x) Z) = Ad (cfgX X μ x) (piProj hG Z) := fun μ x Z =>
    proj_Ad hG (hUc μ x) Z
  have hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (jj y) y, ∀ Z,
      piProj hG (Ad (Wf S (cfgX X) y x) Z) = Ad (Wf S (cfgX X) y x) (piProj hG Z) := fun y hy x hx Z =>
    proj_Ad hG (hWc y hy x hx) Z
  have hK := H.hK (N := N)
  have hT := (H.block_inverse hRMb hRMs4 hsmallT).1
  obtain ⟨hKB, hPs⟩ := PsD_eq S hG X ΩD hU hW hK hT
  exact ⟨Gp_eq_Gc S hG hXc ΩD hWc hK, hKB, hPs, GsD_eq S hG X ΩD hUc hW hK hT ha⟩

end SFBounds
end CoreLean

end
