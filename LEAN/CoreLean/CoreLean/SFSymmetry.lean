/-
`thm:small-field`(i) on the torus (`𝐔 = e^{iX}`, `𝖺 = 1`): the invertibility of the block inverse
`Q'G'²Q'^*` at the concrete operator (`blockInv_isUnit`), and the symmetry of `G` with respect to the pairing of
`1`-forms (`Gs_symm_of`, from `SequenceSymmetry.Gs_symm` with `Gp_exists`, `blockInv_isUnit`, `Gs_exists`).
-/
module

public import CoreLean.SFL2Dual
public import CoreLean.SequenceSymmetry

@[expose] public section

open Matrix Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

section BlockInvUnit

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  PartitionUnity RegularAverages AxialStraightLattice BoxGeometry ConcretePairing SFLocal

variable (S : SeqDom) {N : ℕ}

local notation "NF" => SequenceAverages.N0 S
set_option quotPrecheck false in
local notation "jj" => (S.toDomSeq).sc

/-- **`thm:small-field`(i), the invertibility of the block inverse at the concrete operator** (torus, `𝖺 = 1`): the
compressed kernel of `Q'G'²Q'^*` is invertible, since `Q'G'²Q'^* = a₀⁴π_BM'` with `M'` invertible and commuting with
`π_B` (the computation of `blockInv_eq`). -/
theorem blockInv_isUnit [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ)
    (hU : ∀ μ x Z, piProj hG (Ad (cfgX X μ x) Z) = Ad (cfgX X μ x) (piProj hG Z))
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (jj y) y, ∀ Z,
      piProj hG (Ad (Wf S (cfgX X) y x) Z) = Ad (Wf S (cfgX X) y x) (piProj hG Z))
    (hK : IsUnit (CompressedInverse.ckern (piD Set.univ) (DeltaS S.toDomSeq (cfgX X) (Wf S (cfgX X)))))
    (hT : Function.Bijective (kerLin (kerT S (Subtype.val : BD S Set.univ → Site NF) X (Wf S (cfgX X)) Set.univ)))
    (hM : IsUnit (Mc S X (Wf S (cfgX X)))) :
    IsUnit (CompressedInverse.ckern (SequenceOperators.piFun hG (SequenceIndex.BPt S))
        (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ)
          (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X))
          (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X)))) := by
  set W := Wf S (cfgX X)
  set a : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  set π := SequenceOperators.piF0 hG (Set.univ : Set (Site NF))
  set πB := SequenceOperators.piFun hG (SequenceIndex.BPt S)
  set G' := Gp' S.toDomSeq (cfgX X) W Set.univ
  have hcomm := DeltaS_comm_pi S hG (cfgX X) W hU hW
  have hπx : ∀ (g : Site NF → Matrix (Fin N) (Fin N) ℂ) x, π g x = piProj hG (g x) := fun g x => by
    simp [π, SequenceOperators.piF0, Set.indicator_apply]
  have hπ : ∀ f, π (π f) = π f := fun f => SequenceOperators.piF0_idem hG _ f
  have hπB : ∀ μ, πB (πB μ) = πB μ := fun μ => SequenceOperators.piFun_idem hG _ μ
  have hGp : ∀ f, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      (cfgX X) 1 Set.univ f = a ^ 2 • π (G' f) := fun f => by
    rw [Gp_eq S hG (cfgX X) Set.univ hcomm hK]; rfl
  have hπD : ∀ f, π (piD Set.univ f) = piD Set.univ (π f) := fun f => by
    funext x; simp [piD_apply, hπx]
  have hπG : ∀ f, π (G' f) = G' (π f) := fun f => commute_cinv π _ _ hπD hcomm hK f
  have hQ : ∀ f, SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      (cfgX X) f = RpL S (avgL S W f) := fun f => funext fun b => Qpseq_eq S (cfgX X) f b
  have hQs : ∀ μ, SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      (cfgX X) μ = QpL S W (extBL S μ) := fun μ => QpseqStar_eq S (cfgX X) μ
  have hR : ∀ f, RpL S (avgL S W (π f)) = πB (RpL S (avgL S W f)) := fun f => by
    funext b
    obtain ⟨hb, -⟩ := ptOfBP_spec S b
    obtain ⟨hlat, hjk, -⟩ := detB_facts S hb
    simp only [RpL, LinearMap.coe_mk, AddHom.coe_mk, πB, SequenceOperators.piFun, avgL, avgW]
    rw [proj_smul, proj_sum]
    congr 1
    refine Finset.sum_congr rfl fun o ho => ?_
    rw [hπx, hW _ hb _ (phi_mem (S := S.toDomSeq) _ hjk hlat ho)]
  have hWi : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (jj y) y, ∀ Z,
      piProj hG (Ad (W y x)⁻¹ Z) = Ad (W y x)⁻¹ (piProj hG Z) := fun y hy x hx Z => by
    have h := hW y hy x hx (Ad (W y x)⁻¹ Z)
    rw [← Ad_mul, mul_inv_cancel, CoreLean.Ad_one] at h
    have h2 := congrArg (Ad (W y x)⁻¹) h
    rw [← Ad_mul, inv_mul_cancel, CoreLean.Ad_one] at h2
    exact h2.symm
  have hE : ∀ μ, QpL S W (extBL S (πB μ)) = π (QpL S W (extBL S μ)) := fun μ => by
    funext x
    rw [hπx]
    simp only [QpL, LinearMap.coe_mk, AddHom.coe_mk, QpStar, extBL, extB, πB, SequenceOperators.piFun]
    have hbc := bc_mem_detB S x
    rw [dif_pos hbc, dif_pos hbc, hWi _ hbc _ (mem_blk_bc S x)]
  set Mc' := Mc S X W
  have hMcπ : ∀ μ, πB (Mc' μ) = Mc' (πB μ) := fun μ => by
    show πB (RpL S (avgL S W (G' (G' (QpL S W (extBL S μ)))))) =
      RpL S (avgL S W (G' (G' (QpL S W (extBL S (πB μ))))))
    rw [← hR, hπG, hπG, hE]
  have hMop : CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ)
      (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X))
      (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X)) =
      (a ^ 2 * a ^ 2) • (πB * Mc') := by
    refine LinearMap.ext fun μ => ?_
    simp only [CompressedInverse.Mop, LinearMap.comp_apply, hQs, hGp, hQ, map_smul, smul_smul,
      LinearMap.smul_apply, Module.End.mul_apply]
    congr 1
    rw [← hπG (G' (QpL S W (extBL S μ))), hπ, hR]
    rfl
  have ha4 : a ^ 2 * a ^ 2 ≠ 0 := by positivity
  have hk : CompressedInverse.ckern πB (πB * Mc') = CompressedInverse.ckern πB Mc' := by
    refine LinearMap.ext fun x => ?_
    simp only [CompressedInverse.ckern_apply, Module.End.mul_apply, hπB]
  have hK1 : IsUnit (CompressedInverse.ckern 1 Mc') := by
    have : CompressedInverse.ckern 1 Mc' = Mc' := by simp [CompressedInverse.ckern]
    rw [this]; exact hM
  have h2 := ckern_mulproj_isUnit πB 1 Mc' hπB (fun _ => rfl) hMcπ hK1
  rw [mul_one] at h2
  rw [hMop]
  exact ckern_smul_isUnit πB _ hπB ha4 (by rw [hk]; exact h2)

end BlockInvUnit


section GsSymm

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  PartitionUnity RegularAverages AxialStraightLattice BoxGeometry ConcretePairing SFLocal

variable (S : SeqDom) {N : ℕ}

local notation "NF" => SequenceAverages.N0 S
set_option quotPrecheck false in
local notation "jj" => (S.toDomSeq).sc

/-- **`thm:small-field`(i), the symmetry of `G` at the concrete operator** (torus, `𝖺 = 1`): with the links and the
transports `W_𝐔` in `G^c`, and the compressed kernels of `Δ'_𝖺`, `T̂`, `M'` and `T(𝐔)` invertible, `G` is symmetric
with respect to the pairing of `1`-forms (`SequenceSymmetry.Gs_symm`). -/
theorem Gs_symm_of [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ)
    (hUc : ∀ μ x, cfgX X μ x ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (jj y) y, ∀ Z,
      piProj hG (Ad (Wf S (cfgX X) y x) Z) = Ad (Wf S (cfgX X) y x) (piProj hG Z))
    (hK : IsUnit (CompressedInverse.ckern (piD Set.univ) (DeltaS S.toDomSeq (cfgX X) (Wf S (cfgX X)))))
    (hT : Function.Bijective (kerLin (kerT S (Subtype.val : BD S Set.univ → Site NF) X (Wf S (cfgX X)) Set.univ)))
    (hM : IsUnit (Mc S X (Wf S (cfgX X))))
    (hU : IsUnit (CompressedInverse.ckern (SequenceOperators.piF1 hG Set.univ) (TU S hG X (Wf S (cfgX X)) (QOpc S X))))
    (A B : Form1 N NF) :
    ConcretePairing.pairForm1 (PairConcrete.aC S)
        (SequenceOperators.Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
          (PairConcrete.aC_ne S) A) B =
      ConcretePairing.pairForm1 (PairConcrete.aC S) A
        (SequenceOperators.Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
          (PairConcrete.aC_ne S) B) := by
  let d : PairConcrete.Data S N := ⟨fun _ => True, fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ), cfgX X, 0, 1,
    Set.univ⟩
  have hU' : ∀ μ x Z, piProj hG (Ad (cfgX X μ x) Z) = Ad (cfgX X μ x) (piProj hG Z) := fun μ x Z =>
    proj_Ad hG (hUc μ x) Z
  have hcomm := DeltaS_comm_pi S hG (cfgX X) (Wf S (cfgX X)) hU' hW
  have hK0 : SequenceSymmetry.UnitG' S hG d := Gp_exists S hG (cfgX X) hcomm hK
  have hKM' : SequenceSymmetry.UnitM' S hG d := blockInv_isUnit S hG X hU' hW hK hT hM
  have hKG : IsUnit (CompressedInverse.ckern (SequenceOperators.piF1 hG d.ΩD) (PairConcrete.DA S hG d)) :=
    Gs_exists S hG X hUc hW hK hT hM (PairConcrete.aC_ne S) hU
  exact SequenceSymmetry.Gs_symm S hG d hK0 hKM' hKG A B

end GsSymm


section OpsSymm

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  PartitionUnity RegularAverages AxialStraightLattice BoxGeometry ConcretePairing SFLocal

variable (S : SeqDom) {N : ℕ}

local notation "NF" => SequenceAverages.N0 S
set_option quotPrecheck false in
local notation "jj" => (S.toDomSeq).sc

/-- **`thm:small-field`(i), the symmetry of the operators at the concrete operator** (torus, `𝖺 = 1`): under the
hypotheses of `Gs_symm_of`, `Δ'_𝖺`, `Q'G'²Q'^*` and (on the compressed `1`-forms) `Δ_𝖺` are symmetric with respect to
the pairings of `0`-forms, of the functions on `𝐁`, and of `1`-forms (`SequenceSymmetry`). -/
theorem ops_symm_of [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ)
    (hUc : ∀ μ x, cfgX X μ x ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (jj y) y, ∀ Z,
      piProj hG (Ad (Wf S (cfgX X) y x) Z) = Ad (Wf S (cfgX X) y x) (piProj hG Z))
    (hK : IsUnit (CompressedInverse.ckern (piD Set.univ) (DeltaS S.toDomSeq (cfgX X) (Wf S (cfgX X)))))
    (hT : Function.Bijective (kerLin (kerT S (Subtype.val : BD S Set.univ → Site NF) X (Wf S (cfgX X)) Set.univ)))
    (hM : IsUnit (Mc S X (Wf S (cfgX X)))) :
    (∀ l l' : Form0 N NF,
      SequenceOperators.pairForm0 (PairConcrete.aC S)
          (SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 l) l' =
        SequenceOperators.pairForm0 (PairConcrete.aC S) l
          (SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 l')) ∧
    (∀ u v : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      SequenceIndex.pairB S N (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ)
          (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X))
          (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X)) u) v =
        SequenceIndex.pairB S N u (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ)
          (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X))
          (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X)) v)) ∧
    (∀ A B : Form1 N NF, SequenceOperators.piF1 hG Set.univ A = A → SequenceOperators.piF1 hG Set.univ B = B →
      ConcretePairing.pairForm1 (PairConcrete.aC S)
          (SequenceOperators.DeltaA S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
            Set.univ (PairConcrete.aC_ne S) A) B =
        ConcretePairing.pairForm1 (PairConcrete.aC S) A
          (SequenceOperators.DeltaA S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
            Set.univ (PairConcrete.aC_ne S) B)) := by
  let d : PairConcrete.Data S N := ⟨fun _ => True, fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ), cfgX X, 0, 1,
    Set.univ⟩
  have hU' : ∀ μ x Z, piProj hG (Ad (cfgX X μ x) Z) = Ad (cfgX X μ x) (piProj hG Z) := fun μ x Z =>
    proj_Ad hG (hUc μ x) Z
  have hcomm := DeltaS_comm_pi S hG (cfgX X) (Wf S (cfgX X)) hU' hW
  have hK0 : SequenceSymmetry.UnitG' S hG d := Gp_exists S hG (cfgX X) hcomm hK
  have hKM' : SequenceSymmetry.UnitM' S hG d := blockInv_isUnit S hG X hU' hW hK hT hM
  exact ⟨fun l l' => SequenceSymmetry.DeltaP_symm S d l l', fun u v => SequenceSymmetry.Mop_symm S hG d hK0 u v,
    fun A B hA hB => SequenceSymmetry.DA_symm S hG d hK0 hKM' A B hA hB⟩

end OpsSymm

end SFBounds
end CoreLean

end
