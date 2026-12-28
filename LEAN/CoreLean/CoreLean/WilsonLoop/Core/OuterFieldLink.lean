module

public import CoreLean.WilsonLoop.Core.ArgsAtBackground
public import CoreLean.WilsonLoop.Core.StepInnerValue
public import CoreLean.WilsonLoop.Core.StepState

@[expose] public section

/-!
# The outer field of a step as the outer field of the arguments of its boundary term

Core, the proof of `thm:step-density`: at the arguments `((U, J(U)), 1, 𝐇^{(n)}(U))` of the background `U = U_{n+1}` the field `σ(r, h)` is the outer field
`A^out = Ψ_{n+1}(A'^out)` of the step.

* `castBonds`: a set of bonds of `T^{(n)}` on the lattice of the scale `n` of the sequence of a step.
* `DomainSeq.ups_cast`: the fine site of a site of `T^{(n)}` is the centre of its cell.
* `BoundaryChangeStep.outerFd_ofBackground`: the outer field; `BoundaryChangeStep.deltaFd_ofBackground`: its difference from the outer variable.
-/

open Matrix Finset
open scoped Classical Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  SequenceOperators CompressedInverse ConcretePairing RetainedSmallField Contracted Contracted.Grid GridMaps WalkFamilies GaugeGroup GaugeGroup.LieSpace
open WalkFamilies.ActStep

/-- The fine site of a site of `T^{(n)}` is the centre of its cell. -/
theorem DomainSeq.ups_cast {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) {j : ℕ} (hj : j ≤ S.k) (y : Site (S.cellNum j)) :
    SFCov.ups (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k j (y.cast (D.cellNum_eq_nn hj)) = ((S.cells j hj).centre y).cast D.size_eq_N0 := by
  refine Lattices.emb_injective D.toSeqDom.Lpos (N0_eq _) ?_
  refine ((RetainedGauge.levelPoint_ups D.toSeqDom hj _).trans (D.levelPoint_cast hj y)).trans ?_
  change _ = D.toSeqDom.ef _
  rw [ef_eq_emb, Site.cast_cast, Site.cast_rfl]

/-- The map of a bond depends on the bond through the two sets and the value of the boundary field only. -/
theorem boundaryBondMap_congr {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β β' : Type*} {g ϑ : ℝ} {Sb Tb : Set β} {Sb' Tb' : Set β'} {H : β → LieSpace hG}
    {H' : β' → LieSpace hG} {b : β} {b' : β'} (hS : b ∈ Sb ↔ b' ∈ Sb') (hT : b ∈ Tb ↔ b' ∈ Tb') (hH : H b = H' b') (X : LieSpace hG) :
    boundaryBondMap g ϑ Sb Tb H b X = boundaryBondMap g ϑ Sb' Tb' H' b' X := by
  unfold boundaryBondMap boundaryWeight
  simp only [hS, hT, hH]

namespace HistoryTests.BoundaryChangeStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {ℓ : Label C n} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ)

/-- **A set of bonds of `T^{(n)}` on the lattice of the scale `n`** of the sequence of the step. -/
def castBonds (T : Set (Fin 4 × Site (C.cellNum n))) : Set (Bd S.seqDom n) := {b | (b.1, b.2.cast ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le).symm) ∈ T}

/-- The boundary field `𝐇^{(n)}` on the bonds of the lattice of the scale `n`. -/
def boundaryFieldAt (b : Bd S.seqDom n) : LieSpace S.P.hG := S.boundaryField (b.1, b.2.cast ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le).symm)

variable {S}

theorem mem_castBonds {T : Set (Fin 4 × Site (C.cellNum n))} {b : Bd S.seqDom n} :
    b ∈ S.castBonds T ↔ (b.1, b.2.cast ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le).symm) ∈ T := Iff.rfl

theorem boundaryFieldAt_apply (b : Bd S.seqDom n) :
    S.boundaryFieldAt b = S.boundaryField (b.1, b.2.cast ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le).symm) := rfl

/-- The boundary field of the new label at the background is the field of the change of variables, where its values lie in `𝔤`. -/
theorem stepBoundaryField_eq_val (hmem : ∀ b ∈ S.boundaryBonds, (ℓ.step σ S.hLR).toDomainSeq.covariantBoundaryField S.P.toBoundaryNumbers
      ((ℓ.step σ S.hLR).boundaryRegion n) n hk S.background b ∈ G.lie) (b : Fin 4 × Site (C.cellNum n)) :
    (ℓ.step σ S.hLR).stepBoundaryField S.P n hk S.background b.1 ((C.cells n hk.le).centre b.2) = val (S.boundaryField b) := by
  by_cases hb : b ∈ S.boundaryBonds
  · exact (Label.stepBoundaryField_fineBond hb).trans (Label.val_stepBoundaryFieldLie hb (hmem b hb)).symm
  · have h1 : S.boundaryField b = 0 := Label.stepBoundaryFieldLie_of_notMem hb
    rw [h1, map_zero]
    exact Label.stepBoundaryField_of_notMem hb

variable {hj : n + 1 ≤ S.seqDom.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw}
  {Λ : Finset (C.r (n + 1) hk).Idx} {j : ℕ} {i : Fin j} {a : ℂ} {U : Config N (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC))}
  {h : Fin j → Form1 N (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC))} {f : ScaleForms N (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC))}

/-- The values which the arguments of the boundary term have at the bonds of the outer variable. -/
structure OuterArgs (S : H.BoundaryChangeStep eM₁ R₂ σ) (Λ : Finset (C.r (n + 1) hk).Idx) (hmw : mw ≤ (oldSeq S.seqDom n).mM)
    (hC : RetainedBaseCells (oldSeq S.seqDom n) mw) (i : Fin j) (f : ScaleForms N (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC)))
    (h : Fin j → Form1 N (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC))) (A' : σ.outerBonds Λ → LieSpace S.P.hG) : Prop where
  fluct : ∀ (b : Bd S.seqDom n) (hb : b ∈ bondsOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ)), f (i + 1) b.1 (fineRec hmw hC b).2 = val (A' ⟨_, hb⟩)
  field : ∀ b ∈ bondsOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ), h i b.1 (fineRec hmw hC b).2 = val (S.boundaryFieldAt b)
  g_pos : 0 < S.g
  fluct_le : ∀ u, S.g * ‖val (A' u)‖ < 1 / 64
  field_le : ∀ b, ‖val (S.boundaryField b)‖ < 1 / 32

/-- **The fluctuation field and the boundary field of the new term have these values.** -/
theorem outerArgs_of (A' : σ.outerBonds Λ → LieSpace S.P.hG) {F : ScaleForms N C.size} {hf : ScaleForms N C.size}
    (hF : F (i + 1) = CoreTerm.fluctForm hk (σ.outerBonds Λ) A') (hhf : hf (i + 1) = (ℓ.step σ S.hLR).stepBoundaryField S.P n hk S.background)
    (hmem : ∀ b ∈ S.boundaryBonds, (ℓ.step σ S.hLR).toDomainSeq.covariantBoundaryField S.P.toBoundaryNumbers
      ((ℓ.step σ S.hLR).boundaryRegion n) n hk S.background b ∈ G.lie) (hg : 0 < S.g) (hA : ∀ u, S.g * ‖val (A' u)‖ < 1 / 64)
    (hB : ∀ b, ‖val (S.boundaryField b)‖ < 1 / 32) :
    S.OuterArgs Λ hmw hC i (fun l => Form1.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 (F l))
      (fun l => Form1.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 (hf (l + 1))) A' := by
  have key : ∀ (A : Form1 N C.size) (μ : Fin 4) (y : Site (C.cellNum n)),
      Form1.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 A μ (SFCov.ups (hS S.seqDom) S.seqDom.mT S.seqDom.k n
        (y.cast ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le))) = A μ ((C.cells n hk.le).centre y) := fun A μ y => by
    rw [(ℓ.step σ S.hLR).toDomainSeq.ups_cast hk.le y]
    exact Form1.cast_apply_cast _ A μ _
  refine ⟨fun b hb => ?_, fun b hb => ?_, hg, hA, hB⟩
  · obtain ⟨μ, y⟩ := b
    obtain ⟨y, rfl⟩ := Site.cast_surjective ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le) y
    refine (key (F (i + 1)) μ y).trans ?_
    have h1 : ((μ, (y.cast ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le)).cast S.size_eq) : Fin 4 × Site (C.L * C.cellNum (n + 1))) = C.unitBond n hk (μ, y) := by
      rw [Scales.unitBond_apply, Site.cast_cast]
    have h2 : C.unitBond n hk (μ, y) ∈ σ.outerBonds Λ := h1 ▸ hb
    rw [hF, CoreTerm.fluctForm_centre, Scales.fluctOnBonds_of_mem _ h2]
    exact congrArg (fun u => val (A' u)) (Subtype.ext h1.symm)
  · obtain ⟨μ, y⟩ := b
    obtain ⟨y, rfl⟩ := Site.cast_surjective ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le) y
    refine (key (hf (i + 1)) μ y).trans ?_
    rw [hhf]
    refine (stepBoundaryField_eq_val hmem (μ, y)).trans (congrArg (fun z => val (S.boundaryField (μ, z))) ?_)
    rw [Site.cast_cast, Site.cast_rfl]

/-- The change of variables of a step at a bond. -/
theorem change_apply (B : S.unitBonds → LieSpace S.P.hG) (u : S.unitBonds) :
    S.change B u = boundaryBondMap S.g (H.ϑ n).toReal (C.bondOfUnitBond n hk S.unitBonds ⁻¹' S.boundaryBonds)
      (C.bondOfUnitBond n hk S.unitBonds ⁻¹' ↑(C.fluctTestBonds hk σ.region)) (fun t => S.boundaryField (C.bondOfUnitBond n hk S.unitBonds t)) u (B u) := rfl

section Outer

variable {A' : σ.outerBonds Λ → LieSpace S.P.hG}

/-- The outer field of the step at an outer bond, over the bonds of the lattice of the scale `n`. -/
theorem outerField_eq_bondMap (b : Bd S.seqDom n) (hb : b ∈ bondsOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ)) :
    S.outerField Λ A' ⟨_, hb⟩ = boundaryBondMap S.g (H.ϑ n).toReal (S.castBonds S.boundaryBonds) (S.castBonds ↑(C.fluctTestBonds hk σ.region)) S.boundaryFieldAt b
      (A' ⟨_, hb⟩) := by
  obtain ⟨μ, y⟩ := b
  obtain ⟨y, rfl⟩ := Site.cast_surjective ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le) y
  have h1 : ((μ, (y.cast ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le)).cast S.size_eq) : Fin 4 × Site (C.L * C.cellNum (n + 1))) = C.unitBond n hk (μ, y) := by
    rw [Scales.unitBond_apply, Site.cast_cast]
  have h3 : ((y.cast ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le)).cast ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le).symm) = y := by
    rw [Site.cast_cast, Site.cast_rfl]
  obtain ⟨u, hu⟩ : ∃ u : S.unitBonds, u = bondInclusion (σ.outerBonds_subset_stepUnitBonds Λ) ⟨_, hb⟩ := ⟨_, rfl⟩
  have hu1 : u.1 = C.unitBond n hk (μ, y) := by rw [hu]; exact h1
  have hu2 : C.bondOfUnitBond n hk S.unitBonds u = (μ, y) := (C.unitBond n hk).injective ((Equiv.apply_symm_apply _ _).trans hu1)
  have h2 : extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) A' u = A' ⟨_, hb⟩ := by
    rw [hu]
    exact extendFluct_apply_of_mem (b := bondInclusion (σ.outerBonds_subset_stepUnitBonds Λ) ⟨_, hb⟩) _ _ hb
  have h4 : S.outerField Λ A' ⟨_, hb⟩ = S.change (extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) A') u := by rw [hu]; rfl
  rw [h4, change_apply, h2]
  have h5 : C.bondOfUnitBond n hk S.unitBonds u =
      ((μ, (y.cast ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le)).cast ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le).symm) : Fin 4 × Site (C.cellNum n)) :=
    hu2.trans (Prod.ext rfl h3.symm)
  have k1 : u ∈ C.bondOfUnitBond n hk S.unitBonds ⁻¹' S.boundaryBonds ↔
      ((μ, y.cast ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le)) : Bd S.seqDom n) ∈ S.castBonds S.boundaryBonds := by
    rw [mem_castBonds, Set.mem_preimage, h5]
  have k2 : u ∈ C.bondOfUnitBond n hk S.unitBonds ⁻¹' ↑(C.fluctTestBonds hk σ.region) ↔
      ((μ, y.cast ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le)) : Bd S.seqDom n) ∈ S.castBonds ↑(C.fluctTestBonds hk σ.region) := by
    rw [mem_castBonds, Set.mem_preimage, h5]
  have k3 : S.boundaryField (C.bondOfUnitBond n hk S.unitBonds u) = S.boundaryFieldAt (μ, y.cast ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le)) := by
    rw [boundaryFieldAt_apply, h5]
  exact boundaryBondMap_congr (H := fun t => S.boundaryField (C.bondOfUnitBond n hk S.unitBonds t)) (H' := S.boundaryFieldAt) k1 k2 k3 _

/-- **The outer field at the background is the outer field of the step.** -/
theorem outerFd_ofBackground (hA : S.OuterArgs Λ hmw hC i f h A') :
    (RepArgs.ofBackground S.P.hG a U h).outerFd S.P.hG hmw hC S.g (H.ϑ n).toReal (S.castBonds S.boundaryBonds) (S.castBonds ↑(C.fluctTestBonds hk σ.region))
      (bondsOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ)) i f = formOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ) (S.outerField Λ A') := by
  funext μ y
  rw [formOf_apply S.size_eq _ (μ, y)]
  by_cases hb : (μ, y) ∈ bondsOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ)
  · refine (ite_eq_left hb).trans ?_
    rw [lieForm_apply_of_mem _ hb, outerField_eq_bondMap (μ, y) hb]
    exact RepArgs.outerAt_ofBackground (c := fineRec hmw hC (μ, y)) (hA.fluct _ hb) (hA.field _ hb) hA.g_pos (hA.fluct_le _) (hA.field_le _)
  · exact (ite_eq_right hb).trans (lieForm_apply_of_notMem _ hb).symm

/-- **The field `δ` at the background** is the difference of the outer field and the outer variable. -/
theorem deltaFd_ofBackground (hA : S.OuterArgs Λ hmw hC i f h A') :
    (RepArgs.ofBackground S.P.hG a U h).deltaFd S.P.hG hmw hC S.g (H.ϑ n).toReal (S.castBonds S.boundaryBonds) (S.castBonds ↑(C.fluctTestBonds hk σ.region))
      (bondsOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ)) i f =
        formOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ) (S.outerField Λ A') - formOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ) A' := by
  funext μ y
  show _ = formOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ) (S.outerField Λ A') μ y - formOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ) A' μ y
  rw [formOf_apply S.size_eq _ (μ, y), formOf_apply S.size_eq _ (μ, y)]
  by_cases hb : (μ, y) ∈ bondsOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ)
  · refine (ite_eq_left hb).trans ?_
    rw [lieForm_apply_of_mem _ hb, lieForm_apply_of_mem _ hb, outerField_eq_bondMap (μ, y) hb]
    exact RepArgs.deltaAt_ofBackground (c := fineRec hmw hC (μ, y)) (hA.fluct _ hb) (hA.field _ hb) hA.g_pos (hA.fluct_le _) (hA.field_le _)
  · rw [lieForm_apply_of_notMem _ hb, lieForm_apply_of_notMem _ hb, sub_zero]
    exact ite_eq_right hb

end Outer

end HistoryTests.BoundaryChangeStep

end WilsonLoop

end CoreLean

end
