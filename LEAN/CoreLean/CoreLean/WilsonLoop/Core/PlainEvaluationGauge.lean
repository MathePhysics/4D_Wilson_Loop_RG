module

public import CoreLean.WilsonLoop.Core.ChainFirstHolomorphic
public import CoreLean.WilsonLoop.Core.ChainOuterBound
public import CoreLean.WilsonLoop.Core.ChainSecondTransform
public import CoreLean.WilsonLoop.Core.PlainOperationCut
public import CoreLean.WilsonLoop.Core.LayerMove

/-!
# Returning from the reference charts to the original configurations

Core, `lem:chain-far`. A block of either of the first two localisations
stays inside a cell of order `n`. The two changes of gauge therefore act
trivially outside the boxes. On the last link the unit agrees with the
original one at every point outside the treated region.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SmallFieldBlocks

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {𝔟 : BoundaryParams C G}

/-- The two real transformations of the boxes at their localised
block centres, with the domains of `def:chain-pair`. -/
theorem Label.AreSmallOld.plainBoxGauges (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hL : 28 ≤ C.L) (𝔟 : BoundaryParams C G)
    {Y₃ Y₂ : Finset (C.pi n ℓ.ord_le).Idx} (hY : Cubes.IsUnionOfComponents 𝒳 Y₃)
    (hsub : Y₂ ⊆ Y₃)
    {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    (hh : ∀ X ∈ 𝒳, X ⊆ Y₃ → ∀ y ∉ (C.cells n ℓ.ord_le).pointsIn
      (ℓ.treatedBox P.toOperationParams X), h₀ X y = 1)
    (v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    let T₃ := (C.pi n ℓ.ord_le).unionSites Y₃
    let T₂ := (C.pi n ℓ.ord_le).unionSites Y₂
    let g₃ := ℓ.glueTransform 𝒳 fun X y ↦ (h₀ X y : (Matrix (Fin N) (Fin N) ℂ)ˣ)
    let g₂ := h𝒳.secondReference 𝔟 hL T₃ h₀ v
    let Λ := ℓ.treatedBoxRegion P.toOperationParams 𝒳
    (∀ x ∈ T₃ \ Λ, (h𝒳.newSeqOn 𝔟 hL T₃).cellGauge g₃ x = 1) ∧
    ∀ x ∈ T₂ \ Λ, (h𝒳.outerSeqOn 𝔟 hL T₂).cellGauge g₂ x = 1 := by
  intro T₃ T₂ g₃ g₂ Λ
  let D₃ := h𝒳.newSeqOn 𝔟 hL T₃
  let D₂ := h𝒳.outerSeqOn 𝔟 hL T₂
  have keep (D : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27) (hd : D.Ω (n + 1) = ∅)
      {x} (hx : x ∈ T₃ \ Λ) : bc D.toDomSeq x ∈ T₃ \ Λ := by
    have hs : D.toDomSeq.sc x ≤ n := DomainSeq.sc_le_of_notMem (by rw [hd]; exact notMem_empty _)
    exact mem_sdiff.2 ⟨(DomainSeq.bc_toDomSeq_mem_iff ℓ.ord_le
      (ℓ.isUnion_cells_unionSites Y₃) hs).2 (mem_sdiff.1 hx).1,
      mt (DomainSeq.bc_toDomSeq_mem_iff ℓ.ord_le h𝒳.isUnion_treatedBoxRegion hs).1
        (mem_sdiff.1 hx).2⟩
  have first (x) (hx : x ∈ T₃ \ Λ) : D₃.cellGauge g₃ x = 1 := by
    obtain ⟨hy, hy'⟩ := mem_sdiff.1
      (keep D₃ (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hx)
    unfold DomainSeq.cellGauge g₃
    refine h𝒳.glueTransform_of_notMem_box (fun X hX hz y hnot ↦ ?_) hy'
    exact congrArg Subtype.val (hh X hX (hY.subset_of_mem_unionSites hX hz hy) y hnot)
  refine ⟨first, fun x hx ↦ ?_⟩
  obtain ⟨hx₂, hxΛ⟩ := mem_sdiff.1 hx
  have hy := keep D₂ (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self)
    (mem_sdiff.2 ⟨CubeGrid.unionSites_mono hsub hx₂, hxΛ⟩)
  have hout : bc D₂.toDomSeq x ∉ ℓ.chainReducedRegion P.toOperationParams 𝒳 :=
    fun h ↦ (mem_sdiff.1 hy).2 (h𝒳.chainReducedRegion_subset_treatedBoxRegion h)
  change h𝒳.secondReference 𝔟 hL T₃ h₀ v (bc D₂.toDomSeq x) = 1
  rw [secondReference, ite_eq_right hout]
  exact first _ hy

/-- A comparison in the gauge of the chart gives the same move
where the box transformation is trivial. -/
theorem DomainSeq.IsSmoothLayerMove.plainGauge_off {S : Scales} {e R : ℕ} {he : e ≤ S.mT}
    {D : DomainSeq S e he R} {T W : Finset (Site S.size)} {p : Site S.size → ℝ}
    {V U M M' : Config N S.size} {A : Form1 N S.size}
    {w u : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : D.IsSmoothLayerMove G W M p A w M') (hT : T ⊆ W)
    (hp : EqOnBondsIn W V M) (ha : EqOnBondsIn W (U.gauge u⁻¹) M')
    (hu : ∀ x ∈ T, u x = 1) :
    D.IsSmoothLayerMove G T V p A w U := by
  refine (h.mono hT (fun _ _ ↦ le_rfl)).congr (hp.symm.mono hT) ?_
  intro b hb
  obtain ⟨hx, hy⟩ := mem_bondsIn.1 hb
  rw [← ha b (bondsIn_mono hT hb), Config.gauge, Pi.inv_apply, Pi.inv_apply,
    hu _ hx, hu _ hy, inv_one, inv_one, one_mul, mul_one]

/-- The move on the cut, read with the units of the original sequence
on any part of the support outside the treated components. -/
theorem Label.plainCutSmooth (hL : 28 ≤ C.L) {Y T : Finset (Site C.size)}
    {V U M M' : Config N C.size} {A : Form1 N C.size} {p : Site C.size → ℝ}
    {w : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hT : T ⊆ (Y ∩ ℓ.supportPlus) \ ℓ.treatedRegion 𝒳)
    (h : (ℓ.labelSeqOn 𝔟 (ℓ.plainCut 𝒳 Y)).IsSmoothLayerMove G
      (ℓ.plainCut 𝒳 Y ∩ ℓ.supportPlus) M p A w M')
    (hp : EqOnBondsIn (ℓ.plainCut 𝒳 Y ∩ ℓ.supportPlus) V M)
    (ha : EqOnBondsIn (ℓ.plainCut 𝒳 Y ∩ ℓ.supportPlus) U M') :
    (ℓ.labelSeqOn 𝔟 Y).IsSmoothLayerMove G T V p A w U := by
  have ht : T ⊆ ℓ.plainCut 𝒳 Y ∩ ℓ.supportPlus := by
    intro x hx
    obtain ⟨hy, hn⟩ := mem_sdiff.1 (hT hx)
    refine mem_inter.2 ⟨?_, (mem_inter.1 hy).2⟩
    by_contra ho
    have hd := plainCut_dist (ℓ := ℓ) (𝒳 := 𝒳) (Y := Y) x
      (mem_sdiff.2 ⟨(mem_inter.1 hy).1, ho⟩) x (mem_compl.2 hn)
    rw [Blocks.dinf_self] at hd
    exact (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos n)).not_ge hd
  have h' := (h.congr hp.symm ha.symm).mono ht (fun _ _ ↦ le_rfl)
  refine ⟨⟨h'.toIsFormMove, fun x hx ↦ ?_⟩, fun ν μ x hx ↦ ?_⟩
  · have hs := h'.size_le x hx
    have he := plainCut_spacing (𝔟 := 𝔟) (Y := Y) hL (mem_sdiff.1 (hT hx)).2
    unfold DomainSeq.spacingAt at he
    rwa [he] at hs
  · have hs := h'.gradient_le ν μ x hx
    have he := plainCut_spacing (𝔟 := 𝔟) (Y := Y) hL
      (mem_sdiff.1 (hT (mem_bondsIn.1 hx).1)).2
    unfold DomainSeq.spacingAt at he
    rwa [he] at hs

end CoreLean.WilsonLoop

end
