module

public import CoreLean.WilsonLoop.Core.InnerLink
public import CoreLean.WilsonLoop.Core.StepUnitFormSetting
public import CoreLean.WilsonLoop.Core.UnitFormOn
public import CoreLean.WilsonLoop.Core.UnitLatticeHolomorphy
public import CoreLean.WilsonLoop.Core.StepOuterFactors

@[expose] public section

/-!
# The data of a step in the walk setting

The form of a step on a Dirichlet domain at a regular field (`UnitFormData.formsOn` of `DomainSeq.stepData`) satisfies `WalkFamilies.IsFormLink` at every setting on the coarse bonds `𝖼(𝒪)`
whose fine bonds contain `𝖻(𝒪)` (`DomainSeq.isFormLink`), and the bonds `𝖻^*(Ω_{n+1})` and `𝖻^*(Λ)` of the two settings correspond
(`DomainSeq.bondsOf_unitStarBonds`, `DomainSeq.bondsOf_unitStarBondsIn`).
-/

noncomputable section

namespace CoreLean

open Lattices SeqDom GaugeGroup SequenceIndex RetainedUnit RetainedGauge

namespace WilsonLoop

/-- The projection `C` along equalities of the sizes. -/
theorem UnitFormData.proj_cast {N L L' m m' : ℕ} [NeZero (L * m)] [NeZero (L' * m')] (eL : L = L') (e : m = m') (d : UnitFormData N L m)
    (h : L * m = L' * m') (B : Form1 N (L * m)) : (d.cast eL e).proj (Form1.cast h B) = Form1.cast h (d.proj B) := by
  subst eL e
  simp

namespace DomainSeq

open MultiscaleAverages SequenceAverages WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) [NeZero R] {n : ℕ} {U : GField G S.size}
  {α : ℝ} {σ : CoordSetting G (r0 (hS D.toSeqDom) (avgHoloRadius r D.toSeqDom.L)) (hS D.toSeqDom)
    D.toSeqDom.mT D.toSeqDom.k n}

/-- **The two forms of the unit lattice of a step agree** (Core, `def:unit-form`, `def:unit-average`(iii)) on every Dirichlet domain, at a field whose average
`M^n(U)` is the reference field of the setting `σ` near the bonds of the step (`isUnitFormSetting_of_hasSmallPlaquettes` for small plaquettes on `Ω_n`), and at
every current. -/
theorem isFormLink (hcs : ∀ c, c ∈ σ.cset ↔ c ∈ cO D.toSeqDom n) (hbs : ∀ b ∈ bO D.toSeqDom n, b ∈ σ.bset)
    (hG : G.LieInput) (hn : n + 1 ≤ S.k) (hs : σ.IsUnitFormSetting hn r (U.toConfig.cast (D.size_eq_N0_oldSeq n))
      ((D.stepCoordinateSets n hn).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn))) (J : Form1 N S.size) (ΩD : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))) :
    IsFormLink hG (D.nn_toSeqDom_eq_L_mul_cellNum hn) ΩD ((D.stepData r n hn U.toConfig J).formsOn hG ΩD) (U.toConfig.cast (D.size_eq_N0_oldSeq n))
      (Form1.cast (D.size_eq_N0_oldSeq n) J) σ := by
  have hst : ∀ X : Form1 N (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n), (∀ b ∉ bStarO D.toSeqDom n, X b.1 b.2 = 0) → σ.restrictStar X = X :=
    fun X hX => CoordSetting.restrictStar_eq_self σ fun b hb => hX b fun hb' => hb ⟨hbs b hb'.1, by
      rintro ⟨c, hc, he⟩
      exact hb'.2 ⟨c, (hcs c).1 hc, he⟩⟩
  refine ⟨fun _ _ hX hX' => formOn_stepData_eq_unitBil hG ΩD hs hX hX', fun X hX => ?_,
    fun X hX b hb => ?_⟩
  · have h1 := hs.cast_Cmap_eq_proj (Form1.cast (D.size_eq_N0_oldSeq n) J) X
    rw [hst X hX, ← D.stepData_cast r hn] at h1
    have h0 : S.L * S.cellNum (n + 1) = D.toSeqDom.L * nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k (n + 1) :=
      (D.nn_toSeqDom_eq_L_mul_cellNum hn).symm.trans (D.toSeqDom.nn_eq_L_mul hn)
    have h2 := UnitFormData.proj_cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn) (D.stepData r n hn U.toConfig J) h0
      (Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X)
    rw [Form1.cast_cast] at h2
    have h3 := congrArg (Form1.cast h0.symm) (h2.symm.trans h1.symm)
    rw [Form1.cast_cast, Form1.cast_cast] at h3
    exact h3
  · have hc' : b ∉ σ.central := by
      rintro ⟨c, hc, he⟩
      exact hb (he ▸ hs.central_mem c hc)
    rw [CoordSetting.Cmap, hst X hX, Pi.sub_apply, Pi.sub_apply, hmap_apply_not_central σ _ hc', sub_zero]
    exact hX b fun hb' => hb hb'.1

/-- **The bonds `𝖻^*(Ω_{n+1})` of the two settings correspond.** -/
theorem bondsOf_unitStarBonds (hn : n + 1 ≤ S.k) :
    bondsOf (S := D.toSeqDom) (D.nn_toSeqDom_eq_L_mul_cellNum hn) (S.unitStarBonds n hn (D.Ω (n + 1))) = bStarO D.toSeqDom n := by
  have hk : n ≤ S.k := Nat.le_of_succ_le hn
  ext ⟨μ, y⟩
  obtain ⟨y, rfl⟩ := Site.cast_surjective (D.cellNum_eq_nn hk) y
  have h1 : ((μ, (y.cast (D.cellNum_eq_nn hk)).cast (D.nn_toSeqDom_eq_L_mul_cellNum hn)) : Fin 4 × Site (S.L * S.cellNum (n + 1))) =
      S.unitBond n hn (μ, y) := by rw [Scales.unitBond_apply, Site.cast_cast]
  show ((μ, (y.cast (D.cellNum_eq_nn hk)).cast (D.nn_toSeqDom_eq_L_mul_cellNum hn)) : Fin 4 × Site (S.L * S.cellNum (n + 1))) ∈ S.unitStarBonds n hn (D.Ω (n + 1)) ↔ _
  rw [h1, Scales.mem_unitStarBonds, Scales.mem_stepStarBonds]
  refine and_congr (D.cast_mem_bO_iff hk (μ, y)).symm ⟨fun hn' ⟨c, hcO, he⟩ => ?_, fun hn' c hc he => hn' ⟨(c.1, c.2.cast (D.cellNum_eq_nn hn)),
    (D.cast_mem_cO_iff hn c).2 hc, by rw [← D.cast_centralBondAt hn, he]⟩⟩
  obtain ⟨c, rfl⟩ := (Site.bondCastEquiv (D.cellNum_eq_nn hn)).surjective c
  refine hn' c ((D.cast_mem_cO_iff hn c).1 hcO) ?_
  have he' := (D.cast_centralBondAt hn c).trans he
  exact Prod.ext (show (S.centralBondAt n hn c).1 = μ from congrArg Prod.fst he') (Site.cast_injective _ (congrArg Prod.snd he'))

/-- **The inner bonds of the two settings correspond.** -/
theorem bondsOf_unitStarBondsIn (hn : n + 1 ≤ S.k) (Λ : Finset (Site S.size)) :
    bondsOf (S := D.toSeqDom) (D.nn_toSeqDom_eq_L_mul_cellNum hn) (S.unitStarBondsIn n hn (D.Ω (n + 1)) Λ) =
      {b | b ∈ bStarO D.toSeqDom n ∧ levelPoint D.toSeqDom n b.2 ∈ S.emb '' (Λ : Set (Site S.size)) ∧
        levelPoint D.toSeqDom n (b.2 + unit _ b.1) ∈ S.emb '' (Λ : Set (Site S.size))} := by
  have hk : n ≤ S.k := Nat.le_of_succ_le hn
  have hΛ : ∀ z : Site (S.cellNum n), levelPoint D.toSeqDom n (z.cast (D.cellNum_eq_nn hk)) ∈ S.emb '' (Λ : Set (Site S.size)) ↔
      (S.cells n hk).centre z ∈ Λ := fun z => by
    rw [D.levelPoint_cast]; exact S.emb_injective.mem_set_image
  rw [← D.bondsOf_unitStarBonds hn]
  ext ⟨μ, y⟩
  obtain ⟨y, rfl⟩ := Site.cast_surjective (D.cellNum_eq_nn hk) y
  have h1 : ((μ, (y.cast (D.cellNum_eq_nn hk)).cast (D.nn_toSeqDom_eq_L_mul_cellNum hn)) : Fin 4 × Site (S.L * S.cellNum (n + 1))) =
      S.unitBond n hn (μ, y) := by rw [Scales.unitBond_apply, Site.cast_cast]
  show ((μ, (y.cast (D.cellNum_eq_nn hk)).cast (D.nn_toSeqDom_eq_L_mul_cellNum hn)) : Fin 4 × Site (S.L * S.cellNum (n + 1))) ∈
      S.unitStarBondsIn n hn (D.Ω (n + 1)) Λ ↔
    ((μ, (y.cast (D.cellNum_eq_nn hk)).cast (D.nn_toSeqDom_eq_L_mul_cellNum hn)) : Fin 4 × Site (S.L * S.cellNum (n + 1))) ∈
      S.unitStarBonds n hn (D.Ω (n + 1)) ∧ _ ∧ _
  rw [h1, Scales.mem_unitStarBonds, Scales.mem_unitStarBondsIn, Scales.mem_bondsWithin]
  refine and_congr Iff.rfl (and_congr (hΛ y).symm ?_)
  dsimp only
  rw [← Site.cast_add_unit]
  exact (hΛ _).symm

end DomainSeq

end WilsonLoop

end CoreLean

end
