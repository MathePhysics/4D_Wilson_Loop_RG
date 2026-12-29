module

public import CoreLean.WilsonLoop.Core.ComponentHaarBonds
public import CoreLean.WilsonLoop.Core.RHaarBlock

/-!
# The Haar distributed data of the components along the construction

In a term of the order `n` of the construction the data `V_j`, `j < n`, on the Haar distributed
bonds of a component `X` of `Z_n` (`Label.componentHaarBonds`: the bonds of `T^{(j)}` which meet
`X`, with an end in `Ω_j`, none in `Ω_{j+1}`, and none in a relic region of the scale `j`) are
Haar distributed variables of the measure `τ_X`, independent of each other and of the other fields
of `X` (`DensityTerm.ComponentForm.HasComponentHaarBlocks`).  The step `j + 1` puts the Haar
measure of `V^{out}_j` on these bonds into `τ_X` (Core, `def:step-operation`; the product form
read in the proof of `lem:step-term`), and the operations keep the measures of the components which
they do not treat (Core, `def:r-operation`, `thm:r-operation`(v)).  The stages of a later operation
integrate such data against the Haar measure (Core, `lem:stage-coordinates`(iii)).

## Main definitions

* `DensityTerm.ComponentForm.HasComponentHaarBlocks`: every component has a block
  (`DensityTerm.ComponentForm.HaarBlock`) on its Haar distributed bonds.
* `CoreTerm.stepComponentHaarBlock`, `Density.rCoreMeanComponentHaarBlockOn`: the blocks which a
  step and an operation build from the blocks of the old term.

## Main statements

* `DensityTerm.ComponentForm.hasComponentHaarBlocks_of_ord_eq_zero`: at the order `0` there are no
  such bonds.
* `CoreTerm.stepVarComponentHaarBond_mem_componentHaarBonds`,
  `CoreTerm.injective_stepVarComponentHaarBond`, `CoreTerm.exists_stepVarComponentHaarBond_eq`: the
  Haar distributed bonds of the variables of a component `X` of `Z_{n+1}` in a step are, without
  repetition, the Haar distributed bonds of `X`.
* `CoreTerm.hasComponentHaarBlocks_stepTermComponentForm`,
  `Density.hasComponentHaarBlocks_stepOptComponentForm`: the steps keep the property.
* `Density.hasComponentHaarBlocks_rCoreMeanFormOn`: so do the operations.

## References

* Core, `def:density`(iv), `def:step-operation`, `thm:step-identity`, the proof of `lem:step-term`,
  `def:r-operation`, `thm:r-operation`(v), `lem:stage-coordinates`(iii).
-/

@[expose] public section

open Finset MeasureTheory Function

noncomputable section

namespace CoreLean

namespace WilsonLoop

open HistoryTests

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace DensityTerm.ComponentForm

variable {n : ℕ} {t : CoreTerm C G n} (f : t.ComponentForm)

/-- **The Haar distributed data of the components** (Core, `def:density`(iv), `def:step-operation`,
the product form read in the proof of `lem:step-term`): for every component `X` of `Z_n` the data
of the label on the bonds `Label.componentHaarBonds X` are Haar distributed variables of the
measure `τ_X`, independent of each other and of the other fields of `X` (`HaarBlock`). -/
def HasComponentHaarBlocks : Prop :=
  ∀ X : t.label.largeComponents,
    Nonempty (f.HaarBlock X (t.label.componentHaarBonds X.1) fun k ↦ k.1)

variable {f}

/-- A further factor in the integrand keeps the blocks (`HaarBlock.mulIntegrand`). -/
theorem HasComponentHaarBlocks.mulIntegrand (h : f.HasComponentHaarBlocks) (W : t.Field → ℂ)
    (hW : Measurable W) : (f.mulIntegrand W hW).HasComponentHaarBlocks :=
  fun X ↦ (h X).map (·.mulIntegrand W hW)

/-- **At the order `0` there are no Haar distributed bonds**, and the empty block is one. -/
theorem hasComponentHaarBlocks_of_ord_eq_zero {t : CoreTerm C G 0} (f : t.ComponentForm) :
    f.HasComponentHaarBlocks := fun X ↦
  have := Finset.isEmpty_coe_sort.2 (t.label.componentHaarBonds_zero X.1)
  ⟨.empty⟩

end DensityTerm.ComponentForm

/-! ### The steps -/

namespace CoreTerm

open DensityTerm.ComponentForm

variable [NeZero N] {n : ℕ} (t : CoreTerm C G n) (c : DensityConstants C G)
  {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {hk : n < C.k} (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk)
  (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
  (Λ : Finset (C.r (n + 1) hk).Idx)

/-- The bond of a Haar distributed variable of a component of `Z_{n+1}` in a step, from the Haar
distributed bonds of the components of `Z_n` (`stepVarHaarBond`). -/
abbrev stepVarComponentHaarBond (k : Σ i : t.StepVarIndex Ω R Λ,
    t.stepVarHaarIndex Ω R Λ (fun Y ↦ t.label.componentHaarBonds Y.1) i) : C.toScales.Bond :=
  t.stepVarHaarBond Ω R Λ (fun Y ↦ t.label.componentHaarBonds Y.1) (fun _ k ↦ k.1) k.1 k.2

/-- **The bond of a Haar distributed variable of a component `X` of `Z_{n+1}` is a Haar distributed
bond of `X`**: a bond of a component `Y ⊆ X` of `Z_n`, or a bond of `V^{out}_n` which meets `X`. -/
theorem stepVarComponentHaarBond_mem_componentHaarBonds
    {X : (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents} {i : t.StepVarIndex Ω R Λ}
    (hi : t.stepVarComponent c T Ω R Λ i = X)
    (k : t.stepVarHaarIndex Ω R Λ (fun Y ↦ t.label.componentHaarBonds Y.1) i) :
    t.stepVarComponentHaarBond Ω R Λ ⟨i, k⟩ ∈
      (t.label.step (.ofCascade Ω R Λ) T.hLR).componentHaarBonds X.1 := by
  rcases i with Y | b | a
  · exact Label.mem_componentHaarBonds_step_of_subset _ _
      ((t.stepVarComponent_inl_eq_iff c T Ω R Λ X.2).1 hi) k.2
  · change (⟨n, b.1⟩ : C.toScales.Bond) ∈ _
    refine Label.mem_componentHaarBonds.2 ⟨n.lt_succ_self, ?_⟩
    rw [Label.layerHaarBonds_step_self]
    exact mem_inter.2 ⟨b.2, (t.stepVarComponent_inr_inl_eq_iff c T Ω R Λ X.2).1 hi⟩
  · exact k.elim

omit [CompactSpace G.carrier] [NeZero N] in
/-- **Different Haar distributed variables have different bonds**: a bond below the scale `n` meets
one component of `Z_n` only, and the bonds of `V^{out}_n` lie at the scale `n`. -/
theorem injective_stepVarComponentHaarBond : Injective (t.stepVarComponentHaarBond Ω R Λ) := by
  rintro ⟨Y | b | a, k⟩ ⟨Y' | b' | a', k'⟩ h
  · obtain ⟨⟨j, b⟩, hk⟩ := k
    obtain ⟨⟨j', b'⟩, hk'⟩ := k'
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl := eq_of_heq h
    obtain ⟨hj, hb⟩ := Label.mem_componentHaarBonds.1 hk
    obtain ⟨_, hb'⟩ := Label.mem_componentHaarBonds.1 hk'
    obtain rfl : Y = Y' := Subtype.ext (Label.eq_of_mem_bondsMeeting_largeComponents hj.le Y.2 Y'.2
      (Label.mem_layerHaarBonds.1 hb).2.2.2 (Label.mem_layerHaarBonds.1 hb').2.2.2)
    rfl
  · exact absurd (congrArg Sigma.fst h) (Label.fst_lt_of_mem_componentHaarBonds k.2).ne
  · exact k'.elim
  · exact absurd (congrArg Sigma.fst h).symm (Label.fst_lt_of_mem_componentHaarBonds k'.2).ne
  · obtain rfl : b = b' := Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
    rfl
  · exact k'.elim
  · exact k.elim
  · exact k.elim
  · exact k.elim

/-- **Every Haar distributed bond of a component `X` of `Z_{n+1}` is the bond of a Haar distributed
variable of `X`**: below the scale `n` the bond of a component `Y ⊆ X` of `Z_n`
(`Label.exists_mem_componentHaarBonds_of_mem_componentHaarBonds_step`), at the scale `n` a bond of
`V^{out}_n` (`Label.layerHaarBonds_step_self`). -/
theorem exists_stepVarComponentHaarBond_eq
    {X : (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents} {b : C.toScales.Bond}
    (hb : b ∈ (t.label.step (.ofCascade Ω R Λ) T.hLR).componentHaarBonds X.1) :
    ∃ k : Σ i : t.StepVarIndex Ω R Λ,
      t.stepVarHaarIndex Ω R Λ (fun Y ↦ t.label.componentHaarBonds Y.1) i,
      t.stepVarComponent c T Ω R Λ k.1 = X ∧ t.stepVarComponentHaarBond Ω R Λ k = b := by
  obtain ⟨hbn, hb'⟩ := Label.mem_componentHaarBonds.1 hb
  rcases (Nat.lt_succ_iff.1 hbn).lt_or_eq with hlt | heq
  · obtain ⟨Y, hY, hYX, hbY⟩ :=
      Label.exists_mem_componentHaarBonds_of_mem_componentHaarBonds_step _ _ X.2 hb hlt
    exact ⟨⟨.inl ⟨Y, hY⟩, ⟨b, hbY⟩⟩, (t.stepVarComponent_inl_eq_iff c T Ω R Λ X.2).2 hYX, rfl⟩
  · obtain ⟨j, b⟩ := b
    obtain rfl : j = n := heq
    rw [Label.layerHaarBonds_step_self, mem_inter] at hb'
    exact ⟨⟨.inr (.inl ⟨b, hb'.1⟩), PUnit.unit⟩,
      (t.stepVarComponent_inr_inl_eq_iff c T Ω R Λ X.2).2 hb'.2, rfl⟩

/-- **The Haar distributed variables of a component `X` of `Z_{n+1}` in a step are its Haar
distributed bonds** (Core, `def:step-operation`), without repetition
(`stepVarComponentHaarBond_mem_componentHaarBonds`, `injective_stepVarComponentHaarBond`,
`exists_stepVarComponentHaarBond_eq`). -/
def stepComponentHaarBondEquiv (X : (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents) :
    (Σ i : {i // t.stepVarComponent c T Ω R Λ i = X},
        t.stepVarHaarIndex Ω R Λ (fun Y ↦ t.label.componentHaarBonds Y.1) i) ≃
      (t.label.step (.ofCascade Ω R Λ) T.hLR).componentHaarBonds X.1 :=
  .ofBijective (fun k ↦ ⟨t.stepVarComponentHaarBond Ω R Λ ⟨k.1.1, k.2⟩,
      t.stepVarComponentHaarBond_mem_componentHaarBonds c T Ω R Λ k.1.2 k.2⟩) <| by
    refine ⟨?_, fun b ↦ ?_⟩
    · rintro ⟨⟨i, hi⟩, k⟩ ⟨⟨i', hi'⟩, k'⟩ h
      obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1
        (t.injective_stepVarComponentHaarBond Ω R Λ (Subtype.mk.inj h))
      obtain rfl := eq_of_heq h
      rfl
    · obtain ⟨k, hk, hb⟩ := t.exists_stepVarComponentHaarBond_eq c T Ω R Λ b.2
      exact ⟨⟨⟨k.1, hk⟩, k.2⟩, Subtype.ext hb⟩

@[simp]
theorem coe_stepComponentHaarBondEquiv_apply
    (X : (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents)
    (k : Σ i : {i // t.stepVarComponent c T Ω R Λ i = X},
      t.stepVarHaarIndex Ω R Λ (fun Y ↦ t.label.componentHaarBonds Y.1) i) :
    (t.stepComponentHaarBondEquiv c T Ω R Λ X k : C.toScales.Bond) =
      t.stepVarComponentHaarBond Ω R Λ ⟨k.1.1, k.2⟩ :=
  rfl

variable {c T Ω R Λ}
variable (hΛ : (Label.StepChoice.ofCascade Ω R Λ).newΛ ⊆ Λ)
  (hT : T.HasReferenceFamilies) (F : t.stepTermField c f T Ω R Λ → ℂ) (hF : Measurable F)
  (w : t.stepTermField c f T Ω R Λ → NNReal) (hw : Measurable w)

/-- **The block of a component `X` of `Z_{n+1}` on its Haar distributed bonds** which a step builds
(Core, `def:step-operation`; the product form read in the proof of `lem:step-term`) from blocks `b`
of the components of `Z_n` on theirs: the block `stepHaarBlock` of the blocks of the components
`Y ⊆ X` and of the Haar distributed field `V^{out}_n` on the bonds which meet `X`, indexed by the
Haar distributed bonds of `X` (`stepComponentHaarBondEquiv`). -/
def stepComponentHaarBlock
    (b : ∀ Y, f.HaarBlock Y (t.label.componentHaarBonds Y.1) fun k ↦ k.1)
    (X : (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents) :
    (t.stepTermComponentForm c f T hΛ hT F hF w hw).HaarBlock X
      ((t.label.step (.ofCascade Ω R Λ) T.hLR).componentHaarBonds X.1) fun k ↦ k.1 :=
  (t.stepHaarBlock hΛ hT F hF w hw b (fun _ k ↦ Label.fst_lt_of_mem_componentHaarBonds k.2)
    X).comap (t.stepComponentHaarBondEquiv c T Ω R Λ X).symm
    (t.stepComponentHaarBondEquiv c T Ω R Λ X).symm.injective
    fun k ↦ congrArg Subtype.val ((t.stepComponentHaarBondEquiv c T Ω R Λ X).apply_symm_apply k)

/-- **A step keeps the Haar distributed data of the components** (Core, `def:step-operation`; the
product form read in the proof of `lem:step-term`): `stepComponentHaarBlock`. -/
theorem hasComponentHaarBlocks_stepTermComponentForm (h : f.HasComponentHaarBlocks) :
    (t.stepTermComponentForm c f T hΛ hT F hF w hw).HasComponentHaarBlocks := fun X ↦
  ⟨t.stepComponentHaarBlock hΛ hT F hF w hw (fun Y ↦ (h Y).some) X⟩

end CoreTerm

/-! ### The densities -/

namespace Density

open DensityTerm.ComponentForm

variable [NeZero N] {n : ℕ} {ϱ : Density C G n}

section Step

variable {c : DensityConstants C G} {hk : n < C.k}

/-- **The step keeps the Haar distributed data of the components** of the terms of a density
(`CoreTerm.hasComponentHaarBlocks_stepTermComponentForm`). -/
theorem hasComponentHaarBlocks_stepComponentForm (σ : ϱ.StepData c hk)
    (h : ∀ i, (σ.componentForm i).HasComponentHaarBlocks) (p : (ϱ.step σ).Index) :
    (stepComponentForm σ p).HasComponentHaarBlocks :=
  (ϱ.term p.1).hasComponentHaarBlocks_stepTermComponentForm p.2.newΛ_choice.le
    (σ.hasReferenceFamilies p.1) _ _ _ _ (h p.1)

/-- **The terms of `F T ϱ` have the Haar distributed data of their components** if the forms of
the step data have them; the factor `F` changes neither the fields nor the data. -/
theorem hasComponentHaarBlocks_stepOptComponentForm (a : ℝ) (σ : Option (ϱ.StepData c hk))
    (h : ∀ τ ∈ σ, ∀ i, (τ.componentForm i).HasComponentHaarBlocks)
    (i : ((ϱ.stepOpt σ).mulFactor a).Index) :
    (stepOptComponentForm a σ i).HasComponentHaarBlocks :=
  forall_stepOpt (p := fun σ i ↦ (stepOptComponentForm a σ i).HasComponentHaarBlocks)
    (fun τ hτ i ↦ (hasComponentHaarBlocks_stepComponentForm τ (h τ hτ) i).mulIntegrand _
      (CoreTerm.measurable_historyFactor _ a)) i

end Step

section Operation

variable {P : ROperationParams} {F : ∀ i, (ϱ.term i).ComponentForm} {J : Set ϱ.Index}
  {D : ∀ i : J, (F i).ROperationData P} {S : ϱ.ComponentSets} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {s : ℝ} {c : DensityConstants C G} {𝔱 : TransportRule G C.toScales}

/-- **The block of a component of a term of `𝐑ϱ` on its Haar distributed bonds** (Core,
`def:r-operation`, `thm:r-operation`(v)), from blocks `b` of the components of the term of `ϱ` on
theirs.  An untreated component keeps its measure, its data below the scale `n` and its Haar
distributed bonds (`Density.rCoreMeanHaarBlockOn`,
`Label.componentHaarBonds_rLabel_of_notMem_treated`); a treated component which stays a component
of the new label, one of the second class, has no Haar distributed bonds
(`Label.componentHaarBonds_rLabel_of_mem_treated`), and the empty block. -/
def rCoreMeanComponentHaarBlockOn (p : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index)
    (b : ∀ Y, (F p.1).HaarBlock Y ((ϱ.term p.1).label.componentHaarBonds Y.1) fun k ↦ k.1)
    (Y : ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).label.largeComponents) :
    (rCoreMeanFormOn D S hL 𝔫 s c 𝔱 p).HaarBlock Y
      (((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).label.componentHaarBonds Y.1) fun k ↦ k.1 :=
  if hYt : Y.1 ∈ p.2.2.choice.treated then
    have hW : ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).label.componentHaarBonds Y.1 = ∅ :=
      Label.componentHaarBonds_rLabel_of_mem_treated _ (C.lt_L_mul_R_of_le_L hL n) hYt
    have := Finset.isEmpty_coe_sort.2 hW
    .empty
  else
    have hW : ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).label.componentHaarBonds Y.1 =
        (ϱ.term p.1).label.componentHaarBonds Y.1 :=
      Label.componentHaarBonds_rLabel_of_notMem_treated _ (C.lt_L_mul_R_of_le_L hL n)
        ((Label.mem_largeComponents_rLabel (hLR := C.lt_L_mul_R_of_le_L hL n)).1 Y.2).1 hYt
    (rCoreMeanHaarBlockOn p hYt (b _) fun k ↦ Label.fst_lt_of_mem_componentHaarBonds k.2).comap
      (fun k ↦ ⟨k.1, (Finset.ext_iff.1 hW k.1).1 k.2⟩)
      (fun _ _ hk ↦ Subtype.ext (Subtype.mk.inj hk)) (bond' := fun k ↦ k.1) fun _ ↦ rfl

/-- **The operation keeps the Haar distributed data of the components** (Core, `def:r-operation`,
`thm:r-operation`(v)): `rCoreMeanComponentHaarBlockOn`. -/
theorem hasComponentHaarBlocks_rCoreMeanFormOn (h : ∀ i : J, (F i).HasComponentHaarBlocks)
    (p : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index) :
    (rCoreMeanFormOn D S hL 𝔫 s c 𝔱 p).HasComponentHaarBlocks := fun Y ↦
  ⟨rCoreMeanComponentHaarBlockOn p (fun Y ↦ (h p.1 Y).some) Y⟩

end Operation

end Density

end WilsonLoop

end CoreLean
