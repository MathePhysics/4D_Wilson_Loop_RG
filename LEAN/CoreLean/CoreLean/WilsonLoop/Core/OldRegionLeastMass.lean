module

public import CoreLean.WilsonLoop.Core.ComponentFactorStages
public import CoreLean.WilsonLoop.Core.ComponentMassBound
public import CoreLean.WilsonLoop.Core.ComponentMassLocal
public import CoreLean.WilsonLoop.Core.OldRegionFields

/-!
# A majorant of the density of the old region

Core (`BALABAN_CORE.tex`), `lem:old-region-factor` and the majorant `R_X(F)` of `prop:lumped-real`: the density under the integral of the factor `𝔗_h(Y)` of the component `Y = Z_h ∩ X` of the order `h` has a measurable majorant which is a function of the
field `V_h` on the Haar distributed bonds of the old region and of the fields of `Y` only, and whose least constant is at most `𝔗_h(Y)`. The density reads `V_h` within a cube of `𝗋_h` of `Y`, and these bonds are among those of the old region.

* `Label.IsSmallOld.exists_majorant_massDensity`: the majorant.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid CoreTerm DensityTerm.ComponentForm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

namespace Label.IsSmallOld

/-- **A Haar distributed bond of the label of the order `h` near its component `Y` is a bond of the old region** (Core, `def:component-measure`), for `Y = Z_h ∩ X`. -/
theorem mem_oldHaarBonds_of_mem_componentNbhd (hX : ℓ.IsSmallOld P.toOperationParams X) {ℓ₀ : Label C (P.oldOrder n)} (hA : ℓ.ExtendsIn ℓ₀ ((C.pi n ℓ.ord_le).unionSites X)) {Y : Finset (C.pi _ ℓ₀.ord_le).Idx}
    (hY : (C.pi _ ℓ₀.ord_le).unionSites Y = ℓ₀.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X) {b : Fin 4 × Site (C.cellNum (P.oldOrder n))} (hb : b ∈ ℓ₀.haarBonds)
    (hbY : b ∈ C.bondsWithin _ ℓ₀.ord_le (ℓ₀.componentNbhd Y 1)) : b ∈ ℓ.oldHaarBonds P.toOperationParams X := by
  obtain ⟨h1, h2⟩ := Scales.mem_bondsWithin.1 hbY
  have hW : ℓ₀.componentNbhd Y 1 ⊆ ℓ.oldNbhd X (P.oldOrder n) 1 := hX.componentNbhd_subset_oldNbhd hA hY.subset
  have hWX : ℓ.oldNbhd X (P.oldOrder n) 1 ⊆ (C.pi n ℓ.ord_le).unionSites X := hX.oldNbhd_subset_unionSites le_rfl hX.oldOrder_lt (by norm_num)
  obtain ⟨hbΩ, hbr⟩ := ℓ₀.mem_haarBonds.1 hb
  refine mem_sdiff.2 ⟨Scales.mem_bondsMeeting.2 ((Scales.mem_bondsMeeting.1 hbΩ).imp (fun h ↦ mem_inter.2 ⟨(hA.mem_Ω_iff le_rfl (hWX (hW h1))).2 h, hW h1⟩) fun h ↦ mem_inter.2 ⟨(hA.mem_Ω_iff le_rfl (hWX (hW h2))).2 h, hW h2⟩), fun h ↦ ?_⟩
  obtain ⟨q, hq, hbq⟩ := mem_biUnion.1 h
  obtain ⟨hq1, hq2⟩ := Label.mem_relicsAt.1 hq
  have hqX : ¬ Disjoint q.2 ((C.pi n ℓ.ord_le).unionSites X) := by
    rcases Scales.mem_bondsMeeting.1 hbq with hx | hx
    exacts [not_disjoint_iff.2 ⟨_, hx, hWX (hW h1)⟩, not_disjoint_iff.2 ⟨_, hx, hWX (hW h2)⟩]
  exact hbr (ℓ₀.mem_relicBonds.2 ⟨q, (hA.relics q hq2.le hqX).1 hq1, hq2, hbq⟩)

open scoped Classical in
/-- **The majorant of the density of the old region** (Core, `lem:old-region-factor`, `prop:lumped-real`): a measurable function `q` of the field `V_h` on the bonds of the old region and of the fields of the component `Y = Z_h ∩ X`, which bounds the density
under the integral of `𝔗_h(Y)` at every field of the term, and whose least constant is at most `𝔗_h(Y)`. -/
theorem exists_majorant_massDensity (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {t : CoreTerm C G (P.oldOrder n)} (f : t.ComponentForm) (hf : f.StateLocal) (hA : ℓ.ExtendsIn t.label ((C.pi n ℓ.ord_le).unionSites X)) (Y : t.label.largeComponents)
    (hY : (C.pi _ t.label.ord_le).unionSites Y.1 = t.label.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X) (c : DensityConstants C G) (Sp : DensitySpaces N C) (heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k) (a : ℝ) (g : ℕ → ℝ) (Q : ROperationParams) :
    ∃ q : (ℓ.oldHaarBonds P.toOperationParams X → G.carrier) → f.Φ Y → ℝ≥0∞, Measurable (Function.uncurry q) ∧
      (∀ x : t.Field, t.massDensity c Sp f heM₁ a g Y x ((f.split x).2 Y) ≤ q (fun e ↦ (f.split x).1 ⟨e.1, hX.oldHaarBonds_subset_haarBonds hA e.2⟩) ((f.split x).2 Y)) ∧
      leastMass f Q Y (fun x ψ ↦ q (fun e ↦ (f.split x).1 ⟨e.1, hX.oldHaarBonds_subset_haarBonds hA e.2⟩) ψ) ≤ t.componentMass c Sp f Q heM₁ a g Y := by
  by_cases hT : t.componentMass c Sp f Q heM₁ a g Y = ∞
  · exact ⟨fun _ _ ↦ ∞, measurable_const, fun _ ↦ le_top, le_top.trans_eq hT.symm⟩
  rcases isEmpty_or_nonempty t.Field with hE | ⟨⟨xb⟩⟩
  · refine ⟨fun _ _ ↦ 0, measurable_const, fun x ↦ isEmptyElim x, le_trans (b := 0) ?_ zero_le⟩
    exact sInf_le ⟨fun _ _ ↦ 0, measurable_const, fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩
  obtain ⟨H, hH, h1, h2⟩ := exists_majorant_leastMass f Q Y (t.massDensity c Sp f heM₁ a g Y) (Or.inl hT)
  -- the field with given values on the bonds of the old region
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : (ℓ.oldHaarBonds P.toOperationParams X → G.carrier) → t.Field, x₀ = fun V ↦ f.fibrePoint (f.split xb).2 fun b ↦ if h : b.1 ∈ ℓ.oldHaarBonds P.toOperationParams X then V ⟨b, h⟩ else 1 := ⟨_, rfl⟩
  have hx₀m : Measurable x₀ := by
    rw [hx₀]
    have h3 : Measurable fun (V : ℓ.oldHaarBonds P.toOperationParams X → G.carrier) (b : t.haarBonds) ↦ if h : b.1 ∈ ℓ.oldHaarBonds P.toOperationParams X then V ⟨b, h⟩ else 1 := by
      refine .of_eval fun b ↦ ?_
      split_ifs with h
      exacts [measurable_pi_apply _, measurable_const]
    exact f.measurable_fibrePoint.comp (measurable_const.prodMk h3)
  have hV : Measurable fun (x : t.Field) (e : ℓ.oldHaarBonds P.toOperationParams X) ↦ (f.split x).1 ⟨e.1, hX.oldHaarBonds_subset_haarBonds hA e.2⟩ :=
    .of_eval fun e ↦ (measurable_pi_apply _).comp (measurable_fst.comp f.split.measurable)
  refine ⟨fun V ψ ↦ H (x₀ V) ψ, hH.comp ((hx₀m.comp measurable_fst).prodMk measurable_snd), fun x ↦ ?_, sInf_le ⟨fun x ψ ↦ H (x₀ fun e ↦ (f.split x).1 ⟨e.1, hX.oldHaarBonds_subset_haarBonds hA e.2⟩) ψ,
    hH.comp ((hx₀m.comp (hV.comp measurable_fst)).prodMk measurable_snd), fun _ _ ↦ le_rfl, fun x q' hq' ↦ ?_⟩⟩
  · refine (le_of_eq (massDensity_congr_near hL hf Y (fun b hb hbY ↦ ?_) _)).trans (h1 _ _)
    rw [hx₀, split_fibrePoint]
    dsimp only
    rw [dite_eq_left (hX.mem_oldHaarBonds_of_mem_componentNbhd hA hY hb hbY)]
  · refine le_trans (le_of_eq (lintegral_congr fun ψ ↦ congrArg (fun z ↦ q' z * _) ?_)) (h2 (x₀ fun e ↦ (f.split x).1 ⟨e.1, hX.oldHaarBonds_subset_haarBonds hA e.2⟩) q' hq')
    -- the bonds of the exceptional case are bonds of the component
    funext b
    have hb : b.1 ∈ t.label.componentBonds Y.1 := (mem_inter.1 (mem_sdiff.1 b.2).1).1
    exact f.toBlock_eq_of_mem_componentBonds Y (by simp) hb

end Label.IsSmallOld

end CoreLean.WilsonLoop

end
