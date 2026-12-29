module

public import CoreLean.WilsonLoop.Core.LabelComponents
public import CoreLean.WilsonLoop.Core.StepRegionsTreated

/-!
# The components of the earlier orders in an old component

Let `X` be a small and old component of a label of the order `n`, and let `h ≤ j < n`.  A label of the order `j` which the label extends in `X` has exactly one component in `X`, the set
`X_j = Z_j ∩ X` (Core, `BALABAN_CORE.tex`, `eq:old-component` and the proof of `lem:untreated-factor`).

* `Label.IsSmallOld.exists_component`: `Z_j ∩ X` is a component of the label of the order `j`.
* `Label.IsSmallOld.eq_component`: every component of this label with a site in `X` is `Z_j ∩ X`.
* `Label.ExtendsIn.of_step`, `Label.ExtendsIn.of_rLabel`: a label which extends the label of a step or of an operation in `X` extends the label before it, for an operation which treats no component in `X`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Cubes CubeGrid

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-- A label which extends the label of a step extends the label before the step. -/
theorem ExtendsIn.of_step {j : ℕ} {ℓ' : Label C j} {hk : j < C.k} {σ : ℓ'.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (j + 1)} {S : Finset (Site C.size)} (h : ℓ.ExtendsIn (ℓ'.step σ hLR) S) :
    ℓ.ExtendsIn ℓ' S :=
  h.trans (extendsIn_step σ hLR)

/-- A label which extends the label of an operation extends the label before the operation, off the components which the operation treats. -/
theorem ExtendsIn.of_rLabel {j : ℕ} {ℓ' : Label C j} {ρ : ℓ'.RChoice} {hLR : 27 < C.L * C.R j} {S : Finset (Site C.size)} (h : ℓ.ExtendsIn (ℓ'.rLabel ρ hLR) S) (hS : Disjoint S ρ.region) :
    ℓ.ExtendsIn ℓ' S :=
  h.trans (extendsIn_rLabel ρ hLR hS)

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **`Z_j ∩ X` is a component of the label of the order `j`**, `h ≤ j < n`. -/
theorem IsSmallOld.exists_component (hX : ℓ.IsSmallOld P X) {j : ℕ} (hhj : P.oldOrder n ≤ j) (hjn : j < n) {ℓ' : Label C j} (h : ℓ.ExtendsIn ℓ' ((C.pi n ℓ.ord_le).unionSites X)) :
    ∃ Y ∈ ℓ'.largeComponents, (C.pi j ℓ'.ord_le).unionSites Y = ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X := by
  have hs := unionSites_largeCubes_inter_refine (ℓ := ℓ) (X := X) hjn.le
  have hc := h.largeCubes_inter_refine le_rfl (hjn.le.trans ℓ.ord_le)
  refine ⟨ℓ.largeCubes j (hjn.le.trans ℓ.ord_le) ∩ refine (C.pi j (hjn.le.trans ℓ.ord_le)) (C.pi n ℓ.ord_le) X, IsBox.mem_touchComponents ?_ ?_ ⟨?_, ?_⟩, hs⟩
  · exact isBox_of_isBox_unionSites (hs ▸ hX.isBox_inter j hhj hjn.le)
  · obtain ⟨c, hc⟩ := hX.oldCubes_nonempty hhj hjn
    obtain ⟨-, -, d, hd, -⟩ := mem_meet.1 hc
    exact ⟨d, hd⟩
  · exact fun c hcY ↦ (mem_inter.1 (hc.symm.subset hcY)).1
  · intro c hcY d hd hcd
    have hdX : d ∈ refine (C.pi j (hjn.le.trans ℓ.ord_le)) (C.pi n ℓ.ord_le) X := by
      have h1 : parent (C.pi j (hjn.le.trans ℓ.ord_le)) (C.r (j + 1) (hjn.trans_le ℓ.ord_le)) d ∈ enlargeIter 1 (ℓ.oldCubes X hjn) :=
        subset_enlargeIter 1 _ (mem_meet.2 ⟨d, rfl, c, hcY, hcd⟩)
      have h2 : (C.pi j (hjn.le.trans ℓ.ord_le)).centre d ∈ (C.pi n ℓ.ord_le).unionSites X :=
        hX.oldNbhd_subset_unionSites hhj hjn (k := 1) (by norm_num) ((mem_oldNbhd_iff hjn).2 (by rwa [cubeOf_centre_eq_parent (C.pi_side_dvd_r_succ (hjn.trans_le ℓ.ord_le))]))
      rw [mem_unionSites, cubeOf_centre_eq_parent (C.pi_side_dvd_pi_of_le hjn.le ℓ.ord_le)] at h2
      exact mem_refine.2 h2
    exact hc.subset (mem_inter.2 ⟨hd, hdX⟩)

/-- **The only component in `X`**: a component of the label of the order `j` with a site in `X` is the component `Z_j ∩ X`. -/
theorem IsSmallOld.eq_component {j : ℕ} {ℓ' : Label C j} (h : ℓ.ExtendsIn ℓ' ((C.pi n ℓ.ord_le).unionSites X)) {Y Z : Finset (C.pi j ℓ'.ord_le).Idx} (hY : Y ∈ ℓ'.largeComponents)
    (hYX : (C.pi j ℓ'.ord_le).unionSites Y = ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X) (hZ : Z ∈ ℓ'.largeComponents) {x : Site C.size} (hx : x ∈ (C.pi j ℓ'.ord_le).unionSites Z)
    (hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X) : Z = Y := by
  refine eq_of_mem_unionSites_of_mem_largeComponents hZ hY hx (hYX ▸ mem_inter.2 ⟨?_, hxX⟩)
  have h1 := mem_compl.1 (unionSites_subset_Z_of_mem_largeComponents hZ hx)
  refine mem_compl.2 fun h2 ↦ h1 ?_
  have h3 := (h.sets j le_rfl).2.1
  exact (mem_inter.1 (h3 ▸ mem_inter.2 ⟨h2, hxX⟩)).1

end Label

end CoreLean.WilsonLoop

end
