module

public import CoreLean.WilsonLoop.Core.OperationFamily
public import CoreLean.WilsonLoop.Core.ComponentBody
public import CoreLean.WilsonLoop.Core.EnlargeSitesDistance
public import CoreLean.WilsonLoop.Core.StepInnerOuter

/-!
# The geometry of the reading set of an operation

Core, `def:term-pieces`, `def:evaluation-pairs`(ii), `def:treated-components`(v): the treated components are far from each other, and the first domain of the chain is the reading set with one layer of cubes of the finer grid.

* `Label.TermPieceChain.isPieceGeometry_of_eq`: the geometric hypotheses of a chain whose first domain is formed in this way;
* `OperationSetting.isPieceGeometry`: the same for the chain of an operation.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes Label Label.TermPieceChain

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

/-- **Seven layers of cubes about a small and old component meet no other component** (Core, `def:treated-components`(v)), if the cubes of `𝗋_n` have at least eight cubes of `π_n` in each direction. -/
theorem Label.IsSmallOld.disjoint_enlargeIter_seven {ℓ : Label C n} {P : OperationParams} {X X' : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hX' : X' ∈ ℓ.largeComponents) (hne : X' ≠ X) (hR : 8 ≤ C.R n) :
    Disjoint (enlargeIter 7 X) X' := by
  have hside : (C.pi n ℓ.ord_le).side - 1 + (C.pi n ℓ.ord_le).side * 7 ≤ (C.r n ℓ.ord_le).side * 1 := by
    have h₁ : (C.pi n ℓ.ord_le).side * 8 ≤ (C.r n ℓ.ord_le).side := by
      rw [C.pi_side ℓ.ord_le, C.r_side ℓ.ord_le, mul_right_comm C.M (C.L ^ n) 8]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hR)
    omega
  have h₂ : (C.pi n ℓ.ord_le).unionSites (enlargeIter 7 X) ⊆ ℓ.bodyDomain X 0 := by
    rw [← CubeGrid.enlargeSites_unionSites]
    refine ((C.pi n ℓ.ord_le).enlargeSites_subset_siteNbhd 7 ((C.pi n ℓ.ord_le).unionSites X)).trans ?_
    refine (siteNbhd_mono (subset_refl ((C.pi n ℓ.ord_le).unionSites X)) hside).trans ?_
    refine ((C.r n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites X)).trans ?_
    refine Subset.trans ?_ (componentNbhd_two_subset_bodyDomain (ℓ := ℓ) (X := X) (k := 0))
    exact CubeGrid.unionSites_mono (enlargeIter_mono_left (by norm_num) _)
  refine disjoint_left.2 fun c hc hc' ↦ ?_
  have hx (Y : Finset (C.pi n ℓ.ord_le).Idx) (h : c ∈ Y) : (C.pi n ℓ.ord_le).centre c ∈ (C.pi n ℓ.ord_le).unionSites Y :=
    CubeGrid.mem_unionSites.2 (((C.pi n ℓ.ord_le).cubeOf_centre c).symm ▸ h)
  exact disjoint_left.1 (hX.disjoint_bodyDomain (k := 0) hX' hne (by norm_num)) (h₂ (hx (enlargeIter 7 X) hc)) (hx X' hc')

namespace Label.TermPieceChain

variable {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-- **The geometric hypotheses of a chain** (Core, `def:term-pieces`), whose first domain is `D_*` with one layer of cubes of the finer grid. -/
theorem isPieceGeometry_of_eq (A : TermPieceChain ℓ G P 𝒳) (hR : 8 ≤ C.R n)
    (hY₁ : A.Y₁ = (C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le ℓ.ord_le)).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites (pieceBase (fun X : 𝒳 ↦ X.val) A.D))) :
    A.IsPieceGeometry where
  separated := by
    rintro ⟨X, hX⟩ ⟨X', hX'⟩ hne
    have hne' : X' ≠ X := fun h ↦ hne (Subtype.ext h.symm)
    have h := (A.h𝒳 X hX).disjoint_enlargeIter_seven (A.h𝒳 X' hX').mem_largeComponents hne' hR
    rw [← enlargeIter_enlargeIter 4 3 X, disjoint_enlargeIter_comm] at h
    exact h
  cells := by
    have he : n ≤ C.eM - 1 + n := Nat.le_add_left _ _
    rw [hY₁]
    exact ((C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le ℓ.ord_le)).isUnion_enlargeSites 1 _).of_dvd (C.toScales.grid_side_dvd _ _ he)
  subset := by
    have hdvd : (C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le ℓ.ord_le)).side ∣ (C.pi n ℓ.ord_le).side :=
      C.toScales.grid_side_dvd _ _ (Nat.add_le_add_right (Nat.sub_le _ _) n)
    rw [hY₁]
    refine (CubeGrid.enlargeSites_subset_of_dvd hdvd le_rfl _).trans ?_
    rw [CubeGrid.enlargeSites_unionSites, enlargeIter_one]
  layer := hY₁.ge

end Label.TermPieceChain

/-- **The geometry of the reading set of an operation** (Core, `def:term-pieces`). -/
theorem OperationSetting.isPieceGeometry {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} (S : OperationSetting G K T f c ϖ a C n) (hR : 8 ≤ C.R n) : S.A.IsPieceGeometry :=
  S.A.isPieceGeometry_of_eq hR S.hY₁

end CoreLean.WilsonLoop

end
