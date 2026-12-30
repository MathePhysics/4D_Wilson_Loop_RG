module

public import CoreLean.WilsonLoop.Core.CellFormSymm
public import CoreLean.WilsonLoop.Core.PartialPolarisation

/-!
# The second-order form of a set of terms as the form of a part

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-energy`, "The kernel of the cell": a set of pairs of a point `z` of `T^{(j)}` and a domain `X ∋ z` is a part of the terms of the polarisation (`partialForm`), so that its form has coefficients with the Ward identity, the symmetry, and the decay (`exists_coefficients`).

* `pairDomains`: the domains of a point in a set of pairs.
* `partialForm_pairDomains`: the form of the part is the sum of the second derivatives over the pairs.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField RetainedGauge RetainedVariational _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {P : PairSpaceParams N C G} {n : ℕ} {hn : n + 1 ≤ C.k}

/-- The point of `T^{(j)}` of upstream's index `y`. -/
def levelCell (hn : n + 1 ≤ C.k) (y : Site (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1))) : (C.cells (n + 1) hn).Idx :=
  C.siteAt hn (levelPoint C.seqDom (n + 1) y)

theorem emb_centre_levelCell (y : Site (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1))) : C.emb ((C.cells (n + 1) hn).centre (levelCell hn y)) = levelPoint C.seqDom (n + 1) y :=
  C.emb_centre_siteAt hn (levelPoint_mem_lattice C.seqDom hn y)

theorem levelCell_bijective : Function.Bijective (levelCell (C := C) hn) := by
  refine ⟨fun y y' h ↦ RetainedUnit.levelPoint_injective C.seqDom hn ?_, fun z ↦ ⟨Site.cast (C.toScales.cellNum_eq_nn hn) z, ?_⟩⟩
  · rw [← emb_centre_levelCell (hn := hn) y, h, emb_centre_levelCell]
  · exact (congrArg (fun x : Site _ ↦ x.cast (C.toScales.cellNum_eq_nn hn).symm) (RetainedInteriorStraddling.levelCoordinates C.seqDom hn _)).trans (Site.cast_symm_cast _ _)

open scoped Classical in
/-- **The domains of a point in a set of pairs of points and domains.** -/
def pairDomains (hn : n + 1 ≤ C.k) (T : Finset ((C.cells (n + 1) hn).Idx × Finset (C.pi (n + 1) hn).Idx)) (y : Site (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1))) : Finset (Set (Tor (ellT C.seqDom.L C.seqDom.mT))) :=
  (T.filter fun p ↦ p.1 = levelCell hn y).image fun p ↦ C.toTorus ((C.pi (n + 1) hn).unionSites p.2)

/-- The domains of a point are domains of the polarisation. -/
theorem pairDomains_subset {T : Finset ((C.cells (n + 1) hn).Idx × Finset (C.pi (n + 1) hn).Idx)} (hT : ∀ p ∈ T, p.2 ∈ Cubes.domains (C.pi (n + 1) hn).num ∧ p.1 ∈ (C.cells (n + 1) hn).pointsIn ((C.pi (n + 1) hn).unionSites p.2)) (y : Site (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1))) :
    pairDomains hn T y ⊆ polDomains C.seqDom hn (levelPoint C.seqDom (n + 1) y) := by
  classical
  intro X hX
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hX
  obtain ⟨hpT, hpy⟩ := mem_filter.1 hp
  refine (mem_polDomains C.seqDom hn _ _).2 ⟨(DomainSeq.isLocDomain_iff (D := C.pairSeq) hn).2 ⟨p.2, Or.inr (Cubes.mem_domains.1 (hT p hpT).1), rfl⟩, ?_⟩
  rw [← emb_centre_levelCell (hn := hn) y, ← hpy]
  exact Scales.emb_mem_toTorus.2 (CubeGrid.mem_pointsIn.1 (hT p hpT).2)

/-- The terms at the points of their domains are holomorphic at the trivial data. -/
theorem HasNearBounds.analyticAt_nearTerm {c : ZoneChart C.seqDom P.setting.pair Set.univ (n + 1) hn} {E : RegularFamily N (C.pi (n + 1) hn) (C.cells (n + 1) hn)} {r A κ δ : ℝ} (h : HasNearBounds c E.toTermFamily r A κ δ) : ∀ X ∈ Cubes.domains (C.pi (n + 1) hn).num, ∀ z ∈ (C.cells (n + 1) hn).pointsIn ((C.pi (n + 1) hn).unionSites X), AnalyticAt ℂ (nearTerm c E.toTermFamily (C.toTorus ((C.pi (n + 1) hn).unionSites X)) (C.emb ((C.cells (n + 1) hn).centre z))) 0 := fun X hX z hz ↦ by
  classical
  obtain ⟨y, rfl⟩ := levelCell_bijective.2 z
  have hy := pairDomains_subset (hn := hn) (T := {(levelCell hn y, X)}) (fun p hp ↦ by rw [mem_singleton.1 hp]; exact ⟨hX, hz⟩) y (mem_image.2 ⟨(levelCell hn y, X), mem_filter.2 ⟨mem_singleton_self _, rfl⟩, rfl⟩)
  rw [emb_centre_levelCell]
  exact h.analyticAt y _ hy 0 (by rw [norm_zero]; exact h.pos)

/-- **The form of the part of a set of pairs** (Core, the proof of `lem:cell-energy`, "The kernel of the cell") is the sum of the second derivatives of its terms. -/
theorem partialForm_pairDomains {c : ZoneChart C.seqDom P.setting.pair Set.univ (n + 1) hn} {E : RegularFamily N (C.pi (n + 1) hn) (C.cells (n + 1) hn)} {r A κ δ : ℝ} (h : HasNearBounds c E.toTermFamily r A κ δ) {T : Finset ((C.cells (n + 1) hn).Idx × Finset (C.pi (n + 1) hn).Idx)}
    (hT : ∀ p ∈ T, p.2 ∈ Cubes.domains (C.pi (n + 1) hn).num ∧ p.1 ∈ (C.cells (n + 1) hn).pointsIn ((C.pi (n + 1) hn).unionSites p.2)) (B₁ B₂ : LBond (zoneT C.seqDom P.setting.pair Set.univ (n + 1) hn) → G.lieCSubmodule P.setting.hG) :
    partialForm C.seqDom c E.toTermFamily (pairDomains hn T) B₁ B₂ = ∑ p ∈ T, iteratedFDeriv ℂ 2 (nearTerm c E.toTermFamily (C.toTorus ((C.pi (n + 1) hn).unionSites p.2)) (C.emb ((C.cells (n + 1) hn).centre p.1))) 0 ![B₁, B₂] := by
  classical
  rw [h.partialForm_eq_sum (pairDomains_subset hT), ← sum_fiberwise T Prod.fst]
  refine Fintype.sum_bijective _ (levelCell_bijective (C := C) (hn := hn)) _ _ fun y ↦ ?_
  refine (sum_image fun p hp q hq hpq ↦ Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm) (CubeGrid.unionSites_injective (Scales.toTorus_injective hpq))).trans (sum_congr rfl fun p hp ↦ ?_)
  rw [← emb_centre_levelCell (hn := hn) y, (mem_filter.1 hp).2]

/-- The form of a cell is the form of the part of its terms. -/
theorem partialForm_cellTerms {c : ZoneChart C.seqDom P.setting.pair Set.univ (n + 1) hn} {E : RegularFamily N (C.pi (n + 1) hn) (C.cells (n + 1) hn)} {r A κ δ : ℝ} (h : HasNearBounds c E.toTermFamily r A κ δ) (ρ : ℕ) (b : (C.pi (n + 1) hn).Idx)
    (B₁ B₂ : LBond (zoneT C.seqDom P.setting.pair Set.univ (n + 1) hn) → G.lieCSubmodule P.setting.hG) : partialForm C.seqDom c E.toTermFamily (pairDomains hn ((C.pi (n + 1) hn).cellTerms (C.cells (n + 1) hn) b ρ)) B₁ B₂ = cellSecondForm c E ρ b B₁ B₂ :=
  partialForm_pairDomains h (fun _ hp ↦ ⟨(CubeGrid.mem_cellTerms.1 hp).1, (CubeGrid.mem_cellTerms.1 hp).2.1⟩) B₁ B₂

end CoreLean.WilsonLoop

end
