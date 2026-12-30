module

public import CoreLean.WilsonLoop.Core.CellCentreDistance
public import CoreLean.WilsonLoop.Core.CellPartForm
public import CoreLean.WilsonLoop.Lattice.ConfigCastGroup

/-!
# The kernel of the cell at the origin

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-energy`, "The kernel of the cell": the coefficients of the second-order form of the terms of the cell at the origin have the properties (W), (S), (Perm), and (Dec) of `IsCellKernel`.

* `zoneMove_coordPerm`: the permutation of the bonds of the chart by a permutation of the coordinates is `bondPermAbout` at the origin.
* `card_cellBase_le`, `dist_cellBase_le`: the points of the cell at the origin, their number and their distance from the origin.
* `exists_cellKernel`: the coefficients of the form of the cell at the origin and their kernel.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField RetainedGauge RetainedVariational _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- The permutation of the bonds of the chart by a permutation `σ` of the coordinates is the one about the origin by `σ⁻¹`. -/
theorem zoneMove_coordPerm {S : SeqDom} {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k) {m : ℕ} [NeZero m] (hm : nn (hS S) S.mT S.k j = m) (σ : Equiv.Perm (Fin 4)) :
    zoneMove S Q hj hm (LatticeSymm.coordPerm σ) = bondPermAbout S Q hj σ⁻¹ 0 := by
  subst hm
  refine Equiv.ext fun b ↦ ?_
  obtain ⟨⟨μ, x⟩, rfl⟩ := (zoneBondEquiv S Q hj).surjective b
  have h1 := bondPermAbout_zoneBond (S := S) (Q := Q) (hj := hj) σ⁻¹ 0 x μ
  rw [add_zero, add_zero] at h1
  rw [zoneBondEquiv_apply, h1, zoneMove, Equiv.trans_apply, Equiv.trans_apply, levelBondEquiv_symm_zoneBond, LatticeSymm.bondPerm_symm_apply, levelBondEquiv_apply]
  have h2 : (LatticeSymm.coordPerm σ).invSite x = x ∘ σ := by
    funext ν
    simp [LatticeSymm.invSite, LatticeSymm.eps]
  have h3 : (LatticeSymm.coordPerm σ).preBond (μ, x) = (σ.symm μ, x ∘ σ) := by
    rw [← h2]
    exact if_pos rfl
  exact congrArg (fun p : Fin 4 × Site _ ↦ zoneBond S Q hj p.2 p.1) h3

variable {C : CubeSystem} {n : ℕ} {hn : n + 1 ≤ C.k}

/-- The points of `T^{(j)}` in the cell at the origin. -/
def cellBase (C : CubeSystem) (hn : n + 1 ≤ C.k) : Finset (Site (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1))) :=
  univ.filter fun y ↦ levelCell hn y ∈ (C.cells (n + 1) hn).pointsIn ((C.pi (n + 1) hn).sites 0)

/-- The cell at the origin has at most `M⁴` points. -/
theorem card_cellBase_le : #(cellBase C hn) ≤ (C.L ^ C.eM) ^ 4 := by
  refine (card_le_card_of_injOn (levelCell hn) (fun y hy ↦ (mem_filter.1 hy).2) levelCell_bijective.1.injOn).trans_eq ?_
  have h1 := CubeGrid.card_pointsIn_unionSites (C.cells_side_dvd_pi hn) {0}
  have h2 : (C.pi (n + 1) hn).unionSites {0} = (C.pi (n + 1) hn).sites 0 := by
    ext x
    rw [CubeGrid.mem_unionSites, mem_singleton, CubeGrid.mem_sites]
  rw [h2, card_singleton, one_mul] at h1
  rw [h1]
  change (C.L ^ (C.eM + (n + 1)) / C.L ^ (n + 1)) ^ 4 = _
  rw [pow_add, Nat.mul_div_cancel _ (pow_pos C.L_pos _)]

/-- The points of the cell at the origin are within the block size `M` of the origin. -/
theorem dist_cellBase_le {y : Site (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1))} (hy : y ∈ cellBase C hn) : dist (levelPoint C.seqDom (n + 1) y) (levelPoint C.seqDom (n + 1) 0) / sp C.seqDom.L C.seqDom.k (n + 1) ≤ (C.seqDom.L : ℝ) ^ C.seqDom.mM := by
  have h0 : levelCell hn 0 = 0 :=
    (congrArg (fun x : Site _ ↦ x.cast (C.toScales.cellNum_eq_nn hn).symm) (RetainedInteriorStraddling.levelCoordinates C.seqDom hn _)).trans (Site.cast_zero _)
  have h1 := mem_siteBox.1 (CubeGrid.mem_pointsIn.1 (mem_filter.1 hy).2)
  have h2 : (C.pi (n + 1) hn).centre 0 = (C.cells (n + 1) hn).centre 0 := (funext fun _ ↦ blockCtr_zero : (C.pi (n + 1) hn).centre 0 = 0).trans (funext fun _ ↦ blockCtr_zero : (C.cells (n + 1) hn).centre 0 = 0).symm
  rw [h2] at h1
  have h3 : C.L ^ (n + 1) * Blocks.dinf (levelCell hn y) 0 ≤ C.L ^ (n + 1) * C.L ^ C.eM := by
    refine (C.toScales.dinf_centre_cells hn (levelCell hn y) 0).symm.trans_le (h1.trans ?_)
    change (C.L ^ (C.eM + (n + 1)) - 1) / 2 ≤ _
    rw [pow_add, mul_comm]
    omega
  have h4 := Nat.le_of_mul_le_mul_left h3 (pow_pos C.L_pos _)
  rw [← emb_centre_levelCell (hn := hn) y, ← emb_centre_levelCell (hn := hn) 0, h0]
  refine (div_le_iff₀ (Lattices.sp_pos C.seqDom.Lpos _)).2 ((C.toScales.dist_emb_centre_cells hn (levelCell hn y) 0).trans_le ((mul_le_mul_of_nonneg_right ?_ (C.toScales.spacing_pos _).le).trans_eq (congrArg _ (C.toScales.sp_eq_spacing _).symm)))
  exact_mod_cast h4

/-- **The kernel of the cell at the origin** (Core, the proof of `lem:cell-energy`, "The kernel of the cell"): for a simple group there is a number `C₀`, which depends on the group only, such that the form of the cell at the origin has coefficients which decay from the origin with the constant `C₀ M⁴ A`,
and their kernel about the origin has the properties (W), (S), (Perm), and (Dec). -/
theorem exists_cellKernel (hG : G.LieInput) (hsimple : SimpleLie hG) [CompactSpace G.carrier] [ConnectedSpace G.carrier] :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {C : CubeSystem} {P : PairSpaceParams N C G} {n : ℕ} {hn : n + 1 ≤ C.k} {P₀ : DerivedConstants P.setting.hG C.L} {E : RegularFamily N (C.pi (n + 1) hn) (C.cells (n + 1) hn)} {α₀ α₁ E₀ κ r : ℝ} {hr : G.IsLogRadius r} {K : MinimiserConstants G r C.L} {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R]
      {c : ZoneChart C.seqDom P.setting.pair Set.univ (n + 1) hn} {r' A κ' δ : ℝ},
      E.IsRegular G (fun X ↦ pairSpace P (n + 1) ((C.pi (n + 1) hn).unionSites X) α₀ α₁ α₀) E₀ κ → K.IsMinimalOrbit hr P.setting.hG → K.Fits (DomainSeq.torus C.toScales e he R (n + 1) hn) → 27 ≤ R → C.L ≤ C.L ^ e → P₀.Good → P.setting.consts.SameNumbers P₀ → 28 ≤ C.L → 0 < α₀ → 0 < α₁ →
      HasNearBounds c E.toTermFamily r' A κ' δ → 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ' → ∀ {ρ : ℝ}, 0 ≤ ρ → 2 * ρ ≤ δ → 2 * ρ * (C.L : ℝ) ^ C.eM ≤ 1 → ∀ ρ₀ : ℕ,
      ∃ Pc : LBond (zoneT C.seqDom P.setting.pair Set.univ (n + 1) hn) → LBond (zoneT C.seqDom P.setting.pair Set.univ (n + 1) hn) → ℂ,
        (∀ B₁ B₂, cellSecondForm c E ρ₀ 0 B₁ B₂ = ∑ b, ∑ b', Pc b b' * Matrix.trace ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ))) ∧
        IsDecayingCoeff Pc 0 (C₀ * ((C.L : ℝ) ^ C.eM) ^ 4 * A) ρ ∧ IsCellKernel (partialKernel Pc 0) (C₀ * ((C.L : ℝ) ^ C.eM) ^ 4 * A) ρ := by
  obtain ⟨C₀, hC₀, hcoeff⟩ := exists_coefficients hG G.isClosed_mats hsimple
  refine ⟨C₀, hC₀, fun {C P n hn P₀ E α₀ α₁ E₀ κ r hr K e he R _ c r' A κ' δ} hE H hK hR hLe hP₀ hP hL hα₀ hα₁ h hκ {ρ} hρ hρδ hρM ρ₀ ↦ ?_⟩
  obtain ⟨T, hT, hT0, -⟩ := exists_herm (G.lieCSubmodule hG) (fun X hX ↦ GaugeGroup.conjTranspose_mem_lieC hX) hsimple.2.choose_spec.1 fun h0 ↦ by
    obtain ⟨Y, -, hY⟩ := hsimple.2.choose_spec.2
    exact hY (by rw [h0, zero_mul, mul_zero, sub_zero])
  have hA := h.nonneg
  have hsub := pairDomains_subset (hn := hn) (T := (C.pi (n + 1) hn).cellTerms (C.cells (n + 1) hn) 0 ρ₀) fun p hp ↦ ⟨(CubeGrid.mem_cellTerms.1 hp).1, (CubeGrid.mem_cellTerms.1 hp).2.1⟩
  have hbase : ∀ y, y ∉ cellBase C hn → pairDomains hn ((C.pi (n + 1) hn).cellTerms (C.cells (n + 1) hn) 0 ρ₀) y = ∅ := fun y hy ↦ by
    refine image_eq_empty.2 (filter_eq_empty_iff.2 fun p hp hpy ↦ hy (mem_filter.2 ⟨mem_univ _, ?_⟩))
    rw [← hpy]
    exact (CubeGrid.mem_cellTerms.1 hp).2.2.1
  obtain ⟨Pc, hPc, hdec⟩ := hcoeff h hsub hκ hρ hρδ hρM hbase (p := 0) fun y hy ↦ dist_cellBase_le hy
  have hform : ∀ B₁ B₂, cellSecondForm c E ρ₀ 0 B₁ B₂ = ∑ b, ∑ b', Pc b b' * Matrix.trace ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ)) := fun B₁ B₂ ↦ (partialForm_cellTerms h ρ₀ 0 B₁ B₂).symm.trans (hPc B₁ B₂)
  have hcard : C₀ * #(cellBase C hn) * A ≤ C₀ * ((C.L : ℝ) ^ C.eM) ^ 4 * A :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast card_cellBase_le) hC₀.le) hA
  have hdec' : IsDecayingCoeff Pc 0 (C₀ * ((C.L : ℝ) ^ C.eM) ^ 4 * A) ρ := ⟨hdec.ward, hdec.symm, fun b b' ↦ (hdec.norm_le b b').trans (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le)⟩
  have ha : ∀ X ∈ Cubes.domains (C.pi (n + 1) hn).num, ∀ z ∈ (C.cells (n + 1) hn).pointsIn ((C.pi (n + 1) hn).unionSites X), AnalyticAt ℂ (nearTerm c E.toTermFamily (C.toTorus ((C.pi (n + 1) hn).unionSites X)) (C.emb ((C.cells (n + 1) hn).centre z))) 0 := fun X hX z hz ↦ by
    obtain ⟨y, rfl⟩ := levelCell_bijective.2 z
    have hy := pairDomains_subset (hn := hn) (T := {(levelCell hn y, X)}) (fun p hp ↦ by rw [mem_singleton.1 hp]; exact ⟨hX, hz⟩) y (mem_image.2 ⟨(levelCell hn y, X), mem_filter.2 ⟨mem_singleton_self _, rfl⟩, rfl⟩)
    rw [emb_centre_levelCell]
    exact h.analyticAt y _ hy 0 (by rw [norm_zero]; exact h.pos)
  refine ⟨Pc, hform, hdec', hdec'.isCellKernel (by positivity) hρ hT hT0 hform fun σ B₁ B₂ ↦ ?_⟩
  have hσ := zoneMove_coordPerm P.setting.pair hn (C.pairSeq.cellNum_eq_nn hn).symm σ⁻¹
  rw [inv_inv] at hσ
  rw [← hσ]
  exact hE.cellSecondForm_coordPerm H hK hR hLe hP₀ hP hL hα₀ hα₁ c ha ρ₀ σ⁻¹ B₁ B₂

end CoreLean.WilsonLoop

end
