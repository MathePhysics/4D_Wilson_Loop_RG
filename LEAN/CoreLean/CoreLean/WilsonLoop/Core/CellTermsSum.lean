module

public import CoreLean.WilsonLoop.Core.CellPartForm
public import CoreLean.WilsonLoop.Core.CellTermsRest
public import CoreLean.WilsonLoop.Core.LargeDomainPart

/-!
# The sum of the forms of the cells

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-energy`, "The kernel of the cell", (P): the sum of the second-order forms of the cells is the polarisation of the torus up to the terms of the domains which are not among the terms of a cell. These domains are large (`CubeGrid.lt_linSize_of_notMem_cellTerms`), so that their terms are exponentially small.

* `CubeGrid.allTerms`, `CubeGrid.otherTerms`: the pairs of a point and a domain, and those which are not among the terms of the cell of the point.
* `polForm_eq_sum_allTerms`: the polarisation of the torus as a sum over the pairs.
* `norm_sum_cellSecondForm_sub_polForm_le`: the sum over the cells against the polarisation.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField RetainedGauge RetainedVariational _root_.CoreLean.GaugeGroup

namespace CubeGrid

variable {n : ℕ} [NeZero n]

open scoped Classical in
/-- The pairs `(z, X)` of a point and a domain with `z ∈ X`. -/
def allTerms (π c : CubeGrid n) : Finset (c.Idx × Finset π.Idx) :=
  (univ ×ˢ Cubes.domains π.num).filter fun p ↦ p.1 ∈ c.pointsIn (π.unionSites p.2)

open scoped Classical in
/-- The pairs `(z, X)` which are not among the terms of the cell of `z`. -/
def otherTerms (π c : CubeGrid n) (ρ : ℕ) : Finset (c.Idx × Finset π.Idx) :=
  (allTerms π c).filter fun p ↦ ¬ p ∈ π.cellTerms c (π.cubeOf (c.centre p.1)) ρ

variable {π c : CubeGrid n}

theorem mem_allTerms {p : c.Idx × Finset π.Idx} : p ∈ allTerms π c ↔ p.2 ∈ Cubes.domains π.num ∧ p.1 ∈ c.pointsIn (π.unionSites p.2) := by
  simp only [allTerms, mem_filter, mem_product, mem_univ, true_and]

/-- The pairs are the terms of the cells and the other pairs. -/
theorem sum_cellTerms_add_sum_otherTerms {V : Type*} [AddCommMonoid V] (ρ : ℕ) (f : c.Idx × Finset π.Idx → V) : ∑ b, ∑ p ∈ π.cellTerms c b ρ, f p + ∑ p ∈ otherTerms π c ρ, f p = ∑ p ∈ allTerms π c, f p := by
  classical
  rw [← sum_filter_add_sum_filter_not (allTerms π c) (fun p ↦ p ∈ π.cellTerms c (π.cubeOf (c.centre p.1)) ρ) f, otherTerms]
  congr 1
  rw [← sum_fiberwise _ fun p : c.Idx × Finset π.Idx ↦ π.cubeOf (c.centre p.1)]
  refine sum_congr rfl fun b _ ↦ sum_congr (ext fun p ↦ ?_) fun _ _ ↦ rfl
  rw [mem_filter, mem_filter, mem_allTerms]
  constructor
  · intro hp
    have h1 := mem_cellTerms.1 hp
    have h2 : π.cubeOf (c.centre p.1) = b := mem_sites.1 (mem_pointsIn.1 h1.2.2.1)
    exact ⟨⟨⟨h1.1, h1.2.1⟩, by rwa [h2]⟩, h2⟩
  · rintro ⟨⟨-, hp⟩, rfl⟩
    exact hp

/-- The other pairs have large domains. -/
theorem lt_linSize_of_mem_otherTerms {ρ D : ℕ} (h₁ : (D + 2) * π.side ≤ ρ) (h₂ : 2 * (2 * ((D + 2) * π.side) + 1) < n) {p : c.Idx × Finset π.Idx} (hp : p ∈ otherTerms π c ρ) : (D : ℝ) < π.linSize p.2 := by
  classical
  obtain ⟨h3, h4⟩ := mem_filter.1 hp
  obtain ⟨h5, h6⟩ := mem_allTerms.1 h3
  exact lt_linSize_of_notMem_cellTerms h₁ h₂ h5 h6 (mem_pointsIn.2 (mem_sites.2 rfl)) h4

end CubeGrid

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {P : PairSpaceParams N C G} {n : ℕ} {hn : n + 1 ≤ C.k}

/-- The domains of a point in the set of all pairs are the domains of the polarisation. -/
theorem pairDomains_allTerms (y : Site (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1))) : pairDomains hn (CubeGrid.allTerms (C.pi (n + 1) hn) (C.cells (n + 1) hn)) y = polDomains C.seqDom hn (levelPoint C.seqDom (n + 1) y) := by
  classical
  refine Subset.antisymm (pairDomains_subset (fun p hp ↦ CubeGrid.mem_allTerms.1 hp) y) fun X hX ↦ ?_
  obtain ⟨F, hF, rfl, z, hz, hyz⟩ := C.exists_of_mem_polDomains hX
  have h1 : z = levelCell hn y := (C.cells (n + 1) hn).centre_injective (C.toScales.emb_injective (hyz.symm.trans (emb_centre_levelCell (hn := hn) y).symm))
  exact mem_image.2 ⟨(z, F), mem_filter.2 ⟨CubeGrid.mem_allTerms.2 ⟨hF, hz⟩, h1⟩, rfl⟩

/-- **The polarisation of the torus as a sum over the pairs of a point and a domain.** -/
theorem polForm_eq_sum_allTerms {c : ZoneChart C.seqDom P.setting.pair Set.univ (n + 1) hn} {E : RegularFamily N (C.pi (n + 1) hn) (C.cells (n + 1) hn)} {r A κ δ : ℝ} (h : HasNearBounds c E.toTermFamily r A κ δ)
    (B₁ B₂ : LBond (zoneT C.seqDom P.setting.pair Set.univ (n + 1) hn) → G.lieCSubmodule P.setting.hG) : polForm C.seqDom c E.toTermFamily B₁ B₂ = ∑ p ∈ CubeGrid.allTerms (C.pi (n + 1) hn) (C.cells (n + 1) hn), iteratedFDeriv ℂ 2 (nearTerm c E.toTermFamily (C.toTorus ((C.pi (n + 1) hn).unionSites p.2)) (C.emb ((C.cells (n + 1) hn).centre p.1))) 0 ![B₁, B₂] := by
  refine Eq.trans ?_ (partialForm_pairDomains h (fun p hp ↦ CubeGrid.mem_allTerms.1 hp) B₁ B₂)
  exact congrArg (fun Φ ↦ iteratedFDeriv ℂ 2 Φ 0 ![B₁, B₂]) ((partialPhi_polDomains C.seqDom c E.toTermFamily).symm.trans (congrArg (partialPhi C.seqDom c E.toTermFamily) (funext (pairDomains_allTerms (C := C) (hn := hn))).symm))

/-- **The sum of the forms of the cells is the polarisation of the torus up to an exponentially small error** (Core, the proof of `lem:cell-energy`, (P)), at the fields of two single bonds: the box of a cell has the radius `ρ ≥ (D + 2) s`, with the side `s` of the cubes of `π_j`, and `θ` is the part of the rate which is spent. -/
theorem exists_norm_sum_cellSecondForm_sub_polForm_le : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {P : PairSpaceParams N C G} {n : ℕ} {hn : n + 1 ≤ C.k} [DecidableEq (LBond (zoneT C.seqDom P.setting.pair Set.univ (n + 1) hn))]
    {c : ZoneChart C.seqDom P.setting.pair Set.univ (n + 1) hn} {E : RegularFamily N (C.pi (n + 1) hn) (C.cells (n + 1) hn)} {r A κ δ θ : ℝ}, HasNearBounds c E.toTermFamily r A κ δ → 0 ≤ δ → 0 ≤ θ → 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ - θ →
    ∀ {ρ D : ℕ}, (D + 2) * (C.pi (n + 1) hn).side ≤ ρ → 2 * (2 * ((D + 2) * (C.pi (n + 1) hn).side) + 1) < C.size → ∀ (b b' : LBond (zoneT C.seqDom P.setting.pair Set.univ (n + 1) hn)) (Z Z' : G.lieCSubmodule P.setting.hG),
      ‖∑ u, cellSecondForm c E ρ u (Pi.single b Z) (Pi.single b' Z') - polForm C.seqDom c E.toTermFamily (Pi.single b Z) (Pi.single b' Z')‖ ≤ C₁ * (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1) : ℝ) ^ 4 * (A * Real.exp (-θ * D)) * (‖Z‖ * ‖Z'‖) := by
  refine ⟨Real.exp 2 * (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)), mul_pos (Real.exp_pos _) (mul_pos (pow_pos two_pos _) (add_pos (pow_pos two_pos _) one_pos)), ?_⟩
  intro N _ G C P n hn _ c E r A κ δ θ h hδ hθ hκ ρ D h₁ h₂ b b' Z Z'
  generalize hBd : (2 : ℝ) ^ 8 * (2 ^ (6 * 2 ^ 10) + 1) = Bd
  have h' := h.largeFamily hθ (D : ℝ)
  have hA' := h'.nonneg
  have hall : ∀ p ∈ CubeGrid.otherTerms (C.pi (n + 1) hn) (C.cells (n + 1) hn) ρ, p.2 ∈ Cubes.domains (C.pi (n + 1) hn).num ∧ p.1 ∈ (C.cells (n + 1) hn).pointsIn ((C.pi (n + 1) hn).unionSites p.2) := fun p hp ↦ CubeGrid.mem_allTerms.1 (mem_filter.1 hp).1
  have hsub := pairDomains_subset hall
  have hlarge : ∀ y, ∀ X ∈ pairDomains hn (CubeGrid.otherTerms (C.pi (n + 1) hn) (C.cells (n + 1) hn) ρ) y, (D : ℝ) ≤ linearSize C.seqDom (n + 1) X := by
    classical
    intro y X hX
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hX
    exact (CubeGrid.lt_linSize_of_mem_otherTerms h₁ h₂ (mem_filter.1 hp).1).le.trans_eq (DomainSeq.linearSize_toTorus_unionSites (D := C.pairSeq) hn (Or.inr (Cubes.mem_domains.1 (hall p (mem_filter.1 hp).1).1))).symm
  have h1 : ∑ u, cellSecondForm c E ρ u (Pi.single b Z) (Pi.single b' Z') - polForm C.seqDom c E.toTermFamily (Pi.single b Z) (Pi.single b' Z') = -partialForm C.seqDom c (largeFamily C.seqDom (n + 1) D E.toTermFamily) (pairDomains hn (CubeGrid.otherTerms (C.pi (n + 1) hn) (C.cells (n + 1) hn) ρ)) (Pi.single b Z) (Pi.single b' Z') := by
    rw [partialForm_largeFamily c E.toTermFamily hlarge, partialForm_pairDomains h hall, polForm_eq_sum_allTerms h, ← CubeGrid.sum_cellTerms_add_sum_otherTerms ρ]
    exact sub_add_cancel_left _ _
  rw [h1, norm_neg, h'.partialForm_eq_sum hsub]
  have h2 : ∀ y ∈ univ, ‖∑ X ∈ pairDomains hn (CubeGrid.otherTerms (C.pi (n + 1) hn) (C.cells (n + 1) hn) ρ) y, iteratedFDeriv ℂ 2 (nearTerm c (largeFamily C.seqDom (n + 1) D E.toTermFamily) X (levelPoint C.seqDom (n + 1) y)) 0 ![Pi.single b Z, Pi.single b' Z']‖ ≤ A * Real.exp (-θ * D) * Real.exp 2 * Bd * (‖Z‖ * ‖Z'‖) := fun y _ ↦ by
    calc _ ≤ ∑ X ∈ pairDomains hn (CubeGrid.otherTerms (C.pi (n + 1) hn) (C.cells (n + 1) hn) ρ) y, A * Real.exp (-θ * D) * Real.exp 2 * Real.exp (-(κ - θ - 1) * linearSize C.seqDom (n + 1) X) * (‖Z‖ * ‖Z'‖) :=
          norm_sum_le_of_le _ fun X hX ↦ (h'.norm_iteratedFDeriv_single_le le_rfl (by linarith only [hδ]) (by rw [mul_zero, zero_mul]; exact zero_le_one) (hsub y hX) b b' Z Z').trans_eq (by rw [neg_zero, zero_mul, Real.exp_zero, mul_one])
      _ ≤ ∑ X ∈ polDomains C.seqDom hn (levelPoint C.seqDom (n + 1) y), A * Real.exp (-θ * D) * Real.exp 2 * Real.exp (-(κ - θ - 1) * linearSize C.seqDom (n + 1) X) * (‖Z‖ * ‖Z'‖) :=
          sum_le_sum_of_subset_of_nonneg (hsub y) fun _ _ _ ↦ by positivity
      _ = A * Real.exp (-θ * D) * Real.exp 2 * (∑ X ∈ polDomains C.seqDom hn (levelPoint C.seqDom (n + 1) y), Real.exp (-(κ - θ - 1) * linearSize C.seqDom (n + 1) X)) * (‖Z‖ * ‖Z'‖) := by rw [mul_sum, sum_mul]
      _ ≤ _ := by
          gcongr
          exact (domain_sum_point C.seqDom hn (by linarith only [hκ]) _).trans_eq hBd
  refine (norm_sum_le_of_le _ h2).trans_eq ?_
  have hcard : ∀ (m : ℕ) [NeZero m], (#(univ : Finset (Site m)) : ℝ) = (m : ℝ) ^ 4 := fun m _ ↦ by
    rw [card_univ, show Fintype.card (Site m) = m ^ 4 from Fintype.card_fun.trans (by rw [ZMod.card, Fintype.card_fin]), Nat.cast_pow]
  rw [sum_const, nsmul_eq_mul, hcard]
  ring

end CoreLean.WilsonLoop

end
