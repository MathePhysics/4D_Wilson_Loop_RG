module

public import CoreLean.WilsonLoop.Core.LabelBoundaryTerm
public import CoreLean.WilsonLoop.Core.StepTorusTerms

@[expose] public section

/-!
# The families of regular terms which a step creates

Core, `thm:step-density`(ii): the families of regular terms of the new scale are the family `𝐄^{(n+1)}` of `thm:small-field-step` and the family `𝐄_g^{(n+1)}` of
`thm:collected-step`, both formed on the torus.

* `regularFamilyOf`: a family of terms on the sets of the torus as a family of regular terms of a density.
* `gset_eq_toTorus`: the two descriptions of a union of cubes of `π_{n+1}`.
* `finsum_points_eq`: the sum over the points of `T^{(n+1)}` in a union of cubes.
* `sum_regularFamilyOf_eq`: the sum of the new terms of a polymer over its points, at the restriction of the background of a step in a region.
-/

open Finset MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq
open WalkFamilies.ActStep GridMaps

variable {N : ℕ} {C : CubeSystem} {R : ℕ} [NeZero R] (D : DomainSeq C.toScales C.eM C.eM_le_mT R) {n : ℕ} (hk : n + 1 ≤ C.k)

/-- **A family of terms on the sets of the torus as a family of regular terms of a density**: the term of a union of cubes of `π_{n+1}` at the centre of a cell. -/
def regularFamilyOf (E : TermFamily (N := N) D.toSeqDom) : RegularFamily N (C.pi (n + 1) hk) (C.cells (n + 1) hk) :=
  ⟨fun F q z => E (C.toTorus ((C.pi (n + 1) hk).unionSites F)) (pairOnEquiv (D.ef_preimage_toTorus _) q) (C.emb ((C.cells (n + 1) hk).centre z))⟩

/-- The term at the pair of a configuration. -/
theorem regularFamilyOf_ofCurrent [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (E : TermFamily (N := N) D.toSeqDom) (F : Finset (C.pi (n + 1) hk).Idx)
    (U : Config N C.size) (z : (C.cells (n + 1) hk).Idx) :
    regularFamilyOf D hk E F (PairOn.ofCurrent (C.spacing 0) hG _ U) z =
      E (C.toTorus ((C.pi (n + 1) hk).unionSites F)) (currentPair D.toSeqDom hG _ (U.cast D.size_eq_N0)) (C.emb ((C.cells (n + 1) hk).centre z)) := by
  have h1 := pairOnEquiv_symm_currentPair D hG (D.ef_preimage_toTorus ((C.pi (n + 1) hk).unionSites F)) U
  rw [show PairConcrete.aC D.toSeqDom = ((C.spacing 0 : ℝ) : ℂ) from congrArg _ D.a0_toSeqDom] at h1
  exact congrArg (fun q => E (C.toTorus ((C.pi (n + 1) hk).unionSites F)) q (C.emb ((C.cells (n + 1) hk).centre z)))
    ((congrArg _ h1.symm).trans (Equiv.apply_symm_apply _ _))

/-- **The two descriptions of a union of cubes of `π_i`** as a subset of the torus. -/
theorem gset_eq_toTorus {i : ℕ} (hi : i ≤ C.k) (F : Finset (C.pi i hi).Idx) : gset D.toSeqDom i F = C.toTorus ((C.pi i hi).unionSites F) := by
  have hmn : D.toSeqDom.mM + i ≤ D.toSeqDom.mT + D.toSeqDom.k := by
    have h1 : C.eM ≤ C.mT := C.eM_le_mT
    change C.eM + i ≤ C.mT + C.k
    omega
  have h1 := isCubeUnion_gset (S := D.toSeqDom) hi F
  have h2 := D.isCubeUnion_gridSide_toTorus_unionSites hmn F
  have h3 : RetainedSmallField.fineSet D.toSeqDom (gset D.toSeqDom i F) =
      RetainedSmallField.fineSet D.toSeqDom (C.toTorus ((C.pi i hi).unionSites F)) := by
    ext x
    obtain ⟨y, rfl⟩ := exists_cast_eq D x
    refine (ef_mem_gset_iff (S := D.toSeqDom) hi).trans ((iff_of_eq (congrArg (· ∈ F) (cubeOf_stepGrid D hi y))).trans (mem_unionSites.symm.trans ?_))
    rw [← Scales.emb_mem_toTorus, ← DomainSeq.ef_cast_eq_emb D y]
    rfl
  exact (cubeUnion_sub hmn h1 h2 h3.subset).antisymm (cubeUnion_sub hmn h2 h1 h3.ge)

/-- **The sum over the points of `T^{(n+1)}` in a set** is the sum over the cells with their centres in the set. -/
theorem finsum_points_eq (X : Finset (Site C.size)) (f : Tor (ellT C.L C.mT) → ℂ) :
    ∑ᶠ (z : Tor (ellT C.L C.mT)) (_ : z ∈ D.toSeqDom.TL (n + 1) ∩ C.toTorus X), f z =
      ∑ c ∈ (C.cells (n + 1) hk).pointsIn X, f (C.emb ((C.cells (n + 1) hk).centre c)) := by
  have hinj : Function.Injective fun c ↦ C.emb ((C.cells (n + 1) hk).centre c) := Scales.emb_injective.comp centre_injective
  have hset : (D.toSeqDom.TL (n + 1) ∩ C.toTorus X : Set (Tor (ellT C.L C.mT))) = (fun c ↦ C.emb ((C.cells (n + 1) hk).centre c)) '' ((C.cells (n + 1) hk).pointsIn X : Set _) := by
    ext z
    constructor
    · rintro ⟨hz, hzX⟩
      obtain ⟨c, hc⟩ := (Scales.mem_lat_iff_exists_centre C.toScales (by have := C.eM_le_mT; omega)).1 hz
      exact ⟨c, mem_coe.2 (mem_pointsIn.2 (Scales.emb_mem_toTorus.1 (hc.symm ▸ hzX))), hc⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨Scales.emb_mem_T_iff.2 (inLat_centre rfl c), Scales.emb_mem_toTorus.2 (mem_pointsIn.1 (mem_coe.1 hc))⟩
  have h2 : ∀ A : Set (Tor (ellT C.L C.mT)), A = (fun c ↦ C.emb ((C.cells (n + 1) hk).centre c)) '' ((C.cells (n + 1) hk).pointsIn X : Set _) →
      ∑ᶠ (z : Tor (ellT C.L C.mT)) (_ : z ∈ A), f z = ∑ c ∈ (C.cells (n + 1) hk).pointsIn X, f (C.emb ((C.cells (n + 1) hk).centre c)) := by
    rintro _ rfl
    rw [finsum_mem_image hinj.injOn, finsum_mem_coe_finset]
  exact h2 _ hset

/-- **The sum of the new terms of a polymer over its points** (Core, `eq:regular-sum`): for a family on the torus whose term at the pair of `U` is, at every point, the
term at every point of a second family on another sequence of domains. -/
theorem sum_regularFamilyOf_eq {R' : ℕ} [NeZero R'] (D' : DomainSeq C.toScales C.eM C.eM_le_mT R') [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    {E : TermFamily (N := N) D'.toSeqDom} {F : Finset (C.pi (n + 1) hk).Idx} {U : Config N C.size} {f : Tor (ellT C.L C.mT) → ℂ}
    (h : ∀ z z', E (gset D.toSeqDom (n + 1) F) (currentPair D'.toSeqDom hG _ (U.cast D'.size_eq_N0)) z' = f z) :
    ∑ z ∈ (C.cells (n + 1) hk).pointsIn ((C.pi (n + 1) hk).unionSites F), regularFamilyOf D' hk E F (PairOn.ofCurrent (C.spacing 0) hG _ U) z =
      ∑ᶠ (z : Tor (ellT C.L C.mT)) (_ : z ∈ D.toSeqDom.TL (n + 1) ∩ gset D.toSeqDom (n + 1) F), f z := by
  rw [gset_eq_toTorus D hk F, finsum_points_eq D hk]
  refine sum_congr rfl fun z _ => (regularFamilyOf_ofCurrent D' hk hG E F U z).trans ?_
  rw [gset_eq_toTorus D hk F] at h
  exact h _ _

end WilsonLoop

end CoreLean

end
