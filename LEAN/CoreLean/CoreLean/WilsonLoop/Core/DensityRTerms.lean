module

public import CoreLean.WilsonLoop.Core.DensityTermZones
public import CoreLean.WilsonLoop.Core.RPartLink
public import CoreLean.WilsonLoop.Core.OpenDomains
public import CoreLean.WilsonLoop.Core.CollectedTerms

@[expose] public section

/-!
# The `𝐑`-terms of a density as terms of a step

Core, `cor:layer-r-potentials` with its refinement for uncollected domains, for the terms `(j, X)` of the `𝐑`-part of a density: `1 ≤ j ≤ n`, the domain `X` lies in `Λ_j^{∼-1}`, and it is not
collected.

* `RTermFamily.HasOpenDomains.castGrid`: open domains on the lattice of the step.
* `CoreTerm.rTerm_mem_Ω`: the points within the distance `21Ma_j` of `X^{∼3}` lie in `Ω_j`.
* `CoreTerm.rTerm_oldScale_le`: the layers which `X^{∼3}` meets have an index less than `j + D_j`.
* `CoreTerm.IsDensityTerm.rFam_isBounded`, `CoreTerm.IsDensityTerm.rTerm_facts`: the terms are old terms with the bound `ϱ_je^{-κd_j(X)}`, invariant at real pairs.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

omit [NeZero N] in
/-- Open domains are open on a lattice with the same number of sites. -/
theorem RTermFamily.HasOpenDomains.castGrid {n n' : ℕ} [NeZero n] [NeZero n'] {π : CubeGrid n} {R : RTermFamily N π} (h : R.HasOpenDomains G) (e : n = n') (π' : CubeGrid n')
    (hs : π'.side = π.side) : (R.castGrid e π' hs).HasOpenDomains G := by
  subst e
  obtain rfl := CubeGrid.eq_of_side hs
  exact h

variable [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {R₀ : ℕ} [NeZero R₀] {t : CoreTerm C G n} {D : DomainSeq C.toScales C.eM C.eM_le_mT R₀} {hn : n ≤ D.toSeqDom.k}
  {c : DensityConstants C G} {Dc : DensityCouplings N C} {Sp : DensitySpaces N C} {i : FinerIdx (S := D.toSeqDom) hn}

namespace CoreTerm

/-- A site of `X^{∼3}` has a site of `X` within three sides of a cube of `π_j`. -/
theorem exists_mem_of_mem_dom {x : Site C.size} (hx : (x.cast D.size_eq_N0 : Site (SequenceAverages.N0 D.toSeqDom)) ∈ RetainedSmallField.fineSet D.toSeqDom i.dom) :
    ∃ y : Site C.size, (FinerIdx.grid (S := D.toSeqDom) hn i.1).cubeOf (y.cast D.size_eq_N0) ∈ i.2 ∧ dinf x y ≤ 3 * (C.M * C.L ^ (i.1 : ℕ)) := by
  obtain ⟨c', hc, hnear⟩ := Cubes.mem_enlargeIter.1 ((i.mem_dom_iff).1 hx)
  obtain ⟨y, hy, hd⟩ := (FinerIdx.grid (S := D.toSeqDom) hn i.1).exists_cubeOf_eq_dinf_le (Cubes.near_comm.1 hnear)
  obtain ⟨y, rfl⟩ := exists_cast_eq D y
  refine ⟨y, hy ▸ hc, ?_⟩
  rw [dinf_cast] at hd
  exact hd.trans_eq (congrArg (3 * ·) (pow_add C.L C.eM (i.1 : ℕ)))

/-- **The points near the domain of a term of the `𝐑`-part lie in `Ω_j`**: those within the distance `21Ma_j` of `X^{∼3}`. -/
theorem rTerm_mem_Ω (hi : i ∈ t.action.rIdx t.label D hn) (hR : 24 ≤ C.R i.1) {x z : Site C.size}
    (hx : (x.cast D.size_eq_N0 : Site (SequenceAverages.N0 D.toSeqDom)) ∈ RetainedSmallField.fineSet D.toSeqDom i.dom) (hz : dinf x z ≤ 21 * (C.M * C.L ^ (i.1 : ℕ))) :
    z ∈ t.label.Ω i.1 := by
  obtain ⟨-, -, h1, -⟩ := (t.action.mem_rIdx t.label D hn).1 hi
  obtain ⟨y, hy, hd⟩ := exists_mem_of_mem_dom hx
  have hy' : y ∈ t.label.innerΛ i.1 ((Nat.lt_succ_iff.1 i.1.2).trans hn) := h1 (CubeGrid.mem_unionSites.2 ((TermAction.sameCubes_grid D hn i y).1 hy))
  have h2 : dinf y z ≤ (C.r i.1 ((Nat.lt_succ_iff.1 i.1.2).trans hn)).side := by
    refine (Blocks.dinf_triangle y x z).trans ((Nat.add_le_add ((Blocks.dinf_comm y x).trans_le hd) hz).trans ?_)
    rw [CubeSystem.r_side]
    calc 3 * (C.M * C.L ^ (i.1 : ℕ)) + 21 * (C.M * C.L ^ (i.1 : ℕ)) = 24 * (C.M * C.L ^ (i.1 : ℕ)) := by ring
      _ ≤ C.R i.1 * (C.M * C.L ^ (i.1 : ℕ)) := Nat.mul_le_mul_right _ hR
      _ = C.M * C.R i.1 * C.L ^ (i.1 : ℕ) := by ring
  exact t.label.Λ_subset_Ω _ (CubeGrid.unionSites_inner_subset _ (CubeGrid.mem_unionSites_of_mem_shrink hy' h2))

/-- **The layers of an uncollected domain** (Core, the proof of `cor:layer-r-potentials`, the refinement): `X^{∼3}` does not meet `Ω_{j+D_j}`, and the blocks of the old sequence there have
scales less than `j + D_j`. -/
theorem rTerm_oldScale_le (hcol : t.action.IsCollection t.label c.collection) (hi : i ∈ t.action.rIdx t.label D hn) (hD : ∀ l ≤ n, D.Ω l = t.label.Ω l) {mw : ℕ}
    (hmw' : mw ≤ (oldSeq D.toSeqDom n).mM) (hC : RetainedBaseCells (oldSeq D.toSeqDom n) mw) {x : Site (SequenceAverages.N0 D.toSeqDom)}
    (hx : x ∈ RetainedSmallField.fineSet D.toSeqDom i.dom) : oldScale D.toSeqDom n mw hmw' hC x ≤ min n (i.1 + c.collection.depth C i.1 - 1) := by
  obtain ⟨hm, hn'⟩ := mem_Omega_sc_walk D.toSeqDom n mw hmw' hC x
  change D.toSeqDom.ef x ∈ D.toSeqDom.Ω (oldScale D.toSeqDom n mw hmw' hC x) at hm
  change oldScale D.toSeqDom n mw hmw' hC x ≤ n at hn'
  refine le_min hn' ?_
  by_contra hlt
  have hd := c.collection.two_le_depth (C := C) i.1
  obtain ⟨x, rfl⟩ := exists_cast_eq D x
  obtain ⟨-, h1, -, hnc⟩ := (t.action.mem_rIdx t.label D hn).1 hi
  rw [hcol i.1 _ h1 (Nat.lt_succ_iff.1 i.1.2)] at hnc
  have hle : c.collection.collectScale C i.1 ≤ n := by
    change (i.1 : ℕ) + c.collection.depth C i.1 ≤ n
    omega
  refine hnc ⟨hle, Finset.not_disjoint_iff.2 ⟨x, ?_, ?_⟩⟩
  · have h4 := C.unionSites_enlargeIter_subset_contractIter (.inr ⟨le_rfl, hd⟩) (hle.trans hn) i.2 (CubeGrid.mem_unionSites.2
      ((TermAction.sameCubes_grid D hn ⟨i.1, Cubes.enlargeIter 3 i.2⟩ x).1 ((i.mem_dom_iff).1 hx)))
    rwa [CubeSystem.contractIter_eq_contractTo (hle.trans hn) i.2] at h4
  · have h2 : D.toSeqDom.ef (x.cast D.size_eq_N0) ∈ D.toSeqDom.Ω (oldScale D.toSeqDom n mw hmw' hC (x.cast D.size_eq_N0)) := hm
    rw [ef_cast] at h2
    have h3 := Scales.emb_mem_toTorus.1 h2
    refine t.label.toDomainSeq.Ω_anti (?_ : c.collection.collectScale C i.1 ≤ oldScale D.toSeqDom n mw hmw' hC (x.cast D.size_eq_N0)) ?_
    · change (i.1 : ℕ) + c.collection.depth C i.1 ≤ _
      omega
    · exact (Finset.ext_iff.1 (hD _ hn') x).1 h3

omit [NeZero R₀] in
/-- The clause of the density on the `𝐑`-terms, at a scale `1 ≤ j ≤ n`. -/
theorem IsDensityTerm.rTerm_at (h : t.IsDensityTerm c Dc Sp) {j : ℕ} (hj : j ≤ C.k) (h1 : 1 ≤ j) (hjn : j ≤ n) :
    ∃ 𝔘 r, (t.action.R j hj).IsBounded G 𝔘 r (c.ϱ j) c.κ ∧ (t.action.R j hj).HasOpenDomains G := by
  obtain ⟨j, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  exact ⟨_, _, h.rTerm ⟨j, hjn⟩, h.rTerm_open ⟨j, hjn⟩⟩

/-- The family of a term of the `𝐑`-part on the lattice of the step has the bound of the density and open domains. -/
theorem IsDensityTerm.rFam_isBounded (h : t.IsDensityTerm c Dc Sp) (h1 : 1 ≤ (i.1 : ℕ)) :
    ∃ 𝔘 r, (t.action.rFam D hn i).IsBounded G 𝔘 r (c.ϱ i.1) c.κ ∧ (t.action.rFam D hn i).HasOpenDomains G := by
  obtain ⟨𝔘, r, hB, hO⟩ := h.rTerm_at ((Nat.lt_succ_iff.1 i.1.2).trans hn) h1 (Nat.lt_succ_iff.1 i.1.2)
  obtain ⟨𝔘', r', hB'⟩ := hB.castGrid D.size_eq_N0 (FinerIdx.grid (S := D.toSeqDom) hn i.1) rfl
  exact ⟨𝔘', r', hB', hO.castGrid D.size_eq_N0 (FinerIdx.grid (S := D.toSeqDom) hn i.1) rfl⟩

/-- **The terms of the `𝐑`-part are old terms** with the bound `ϱ_je^{-κd_j(X)}`, invariant at real pairs. -/
theorem IsDensityTerm.rTerm_facts (h : t.IsDensityTerm c Dc Sp) (hi : i ∈ t.action.rIdx t.label D hn) :
    IsConn i.2 ∧ ReadsOn i.dom ((t.action.rFam D hn i).onPairs i.2) ∧
      IsOldTerm G i.dom ((t.action.rFam D hn i).pairSet i.2) ((t.action.rFam D hn i).onPairs i.2) (c.ϱ i.1 * Real.exp (-(c.κ * i.size))) ∧
        RealInvariant G i.dom ((t.action.rFam D hn i).pairSet i.2) ((t.action.rFam D hn i).onPairs i.2) := by
  obtain ⟨hX, h1, -⟩ := (t.action.mem_rIdx t.label D hn).1 hi
  obtain ⟨𝔘, r, hB, hO⟩ := h.rFam_isBounded (i := i) h1
  have hX' := mem_domains.2 hX
  have ho : IsOldTerm G i.dom ((t.action.rFam D hn i).pairSet i.2) ((t.action.rFam D hn i).onPairs i.2) (c.ϱ i.1 * Real.exp (-c.κ * i.size)) := hB.isOldTerm hO hX' hB.sites_subset
  exact ⟨hX, ho.reads, neg_mul c.κ i.size ▸ ho, fun q hq q' _ hr u hu h1 h2 => hB.onPairs_gauge hX' hB.sites_subset hq hr hu h1 h2⟩

end CoreTerm

end CoreLean.WilsonLoop

end
