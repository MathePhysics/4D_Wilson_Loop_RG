module

public import CoreLean.WilsonLoop.Core.StepTermSets
public import CoreLean.WilsonLoop.Core.StepArgJoined
public import CoreLean.WilsonLoop.Core.PairBoxCells
public import CoreLean.WilsonLoop.Core.DensityDefined

@[expose] public section

/-!
# The domain of the pair of the new boundary term and the sets of the bounds

Core, `thm:step-density`(iii) and `cor:support-argument-admissible`. The pair of the new boundary term with the domain `X` is given on `X^♮ ∩ W`, `W` the support of the new label. The bounds
of a step's argument (`TermSets`) are asked of the forms on the set `formZone` and of the gauge field on the set `fieldZone`. The sites of the first set are those of `X^♮ ∩ W`, and the second lies in the
margin on which the gauge field of the pair is regular.

* `Label.mem_boundarySupport_of_cubeOf`: `X^♮` is a union of cubes.
* `mem_formZone_iff`, `sitesIn_formZone`, `formZone_subset_fieldZone`, `toTorus_termSet_subset`: the first set.
* `fieldZone_subset`: the second lies in the margin (`CoreTerm.marginZone`).
* `isReadBy_termZones`: the sets satisfy `IsReadBy` for a pair on `X^♮ ∩ W`.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks

/-- **The support `X^♮` of a boundary term is a union of cubes** of `π_j`. -/
theorem Label.mem_boundarySupport_of_cubeOf {C : CubeSystem} {m : ℕ} {ℓ : Label C m} {j : ℕ} {hj : j ≤ C.k} {w k : ℕ} {X : Finset (C.pi j hj).Idx} {x y : Site C.size}
    (hx : x ∈ ℓ.boundarySupport j hj w k X) (h : (C.pi j hj).cubeOf y = (C.pi j hj).cubeOf x) : y ∈ ℓ.boundarySupport j hj w k X := by
  simp only [ℓ.mem_boundarySupport, CubeGrid.mem_unionSites, h] at hx ⊢
  exact hx

/-- A point of the neighbourhood of a set of cubes of side `s` has a distance of at most `s` from the set. -/
theorem exists_dist_le_of_mem_tilde {S : SeqDom} {s : ℝ} (hs : 0 ≤ s) {Y : Set (Tor (ellT S.L S.mT))} {p : Tor (ellT S.L S.mT)} (h : p ∈ RetainedSmallField.tilde S s Y) :
    ∃ y ∈ Y, dist p y ≤ s := by
  rcases h with h | h
  · exact ⟨p, h, (dist_self p).trans_le hs⟩
  · obtain ⟨c', ⟨-, c, ⟨-, hc⟩, q, hqc, hqc'⟩, hp⟩ := mem_iUnion₂.1 h
    have h1 := Metric.mem_closedBall.1 hp
    have h2 := Metric.mem_closedBall'.1 hqc'
    exact ⟨q, hc hqc, (dist_triangle p c' q).trans ((add_le_add h1 h2).trans_eq (add_halves s))⟩

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {ℓ : Label C n} {σ : ℓ.StepChoice hk}

namespace HistoryTests.BoundaryChangeStep

variable (S : H.BoundaryChangeStep eM₁ R₂ σ)

/-- **The sites of the pair of the new term**: the set `X^♮ ∩ W`. -/
def termSet (k : ℕ) (X : Finset (C.pi (n + 1) hk).Idx) : Finset (Site C.size) := (ℓ.step σ S.hLR).boundarySupport (n + 1) hk 0 k X ∩ (ℓ.step σ S.hLR).support

/-- **The set of the bounds of the forms** (`TermSets`). -/
def formZone (k : ℕ) (X : Finset (C.pi (n + 1) hk).Idx) : Set (Tor (ellT S.seqDom.L S.seqDom.mT)) :=
  S.boundZone k X ∩ latSupport S.seqDom (Site.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 '' ((ℓ.step σ S.hLR).support : Set _))

/-- **The set of the bounds of the gauge field** (`TermSets`): the cubes of `π_n` which touch the zone, cut to the sites of `W`. -/
def fieldZone (k : ℕ) (X : Finset (C.pi (n + 1) hk).Idx) : Set (Tor (ellT S.seqDom.L S.seqDom.mT)) :=
  tilde S.seqDom (gridSide S.seqDom (S.seqDom.L ^ S.seqDom.mM) n) (S.boundZone k X) ∩
    latSupport S.seqDom (Site.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 '' ((ℓ.step σ S.hLR).support : Set _))

/-- **The support `X^♮` of the new term with its margin** (`CoreTerm.marginZone` for the new term): the points of `W⁺` within the distance `24Ma_{n+1}` of it. -/
def newMargin (k : ℕ) (X : Finset (C.pi (n + 1) hk).Idx) : Set (Tor (ellT S.seqDom.L S.seqDom.mT)) :=
  extSet S.seqDom (C.toScales.toTorus ((ℓ.step σ S.hLR).boundarySupport (n + 1) hk 0 k X)) (24 * ((S.seqDom.L : ℝ) ^ S.seqDom.mM * sp S.seqDom.L S.seqDom.k (n + 1))) ∩
    latSupport S.seqDom (Site.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 '' ((ℓ.step σ S.hLR).supportPlus : Set (Site C.size)))

variable {S} {k : ℕ} {X : Finset (C.pi (n + 1) hk).Idx}

theorem formZone_subset_fieldZone : S.formZone k X ⊆ S.fieldZone k X := inter_subset_inter_left _ subset_union_left

/-- The sites of the zone of the bounds are the sites of `X^♮`. -/
theorem ef_mem_boundZone_iff {x : Site C.size} :
    S.seqDom.ef (x.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0) ∈ S.boundZone k X ↔ x ∈ (ℓ.step σ S.hLR).boundarySupport (n + 1) hk 0 k X := by
  refine (ef_mem_readZone_iff (S := S.seqDom) hk.le).trans ⟨fun ⟨z, hz, h⟩ => ?_, fun h => ⟨_, Finset.mem_coe.2 (Finset.mem_image_of_mem _ h), rfl⟩⟩
  obtain ⟨z, hz', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
  rw [cubeOf_stepGrid (D := (ℓ.step σ S.hLR).toDomainSeq) hk.le, cubeOf_stepGrid (D := (ℓ.step σ S.hLR).toDomainSeq) hk.le] at h
  refine Label.mem_boundarySupport_of_cubeOf hz' ?_
  have hdvd := C.pi_side_dvd_pi_of_le (Nat.le_succ n) hk
  rw [← CubeGrid.parent_cubeOf hdvd x, ← CubeGrid.parent_cubeOf hdvd z, h]

theorem ef_mem_labelSupport_iff {x : Site C.size} :
    S.seqDom.ef (x.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0) ∈ latSupport S.seqDom (Site.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 '' ((ℓ.step σ S.hLR).support : Set _)) ↔
      x ∈ (ℓ.step σ S.hLR).support :=
  ef_mem_latSupport.trans (Site.cast_mem_image_cast.trans Finset.mem_coe)

theorem ef_mem_formZone_iff {x : Site C.size} : S.seqDom.ef (x.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0) ∈ S.formZone k X ↔ x ∈ S.termSet k X :=
  (and_congr ef_mem_boundZone_iff ef_mem_labelSupport_iff).trans Finset.mem_inter.symm

/-- **The cells of `X^♮ ∩ W` lie in the set of the bounds of the forms.** -/
theorem toTorus_termSet_subset : C.toTorus (S.termSet k X) ⊆ S.formZone k X := by
  have h : ∀ z ∈ S.termSet k X, z.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 ∈ (S.termSites k X : Set (Site (SequenceAverages.N0 S.seqDom))) ∧ z ∈ (ℓ.step σ S.hLR).support := fun z hz =>
    ⟨Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_inter.1 hz).1), (Finset.mem_inter.1 hz).2⟩
  exact (toTorus_subset_zones (D := (ℓ.step σ S.hLR).toDomainSeq) hk.le h).2

/-- **The sites of the set of the bounds and the boxes of two of its sites lie in the cells of `X^♮ ∩ W`.** -/
theorem sitesIn_formZone : SitesIn S.seqDom (S.formZone k X) (C.toTorus (S.termSet k X)) where
  site x hx := by
    obtain ⟨x, rfl⟩ := exists_cast_eq (ℓ.step σ S.hLR).toDomainSeq x
    show S.seqDom.ef _ ∈ C.toTorus (S.termSet k X)
    rw [DomainSeq.ef_cast_eq_emb]
    exact Scales.emb_mem_toTorus.2 (ef_mem_formZone_iff.1 hx)
  box O hO x x' h := by
    obtain ⟨x, rfl⟩ := exists_cast_eq (ℓ.step σ S.hLR).toDomainSeq x
    obtain ⟨x', rfl⟩ := exists_cast_eq (ℓ.step σ S.hLR).toDomainSeq x'
    refine pairBox_subset_toTorus (ℓ.step σ S.hLR).toDomainSeq hO fun z hz => ?_
    have key : ∀ (m : ℕ) [NeZero m] (e : C.size = m), WilsonLoop.displacement (x.cast e) (x'.cast e) = WilsonLoop.displacement x x' := by
      rintro m _ rfl
      rfl
    have h1 := ofs_mem_fineSet_of_pairBox_subset (S := S.seqDom) hO h (z := z) (by rw [key _ (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0]; exact hz)
    refine ef_mem_formZone_iff.1 ?_
    rw [Site.cast_ofs]
    exact h1

/-- **The set of the bounds of the gauge field lies in the margin of `X^♮` in `W⁺`.** -/
theorem fieldZone_subset : S.fieldZone k X ⊆ S.newMargin k X := by
  have hs := gridSide_pos S.seqDom S.seqDom.mM n
  refine fun p hp => ⟨?_, fun x hx => (image_mono (Finset.coe_subset.2 (ℓ.step σ S.hLR).support_subset_supportPlus)) (hp.2 x hx)⟩
  obtain ⟨y, hy, hpy⟩ := exists_dist_le_of_mem_tilde hs.le hp.1
  refine ⟨y, ?_, hpy.trans ?_⟩
  · refine Scales.toTorus_mono (fun z hz => ?_) ((gset_eq_toTorus (ℓ.step σ S.hLR).toDomainSeq hk.le _).le hy)
    refine ef_mem_boundZone_iff.1 ((ef_mem_gset_iff (S := S.seqDom) hk.le).2 ?_)
    rw [cubeOf_stepGrid (D := (ℓ.step σ S.hLR).toDomainSeq) hk.le]
    exact mem_unionSites.1 hz
  · have h1 := S.seqDom.sp_mono (Nat.le_succ n)
    have h2 : (0 : ℝ) ≤ (S.seqDom.L : ℝ) ^ S.seqDom.mM := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    have h4 : 0 ≤ (S.seqDom.L : ℝ) ^ S.seqDom.mM * sp S.seqDom.L S.seqDom.k (n + 1) := mul_nonneg h2 (Lattices.sp_pos S.seqDom.Lpos _).le
    unfold gridSide
    push_cast
    linarith only [h3, h4]

/-- **The sets of the step are read in the domain of the pair** (`IsReadBy`), for a pair on `X^♮ ∩ W` with the domains `Ω_l`, `l ≤ n + 1`, of the new label. -/
theorem isReadBy_termZones {ρ : StepRadii} {τ : ℕ → ℝ} {Ω : ℕ → Set (Tor (ellT S.seqDom.L S.seqDom.mT))} (hΩ : ∀ l ≤ n + 1, Ω l = S.seqDom.Ω l) {t₀ ν₁ γ₀ : ℝ} (h1 : ∀ l ≤ n + 1, τ l ≤ t₀)
    (h2 : ∀ l ≤ n + 1, ρ.ρ₁ l ≤ ν₁) (h3 : ∀ l ≤ n + 1, ρ.ρ₀ l / ρ.CJ ≤ γ₀) (h4 : ν₁ < 1 / 1024) :
    IsReadBy S.seqDom ρ τ (n + 1) Ω (C.toTorus (S.termSet k X)) (S.termSites k X) S.labelSites (S.fieldZone k X) (S.formZone k X) t₀ ν₁ γ₀ where
  le := hk
  layer x _ := by
    have h5 := inLayer_sc (S := S.seqDom) (j := n + 1) (fun i hi => by
      show C.toTorus ((ℓ.step σ S.hLR).Ω i) = ∅
      rw [(ℓ.step σ S.hLR).Ω_of_lt i hi]
      simp [Scales.toTorus]) x
    exact ⟨h5.le, by rw [hΩ _ h5.le]; exact h5.mem, fun hl => by rw [hΩ _ hl]; exact h5.notMem hl⟩
  sites x hx := by
    obtain ⟨x, rfl⟩ := exists_cast_eq (ℓ.step σ S.hLR).toDomainSeq x
    rw [DomainSeq.ef_cast_eq_emb]
    refine Scales.emb_mem_toTorus.2 (Finset.mem_inter.2 ⟨?_, ?_⟩)
    · have h5 := mem_termSites.1 (Finset.mem_inter.1 hx).1
      rwa [Site.cast_cast_symm] at h5
    · have h5 := mem_labelSites.1 (Finset.mem_inter.1 hx).2
      rwa [Site.cast_cast_symm] at h5
  subset := sitesIn_formZone
  regular := h1
  radius₁ := h2
  second := h3
  small := h4

end HistoryTests.BoundaryChangeStep

end CoreLean.WilsonLoop

end
