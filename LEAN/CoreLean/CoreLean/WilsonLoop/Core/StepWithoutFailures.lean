module

public import CoreLean.WilsonLoop.Core.StepComponentPieces

/-!
# The components of a step without failures

Core (`BALABAN_CORE.tex`), the proof of `prop:large-field-factors`, step (2): in a component `𝒳` of the region of large fields after a step with `𝖿_𝒳 = 0`, the complement of the new region `Ω_{n+1}` is the set `Z'^{∼8}_n`, and no cube
of `𝖱` lies in `𝒳`.

* `StepFrame.StepTermData.notMem_region_iff_of_failures_eq_zero`: the complement of the new region in `𝒳`.
* `StepFrame.StepTermData.sCube_notMem_of_failures_eq_zero`: the cubes of `𝖱`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid Label CoreTerm DensityTerm.ComponentForm HistoryTests

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {Φ : StepFrame C G} {n : ℕ} {hk : n < C.k} {K : StepConsts G} {D : DensityCouplings N C} {t : FormedTerm C G n}
  {p : t.1.label.StepTermIndex hk} (d : Φ.StepTermData hk K D t p)

namespace StepFrame.StepTermData

/-- Without failures there are a field and a pair at which the density of the component does not vanish and no cube has a failed test. -/
theorem exists_of_failures_eq_zero (X : (stepLabel d.T p.region p.R p.newΛ).largeComponents) (hf : d.failures X = 0) : ∃ (y : t.1.stepTermField Φ.c t.2 d.T p.region p.R p.newΛ) (q : Finset (C.s (n + 1) hk).Idx × Finset (C.s (n + 1) hk).Idx),
    q ∈ t.1.label.zetaPairs hk p.region (compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1) ∧
      d.weights.weight X (t.1.stepTermToBlock Φ.c t.2 d.T p.region p.R p.newΛ y) ((stepSplit t.2 d.T d.isRegionStep.newΛ_eq y).2 X) ≠ 0 ∧ d.failedCubes X.1 q y = ∅ := by
  rcases d.failures_eq X with h | ⟨y, q, hq, hw, h⟩
  · obtain ⟨c, hc⟩ := Label.nonempty_of_mem_largeComponents X.2
    exact absurd (card_eq_zero.1 (h.symm.trans hf)) (nonempty_iff_ne_empty.1 ⟨_, mem_cover.2 ⟨c, hc, rfl⟩⟩)
  · exact ⟨y, q, hq, hw, card_eq_zero.1 (h.symm.trans hf)⟩

/-- **The complement of the new region in a component without failures** (Core, the proof of `prop:large-field-factors`, step (2)): it is the part of `Z'^{∼8}_n` in the component. -/
theorem notMem_region_iff_of_failures_eq_zero (X : (stepLabel d.T p.region p.R p.newΛ).largeComponents) (hf : d.failures X = 0) {c : (C.r (n + 1) hk).Idx}
    (hc : c ∈ compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1) : c ∉ (p.region : Finset (C.r (n + 1) hk).Idx) ↔ c ∈ enlargeIter 8 (t.1.label.Zp hk) := by
  classical
  obtain ⟨y, q, hq, -, h0⟩ := d.exists_of_failures_eq_zero X hf
  obtain ⟨h1, h2, -, -, h5⟩ := mem_zetaPairs.1 hq
  have hq0 : ∀ e, e ∉ q.1 ∪ q.2 := fun e he ↦ by
    refine notMem_empty (sCube hk e) (h0 ▸ mem_filter.2 ⟨?_, Or.inl ⟨e, he, rfl⟩⟩)
    rcases mem_union.1 he with h | h
    exacts [(h1 e h).1, (h2 e h).1]
  have hq1 : q.1 = ∅ := eq_empty_of_forall_notMem fun e he ↦ hq0 e (mem_union_left _ he)
  have hq2 : q.2 = ∅ := eq_empty_of_forall_notMem fun e he ↦ hq0 e (mem_union_right _ he)
  rw [← not_iff_not.2 (h5 c hc), notMem_newΩ_iff, hq1, hq2]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Or.inr h)⟩
  have hE : ∀ (k : ℕ), c ∉ enlargeIter k (meet (C.s (n + 1) hk) (C.r (n + 1) hk) ∅) := fun k h ↦ by
    obtain ⟨e, he, -⟩ := mem_enlargeIter.1 h
    obtain ⟨_, -, e', he', -⟩ := mem_meet.1 he
    exact notMem_empty e' he'
  rcases h with h | h | h
  exacts [absurd h (hE 2), absurd h (hE 4), h]

/-- **No cube of `𝖱` lies in a component without failures** (Core, the proof of `prop:large-field-factors`, step (2)). -/
theorem sCube_notMem_of_failures_eq_zero (hK : 0 < Φ.K₁) (hK1 : Φ.K₁ ≤ 1) (hϑ : 0 < Φ.s.ϑ n) (hϑc : (Φ.c.ϑ n).toReal = Φ.s.ϑ n) (X : (stepLabel d.T p.region p.R p.newΛ).largeComponents) (hf : d.failures X = 0) {e : (C.s (n + 1) hk).Idx}
    (he : e ∈ p.R) : sCube hk e ∉ compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1 := fun heX ↦ by
  classical
  obtain ⟨y, q, hq, hw, h0⟩ := d.exists_of_failures_eq_zero X hf
  have hR := (d.cascade_of_weight_ne_zero X y hw).2 e he heX
  have hXm := compCubes_mem X.2
  rw [show (StepChoice.ofCascade (ℓ := t.1.label) p.region p.R p.newΛ).newΛ = p.newΛ from d.isRegionStep.newΛ_eq] at hXm
  have ht0 : d.t' ≠ 0 := by
    rw [d.threshold_eq]
    exact (ENNReal.ofReal_pos.2 (mul_pos hK hϑ)).ne'
  have htϑ : d.t' ≤ Φ.c.historyTests.ϑ n := by
    rw [d.threshold_eq]
    refine (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hϑ.le hK1)).trans ?_
    rw [← hϑc]
    exact ENNReal.ofReal_toReal_le
  obtain ⟨b, hb, hab⟩ : ∃ b ∈ deviationBonds n hk e, Φ.c.historyTests.ϑ n ≤ fluctMagnitude d.T.g (C.fluctOnBonds n hk _ (stepTermAout y)) b := by
    by_contra! h1
    exact absurd ((fluctuationTest_lt_iff (lt_of_lt_of_le (pos_iff_ne_zero.2 ht0) htϑ)).2 h1) (not_lt.2 hR)
  -- the cubes which touch the cube of `𝖱` lie in the component
  have hball : enlargeIter 1 {sCube hk e} ⊆ compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1 := by
    have h1 : enlargeIter 1 {sCube hk e} ⊆ (C.cascadeStart hk p.region p.R)ᶜ := by
      rw [CubeSystem.cascadeStart, sdiff_eq_inter_compl, compl_inter, compl_compl]
      exact (enlarge_mono (singleton_subset_iff.2 (mem_meet.2 ⟨e, rfl, e, he, near_refl _ _⟩))).trans subset_union_right
    exact ((isConn_singleton (sCube hk e)).enlargeIter 1).isTouchConn.subset_of_mem_touchComponents (h1.trans (compl_subset_compl.2 d.isRegionStep.Λ_sub)) hXm
      ⟨sCube hk e, mem_inter.2 ⟨subset_enlargeIter 1 _ (mem_singleton_self _), heX⟩⟩
  have h1 : ∀ x, x ∈ cubeSupport C (n + 1) hk e 2 → Touch (sCube hk e) ((C.r (n + 1) hk).cubeOf x) := fun x hx ↦ by
    obtain ⟨f, hf, hfx⟩ := mem_enlarge.1 (mem_unionSites.1 (cubeSupport_two_subset_unionSites_enlarge C (n + 1) hk e hx))
    rw [mem_singleton.1 hf] at hfx
    exact hfx
  obtain ⟨Q, hQ, hbQ⟩ : ∃ Q, Touch (sCube hk e) Q ∧ ((C.r (n + 1) hk).cubeOf ((C.cells n hk.le).centre b.2) = Q ∨ (C.r (n + 1) hk).cubeOf ((C.cells n hk.le).centre (b.2 + unit _ b.1)) = Q) := by
    rcases Scales.mem_bondsMeeting.1 (C.stepStarBonds_subset _ _ _ hb) with h2 | h2
    · exact ⟨_, h1 _ h2, Or.inl rfl⟩
    · exact ⟨_, h1 _ h2, Or.inr rfl⟩
  have hb' := htϑ.trans hab
  have h2 : C.unitBond n hk b ∈ (StepChoice.ofCascade (ℓ := t.1.label) p.region p.R p.newΛ).outerBonds p.newΛ := by
    by_contra h2
    rw [fluctMagnitude, Scales.fluctOnBonds, dite_eq_right h2] at hb'
    simp only [map_zero, norm_zero, mul_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hb'
    exact ht0 hb'
  refine notMem_empty Q (h0 ▸ mem_filter.2 ⟨hball (mem_enlargeIter.2 ⟨_, mem_singleton_self _, hQ⟩), Or.inr ⟨b, h2, ENNReal.half_le_self.trans ?_, hbQ⟩⟩)
  rw [fluctMagnitude, Scales.fluctOnBonds, dite_eq_left h2, d.isRegionStep.g_eq] at hb'
  exact hb'

end StepFrame.StepTermData

end CoreLean.WilsonLoop

end
