module

public import CoreLean.WilsonLoop.Core.AxialSmallTransports
public import CoreLean.WilsonLoop.Core.OldTestsLowerLayers

/-!
# The minimal configuration of the new sequence of a step on `Ω^∼_{n+1}` — `lem:old-tests`(ii)

The minimal configuration `U_{n+1}` of the new sequence of a step (`HistoryTests.stepMinimiser`),
for data regular on a support `W ⊇ Ω^∼_{n+1}`, on the set `Ω^∼_{n+1}`, which lies in the domain
`Ω_n` of the sequence.  These are the facts about `U_{n+1}` which the Core uses in the proof of
`lem:old-tests`(ii), "The function `B`".

## Main statements

In the setting of `thm:minimiser` for the tests (`HistoryTests.MinimiserSetting`):

* `plaqDev_stepMinimiser_le`: the plaquettes of `U_{n+1}` in `Ω^∼_{n+1}` are at most
  `B₃ ε' (a₀/a_n)²`.
* `chainStep_stepMinimiser_eq_one`: `U_{n+1}` is in the axial gauge, up to the order of the layer.
* `norm_transport_stepEvaluationField_sub_one_le`: the transports of `V^{(n)} = M^n(U_{n+1})` in the
  blocks of `Ω^∼_{n+1}` are `1` or those of `V_n`.
* `fieldAverage_succ_stepMinimiser_apply`: `M^{n+1}(U_{n+1}) = M(V_n)` at all the bonds of
  `T^{(n+1)}` in `Ω^∼_{n+1}`.

## References

* Core, `lem:old-tests`(ii) and its proof, `def:step-regions`, `def:step-setting`(iii),
  `thm:minimiser`(i), (ii), `lem:average`(ii).
-/

@[expose] public section

open Finset Filter

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The set `Ω^∼_{n+1}` -/

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}

/-- **`Ω^∼_{n+1} ⊆ Λ_n`** for a region `Ω_{n+1}` of a step (Core, `def:step-regions`(ii), (iv);
`Label.unionSites_enlarge_newΩ_subset_Λ`). -/
theorem unionSites_enlarge_subset_Λ_of_mem_newRegions {Ω : Finset (C.r (n + 1) hk).Idx}
    (hΩ : Ω ∈ ℓ.newRegions hk) : (C.r (n + 1) hk).unionSites (enlarge ↑Ω) ⊆ ℓ.Λ n := by
  obtain ⟨P, -, Q, -, rfl⟩ := mem_newRegions.1 hΩ
  exact ℓ.unionSites_enlarge_newΩ_subset_Λ hk

variable {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)}

/-- `Ω^∼_{n+1}` lies in the domain `Ω_n` of the new sequence. -/
theorem unionSites_enlarge_region_subset_step_Ω :
    (C.r (n + 1) hk).unionSites (enlarge ↑σ.region) ⊆ (ℓ.step σ hLR).toDomainSeq.Ω n := by
  have h : (ℓ.step σ hLR).Ω n = ℓ.Ω n := step_Ω_of_ne σ hLR (by omega)
  exact ((unionSites_enlarge_subset_Λ_of_mem_newRegions σ.region.2).trans (ℓ.Λ_subset_Ω n)).trans
    h.ge

/-- **A bond of `T^{(n)}` in `Ω^∼_{n+1}` with no end in `Ω_{n+1}` belongs to the layer `n` of the
new sequence.** -/
theorem mem_layerBonds_step_of_notMem {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.bondsWithin n hk.le ((C.r (n + 1) hk).unionSites (enlarge ↑σ.region)))
    (h₁ : (C.cells n hk.le).centre b.2 ∉ (ℓ.step σ hLR).toDomainSeq.Ω (n + 1))
    (h₂ : (C.cells n hk.le).centre (b.2 + unit _ b.1) ∉ (ℓ.step σ hLR).toDomainSeq.Ω (n + 1)) :
    b ∈ (ℓ.step σ hLR).toDomainSeq.layerBonds n hk.le :=
  (DomainSeq.mem_layerBonds _).2 ⟨.inl (unionSites_enlarge_region_subset_step_Ω
    (Scales.mem_bondsWithin.1 hb).1), h₁, h₂⟩

end Label

/-! ### The minimal configuration of the new sequence -/

namespace HistoryTests.MinimiserSetting

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem}
  {H : HistoryTests C G} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} (hS : H.MinimiserSetting K hr hG eMc) {n : ℕ} {ℓ : Label C n}
  {hk : n < C.k} {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)}
  {heM₁ : K.eM₁ ≤ C.mT + C.k} {W : (ℓ.step σ hLR).toDomainSeq.Support K.eM₁ heM₁ K.R₂}
  {V : Data G C.toScales} {Vn : GField G (C.cellNum n)} {ε₁ : ℝ}

include hS

/-- **The plaquettes of `U_{n+1}` in `Ω^∼_{n+1}`** (Core, the proof of `lem:old-tests`(ii),
`thm:minimiser`(i)): for data of the new sequence regular with a constant `0 ≤ ε₁ ≤ a^v_1` on a
support `W ⊇ Ω^∼_{n+1}`, they are at most `B₃ ε₁ (a₀/a_n)²`, as `Ω^∼_{n+1} ⊆ Ω_n`. -/
theorem plaqDev_stepMinimiser_le
    (hW : (C.r (n + 1) hk).unionSites (enlarge ↑σ.region) ⊆ W.sites) (hε₀ : 0 ≤ ε₁)
    (hε₁ : ε₁ ≤ H.cubeTest.a₁v)
    (hV : IsRegularData H.cubeTest.hr (ℓ.step σ hLR).toDomainSeq W.sites
      (Data.afterStep H.cubeTest.hr n hk V Vn) ε₁) {x : Site C.size} {ν ρ : Fin 4}
    (hx : plaqCorners x ν ρ ⊆ (C.r (n + 1) hk).unionSites (enlarge ↑σ.region)) :
    (plaqDev (H.stepMinimiser ℓ σ hLR W.sites V Vn) (x, ν, ρ) : ℝ) ≤
      K.B₃ * ε₁ * (C.spacing 0 / C.spacing n) ^ 2 :=
  plaqDev_extend_le_of_mem_regularFields _ H.cubeTest.hG (mul_nonneg K.B₃_nonneg hε₀)
    ((hS.minimiserHyp hS.eMc_le_eM _ W).axialMinimiser_mem_regularFields H.𝔱 hε₀ hε₁ hV) _ hk.le
    (hx.trans (subset_inter hW Label.unionSites_enlarge_region_subset_step_Ω))

/-- **`U_{n+1}` is in the axial gauge** (Core, `thm:minimiser`(ii)): its transports along the chain
of a point of the domain `Ω_j` of the new sequence are trivial below the order `j`. -/
theorem chainStep_stepMinimiser_eq_one (hε₁ : ε₁ ≤ H.cubeTest.a₁v)
    (hV : IsRegularData H.cubeTest.hr (ℓ.step σ hLR).toDomainSeq W.sites
      (Data.afterStep H.cubeTest.hr n hk V Vn) ε₁) {j : ℕ} {x : Site C.size}
    (hx : x ∈ (ℓ.step σ hLR).toDomainSeq.Ω j) {m : ℕ} (hm : m < j) :
    H.𝔱.chainStep H.cubeTest.hr (H.stepMinimiser ℓ σ hLR W.sites V Vn) m x = 1 :=
  hS.isAxialGauge_stepBackgroundField _ W H.𝔱 hε₁ hV x m
    (hm.trans_le (((ℓ.step σ hLR).toDomainSeq.toDomSeq.mem_iff x j).1 hx))

/-- **The transports of `V^{(n)} = M^n(U_{n+1})` in the blocks of `Ω^∼_{n+1}`** (Core, the proof of
`lem:old-tests`(ii), "The function `B`"): in a block of `Ω_{n+1}` they are `1`, by the axial gauge,
and in a block outside `Ω_{n+1}` they are those of `V_n`, which is `V^{(n)}` there.  So they are
within `τ ≥ 0` of `1` if those of `V_n` are. -/
theorem norm_transport_stepEvaluationField_sub_one_le
    (hW : (C.r (n + 1) hk).unionSites (enlarge ↑σ.region) ⊆ W.sites)
    (hε₁ : ε₁ ≤ H.cubeTest.a₁v)
    (hV : IsRegularData H.cubeTest.hr (ℓ.step σ hLR).toDomainSeq W.sites
      (Data.afterStep H.cubeTest.hr n hk V Vn) ε₁) {τ : ℝ} {z : Site (C.cellNum n)}
    (hz : (C.cells n hk.le).centre z ∈ (C.r (n + 1) hk).unionSites (enlarge ↑σ.region))
    (hτ : ‖((H.𝔱.transport n hk Vn z : GLN) : Mat) - 1‖ ≤ τ) :
    ‖((H.𝔱.transport n hk (H.stepEvaluationField ℓ σ hLR W.sites V Vn) z : GLN) : Mat) - 1‖ ≤
      τ := by
  have hU : (C.cells (n + 1) hk).IsUnion ((C.r (n + 1) hk).unionSites (enlarge ↑σ.region)) :=
    (isUnion_unionSites _).of_dvd (C.cells_side_dvd_r hk)
  have hdvd := C.cells_side_dvd_cells hk.le hk n.le_succ
  by_cases hzΩ : (C.cells n hk.le).centre z ∈ (ℓ.step σ hLR).toDomainSeq.Ω (n + 1)
  · rw [H.stepEvaluationField_eq, ← H.𝔱.chainStep_centre_self H.cubeTest.hr _ hk z,
      hS.chainStep_stepMinimiser_eq_one hε₁ hV hzΩ n.lt_succ_self]
    simpa using (norm_nonneg _).trans hτ
  · -- the points of the block of `z`
    have hblock : ∀ {w}, parent (C.cells n hk.le) (C.cells (n + 1) hk) w =
        parent (C.cells n hk.le) (C.cells (n + 1) hk) z →
        (C.cells n hk.le).centre w ∈ (C.r (n + 1) hk).unionSites (enlarge ↑σ.region) ∧
          (C.cells n hk.le).centre w ∉ (ℓ.step σ hLR).toDomainSeq.Ω (n + 1) := fun {w} hw ↦ by
      have e : (C.cells (n + 1) hk).cubeOf ((C.cells n hk.le).centre w) =
          (C.cells (n + 1) hk).cubeOf ((C.cells n hk.le).centre z) :=
        (cubeOf_centre_eq_parent hdvd w).trans (hw.trans (cubeOf_centre_eq_parent hdvd z).symm)
      exact ⟨hU _ hz (mem_sites.2 e), fun h ↦
        hzΩ ((ℓ.step σ hLR).toDomainSeq.isUnion_cells hk _ h (mem_sites.2 e.symm))⟩
    rw [H.𝔱.transport_congr n hk _ Vn z ((Scales.eqOnBlock_iff hk).2 fun μ w hw hw' ↦ ?_)]
    · exact hτ
    · exact hS.stepEvaluationField_apply_of_mem_layerBonds W hε₁ hV (b := (μ, w))
        (Label.mem_layerBonds_step_of_notMem (Scales.mem_bondsWithin.2
          ⟨(hblock hw).1, (hblock hw').1⟩) (hblock hw).2 (hblock hw').2)
        (hW (hblock hw).1) (hW (hblock hw').1)

/-- **`M^{n+1}(U_{n+1}) = M(V_n)` at the bonds of `T^{(n+1)}` in `Ω^∼_{n+1}`** (Core, the proof of
`lem:old-tests`(ii): "for a bond with an end in `Ω_{n+1}` these are data, [...] and if neither end
lies in `Ω_{n+1}`, the average of `U_{n+1}` is `M(V_n) = V_{n+1}`"): in the second case the bonds of
`T^{(n)}` in the two blocks of the bond belong to the layer `n`, where `M^n(U_{n+1}) = V_n`. -/
theorem fieldAverage_succ_stepMinimiser_apply
    (hW : (C.r (n + 1) hk).unionSites (enlarge ↑σ.region) ⊆ W.sites)
    (hε₁ : ε₁ ≤ H.cubeTest.a₁v)
    (hV : IsRegularData H.cubeTest.hr (ℓ.step σ hLR).toDomainSeq W.sites
      (Data.afterStep H.cubeTest.hr n hk V Vn) ε₁) {b : Fin 4 × Site (C.cellNum (n + 1))}
    (hb : b ∈ C.bondsWithin (n + 1) hk ((C.r (n + 1) hk).unionSites (enlarge ↑σ.region))) :
    fieldAverage C.toScales H.cubeTest.hr (n + 1) hk (H.stepMinimiser ℓ σ hLR W.sites V Vn)
      b.1 b.2 = stepAverage C.toScales H.cubeTest.hr n hk Vn b.1 b.2 := by
  obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1 hb
  have hΩ : (ℓ.step σ hLR).toDomainSeq.Ω (n + 2) = ∅ := (ℓ.step σ hLR).Ω_of_lt _ (by omega)
  by_cases hbΩ : (C.cells (n + 1) hk).centre b.2 ∈ (ℓ.step σ hLR).toDomainSeq.Ω (n + 1) ∨
      (C.cells (n + 1) hk).centre (b.2 + unit _ b.1) ∈ (ℓ.step σ hLR).toDomainSeq.Ω (n + 1)
  · -- a bond of the top layer
    refine ((hS.axialMinimiser_mem _ W H.𝔱 hε₁ hV).2 (n + 1) hk b
      ((DomainSeq.mem_layerBonds _).2 ⟨hbΩ, ?_, ?_⟩) (hW hb₁) (hW hb₂)).trans ?_
    · rw [hΩ]; exact notMem_empty _
    · rw [hΩ]; exact notMem_empty _
    · rw [Data.afterStep_succ]
  · -- the two blocks of the bond do not meet `Ω_{n+1}`
    rw [not_or] at hbΩ
    have hcells : (C.cells (n + 1) hk).IsUnion
        ((C.r (n + 1) hk).unionSites (enlarge ↑σ.region) \ (ℓ.step σ hLR).toDomainSeq.Ω (n + 1)) :=
      ((isUnion_unionSites _).of_dvd (C.cells_side_dvd_r hk)).sdiff
        ((ℓ.step σ hLR).toDomainSeq.isUnion_cells hk)
    rw [fieldAverage_succ_eq_stepAverage]
    refine stepAverage_apply_congr H.cubeTest.hr hk hcells le_rfl (mem_sdiff.2 ⟨hb₁, hbΩ.1⟩)
      (mem_sdiff.2 ⟨hb₂, hbΩ.2⟩) fun b hb ↦ ?_
    obtain ⟨hw, hw'⟩ := mem_bondsIn.1 hb
    obtain ⟨hw₁, hw₂⟩ := mem_sdiff.1 (mem_pointsIn.1 hw)
    obtain ⟨hw₁', hw₂'⟩ := mem_sdiff.1 (mem_pointsIn.1 hw')
    exact congrArg (fun g : G.carrier ↦ (g : GLN))
      (hS.stepEvaluationField_apply_of_mem_layerBonds W hε₁ hV
        (Label.mem_layerBonds_step_of_notMem (Scales.mem_bondsWithin.2 ⟨hw₁, hw₁'⟩) hw₂ hw₂')
        (hW hw₁) (hW hw₁'))

end HistoryTests.MinimiserSetting

end WilsonLoop

end CoreLean
