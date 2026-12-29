module

public import CoreLean.WilsonLoop.Core.BoundaryDataCovariance
public import CoreLean.WilsonLoop.Core.LabelBoundaryField

/-!
# The gauge covariance of the boundary field of a step — `lem:boundary-covariance`(i)

For a label formed by a step to the order `n + 1` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:boundary-field`), the boundary field `𝐇^{(n)}` is covariant:
`𝐇^{(n)}(𝐔^w)(b) = Ad_{w(b₋)} 𝐇^{(n)}(𝐔)(b)` (`lem:boundary-covariance`(i)).  The proof is the
Core's.  The data of the localised minimiser at `𝐔^w` are compared with the transform of those at
`𝐔` by `ŵ = w ∘ c` (`DomainSeq.stepCentre`): they agree on the plaquettes of the layers and where
the variational problem reads them, by the geometry of the step (the localised sequence reaches
the boundary of `Ω_{n+1}` only far away, `distGE_step_Ω_sdiff_boundarySeq`), so the data of `𝐔^w`
are regular and `U_𝖸(𝐔^w) = U_𝖸(𝐔)^ŵ`; the rest is the algebra of `eq:covariant-boundary-field`.
The general sequence-of-domains part of the argument is in `Core/BoundaryDataCovariance.lean`.

## Main statements

* `CoreLean.WilsonLoop.Label.dataPlaqField_boundaryData_gauge_apply`: on the bonds of the
  plaquettes of the layers, the data of `𝐔^w` are those of `𝐔` transformed by `ŵ`.
* `CoreLean.WilsonLoop.Label.isRegularData_boundaryData_gauge`: the data of `𝐔^w` are regular when
  those of `𝐔` are (`lem:boundary-covariance`(i), first statement).
* `CoreLean.WilsonLoop.Label.boundaryData_gauge_apply_of_notMem`,
  `.background_boundaryData_gauge_of_notMem`, `.eqOnProblem_boundaryData_gauge`: where the
  minimiser reads them, the data of `𝐔^w` are those of `𝐔` transformed by `ŵ`.
* `CoreLean.WilsonLoop.Label.localisedMinimiser_gauge`: `U_𝖸(𝐔^w) = U_𝖸(𝐔)^ŵ`.
* `CoreLean.WilsonLoop.Label.covariantBoundaryField_gauge`, `Label.stepBoundaryField_gauge`:
  `lem:boundary-covariance`(i).

## Implementation notes

* **The group.**  The statements do not assume the group connected; the Core's group is compact and
  connected (`sec:group`).  Where `thm:minimiser` enters, it is the hypothesis `MinimalOrbit`, which
  `exists_isMinimalOrbit` proves for a connected group.

## References

* Core, `def:boundary-field`, `eq:covariant-boundary-field`, `lem:boundary-covariance`(i),
  `lem:problem-covariance`, `thm:minimiser`, `lem:chain-transport`(iii), `lem:average`(iii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {ord : ℕ}
  {P : BoundaryParams C G} {n : ℕ}

/-- **On one side of the boundary of `Ω_{n+1}`, the data of the plaquettes of the layers of `𝐔^w`
are those of `𝐔` transformed by `ŵ = w ∘ c`** (Core, the proof of `lem:boundary-covariance`(i)):
for a label, on a lattice `T^{(j)}`, `j ≤ n + 1`, at a bond whose ends are both in `Ω_{n+1}` or
both outside it, the data of the plaquettes of the layers of the mixed data of `𝐔^w` and of the
transform of the mixed data of `𝐔` by `ŵ` (`DomainSeq.stepCentre`) agree.  The cells of `T^{(j)}`
of the ends lie on the same side, a union of cells of `T^{(n+1)}` being one of cells of `T^{(j)}`;
there the data agree bond by bond (`DomainSeq.boundaryData_gauge_apply`), and the averages `M`
read nothing else (`dataPlaqField_succ_apply_congr_of_notMem`). -/
theorem dataPlaqField_boundaryData_gauge_apply_of_iff {ℓ : Label C ord} {hn : n + 1 ≤ C.k}
    (F : GField G C.size) (w : Site C.size → G.carrier) {j : ℕ} (hj : j ≤ C.k) (hjn : j ≤ n + 1)
    {b : Fin 4 × Site (C.cellNum j)}
    (hside : (C.cells j hj).centre b.2 ∈ ℓ.Ω (n + 1) ↔
      (C.cells j hj).centre (b.2 + unit _ b.1) ∈ ℓ.Ω (n + 1)) :
    dataPlaqField P.hr (ℓ.boundarySeq P n hn) (ℓ.boundaryData P n hn (F.gauge w)) j hj b.1 b.2 =
      dataPlaqField P.hr (ℓ.boundarySeq P n hn)
        ((ℓ.boundaryData P n hn F).gauge fun z ↦ w (ℓ.toDomainSeq.stepCentre n hn z)) j hj
        b.1 b.2 := by
  set Dl := ℓ.boundarySeq P n hn
  rw [boundaryData_gauge]
  set V₁ := ℓ.toDomainSeq.boundaryData P.toBoundaryNumbers n hn
    ((fieldAverage C.toScales P.hr (n + 1) hn F).gauge fun y ↦ w ((C.cells (n + 1) hn).centre y))
    ((fieldAverage C.toScales P.hr n (Nat.le_of_succ_le hn) F).gauge
      fun y ↦ w ((C.cells n (Nat.le_of_succ_le hn)).centre y))
  set V₂ := (ℓ.boundaryData P n hn F).gauge fun z ↦ w (ℓ.toDomainSeq.stepCentre n hn z)
  have hloc : ∀ i (hi : i ≤ C.k) μ (y : Site (C.cellNum i)),
      ((C.cells i hi).centre y ∈ ℓ.Ω (n + 1) ↔ (C.cells i hi).centre (y + unit _ μ) ∈ ℓ.Ω (n + 1)) →
      V₁ i μ y = V₂ i μ y := fun i hi μ y h ↦
    DomainSeq.boundaryData_gauge_apply _ _ w hi h
  by_cases hm : (C.cells j hj).centre b.2 ∈ Dl.Ω j ∨
      (C.cells j hj).centre (b.2 + unit _ b.1) ∈ Dl.Ω j
  · rw [dataPlaqField_apply_of_mem _ _ _ hj hm, dataPlaqField_apply_of_mem _ _ _ hj hm]
    exact hloc j hj b.1 b.2 hside
  · cases j with
    | zero => exact absurd (Or.inl (by rw [Dl.Ω_zero]; exact mem_univ _)) hm
    | succ i =>
      have hU : (C.cells (i + 1) hj).IsUnion (ℓ.Ω (n + 1)) :=
        (ℓ.toDomainSeq.isUnion_cells hn).of_dvd (Scales.cells_side_dvd_cells hj hn hjn)
      by_cases hin : (C.cells (i + 1) hj).centre b.2 ∈ ℓ.Ω (n + 1)
      · refine dataPlaqField_succ_apply_congr_of_notMem P.hr Dl hj hU hm hin (hside.1 hin)
          fun c hc ↦ ?_
        obtain ⟨h1, h2⟩ := mem_bondsIn.1 hc
        exact congrArg Subtype.val (hloc i (by omega) c.1 c.2
          (iff_of_true (CubeGrid.mem_pointsIn.1 h1) (CubeGrid.mem_pointsIn.1 h2)))
      · refine dataPlaqField_succ_apply_congr_of_notMem P.hr Dl hj hU.compl hm
          (mem_compl.2 hin) (mem_compl.2 (mt hside.2 hin)) fun c hc ↦ ?_
        obtain ⟨h1, h2⟩ := mem_bondsIn.1 hc
        exact congrArg Subtype.val (hloc i (by omega) c.1 c.2
          (iff_of_false (mem_compl.1 (CubeGrid.mem_pointsIn.1 h1))
            (mem_compl.1 (CubeGrid.mem_pointsIn.1 h2))))

/-- **On the bonds of the plaquettes of the layers, the data of `𝐔^w` are those of `𝐔` transformed
by `ŵ = w ∘ c`** (Core, the proof of `lem:boundary-covariance`(i)): for a label formed by a step
and a bond of `T^{(j)}` with no end in the domain `Ω_{j+1}` of the localised sequence (the bonds of
the plaquettes of the data of the layer `Γ_j`, `def:regular-data`), the data of the plaquettes of
the layers of the mixed data of `𝐔^w` and of the transform of the mixed data of `𝐔` by `ŵ`
(`DomainSeq.stepCentre`) agree.

On the lattices `T^{(i)}`, `i ≥ n + 1`, the two data agree
(`DomainSeq.boundaryData_gauge_of_succ_le`).  On the layers `j ≤ n`, and at the bonds of the layer
`n + 1` which carry the averages `M(V_n)`, the ends of the bond lie on one side of the boundary of
`Ω_{n+1}` (`mem_step_Ω_iff_of_dinf_le`), where the data agree
(`dataPlaqField_boundaryData_gauge_apply_of_iff`). -/
theorem dataPlaqField_boundaryData_gauge_apply {ℓ₀ : Label C n} {hk : n < C.k}
    {σ : ℓ₀.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)} (F : GField G C.size)
    (w : Site C.size → G.carrier) {j : ℕ} (hj : j ≤ C.k) {b : Fin 4 × Site (C.cellNum j)}
    (hb : (C.cells j hj).centre b.2 ∉ ((ℓ₀.step σ hLR).boundarySeq P n hk).Ω (j + 1))
    (hb' : (C.cells j hj).centre (b.2 + unit _ b.1) ∉
      ((ℓ₀.step σ hLR).boundarySeq P n hk).Ω (j + 1)) :
    dataPlaqField P.hr ((ℓ₀.step σ hLR).boundarySeq P n hk)
        ((ℓ₀.step σ hLR).boundaryData P n hk (F.gauge w)) j hj b.1 b.2 =
      dataPlaqField P.hr ((ℓ₀.step σ hLR).boundarySeq P n hk)
        (((ℓ₀.step σ hLR).boundaryData P n hk F).gauge
          fun z ↦ w ((ℓ₀.step σ hLR).toDomainSeq.stepCentre n hk z)) j hj b.1 b.2 := by
  set ℓ := ℓ₀.step σ hLR
  set Dl := ℓ.boundarySeq P n hk
  rcases Nat.lt_or_ge n j with hjn | hjn
  · by_cases hm : (C.cells j hj).centre b.2 ∈ Dl.Ω j ∨
        (C.cells j hj).centre (b.2 + unit _ b.1) ∈ Dl.Ω j
    · rw [dataPlaqField_apply_of_mem _ _ _ hj hm, dataPlaqField_apply_of_mem _ _ _ hj hm,
        boundaryData_gauge, DomainSeq.boundaryData_gauge_of_succ_le _ _ w hj hjn]
      rfl
    · rcases Nat.lt_or_ge (n + 1) j with h' | h'
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [dataPlaqField_succ_apply_of_not_mem _ _ _ hj hm,
          dataPlaqField_succ_apply_of_not_mem _ _ _ hj hm, boundaryData_gauge,
          DomainSeq.boundaryData_gauge_of_succ_le _ _ w (by omega) (by omega)]
        rfl
      · obtain rfl : j = n + 1 := by omega
        rw [not_or] at hm
        exact dataPlaqField_boundaryData_gauge_apply_of_iff F w hj le_rfl
          (mem_step_Ω_iff_of_dinf_le P hm.1 hm.2
            ((C.cells (n + 1) hj).dinf_centre_add_unit_le b.2 b.1))
  · have hsub : Dl.Ω (n + 1) ⊆ Dl.Ω (j + 1) := Dl.Ω_anti (by omega)
    refine dataPlaqField_boundaryData_gauge_apply_of_iff F w hj (by omega)
      (mem_step_Ω_iff_of_dinf_le P (fun h ↦ hb (hsub h)) (fun h ↦ hb' (hsub h))
        (((C.cells j hj).dinf_centre_add_unit_le b.2 b.1).trans ?_))
    exact Nat.pow_le_pow_right C.L_pos (by omega)

/-- **The data of `𝐔^w` are regular with the constant of the data of `𝐔`** (Core, the proof of
`lem:boundary-covariance`(i), "it is regular with the same constant"): for a label formed by a
step and every gauge transformation `w` of `T^{(0)}` with values in `G`, the mixed data of `𝐔^w`
are regular on `𝖸` with every constant with which those of `𝐔` are; with the minimal orbit, which
does not depend on the data, this is the first statement of `lem:boundary-covariance`(i), that
`𝐇^{(n)}(𝐔^w)` is defined.

The Core's argument: on the plaquettes of the layers of the localised sequence, the data of `𝐔^w`
are those of `𝐔` transformed by `ŵ = w ∘ c` (`dataPlaqField_boundaryData_gauge_apply`, from
`lem:chain-transport`(iii) and `lem:average`(iii)), and the deviation of a plaquette is invariant
under gauge transformations (`plaqDev_eq_of_eqOnBondsIn_gauge`).  The condition that the corners
lie in `𝖸` is not used: the data of `𝐔^w` are regular on every set on which those of `𝐔` are. -/
theorem isRegularData_boundaryData_gauge {ℓ₀ : Label C n} {hk : n < C.k}
    {σ : ℓ₀.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)} {F : GField G C.size} {ε : ℝ}
    {W : Finset (Site C.size)}
    (hV : IsRegularData P.hr ((ℓ₀.step σ hLR).boundarySeq P n hk) W
      ((ℓ₀.step σ hLR).boundaryData P n hk F) ε)
    (w : Site C.size → G.carrier) :
    IsRegularData P.hr ((ℓ₀.step σ hLR).boundarySeq P n hk) W
      ((ℓ₀.step σ hLR).boundaryData P n hk (F.gauge w)) ε := by
  refine (isRegularData_congr (V' := ((ℓ₀.step σ hLR).boundaryData P n hk F).gauge
      fun z ↦ w ((ℓ₀.step σ hLR).toDomainSeq.stepCentre n hk z)) fun j hj p hp b hb ↦ ?_).2
    ((isRegularData_gauge_iff _ _ _ _ _ _).2 hV)
  have hcorner := ((DomainSeq.mem_layerPlaquettes _).1 hp).2.2
  obtain ⟨h1, h2⟩ := mem_bondsIn.1 hb
  exact dataPlaqField_boundaryData_gauge_apply F w hj
    (hcorner _ (DomainSeq.centre_mem_plaqCornerSites_of_mem hj h1))
    (hcorner _ (DomainSeq.centre_mem_plaqCornerSites_of_mem hj h2))

/-- **Off the domain `Ω_{j+1}` of the localised sequence, the data of `𝐔^w` on `T^{(j)}` are those
of `𝐔` transformed by `ŵ = w ∘ c`** (Core, the proof of `lem:boundary-covariance`(i)): for a label
formed by a step and a bond of `T^{(j)}` with no end in the domain `Ω_{j+1}` of the localised
sequence (for instance a bond of the layer `j`, `DomainSeq.mem_layerBonds`), the datum of the mixed
data of `𝐔^w` is that of the transform of the mixed data of `𝐔` by `ŵ` (`DomainSeq.stepCentre`).
On the lattices `T^{(i)}`, `i ≥ n + 1`, the two data agree
(`DomainSeq.boundaryData_gauge_of_succ_le`); on the others the ends of the bond lie on one side of
the boundary of `Ω_{n+1}` (`mem_step_Ω_iff_of_dinf_le`), where they agree bond by bond
(`DomainSeq.boundaryData_gauge_apply`). -/
theorem boundaryData_gauge_apply_of_notMem {ℓ₀ : Label C n} {hk : n < C.k}
    {σ : ℓ₀.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)} (F : GField G C.size)
    (w : Site C.size → G.carrier) {j : ℕ} (hj : j ≤ C.k) {b : Fin 4 × Site (C.cellNum j)}
    (hb : (C.cells j hj).centre b.2 ∉ ((ℓ₀.step σ hLR).boundarySeq P n hk).Ω (j + 1))
    (hb' : (C.cells j hj).centre (b.2 + unit _ b.1) ∉
      ((ℓ₀.step σ hLR).boundarySeq P n hk).Ω (j + 1)) :
    (ℓ₀.step σ hLR).boundaryData P n hk (F.gauge w) j b.1 b.2 =
      ((ℓ₀.step σ hLR).boundaryData P n hk F).gauge
        (fun z ↦ w ((ℓ₀.step σ hLR).toDomainSeq.stepCentre n hk z)) j b.1 b.2 := by
  rw [boundaryData_gauge]
  rcases Nat.lt_or_ge n j with hjn | hjn
  · rw [DomainSeq.boundaryData_gauge_of_succ_le _ _ w hj hjn]
    rfl
  · have hsub := ((ℓ₀.step σ hLR).boundarySeq P n hk).Ω_anti (show j + 1 ≤ n + 1 by omega)
    refine DomainSeq.boundaryData_gauge_apply _ _ w hj (mem_step_Ω_iff_of_dinf_le P
      (fun h ↦ hb (hsub h)) (fun h ↦ hb' (hsub h))
      (((C.cells j hj).dinf_centre_add_unit_le b.2 b.1).trans ?_))
    exact Nat.pow_le_pow_right C.L_pos (by omega)

/-- **Off the bonds of `𝖸`, the datum `V₀` of `𝐔^w` is that of `𝐔` transformed by `ŵ = w ∘ c`**
(Core, the proof of `lem:boundary-covariance`(i)): for a label formed by a step, a fine bond which
is not a bond of `𝖸` does not cross the boundary of `Ω_{n+1}`
(`mem_boundaryRegion_of_mem_step_Ω`), and there the data agree
(`DomainSeq.background_boundaryData_gauge_apply`).  The minimiser on `𝖸` is continued by `V₀` off
the bonds of `𝖸`. -/
theorem background_boundaryData_gauge_of_notMem {ℓ₀ : Label C n} {hk : n < C.k}
    {σ : ℓ₀.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)} (F : GField G C.size)
    (w : Site C.size → G.carrier) {b : Fin 4 × Site C.size}
    (hb : b ∉ bondsIn ((ℓ₀.step σ hLR).boundaryRegion n)) :
    ((ℓ₀.step σ hLR).boundaryData P n hk (F.gauge w)).background b.1 b.2 =
      (((ℓ₀.step σ hLR).boundaryData P n hk F).gauge
        fun z ↦ w ((ℓ₀.step σ hLR).toDomainSeq.stepCentre n hk z)).background b.1 b.2 := by
  rw [boundaryData_gauge]
  refine DomainSeq.background_boundaryData_gauge_apply _ _ w ?_
  have hd : Blocks.dinf b.2 (b.2 + unit _ b.1) ≤ (C.r (n + 1) hk).side := by
    rw [Blocks.dinf_comm]
    exact (dinf_add_unit _ _).trans (by have := (C.r (n + 1) hk).side_pos; omega)
  by_contra hne
  by_cases h1 : b.2 ∈ (ℓ₀.step σ hLR).Ω (n + 1)
  · have h2 : b.2 + unit _ b.1 ∉ (ℓ₀.step σ hLR).Ω (n + 1) := fun h2 ↦ hne (iff_of_true h1 h2)
    exact hb (mem_bondsIn.2 (mem_boundaryRegion_of_mem_step_Ω h1 h2 hd))
  · have h2 : b.2 + unit _ b.1 ∈ (ℓ₀.step σ hLR).Ω (n + 1) :=
      by_contra fun h2 ↦ hne (iff_of_false h1 h2)
    obtain ⟨h1', h2'⟩ := mem_boundaryRegion_of_mem_step_Ω h2 h1 (by rwa [Blocks.dinf_comm])
    exact hb (mem_bondsIn.2 ⟨h2', h1'⟩)

/-- **The data of `𝐔^w` agree with those of `𝐔` transformed by `ŵ = w ∘ c` where the problem on
`𝖸` reads them** (Core, the proof of `lem:boundary-covariance`(i)): for a label formed by a step,
on the bonds of the layers of the localised sequence (`boundaryData_gauge_apply_of_notMem`) and off
the bonds of `𝖸` (`background_boundaryData_gauge_of_notMem`). -/
theorem eqOnProblem_boundaryData_gauge {ℓ₀ : Label C n} {hk : n < C.k}
    {σ : ℓ₀.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)} (F : GField G C.size)
    (w : Site C.size → G.carrier) :
    ((ℓ₀.step σ hLR).boundaryData P n hk (F.gauge w)).EqOnProblem
      ((ℓ₀.step σ hLR).boundarySeq P n hk) ((ℓ₀.step σ hLR).boundaryRegion n)
      (((ℓ₀.step σ hLR).boundaryData P n hk F).gauge
        fun z ↦ w ((ℓ₀.step σ hLR).toDomainSeq.stepCentre n hk z)) :=
  ⟨⟨fun _ hj _ hb _ _ ↦ boundaryData_gauge_apply_of_notMem F w hj
      ((DomainSeq.mem_layerBonds _).1 hb).2.1 ((DomainSeq.mem_layerBonds _).1 hb).2.2⟩,
    fun _ hb ↦ background_boundaryData_gauge_of_notMem F w hb⟩

/-- **The localised minimiser is covariant: `U_𝖸(𝐔^w) = U_𝖸(𝐔)^ŵ`** (Core, the proof of
`lem:boundary-covariance`(i)): for a label formed by a step, under the hypotheses of
`thm:minimiser` on the support `𝖸` with which `stepBoundaryField_gauge` reads "defined" and
`0 ≤ a^v_0 ≤ c₂`, the
minimiser in the axial gauge at the configuration `𝐔^w` is the transform by `ŵ = w ∘ c`
(`DomainSeq.stepCentre`) of that at `𝐔`.

This lemma supplies the geometry of the step to `DomainSeq.localisedMinimiser_gauge`: the data of
`𝐔^w` are regular (`isRegularData_boundaryData_gauge`) and agree with those of `𝐔` transformed by
`ŵ` where the problem reads them (`eqOnProblem_boundaryData_gauge`), and `ŵ` preserves the axial
gauge of the localised sequence (`DomainSeq.isAxialGauge_gauge_stepCentre`). -/
theorem localisedMinimiser_gauge [NeZero N] {ℓ₀ : Label C n} {hk : n < C.k}
    {σ : ℓ₀.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)}
    (hRM : 2 * C.L ≤ 27 * C.L ^ P.eMc)
    (hWL : ((ℓ₀.step σ hLR).boundarySeq P n hk).ContainsLayerBlocks
      ((ℓ₀.step σ hLR).boundaryRegion n))
    (hW : ((ℓ₀.step σ hLR).boundarySeq P n hk).ContainsΩOneBonds
      ((ℓ₀.step σ hLR).boundaryRegion n))
    {B₃ : ℝ} (hM : MinimalOrbit P.hr ((ℓ₀.step σ hLR).boundarySeq P n hk)
      ((ℓ₀.step σ hLR).boundaryRegion n) P.hG P.a₀v P.a₁v B₃)
    (ha₁ : 0 ≤ P.a₁v) (ha₀ : 0 ≤ P.a₀v) (hc : P.a₀v ≤ regAvgSmallConst G P.r C.L)
    {F : GField G C.size}
    (hV : IsRegularData P.hr ((ℓ₀.step σ hLR).boundarySeq P n hk)
      ((ℓ₀.step σ hLR).boundaryRegion n) ((ℓ₀.step σ hLR).boundaryData P n hk F)
      P.a₁v)
    (w : Site C.size → G.carrier) :
    (ℓ₀.step σ hLR).toDomainSeq.localisedMinimiser P.toBoundaryNumbers
        ((ℓ₀.step σ hLR).boundaryRegion n) n hk
        (fieldAverage C.toScales P.hr (n + 1) hk (F.gauge w))
        (fieldAverage C.toScales P.hr n (Nat.le_of_succ_le hk) (F.gauge w)) =
      ((ℓ₀.step σ hLR).toDomainSeq.localisedMinimiser P.toBoundaryNumbers
        ((ℓ₀.step σ hLR).boundaryRegion n) n hk (fieldAverage C.toScales P.hr (n + 1) hk F)
        (fieldAverage C.toScales P.hr n (Nat.le_of_succ_le hk) F)).gauge
          fun z ↦ w ((ℓ₀.step σ hLR).toDomainSeq.stepCentre n hk z) := by
  refine DomainSeq.localisedMinimiser_gauge hRM hWL hW hM ha₁ ha₀ hc hV _ (fun F' hF' ↦
    (ℓ₀.step σ hLR).toDomainSeq.isAxialGauge_gauge_stepCentre (boundarySeq_Ω_subset _)
      (boundarySeq_Ω_of_lt (by omega)) hF' w)
    (isRegularData_boundaryData_gauge hV w) (eqOnProblem_boundaryData_gauge F w)

/-- **`𝐇^{(n)}` is covariant at every bond of `T^{(n)}`** (Core, `lem:boundary-covariance`(i) at
the bonds of `T^{(n)}`): under the hypotheses of `stepBoundaryField_gauge`, at every bond `b` of
`T^{(n)}`, `𝐇^{(n)}(𝐔^w)(b) = Ad_{w(b₋)} 𝐇^{(n)}(𝐔)(b)`, `b₋` the centre of the first end.  The
field `V^{(n)}_𝖸` is transformed by `ŵ` (`localisedMinimiser_gauge`,
`DomainSeq.localisedField_gauge`), and the rest is `DomainSeq.covariantBoundaryField_gauge`. -/
theorem covariantBoundaryField_gauge [NeZero N] {ℓ₀ : Label C n} {hk : n < C.k}
    {σ : ℓ₀.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)}
    (hRM : 2 * C.L ≤ 27 * C.L ^ P.eMc)
    (hWL : ((ℓ₀.step σ hLR).boundarySeq P n hk).ContainsLayerBlocks
      ((ℓ₀.step σ hLR).boundaryRegion n))
    (hW : ((ℓ₀.step σ hLR).boundarySeq P n hk).ContainsΩOneBonds
      ((ℓ₀.step σ hLR).boundaryRegion n))
    {B₃ : ℝ} (hM : MinimalOrbit P.hr ((ℓ₀.step σ hLR).boundarySeq P n hk)
      ((ℓ₀.step σ hLR).boundaryRegion n) P.hG P.a₀v P.a₁v B₃)
    (ha₁ : 0 ≤ P.a₁v) (ha₀ : 0 ≤ P.a₀v) (hc : P.a₀v ≤ regAvgSmallConst G P.r C.L)
    {F : GField G C.size}
    (hV : IsRegularData P.hr ((ℓ₀.step σ hLR).boundarySeq P n hk)
      ((ℓ₀.step σ hLR).boundaryRegion n) ((ℓ₀.step σ hLR).boundaryData P n hk F)
      P.a₁v)
    (w : Site C.size → G.carrier) (b : Fin 4 × Site (C.cellNum n)) :
    (ℓ₀.step σ hLR).toDomainSeq.covariantBoundaryField P.toBoundaryNumbers
        ((ℓ₀.step σ hLR).boundaryRegion n) n hk (F.gauge w) b =
      Ad (w ((C.cells n (Nat.le_of_succ_le hk)).centre b.2) : GLN)
        ((ℓ₀.step σ hLR).toDomainSeq.covariantBoundaryField P.toBoundaryNumbers
          ((ℓ₀.step σ hLR).boundaryRegion n) n hk F b) := by
  refine DomainSeq.covariantBoundaryField_gauge F w ?_ b
  exact DomainSeq.localisedField_gauge (fun z ↦ w ((ℓ₀.step σ hLR).toDomainSeq.stepCentre n hk z))
    (localisedMinimiser_gauge hRM hWL hW hM ha₁ ha₀ hc hV w) fun _ hb ↦
      background_boundaryData_gauge_of_notMem F w hb

/-- **`lem:boundary-covariance`(i)** (Core): for a configuration `𝐔` at which the boundary field
of the step to the order `n + 1` is defined, and every gauge transformation `w` of `T^{(0)}` with
values in `G`, `𝐇^{(n)}(𝐔^w)(b) = Ad_{w(b₋)} 𝐇^{(n)}(𝐔)(b)` at the bonds `b` of `𝖲` (whose records
`(μ, x)` have the first end `x = b₋`, a point of `T^{(n)}`).  That `𝐇^{(n)}(𝐔^w)` is then defined
is `isRegularData_boundaryData_gauge`.

"Defined" is read as the hypotheses of `thm:minimiser` on the support `𝖸` of the localised
sequence under which the axial minimiser `U_𝖸(𝐔)` is the Core's configuration
(`eq_axialMinimiser`: `2L ≤ 27 M_c`, the blocks of the layer bonds and the bonds about `Ω₁` in
`𝖸`, `MinimalOrbit`), and the regularity of the data of `𝐔` with the
constant `a^v_1`; with `0 ≤ a^v_0 ≤ c₂` (the Core's numbers satisfy it,
`MinimiserConstants.a₀v_pos` and `MinimiserConstants.a₀v_le_regAvgSmallConst`) the localised
minimiser `DomainSeq.localisedMinimiser`, measurable by definition, is that configuration
(`DomainSeq.localisedMinimiser_eq_axialMinimiser`).  The label is one formed by a step from a
label of the order `n` (the setting of `def:boundary-field`), and the numbers `P` carry the
Core's conditions `M ≥ L² M_c` and `M₁ ≤ M_c` (`BoundaryParams.eMc_add_two_le`,
`BoundaryParams.M₁_le`), under which the localised
sequence reaches the boundary of `Ω_{n+1}` (`distGE_step_Ω_sdiff_boundarySeq`); without them the
statement fails (for `M₁` larger than the torus the localised sequence is trivial, and the datum
of a bond of its layer `0` which crosses the boundary of `Ω₁` is not covariant under `ŵ`).

The proof is the Core's: by `distGE_step_Ω_sdiff_boundarySeq` the data of `𝐔^w` where the
minimiser reads them are those of `𝐔` transformed by `ŵ = w ∘ c` (`DomainSeq.stepCentre`;
`lem:chain-transport`(iii), `fieldAverage_gauge`), and they are regular
(`isRegularData_boundaryData_gauge`), so that `U_𝖸(𝐔^w) = U_𝖸(𝐔)^ŵ` (`localisedMinimiser_gauge`:
`lem:problem-covariance`, the uniqueness in the axial gauge `eq_axialMinimiser`, `ŵ` constant on
the blocks of the determining set); with `DomainSeq.stepTransport_gauge` and the algebra
`boundaryValue_gauge` this gives the statement at every bond of `T^{(n)}`
(`covariantBoundaryField_gauge`), and the first end of a bond of `𝖲` is the centre of its cell. -/
theorem stepBoundaryField_gauge [NeZero N] {ℓ₀ : Label C n} {hk : n < C.k}
    {σ : ℓ₀.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)}
    (hRM : 2 * C.L ≤ 27 * C.L ^ P.eMc)
    (hWL : ((ℓ₀.step σ hLR).boundarySeq P n hk).ContainsLayerBlocks
      ((ℓ₀.step σ hLR).boundaryRegion n))
    (hW : ((ℓ₀.step σ hLR).boundarySeq P n hk).ContainsΩOneBonds
      ((ℓ₀.step σ hLR).boundaryRegion n))
    {B₃ : ℝ} (hM : MinimalOrbit P.hr ((ℓ₀.step σ hLR).boundarySeq P n hk)
      ((ℓ₀.step σ hLR).boundaryRegion n) P.hG P.a₀v P.a₁v B₃)
    (ha₁ : 0 ≤ P.a₁v) (ha₀ : 0 ≤ P.a₀v) (hc : P.a₀v ≤ regAvgSmallConst G P.r C.L)
    {F : GField G C.size}
    (hV : IsRegularData P.hr ((ℓ₀.step σ hLR).boundarySeq P n hk)
      ((ℓ₀.step σ hLR).boundaryRegion n) ((ℓ₀.step σ hLR).boundaryData P n hk F)
      P.a₁v)
    (w : Site C.size → G.carrier) {μ : Fin 4} {x : Site C.size}
    (hx : (μ, x) ∈ (ℓ₀.step σ hLR).boundaryBonds (n + 1)) :
    (ℓ₀.step σ hLR).stepBoundaryField P n hk (F.gauge w) μ x =
      Ad (w x : GLN) ((ℓ₀.step σ hLR).stepBoundaryField P n hk F μ x) := by
  -- the first end of a bond of `𝖲` is the centre of its cell of the scale `n`
  have hxc : (C.cells n (Nat.le_of_succ_le hk)).centre
      ((C.cells n (Nat.le_of_succ_le hk)).cubeOf x) = x := by
    rw [boundaryBonds_of_one_le _ (by omega) hk] at hx
    obtain ⟨-, b, -, hbx⟩ := hx
    obtain ⟨-, rfl⟩ := Prod.ext_iff.1 hbx
    exact congrArg _ (CubeGrid.cubeOf_centre (g := C.cells n _) b.2)
  simp only [stepBoundaryField, hx, ↓reduceIte]
  rw [covariantBoundaryField_gauge hRM hWL hW hM ha₁ ha₀ hc hV w, hxc]

end Label

end WilsonLoop

end CoreLean

end
