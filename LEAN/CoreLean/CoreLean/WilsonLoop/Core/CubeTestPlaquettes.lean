module

public import CoreLean.WilsonLoop.Core.StepRegionDistance
public import CoreLean.WilsonLoop.Core.AveragePlaquettes
public import CoreLean.WilsonLoop.Core.CellCentreDistance
public import CoreLean.WilsonLoop.Core.CubeSystemSides
public import CoreLean.WilsonLoop.Core.CubeTest
public import CoreLean.WilsonLoop.Core.LocalisedSequenceCollar
public import CoreLean.WilsonLoop.Core.RegularAveragesUniform
public import CoreLean.WilsonLoop.Core.StepInnerOuter

/-!
# The plaquettes of a field at a cube with a small plaquette test

Let `□` be a cube of `𝗌_j` and `V_j` a gauge field of `T^{(j)}` whose plaquette test is small,
`f_□(V_j) ≤ α` (Core `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:cube-minimiser`(ii),
`eq:plaquette-test`).  Then the configuration `U = U_{j,□}(V_j)` has
`|U(∂p) - 1| ≤ α (a₀/a_j)²` for the plaquettes `p` of `T^{(0)}` in `□^∼`, its average of the
order `j` is `V_j` on the bonds of the top layer of the minimal sequence of `□^{∼4}`, and
`prop:regular-averages`(ii) with `i = 0` bounds the plaquettes of `V_j` whose corners lie in
`□^∼` by `2α`.  This is the first paragraph of the Core's proof of `lem:old-tests`(i)
("by the same proposition with `i = 0` and `j = n + 1`, the plaquettes of `V_{n+1}` on `T^{(n+1)}`
whose blocks lie in `□''^∼` are therefore at most `2 (1 + κ_s) ε_{n+1}`"), which the proofs of
(i) and of the first assertion of (ii) use at the tested cubes.

## Main statements

* `CoreLean.WilsonLoop.CubeSystem.plaqDev_extend_le_of_plaqTestValue_le`: a bound on the
  plaquette value `(a_n/a₀)² sup_{p ⊂ T} |U(∂p) - 1|` of a field bounds its plaquettes in `T`, of
  either orientation.
* `CoreLean.WilsonLoop.DomainSeq.dinf_le_of_mem_plaqCornerSites`: the corners of a plaquette of
  `T^{(j)}` are at the `ℓ^∞`-distance `a_j`.
* `CoreLean.WilsonLoop.CubeSystem.plaqCornerSites_subset_cubeSupport_cubeOf`: the corners of a
  plaquette of `T^{(j)}` lie in `□^∼` for the cube `□` of `𝗌_j` of any one of them;
  `CubeGrid.cubeOf_mem_inner_unionSites`, `CubeGrid.parent_mem_inner_unionSites`: the cube of a
  finer grid of a point lies in every union of cubes of a coarser grid which contains the point,
  and so does the cube which contains a cube inner to the union.
* `CoreLean.WilsonLoop.cubeSupport_subset_cubeSeq_Ω`: if `M₁ ≤ M_c ≤ M₂` and
  `(4 - l) R_j ≥ 20`, then `□^{∼l}` lies in the top domain `Ω_j` of the minimal sequence of
  `□^{∼4}` of the order `j`; with `□^{∼l} ⊆ □^{∼4}`, `cubeSupport_subset_inter_cubeSeq_Ω`.
* `CoreLean.WilsonLoop.exists_mem_fiberArgmin_cubeTestValue_le`: where the test is finite, it has
  a minimiser, at which the plaquette value is at most the test.
* `CoreLean.WilsonLoop.fieldAverage_extend_eq_of_mem_fieldsWithData`,
  `CoreLean.WilsonLoop.plaqDev_le_two_mul_of_mem_fieldsWithData`: the top constraint and the
  plaquette estimate on any union of cells in the top domain, for both cube and box tests.
* `CoreLean.WilsonLoop.plaqDev_le_two_mul_of_mem_constraintSet`: on the top domain the smaller
  of the test bound and the regularity bound controls the fine plaquettes.
* `CoreLean.WilsonLoop.fieldAverage_extend_eq_of_mem_cubeConstraintSet`: the average of the order
  `j` of a field of the constraint set of the cube is `V_j` on the bonds with both ends in `Ω_j`;
  `fieldAverage_extend_eq_of_mem_cubeConstraintSet_of_le`: so it is on the bonds in `□^{∼l}`,
  `(4 - l) R_j ≥ 20`, for any continuation off `□^{∼4}`.
* `CoreLean.WilsonLoop.plaqDev_le_two_mul_of_cubeTest_le`: **`prop:regular-averages`(ii) at the
  minimiser of a cube**. For `0 ≤ a^v_0 ≤ c₂ᵘ` the bound `f_□(V_j) ≤ α` gives `2α` on the
  plaquettes of `V_j` with corners in `□^∼`. The variant
  `plaqDev_le_two_mul_of_cubeTest_le_of_small` also accepts the smallness of `α` alone.
* `CoreLean.WilsonLoop.CubeSystem.exists_mem_inner_bondsWithin_cubeSupport`: a bond of `𝖻(Ω)` lies
  in `□'^∼` for a cube `□'` of `𝗌_{n+1}` inner to `Ω`.
* `CubeTestParams.plaqDev_le_of_testProduct_ne_zero` gives the bound `2 (1 + κ) t` around each
  cube of a nonvanishing test product in `lem:old-tests`(i) and `prop:box-background`(i).

## Implementation notes

* **No minimal orbit.**  The test of a cube is the largest plaquette value over all the minimisers
  of the problem of the cube (`cubeTest`), so that any minimiser serves; one exists by
  compactness (`SetRel.fiberArgmin_nonempty_iff`).  The statement needs neither `thm:minimiser`
  nor the identification of the test with that of the Core (`cubeTest_eq_of_isMinimal`).
* **The top layer.**  The Core says that the bonds of `T^{(j)}` in `□^{∼2}` are bonds of the top
  layer of the determining set of `□^{∼4}`.  Here `□^{∼l}`, `l ≤ 3`, is at the distance
  `(4 - l) M₂ R_j a_j` from the complement of `□^{∼4}`, and the depth of `Ω_j` is at most
  `20 M_c a_j` (`minimalDepth_le_twenty_mul`) for `M₁ ≤ M_c`. For `M_c ≤ M₂` and `l = 1` it
  suffices that `R_j ≥ 7`. The Core has `R_j ≥ 50` at the steps (`lem:old-tests`).
* **The constant `c₂ᵘ`.**  Only `prop:regular-averages`(ii) is used here, at the order of the
  cube, so the smallness is against `c₂ᵘ = regAvgUniformConst G r`, which does not depend on `L`
  and is at least the Core's `c₂` (`regAvgSmallConst_le_regAvgUniformConst`).

## References

* Core, `prop:regular-averages`(ii), `def:cube-minimiser`(ii), `eq:plaquette-test`,
  `def:minimal-sequence` and the remark after it, the proof of `lem:old-tests`(i), first paragraph.
-/

@[expose] public section

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks Cubes CubeGrid

variable {N : ℕ}

/-! ### The plaquette value bounds the plaquettes -/

namespace CubeSystem

variable {G : GaugeGroup N} (C : CubeSystem) (n : ℕ) {Z T : Finset (Site C.size)}

/-- **A bound on the plaquette value bounds the plaquettes** (Core, `eq:plaquette-test`): if
`(a_n/a₀)² sup_{p ⊂ T} |U(∂p) - 1| ≤ α` for a field `U` on `Z ⊇ T`, then
`|U(∂p) - 1| ≤ α (a₀/a_n)²` for the plaquettes of `T^{(0)}` with corners in `T`, of either
orientation and whatever the background by which `U` is continued. -/
theorem plaqDev_extend_le_of_plaqTestValue_le (hT : T ⊆ Z) {U : SupportField G Z} {α : ℝ}
    (hα : 0 ≤ α) (h : C.plaqTestValue n T U ≤ ENNReal.ofReal α) (B : GField G C.size)
    {x : Site C.size} {ν ρ : Fin 4} (hx : plaqCorners x ν ρ ⊆ T) :
    (plaqDev (U.extend B) (x, ν, ρ) : ℝ) ≤ α * (C.spacing 0 / C.spacing n) ^ 2 := by
  have h0 := C.spacing_pos 0
  have hn := C.spacing_pos n
  rw [plaqTestValue, ENNReal.ofReal_le_ofReal_iff hα, plaqValue] at h
  have hsup : (U.plaqSup T : ℝ) ≤ α * (C.spacing 0 / C.spacing n) ^ 2 := by
    have e : (C.spacing n / C.spacing 0) ^ 2 * (C.spacing 0 / C.spacing n) ^ 2 = 1 := by
      rw [← mul_pow, div_mul_div_cancel₀ h0.ne', div_self hn.ne', one_pow]
    calc (U.plaqSup T : ℝ)
        = (C.spacing n / C.spacing 0) ^ 2 * U.plaqSup T * (C.spacing 0 / C.spacing n) ^ 2 := by
          rw [mul_comm _ (U.plaqSup T : ℝ), mul_assoc, e, mul_one]
      _ ≤ α * (C.spacing 0 / C.spacing n) ^ 2 :=
          mul_le_mul_of_nonneg_right h (by positivity)
  refine plaqDev_le_of_forall_mem_plaquettesIn (by positivity) (fun p hp ↦ ?_) hx
  rw [SupportField.plaqDev_extend_congr B 1 U (plaquettesIn_mono hT hp)]
  exact (NNReal.coe_le_coe.2 (le_sup (f := plaqDev (U.extend 1)) hp)).trans hsup

/-- **A bound on the plaquettes bounds the plaquette value** (Core, `eq:plaquette-test`), the
converse of `plaqDev_extend_le_of_plaqTestValue_le`: if `|U(∂p) - 1| ≤ α (a₀/a_n)²` for the
plaquettes of `T^{(0)}` with corners in `T`, for a field `U` on `Z ⊇ T` continued by any background,
then `(a_n/a₀)² sup_{p ⊂ T} |U(∂p) - 1| ≤ α`. -/
theorem plaqTestValue_le_of_forall_plaqDev_extend_le (hT : T ⊆ Z) {U : SupportField G Z} {α : ℝ}
    (hα : 0 ≤ α) (B : GField G C.size)
    (h : ∀ (x : Site C.size) (ν ρ : Fin 4), plaqCorners x ν ρ ⊆ T →
      (plaqDev (U.extend B) (x, ν, ρ) : ℝ) ≤ α * (C.spacing 0 / C.spacing n) ^ 2) :
    C.plaqTestValue n T U ≤ ENNReal.ofReal α := by
  have h0 := C.spacing_pos 0
  have hn := C.spacing_pos n
  rw [plaqTestValue, ENNReal.ofReal_le_ofReal_iff hα, plaqValue, SupportField.plaqSup_congr hT B]
  have hsup : (((plaquettesIn T).sup (plaqDev (U.extend B)) : NNReal) : ℝ) ≤
      α * (C.spacing 0 / C.spacing n) ^ 2 := by
    have h₀ : 0 ≤ α * (C.spacing 0 / C.spacing n) ^ 2 := by positivity
    exact (Real.le_toNNReal_iff_coe_le h₀).1 (Finset.sup_le fun p hp ↦
      (Real.le_toNNReal_iff_coe_le h₀).2 (h p.1 p.2.1 p.2.2 (mem_plaquettesIn.1 hp).2))
  refine (mul_le_mul_of_nonneg_left hsup (by positivity)).trans_eq ?_
  field_simp

end CubeSystem

/-! ### The corners of a plaquette and the cubes of the tests -/

namespace DomainSeq

/-- **The corners of a plaquette of `T^{(j)}` are at the `ℓ^∞`-distance `a_j`** on the fine
lattice: they are the centres of points of `T^{(j)}` which touch (`touch_of_mem_plaqCornerSites`,
`Scales.dinf_centre_cells`). -/
theorem dinf_le_of_mem_plaqCornerSites {S : Scales} {j : ℕ} {hj : j ≤ S.k}
    {y : Site (S.cellNum j)} {μ ν : Fin 4} (hμν : μ ≠ ν) {x z : Site S.size}
    (hx : x ∈ plaqCornerSites j hj (y, μ, ν)) (hz : z ∈ plaqCornerSites j hj (y, μ, ν)) :
    dinf x z ≤ S.L ^ j := by
  have key : ∀ w ∈ plaqCornerSites j hj (y, μ, ν), ∃ u, (S.cells j hj).centre u = w := by
    intro w hw
    simp only [plaqCornerSites, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  obtain ⟨u, rfl⟩ := key x hx
  obtain ⟨v, rfl⟩ := key z hz
  refine (Scales.dinf_centre_cells hj u v).trans_le ?_
  have h := dinf_le_iff.2 (near_iff.1 (touch_of_mem_plaqCornerSites hμν hx hz))
  simpa using Nat.mul_le_mul_left (S.L ^ j) h

end DomainSeq

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g G : CubeGrid n}

/-- **The cube of a finer grid of a point of a union of cubes of a coarser grid is inner to that
union**: for `g` refining `G` (`g.side ∣ G.side`), the cube of `G` which contains the cube of `g` of
a point is the cube of `G` of the point (`CubeGrid.parent_cubeOf`). -/
theorem cubeOf_mem_inner_unionSites (h : g.side ∣ G.side) {X : Finset G.Idx} {z : Site n}
    (hz : z ∈ G.unionSites X) : g.cubeOf z ∈ g.inner (G.unionSites X) := by
  rw [inner_unionSites_of_dvd h, mem_refine, parent_cubeOf h]
  exact mem_unionSites.1 hz

/-- **The cube of a coarser grid which contains a cube inner to a union of cubes is inner to that
union**: for grids `g`, `g'` and `G`, each refining the next, the cube of `g'` which contains a cube
of `g` inner to a union of cubes of `G` is inner to it. -/
theorem parent_mem_inner_unionSites {g' : CubeGrid n} (h : g.side ∣ g'.side)
    (h' : g'.side ∣ G.side) {X : Finset G.Idx} {c : g.Idx} (hc : c ∈ g.inner (G.unionSites X)) :
    parent g g' c ∈ g'.inner (G.unionSites X) := by
  rw [← cubeOf_centre_eq_parent h]
  exact cubeOf_mem_inner_unionSites h' (mem_inner.1 hc (centre_mem_sites _))

end CubeGrid

namespace CubeSystem

variable (C : CubeSystem) {j : ℕ} {hj : j ≤ C.k}

/-- **The corners of a plaquette of `T^{(i)}`, `i ≤ j`, lie in `□^∼` for the cube `□` of `𝗌_j` of
any of its corners** (Core, the proof of `lem:old-tests`(i), "The plaquettes of `V_n`", and (ii)):
the corners are within `a_i` of each other (`DomainSeq.dinf_le_of_mem_plaqCornerSites`), the corner
`z` within `(s - 1)/2` of the centre of its cube, and `a_i` is at most the side `M₂ R_j a_j` of
`𝗆_j`. -/
theorem plaqCornerSites_subset_cubeSupport_cubeOf_of_le {i : ℕ} (hij : i ≤ j)
    {p : Site (C.cellNum i) × Fin 4 × Fin 4} (hp : p.2.1 ≠ p.2.2) {z : Site C.size}
    (hz : z ∈ DomainSeq.plaqCornerSites i (hij.trans hj) p) :
    DomainSeq.plaqCornerSites i (hij.trans hj) p ⊆
      cubeSupport C j hj ((C.s j hj).cubeOf z) 1 := by
  obtain ⟨y, μ, ν⟩ := p
  intro x hx
  rw [mem_cubeSupport_iff, one_mul]
  have hxz := DomainSeq.dinf_le_of_mem_plaqCornerSites hp hx hz
  have hzc : dinf z ((C.s j hj).centre ((C.s j hj).cubeOf z)) ≤ ((C.s j hj).side - 1) / 2 := by
    simpa using (C.s j hj).dinf_centre_le (x := z) (r := 0)
      (near_iff.1 (near_refl 0 ((C.s j hj).cubeOf z)))
  have hm := C.pow_le_m_side hij hj
  have := dinf_triangle x z ((C.s j hj).centre ((C.s j hj).cubeOf z))
  omega

/-- **The corners of a plaquette of `T^{(j)}` lie in `□^∼` for the cube `□` of `𝗌_j` of any of
its corners** (Core, the proof of `lem:old-tests`(ii): a plaquette of the layer `n + 1` "lies within
`a_{n+1}` of a tested cube `□''`, the blocks of its corners lie in `□''^∼`"): the case `i = j` of
`plaqCornerSites_subset_cubeSupport_cubeOf_of_le`. -/
theorem plaqCornerSites_subset_cubeSupport_cubeOf {p : Site (C.cellNum j) × Fin 4 × Fin 4}
    (hp : p.2.1 ≠ p.2.2) {z : Site C.size} (hz : z ∈ DomainSeq.plaqCornerSites j hj p) :
    DomainSeq.plaqCornerSites j hj p ⊆ cubeSupport C j hj ((C.s j hj).cubeOf z) 1 :=
  C.plaqCornerSites_subset_cubeSupport_cubeOf_of_le le_rfl hp hz

/-- **A bond of `𝖻(Ω)` lies in `□'^∼` for a cube `□'` of `𝗌_{n+1}` inner to `Ω`** (Core, the proof
of `lem:old-tests`(ii), "The field `V^{(n)}`"): a bond of `T^{(n)}` with an end in the union of the
cubes `Ω` of `𝗋_{n+1}` has its ends in `□'^∼` for the cube `□'` of `𝗌_{n+1}` of that end, as the
corners of the plaquette `p_{μ,μ+1}` at its first end do
(`plaqCornerSites_subset_cubeSupport_cubeOf_of_le`). -/
theorem exists_mem_inner_bondsWithin_cubeSupport {n : ℕ} (hk : n < C.k)
    {Ω : Finset (C.r (n + 1) hk).Idx} {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.stepBonds hk Ω) :
    ∃ q ∈ (C.s (n + 1) hk).inner ((C.r (n + 1) hk).unionSites Ω),
      b ∈ C.bondsWithin n hk.le (cubeSupport C (n + 1) hk q 1) := by
  have hne : b.1 ≠ b.1 + 1 := by
    have : ∀ μ : Fin 4, μ ≠ μ + 1 := by decide
    exact this _
  have key {z : Site C.size} (hz : z ∈ DomainSeq.plaqCornerSites n hk.le (b.2, b.1, b.1 + 1))
      (hzΩ : z ∈ (C.r (n + 1) hk).unionSites Ω) :
      ∃ q ∈ (C.s (n + 1) hk).inner ((C.r (n + 1) hk).unionSites Ω),
        b ∈ C.bondsWithin n hk.le (cubeSupport C (n + 1) hk q 1) := by
    have hsub := C.plaqCornerSites_subset_cubeSupport_cubeOf_of_le (hj := hk) n.le_succ
      (p := (b.2, b.1, b.1 + 1)) hne hz
    exact ⟨_, CubeGrid.cubeOf_mem_inner_unionSites (C.s_side_dvd_r hk) hzΩ,
      Scales.mem_bondsWithin.2 ⟨hsub (by simp [DomainSeq.plaqCornerSites]),
        hsub (by simp [DomainSeq.plaqCornerSites])⟩⟩
  rcases mem_stepBonds.1 hb with h | h
  · exact key (by simp [DomainSeq.plaqCornerSites]) h
  · exact key (by simp [DomainSeq.plaqCornerSites]) h

end CubeSystem

/-! ### The cube in the top domain of its minimal sequence -/

section Cube

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (C : CubeSystem)
  (hr : G.IsLogRadius r) {eMc M₁ : ℕ} {heMc : eMc ≤ C.mT} {j : ℕ} {hj : j ≤ C.k}
  {c : (C.s j hj).Idx} {hG : G.LieInput} {a₀v a₁v : ℝ}

omit [CompactSpace G.carrier] in
/-- **`□^{∼l}` lies in the top domain of the minimal sequence of `□^{∼4}`** (Core, the proof of
`lem:old-tests`(i): "the bonds of `T^{(n+1)}` in `□''^{∼2}`, which are bonds of the top layer of
its determining set"). For `M₁ ≤ M_c ≤ M₂` and `(4 - l) R_j ≥ 20`, `□^{∼l}` is at the distance
`(4 - l) M₂ R_j a_j` from the complement of `□^{∼4}` (`CubeGrid.distGE_unionSites_enlargeIter`),
and the depth of `Ω_j` is at most `20 M_c a_j` (`minimalDepth_le_twenty_mul`). -/
theorem cubeSupport_subset_cubeSeq_Ω (hM₁ : M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂)
    {l : ℕ} (hR : 20 ≤ (4 - l) * C.R j) :
    cubeSupport C j hj c l ⊆ (cubeSeq C eMc M₁ heMc j hj c).Ω j := by
  refine subset_minimalSeq_Ω_of_distGE le_rfl ?_
  have hd : DistGE ((4 - l) * (C.m j hj).side) (cubeSupport C j hj c l)
      (cubeSupport C j hj c 4)ᶜ := by
    have h := (C.m j hj).distGE_unionSites_enlargeIter
      (CubeGrid.refine (C.m j hj) (C.s j hj) {c}) l (4 - l)
    have hl : l ≤ 4 := by
      by_contra! hlt
      rw [Nat.sub_eq_zero_of_le hlt.le, zero_mul] at hR
      omega
    rwa [Nat.add_sub_cancel' hl] at h
  refine (hd.mono ?_ Subset.rfl Subset.rfl).symm
  refine (minimalDepth_le_twenty_mul (S := C.toScales) hM₁ j).trans ?_
  calc 20 * C.L ^ eMc * C.L ^ j = 20 * (C.L ^ eMc * C.L ^ j) := Nat.mul_assoc ..
    _ ≤ (4 - l) * C.R j * (C.L ^ eMc * C.L ^ j) := Nat.mul_le_mul_right _ hR
    _ ≤ (4 - l) * (C.m j hj).side := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (C.mul_pow_mul_pow_le_m_side hj hM₂ le_rfl)

omit [CompactSpace G.carrier] in
/-- For `(4 - l) R_j ≥ 20`, `□^{∼l}` lies in the support `□^{∼4}` and in the top domain of its
minimal sequence (`cubeSupport_subset_cubeSeq_Ω`): the domain of the top constraint of the problem
of the cube. -/
theorem cubeSupport_subset_inter_cubeSeq_Ω (hM₁ : M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂)
    {l : ℕ} (hR : 20 ≤ (4 - l) * C.R j) :
    cubeSupport C j hj c l ⊆ cubeSupport C j hj c 4 ∩ (cubeSeq C eMc M₁ heMc j hj c).Ω j := by
  have hl : l < 4 := Nat.sub_pos_iff_lt.1 (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hR)
  exact subset_inter (cubeSupport_mono C j hj c hl.le) (cubeSupport_subset_cubeSeq_Ω C hM₁ hM₂ hR)

/-! ### A minimiser of the problem of the cube -/

variable {C hr}

/-- **Where the plaquette test of a cube is finite, it has a minimiser** (Core,
`def:cube-minimiser`(ii)): the data are regular and the fibre of the closed graph of the problem
over `V_j` is nonempty (`isRegularCubeData_of_cubeTest_ne_top`), so that the continuous action
attains its infimum on it, the fields on `□^{∼4}` forming a compact space; at a minimiser the
plaquette value `φ` is at most the test (`cubeTestValue_le_cubeTest`). -/
theorem exists_mem_fiberArgmin_cubeTestValue_le {V : GField G (C.cellNum j)}
    (h : cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V ≠ ⊤) :
    ∃ U ∈ SetRel.fiberArgmin (cubeGraph C hr eMc M₁ heMc j hj c hG a₀v)
        (fun U ↦ (SupportField.action U : EReal)) V,
      cubeTestValue C j hj c U ≤ cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V := by
  obtain ⟨hreg, hne⟩ := isRegularCubeData_of_cubeTest_ne_top h
  obtain ⟨U, hU⟩ := (SetRel.fiberArgmin_nonempty_iff (isClosed_cubeGraph C hr eMc M₁ heMc j hj c hG
    a₀v) (continuous_coe_real_ereal.comp SupportField.continuous_action).lowerSemicontinuous).2 hne
  exact ⟨U, hU, cubeTestValue_le_cubeTest hreg hU⟩

/-! ### The top constraint on a union of cells -/

section Top

variable {e R : ℕ} {he : e ≤ C.mT} {D : DomainSeq C.toScales e he R}
  {Z T : Finset (Site C.size)} {U : SupportField G Z} {V : GField G (C.cellNum j)}

/-- **The top constraint for the data of a straight extension** (Core, `def:regular-fields`(ii),
`def:cube-minimiser` and `sec:free-data`). On bonds of the top domain in the support, the average
is the prescribed field, since the data of order `j` are `V` itself. -/
theorem fieldAverage_extend_eq_of_mem_fieldsWithData (htop : D.Ω (j + 1) = ∅)
    (hU : U ∈ fieldsWithData hr D Z (cubeData C hr j hj V)) {b : Fin 4 × Site (C.cellNum j)}
    (h₁ : (C.cells j hj).centre b.2 ∈ Z ∩ D.Ω j)
    (h₂ : (C.cells j hj).centre (b.2 + unit _ b.1) ∈ Z ∩ D.Ω j) :
    fieldAverage C.toScales hr j hj (U.extend (cubeData C hr j hj V).background) b.1 b.2 =
      V b.1 b.2 := by
  rw [mem_inter] at h₁ h₂
  have hb : b ∈ D.layerBonds j hj := by
    rw [DomainSeq.mem_layerBonds, htop]
    exact ⟨Or.inl h₁.2, notMem_empty _, notMem_empty _⟩
  rw [hU j hj b hb h₁.1 h₂.1, cubeData_self]

/-- **Plaquettes of the top data over a union of cells** (Core, `prop:regular-averages`(ii)
in the proofs of `lem:old-tests`(i) and `prop:box-background`(i)). The constraint identifies
the four bonds of the plaquette with those of the average of order `j`. -/
theorem plaqDev_le_two_mul_of_mem_fieldsWithData [NeZero N] (htop : D.Ω (j + 1) = ∅)
    (hU : U ∈ fieldsWithData hr D Z (cubeData C hr j hj V))
    (hT : (C.cells j hj).IsUnion T) (hΩ : T ⊆ Z ∩ D.Ω j)
    {α : ℝ} (hα : 0 ≤ α) (hc : α ≤ regAvgUniformConst G r)
    (hf : ∀ x ν ρ, plaqCorners x ν ρ ⊆ T →
      (plaqDev (U.extend (cubeData C hr j hj V).background) (x, ν, ρ) : ℝ) ≤
        α * (C.spacing 0 / C.spacing j) ^ 2)
    {p : Site (C.cellNum j) × Fin 4 × Fin 4} (hp : DomainSeq.plaqCornerSites j hj p ⊆ T) :
    (plaqDev V p : ℝ) ≤ 2 * α := by
  refine (le_of_eq ?_).trans
    (plaqDev_fieldAverage_le_two_mul_of_le_uniform C.toScales hr hj hT le_rfl hα hc hf le_rfl p hp)
  refine congrArg NNReal.toReal (plaqDev_congr (eqOnBondsIn_toConfig_iff.2 fun b hb ↦ ?_))
  obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
  exact (fieldAverage_extend_eq_of_mem_fieldsWithData htop hU
    (hΩ (hp (DomainSeq.centre_mem_plaqCornerSites_of_mem hj h₁)))
    (hΩ (hp (DomainSeq.centre_mem_plaqCornerSites_of_mem hj h₂)))).symm

end Top

/-- **The average of the order `j` of a field of the constraint set of a cube is `V_j`** on the
bonds of `T^{(j)}` with both ends in `□^{∼4}` and in the top domain `Ω_j` of its minimal
sequence (Core, `def:cube-minimiser`(ii)): these are bonds of the top layer `Γ_j`, the sequence
having no domain of the order `j + 1`, where the constraint `𝔙_W(V_□)` fixes the average to the
datum `M^j(Q^{s*}_j V_j) = V_j` (`cubeData_self`). -/
theorem fieldAverage_extend_eq_of_mem_cubeConstraintSet {α : ℝ} {V : GField G (C.cellNum j)}
    {U : SupportField G (cubeSupport C j hj c 4)}
    (hU : U ∈ cubeConstraintSet C hr eMc M₁ heMc j hj c hG α V) {b : Fin 4 × Site (C.cellNum j)}
    (h₁ : (C.cells j hj).centre b.2 ∈
      cubeSupport C j hj c 4 ∩ (cubeSeq C eMc M₁ heMc j hj c).Ω j)
    (h₂ : (C.cells j hj).centre (b.2 + unit _ b.1) ∈
      cubeSupport C j hj c 4 ∩ (cubeSeq C eMc M₁ heMc j hj c).Ω j) :
    fieldAverage C.toScales hr j hj (U.extend (cubeData C hr j hj V).background) b.1 b.2 =
      V b.1 b.2 :=
  fieldAverage_extend_eq_of_mem_fieldsWithData (cubeSeq_Ω_succ ..) hU.2 h₁ h₂

/-- **`M^j(U) = V_j` on the bonds of `T^{(j)}` in `□^{∼l}`**, for a field `U` of the
constraint set of a cube, continued off `□^{∼4}` by any background (Core, `def:cube-minimiser`(ii),
in the proof of `lem:old-tests`(i): "the average of the order `n + 1` of `U''` is `V_{n+1}` on the
bonds of `T^{(n+1)}` in `□''^{∼2}`, which are bonds of the top layer of its determining set", and
"so that `M^n(U) = V_n` [...] on the bonds of `T^{(n)}` in `Y`"), for `M₁ ≤ M_c ≤ M₂` and
`(4 - l) R_j ≥ 20`.  The average at these bonds depends only on the field on `□^{∼4}`
(`fieldAverage_apply_congr`), and they lie in the top domain
(`cubeSupport_subset_inter_cubeSeq_Ω`, `fieldAverage_extend_eq_of_mem_cubeConstraintSet`). -/
theorem fieldAverage_extend_eq_of_mem_cubeConstraintSet_of_le (hM₁ : M₁ ≤ C.L ^ eMc)
    (hM₂ : eMc ≤ C.eM₂) {l : ℕ} (hR : 20 ≤ (4 - l) * C.R j) {α : ℝ}
    {V : GField G (C.cellNum j)} {U : SupportField G (cubeSupport C j hj c 4)}
    (hU : U ∈ cubeConstraintSet C hr eMc M₁ heMc j hj c hG α V) (B : GField G C.size)
    {b : Fin 4 × Site (C.cellNum j)} (hb : b ∈ C.bondsWithin j hj (cubeSupport C j hj c l)) :
    fieldAverage C.toScales hr j hj (U.extend B) b.1 b.2 = V b.1 b.2 := by
  have hsub := cubeSupport_subset_inter_cubeSeq_Ω C hM₁ hM₂ hR (hj := hj) (c := c) (heMc := heMc)
  have h4 := hsub.trans inter_subset_left
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
  refine (fieldAverage_apply_congr C.toScales hr hj (isUnion_cubeSupport C j hj c 4)
    (V' := U.extend (cubeData C hr j hj V).background)
    (fun _ _ hx hx' ↦ SupportField.extend_congr B _ U (mem_bondsIn.2 ⟨hx, hx'⟩)) le_rfl b.1 b.2
    (h4 h₁) (h4 h₂)).trans ?_
  exact fieldAverage_extend_eq_of_mem_cubeConstraintSet hU (hsub h₁) (hsub h₂)

end Cube

/-! ### `prop:regular-averages`(ii) at the minimisers of the box and the cube -/

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {hr : G.IsLogRadius r}
  {C : CubeSystem} {n : ℕ}

/-- **The test bounds the data of the top layer** (Core, `prop:box-background`(i),
`prop:regular-averages`(ii)). For any field in the constraint set with data from a straight
extension, the fine plaquettes on `T` also satisfy the bound of `def:regular-fields`(i).
Thus the test bound `α` itself need not be smaller than `c₂ᵘ`. -/
theorem plaqDev_le_two_mul_of_mem_constraintSet {e R : ℕ} {he : e ≤ C.mT}
    {D : DomainSeq C.toScales e he R} {Z T : Finset (Site C.size)} {hn : n ≤ C.k}
    {V : GField G (C.cellNum n)} {U : SupportField G Z} {hG : G.LieInput} {a α : ℝ}
    (htop : D.Ω (n + 1) = ∅) (hU : U ∈ constraintSet hr D Z hG a (cubeData C hr n hn V))
    (hT : (C.cells n hn).IsUnion T) (hΩ : T ⊆ Z ∩ D.Ω n)
    (ha : 0 ≤ a) (hc : a ≤ regAvgUniformConst G r) (hα : 0 ≤ α)
    (ht : C.plaqTestValue n T U ≤ ENNReal.ofReal α)
    {p : Site (C.cellNum n) × Fin 4 × Fin 4} (hp : DomainSeq.plaqCornerSites n hn p ⊆ T) :
    (plaqDev V p : ℝ) ≤ 2 * α := by
  refine le_trans (plaqDev_le_two_mul_of_mem_fieldsWithData htop hU.2 hT hΩ
    (le_min hα ha) ((min_le_right _ _).trans hc) ?_ hp) (by gcongr; exact min_le_left _ _)
  intro x ν ρ hx
  rw [min_mul_of_nonneg _ _ (sq_nonneg _)]
  exact le_min (C.plaqDev_extend_le_of_plaqTestValue_le n (hΩ.trans inter_subset_left) hα ht _ hx)
    (plaqDev_extend_le_of_mem_regularFields D hG ha hU.1 _ hn (hx.trans hΩ))

variable {eMc M₁ : ℕ} {heMc : eMc ≤ C.mT} {j : ℕ} {hj : j ≤ C.k}
  {c : (C.s j hj).Idx} {hG : G.LieInput} {a₀v a₁v : ℝ}

/-- **The plaquettes of `V_j` near a tested cube** (Core, `prop:regular-averages`(ii)).
In `lem:old-tests`(i) the test threshold `α` is at most `c₂ᵘ`. In `prop:box-background`(i) the
regularity bound `a^v_0` of `thm:minimiser` is at most `c₂ᵘ`. Either suffices for the average
of a minimiser on the cube, which agrees with `V_j` on the bonds of the plaquette. -/
theorem plaqDev_le_two_mul_of_cubeTest_le_of_small
    (hM₁ : M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂)
    (hR : 7 ≤ C.R j) {V : GField G (C.cellNum j)} {α : ℝ} (hα : 0 ≤ α)
    (hc : α ≤ regAvgUniformConst G r ∨ 0 ≤ a₀v ∧ a₀v ≤ regAvgUniformConst G r)
    (h : cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V ≤ ENNReal.ofReal α)
    {p : Site (C.cellNum j) × Fin 4 × Fin 4}
    (hp : DomainSeq.plaqCornerSites j hj p ⊆ cubeSupport C j hj c 1) :
    (plaqDev V p : ℝ) ≤ 2 * α := by
  obtain ⟨U, hU, hφ⟩ := exists_mem_fiberArgmin_cubeTestValue_le
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  have hT := cubeSupport_one_subset_four C j hj c
  have hΩ := cubeSupport_subset_inter_cubeSeq_Ω C (heMc := heMc) (c := c) (l := 1) hM₁ hM₂
    (by omega)
  have hcell := isUnion_cubeSupport C j hj c 1
  rcases hc with hc | ⟨ha, hc⟩
  · exact plaqDev_le_two_mul_of_mem_fieldsWithData (cubeSeq_Ω_succ ..) hU.1.1.2 hcell hΩ hα hc
      (fun _ _ _ hx ↦ C.plaqDev_extend_le_of_plaqTestValue_le j hT hα (hφ.trans h) _ hx) hp
  · exact plaqDev_le_two_mul_of_mem_constraintSet (cubeSeq_Ω_succ ..) hU.1.1 hcell hΩ ha hc hα
      (hφ.trans h) hp

/-- **The plaquettes around a cube at the numbers of the minimiser** (Core,
`prop:box-background`(i)). For `0 ≤ a^v_0 ≤ c₂ᵘ` the fine plaquettes satisfy the smaller of
`α` and `a^v_0` in the units of order `j`, so `prop:regular-averages`(ii) gives `2α`. -/
theorem plaqDev_le_two_mul_of_cubeTest_le (hM₁ : M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂)
    (hR : 7 ≤ C.R j) {V : GField G (C.cellNum j)} {α : ℝ} (hα : 0 ≤ α)
    (ha : 0 ≤ a₀v) (hc : a₀v ≤ regAvgUniformConst G r)
    (h : cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V ≤ ENNReal.ofReal α)
    {p : Site (C.cellNum j) × Fin 4 × Fin 4}
    (hp : DomainSeq.plaqCornerSites j hj p ⊆ cubeSupport C j hj c 1) :
    (plaqDev V p : ℝ) ≤ 2 * α :=
  plaqDev_le_two_mul_of_cubeTest_le_of_small hM₁ hM₂ hR hα (.inr ⟨ha, hc⟩) h hp

/-! ### The test product at an arbitrary field -/

namespace CubeTestParams

variable {P : CubeTestParams C G} {hn : n ≤ C.k} {T : Finset (Site C.size)}
  {κ : ℝ} {t : ℝ≥0∞} {V : GField G (C.cellNum n)} {c : (C.s n hn).Idx}

omit [NeZero N] in
/-- **Each cube test is below the cutoff** (Core, `def:soft-test`, `prop:box-background`(i)). -/
theorem test_lt_of_testProduct_ne_zero (hκ : 0 < κ) (ht : t ≠ 0) (ht' : t ≠ ⊤)
    (h : P.testProduct n hn κ t T V ≠ 0) (hc : c ∈ (C.s n hn).inner T) :
    P.test n hn c V < (1 + ENNReal.ofReal κ) * t :=
  (softProduct_ne_zero_iff hκ ht ht').1 h c hc

/-- **Plaquettes in `□^∼` at a nonvanishing test product** (Core, `lem:old-tests`(i) and
`prop:box-background`(i)). One can apply `prop:regular-averages`(ii) using the smallness of
the test threshold or the regularity constant of the minimiser. -/
theorem plaqDev_le_of_testProduct_ne_zero
    (hM₁ : P.M₁ ≤ C.L ^ P.eMc) (hM₂ : P.eMc ≤ C.eM₂) (hR : 7 ≤ C.R n)
    (hκ : 0 < κ) (ht : t ≠ 0) (ht' : t ≠ ⊤)
    (hc : (1 + κ) * t.toReal ≤ regAvgUniformConst G P.r ∨
      0 ≤ P.a₀v ∧ P.a₀v ≤ regAvgUniformConst G P.r)
    (h : P.testProduct n hn κ t T V ≠ 0) (hcT : c ∈ (C.s n hn).inner T)
    {p : Site (C.cellNum n) × Fin 4 × Fin 4}
    (hp : DomainSeq.plaqCornerSites n hn p ⊆ cubeSupport C n hn c 1) :
    (plaqDev V p : ℝ) ≤ 2 * ((1 + κ) * t.toReal) :=
  plaqDev_le_two_mul_of_cubeTest_le_of_small hM₁ hM₂ hR (by positivity) hc
    ((test_lt_of_testProduct_ne_zero hκ ht ht' h hcT).le.trans_eq
      (ofReal_softThreshold hκ.le ht').symm) hp

end CubeTestParams

section

open scoped ENNReal NNReal Matrix.Norms.L2Operator
open Cubes CubeGrid Finset

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {C : CubeSystem} {hr : G.IsLogRadius r} {eMc M₁ : ℕ} {heMc : eMc ≤ C.mT} {j : ℕ}
  {hj : j ≤ C.k} {c : (C.s j hj).Idx} {hG : G.LieInput} {a₀v a₁v : ℝ}

/-- **`□^∼` lies in the last domain of the minimal sequence of `□^{∼4}`** (Core, the remark after `def:minimal-sequence`). -/
theorem cubeSupport_one_subset_cubeSeq_Ω (hM₂ : eMc ≤ C.eM₂) (hM₁ : M₁ ≤ C.L ^ eMc) (hR : 20 ≤ C.R j) :
    cubeSupport C j hj c 1 ⊆ (cubeSeq C eMc M₁ heMc j hj c).Ω j := by
  rw [cubeSeq, minimalSeq_Ω_of_le le_rfl]
  obtain rfl | hj0 := Nat.eq_zero_or_pos j
  · rw [minimalDomain_zero]
    exact subset_univ _
  have hfit : eMc + j ≤ C.mT + C.k := by omega
  refine subset_minimalDomain_of_distGE_two_mul hM₁ hfit ((distGE_unionSites_enlargeIter (C.m j hj) _ 1 3).symm.mono ?_ Subset.rfl Subset.rfl)
  have h1 : C.L ^ eMc ≤ C.M₂ := Nat.pow_le_pow_right C.L_pos hM₂
  have h3 := C.three_le_L
  rw [C.m_side]
  have h4 : C.L * C.L ^ (j - 1) = C.L ^ j := by rw [← pow_succ', Nat.sub_add_cancel hj0]
  calc 2 * (27 + C.L) * C.L ^ eMc * C.L ^ (j - 1) ≤ 20 * C.L * C.M₂ * C.L ^ (j - 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) h1)
    _ = C.M₂ * 20 * (C.L * C.L ^ (j - 1)) := by ring
    _ ≤ C.M₂ * C.R j * C.L ^ j := by rw [h4]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hR)
    _ ≤ 3 * (C.M₂ * C.R j * C.L ^ j) := Nat.le_mul_of_pos_left _ (by norm_num)

/-- **The plaquettes in `□^∼` of a field at which the test of the cube `□` is at most `a` are at most `2a`.** -/
theorem plaqDev_le_of_cubeTest_le [NeZero N] (hM₂ : eMc ≤ C.eM₂) (hM₁ : M₁ ≤ C.L ^ eMc) (hR : 20 ≤ C.R j) {V : GField G (C.cellNum j)} {a : ℝ}
    (ha : 0 ≤ a) (ha₀ : 0 ≤ a₀v) (hc : a₀v ≤ regAvgSmallConst G r C.L) (h : cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V ≤ ENNReal.ofReal a)
    {p : Site (C.cellNum j) × Fin 4 × Fin 4} (hp : DomainSeq.plaqCornerSites j hj p ⊆ cubeSupport C j hj c 1) : (plaqDev V p : ℝ) ≤ 2 * a := by
  -- a minimiser of the cube, whose plaquettes in `□^∼` are at most `a (a₀/a_j)²`
  obtain ⟨hreg, hne⟩ := isRegularCubeData_of_cubeTest_ne_top (h.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨U, hU⟩ := (SetRel.fiberArgmin_nonempty_iff (isClosed_cubeGraph C hr eMc M₁ heMc j hj c hG a₀v)
    (continuous_coe_real_ereal.comp SupportField.continuous_action).lowerSemicontinuous).2 hne
  have h1 := (cubeTestValue_le_cubeTest hreg hU).trans h
  rw [cubeTestValue, CubeSystem.plaqTestValue, ENNReal.ofReal_le_ofReal_iff ha, CubeSystem.plaqValue] at h1
  set B := (cubeData C hr j hj V).background with hB
  have hs : 0 < C.spacing j / C.spacing 0 := div_pos (C.spacing_pos _) (C.spacing_pos _)
  have hs' : (C.spacing 0 / C.spacing j) ^ 2 * (C.spacing j / C.spacing 0) ^ 2 = 1 := by
    rw [← mul_pow, div_mul_div_cancel₀ (C.spacing_pos j).ne', div_self (C.spacing_pos 0).ne', one_pow]
  have h41 := cubeSupport_one_subset_four C j hj c
  have hΩ := cubeSupport_one_subset_cubeSeq_Ω (heMc := heMc) (c := c) hM₂ hM₁ hR
  have h2 : ∀ x ν ρ, plaqCorners x ν ρ ⊆ cubeSupport C j hj c 1 →
      (plaqDev (U.extend B) (x, ν, ρ) : ℝ) ≤ min a a₀v * (C.spacing 0 / C.spacing j) ^ 2 := fun x ν ρ hx => by
    rw [min_mul_of_nonneg _ _ (sq_nonneg _)]
    refine le_min ?_ (plaqDev_extend_le_of_mem_regularFields _ hG ha₀ hU.1.1.1 B hj (subset_inter (hx.trans h41) (hx.trans hΩ)))
    refine plaqDev_le_of_forall_mem_plaquettesIn (by positivity) (fun q hq => ?_) hx
    rw [U.plaqSup_congr (cubeSupport_one_subset_four C j hj c) B] at h1
    have h3 : (plaqDev (U.extend B) q : ℝ) ≤ ((plaquettesIn (cubeSupport C j hj c 1)).sup (plaqDev (U.extend B)) : ℝ≥0) :=
      NNReal.coe_le_coe.2 (Finset.le_sup hq)
    calc (plaqDev (U.extend B) q : ℝ) = (C.spacing 0 / C.spacing j) ^ 2 * ((C.spacing j / C.spacing 0) ^ 2 * plaqDev (U.extend B) q) := by
          rw [← mul_assoc, hs', one_mul]
      _ ≤ (C.spacing 0 / C.spacing j) ^ 2 * a := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans h1) (sq_nonneg _)
      _ = _ := mul_comm _ _
  have h4 := plaqDev_fieldAverage_le_two_mul_of_cells C.toScales hr hj (isUnion_cubeSupport C j hj c 1) le_rfl (le_min ha ha₀) ((min_le_right _ _).trans hc) h2 p hp
  -- the average of the minimiser is the field
  have h5 : plaqDev (fieldAverage C.toScales hr j hj (U.extend B)) p = plaqDev V p := by
    refine plaqDev_congr (eqOnBondsIn_toConfig_iff.2 fun b hb => ?_)
    obtain ⟨hb1, hb2⟩ := mem_bondsIn.1 hb
    have hc1 := hp (DomainSeq.centre_mem_plaqCornerSites_of_mem hj hb1)
    have hc2 := hp (DomainSeq.centre_mem_plaqCornerSites_of_mem hj hb2)
    refine (hU.1.1.2 j hj b ?_ (h41 hc1) (h41 hc2)).trans (congrFun (congrFun (cubeData_self C hr hj V) b.1) b.2)
    refine (DomainSeq.mem_layerBonds _).2 ⟨.inl (hΩ hc1), ?_, ?_⟩ <;>
    · rw [cubeSeq_Ω_succ]
      exact notMem_empty _
  rw [h5] at h4
  exact h4.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two)

end


end WilsonLoop

end CoreLean
