module

public import CoreLean.WilsonLoop.Core.DeviationTestSetting
public import CoreLean.WilsonLoop.Core.DomainPlaquettes
public import CoreLean.WilsonLoop.Core.LevelMinimiserData
public import CoreLean.WilsonLoop.Core.StepPoint

/-!
# The bounds on the blocks of `𝒪` — the proof of `lem:deviation-test-action`, "The coordinates"

In the setting of `lem:deviation-test-action` (`HistoryTests.DeviationTestSetting`,
`Core/DeviationTestSetting.lean`), every bond of `𝖻(𝒪)` lies in the two blocks `B¹(c')` of a bond
`c' ∈ 𝖼(𝒪)`, on which the fields `V_n` and `V^{(n)} = M^n(Ũ)` satisfy the hypotheses of
`lem:block-bond-comparison`.

## Main statements

* `CoreLean.WilsonLoop.HistoryTests.DeviationTestSetting.blockBounds`: the bonds of `𝖻(𝒪)` lie
  in the blocks of a bond `c' ∈ 𝖼(𝒪)`, where `M(V_n) = M(V^{(n)})` at `c'`, the plaquettes of both
  fields are at most `2 √N B₃ ε''` and their transports within `ε_n` of `id`.
* Its named steps: `DeviationTestSetting.mem_regularFields` (`U ∈ 𝔘(2 B₃ a)`),
  `DeviationTestSetting.isRegularData_averages_of_Ω_subset` (the averages of `U` are regular for
  every sequence inside `Σ_1 ⊃ ⋯ ⊃ Σ_n ⊃ 𝒪`) and `isRegularData_deviationSeq_averages` (for `𝒮`),
  `bondsMeeting_deviationDomain_subset_bondsWithin` (`𝖻(𝒪)` lies in `H`),
  `DeviationTestSetting.isStepSetting` and `DeviationTestSetting.isStepSetting_bStar` (the sequence
  of the cube is the setting of a step, with `ε₁ = ε''` and `ε₁ = b_⋆`),
  `DeviationTestSetting.averages_succ_apply`, `DeviationTestSetting.stepAverage_eq`,
  `DeviationTestSetting.norm_plaq_sub_one_le`,
  `DeviationTestSetting.norm_plaq_deviationField_sub_one_le`,
  `DeviationTestSetting.norm_transport_sub_one_le`,
  `DeviationTestSetting.norm_transport_deviationField_sub_one_le`.
* General lemmas: `TransportRule.axialCutoff_ne_zero_iff`,
  `TransportRule.norm_transport_sub_one_le_of_axialCutoff_ne_zero`,
  `DomainSeq.IsAxialGauge.transport_fieldAverage_eq_one`, `DomainSeq.IsStepSetting.mono_eps`,
  `DomainSeq.norm_plaq_fieldAverage_sub_one_le`, `Scales.mem_bondsMeeting_succ_parent`.

## Implementation notes

* **The place of the lemmas.**  The general lemmas belong next to `TransportRule.axialCutoff_eq_one`
  (`Core/StepWeights.lean`), `DomainSeq.isAxialGauge_iff` (`Core/AxialGauge.lean`),
  `DomainSeq.IsStepSetting.nonneg` (`Core/StepPoint.lean`),
  `DomainSeq.plaqBoundHS_fieldAverage_blockPair` (`Core/AveragePlaquettes.lean`) and
  `Scales.mem_bondsMeeting` (`Core/MinimalSequence.lean`); they are here to spare the many
  dependents of those files a rebuild.

## References

* Core, the proof of `lem:deviation-test-action`, `lem:block-bond-comparison`.
-/

@[expose] public section

open Finset

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Cubes CubeGrid

/-! ### The transports where the cutoff of the axial gauge does not vanish -/

namespace TransportRule

variable {G : GaugeGroup N} {S : Scales} (𝔱 : TransportRule G S) {n : ℕ} {hn : n + 1 ≤ S.k}

-- The home of these lemmas is next to `TransportRule.axialCutoff_eq_one` (`Core/StepWeights.lean`);
-- they are here to spare the many dependents of that file a rebuild.
/-- **The cutoff of the axial gauge does not vanish iff the transports to the points off the
centres are within `ε` of `id`** (Core, `def:gauge-fixing`): `χ_Ax(𝖯, V)` is the product of the
indicators of `‖V_𝔱(y, x) - id‖ < ε` over the points `x` of the blocks of `𝖯` off their centres. -/
theorem axialCutoff_ne_zero_iff {ε : ℝ} {P : Finset (S.cells (n + 1) hn).Idx}
    {V : GField G (S.cellNum n)} :
    𝔱.axialCutoff n hn ε P V ≠ 0 ↔ ∀ z ∈ S.offCentrePoints n hn P,
      ‖(((𝔱.transport n hn V z : G.carrier) : GLN) : Mat) - 1‖ < ε := by
  simp [axialCutoff, prod_ne_zero_iff, Set.indicator_apply_eq_zero]

/-- **Where the cutoff of the axial gauge does not vanish, the transports are within `ε` of `id`**
(Core, `def:gauge-fixing`, the proof of `lem:deviation-test-action`: "as these do not vanish,
`‖V_n(y, x) - id‖ < ε_n` for these points `y` and `x ∈ B¹(y)`"): if `χ_Ax(𝖯, V) ≠ 0`, then
`‖V_𝔱(y, x) - id‖ ≤ ε` at every point `x` of the block of a point `y ∈ 𝖯`, the centre included,
where the transport is `id`. -/
theorem norm_transport_sub_one_le_of_axialCutoff_ne_zero {ε : ℝ} (hε : 0 ≤ ε)
    {P : Finset (S.cells (n + 1) hn).Idx} {V : GField G (S.cellNum n)}
    (h : 𝔱.axialCutoff n hn ε P V ≠ 0) {z : Site (S.cellNum n)}
    (hz : parent (S.cells n (by omega)) (S.cells (n + 1) hn) z ∈ P) :
    ‖(((𝔱.transport n hn V z : G.carrier) : GLN) : Mat) - 1‖ ≤ ε := by
  by_cases hc : S.blockCentre n hn z = z
  · rw [𝔱.transport_of_blockCentre_eq n hn V z hc]
    simpa using hε
  · exact (𝔱.axialCutoff_ne_zero_iff.1 h z (Scales.mem_offCentrePoints.2 ⟨hz, hc⟩)).le

end TransportRule

/-! ### The transports of the averages of a field in the axial gauge -/

namespace DomainSeq

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {𝔱 : TransportRule G S}
  {hr : G.IsLogRadius r}

-- The home of this lemma is next to `DomainSeq.isAxialGauge_iff` (`Core/AxialGauge.lean`); it is
-- here to spare the many dependents of that file a rebuild.
/-- **The transports of the averages of a field in the axial gauge are trivial in `Ω_{n+1}`**
(Core, `def:axial-gauge`, the remark after `def:step-setting`: "`V^{(n)}(y, x) = id` for
`y ∈ Γ_{n+1}`"): for a field `F` in the axial gauge of a rule `𝔱`, the transport of `M^n(F)` from
the centre of the block of order one of a point `z` of `T^{(n)}` in `Ω_{n+1}` to `z` is `id`
(`TransportRule.chainStep_centre_self`). -/
theorem IsAxialGauge.transport_fieldAverage_eq_one {F : GField G S.size}
    (hF : D.IsAxialGauge 𝔱 hr F) {n : ℕ} (hn : n + 1 ≤ S.k) {z : Site (S.cellNum n)}
    (hz : (S.cells n (by omega)).centre z ∈ D.Ω (n + 1)) :
    𝔱.transport n hn (fieldAverage S hr n (by omega) F) z = 1 :=
  (𝔱.chainStep_centre_self hr F hn z).symm.trans
    (hF _ n (Nat.lt_of_succ_le ((D.toDomSeq.mem_iff _ _).1 hz)))

-- The home of this lemma is next to `DomainSeq.IsStepSetting.nonneg` (`Core/StepPoint.lean`); it
-- is here to spare the many dependents of that file a rebuild.
/-- **The setting of a step with a larger regularity constant** (Core, `def:step-setting`(iii)):
the data regular with `ε₁` are regular with every `ε₁' ≥ ε₁` (`IsRegularData.mono`), and the
setting holds with `ε₁'` if `4 B₃ ε₁' ≤ a^v_1`. -/
theorem IsStepSetting.mono_eps [NeZero R] {hG : G.LieInput} {a₀v a₁v B₃ : ℝ} {Mc n : ℕ}
    {V : Data G S} {ε₁ ε₁' : ℝ} (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁)
    (hε : ε₁ ≤ ε₁') (h4 : 4 * B₃ * ε₁' ≤ a₁v) : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁' :=
  { hset with four_mul_le := h4, isRegularData := hset.isRegularData.mono hε }

/-- **The plaquettes of `M^n(F)` in the two blocks of a bond meeting `Ω_{n+1}`, in the operator
norm** (Core, `prop:regular-averages`(ii) with `lem:norms`(i), as the proof of
`lem:deviation-test-action` reads them, "The coordinates"): for a sequence with `2L ≤ RM` and a
field `F` whose plaquettes with corners in `Ω_n` are at most `α (a₀/a_n)²`, `0 ≤ α ≤ c₂`, the
plaquettes of `M^n(F)` with corners in the two blocks `B¹(c)` of a bond `c` of `T^{(n+1)}` meeting
`Ω_{n+1}` are at most `√N · 2α` in the operator norm: at most `2α` in the norm `|·|`
(`plaqDev_fieldAverage_le_two_mul_of_cells`, the blocks lying in `Ω_n`), and
`‖X‖ ≤ √N |X|`.  The same bound in the norm `|·|`, on the unit lattice of `T^{(n+1)}`, is
`DomainSeq.plaqBoundHS_fieldAverage_blockPair`. -/
theorem norm_plaq_fieldAverage_sub_one_le [NeZero N] (D : DomainSeq S e he R)
    (hRM : 2 * S.L ≤ R * S.L ^ e) {n : ℕ} (hn : n + 1 ≤ S.k) {F : GField G S.size} {α : ℝ}
    (hα : 0 ≤ α) (hc : α ≤ regAvgSmallConst G r S.L) (hF : D.HasSmallPlaquettes n F α)
    {c : Fin 4 × Site (S.cellNum (n + 1))} (hcΩ : c ∈ S.bondsMeeting (n + 1) hn (D.Ω (n + 1))) :
    ∀ p ∈ plaquettesIn (S.bondPts hn c),
      ‖((plaq (fieldAverage S hr n (by omega) F).toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1‖ ≤
        Real.sqrt N * (2 * α) := by
  rintro ⟨y, μ, ν⟩ hp
  have hXΩ : S.bondCells hn c ⊆ D.Ω n := by
    simpa using D.bondCells_subset_Ω_pred_of_mem_bondsMeeting hRM hn hcΩ
  have h := plaqDev_fieldAverage_le_two_mul_of_cells S hr hn (S.isUnion_bondCells hn c) n.le_succ
    hα hc (fun _ _ _ hx ↦ hF.plaqDev_le (hx.trans hXΩ)) (y, μ, ν) fun x hx ↦ by
      obtain ⟨q, hq, rfl⟩ := DomainSeq.exists_centre_eq_of_mem_plaqCornerSites hx
      exact CubeGrid.mem_pointsIn.1 ((mem_plaquettesIn.1 hp).2 hq)
  exact (norm_plaq_sub_one_le_sqrt_mul_plaqDev _ _).trans
    (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))

end DomainSeq

/-! ### The blocks of the bonds of `𝖼(𝒪)` -/

namespace Scales

variable {S : Scales} {n : ℕ} (hn : n + 1 ≤ S.k)

/-- **A bond of `T^{(n)}` lies in the two blocks of the bond of `T^{(n+1)}` at its first end, in its
direction** (Core, the proof of `lem:deviation-test-action`, "The coordinates": "its other end in
`B¹(y)` or in the block of a neighbour `y'`"): the parent of `b₊ = b₋ + e_μ` is that of `b₋` or the
next one in the direction `μ` (`CubeGrid.parent_add_unit`). -/
theorem mem_bondPts_parent (b : Fin 4 × Site (S.cellNum n)) :
    b.2 ∈ S.bondPts hn (b.1, parent (S.cells n (by omega)) (S.cells (n + 1) hn) b.2) ∧
      b.2 + unit _ b.1 ∈
        S.bondPts hn (b.1, parent (S.cells n (by omega)) (S.cells (n + 1) hn) b.2) :=
  ⟨mem_bondPts.2 (.inl rfl),
    mem_bondPts.2 (parent_add_unit (S.cells_side_dvd_cells _ hn n.le_succ) b.2 b.1)⟩

variable {hn} in
/-- **The bond of `T^{(n+1)}` at the first end of a bond meeting a union `Ω` of cells of `T^{(n+1)}`
meets `Ω`**: an end of `b` in `Ω` has its parent, an end of the parent bond, in `Ω`. -/
theorem mem_bondsMeeting_succ_parent {Ω : Finset (Site S.size)}
    (hΩ : (S.cells (n + 1) hn).IsUnion Ω) {b : Fin 4 × Site (S.cellNum n)}
    (hb : b ∈ S.bondsMeeting n (by omega) Ω) :
    ((b.1, parent (S.cells n (by omega)) (S.cells (n + 1) hn) b.2) :
      Fin 4 × Site (S.cellNum (n + 1))) ∈ S.bondsMeeting (n + 1) hn Ω := by
  have hd := S.cells_side_dvd_cells (by omega) hn n.le_succ
  refine mem_bondsMeeting.2 ?_
  rcases mem_bondsMeeting.1 hb with h | h
  · exact .inl ((hΩ.centre_mem_iff_centre_parent_mem hd _).1 h)
  · rw [hΩ.centre_mem_iff_centre_parent_mem hd] at h
    rcases parent_add_unit hd b.2 b.1 with h' | h'
    · exact .inl (by convert h using 2; exact h'.symm)
    · exact .inr (by convert h using 2; exact h'.symm)

end Scales

namespace HistoryTests

variable {C : CubeSystem} {n : ℕ} {hk : n < C.k}

/-- **The blocks of a bond of `𝖼(𝒪)` lie in the cubes of `𝗋_{n+1}` touching the cube of `□'`**
(Core, the proof of `lem:deviation-test-action`, "The place of `𝒪`" and "The coordinates": "the set
`B¹(c)` lies in `H`"), for `R_{n+1} ≥ 8`: one end of the bond lies in `𝒪`, the other within
`a_{n+1}` of it (`mem_deviationCubes_of_dinf_le`), and the cubes form a union of cells of
`T^{(n+1)}`. -/
theorem bondCells_subset_deviationCubes {c : (C.s (n + 1) hk).Idx} (hR : 8 ≤ C.R (n + 1))
    {c' : Fin 4 × Site (C.cellNum (n + 1))}
    (hc' : c' ∈ C.bondsMeeting (n + 1) hk (deviationDomain hk c)) :
    C.bondCells hk c' ⊆ deviationCubes hk c := by
  have hU := isUnion_deviationCubes hk c
  have hd : ∀ y y' : Site C.size, y ∈ deviationDomain hk c →
      Blocks.d1 y' y ≤ (C.cells (n + 1) hk).side → y' ∈ deviationCubes hk c := fun y y' hy h ↦
    mem_deviationCubes_of_dinf_le hk c hR hy ((Blocks.dinf_le_d1 _ _).trans h)
  have hO := deviationDomain_subset_unionSites_enlarge hk c
  have h₁ := (C.cells (n + 1) hk).d1_centre_add_unit_le c'.2 c'.1
  have hends : (C.cells (n + 1) hk).centre c'.2 ∈ deviationCubes hk c ∧
      (C.cells (n + 1) hk).centre (c'.2 + unit _ c'.1) ∈ deviationCubes hk c := by
    rcases Scales.mem_bondsMeeting.1 hc' with h | h
    · exact ⟨hO h, hd _ _ h (by rwa [Transports.d1_comm])⟩
    · exact ⟨hd _ _ h h₁, hO h⟩
  intro x hx
  rw [hU.mem_iff_centre]
  rcases Scales.mem_bondCells.1 hx with h | h <;> rw [h]
  exacts [hends.1, hends.2]

/-- **The bonds of `T^{(n)}` meeting `𝒪` lie in `H`** (Core, the proof of
`lem:deviation-test-action`, "The coordinates": "Every bond of `𝖻(𝒪)` lies in such a set `B¹(c)`"),
for `R_{n+1} ≥ 8`: a bond of `𝖻(𝒪)` lies in the two blocks of the bond of `T^{(n+1)}` at its first
end (`Scales.mem_bondPts_parent`), a bond of `𝖼(𝒪)` (`Scales.mem_bondsMeeting_succ_parent`), whose
blocks lie in `H` (`bondCells_subset_deviationCubes`). -/
theorem bondsMeeting_deviationDomain_subset_bondsWithin {c : (C.s (n + 1) hk).Idx}
    (hR : 8 ≤ C.R (n + 1)) :
    C.bondsMeeting n hk.le (deviationDomain hk c) ⊆ C.bondsWithin n hk.le (deviationHull hk c) := by
  intro b hb
  have hc' := Scales.mem_bondsMeeting_succ_parent (hn := hk) (isUnion_deviationDomain hk c) hb
  have hH :=
    (bondCells_subset_deviationCubes hR hc').trans (deviationCubes_subset_deviationHull hk c)
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondPts_parent hk b
  exact Scales.mem_bondsWithin.2 ⟨hH (CubeGrid.mem_pointsIn.1 h₁), hH (CubeGrid.mem_pointsIn.1 h₂)⟩

end HistoryTests

namespace HistoryTests

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {Q : LocalisedBackgroundConstants} {a : ℝ} {P Q' : Finset (C.s (n + 1) hk).Idx}
  {c : (C.s (n + 1) hk).Idx} {Vn : GField G (C.cellNum n)}
  {D : DomainSeq C.toScales C.eM C.eM_le_mT 27} {V' : Data G C.toScales}
  {U' : SupportField G (univ : Finset (Site C.size))}
  {𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27}

namespace DeviationTestSetting

variable (hS : H.DeviationTestSetting ℓ K hr hG eMc Q a P Q' c Vn D V' U')
include hS

/-! #### The numbers -/

/-- `L ≤ M_c`: `L ≤ L^{eM₁} = M₁ ≤ R₂ M₁ ≤ M_c`. -/
theorem L_le_pow_eMc : C.L ≤ C.L ^ eMc :=
  Nat.le_self_pow (by
    have := K.eM₁_le_of_mul_le (hS.minimiserSetting.L_eq ▸ hS.minimiserSetting.R₂_mul_M₁_le)
    have := K.two_le_eM₁
    omega) _

/-- `2L ≤ 27 M`, `M = L^{eM}` the block size of the sequences. -/
theorem two_mul_L_le : 2 * C.L ≤ 27 * C.L ^ C.eM :=
  C.toScales.two_mul_L_le_mul_pow (by norm_num)
    (Nat.le_self_pow (by have := hS.minimiserSetting.eMc_add_two_le; omega) _)

/-! #### The configuration `U` -/

/-- **The points of `T^{(n+1)}` of the cubes of `𝗋_{n+1}` touching the cube of `□'` belong to
`𝖯¹ \ Ω_{n+1}`** (Core, the proof of `lem:deviation-test-action`, "The place of `𝒪`": "so
`𝖯_𝒪` and the points of `T^{(n+1)}` next to `𝒪` belong to `𝖯¹ \ Ω_{n+1}`"). -/
theorem mem_gaugePointsOff {y : (C.cells (n + 1) hk).Idx}
    (hy : (C.cells (n + 1) hk).centre y ∈ deviationCubes hk c) :
    y ∈ ℓ.gaugePointsOff hk P (ℓ.newΩ hk P Q') :=
  mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, deviationCubes_subset_D₂ (hS.subset_D₃ hS.mem) hy⟩,
    disjoint_left.1 (disjoint_deviationCubes_newΩ hS.mem) hy⟩

/-- **The transports of `V_n` in the blocks of a bond of `𝖼(𝒪)` are within `ε_n` of `id`** (Core,
the proof of `lem:deviation-test-action`, "The place of `𝒪`" and "The coordinates"): the ends of
the bond are points of `𝖯¹ \ Ω_{n+1}`, where the cutoff `χ_Ax` of the term does not vanish. -/
theorem norm_transport_sub_one_le {c' : Fin 4 × Site (C.cellNum (n + 1))}
    (hc' : c' ∈ C.bondsMeeting (n + 1) hk (deviationDomain hk c)) :
    ∀ z ∈ C.bondPts hk c',
      ‖(((H.𝔱.transport n hk Vn z : G.carrier) : GLN) : Mat) - 1‖ ≤ (H.ε n).toReal := by
  intro z hz
  refine H.𝔱.norm_transport_sub_one_le_of_axialCutoff_ne_zero ENNReal.toReal_nonneg
    hS.axialCutoff_ne_zero (hS.mem_gaugePointsOff (bondCells_subset_deviationCubes
      hS.eight_le_R hc' ?_))
  rcases Scales.mem_bondPts.1 hz with h | h
  · convert C.centre_mem_bondCells_left hk c' using 2
    exact congrArg (C.cells (n + 1) hk).centre h
  · convert C.centre_mem_bondCells_right hk c' using 2

/-- **`U ∈ 𝔘(2 B₃ a)`** (Core, the proof of `lem:deviation-test-action`, "The sequence of the
cube", `thm:minimiser`(i) at the numbers `K`): `U` is minimal in the axial gauge for data regular
with the constant `2a ≤ a^v_1`, so it is the minimiser (`thm:minimiser`(ii)), which lies in
`𝔘(B₃ · 2a)`. -/
theorem mem_regularFields (ha : DeviationExplicitConstants K Q a) :
    U' ∈ regularFields D univ hG (K.B₃ * (2 * a)) := by
  have hH := (hS.minimiserSetting.isMinimalOrbit.minimiserHyp hS.fits
    (DomainSeq.Support.univ D K.eM₁ hS.minimiserSetting.eM₁_le K.R₂)).toMinimiserUniquenessHyp
  rw [hH.eq_axialMinimiser H.𝔱 (hS.isRegularData.mono ha.two_mul_le_a₁v) hS.isMinimal
    hS.isAxialGaugeOn]
  exact hH.axialMinimiser_mem_regularFields H.𝔱 (by linarith [ha.pos]) ha.two_mul_le_a₁v
    hS.isRegularData

/-- **`M^n(U) = V_n` on the bonds of `T^{(n)}` in `H`** (Core, the proof of
`lem:deviation-test-action`, "The sequence of the cube": "on `H^{(n)}_b` these are the data
`V_n`"): these bonds belong to the layer `Γ_n` of `Σ`, since `H ⊆ Σ_n` does not meet `Σ_{n+1}`,
where `U` has the data `V'`, which are `V_n` there. -/
theorem fieldAverage_apply_of_mem_bondsWithin {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.bondsWithin n hk.le (deviationHull hk c)) :
    fieldAverage C.toScales hr n hk.le (U'.extend V'.background) b.1 b.2 = Vn b.1 b.2 := by
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
  have hX := hS.hull_subset n le_rfl
  have hY := hS.disjoint_hull (n + 1) (lt_add_one n)
  have hbl : b ∈ D.layerBonds n hk.le :=
    D.mem_layerBonds.2 ⟨.inl (hX h₁), disjoint_left.1 hY h₁, disjoint_left.1 hY h₂⟩
  exact (hS.isMinimal.1.2 n hk.le b hbl (mem_univ _) (mem_univ _)).trans (hS.data_eq b hb)

/-- **`V_n = M^n(U)` on the bonds of the cubes of `𝗋_{n+1}` touching the cube of `□'`**, which lie
in `H` (`fieldAverage_apply_of_mem_bondsWithin`). -/
theorem eqOnBondsIn_fieldAverage :
    EqOnBondsIn ((C.cells n hk.le).pointsIn (deviationCubes hk c)) Vn.toConfig
      (fieldAverage C.toScales hr n hk.le (U'.extend V'.background)).toConfig :=
  eqOnBondsIn_toConfig_iff.2 fun b hb ↦ by
    obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
    exact (hS.fieldAverage_apply_of_mem_bondsWithin (Scales.mem_bondsWithin.2
      ⟨deviationCubes_subset_deviationHull hk c (mem_pointsIn.1 h₁),
        deviationCubes_subset_deviationHull hk c (mem_pointsIn.1 h₂)⟩)).symm

/-! #### The configuration `Ũ` of the sequence of the cube -/

/-- **The averages of `U` are regular with the constant `ε''` for every sequence inside
`Σ_1 ⊃ ⋯ ⊃ Σ_n ⊃ 𝒪`** (Core, the proof of `lem:deviation-test-action`, "The sequence of the cube",
`lem:two-minimisers`(i)): for a sequence `𝒮'` with `𝒮'_j ⊆ Σ_j` for `j ≤ n`, `𝒮'_{n+1} ⊆ 𝒪` and
`𝒮'_{n+2} = ∅`, the plaquettes of `U` are at most `2 B₃ a (a₀/a_j)²` in the layers `j ≤ n` of
`Σ`, so at most `2 L² B₃ a (a₀/a_j)²` in the domain of every index `j` of `𝒮'`, `𝒪` lying in
`Σ_n`; and `L² · 2 L² B₃ a ≤ c₂`.  The sequence `𝒮` of the cube and its old sequence
`Σ_1 ⊃ ⋯ ⊃ Σ_n` are two such. -/
theorem isRegularData_averages_of_Ω_subset (ha : DeviationExplicitConstants K Q a)
    {𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27} (h₁ : ∀ j ≤ n, 𝒮.Ω j ⊆ D.Ω j)
    (h₂ : 𝒮.Ω (n + 1) ⊆ deviationDomain hk c) (h₃ : 𝒮.Ω (n + 2) = ∅) :
    IsRegularData hr 𝒮 univ (Data.averages hr (U'.extend V'.background))
      (deviationEps L K.B₃ a) := by
  have hL : C.L = L := hS.fits.L_eq
  subst hL
  have hB := K.one_le_B₃
  have ha₀ := ha.pos
  have hα : 0 ≤ K.B₃ * (2 * a) := by positivity
  have hU := DomainSeq.HasSmallPlaquettesOn.of_mem_regularFields hα
    (hS.mem_regularFields ha) V'.background
  have hΩ (j : ℕ) : 𝒮.Ω j ⊆ D.Ω (j - 1) := by
    rcases lt_trichotomy j (n + 1) with hj | rfl | hj
    · exact (h₁ j (by omega)).trans (D.Ω_anti (Nat.sub_le ..))
    · exact h₂.trans ((deviationDomain_subset_deviationHull hk c).trans (hS.hull_subset n le_rfl))
    · exact (𝒮.Ω_anti (show n + 2 ≤ j by omega)).trans (by rw [h₃]; exact empty_subset _)
  have hp : 𝒮.HasSmallPlaquettesOn univ (U'.extend V'.background)
      (K.B₃ * (2 * a) * (C.L : ℝ) ^ 2) :=
    fun j hj _ _ _ hx ↦ hU.plaqDev_le_of_subset_Ω_pred hα hj
      (hx.trans (inter_subset_inter Subset.rfl (hΩ j)))
  have h := hp.isRegularData_averages hr hS.two_mul_L_le (fun _ ↦ Subset.rfl)
    Subset.rfl 𝒮.hasCollar_univ (by positivity) (by have := ha.two_mul_le_c₂; nlinarith)
  convert h using 1
  rw [deviationEps]
  ring

/-- **The data of `𝒮` are regular with the constant `ε''`** (Core, the proof of
`lem:deviation-test-action`, "The sequence of the cube", `lem:two-minimisers`(i)):
`isRegularData_averages_of_Ω_subset` for the sequence of the cube. -/
theorem isRegularData_deviationSeq_averages (ha : DeviationExplicitConstants K Q a)
    (h𝒮 : IsDeviationSeq K D 𝒮 c) :
    IsRegularData hr 𝒮 univ (Data.averages hr (U'.extend V'.background))
      (deviationEps L K.B₃ a) :=
  hS.isRegularData_averages_of_Ω_subset ha (fun j hj ↦ (h𝒮.Ω_eq j hj).le)
    h𝒮.Ω_succ.le h𝒮.Ω_succ_succ

/-- **The sequence of the cube with its data is the setting of a step** (Core, the proof of
`lem:deviation-test-action`, "The sequence of the cube": "with the old sequence
`Σ_1 ⊃ ⋯ ⊃ Σ_n` and the domain `𝒪`, the sequence `𝒮` and its data form a setting of a step"),
with the bound `M_c = L^{eMc}` on the block size and the regularity constant `ε''`.  The Core
takes `ε₁ = b_⋆ ≥ ε''`, which `ε''` implies (`isStepSetting_bStar`). -/
theorem isStepSetting (ha : DeviationExplicitConstants K Q a) (h𝒮 : IsDeviationSeq K D 𝒮 c) :
    𝒮.IsStepSetting hr hG K.a₀v K.a₁v K.B₃ (C.L ^ eMc) n
      (Data.averages hr (U'.extend V'.background)) (deviationEps L K.B₃ a) where
  twentySeven_le_R := le_rfl
  blockSize_le :=
    Nat.pow_le_pow_right C.L_pos (by have := hS.minimiserSetting.eMc_add_two_le; omega)
  Ω_eq_empty := h𝒮.Ω_succ_succ
  minimalOrbit := hS.minimiserSetting.isMinimalOrbit.minimalOrbit h𝒮.fits
    (DomainSeq.Support.univ 𝒮 K.eM₁ hS.minimiserSetting.eM₁_le K.R₂)
  four_mul_le := ha.four_mul_deviationEps_le
  isRegularData := hS.isRegularData_deviationSeq_averages ha h𝒮

/-- **The sequence of the cube with its data is the setting of a step with the regularity
constant `b_⋆`** (Core, the proof of `lem:deviation-test-action`, "The sequence of the cube":
"with the regularity constant `ε₁ := b_⋆ ≥ ε''`, by `eq:deviation-a-star`"): `isStepSetting` with
`ε'' ≤ b_⋆` and `4 B₃ b_⋆ ≤ a^v_1` (`IsStepSetting.mono_eps`). -/
theorem isStepSetting_bStar (ha : DeviationExplicitConstants K Q a)
    (h𝒮 : IsDeviationSeq K D 𝒮 c) :
    𝒮.IsStepSetting hr hG K.a₀v K.a₁v K.B₃ (C.L ^ eMc) n
      (Data.averages hr (U'.extend V'.background)) (deviationBStar N L K.B₃ a) :=
  (hS.isStepSetting ha h𝒮).mono_eps
    (deviationEps_le_deviationBStar (hS.fits.L_eq ▸ C.L_pos) K.one_le_B₃ ha.pos.le)
    ha.four_mul_bStar_le

/-- **`V^{(n)} = V_n` on the bonds of `T^{(n)}` in `H` with no end in `𝒪`** (Core, the proof of
`lem:deviation-test-action`, "The sequence of the cube": "since `Ũ` reproduces its data,
`V^{(n)} = M^n(U) = V_n` on the bonds of `T^{(n)}` in `H` with no end in `𝒪`"): these bonds belong
to the layer `Γ_n` of `𝒮`, where `Ũ` has the data `M^n(U)`. -/
theorem deviationField_apply_of_mem_bondsWithin (ha : DeviationExplicitConstants K Q a)
    (h𝒮 : IsDeviationSeq K D 𝒮 c) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.bondsWithin n hk.le (deviationHull hk c))
    (hb' : b ∉ C.bondsMeeting n hk.le (deviationDomain hk c)) :
    H.deviationField hk hr hG K 𝒮 (U'.extend V'.background) b.1 b.2 = Vn b.1 b.2 := by
  obtain ⟨h₁, -⟩ := Scales.mem_bondsWithin.1 hb
  rw [Scales.mem_bondsMeeting, not_or] at hb'
  have hbl : b ∈ 𝒮.layerBonds n hk.le := 𝒮.mem_layerBonds.2
    ⟨.inl (by rw [h𝒮.Ω_eq n le_rfl]; exact hS.hull_subset n le_rfl h₁),
      by rw [h𝒮.Ω_succ]; exact hb'.1, by rw [h𝒮.Ω_succ]; exact hb'.2⟩
  rw [HistoryTests.deviationField, evaluationField_eq_fieldAverage,
    (hS.isStepSetting ha h𝒮).fieldAverage_stepBackgroundField hS.L_le_pow_eMc
      ha.deviationEps_le_a₁v H.𝔱 hk.le hbl, Data.averages_apply_of_le hr _ hk.le]
  exact hS.fieldAverage_apply_of_mem_bondsWithin hb

/-! #### The bounds on the blocks of a bond of `𝖼(𝒪)` -/

/-- **`M^{n+1}(U) = M(V_n)` on `𝖼(𝒪)`** (Core, the proof of `lem:deviation-test-action`, "The
sequence of the cube": "`M^{n+1}(U) = M(V_n) = V_{n+1}` on `𝖼(𝒪)`"): `M^{n+1}(U) = M(M^n(U))`, and
`M(M^n(U)) = M(V_n)` at a bond `c'` of `𝖼(𝒪)`, the average reading the field on the bonds of the two
blocks of `c'`, which lie in `H`, where `M^n(U) = V_n` (`stepAverage_apply_congr`). -/
theorem averages_succ_apply {c' : Fin 4 × Site (C.cellNum (n + 1))}
    (hc' : c' ∈ C.bondsMeeting (n + 1) hk (deviationDomain hk c)) :
    Data.averages hr (U'.extend V'.background) (n + 1) c'.1 c'.2 =
      stepAverage C.toScales hr n hk Vn c'.1 c'.2 := by
  have hcells := bondCells_subset_deviationCubes hS.eight_le_R hc'
  rw [Data.averages_apply_of_le hr _ hk, fieldAverage_succ_eq_stepAverage C.toScales hr hk]
  exact (stepAverage_apply_congr hr hk (isUnion_deviationCubes hk c) le_rfl
    (hcells (C.centre_mem_bondCells_left hk c')) (hcells (C.centre_mem_bondCells_right hk c'))
    hS.eqOnBondsIn_fieldAverage).symm

/-- **`M(V_n) = M(V^{(n)})` on `𝖼(𝒪)`** (Core, the proof of `lem:deviation-test-action`, "The
sequence of the cube": "`M^{n+1}(U) = M(V_n) = V_{n+1}` on `𝖼(𝒪)`" and "`M(V^{(n)}) = V_{n+1}` on
`𝖼(𝒪)`"): a bond of `𝖼(𝒪)` belongs to the layer `Γ_{n+1}` of `𝒮`, where `Ũ` has the data
`M^{n+1}(U)`, which is `M(V_n)` there (`averages_succ_apply`). -/
theorem stepAverage_eq (ha : DeviationExplicitConstants K Q a) (h𝒮 : IsDeviationSeq K D 𝒮 c)
    {c' : Fin 4 × Site (C.cellNum (n + 1))}
    (hc' : c' ∈ C.bondsMeeting (n + 1) hk (deviationDomain hk c)) :
    stepAverage C.toScales hr n hk Vn c'.1 c'.2 =
      stepAverage C.toScales hr n hk
        (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) c'.1 c'.2 := by
  have hbl : c' ∈ 𝒮.layerBonds (n + 1) hk := by
    rw [𝒮.layerBonds_eq_sdiff, mem_sdiff, h𝒮.Ω_succ, show n + 1 + 1 = n + 2 by rfl,
      h𝒮.Ω_succ_succ]
    exact ⟨hc', by simp⟩
  rw [← hS.averages_succ_apply hc', ← (hS.isStepSetting ha h𝒮).fieldAverage_stepBackgroundField
    hS.L_le_pow_eMc ha.deviationEps_le_a₁v H.𝔱 hk hbl,
    fieldAverage_succ_eq_stepAverage C.toScales hr hk]
  rfl

/-- **The plaquettes of `V_n` in the blocks of a bond of `𝖼(𝒪)`** (Core, the proof of
`lem:deviation-test-action`, "The coordinates": "the field `V_n = M^n(U)` has the bound
`4 B₃ a_⋆ ≤ ε''`"): `V_n = M^n(U)` on the bonds of the blocks, which lie in `H`, and the plaquettes
of `M^n(U)` there are at most `√N · 4 B₃ a ≤ 2 √N B₃ ε''` in the operator norm
(`DomainSeq.norm_plaq_fieldAverage_sub_one_le`, `U ∈ 𝔘(2 B₃ a)`). -/
theorem norm_plaq_sub_one_le (ha : DeviationExplicitConstants K Q a) (h𝒮 : IsDeviationSeq K D 𝒮 c)
    {c' : Fin 4 × Site (C.cellNum (n + 1))}
    (hc' : c' ∈ C.bondsMeeting (n + 1) hk (deviationDomain hk c)) :
    ∀ p ∈ plaquettesIn (C.bondPts hk c'),
      ‖((plaq Vn.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1‖ ≤
        2 * Real.sqrt N * K.B₃ * deviationEps L K.B₃ a := by
  intro p hp
  have hL : C.L = L := hS.fits.L_eq
  subst hL
  have hB := K.one_le_B₃
  have hcells := bondCells_subset_deviationCubes hS.eight_le_R hc'
  have hV : EqOnBondsIn (C.bondPts hk c') Vn.toConfig
      (fieldAverage C.toScales hr n hk.le (U'.extend V'.background)).toConfig :=
    hS.eqOnBondsIn_fieldAverage.mono fun _ hz ↦ mem_pointsIn.2 (hcells (mem_pointsIn.1 hz))
  rw [plaq_congr_of_bondsIn hV (mem_plaquettesIn.1 hp).2]
  have hU := hS.mem_regularFields ha
  have hε := two_mul_le_deviationEps C.L_pos K.one_le_B₃ ha.pos.le
  have hF : 𝒮.HasSmallPlaquettes n (U'.extend V'.background) (K.B₃ * (2 * a)) := fun x ν ρ hx ↦
    plaqDev_extend_le_of_mem_regularFields D hG (mul_nonneg K.B₃_pos.le (by linarith [ha.pos])) hU
      V'.background hk.le
      (subset_inter (subset_univ _) (by rwa [← h𝒮.Ω_eq n le_rfl]))
  refine (𝒮.norm_plaq_fieldAverage_sub_one_le hS.two_mul_L_le hk
    (mul_nonneg K.B₃_pos.le (by linarith [ha.pos]))
    ((mul_le_mul_of_nonneg_left hε (by linarith)).trans ha.B₃_mul_deviationEps_le) hF
    (by rwa [h𝒮.Ω_succ]) p hp).trans ?_
  calc Real.sqrt N * (2 * (K.B₃ * (2 * a))) = 2 * Real.sqrt N * K.B₃ * (2 * a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hε
      (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) K.B₃_pos.le)

/-- **The plaquettes of `V^{(n)}` in the blocks of a bond of `𝖼(𝒪)`** (Core, the proof of
`lem:deviation-test-action`, "The coordinates": "the field `V^{(n)} = M^n(Ũ)` the bound
`2 B₃ ε''`"): the plaquettes of `Ũ` are at most `B₃ ε'' (a₀/a_n)²` in `𝒮_n` (`thm:minimiser`(i)),
so those of `M^n(Ũ)` in the blocks at most `√N · 2 B₃ ε''` in the operator norm
(`DomainSeq.norm_plaq_fieldAverage_sub_one_le`). -/
theorem norm_plaq_deviationField_sub_one_le (ha : DeviationExplicitConstants K Q a)
    (h𝒮 : IsDeviationSeq K D 𝒮 c) {c' : Fin 4 × Site (C.cellNum (n + 1))}
    (hc' : c' ∈ C.bondsMeeting (n + 1) hk (deviationDomain hk c)) :
    ∀ p ∈ plaquettesIn (C.bondPts hk c'),
      ‖((plaq (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)).toConfig p.2.1 p.2.2
        p.1 : GLN) : Mat) - 1‖ ≤ 2 * Real.sqrt N * K.B₃ * deviationEps L K.B₃ a := by
  intro p hp
  have hset := hS.isStepSetting ha h𝒮
  have hL : C.L = L := hS.fits.L_eq
  subst hL
  have hε := deviationEps_nonneg (L := C.L) K.B₃_pos.le ha.pos.le
  refine (𝒮.norm_plaq_fieldAverage_sub_one_le hS.two_mul_L_le hk (mul_nonneg K.B₃_pos.le hε)
    ha.B₃_mul_deviationEps_le (hset.hasSmallPlaquettes_stepBackgroundField hS.L_le_pow_eMc
      K.B₃_pos.le ha.deviationEps_le_a₁v H.𝔱 hk.le) (by rwa [h𝒮.Ω_succ]) p hp).trans (le_of_eq ?_)
  ring

/-- **The transports of `V^{(n)}` in the blocks of a bond of `𝖼(𝒪)` are within `ε_n` of `id`**
(Core, the proof of `lem:deviation-test-action`, "The coordinates": "for a block in `𝒪` by the first
step, and for a block outside `𝒪` because there `V^{(n)} = V_n` on the bonds of the block"): in a
block of `𝒪 = 𝒮_{n+1}` they are `id`, `Ũ` being in the axial gauge; a block outside `𝒪` lies in
`H` and its bonds have no end in `𝒪`, so `V^{(n)} = V_n` there and the transports are those of
`V_n`. -/
theorem norm_transport_deviationField_sub_one_le (ha : DeviationExplicitConstants K Q a)
    (h𝒮 : IsDeviationSeq K D 𝒮 c) {c' : Fin 4 × Site (C.cellNum (n + 1))}
    (hc' : c' ∈ C.bondsMeeting (n + 1) hk (deviationDomain hk c)) :
    ∀ z ∈ C.bondPts hk c', ‖(((H.𝔱.transport n hk
      (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) z : G.carrier) : GLN) : Mat) -
        1‖ ≤ (H.ε n).toReal := by
  intro z hz
  have hd := C.cells_side_dvd_cells hk.le hk n.le_succ
  have hO := isUnion_deviationDomain hk c
  by_cases hzO : (C.cells n hk.le).centre z ∈ deviationDomain hk c
  · rw [HistoryTests.deviationField, evaluationField_eq_fieldAverage,
      ((hS.isStepSetting ha h𝒮).isAxialGauge_stepBackgroundField hS.L_le_pow_eMc
        ha.deviationEps_le_a₁v H.𝔱).transport_fieldAverage_eq_one hk (by rwa [h𝒮.Ω_succ])]
    simp
  · -- the points of the block of `z` lie in `H` and outside `𝒪`
    have hw : ∀ w, parent (C.cells n hk.le) (C.cells (n + 1) hk) w =
        parent (C.cells n hk.le) (C.cells (n + 1) hk) z →
        (C.cells n hk.le).centre w ∈ deviationHull hk c ∧
          (C.cells n hk.le).centre w ∉ deviationDomain hk c := fun w hwz ↦ by
      refine ⟨deviationCubes_subset_deviationHull hk c (bondCells_subset_deviationCubes
        hS.eight_le_R hc' (Scales.mem_bondCells.2 ?_)), fun h ↦ hzO ?_⟩
      · rw [cubeOf_centre_eq_parent hd, hwz]
        exact Scales.mem_bondPts.1 hz
      · rw [hO.centre_mem_iff_centre_parent_mem hd, hwz] at h
        exact (hO.centre_mem_iff_centre_parent_mem hd z).2 h
    rw [H.𝔱.transport_congr n hk _ Vn z fun b hb ↦ ?_]
    · exact hS.norm_transport_sub_one_le hc' z hz
    · obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
      have h₁' := hw _ (mem_children.1 h₁)
      have h₂' := hw _ (mem_children.1 h₂)
      exact deviationField_apply_of_mem_bondsWithin hS ha h𝒮
        (Scales.mem_bondsWithin.2 ⟨h₁'.1, h₂'.1⟩)
        (by rw [Scales.mem_bondsMeeting, not_or]; exact ⟨h₁'.2, h₂'.2⟩)

/-- **The bounds of `lem:block-bond-comparison` on the blocks of `𝒪`** (Core, the proof of
`lem:deviation-test-action`, "The coordinates"): every bond of `𝖻(𝒪)` lies in the two blocks
`B¹(c')` of a bond `c' ∈ 𝖼(𝒪)`, on which `M(V_n)(c') = M(V^{(n)})(c')`, the plaquettes of `V_n`
and of `V^{(n)}` are at most `η = 2 √N B₃ ε''` in the operator norm (by the plaquettes of `U` and of
`Ũ`, `thm:minimiser`(i) at `K`, the data of `𝒮` regular with `ε''` by `lem:two-minimisers`(i), and
`prop:regular-averages`(ii)), and their transports from the centres of the blocks are within `ε_n`
of `id` (by `χ_Ax ≠ 0` in `𝒪 ⊆ 𝖯¹ \ Ω_{n+1}`, and by `V^{(n)} = V_n` on the blocks outside `𝒪`).
The explicit conditions of `eq:deviation-a-star` on `a` make `lem:two-minimisers`(i) apply and
the minimal configuration `Ũ` of `𝒮` exist. -/
theorem blockBounds (ha : DeviationExplicitConstants K Q a) (h𝒮 : IsDeviationSeq K D 𝒮 c) :
    ∀ b ∈ C.bondsMeeting n hk.le (deviationDomain hk c), ∃ c' : Fin 4 × Site (C.cellNum (n + 1)),
      b.2 ∈ C.bondPts hk c' ∧ b.2 + unit _ b.1 ∈ C.bondPts hk c' ∧
      stepAverage C.toScales hr n hk Vn c'.1 c'.2 =
        stepAverage C.toScales hr n hk
          (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) c'.1 c'.2 ∧
      (∀ p ∈ plaquettesIn (C.bondPts hk c'),
        ‖((plaq Vn.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1‖ ≤
        2 * Real.sqrt N * K.B₃ * deviationEps L K.B₃ a) ∧
      (∀ p ∈ plaquettesIn (C.bondPts hk c'),
        ‖((plaq (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)).toConfig p.2.1 p.2.2
          p.1 : GLN) : Mat) - 1‖ ≤ 2 * Real.sqrt N * K.B₃ * deviationEps L K.B₃ a) ∧
      (∀ z ∈ C.bondPts hk c', ‖(((H.𝔱.transport n hk Vn z : G.carrier) : GLN) : Mat) - 1‖ ≤
        (H.ε n).toReal) ∧
      (∀ z ∈ C.bondPts hk c', ‖(((H.𝔱.transport n hk
        (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) z : G.carrier) : GLN) : Mat) -
          1‖ ≤ (H.ε n).toReal) := by
  intro b hb
  have hc' := Scales.mem_bondsMeeting_succ_parent (hn := hk) (isUnion_deviationDomain hk c) hb
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondPts_parent hk b
  exact ⟨_, h₁, h₂, hS.stepAverage_eq ha h𝒮 hc', hS.norm_plaq_sub_one_le ha h𝒮 hc',
    hS.norm_plaq_deviationField_sub_one_le ha h𝒮 hc', hS.norm_transport_sub_one_le hc',
    hS.norm_transport_deviationField_sub_one_le ha h𝒮 hc'⟩

end DeviationTestSetting

end HistoryTests

end WilsonLoop

end CoreLean
