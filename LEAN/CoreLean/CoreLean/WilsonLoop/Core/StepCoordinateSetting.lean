module

public import CoreLean.RetainedUnitLinearisingStep
public import CoreLean.WilsonLoop.Core.AxialMinimiser
public import CoreLean.WilsonLoop.Core.AveragePlaquettes
public import CoreLean.WilsonLoop.Core.UnitAverageBondBridge
public import CoreLean.WilsonLoop.Core.StepPoint

/-!
# The coordinates of a step: `prop:unit-linearising`(iv)

In the setting of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:step-setting`), the sets `𝖻(𝒪)`, `𝖼(𝒪)`, the data on the bonds of the layer `Γ_n` and the
average `V^{(n)}` of the background form a real setting of the coordinates
(`def:coordinate-setting`): at every bond `c` of `𝖼(𝒪)` the hypothesis of
`lem:unit-average-bond` holds, with a form `A` with values in `𝔤` (`prop:unit-linearising`(iv)).
This file proves the two parts of the Core's proof of (iv): the gauge at a bond of a gauge field
with small plaquettes in the two blocks of the bond, and the case of a step.

## Main statements

* `CoreLean.WilsonLoop.exists_isNearTrivialWith_of_plaqBoundHS`: `prop:unit-linearising`(iv),
  a gauge: a configuration with values in `G` on the bonds of the two blocks of a bond `c`, whose
  plaquettes with corners there are small, satisfies the hypothesis of `lem:unit-average-bond` at
  `c`, with `A ∈ 𝔤` and `u_c(z_c) = V(γ_c)`.
* `CoreLean.WilsonLoop.localGaugeField_twoBlocks`: values in `G` on the bonds of the two blocks
  are upstream's `LocalGaugeField` on its box `twoBlocks`.
* `CoreLean.WilsonLoop.exists_isNearTrivialWith_fieldAverage`: the case of one bond `c` of
  `T^{(n+1)}`, for the average `M^n(U)` of a gauge field `U` with small plaquettes in the blocks of
  order `n + 1` of `c`.
* `CoreLean.WilsonLoop.DomainSeq.exists_isNearTrivialWith_stepData`: the case of a step at any
  gauge field `U` with small plaquettes in `Ω_n` in the place of the background, for the average
  `M^n(U)`.
* `CoreLean.WilsonLoop.DomainSeq.exists_isNearTrivialWith_stepBackground_of_le`: the case of a
  step under the condition `2 B_3 ε₁ ≤ α` on the constant `ε₁ ≤ a^v_1` of the regularity of the
  data, with `u_c(z_c) = V^{(n)}(γ_c)`.
* `CoreLean.WilsonLoop.DomainSeq.exists_isNearTrivialWith_stepBackground`: the case of a step in
  the Core's form, under `1 ≤ B_3` and `2 B_3 a^v_1 ≤ α`, with `u_c(z_c) = V^{(n)}(γ_c)`.
* `CoreLean.WilsonLoop.DomainSeq.exists_isCoordinateSetting_fieldAverage`: (iv) on a support in
  the form of `def:coordinate-setting`: `M^n(U)` of a regular field `U` with the data `V` forms with
  `V_n` as the fixed field a setting of the coordinates of `𝖻(𝒪)`, `𝖼(𝒪)`; with
  `DomainSeq.mem_layerBonds_of_mem_fixedBonds` (the bonds of `𝖿'` are bonds of `Γ_n`),
  `DomainSeq.fieldAverage_cast_apply_of_mem_fixedBonds` (`M^n(U) = V_n` on `𝖿'`) and
  `DomainSeq.fieldAverage_succ_apply_of_mem_fieldsWithData` (`M^{n+1}(U) = V_{n+1}` on `𝖼(𝒪)`).

## Implementation notes

* **The hypotheses are the Core's, but for the connectedness.**  The Core's `G` is compact and
  connected (the opening of the Core, before `def:group`, `sec:group`); the statements do not
  assume it connected, and the closedness of `G` follows from its compactness
  (`GaugeGroup.isClosed_mats`).  The Core's `M_c` satisfies `M_c ≥ L R_2 M_1 ≥ L`
  (`def:minimal-sequence`, `eq:layer-condition`), which `IsStepSetting` does not record (it has
  `M ≥ M_c` for a free `M_c`): `L ≤ M_c` is a hypothesis; with `R ≥ 27` it gives `RM ≥ 2L`.  The
  numbers of `thm:minimiser`, which `def:step-setting` uses, have `B_3 ≥ 1`: a hypothesis.  The
  Core reduces `a^v_1` so that `2 B_3 a^v_1 ≤ α_ul`: the hypothesis `2 B_3 a^v_1 ≤ α`.  The data
  is regular with a constant `ε₁ ≤ a^v_1`, which follows from `4 B_3 ε₁ ≤ a^v_1`
  (`IsStepSetting.four_mul_le`) and `B_3 ≥ 1`.
* **The general form.**  The proof uses the background only through its plaquettes in `Ω_n`,
  and the case of a step is stated at every gauge field with small plaquettes there
  (`exists_isNearTrivialWith_stepData`).  At the background it uses the numbers only through
  `U_{n+1} ∈ 𝔘(B_3 ε₁)` (`thm:minimiser`(i), for `ε₁ ≤ a^v_1`) and `2 B_3 ε₁ ≤ α`; the form
  `_of_le` has these hypotheses (and `0 ≤ B_3`) in place of `1 ≤ B_3` and `2 B_3 a^v_1 ≤ α`.
* **The number `α`.**  The Core takes `α_ul = min {c₂ L⁻², r_0²/(224 √N L⁴)}`, and uses
  `3 √N L α_ul ≤ r_G` to apply `lem:axial-box`; here `α = min {2 c₂, β}` with the number
  `β = min {r_A/(3 √N L), r_0²/(224 √N L⁴)}` of the gauge.  The radius `r_A` is that of upstream's
  `lem:axial-box` (`CoreLean.AxialBox.axial_box`, through
  `CoreLean.RetainedUnit.unit_axial_gauge`): a radius of `lem:logarithm`(ii) chosen by upstream's
  `CoreLean.Logarithm.logarithm`, not the radius `r` of `G.IsLogRadius r`, and nothing proves
  `r_A ≥ r_G`.  So `β` is not the Core's number, but it depends on `L` and `G` (and `r`) only,
  which is what the statements need.
* **The transport rule.**  The Core uses the mean transports `𝔱 = m` in its section on the step.
  The proof depends on the rule only through `U_{n+1} ∈ 𝔘(B_3 ε₁)`, which holds for the minimiser
  in the axial gauge of every rule (`axialMinimiser_mem_regularFields`); the statements are for
  every rule.
* **The route.**  The gauge is upstream's: `CoreLean.RetainedUnit.unit_axial_gauge` and
  `CoreLean.RetainedUnit.unit_bondHyp_of_plaquettes` (`RetainedUnitLinearisingGauge.lean`) give
  upstream's `BondHyp` on any lattice, here the unit lattice `Site (L * m)` of `Site m` at the fine
  site `scaleSite L y`, for the configuration `RetainedUnit.gExt G V` (`V` where it lies in `G`,
  `1` elsewhere), which `RetainedUnit.bondHyp_of_gExt` transfers to `V`
  (`RetainedUnitLinearisingStep.lean`); `BondHyp.isNearTrivialWith`
  (`Core/UnitAverageBondBridge.lean`) turns it into ours at `r_M = r_G/(16 L)`.  The bound on
  the plaquettes of `V^{(n)}` near `c` is ours:
  `DomainSeq.plaqBoundHS_fieldAverage_blockPair` (`prop:regular-averages`(ii) with
  `lem:layer-bonds`(i), `Core/AveragePlaquettes.lean`).  The proof does not go through upstream's
  step (`CoreLean.RetainedUnit.step_bond_data`, `retained_unit_linearising_step`): those are about
  upstream's average `RetainedGauge.averaged`, the holomorphic `Mpow` without the second branch of
  `eq:average`, which is our `V^{(n)} = M^n(U_{n+1})` only on the domain of the averages
  (`toConfig_averagePow_eq_Mpow_LogM`, `Core/MultiscaleBridge.lean`).  Identifying the two at the
  bonds of `B¹(c)` would need the same bound on the plaquettes as the direct route.
* **What is stated.**  The existence of the gauge transformation `u_c` and of the form `A` with
  values in `𝔤` at every `c ∈ 𝖼(𝒪)`, which is what the objects of `def:unit-average` need
  (`IsRealUnitAverage.of_isNearTrivialWith`), and `u_c(z_c) = V^{(n)}(γ_c)` with upstream's
  straight path `γ_c = LatticePaths.segZ μ c₋ (L / 2)`.  The agreement of `V^{(n)}` with the data
  on the layer `Γ_n` is `config_stepData_stepBackground` with the data of the step.
* **The upstream form.**  Upstream states and proves the case of a step in its own terms as
  `CoreLean.RetainedUnit.retained_unit_linearising_step_of_support`
  (`RetainedUnitLinearisingStep.lean`): a `CoordSetting` on `cO S n`, `bO S n` with `Vref`
  upstream's holomorphic `V^{(n)}`, with `A` in `𝔤^c`.  At the background of our step it gives
  `CoreLean.WilsonLoop.DomainSeq.exists_coordSetting_stepBackground` (`Core/StepDataBridge.lean`),
  for every transport rule.  The two theorems are two forms of the clause of a step of
  `prop:unit-linearising`(iv): `exists_isNearTrivialWith_stepBackground` in our coordinates of the
  unit lattice of `T^{(n+1)}`, with `A ∈ 𝔤`, and `exists_coordSetting_stepBackground` in
  upstream's `CoordSetting` on `T^{(n)}`.

## References

* Core, `prop:unit-linearising`(iv) and its proof (a gauge; the step); alternatively
  `lem:jacobian-factor`(i), (iv); `def:coordinate-setting`, `lem:unit-average-bond`,
  `lem:axial-box`, `def:step-setting`, `thm:minimiser`(i), `prop:regular-averages`(ii),
  `lem:layer-bonds`(i).
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open _root_.CoreLean.GaugeGroup

/-! ### A gauge at a bond -/

section Gauge

variable {G : GaugeGroup N} {r : ℝ}

/-- A configuration with values in `G` on the bonds of the two blocks of a bond `c = (μ, y)` is
upstream's `LocalGaugeField` on its `twoBlocks`, the box `B¹(c)` in offsets from `c₋`. -/
theorem localGaugeField_twoBlocks {L m : ℕ} [NeZero (L * m)] (hm : 4 * (L / 2) + 4 ≤ L * m)
    {V : Config N (L * m)} {c : Fin 4 × Site m}
    (hV : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → V σ w ∈ G.carrier) :
    RetainedInteriorStraddling.LocalGaugeField G
      (RetainedAxialSmallness.twoBlocks (scaleSite L c.2) (L / 2) c.1) V := by
  rw [twoBlocks_scaleSite_eq_blockPair hm]
  rintro ⟨w, σ, _ | _⟩ hw hw'
  · change blockPair L c.1 c.2 (w - unit _ σ) at hw'
    change (V σ (w - unit _ σ))⁻¹ ∈ G.carrier
    exact inv_mem (hV σ _ hw' (by rwa [sub_add_cancel]))
  · exact hV σ w hw hw'

variable (G) in
/-- **`prop:unit-linearising`(iv), a gauge** (Core, the first statement of (iv) and its proof,
from `lem:axial-box` with `y₀ = c₋` and `m = 3L`): for an odd `L` there is a number `β > 0`,
depending on `L` and `G` only, such that for every configuration `V` of a lattice `Site (L m)`
with `2L + 2 ≤ L m`, every bond `c` of `Site m` such that `V` has values in `G` on the bonds of the
two blocks `B¹(c)` of `c` and the plaquettes with corners in `B¹(c)` are at most `α ≤ β`, `V`
satisfies the hypothesis of `lem:unit-average-bond` at `c` (`IsNearTrivialWith`, with the radius
`r_0²/(32 L³)`), with a form `A` with values in `𝔤` on the bonds of `B¹(c)` and
`u_c(z_c) = V(γ_c)`, `γ_c` the straight path from `c₋` to `z_c`.

The chain of upstream's lemmas is that of the proof of `CoreLean.RetainedUnit.step_bond_data`
(`RetainedUnitLinearisingStep.lean`, l. 362–367: `gExt_plaquettes`, `unit_axial_gauge`,
`unit_bondHyp_of_plaquettes`, `bondHyp_of_gExt`, `gExt_hol_segZ`), here on the unit lattice of
any block lattice and for any configuration.

The Core's number is `α_ul = min {c₂ L⁻², r_0²/(224 √N L⁴)}`, with `3 √N L α_ul ≤ r_G`; here the
radius of `lem:axial-box` is the radius `r_A` of upstream's lemma, which is not known to be at
least `r_G` (see the module docstring).  The Core's `V` is a gauge field on the bonds of `B¹(c)`;
here it is a configuration of the whole lattice with values in `G` there, its values elsewhere
being irrelevant.  The lemma holds for every `r > 0` in the role of `r_G`; `G` need only be
compact (`[CompactSpace G.carrier]`). -/
theorem exists_isNearTrivialWith_of_plaqBoundHS [NeZero N] [CompactSpace G.carrier] (hr : 0 < r)
    {L : ℕ} (hL : Odd L) :
    ∃ β > (0 : ℝ), ∀ {m : ℕ} [NeZero (L * m)], 2 * L + 2 ≤ L * m →
      ∀ (V : Config N (L * m)) (c : Fin 4 × Site m),
        (∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → V σ w ∈ G.carrier) →
        ∀ {α : ℝ}, 0 ≤ α → α ≤ β → BlockHolonomies.PlaqBoundHS V {z | blockPair L c.1 c.2 z} α →
        ∃ (u : Site (L * m) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A : Form1 N (L * m)),
          IsNearTrivialWith L G V c (unitNearRadius r L) u A ∧
            Form1.ValuedIn (blockPair L c.1 c.2) G.lie A ∧
            u (unitCentralBond L c).2 =
              V.hol (LatticePaths.segZ c.1 (scaleSite L c.2) ((L / 2 : ℕ) : ℤ)) := by
  obtain ⟨rA, hrA, hax⟩ := RetainedUnit.unit_axial_gauge G G.isClosed_mats
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL.pos
  refine ⟨min (rA / (3 * Real.sqrt N * L)) (unitRadius r L ^ 2 / (224 * Real.sqrt N * L ^ 4)),
    lt_min (by positivity) (div_pos (pow_pos (unitRadius_pos hr hL.pos) 2) (by positivity)),
    fun {m} _ hm V c hV α hα hαβ hP ↦ ?_⟩
  have hαA : Real.sqrt N * (3 * RetainedUnit.Lr (L / 2)) * α ≤ rA := by
    rw [Lr_div_two hL]
    have := (le_div_iff₀ (by positivity)).1 (hαβ.trans (min_le_left _ _))
    linarith
  have hαr : 224 * Real.sqrt N * RetainedUnit.Lr (L / 2) ^ 4 * α ≤
      RetainedUnit.r0 (L / 2) (avgHoloRadius r L) ^ 2 := by
    rw [Lr_div_two hL, r0_avgHoloRadius hL]
    have := (le_div_iff₀ (by positivity)).1 (hαβ.trans (min_le_right _ _))
    linarith
  have h4 : 4 * (L / 2) + 4 ≤ L * m := by
    have := Nat.four_mul_div_two_add_two_of_odd hL
    omega
  -- the axial gauge of the configuration `gExt V`, which is `V` on the bonds of `B¹(c)` and has
  -- values in `G` everywhere
  have hloc := localGaugeField_twoBlocks h4 hV
  obtain ⟨A, hA, hu, hu0, hzc⟩ := hax (RetainedUnit.gExt G V) (RetainedUnit.gExt_isG G V)
    (scaleSite L c.2) c.1 α h4 hα (RetainedUnit.gExt_plaquettes hloc
      (hP.mono (twoBlocks_scaleSite_eq_blockPair h4 c.1 c.2).subset le_rfl)) hαA
  refine ⟨_, A, (RetainedUnit.bondHyp_of_gExt hloc (RetainedUnit.unit_bondHyp_of_plaquettes
    (by omega) hα hαr hA hu hu0)).isNearTrivialWith hL, fun σ w hw hw' ↦ (hA σ w ⟨hw, hw'⟩).1, ?_⟩
  rw [unitCentralBond_eq_bZero, hzc, RetainedUnit.gExt_hol_segZ hloc]

end Gauge

/-! ### The average at one bond -/

section FieldAverage

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The average of a gauge field with small plaquettes near a bond** (Core,
`prop:unit-linearising`(iv) and its proof, read at one bond): there is a number `β > 0`, depending
on `L` and `G` (and `r`) only, such that for every scales with the scale factor `L`, every order
`n < k`, every bond `c` of `T^{(n+1)}` and every fine gauge field `U` whose plaquettes with
corners in the blocks `B^{n+1}(c₋) ∪ B^{n+1}(c₊)` of order `n + 1` of `c` (`Scales.bondCells`) are
at most `α (a₀/a_n)²`, `0 ≤ α ≤ β`, the average `M^n(U)`, read on the unit lattice of `T^{(n+1)}`,
satisfies the hypothesis of `lem:unit-average-bond` at `c` (`IsNearTrivialWith`, with the radius
`r_0²/(32 L³)`) with a form `A` with values in `𝔤` on the bonds of the two blocks of `c`, and
`u_c(z_c) = M^n(U)(γ_c)`.

The plaquettes of `M^n(U)` with corners in the two blocks of `c` are at most `2α`
(`prop:regular-averages`(ii), `Scales.plaqBoundHS_fieldAverage_blockPair_of_cells`, for
`α ≤ c₂`), and the gauge at a bond (`exists_isNearTrivialWith_of_plaqBoundHS`) gives `u_c` and
`A`.  The form at the bonds of a step is `DomainSeq.exists_isNearTrivialWith_stepData`. -/
theorem exists_isNearTrivialWith_fieldAverage (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ β > (0 : ℝ), ∀ {S : Scales}, S.L = L → ∀ {n : ℕ} (hn : n + 1 ≤ S.k)
      (c : Fin 4 × Site (S.cellNum (n + 1))) (U : GField G S.size) {α : ℝ}, 0 ≤ α → α ≤ β →
      (∀ x ν ρ, plaqCorners x ν ρ ⊆ S.bondCells hn c →
        (plaqDev U (x, ν, ρ) : ℝ) ≤ α * (S.spacing 0 / S.spacing n) ^ 2) →
        ∃ (u : Site (S.L * S.cellNum (n + 1)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
          (A : Form1 N (S.L * S.cellNum (n + 1))),
          IsNearTrivialWith S.L G ((fieldAverage S hr n (by omega) U).cast
              (S.L_mul_cellNum_succ (by omega)).symm).toConfig c (unitNearRadius r S.L) u A ∧
            Form1.ValuedIn (blockPair S.L c.1 c.2) G.lie A ∧
            u (unitCentralBond S.L c).2 =
              ((fieldAverage S hr n (by omega) U).cast
                (S.L_mul_cellNum_succ (by omega)).symm).toConfig.hol
                (LatticePaths.segZ c.1 (scaleSite S.L c.2) ((S.L / 2 : ℕ) : ℤ)) := by
  by_cases hL : Odd L
  swap
  · exact ⟨1, one_pos, fun {S} hS ↦ absurd (hS ▸ S.odd_L) hL⟩
  obtain ⟨β, hβ, hgauge⟩ := exists_isNearTrivialWith_of_plaqBoundHS G hr.pos hL
  refine ⟨min (regAvgSmallConst G r L) (β / 2),
    lt_min (regAvgSmallConst_pos G hr.pos hL.pos) (half_pos hβ),
    fun {S} hS n hn c U α hα hαβ hU ↦ ?_⟩
  subst hS
  exact hgauge (S.two_mul_L_add_two_le hn) _ c (fun σ w _ _ ↦ GField.isGField_toConfig _ σ w)
    (by positivity) (by linarith [hαβ.trans (min_le_right _ _)])
    (S.plaqBoundHS_fieldAverage_blockPair_of_cells hr hn hα (hαβ.trans (min_le_left _ _)) hU)

end FieldAverage

/-! ### The case of a step -/

namespace DomainSeq

section Averages

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) {hr : G.IsLogRadius r}
  {W : Finset (Site S.size)} {V : Data G S} {U : SupportField G W} {n : ℕ} (hn : n + 1 ≤ S.k)

/-- **A field with the data `V` has the averages `V_{n+1}` on `𝖼(Ω_{n+1})`** (Core, the proof of
`thm:fluctuation-coordinates`, the case of a step: "`c` is a bond of the layer `Γ_{n+1}` and
`U_{n+1}` has the data `W` there"), for a sequence with `Ω_{n+2} = ∅`, at a bond meeting `Ω_{n+1}`
whose blocks lie in `W`. -/
theorem fieldAverage_succ_apply_of_mem_fieldsWithData (hU : U ∈ fieldsWithData hr D W V)
    (hΩ : D.Ω (n + 2) = ∅) {c : Fin 4 × Site (S.cellNum (n + 1))}
    (hc : c ∈ S.bondsMeeting (n + 1) hn (D.Ω (n + 1))) (hcW : S.bondCells hn c ⊆ W) :
    fieldAverage S hr (n + 1) hn (U.extend V.background) c.1 c.2 = V (n + 1) c.1 c.2 := by
  refine hU (n + 1) hn c ?_ (hcW (S.centre_mem_bondCells_left hn c))
    (hcW (S.centre_mem_bondCells_right hn c))
  rwa [D.layerBonds_eq_sdiff, show D.Ω (n + 1 + 1) = ∅ from hΩ, Scales.bondsMeeting_empty,
    Finset.sdiff_empty]

omit [CompactSpace G.carrier] in
/-- **The bonds of the fixed field of a step are bonds of the layer `Γ_n`** (Core, the proof of
`thm:fluctuation-coordinates`, the case of a step), for a sequence with `2L ≤ RM`: a bond of `𝖿'`
has both ends in the blocks of a bond `c` of `𝖼(Ω_{n+1})`, which lie in `Ω_n`
(`bondCells_subset_Ω_pred_of_mem_bondsMeeting`), and no end in `Ω_{n+1}`. -/
theorem mem_layerBonds_of_mem_fixedBonds (hRM : 2 * S.L ≤ R * S.L ^ e)
    {b : Fin 4 × Site (S.L * S.cellNum (n + 1))}
    (hb : b ∈ (D.stepCoordinateSets n hn).fixedBonds) :
    (b.1, b.2.cast (S.L_mul_cellNum_succ (by omega))) ∈ D.layerBonds n (by omega) := by
  obtain ⟨hbf, c, hc, hb₁, -⟩ := hb
  have h₁ := S.centre_natCast_val_mem_bondCells hn hb₁
  rw [← Site.cast_eq_natCast_val (S.L_mul_cellNum_succ (by omega))] at h₁
  rw [D.layerBonds_eq_sdiff, Finset.mem_sdiff]
  exact ⟨Scales.mem_bondsMeeting.2
      (Or.inl (D.bondCells_subset_Ω_pred_of_mem_bondsMeeting hRM hn hc h₁)),
    fun h ↦ hbf (Finset.mem_union_left _ (Finset.mem_map_equiv.2 h))⟩

/-- **`M^n` of a field with the data `V` is `V_n` on the bonds of the fixed field** (Core, the
proof of `thm:fluctuation-coordinates`, the case of a step: the data on the bonds of `Γ_n` are the
fixed field), for a sequence with `2L ≤ RM` and a set `W` which contains the blocks of the bonds of
`𝖼(Ω_{n+1})`: a bond of `𝖿'` is a bond of the layer `Γ_n` (`mem_layerBonds_of_mem_fixedBonds`) with
both ends in the blocks of a bond of `𝖼(Ω_{n+1})`, and so in `W`, where `M^n(U)` is the datum. -/
theorem fieldAverage_cast_apply_of_mem_fixedBonds (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hU : U ∈ fieldsWithData hr D W V)
    (hW : ∀ c ∈ S.bondsMeeting (n + 1) hn (D.Ω (n + 1)), S.bondCells hn c ⊆ W)
    {b : Fin 4 × Site (S.L * S.cellNum (n + 1))}
    (hb : b ∈ (D.stepCoordinateSets n hn).fixedBonds) :
    (fieldAverage S hr n (by omega) (U.extend V.background)).cast
        (S.L_mul_cellNum_succ (by omega)).symm b.1 b.2 =
      (V n).cast (S.L_mul_cellNum_succ (by omega)).symm b.1 b.2 := by
  have hbΓ := D.mem_layerBonds_of_mem_fixedBonds hn hRM hb
  obtain ⟨-, c, hc, hb₁, hb₂⟩ := hb
  rw [GField.cast_apply_eq, GField.cast_apply_eq]
  have h₁ := S.centre_natCast_val_mem_bondCells hn hb₁
  have h₂ := S.centre_natCast_val_mem_bondCells hn hb₂
  rw [← Site.cast_eq_natCast_val (S.L_mul_cellNum_succ (by omega))] at h₁ h₂
  rw [Site.cast_add, Site.cast_unit] at h₂
  exact hU n (by omega) (b.1, b.2.cast _) hbΓ (hW c hc h₁) (hW c hc h₂)

end Averages

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The average of a gauge field with small plaquettes at the bonds of a step** (Core,
`prop:unit-linearising`(iv) and its proof, the case of a step, at a gauge field `U` in the place
of the background): there is a number `β > 0`, depending on `L` and `G` (and `r`) only, such that
for every sequence of domains with the scale factor `L` and `2L ≤ RM`, every order `n < k` and
every gauge field `U` whose plaquettes with corners in `Ω_n` are at most `α (a₀/a_n)²`,
`0 ≤ α ≤ β`, at every bond `c` of `𝖼(𝒪)` the average `M^n(U)` of the data of the step at `U`
satisfies the hypothesis of `lem:unit-average-bond` (`IsNearTrivialWith`, with the radius
`r_0²/(32 L³)`) with a form `A` with values in `𝔤` on the bonds of the two blocks of `c`, and
`u_c(z_c) = M^n(U)(γ_c)`.

The blocks of order `n + 1` of `c` lie in `Ω_n` (`bondCells_subset_Ω_pred_of_mem_bondsMeeting`),
and the form at one bond (`exists_isNearTrivialWith_fieldAverage`) applies.  The case of the
background is `exists_isNearTrivialWith_stepBackground_of_le`. -/
theorem exists_isNearTrivialWith_stepData (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ β > (0 : ℝ), ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
      (D : DomainSeq S e he R), 2 * S.L ≤ R * S.L ^ e → ∀ {n : ℕ} (hn : n + 1 ≤ S.k)
      (U : GField G S.size) {α : ℝ}, 0 ≤ α → α ≤ β →
      D.HasSmallPlaquettes n U α →
      ∀ (J : Form1 N S.size), ∀ c ∈ (D.stepCoordinateSets n hn).coarse,
        ∃ (u : Site (S.L * S.cellNum (n + 1)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
          (A : Form1 N (S.L * S.cellNum (n + 1))),
          IsNearTrivialWith S.L G (D.stepData r n hn U.toConfig J).config c
              (unitNearRadius r S.L) u A ∧
            Form1.ValuedIn (blockPair S.L c.1 c.2) G.lie A ∧
            u (unitCentralBond S.L c).2 =
              (D.stepData r n hn U.toConfig J).config.hol
                (LatticePaths.segZ c.1 (scaleSite S.L c.2) ((S.L / 2 : ℕ) : ℤ)) := by
  obtain ⟨β, hβ, hnear⟩ := exists_isNearTrivialWith_fieldAverage (G := G) (N := N) hr L
  refine ⟨β, hβ, fun {S} hS e he R _ D hRM n hn U α hα hαβ hU J c hc ↦ ?_⟩
  have hXΩ : S.bondCells hn c ⊆ D.Ω n := D.bondCells_subset_Ω_pred_of_mem_bondsMeeting hRM hn hc
  rw [D.config_stepData_toConfig hr n hn U J]
  exact hnear hS hn c U hα hαβ fun _ _ _ hx ↦ hU.plaqDev_le (hx.trans hXΩ)

/-- **The background of a step is a real setting of the coordinates, the general form** (Core,
`prop:unit-linearising`(iv) and its proof, the case of a step): there is a
number `α > 0`, depending on `L` and `G` only, such that in the setting of a step with `L ≤ M_c`,
`0 ≤ B_3`, data regular with a constant `ε₁ ≤ a^v_1` and `2 B_3 ε₁ ≤ α`, for every transport rule,
at every bond `c` of `𝖼(𝒪)` the average `V^{(n)}` of the background satisfies the hypothesis of
`lem:unit-average-bond` (`IsNearTrivialWith`, with the radius `r_0²/(32 L³)`) with a form `A` with
values in `𝔤` on the bonds of the two blocks of `c` and `u_c(z_c) = V^{(n)}(γ_c)`.

The proof is the Core's: `U_{n+1} ∈ 𝔘(B_3 ε₁)` (`thm:minimiser`(i),
`axialMinimiser_mem_regularFields`), and `exists_isNearTrivialWith_stepData` at the background.
The Core's form, with `1 ≤ B_3` and `2 B_3 a^v_1 ≤ α`, is
`exists_isNearTrivialWith_stepBackground`. -/
theorem exists_isNearTrivialWith_stepBackground_of_le
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∀ᶠ p : StepPoint G in StepPoint.smallRegularSteps hr hG L,
      ∀ c ∈ (p.D.stepCoordinateSets p.n p.succ_le_k).coarse,
        ∃ (u : Site (p.S.L * p.S.cellNum (p.n + 1)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
          (A : Form1 N (p.S.L * p.S.cellNum (p.n + 1))),
          IsNearTrivialWith p.S.L G (p.backgroundData hr hG).config c (unitNearRadius r p.S.L) u
              A ∧
            Form1.ValuedIn (blockPair p.S.L c.1 c.2) G.lie A ∧
            u (unitCentralBond p.S.L c).2 =
              (p.backgroundData hr hG).config.hol
                (LatticePaths.segZ c.1 (scaleSite p.S.L c.2) ((p.S.L / 2 : ℕ) : ℤ)) := by
  rw [StepPoint.eventually_smallRegularSteps_iff]
  obtain ⟨β, hβ, hstep⟩ := exists_isNearTrivialWith_stepData (G := G) (N := N) hr L
  refine ⟨2 * β, by positivity, fun p hS Mc hset hLMc hB₃ hε₁ hα ↦ ?_⟩
  exact hstep hS p.D (hset.two_mul_L_le hLMc) p.succ_le_k _ (mul_nonneg hB₃ hset.nonneg)
    (by linarith) (hset.hasSmallPlaquettes_stepBackgroundField hLMc hB₃ hε₁ p.𝔱 p.n_le_k) _

/-- **The background of a step is a real setting of the coordinates** (Core,
`prop:unit-linearising`(iv) and its proof, the case of a step; alternatively
`lem:jacobian-factor`(i), (iv)): there is a number `α > 0`, depending on `L`
and `G` only, such that in the setting of a step with `L ≤ M_c`, `1 ≤ B_3` and
`2 B_3 a^v_1 ≤ α`, for every transport rule, at every bond `c` of `𝖼(𝒪)` the average `V^{(n)}` of
the background satisfies the hypothesis of `lem:unit-average-bond` (`IsNearTrivialWith`, with the
radius `r_0²/(32 L³)`) with a form `A` with values in `𝔤` on the bonds of the two blocks of `c`,
and `u_c(z_c) = V^{(n)}(γ_c)`, `γ_c` the straight path from `c₋` to `z_c`
(`LatticePaths.segZ`).

This is the case `ε₁ ≤ a^v_1` of the general form `exists_isNearTrivialWith_stepBackground_of_le`;
it follows from `4 B_3 ε₁ ≤ a^v_1` (`IsStepSetting.four_mul_le`) and `1 ≤ B_3`.  The agreement of
`V^{(n)}` with the data on the bonds of the layer `Γ_n`, the fixed field on `𝖿'`, is
`config_stepData_stepBackground` with the data of the step.

The same clause in upstream's `CoordSetting`, with upstream's holomorphic averages, is
`exists_coordSetting_stepBackground` (`Core/StepDataBridge.lean`), from upstream's
`CoreLean.RetainedUnit.retained_unit_linearising_step_of_support` (see the module
docstring). -/
theorem exists_isNearTrivialWith_stepBackground
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∀ᶠ p : StepPoint G in StepPoint.smallSteps hr hG L,
      ∀ c ∈ (p.D.stepCoordinateSets p.n p.succ_le_k).coarse,
        ∃ (u : Site (p.S.L * p.S.cellNum (p.n + 1)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
          (A : Form1 N (p.S.L * p.S.cellNum (p.n + 1))),
          IsNearTrivialWith p.S.L G (p.backgroundData hr hG).config c (unitNearRadius r p.S.L) u
              A ∧
            Form1.ValuedIn (blockPair p.S.L c.1 c.2) G.lie A ∧
            u (unitCentralBond p.S.L c).2 =
              (p.backgroundData hr hG).config.hol
                (LatticePaths.segZ c.1 (scaleSite p.S.L c.2) ((p.S.L / 2 : ℕ) : ℤ)) :=
  (exists_isNearTrivialWith_stepBackground_of_le hr hG L).filter_mono
    StepPoint.smallSteps_le_smallRegularSteps

variable (G) in
/-- **`prop:unit-linearising`(iv) on a support** (Core, the proof of `thm:fluctuation-coordinates`,
the case of a step): there is a number `β > 0`, depending on `L`, `G` and `r` only, such that, if
`r` is a log radius of `G`, for every sequence of domains with the scale factor `L` and
`2L ≤ RM`, every order `n < k`,
every set `W` which contains the blocks of the bonds of `𝖼(Ω_{n+1})`, and every field `U` on `W`
in `𝔘_W(α)`, `0 ≤ α ≤ β`, with the data `V`, the field `M^n(U)` (`U` continued by `V₀`) forms with
the datum `V_n` as the fixed field a setting of the coordinates of `𝖻(Ω_{n+1})`, `𝖼(Ω_{n+1})`.

The plaquettes of `U` in the blocks of order `n + 1` of a bond of `𝖼(Ω_{n+1})`, which lie in
`W ∩ Ω_n`, are at most `α (a₀/a_n)²` (`def:regular-fields`(i)), and the form at one bond
(`exists_isNearTrivialWith_fieldAverage`) gives the hypothesis of `lem:unit-average-bond`; `M^n(U)`
is `V_n` on `𝖿'` (`fieldAverage_cast_apply_of_mem_fixedBonds`).  The proof of `G.IsLogRadius r`
is quantified after `β`, so that the statement transports along an equality of radii. -/
theorem exists_isCoordinateSetting_fieldAverage (r : ℝ) (L : ℕ) :
    ∃ β > (0 : ℝ), ∀ (hr : G.IsLogRadius r) {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT}
      {R : ℕ}
      (D : DomainSeq S e he R), 2 * S.L ≤ R * S.L ^ e → ∀ {n : ℕ} (hn : n + 1 ≤ S.k)
      {W : Finset (Site S.size)},
      (∀ c ∈ S.bondsMeeting (n + 1) hn (D.Ω (n + 1)), S.bondCells hn c ⊆ W) →
      ∀ (hG : G.LieInput) {V : Data G S} {U : SupportField G W} {α : ℝ}, 0 ≤ α → α ≤ β →
      U ∈ regularFields D W hG α → U ∈ fieldsWithData hr D W V →
      IsCoordinateSetting G r (D.stepCoordinateSets n hn)
        ((V n).cast (S.L_mul_cellNum_succ (by omega)).symm).toConfig
        ((fieldAverage S hr n (by omega) (U.extend V.background)).cast
          (S.L_mul_cellNum_succ (by omega)).symm).toConfig := by
  by_cases hr : G.IsLogRadius r
  swap
  · exact ⟨1, one_pos, fun hr' ↦ absurd hr' hr⟩
  obtain ⟨β, hβ, hnear⟩ := exists_isNearTrivialWith_fieldAverage (G := G) (N := N) hr L
  refine ⟨β, hβ, fun _ {S} hS e he R D hRM n hn W hW hG V U α hα hαβ hUr hU ↦ ?_⟩
  refine ⟨fun b _ ↦ GField.isGField_toConfig _ b.1 b.2,
    fun b hb ↦ congrArg Subtype.val (D.fieldAverage_cast_apply_of_mem_fixedBonds hn hRM hU hW hb),
    fun c hc ↦ ?_⟩
  have hXΩ : S.bondCells hn c ⊆ D.Ω n := D.bondCells_subset_Ω_pred_of_mem_bondsMeeting hRM hn hc
  obtain ⟨u, A, h, -⟩ := hnear hS hn c (U.extend V.background) hα hαβ fun _ _ _ hx ↦
    plaqDev_extend_le_of_mem_regularFields D hG hα hUr _ (by omega)
      (Finset.subset_inter (hx.trans (hW c hc)) (hx.trans hXΩ))
  exact ⟨u, A, h⟩

end DomainSeq

end WilsonLoop

end CoreLean
