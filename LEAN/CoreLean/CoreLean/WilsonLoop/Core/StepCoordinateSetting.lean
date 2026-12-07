import CoreLean.RetainedUnitLinearisingStep
import CoreLean.WilsonLoop.Core.AxialMinimiser
import CoreLean.WilsonLoop.Core.AveragePlaquettes
import CoreLean.WilsonLoop.Core.UnitAverageBondBridge
import CoreLean.WilsonLoop.Core.StepPoint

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
* `CoreLean.WilsonLoop.DomainSeq.exists_isNearTrivialWith_stepData`: the case of a step at any
  gauge field `U` with small plaquettes in `Ω_n` in the place of the background, for the average
  `M^n(U)`.
* `CoreLean.WilsonLoop.DomainSeq.exists_isNearTrivialWith_stepBackground_of_le`: the case of a
  step under the condition `2 B_3 ε₁ ≤ α` on the constant `ε₁ ≤ a^v_1` of the regularity of the
  data, with `u_c(z_c) = V^{(n)}(γ_c)`.
* `CoreLean.WilsonLoop.DomainSeq.exists_isNearTrivialWith_stepBackground`: the case of a step in
  the Core's form, under `1 ≤ B_3` and `2 B_3 a^v_1 ≤ α`, with `u_c(z_c) = V^{(n)}(γ_c)`.

## Implementation notes

* **The hypotheses are the Core's.**  The Core's `G` is compact and connected (the opening of the
  Core, before `def:group`); `IsConnected` is a hypothesis, the closedness of `G` following from
  its compactness (`GaugeGroup.isClosed_mats`).  The Core's `M_c` satisfies `M_c ≥ L R_2 M_1 ≥ L`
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
  `CoreLean.RetainedUnit.retained_unit_linearising_step_of_regularField`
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
closed. -/
theorem exists_isNearTrivialWith_of_plaqBoundHS [NeZero N] (hGc : IsClosed G.mats) (hr : 0 < r)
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
  obtain ⟨rA, hrA, hax⟩ := RetainedUnit.unit_axial_gauge G hGc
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

/-! ### The case of a step -/

namespace DomainSeq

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

The proof is the Core's: the plaquettes of `M^n(U)` with corners in the two blocks of `c` are at
most `2α` (`prop:regular-averages`(ii), `plaqBoundHS_fieldAverage_blockPair`, for `α ≤ c₂`), and
the gauge at a bond (`exists_isNearTrivialWith_of_plaqBoundHS`) gives `u_c` and `A`.  The case of
the background is `exists_isNearTrivialWith_stepBackground_of_le`. -/
theorem exists_isNearTrivialWith_stepData (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ β > (0 : ℝ), ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
      (D : DomainSeq S e he R), 2 * S.L ≤ R * S.L ^ e → ∀ {n : ℕ} (hn : n + 1 ≤ S.k)
      (U : GField G S.size) {α : ℝ}, 0 ≤ α → α ≤ β →
      (∀ x ν ρ, plaqCorners x ν ρ ⊆ D.Ω n →
        (plaqDev U (x, ν, ρ) : ℝ) ≤ α * (S.spacing 0 / S.spacing n) ^ 2) →
      ∀ (J : Form1 N S.size), ∀ c ∈ (D.stepCoordinateSets n hn).coarse,
        ∃ (u : Site (S.L * S.cellNum (n + 1)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
          (A : Form1 N (S.L * S.cellNum (n + 1))),
          IsNearTrivialWith S.L G (D.stepData r n hn U.toConfig J).config c
              (unitNearRadius r S.L) u A ∧
            Form1.ValuedIn (blockPair S.L c.1 c.2) G.lie A ∧
            u (unitCentralBond S.L c).2 =
              (D.stepData r n hn U.toConfig J).config.hol
                (LatticePaths.segZ c.1 (scaleSite S.L c.2) ((S.L / 2 : ℕ) : ℤ)) := by
  by_cases hL : Odd L
  swap
  · exact ⟨1, one_pos, fun {S} hS ↦ absurd (hS ▸ S.odd_L) hL⟩
  obtain ⟨β, hβ, hgauge⟩ := exists_isNearTrivialWith_of_plaqBoundHS G.isClosed_mats hr.pos hL
  refine ⟨min (regAvgSmallConst G r L) (β / 2),
    lt_min (regAvgSmallConst_pos G hr.pos hL.pos) (half_pos hβ),
    fun {S} hS e he R _ D hRM n hn U α hα hαβ hU J c hc ↦ ?_⟩
  subst hS
  -- the plaquettes of `M^n(U)` in the two blocks of `c` are at most `2α`
  have hP := D.plaqBoundHS_fieldAverage_blockPair hr hRM hn hα (hαβ.trans (min_le_left _ _)) hU hc
  -- the gauge at the bond `c`
  rw [D.config_stepData_toConfig hr n hn U J]
  exact hgauge (S.two_mul_L_add_two_le hn) _ c (fun σ w _ _ ↦ GField.isGField_toConfig _ σ w)
    (by positivity) (by linarith [hαβ.trans (min_le_right _ _)]) hP

/-- **The background of a step is a real setting of the coordinates, the general form** (Core,
`prop:unit-linearising`(iv) and its proof, the case of a step): for a connected `G` there is a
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
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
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
    (by linarith) (fun x ν ρ hx ↦ hset.plaqDev_stepBackgroundField_le hconn hLMc hB₃ hε₁ p.𝔱
      p.n_le_k hx) _

/-- **The background of a step is a real setting of the coordinates** (Core,
`prop:unit-linearising`(iv) and its proof, the case of a step; alternatively
`lem:jacobian-factor`(i), (iv)): for a connected `G` there is a number `α > 0`, depending on `L`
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
`CoreLean.RetainedUnit.retained_unit_linearising_step_of_regularField` (see the module
docstring). -/
theorem exists_isNearTrivialWith_stepBackground
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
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
  (exists_isNearTrivialWith_stepBackground_of_le hconn hr hG L).filter_mono
    StepPoint.smallSteps_le_smallRegularSteps

end DomainSeq

end WilsonLoop

end CoreLean
