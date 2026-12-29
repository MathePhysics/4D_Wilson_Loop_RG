module

public import CoreLean.WilsonLoop.Core.DeviationSize
public import CoreLean.WilsonLoop.Core.StepOldBackgroundAction
public import CoreLean.WilsonLoop.Core.StepRemainderLocal
public import CoreLean.WilsonLoop.Core.UnitLattice

/-!
# The action and the gauge fixing — the proof of `lem:deviation-test-action`, `eq:deviation-lower`

In the setting of `lem:deviation-test-action` (`HistoryTests.DeviationTestSetting`,
`Core/DeviationTestSetting.lean`) the field `V_n` is written near `𝒪` in the coordinates `B̃` of the
step of the sequence `𝒮` of the cube, `B̃(b) = (1/i) log(V_n(b) V^{(n)}(b)⁻¹)` on `𝖻^*(𝒪)`
(`eq:deviation-coordinates`), and the Core bounds the action of `U` together with the gauge fixing
from below by the form of the unit lattice:
`A(U) - A(Ũ) + 𝐆(𝖯_𝒪, V_n) = ½ ⟨C B̃, Δ^{(n)} C B̃⟩ - Σ_Y ½ ⟨B̃, 𝒬(Y; B̃) B̃⟩`
(`eq:deviation-expansion`), the first term at least `½ γ₀ β̃²` by `thm:unit-lattice`(i), the second
at most `C_V ‖B̃‖_∞ β̃² ≤ ¼ γ₀ β̃²` by `lem:remainder-local`, so that
`A(U) - A(Ũ) + 𝐆(𝖯_𝒪, V_n) ≥ ¼ γ₀ β̃²` (`eq:deviation-lower`).

## Main definitions

* `CoreLean.WilsonLoop.Scales.starBondLog`: the coordinates `B̃(b) = (1/i) log(V(b) W(b)⁻¹)` of a
  field `V` about a field `W` on the bonds `𝖻^*(𝒪)` of a step (`Scales.unitBondLog`,
  `Core/StepMovedFieldLog.lean`), as a function with values in `𝔤` on the bonds of the unit
  lattice.
* `HistoryTests.deviationUnitForm`: `⟨C B̃, Δ^{(n)} C B̃⟩` at the pair `(Ũ, J(Ũ))` of the step of
  `𝒮`, for the coordinates of `V_n` about `V^{(n)}`.
* `HistoryTests.deviationRemainder`: `½ ⟨C B̃, Δ^{(n)} C B̃⟩ - (A(U) - A(Ũ) + 𝐆(𝖯_𝒪, V_n))`, the
  sum of the local terms of `eq:deviation-expansion`.
* `HistoryTests.deviationFluct`: the coordinates `B̃` as a fluctuation field of the step of `𝒮`
  (`DomainSeq.StepFluct`).

## Main statements

* `CoreLean.WilsonLoop.bondLog_mem_lie`: within the radius `r_G`, `B̃(b) ∈ 𝔤` (`lem:logarithm`(ii)).
* `CoreLean.WilsonLoop.Scales.fluctPairing_starBondLog_self`: `Σ_b tr B̃(b)²` is the pairing of the
  coordinates with themselves.
* `HistoryTests.exists_mul_deviationSq_le_deviationUnitForm`: `⟨C B̃, Δ^{(n)} C B̃⟩ ≥ γ₀ β̃²`, from
  `thm:unit-lattice`(i) (`DomainSeq.exists_unitLattice_positivity`) at the step of `𝒮` with the
  regularity constant `b_⋆`.
* `HistoryTests.deviationUnitForm_eq_stepGaussForm`,
  `HistoryTests.exists_action_stepOldBackground_eq`,
  `HistoryTests.exists_gaugeFixingFunction_eq_stepGaugeFixing`: the three terms of
  `eq:deviation-expansion` are those of the remainder `DomainSeq.stepActionRemainder` of the step
  of `𝒮` at `g = 1` and `A = B̃`; the last two through
  `HistoryTests.exists_stepMovedField_deviationFluct_eq`, `e^{iB'}V^{(n)} = V_n` on `𝖻(𝒪)`
  (`thm:fluctuation-coordinates`(ii)), and `DomainSeq.IsStepSetting.action_stepOldBackground_eq`
  (`Core/StepOldBackgroundAction.lean`).
* `HistoryTests.DeviationTestSetting.isCritical_truncate_averages`,
  `HistoryTests.DeviationTestSetting.isRegularData_truncate_averages`,
  `HistoryTests.DeviationTestSetting.isMinimal_truncate_averages`: `U` is critical and minimal for
  the old sequence `Σ_1 ⊃ ⋯ ⊃ Σ_n` of `𝒮` and its own averages, which are regular for it
  (`prop:comparison`(i), `thm:minimiser`).
* `HistoryTests.exists_abs_deviationRemainder_le`: `|Σ_Y ½ ⟨B̃, 𝒬(Y; B̃) B̃⟩| ≤ C_V b_⋆ β̃²`
  (`eq:deviation-expansion` with `lem:remainder-local`,
  `DomainSeq.exists_abs_stepActionRemainder_one_le`).
* `HistoryTests.exists_mul_deviationSq_le`: `eq:deviation-lower`.

## Implementation notes

* **The block size.**  `thm:unit-lattice` and `lem:remainder-local` hold for the block sizes
  `M ≥ M_*` of `def:block-size`, which the Core fixes once ("from here on"); `M_*` is not
  formalised, and the statements here quantify a bound `M_c`, depending on `L` and `G` only, with
  `M_c ≤ M`, as `DomainSeq.exists_unitLattice_positivity` does.
* **The standing assumptions.**  The group is connected (`[ConnectedSpace G.carrier]`), which
  `thm:unit-lattice`(i) uses, and `L ≥ 28` (`sec:small-field`), under which `lem:remainder-local`
  is proved (upstream's `WalkFamilies.remainder_local` asks both).
* **The coordinates** are the inverse `LieSpace.logChartAt` of the exponential chart centred at
  `V^{(n)}` (`unitBondLog`), the coordinate map of `fluctCoord`; under the closeness
  `‖V_n(b) V^{(n)}(b)⁻¹ - id‖ ≤ b_⋆/2 ≤ r_G` they are the logarithms `bondLog`
  (`val_unitBondLog_unitBond`).

## References

* Core, the proof of `lem:deviation-test-action` ("The action and the gauge fixing"),
  `eq:deviation-coordinates`, `eq:deviation-expansion`, `eq:deviation-lower`, `eq:deviation-a-star`,
  `thm:unit-lattice`(i), `lem:remainder-local`, `eq:fluctuation-weight`, `def:block-size`.
-/

@[expose] public section

open Finset

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

open GaugeGroup

/-! ### The coordinates of a field about another -/

section BondLog

variable {G : GaugeGroup N} {r : ℝ} {m : ℕ} {V W : GField G m} {b : Fin 4 × Site m}

/-- **`B̃(b) ∈ 𝔤` within the radius `r_G`** (Core, `lem:logarithm`(ii)): if
`‖V(b) W(b)⁻¹ - id‖ ≤ r_G`, the coordinate `B̃(b) = (1/i) log(V(b) W(b)⁻¹)` lies in `𝔤`. -/
theorem bondLog_mem_lie (hr : G.IsLogRadius r) (h : bondDeviation V W b ≤ ENNReal.ofReal r) :
    bondLog V W b ∈ G.lie := by
  rw [bondDeviation_le_ofReal_iff hr.pos.le] at h
  have := hr.smul_logM_mem_lie (Subtype.prop (V b.1 b.2 * (W b.1 b.2)⁻¹)) h
  rwa [one_div, Complex.inv_I] at this

end BondLog

namespace Scales

variable {G : GaugeGroup N} {r : ℝ} (S : Scales) (hG : G.LieInput) (n : ℕ) (hn : n + 1 ≤ S.k)

/-- **The coordinates `B̃` of a field `V` about a field `W` on the bonds `𝖻^*(𝒪)` of a step**
(Core, `eq:deviation-coordinates`, `thm:fluctuation-coordinates`), as a function with values in
`𝔤` on the bonds of the unit lattice, the functions on which the form of the unit lattice is
evaluated (`unitRealForm`). -/
def starBondLog (Ω : Finset (Site S.size)) (V W : GField G (S.cellNum n)) :
    S.unitStarBonds n hn Ω → LieSpace hG :=
  fun b ↦ S.unitBondLog hG n hn V W b

variable {S hG n hn}

/-- **Within the radius `r_G` the coordinate is `bondLog`**: if
`‖V(b) W(b)⁻¹ - id‖ ≤ r_G`, `B̃(b) = (1/i) log(V(b) W(b)⁻¹)` (`LieSpace.val_logChart_eq_smul_logM`,
Core `lem:logarithm`). -/
theorem val_unitBondLog_unitBond (hr : G.IsLogRadius r) {V W : GField G (S.cellNum n)}
    {b : Fin 4 × Site (S.cellNum n)} (h : bondDeviation V W b ≤ ENNReal.ofReal r) :
    LieSpace.val (S.unitBondLog hG n hn V W (S.unitBond n hn b)) = bondLog V W b := by
  rw [bondDeviation_le_ofReal_iff hr.pos.le] at h
  rw [unitBondLog, LieSpace.logChartAt_apply, Equiv.symm_apply_apply,
    LieSpace.val_logChart_eq_smul_logM hr h, bondLog, Average.logU, one_div, Complex.inv_I]

/-- **`Σ_{b ∈ 𝖻^*(𝒪)} tr B̃(b)²` is the pairing of the coordinates with themselves**, where
`‖V(b) W(b)⁻¹ - id‖ ≤ r_G`: `|X|² = tr X²` for `X ∈ 𝔤` (`hs2_eq_re_ntr_mul_self`), the normalised
trace. -/
theorem fluctPairing_starBondLog_self (hr : G.IsLogRadius r) {Ω : Finset (Site S.size)}
    {V W : GField G (S.cellNum n)}
    (h : ∀ b ∈ S.stepStarBonds n hn Ω, bondDeviation V W b ≤ ENNReal.ofReal r) :
    fluctPairing (S.unitStarBonds n hn Ω) (LieSpace hG) (S.starBondLog hG n hn Ω V W)
        (S.starBondLog hG n hn Ω V W) =
      ∑ b ∈ S.stepStarBonds n hn Ω, (ntr (bondLog V W b * bondLog V W b)).re := by
  rw [fluctPairing_self_eq_sum_norm_sq]
  change ∑ b : S.unitStarBonds n hn Ω, ‖S.unitBondLog hG n hn V W b‖ ^ 2 = _
  rw [sum_coe_sort (S.unitStarBonds n hn Ω) fun b ↦ ‖S.unitBondLog hG n hn V W b‖ ^ 2,
    unitStarBonds, sum_map]
  refine sum_congr rfl fun b hb ↦ ?_
  rw [Equiv.coe_toEmbedding, LieSpace.norm_eq_hs, hs_sq, val_unitBondLog_unitBond hr (h b hb),
    hs2_eq_re_ntr_mul_self (bondLog_mem_lie hr (h b hb)).1]

/-- **`Σ_{b ∈ 𝖻^*(𝒪)} tr B̃(b)²` on a set of bonds equal to `𝖻^*(𝒪)`**
(`fluctPairing_starBondLog_self`), such as the star bonds of the coordinate sets of a step
(`DomainSeq.starBonds_stepCoordinateSets`). -/
theorem fluctPairing_unitBondLog_self (hr : G.IsLogRadius r) {Ω : Finset (Site S.size)}
    {T : Finset (Fin 4 × Site (S.L * S.cellNum (n + 1)))} (hT : T = S.unitStarBonds n hn Ω)
    {V W : GField G (S.cellNum n)}
    (h : ∀ b ∈ S.stepStarBonds n hn Ω, bondDeviation V W b ≤ ENNReal.ofReal r) :
    fluctPairing T (LieSpace hG) (fun b ↦ S.unitBondLog hG n hn V W b)
        (fun b ↦ S.unitBondLog hG n hn V W b) =
      ∑ b ∈ S.stepStarBonds n hn Ω, (ntr (bondLog V W b * bondLog V W b)).re := by
  subst hT
  exact fluctPairing_starBondLog_self hr h

/-- **`‖B̃‖_∞ ≤ t`** (Core, `lem:logarithm`(i), the proof of `lem:deviation-test-action`): if
`‖V(b) W(b)⁻¹ - id‖ ≤ t/2` on `𝖻^*(𝒪)`, with `t ≤ 1` and `t/2 ≤ r_G`, the coordinates have the
sup norm (`lieForm`) at most `t` (`norm_bondLog_le_of_bondDeviation_le`), on every set of bonds
equal to `𝖻^*(𝒪)`. -/
theorem norm_lieForm_unitBondLog_le (hr : G.IsLogRadius r) {Ω : Finset (Site S.size)}
    {T : Finset (Fin 4 × Site (S.L * S.cellNum (n + 1)))} (hT : T = S.unitStarBonds n hn Ω)
    {V W : GField G (S.cellNum n)} {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (htr : t / 2 ≤ r)
    (h : ∀ b ∈ S.stepStarBonds n hn Ω, bondDeviation V W b ≤ ENNReal.ofReal (t / 2)) :
    ‖lieForm hG T (fun b ↦ S.unitBondLog hG n hn V W b)‖ ≤ t := by
  subst hT
  refine (norm_lieForm_le_iff ht₀).2 fun b ↦ ?_
  obtain ⟨b, hb⟩ := b
  obtain ⟨b, rfl⟩ := (S.unitBond n hn).surjective b
  have hb' := mem_unitStarBonds.1 hb
  rw [val_unitBondLog_unitBond hr ((h b hb').trans (ENNReal.ofReal_le_ofReal htr))]
  exact norm_bondLog_le_of_bondDeviation_le ht₀ ht₁ (h b hb')

end Scales

namespace HistoryTests

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {C : CubeSystem} {n : ℕ} {hk : n < C.k}

/-! ### The form of the unit lattice and the remainder -/

section Defs

variable (H : HistoryTests C G) (hk) (hr : G.IsLogRadius r) (hG : G.LieInput)
  (K : MinimiserConstants G r L) (𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27)
  (c : (C.s (n + 1) hk).Idx) (Vn : GField G (C.cellNum n)) (U : GField G C.size)

/-- **`⟨C B̃, Δ^{(n)} C B̃⟩`** (Core, the proof of `lem:deviation-test-action`, "The action and the
gauge fixing"): the form of the unit lattice of the step of the sequence `𝒮` of the cube, with the
averages of `U` as its data, at the pair `(Ũ, J(Ũ))` (`DomainSeq.stepBackgroundData`), at the
coordinates `B̃` of `V_n` about `V^{(n)} = M^n(Ũ)` on `𝖻^*(𝒪)` (`Scales.starBondLog`). -/
def deviationUnitForm : ℝ :=
  unitRealForm hG (𝒮.stepBackgroundData hr hG H.𝔱 K.a₀v K.a₁v n hk (Data.averages hr U))
    (C.unitStarBonds n hk (deviationDomain hk c))
    (C.starBondLog hG n hk (deviationDomain hk c) Vn (H.deviationField hk hr hG K 𝒮 U))

/-- **The remainder of `eq:deviation-expansion`** (Core, the proof of `lem:deviation-test-action`):
`½ ⟨C B̃, Δ^{(n)} C B̃⟩ - (A(U) - A(Ũ) + 𝐆(𝖯_𝒪, V_n))`, which `eq:deviation-expansion` writes as the
sum `Σ_Y ½ ⟨B̃, 𝒬(Y; B̃) B̃⟩` of the local terms of `lem:remainder-local` over the connected unions
`Y` of cubes of `π_n`, by `eq:fluctuation-weight` at the coupling `1` and `A = B̃`
(`HistoryTests.BoundaryChangeStep.neg_half_gaussForm_add_fluctRemainder` at a step of a history)
and upstream's `WalkFamilies.remainder_local` (`RemSumLocal`, `RemVgIII`, `RemBound`). -/
def deviationRemainder : ℝ :=
  H.deviationUnitForm hk hr hG K 𝒮 c Vn U / 2 -
    (regionAction 1 (plaquettesIn univ) U.toConfig -
      regionAction 1 (plaquettesIn univ) (H.deviationBackground hr hG K 𝒮 U).toConfig +
      H.𝔱.gaugeFixingFunction n hk (cubeGaugePoints hk c) Vn)

/-- **The coordinates `B̃` as a fluctuation field of the step of `𝒮`** (Core,
`eq:deviation-coordinates`): `B̃(b) = (1/i) log(V_n(b) V^{(n)}(b)⁻¹)` (`Scales.unitBondLog`) on the
bonds `𝖻^*(𝒪)` of the step of `𝒮` with the averages of `U` as its data (`DomainSeq.StepFluct`), the
argument of the remainder `DomainSeq.stepActionRemainder` in `eq:deviation-expansion`. -/
def deviationFluct : 𝒮.StepFluct hG n hk :=
  fun b ↦ C.unitBondLog hG n hk Vn (H.deviationField hk hr hG K 𝒮 U) b

end Defs

variable (hr : G.IsLogRadius r) (hG : G.LieInput)

/-- **The form of the unit lattice at the coordinates** (Core, the proof of
`lem:deviation-test-action`, "The action and the gauge fixing": "By `thm:unit-lattice`(i) the first
term on the right is at least `½ γ₀ β̃²`"): there are numbers `γ₀ > 0` and `M_c`, depending on `L`
and `G` only (those of `thm:unit-lattice`(i)), and for the numbers `K` of the minimiser and the
block size `M = L^{eM} ≥ M_c` an upper bound `b₉ > 0` on `b_⋆` (`M B₃ b_⋆ ≤ a₉`), such that in the
setting of the lemma, where `‖V_n(b) V^{(n)}(b)⁻¹ - id‖ ≤ r_G` on `𝖻^*(𝒪)`,
`⟨C B̃, Δ^{(n)} C B̃⟩ ≥ γ₀ β̃²`.  The sequence `𝒮` with the averages of `U` is the setting of a
step with the regularity constant `ε₁ = b_⋆` (`DeviationTestSetting.isStepSetting_bStar`). -/
theorem exists_mul_deviationSq_le_deviationUnitForm [ConnectedSpace G.carrier] :
    ∃ γ₀ > 0, ∃ Mc : ℕ, ∀ (K : MinimiserConstants G r L) (eM : ℕ), Mc ≤ L ^ eM → ∃ b₉ > 0,
      ∀ {C : CubeSystem} {H : HistoryTests C G} {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k}
      {Q : LocalisedBackgroundConstants} {a : ℝ} {P Q' : Finset (C.s (n + 1) hk).Idx}
      {c : (C.s (n + 1) hk).Idx} {Vn : GField G (C.cellNum n)}
      {D : DomainSeq C.toScales C.eM C.eM_le_mT 27} {V' : Data G C.toScales}
      {U' : SupportField G (univ : Finset (Site C.size))}
      {𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27}, C.eM = eM →
      H.DeviationTestSetting ℓ K hr hG eMc Q a P Q' c Vn D V' U' → IsDeviationSeq K D 𝒮 c →
      DeviationExplicitConstants K Q a → deviationBStar N L K.B₃ a ≤ b₉ →
      (∀ b ∈ C.stepStarBonds n hk (deviationDomain hk c),
        bondDeviation Vn (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) b ≤
          ENNReal.ofReal r) →
      γ₀ * deviationSq c Vn (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) ≤
        H.deviationUnitForm hk hr hG K 𝒮 c Vn (U'.extend V'.background) := by
  obtain ⟨γ₀, hγ₀, Mc, -, h⟩ := DomainSeq.exists_unitLattice_positivity_of_mem_regularFields hG L
  obtain ⟨a₉, ha₉, h⟩ := h hr
  refine ⟨γ₀, hγ₀, Mc, fun K eM hM ↦ ⟨a₉ / ((L : ℝ) ^ eM * K.B₃),
    div_pos ha₉ (mul_pos (pow_pos (Nat.cast_pos.2 K.L_pos) _) K.B₃_pos),
    fun {C H eMc n ℓ hk Q a P Q' c Vn D V' U' 𝒮} heM hS h𝒮 ha hb hmem ↦ ?_⟩⟩
  have hL : C.L = L := hS.minimiserSetting.L_eq
  have hMc : Mc ≤ C.L ^ C.eM := by
    rw [hL, heM]
    exact hM
  -- the background `Ũ` of the step of `𝒮`, with the regularity constant `b_⋆`, lies in
  -- `𝔘(B₃ b_⋆)`, and `M B₃ b_⋆ ≤ a₉`
  have hreg := (hS.isStepSetting_bStar ha h𝒮).mem_regularFields_max_stepBackgroundField
    hS.L_le_pow_eMc H.𝔱
  rw [max_eq_left K.B₃_pos.le] at hreg
  have hMB : (0 : ℝ) < (L : ℝ) ^ eM * K.B₃ :=
    mul_pos (pow_pos (Nat.cast_pos.2 K.L_pos) _) K.B₃_pos
  have hαM : ((C.L ^ C.eM : ℕ) : ℝ) * (K.B₃ * deviationBStar N L K.B₃ a) ≤ a₉ := by
    rw [hL, heM, Nat.cast_pow, ← mul_assoc]
    rwa [le_div_iff₀ hMB, mul_comm] at hb
  -- `𝖻^*(𝒪)`, `𝒪 = 𝒮_{n+1}`
  have hT : C.unitStarBonds n hk (deviationDomain hk c) ⊆ C.unitStarBonds n hk (𝒮.Ω (n + 1)) := by
    rw [h𝒮.Ω_succ]
  have hK := mul_sum_norm_sq_le_unitRealForm_of_le
    (h hL 𝒮 hk le_rfl hMc h𝒮.Ω_succ_succ (mul_nonneg K.B₃_pos.le ha.bStar_nonneg) hαM _ hreg _ hT)
    (C.starBondLog hG n hk (deviationDomain hk c) Vn
      (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)))
  rw [deviationSq, deviationUnitForm, ← Scales.fluctPairing_starBondLog_self (hG := hG) hr hmem,
    fluctPairing_self_eq_sum_norm_sq, DomainSeq.stepBackgroundData, DomainSeq.stepCurrent_eq,
    DomainSeq.stepBackground_eq]
  -- the two sides agree up to their implicit arguments: `exact hK` checks the definitional
  -- equality by unfolding `unitRealForm` and `stepData` (a `whnf` beyond the recursion depth),
  -- `convert` by congruence in the arguments
  convert hK using 1

/-! ### `eq:deviation-expansion` in the setting of the step of `𝒮` -/

omit [CompactSpace G.carrier] in
/-- The form of the unit lattice at a function of the bonds depends on the set of the bonds only
as a set. -/
theorem _root_.CoreLean.WilsonLoop.unitRealForm_congr_bonds {L' m : ℕ} [NeZero (L' * m)]
    (d : UnitFormData N L' m) {T T' : Finset (Fin 4 × Site (L' * m))} (h : T = T')
    (f : Fin 4 × Site (L' * m) → LieSpace hG) :
    unitRealForm hG d T (fun b ↦ f b) = unitRealForm hG d T' (fun b ↦ f b) := by
  subst h
  rfl

/-- **`⟨C B̃, Δ^{(n)} C B̃⟩` is the form of the step of `𝒮` at `B̃`** (Core, the proof of
`lem:deviation-test-action`, "The action and the gauge fixing"): `deviationUnitForm` is
`DomainSeq.stepGaussForm` of `𝒮` with the averages of `U` at the coordinates `deviationFluct`,
the bonds `𝖻^*(𝒪)` of the step being those of `𝒪 = 𝒮_{n+1}`. -/
theorem deviationUnitForm_eq_stepGaussForm {H : HistoryTests C G} {K : MinimiserConstants G r L}
    {D 𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27} {c : (C.s (n + 1) hk).Idx}
    (h𝒮 : IsDeviationSeq K D 𝒮 c) (Vn : GField G (C.cellNum n)) (U : GField G C.size) :
    H.deviationUnitForm hk hr hG K 𝒮 c Vn U =
      𝒮.stepGaussForm hr hG H.𝔱 K.a₀v K.a₁v n hk (Data.averages hr U)
        (H.deviationFluct hk hr hG K 𝒮 Vn U) := by
  have hT :
      C.unitStarBonds n hk (deviationDomain hk c) = (𝒮.stepCoordinateSets n hk).starBonds := by
    rw [DomainSeq.starBonds_stepCoordinateSets, h𝒮.Ω_succ]
  convert unitRealForm_congr_bonds hG
    (𝒮.stepBackgroundData hr hG H.𝔱 K.a₀v K.a₁v n hk (Data.averages hr U)) hT
    (C.unitBondLog hG n hk Vn (H.deviationField hk hr hG K 𝒮 U)) using 1
  -- `rfl` would unfold the sets of bonds; `congr` compares the arguments
  · rw [deviationUnitForm]
    congr 1
  · rw [DomainSeq.stepGaussForm]
    congr 1

/-- **The field `e^{iB'}V^{(n)}` is `V_n` on `𝖻(𝒪)`** (Core, the proof of
`lem:deviation-test-action`, "The coordinates": "`Theorem thm:fluctuation-coordinates`(ii), in the
case of a step with `W = M(V_n)` on `𝖼(𝒪)`, gives a function `B̃` on `𝖻^*(𝒪)` with values in `𝔤` and
`V_n = Ψ(W, B̃) = e^{iB'}V^{(n)}` on `𝖻(𝒪)`"): for the numbers `K` of the minimiser there is an
upper bound `b₀ > 0` on `b_⋆` such that in the setting of the lemma, if
`‖V_n(b) V^{(n)}(b)⁻¹ - id‖ ≤ b_⋆/2` on `𝖻(𝒪)`, the moved field of the step of `𝒮` at the
coordinates `B̃` of `eq:deviation-coordinates` and the coupling `1` is `V_n` on `𝖻(𝒪)`
(`MinimiserConstants.IsMinimalOrbit.exists_stepMovedField_unitBondLog_eq` with `V' = V_n`): `V_n`
is `M^n(U)`, the data of `𝒮`, on the fixed bonds, which lie in `H`, `M(V_n) = M^{n+1}(U)` on
`𝖼(𝒪)`, and `V_n` is within `b_⋆/2` of `V^{(n)}` on `𝖻^*(𝒪)`. -/
theorem exists_stepMovedField_deviationFluct_eq (K : MinimiserConstants G r L) :
    ∃ b₀ > 0,
      ∀ {C : CubeSystem} {H : HistoryTests C G} {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k}
      {Q : LocalisedBackgroundConstants} {a : ℝ} {P Q' : Finset (C.s (n + 1) hk).Idx}
      {c : (C.s (n + 1) hk).Idx} {Vn : GField G (C.cellNum n)}
      {D : DomainSeq C.toScales C.eM C.eM_le_mT 27} {V' : Data G C.toScales}
      {U' : SupportField G (univ : Finset (Site C.size))}
      {𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27},
      H.DeviationTestSetting ℓ K hr hG eMc Q a P Q' c Vn D V' U' → IsDeviationSeq K D 𝒮 c →
      DeviationExplicitConstants K Q a → deviationBStar N L K.B₃ a ≤ b₀ →
      bondsDeviation (C.bondsMeeting n hk.le (deviationDomain hk c)) Vn
          (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) ≤
        ENNReal.ofReal (deviationBStar N L K.B₃ a / 2) →
      ∀ b ∈ C.bondsMeeting n hk.le (deviationDomain hk c),
        𝒮.stepMovedField hr hG H.𝔱 K.a₀v K.a₁v n hk (Data.averages hr (U'.extend V'.background)) 1
          (H.deviationFluct hk hr hG K 𝒮 Vn (U'.extend V'.background)) b.1 b.2 = Vn b.1 b.2 := by
  by_cases hK : K.IsMinimalOrbit hr hG
  swap
  · exact ⟨1, one_pos, fun hS ↦ absurd hS.minimiserSetting.isMinimalOrbit hK⟩
  obtain ⟨b₀, hb₀', hmove⟩ := hK.exists_stepMovedField_unitBondLog_eq
  refine ⟨b₀, hb₀', fun {C H eMc n ℓ hk Q a P Q' c Vn D V' U' 𝒮} hS h𝒮 ha hb hcl ↦ ?_⟩
  have hset := hS.isStepSetting_bStar ha h𝒮
  have hb₀ := ha.bStar_nonneg
  unfold deviationFluct
  simp only [deviationField] at hcl ⊢
  rw [hS.𝔱_eq] at hcl ⊢
  intro x hx
  rw [← h𝒮.Ω_succ] at hx
  refine hmove 𝒮 h𝒮.fits hS.minimiserSetting.eM₁_le hk h𝒮.Ω_succ_succ
    (hset.isRegularData.mono hb) ?_ ?_ ?_ x hx
  · -- `V_n = M^n(U)` on the bonds within the blocks of `𝖼(𝒪)`, which lie in `H`
    intro c' hc' b hb' _
    rw [h𝒮.Ω_succ] at hc'
    have hcells := (bondCells_subset_deviationCubes hS.eight_le_R hc').trans
      (deviationCubes_subset_deviationHull hk c)
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb'
    rw [Data.averages_apply_of_le hr _ hk.le]
    exact (hS.fieldAverage_apply_of_mem_bondsWithin
      (Scales.mem_bondsWithin.2 ⟨hcells h₁, hcells h₂⟩)).symm
  · -- `M(V_n) = M^{n+1}(U)` on `𝖼(𝒪)`
    intro c' hc'
    rw [h𝒮.Ω_succ] at hc'
    exact (hS.averages_succ_apply hc').symm
  · -- `‖V_n(b) V^{(n)}(b)⁻¹ - id‖ ≤ b_⋆/2 ≤ b₂` on `𝖻^*(𝒪)`
    intro b hb'
    rw [h𝒮.Ω_succ] at hb'
    refine (bondDeviation_le_ofReal_iff (by linarith)).1
      ((bondDeviation_le_bondsDeviation (Scales.stepStarBonds_subset _ _ _ hb')).trans
        (hcl.trans (ENNReal.ofReal_le_ofReal ?_)))
    linarith

/-! ### The old sequence of the cube -/

section OldSequence

variable {hr hG} {H : HistoryTests C G} {ℓ : Label C n} {K : MinimiserConstants G r L}
  {eMc : ℕ} {Q : LocalisedBackgroundConstants} {a : ℝ} {P Q' : Finset (C.s (n + 1) hk).Idx}
  {c : (C.s (n + 1) hk).Idx} {Vn : GField G (C.cellNum n)}
  {D : DomainSeq C.toScales C.eM C.eM_le_mT 27} {V' : Data G C.toScales}
  {U' : SupportField G (univ : Finset (Site C.size))}
  {𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27}

/-- **The old sequences of `𝒮` and `Σ` agree** (Core, the proof of `lem:deviation-test-action`:
`𝒮` is `Σ_1 ⊃ ⋯ ⊃ Σ_n ⊃ 𝒪`): their truncations after the order `n` have the domains `Σ_j`,
`j ≤ n`. -/
theorem IsDeviationSeq.truncate_eq (h𝒮 : IsDeviationSeq K D 𝒮 c) : 𝒮.truncate n = D.truncate n := by
  ext1
  funext j
  by_cases hj : j ≤ n
  · rw [DomainSeq.truncate_Ω_of_le hj, DomainSeq.truncate_Ω_of_le hj, h𝒮.Ω_eq j hj]
  · rw [DomainSeq.truncate_Ω_of_lt (not_le.1 hj), DomainSeq.truncate_Ω_of_lt (not_le.1 hj)]

namespace DeviationTestSetting

variable (hS : H.DeviationTestSetting ℓ K hr hG eMc Q a P Q' c Vn D V' U')
include hS

/-- **`U` is critical for the old sequence of `𝒮` and its own averages** (Core, the proof of
`lem:deviation-test-action`, "The action and the gauge fixing"; `thm:minimiser`(ii),
`prop:comparison`(i)): `U` is critical for `Σ` and its data, hence for `Σ_1 ⊃ ⋯ ⊃ Σ_n` and its
own averages (`IsCritical.of_Ω_subset`). -/
theorem isCritical_truncate_averages (ha : DeviationExplicitConstants K Q a)
    (h𝒮 : IsDeviationSeq K D 𝒮 c) :
    IsCritical hr (𝒮.truncate n) univ hG K.a₀v (Data.averages hr (U'.extend V'.background))
      (SupportField.restrict univ (U'.extend V'.background)) := by
  have hcritD : IsCritical hr D univ hG K.a₀v V'
      (SupportField.restrict univ (U'.extend V'.background)) := by
    rw [SupportField.restrict_extend]
    exact (hS.minimiserSetting.isMinimalOrbit.minimalOrbit_univ hS.fits).isCritical_of_isMinimal
      (by linarith [ha.pos]) ha.two_mul_le_a₁v hS.isRegularData hS.isMinimal
  exact hcritD.of_Ω_subset (fun j ↦ h𝒮.truncate_eq ▸ D.truncate_Ω_subset n j) hS.two_mul_L_le
    hS.two_mul_L_le ((𝒮.truncate n).restrict_univ_mem_fieldsWithData_averages hr _)

/-- **The averages of `U` are regular for the old sequence of `𝒮`** (Core, the proof of
`lem:deviation-test-action`), with the constant `ε''` of the setting
(`isRegularData_averages_of_Ω_subset`). -/
theorem isRegularData_truncate_averages (ha : DeviationExplicitConstants K Q a)
    (h𝒮 : IsDeviationSeq K D 𝒮 c) :
    IsRegularData hr (𝒮.truncate n) univ (Data.averages hr (U'.extend V'.background))
      (deviationEps L K.B₃ a) :=
  hS.isRegularData_averages_of_Ω_subset ha (fun j _ ↦ h𝒮.truncate_eq ▸ D.truncate_Ω_subset n j)
    (by simp [DomainSeq.truncate]) (by simp [DomainSeq.truncate])

/-- **`U` is a minimal configuration of the old sequence for its own averages** (Core, the proof
of `lem:deviation-test-action`, "The action and the gauge fixing"; `prop:comparison`(i),
`thm:minimiser`(ii)): `U` is critical for `Σ_1 ⊃ ⋯ ⊃ Σ_n` and its averages
(`isCritical_truncate_averages`), which are regular for it with the constant `ε'' ≤ a^v_1`, and
`thm:minimiser` holds for the old sequence. -/
theorem isMinimal_truncate_averages (ha : DeviationExplicitConstants K Q a)
    (h𝒮 : IsDeviationSeq K D 𝒮 c) :
    IsMinimal hr (𝒮.truncate n) univ hG K.a₀v (Data.averages hr (U'.extend V'.background))
      (SupportField.restrict univ (U'.extend V'.background)) := by
  have hreg := hS.isRegularData_truncate_averages ha h𝒮
  exact (hS.minimiserSetting.isMinimalOrbit.minimalOrbit_truncate h𝒮.fits n).isMinimal_of_isCritical
    hS.two_mul_L_le (𝒮.truncate n).containsLayerBlocks_univ hreg.nonneg ha.deviationEps_le_a₁v hreg
    (hS.isCritical_truncate_averages ha h𝒮)

end DeviationTestSetting

end OldSequence

/-- **The action of `U` is that of `U_n(e^{iB'}V^{(n)})`** (Core, the proof of
`lem:deviation-test-action`, "The action and the gauge fixing": "The configuration `U` is a minimal
configuration of the sequence `Σ_1 ⊃ ⋯ ⊃ Σ_n` for the data with the field `e^{iB'}V^{(n)}` on
`𝖻(𝒪)` and `V^{(n)}` on the other bonds of the layer `n`, and all the minimal configurations for
given data have the same action"): for the numbers `K` of the minimiser there is an upper bound
`b₁ > 0` on `b_⋆` such that in the setting of the lemma, if `‖V_n(b) V^{(n)}(b)⁻¹ - id‖ ≤ b_⋆/2` on
`𝖻(𝒪)`, then `A(U) = A(U_n(e^{iB'}V^{(n)}))`, `U_n` the minimal configuration of the old sequence
of the step of `𝒮` (`DomainSeq.stepOldBackground`) at the coordinates `B̃` and the coupling `1`.

The Core's argument: `U` is a minimal configuration of `Σ_1 ⊃ ⋯ ⊃ Σ_n` for its own averages
(`prop:comparison`(i)), which are the data of the old sequence of `𝒮` on the layers `j < n`; on
the layer `n` they are `V_n = e^{iB'}V^{(n)}` on `𝖻(𝒪)` (`thm:fluctuation-coordinates`(ii),
`eq:deviation-coordinates`, `exists_fluctCoord_logChartAt_eq`) and `V^{(n)} = V_n` on the other
bonds of the layer `n` of `𝒮` (`DeviationTestSetting.deviationField_apply_of_mem_bondsWithin`);
the minimal configurations of given data have the same action (`thm:minimiser`).

The proof here: `U` is critical for the old sequence `𝒮.truncate n` and its own averages
(`DeviationTestSetting.isCritical_truncate_averages`, `prop:comparison`(i)), which are regular for
it (`DeviationTestSetting.isRegularData_truncate_averages`);
`thm:minimiser` holds for the old sequence (`IsMinimalOrbit.minimalOrbit_truncate`); and the moved
field is `V_n = M^n(U)` on `𝖻(𝒪)` (`exists_stepMovedField_deviationFluct_eq`), so that
`DomainSeq.IsStepSetting.action_stepOldBackground_eq` applies at the step of `𝒮`. -/
theorem exists_action_stepOldBackground_eq (K : MinimiserConstants G r L) :
    ∃ b₁ > 0,
      ∀ {C : CubeSystem} {H : HistoryTests C G} {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k}
      {Q : LocalisedBackgroundConstants} {a : ℝ} {P Q' : Finset (C.s (n + 1) hk).Idx}
      {c : (C.s (n + 1) hk).Idx} {Vn : GField G (C.cellNum n)}
      {D : DomainSeq C.toScales C.eM C.eM_le_mT 27} {V' : Data G C.toScales}
      {U' : SupportField G (univ : Finset (Site C.size))}
      {𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27},
      H.DeviationTestSetting ℓ K hr hG eMc Q a P Q' c Vn D V' U' → IsDeviationSeq K D 𝒮 c →
      DeviationExplicitConstants K Q a → deviationBStar N L K.B₃ a ≤ b₁ →
      bondsDeviation (C.bondsMeeting n hk.le (deviationDomain hk c)) Vn
          (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) ≤
        ENNReal.ofReal (deviationBStar N L K.B₃ a / 2) →
      (action (𝒮.stepOldBackground hr hG H.𝔱 K.a₀v K.a₁v n hk
          (Data.averages hr (U'.extend V'.background)) 1
          (H.deviationFluct hk hr hG K 𝒮 Vn (U'.extend V'.background))).toConfig).re =
        regionAction 1 (plaquettesIn univ) (U'.extend V'.background).toConfig := by
  by_cases hK : K.IsMinimalOrbit hr hG
  swap
  · exact ⟨1, one_pos, fun hS ↦ absurd hS.minimiserSetting.isMinimalOrbit hK⟩
  obtain ⟨b₁, hb₁, hmv⟩ := exists_stepMovedField_deviationFluct_eq hr hG K
  refine ⟨b₁, hb₁, fun {C H eMc n ℓ hk Q a P Q' c Vn D V' U' 𝒮} hS h𝒮 ha hb hcl ↦ ?_⟩
  -- `U` is critical for the old sequence `Σ_1 ⊃ ⋯ ⊃ Σ_n` of `𝒮` and its own averages, which are
  -- regular for it with the constant `ε''`
  have hcrit := hS.isCritical_truncate_averages ha h𝒮
  have hreg := hS.isRegularData_truncate_averages ha h𝒮
  rw [regionAction_plaquettesIn_univ, weightedAction_one]
  refine (hS.isStepSetting ha h𝒮).action_stepOldBackground_eq hS.L_le_pow_eMc
    ha.deviationEps_le_a₁v (hS.minimiserSetting.isMinimalOrbit.minimalOrbit_truncate h𝒮.fits n)
    ha.deviationEps_le_a₁v hreg hcrit H.𝔱 ?_
  -- the moved field is `V_n = M^n(U)` on `𝖻(𝒪)`
  intro x hx
  rw [h𝒮.Ω_succ] at hx
  rw [hmv hS h𝒮 ha hb hcl x hx, Data.averages_apply_of_le hr _ hk.le]
  exact (hS.fieldAverage_apply_of_mem_bondsWithin
    (bondsMeeting_deviationDomain_subset_bondsWithin hS.eight_le_R hx)).symm

/-- **`𝐆(𝖯_𝒪, V_n) = 𝐆(Γ_{n+1}, e^{iB'}V^{(n)})`** (Core, the proof of
`lem:deviation-test-action`, "The action and the gauge fixing": "The transports of `V_n` in the
blocks of the points of `𝖯_𝒪` are formed with bonds of `𝖻(𝒪)`"): for the numbers `K` of the
minimiser there is an upper bound `b₂ > 0` on `b_⋆` such that in the setting of the lemma, if
`‖V_n(b) V^{(n)}(b)⁻¹ - id‖ ≤ b_⋆/2` on `𝖻(𝒪)`, the gauge-fixing function of `V_n` at the points
`𝖯_𝒪 = Γ_{n+1}` of `T^{(n+1)}` in `𝒪` is that of the field `e^{iB'}V^{(n)}` of the step of `𝒮` at
the coordinates `B̃` and the coupling `1` (`DomainSeq.stepGaugeFixing`).

The Core's argument: the field `e^{iB'}V^{(n)}` is `V_n` on `𝖻(𝒪)`
(`thm:fluctuation-coordinates`(ii), `exists_stepMovedField_deviationFluct_eq`, with `B̃` the
logarithms `eq:deviation-coordinates`), and the transports at the points of `𝖯_𝒪` read the bonds
of their blocks only, which lie in `𝖻(𝒪)`
(`DomainSeq.stepGaugeFixing_eq_of_forall_mem_bondsMeeting`). -/
theorem exists_gaugeFixingFunction_eq_stepGaugeFixing (K : MinimiserConstants G r L) :
    ∃ b₂ > 0,
      ∀ {C : CubeSystem} {H : HistoryTests C G} {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k}
      {Q : LocalisedBackgroundConstants} {a : ℝ} {P Q' : Finset (C.s (n + 1) hk).Idx}
      {c : (C.s (n + 1) hk).Idx} {Vn : GField G (C.cellNum n)}
      {D : DomainSeq C.toScales C.eM C.eM_le_mT 27} {V' : Data G C.toScales}
      {U' : SupportField G (univ : Finset (Site C.size))}
      {𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27},
      H.DeviationTestSetting ℓ K hr hG eMc Q a P Q' c Vn D V' U' → IsDeviationSeq K D 𝒮 c →
      DeviationExplicitConstants K Q a → deviationBStar N L K.B₃ a ≤ b₂ →
      bondsDeviation (C.bondsMeeting n hk.le (deviationDomain hk c)) Vn
          (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) ≤
        ENNReal.ofReal (deviationBStar N L K.B₃ a / 2) →
      H.𝔱.gaugeFixingFunction n hk (cubeGaugePoints hk c) Vn =
        𝒮.stepGaugeFixing hr hG H.𝔱 K.a₀v K.a₁v n hk (Data.averages hr (U'.extend V'.background)) 1
          (H.deviationFluct hk hr hG K 𝒮 Vn (U'.extend V'.background)) := by
  obtain ⟨b₂, hb₂, hmv⟩ := exists_stepMovedField_deviationFluct_eq hr hG K
  refine ⟨b₂, hb₂, fun {C H eMc n ℓ hk Q a P Q' c Vn D V' U' 𝒮} hS h𝒮 ha hb hcl ↦ ?_⟩
  rw [DomainSeq.stepGaugeFixing_eq_of_forall_mem_bondsMeeting (F := Vn)
    (by rw [h𝒮.Ω_succ]; exact hmv hS h𝒮 ha hb hcl), h𝒮.Ω_succ]
  rfl

/-- **The remainder of the expansion** (Core, the proof of `lem:deviation-test-action`, "The action
and the gauge fixing", `eq:deviation-expansion` with `lem:remainder-local`(i), (iii), (v) and
`eq:remainder-local-bounds`, `eq:domain-sum`): there is a number `M_c`, depending on `L` and `G`
only (the block size of `def:block-size` under which `lem:remainder-local` holds), and for the
numbers of the minimiser and the block size `M = L^{eM} ≥ M_c` numbers `C_V ≥ 0` depending on `M`
(here `4 N c_dom C_rl e^{640 (κ_c + 3)} M⁸`, from `DomainSeq.exists_abs_stepActionRemainder_one_le`;
the Core's `eq:deviation-a-star` has `64 √N c_dom C_rl e^{640 κ₁} M⁸` at its `κ₁ = 4κ`) and an upper
bound `b₀ > 0` on `b_⋆` (`b_⋆ ≤ a₈`, `b_⋆ ≤ ½ r_*` and the conditions of `lem:remainder-local` on
`ε₁ = b_⋆`), such that in the setting
of the lemma, if `‖V_n(b) V^{(n)}(b)⁻¹ - id‖ ≤ b_⋆/2` on `𝖻(𝒪)`, then
`|½ ⟨C B̃, Δ^{(n)} C B̃⟩ - (A(U) - A(Ũ) + 𝐆(𝖯_𝒪, V_n))| = |Σ_Y ½ ⟨B̃, 𝒬(Y; B̃) B̃⟩| ≤ C_V b_⋆ β̃²`.
The Core's standing assumptions under which `lem:remainder-local` is proved are hypotheses: `G`
connected (Core, `sec:group`) and `L ≥ 28` (`sec:small-field`, the walks of `def:walk-cubes`).

The Core's proof: `U` is a minimal configuration of `Σ_1 ⊃ ⋯ ⊃ Σ_n` for the data
`e^{iB'} V^{(n)}` on `𝖻(𝒪)` (`thm:fluctuation-coordinates`(ii), with `B̃` the coordinates of
`eq:deviation-coordinates`), `𝐆(𝖯_𝒪, V_n) = 𝐆(Γ_{n+1}, e^{iB'} V^{(n)})`, and
`eq:fluctuation-weight` at `g = 1`, `A = B̃` with `lem:remainder-local` gives
`eq:deviation-expansion`; each term `Y` is at most `½ √N q_Y · 8 M⁴ #(Y) Σ_{b ∈ Y} |B̃(b)|²`, and
the sum over `Y` is bounded by `eq:domain-sum`.

The proof here: the remainder is `DomainSeq.stepActionRemainder` (`eq:fluctuation-weight` in the
setting of a step, `Core/StepRemainder.lean`) of the step of `𝒮` with the data `M(U)` at `g = 1`
and `A = B̃` (`deviationUnitForm_eq_stepGaussForm`, `exists_action_stepOldBackground_eq`,
`exists_gaugeFixingFunction_eq_stepGaugeFixing`), bounded by
`DomainSeq.exists_abs_stepActionRemainder_one_le` (a consequence of `lem:remainder-local` and
`eq:domain-sum` in the setting of a step, with `thm:minimiser`(ii) for the old sequence of the step
of `𝒮`, `MinimiserConstants.IsMinimalOrbit.minimalOrbit_truncate`), with `‖B̃‖_∞ ≤ b_⋆`
(`Scales.norm_lieForm_unitBondLog_le`) and `Σ_b |B̃(b)|² = β̃²`
(`Scales.fluctPairing_unitBondLog_self`). -/
theorem exists_abs_deviationRemainder_le [ConnectedSpace G.carrier] (hL : 28 ≤ L) :
    ∃ Mc : ℕ, ∀ (K : MinimiserConstants G r L) (Q : LocalisedBackgroundConstants) (eM : ℕ),
      Mc ≤ L ^ eM → ∃ CV, 0 ≤ CV ∧ ∃ b₀ > 0,
      ∀ {C : CubeSystem} {H : HistoryTests C G} {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k}
      {a : ℝ} {P Q' : Finset (C.s (n + 1) hk).Idx} {c : (C.s (n + 1) hk).Idx}
      {Vn : GField G (C.cellNum n)} {D : DomainSeq C.toScales C.eM C.eM_le_mT 27}
      {V' : Data G C.toScales} {U' : SupportField G (univ : Finset (Site C.size))}
      {𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27}, C.eM = eM →
      H.DeviationTestSetting ℓ K hr hG eMc Q a P Q' c Vn D V' U' → IsDeviationSeq K D 𝒮 c →
      DeviationExplicitConstants K Q a → deviationBStar N L K.B₃ a ≤ b₀ →
      bondsDeviation (C.bondsMeeting n hk.le (deviationDomain hk c)) Vn
          (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) ≤
        ENNReal.ofReal (deviationBStar N L K.B₃ a / 2) →
      |H.deviationRemainder hk hr hG K 𝒮 c Vn (U'.extend V'.background)| ≤
        CV * deviationBStar N L K.B₃ a *
          deviationSq c Vn (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) := by
  obtain ⟨Mc, hrem⟩ := DomainSeq.exists_abs_stepActionRemainder_one_le (N := N) hG hL
  refine ⟨Mc, fun K Q eM hM ↦ ?_⟩
  obtain ⟨CV, hCV, ε₀, hε₀, r₀, hr₀, hrem⟩ := hrem hr K.a₀v K.a₁v K.B₃ eM K.a₀v_pos K.a₁v_pos hM
  obtain ⟨b₁, hb₁, hact⟩ := exists_action_stepOldBackground_eq hr hG K
  obtain ⟨b₂, hb₂, hgf⟩ := exists_gaugeFixingFunction_eq_stepGaugeFixing hr hG K
  refine ⟨CV, hCV, min (min ε₀ r₀) (min (min b₁ b₂) (min 1 (2 * r))),
    lt_min (lt_min hε₀ hr₀) (lt_min (lt_min hb₁ hb₂) (lt_min one_pos (mul_pos two_pos hr.pos))),
    fun {C H eMc n ℓ hk a P Q' c Vn D V' U' 𝒮} heM hS h𝒮 ha hb hcl ↦ ?_⟩
  subst heM
  have hb' := hb
  simp only [le_min_iff] at hb'
  obtain ⟨⟨hbε, hbr₀⟩, ⟨hb₁', hb₂'⟩, hb1, hbr⟩ := hb'
  set U := U'.extend V'.background with hU
  set W := H.deviationField hk hr hG K 𝒮 U with hW
  set A := H.deviationFluct hk hr hG K 𝒮 Vn U with hA
  have hb₀ := ha.bStar_nonneg
  -- `𝖻^*(𝒪)` is the set of the star bonds of the step of `𝒮`
  have hT :
      (𝒮.stepCoordinateSets n hk).starBonds = C.unitStarBonds n hk (deviationDomain hk c) := by
    rw [DomainSeq.starBonds_stepCoordinateSets, h𝒮.Ω_succ]
  have hcl' : ∀ b ∈ C.stepStarBonds n hk (deviationDomain hk c),
      bondDeviation Vn W b ≤ ENNReal.ofReal (deviationBStar N L K.B₃ a / 2) :=
    fun b hb ↦ (bondDeviation_le_bondsDeviation (Scales.stepStarBonds_subset _ _ _ hb)).trans hcl
  have hmem : ∀ b ∈ C.stepStarBonds n hk (deviationDomain hk c),
      bondDeviation Vn W b ≤ ENNReal.ofReal r :=
    fun b hb ↦ (hcl' b hb).trans (ENNReal.ofReal_le_ofReal (by linarith))
  -- `‖B̃‖_∞ ≤ b_⋆` and `Σ_b |B̃(b)|² = β̃²`
  have hnorm : ‖lieForm hG _ A‖ ≤ deviationBStar N L K.B₃ a :=
    Scales.norm_lieForm_unitBondLog_le hr hT hb₀ hb1 (by linarith) hcl'
  have hpair : fluctPairing _ (LieSpace hG) A A = deviationSq c Vn W :=
    Scales.fluctPairing_unitBondLog_self hr hT hmem
  -- the setting of a step of `𝒮` with the regularity constant `b_⋆` and the block size `M ≥ M_c`
  have hset : 𝒮.IsStepSetting hr hG K.a₀v K.a₁v K.B₃ Mc n (Data.averages hr U)
      (deviationBStar N L K.B₃ a) :=
    { hS.isStepSetting_bStar ha h𝒮 with
      blockSize_le := by rw [hS.minimiserSetting.L_eq]; exact hM }
  -- `thm:minimiser`(ii) for the old sequence of the step of `𝒮`
  have hold := hS.minimiserSetting.isMinimalOrbit.minimalOrbit_truncate h𝒮.fits n
  have key := hrem hS.minimiserSetting.L_eq hk hset hold hbε A (hnorm.trans hbr₀)
  -- `eq:deviation-expansion`: the remainder is that of the step of `𝒮` at `g = 1`, `A = B̃`
  have hrw : H.deviationRemainder hk hr hG K 𝒮 c Vn U =
      𝒮.stepActionRemainder hr hG (TransportRule.mean C.toScales hr hG) K.a₀v K.a₁v n hk
        (Data.averages hr U) 1 A := by
    rw [← hS.𝔱_eq, deviationRemainder, DomainSeq.stepActionRemainder,
      deviationUnitForm_eq_stepGaussForm hr hG h𝒮, ← hact hS h𝒮 ha hb₁' hcl,
      hgf hS h𝒮 ha hb₂' hcl, regionAction_plaquettesIn_univ, weightedAction_one,
      deviationBackground, DomainSeq.stepBackground_eq, one_pow, inv_one, one_mul]
  rw [hrw]
  refine key.trans ?_
  rw [hpair]
  have hβ : 0 ≤ deviationSq c Vn W := by
    rw [← hpair, fluctPairing_self_eq_sum_norm_sq]
    positivity
  gcongr

/-- **`eq:deviation-lower`** (Core, the proof of `lem:deviation-test-action`, "The action and the
gauge fixing"): there are numbers `γ₀ > 0` (that of `thm:unit-lattice`(i)) and `M_c`, depending on
`L` and `G` only, and for the numbers of the minimiser and the block size `M = L^{eM} ≥ M_c` an
upper bound `b_lower > 0` on `b_⋆` (the bounds `b_⋆ ≤ ¼ a₈`, `b_⋆ ≤ ½ r_*`, `C_V b_⋆ ≤ ¼ γ₀`,
`b_⋆ ≤ 2 r_G` and the conditions on `ε₁ = b_⋆` of `eq:deviation-a-star`; the number `C_V` of
`exists_abs_deviationRemainder_le`, `4 N c_dom C_rl e^{640 (κ_c + 3)} M⁸` where the Core has
`64 √N c_dom C_rl e^{640 κ₁} M⁸`, and the condition `M ε₁ ≤ a₉` of `thm:unit-lattice` depend on
`M`) such that, in the setting of the lemma with the block size `M`, if
`‖V_n(b) V^{(n)}(b)⁻¹ - id‖ ≤ b_⋆/2` on `𝖻(𝒪)` (`exists_bondsDeviation_le`), so that the
coordinates `B̃` are the logarithms of `V_n V^{(n)}⁻¹` with `‖B̃‖ ≤ b_⋆`,
`A(U) - A(Ũ) + 𝐆(𝖯_𝒪, V_n) ≥ ¼ γ₀ β̃²`: by `eq:deviation-expansion`
(`exists_abs_deviationRemainder_le`) and `thm:unit-lattice`(i)
(`exists_mul_deviationSq_le_deviationUnitForm`). -/
theorem exists_mul_deviationSq_le [ConnectedSpace G.carrier] (hL : 28 ≤ L) :
    ∃ γ₀ > 0, ∃ Mc : ℕ, ∀ (K : MinimiserConstants G r L) (Q : LocalisedBackgroundConstants)
      (eM : ℕ), Mc ≤ L ^ eM → ∃ bLower > 0,
      ∀ {C : CubeSystem} {H : HistoryTests C G} {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k}
      {a : ℝ} {P Q' : Finset (C.s (n + 1) hk).Idx} {c : (C.s (n + 1) hk).Idx}
      {Vn : GField G (C.cellNum n)} {D : DomainSeq C.toScales C.eM C.eM_le_mT 27}
      {V' : Data G C.toScales} {U' : SupportField G (univ : Finset (Site C.size))}
      {𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27}, C.eM = eM →
      H.DeviationTestSetting ℓ K hr hG eMc Q a P Q' c Vn D V' U' → IsDeviationSeq K D 𝒮 c →
      DeviationExplicitConstants K Q a → deviationBStar N L K.B₃ a ≤ bLower →
      bondsDeviation (C.bondsMeeting n hk.le (deviationDomain hk c)) Vn
          (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) ≤
        ENNReal.ofReal (deviationBStar N L K.B₃ a / 2) →
      γ₀ / 4 * deviationSq c Vn (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) ≤
        regionAction 1 (plaquettesIn univ) (U'.extend V'.background).toConfig -
          regionAction 1 (plaquettesIn univ)
            (H.deviationBackground hr hG K 𝒮 (U'.extend V'.background)).toConfig +
          H.𝔱.gaugeFixingFunction n hk (cubeGaugePoints hk c) Vn := by
  obtain ⟨γ₀, hγ₀, Mc₁, hunit⟩ := exists_mul_deviationSq_le_deviationUnitForm (L := L) hr hG
  obtain ⟨Mc₂, hrem⟩ := exists_abs_deviationRemainder_le hr hG hL
  refine ⟨γ₀, hγ₀, max Mc₁ Mc₂, fun K Q eM hM ↦ ?_⟩
  obtain ⟨b₉, hb₉, hunit⟩ := hunit K eM (le_of_max_le_left hM)
  obtain ⟨CV, hCV, b₀, hb₀, hrem⟩ := hrem K Q eM (le_of_max_le_right hM)
  have hCV₁ : 0 < 4 * (CV + 1) := by positivity
  refine ⟨min (min b₉ b₀) (min (2 * r) (γ₀ / (4 * (CV + 1)))),
    lt_min (lt_min hb₉ hb₀) (lt_min (mul_pos two_pos hr.pos) (div_pos hγ₀ hCV₁)),
    fun {C H eMc n ℓ hk a P Q' c Vn D V' U' 𝒮} heM hS h𝒮 ha hb hcl ↦ ?_⟩
  simp only [le_min_iff] at hb
  obtain ⟨⟨hb₉', hb₀'⟩, hbr, hbγ⟩ := hb
  set W := H.deviationField hk hr hG K 𝒮 (U'.extend V'.background) with hW
  -- on `𝖻^*(𝒪)`, `‖V_n(b) V^{(n)}(b)⁻¹ - id‖ ≤ b_⋆/2 ≤ r_G`
  have hmem : ∀ b ∈ C.stepStarBonds n hk (deviationDomain hk c),
      bondDeviation Vn W b ≤ ENNReal.ofReal r :=
    fun b hb ↦ (bondDeviation_le_bondsDeviation (Scales.stepStarBonds_subset _ _ _ hb)).trans
      (hcl.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  have hβ : 0 ≤ deviationSq c Vn W := by
    rw [deviationSq, ← Scales.fluctPairing_starBondLog_self (hG := hG) hr hmem,
      fluctPairing_self_eq_sum_norm_sq]
    positivity
  have hu := hunit heM hS h𝒮 ha hb₉' hmem
  have hr' := (abs_le.1 (hrem heM hS h𝒮 ha hb₀' hcl)).2
  -- `C_V b_⋆ ≤ ¼ γ₀`
  have hCb : CV * deviationBStar N L K.B₃ a ≤ γ₀ / 4 := by
    have := (le_div_iff₀ hCV₁).1 hbγ
    nlinarith [ha.bStar_nonneg]
  have hCβ := mul_le_mul_of_nonneg_right hCb hβ
  rw [deviationRemainder] at hr'
  linarith

end HistoryTests

end WilsonLoop

end CoreLean
