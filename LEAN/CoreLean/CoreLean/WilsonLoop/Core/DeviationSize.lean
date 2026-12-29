module

public import CoreLean.WilsonLoop.Core.BondLogDeviation
public import CoreLean.WilsonLoop.Core.DeviationBlockBounds
public import CoreLean.WilsonLoop.GaugeGroup.UnitaryLogarithm

/-!
# The size of the coordinates — the proof of `lem:deviation-test-action`, `eq:deviation-size`

In the setting of `lem:deviation-test-action` (`HistoryTests.DeviationTestSetting`,
`Core/DeviationTestSetting.lean`), the field `V^{(n)} = M^n(Ũ)` of the sequence `𝒮` of the cube is
within `ϑ_n` of the reference field `V^{(n)}_{□'}` of the cube on the bonds of `(□'^{∼2})^*`
(`eq:deviation-cube`, from `lem:localised-background`(iii) as in the proof of `lem:old-tests`(iii)).
Since the deviation test of `□'` fails, `V_n` is farther than `2ϑ_n` from `V^{(n)}_{□'}` at one of
these bonds, hence farther than `ϑ_n` from `V^{(n)}`, and the coordinates `B̃` of `V_n` have
`β̃² = Σ_{b ∈ 𝖻^*(𝒪)} tr B̃(b)² > ϑ_n² / N_G` (`eq:deviation-size`).

## Main statements

* `HistoryTests.DeviationTestSetting.bondDeviation_deviationField_le`: `eq:deviation-cube`.
* `HistoryTests.DeviationTestSetting.exists_lt_bondDeviation`: a bond of `(□'^{∼2})^*` at which
  `‖V_n(b) V^{(n)}(b)⁻¹ - id‖ > ϑ_n`.
* `HistoryTests.DeviationTestSetting.sq_vartheta_div_lt`: `eq:deviation-size`.
* General lemmas: `isSelfAdjoint_bondLog` (with `bondDeviation_le_ofReal_norm_bondLog` of
  `Core/BondLogDeviation`, below the radius `1` the coordinate `B̃(b)` is a self-adjoint
  logarithm, with `‖e^{iB̃(b)} - 1‖ ≤ ‖B̃(b)‖`),
  `norm_sq_le_mul_hs2` and `hs2_eq_re_ntr_mul_self` (`|X|² = tr X² ≥ ‖X‖² / N` for `X`
  self-adjoint).

## Implementation notes

* **The rule of the tests** is the rule `m` of the mean transports (`DeviationTestSetting.𝔱_eq`):
  `lem:localised-background`, from which the Core draws `eq:deviation-cube`, is a lemma of that rule
  (`IsLocalisedBackgroundConstants.bondDeviation_cubeMinimiser_le` takes `𝔱 = m`).

## References

* Core, the proof of `lem:deviation-test-action` ("The comparison with the cube", "The size of
  `B̃`"), `eq:deviation-cube`, `eq:deviation-size`, `lem:localised-background`(iii),
  `lem:old-tests`(iii), `eq:deviation-test`, `lem:logarithm`, `lem:norms`(i).
-/

@[expose] public section

open Finset

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The normalised trace of the square of a self-adjoint matrix -/

-- The home of these lemmas is next to `opNorm_le_sqrt_mul_hs` (`CoreLean/OpNorm.lean`); they are
-- here to spare the many dependents of that file a rebuild.
-- TODO(dedup): `norm_sq_le_mul_hs2` duplicates upstream's `SFBounds.norm_sq_le_hs2`
-- (`CoreLean/RetainedUnitCircSum.lean`, too heavy to import here); move both to
-- `CoreLean/OpNorm.lean`.
/-- `‖X‖² ≤ N |X|²` (`lem:norms`(i), `opNorm_le_sqrt_mul_hs`), the operator norm. -/
theorem norm_sq_le_mul_hs2 (X : Mat) : ‖X‖ ^ 2 ≤ N * hs2 X := by
  have h := pow_le_pow_left₀ (norm_nonneg X) (opNorm_le_sqrt_mul_hs X) 2
  rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), hs_sq] at h

/-- **`|X|² = tr X²` for a self-adjoint matrix** (`def:group`(ii)): `|X|² = Re tr X^*X`. -/
theorem hs2_eq_re_ntr_mul_self {X : Mat} (hX : IsSelfAdjoint X) : hs2 X = (ntr (X * X)).re := by
  rw [hs2, ← Matrix.star_eq_conjTranspose, hX.star_eq]

namespace WilsonLoop

/-! ### The coordinate of a bond below the radius `1` -/

section BondLog

variable {G : GaugeGroup N} {m : ℕ} {V W : GField G m} {b : Fin 4 × Site m}

-- The home of these lemmas is next to `norm_bondLog_le_of_bondDeviation_le`
-- (`Core/BondDeviationNorm.lean`); they are here to spare the dependents of that file a rebuild.
/-- **The coordinate of a bond of deviation below `1` is self-adjoint** (Core, `lem:logarithm`(i)):
`B(b) = (1/i) log(V(b) W(b)⁻¹)` with `V(b) W(b)⁻¹` unitary, whose series logarithm is
skew-adjoint (`isSelfAdjoint_neg_I_smul_logM`). -/
theorem isSelfAdjoint_bondLog (h : bondDeviation V W b < 1) : IsSelfAdjoint (bondLog V W b) := by
  rw [bondDeviation_eq_ofReal, ENNReal.ofReal_lt_one] at h
  exact isSelfAdjoint_neg_I_smul_logM (G.unitary _ (Subtype.prop _)) h

end BondLog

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

/-- `ϑ_n < ∞`: the deviation test fails, `2ϑ_n < f'_{□'}(V_n)`. -/
theorem ϑ_ne_top : H.ϑ n ≠ ⊤ := fun h ↦ by
  simpa [h] using hS.deviation_gt

/-- **The reference field of the cube in the numbers `K`**: the tests are those of the numbers `K`
and the block size `M_c` (`UsesMinimiserConstants.cubeTest_eq`), so that `V^{(n)}_{□'}` is the
average of order `n` of the minimiser of the minimal sequence of `□'^{∼4}` of the order `n + 1`,
for the data of `V_{n+1} = M(V_n)`. -/
theorem stepReferenceField_eq :
    H.stepReferenceField n hk c Vn =
      evaluationField hr (cubeSeq C eMc K.M₁ hS.minimiserSetting.eMc_le_mT (n + 1) hk c)
        (cubeSupport C (n + 1) hk c 4) hG H.𝔱 K.a₀v K.a₁v n hk
        (cubeData C hr (n + 1) hk (stepAverage C.toScales hr n hk Vn)) := by
  rw [stepReferenceField]
  -- the radius of the tests is in a proof inside the average, which is generalised with the goal
  generalize_proofs hr' at ⊢
  revert hr'
  rw [hS.minimiserSetting.cubeTest_eq]
  intro
  rfl

omit [NeZero N] [CompactSpace G.carrier] hS in
/-- **The cube `□'^{∼4}` lies in `𝒪`**: `𝒪` is the union of the cubes of `π_{n+1}` which meet it. -/
theorem cubeSupport_subset_deviationDomain :
    cubeSupport C (n + 1) hk c 4 ⊆ deviationDomain hk c :=
  CubeGrid.subset_unionSites_meeting _

omit [NeZero N] [CompactSpace G.carrier] hS in
/-- **The bonds of `(□'^{∼2})^*` are bonds of `𝖻^*(𝒪)`** (Core, the proof of
`lem:deviation-test-action`, "The size of `B̃`": "because `□'^{∼2} ⊂ 𝒪` and `b` is not central"). -/
theorem mem_stepStarBonds_of_mem_deviationBonds {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ deviationBonds n hk c) :
    b ∈ C.stepStarBonds n hk (deviationDomain hk c) :=
  Scales.mem_stepStarBonds_of_mem_bondsMeeting (isUnion_cubeSupport C (n + 1) hk c 2) hb
    (Scales.bondsMeeting_mono ((cubeSupport_mono C (n + 1) hk c (by norm_num : 2 ≤ 4)).trans
      cubeSupport_subset_deviationDomain) (Scales.stepStarBonds_subset _ _ _ hb))

/-- **`eq:deviation-cube`** (Core, the proof of `lem:deviation-test-action`, "The comparison with
the cube"): for the tests with the rule `m` of the mean transports (`DeviationTestSetting.𝔱_eq`),
`‖V^{(n)}(b) V^{(n)}_{□'}(b)⁻¹ - id‖ ≤ 4 K₃ C_c C_s B₃ ε'' e^{-½ δ₂ M₂ R_{n+1}} ≤ ϑ_n` at the bonds
`b ∈ (□'^{∼2})^*`.  It is `lem:localised-background`(iii) with `𝒮` in the place of the new
sequence, `𝒪` in the place of `Ω_{n+1}`, the support `𝕋`, the constant `ε''` and `Y = □'^{∼4}`
(`IsLocalisedBackgroundConstants.bondDeviation_cubeMinimiser_le`, as in the proof of
`lem:old-tests`(iii)): the data of `𝒮` are the averages of `U`, regular with the constant `ε''`
(`isRegularData_deviationSeq_averages`), `M^{n+1}(U) = M(V_n)` on `𝖼(𝒪)`, the layer `n + 1` of `𝒮`
(`averages_succ_apply`), so that the data of the cube are those of `V_{n+1}`; and
`4 K₃ C_c C_s B₃ ε'' e^{-½ δ₂ M₂ R_{n+1}} ≤ ϑ_n` is the condition `cube_le` on `γ`. -/
theorem bondDeviation_deviationField_le (ha : DeviationExplicitConstants K Q a)
    (h𝒮 : IsDeviationSeq K D 𝒮 c) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ deviationBonds n hk c) :
    bondDeviation (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background))
      (H.stepReferenceField n hk c Vn) b ≤ H.ϑ n := by
  have hM := hS.minimiserSetting
  have heM : eMc ≤ C.eM := hM.eMc_le_eM₂.trans ((Nat.le_add_right _ 2).trans C.eM₂_add_two_le)
  have hlayer : ∀ c' ∈ 𝒮.layerBonds (n + 1) hk,
      c' ∈ C.bondsMeeting (n + 1) hk (deviationDomain hk c) := fun c' hc' ↦ by
    rw [𝒮.layerBonds_eq_sdiff, mem_sdiff, h𝒮.Ω_succ] at hc'
    exact hc'.1
  have h := hS.isLocalisedBackgroundConstants.bondDeviation_cubeMinimiser_le hM.L_eq
    (heMc := hM.eMc_le_mT) hM.R₂_mul_M₁_le hM.eMc_le_eM₂ h𝒮.fits heM le_rfl
    (W := DomainSeq.Support.univ 𝒮 K.eM₁ hM.eM₁_le K.R₂) h𝒮.Ω_succ_succ hS.fifty_le_R
    (V' := stepAverage C.toScales hr n hk Vn)
    (Vn := fieldAverage C.toScales hr n hk.le (U'.extend V'.background))
    (hS.isRegularData_deviationSeq_averages ha h𝒮) (deviationEps_nonneg K.B₃_pos.le ha.pos.le)
    ha.four_mul_deviationEps_le ha.eps_le_aCirc
    (fun c' hc' _ _ ↦ hS.averages_succ_apply (hlayer c' hc'))
    (fun _ _ _ _ ↦ by rw [Data.averages_apply_of_le hr _ hk.le]) hS.𝔱_eq (subset_univ _)
    (h𝒮.Ω_succ ▸ cubeSupport_subset_deviationDomain) hb
  rw [hS.stepReferenceField_eq]
  exact h.trans ((ENNReal.ofReal_le_iff_le_toReal hS.ϑ_ne_top).2 hS.cube_le)

/-- **A bond of `(□'^{∼2})^*` at which `V_n` is farther than `ϑ_n` from `V^{(n)}`** (Core, the
proof of `lem:deviation-test-action`, "The size of `B̃`"): the deviation test fails, so that
`‖V_n(b) V^{(n)}_{□'}(b)⁻¹ - id‖ > 2ϑ_n` at a bond `b ∈ (□'^{∼2})^*` (`deviation_of_test_ne_top`,
the plaquette test of `□'` being finite), and by the triangle inequality
(`bondDeviation_le_add`) and `eq:deviation-cube`, `‖V_n(b) V^{(n)}(b)⁻¹ - id‖ > ϑ_n`. -/
theorem exists_lt_bondDeviation (ha : DeviationExplicitConstants K Q a)
    (h𝒮 : IsDeviationSeq K D 𝒮 c) :
    ∃ b ∈ deviationBonds n hk c,
      H.ϑ n < bondDeviation Vn (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) b := by
  have h := hS.deviation_gt
  rw [H.deviation_of_test_ne_top hS.test_ne_top, Finset.lt_sup_iff] at h
  obtain ⟨b, hb, hlt⟩ := h
  refine ⟨b, hb, lt_of_not_ge fun hle ↦ (hlt.trans_le ?_).false⟩
  rw [two_mul]
  exact (bondDeviation_le_add _ _ _ b).trans
    (add_le_add hle (hS.bondDeviation_deviationField_le ha h𝒮 hb))

/-- **The size of `B̃`** (Core, the proof of `lem:deviation-test-action`, `eq:deviation-size`): by
`eq:deviation-cube` and the failed test (`exists_lt_bondDeviation`), some bond
`b ∈ (□'^{∼2})^* ⊆ 𝖻^*(𝒪)` has `‖V_n(b) V^{(n)}(b)⁻¹ - id‖ > ϑ_n`, hence `‖B̃(b)‖ > ϑ_n`, and
`β̃² > ϑ_n² / N_G`, by `tr X² = |X|² ≥ ‖X‖² / N` for `X` self-adjoint.  The closeness
`‖V_n(b) V^{(n)}(b)⁻¹ - id‖ ≤ b_⋆/2 < 1` on `𝖻(𝒪)` of the coordinates
(`exists_bondsDeviation_le`, from `lem:block-bond-comparison`) makes the series `B̃(b)` a
logarithm of `V_n(b) V^{(n)}(b)⁻¹`, so that `‖e^{iB̃(b)} - id‖ ≤ ‖B̃(b)‖`.  (A bound on `‖B̃(b)‖`
alone would not: the series `bondLog` is `0` where it diverges.) -/
theorem sq_vartheta_div_lt (ha : DeviationExplicitConstants K Q a) (h𝒮 : IsDeviationSeq K D 𝒮 c)
    (hcl : bondsDeviation (C.bondsMeeting n hk.le (deviationDomain hk c)) Vn
      (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) ≤
        ENNReal.ofReal (deviationBStar N L K.B₃ a / 2)) :
    (H.ϑ n).toReal ^ 2 / N <
      deviationSq c Vn (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) := by
  set W := H.deviationField hk hr hG K 𝒮 (U'.extend V'.background) with hW
  obtain ⟨b, hb, hlt⟩ := hS.exists_lt_bondDeviation ha h𝒮
  have hb' := mem_stepStarBonds_of_mem_deviationBonds hb
  -- on `𝖻(𝒪)` the deviation is below `b_⋆/2 ≤ 1/2`
  have hlt1 : ∀ b' ∈ C.stepStarBonds n hk (deviationDomain hk c), bondDeviation Vn W b' < 1 :=
    fun b' hb' ↦ ((bondDeviation_le_bondsDeviation
      (Scales.stepStarBonds_subset _ _ _ hb')).trans hcl).trans_lt
        (ENNReal.ofReal_lt_one.2 (by linarith [ha.bStar_le_one]))
  set X := bondLog Vn W b
  -- `‖B̃(b)‖ > ϑ_n`
  have hX : (H.ϑ n).toReal < ‖X‖ := (ENNReal.lt_ofReal_iff_toReal_lt hS.ϑ_ne_top).1
    (hlt.trans_le (bondDeviation_le_ofReal_norm_bondLog (hlt1 b hb')))
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  calc (H.ϑ n).toReal ^ 2 / N < ‖X‖ ^ 2 / N :=
        div_lt_div_of_pos_right (pow_lt_pow_left₀ hX ENNReal.toReal_nonneg two_ne_zero) hN
    _ ≤ (ntr (X * X)).re := by
        rw [div_le_iff₀ hN, ← hs2_eq_re_ntr_mul_self (isSelfAdjoint_bondLog (hlt1 b hb')),
          mul_comm]
        exact norm_sq_le_mul_hs2 X
    _ ≤ _ := single_le_sum (f := fun b ↦ (ntr (bondLog Vn W b * bondLog Vn W b)).re)
        (fun b' hb' ↦ (hs2_eq_re_ntr_mul_self (isSelfAdjoint_bondLog (hlt1 b' hb'))) ▸
          hs2_nonneg _) hb'

end DeviationTestSetting

end HistoryTests

end WilsonLoop

end CoreLean
