module

public import CoreLean.WilsonLoop.Core.DeviationOutsideAction

/-!
# The action of a failed deviation test — `lem:deviation-test-action`

At a cube `□'` of a set `𝖰` of a term of a step of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, §14.6) the test of the deviation fails:
`f'_{□'}(V_n) > 2ϑ_n`.  The action of the background gives no factor there by itself, since a
field which differs from the reference field by a gauge transformation of the points of the blocks
has the same action; the action together with the weight of the gauge fixing does
(`lem:deviation-test-action`): on a neighbourhood `N` of `□'` of a radius `r_𝖰`,
`A(χ_N, U) + 𝐆(𝖯_N, V_n) ≥ γ₀ ϑ_n² / (8 N_G)`, for every minimal configuration `U` whose sequence
and data agree with those of the term near the cube.

The setting of the lemma, the place of `𝒪`, the sequence `𝒮` of the cube and the neighbourhood `N`
are in `Core/DeviationTestSetting.lean`, the bounds on the blocks of `𝒪` in
`Core/DeviationBlockBounds.lean`, the size of `B̃` in `Core/DeviationSize.lean`, the action and the
gauge fixing (`eq:deviation-lower`) in `Core/DeviationLower.lean`, the plaquettes outside `N` in
`Core/DeviationOutsideAction.lean`.

## Main statements

* `CoreLean.WilsonLoop.HistoryTests.exists_mul_sq_le_regionAction_add_gaugeFixingFunction`:
  `lem:deviation-test-action`.
* The named steps of its proof: `DeviationTestSetting.exists_isDeviationSeq` (the place of `𝒪` and
  the sequence of the cube), `DeviationTestSetting.blockBounds` and
  `exists_bondsDeviation_le` (the coordinates, from `lem:block-bond-comparison`, with
  `exists_norm_bondLog_le`),
  `DeviationTestSetting.sq_vartheta_div_lt` (the size of `B̃`), `exists_mul_deviationSq_le`
  (`eq:deviation-lower`), `exists_abs_regionAction_compl_sub_le` (the plaquettes outside `N`),
  `DeviationTestSetting.cubeGaugePoints_subset` (`𝖯_𝒪 ⊂ 𝖯_N`).

## Implementation notes

* **The numbers.**  `thm:minimiser` holds at the numbers `K`, with which the tests are formed
  (`MinimiserSetting`, as in `lem:plaquette-test-action`): the proof uses it for the plaquettes
  of `U` and of `Ũ`.  The steps up to the coordinates (`blockBounds`, `sq_vartheta_div_lt`) take
  the explicit conditions of `eq:deviation-a-star` (`DeviationExplicitConstants`), by which the
  data of `𝒮` are regular and `Ũ` exists.
* **`γ₀`** is the number of `thm:unit-lattice`(i) (`DomainSeq.exists_unitLattice_positivity`): the
  statement asserts a number `γ₀ > 0` chosen before the numbers of the minimiser, the constant
  `a_⋆`, the order and the configuration, as in the Core ("depend on `L` and `G` only").  So does
  `exists_mul_deviationSq_le`.
* **The block size.**  The Core takes the block size `M ≥ M_*` of `def:block-size` once and for all
  ("from here on"), and `thm:unit-lattice` and `lem:remainder-local` use it; `M_*` is not
  formalised, and the statement quantifies a bound `M_c ≤ M` depending on `L` and `G` only, chosen
  with `γ₀`, as `DomainSeq.exists_unitLattice_positivity` does.  The group is connected
  (`[ConnectedSpace G.carrier]`) and `L ≥ 28` (`sec:small-field`), the Core's standing assumptions.
* **The rate.**  The Core has one rate `δ₂`, that of `thm:background-field`: here the field
  `Kd.δ₂` of numbers `Kd` for which the theorem holds (`IsTorusBackgroundField`).  The numbers `Q`
  of `lem:localised-background` carry a rate `Q.δ₂` of their own, and the statement takes those
  with `Q.δ₂ ≤ Kd.δ₂` (`exists_abs_regionAction_compl_sub_le`, in
  `Core/DeviationOutsideAction.lean`).
* **The coordinates** `B̃(b) = (1/i) log(V_n(b) V^{(n)}(b)⁻¹)` are the series `bondLog`, which is
  `0` where it diverges, so that a bound on `‖B̃(b)‖` does not make `B̃(b)` a logarithm.  The
  steps after the coordinates take the closeness `‖V_n(b) V^{(n)}(b)⁻¹ - id‖ ≤ b_⋆/2 < 1` on
  `𝖻(𝒪)` (`exists_bondsDeviation_le`), below the radius of convergence, from which
  `‖B̃(b)‖ ≤ b_⋆` follows (`norm_bondLog_le_of_bondDeviation_le`).
* **`N_G`** is `N`.  `A(χ_N, U)` is the action of the plaquettes based in `N` (`regionAction` with
  the weight `1`), `tr B̃(b)²` the normalised trace `ntr`.

## References

* Core, `lem:deviation-test-action` and its proof, `eq:deviation-a-star`, `eq:deviation-radius`,
  `lem:block-bond-comparison`, `def:step-weights`(i), `def:step-setting`(ii), (iii),
  `thm:unit-lattice`(i), `lem:localised-background`, `lem:old-tests`(iii).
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

namespace HistoryTests

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {Q : LocalisedBackgroundConstants} {a : ℝ} {P Q' : Finset (C.s (n + 1) hk).Idx}
  {c : (C.s (n + 1) hk).Idx} {Vn : GField G (C.cellNum n)}
  {D : DomainSeq C.toScales C.eM C.eM_le_mT 27} {V' : Data G C.toScales}
  {U' : SupportField G (univ : Finset (Site C.size))}
  {𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27}

/-! ### The coordinates, the expansion of the action and the plaquettes outside `N` -/

variable (hr : G.IsLogRadius r) (hG : G.LieInput)

/-- **The coordinates** (Core, the proof of `lem:deviation-test-action`, "The coordinates"): there
is a number `η₀ > 0` (that of `lem:block-bond-comparison`) such that if
`2400 √N L² B₃ ε'' ≤ η₀`, then `‖V_n(b) V^{(n)}(b)⁻¹ - id‖ ≤ b_⋆/2` on the bonds of `𝖻(𝒪)`: by
`lem:block-bond-comparison` with `η = 2 √N B₃ ε''` and `η' = ε_n`,
`‖V_n(b) V^{(n)}(b)⁻¹ - id‖ ≤ 4 ε_n + 2800 √N L² B₃ ε'' ≤ b_⋆/2`.  Since `b_⋆ ≤ 1`, the series
`B̃(b) = (1/i) log(V_n(b) V^{(n)}(b)⁻¹)` (`bondLog`) is then a genuine logarithm, with
`‖B̃(b)‖ ≤ b_⋆` (`exists_norm_bondLog_le`). -/
theorem exists_bondsDeviation_le :
    ∃ η₀ > 0, ∀ {K : MinimiserConstants G r L} {C : CubeSystem} {H : HistoryTests C G} {eMc n : ℕ}
      {ℓ : Label C n} {hk : n < C.k} {Q : LocalisedBackgroundConstants} {a : ℝ}
      {P Q' : Finset (C.s (n + 1) hk).Idx} {c : (C.s (n + 1) hk).Idx}
      {Vn : GField G (C.cellNum n)} {D : DomainSeq C.toScales C.eM C.eM_le_mT 27}
      {V' : Data G C.toScales} {U' : SupportField G (univ : Finset (Site C.size))}
      {𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27},
      H.DeviationTestSetting ℓ K hr hG eMc Q a P Q' c Vn D V' U' → IsDeviationSeq K D 𝒮 c →
      DeviationExplicitConstants K Q a →
      2400 * Real.sqrt N * (L : ℝ) ^ 2 * K.B₃ * deviationEps L K.B₃ a ≤ η₀ →
      bondsDeviation (C.bondsMeeting n hk.le (deviationDomain hk c)) Vn
          (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) ≤
        ENNReal.ofReal (deviationBStar N L K.B₃ a / 2) := by
  obtain ⟨η₀, hη₀, hcomp⟩ := exists_norm_mul_inv_sub_one_le_of_stepAverage_eq hr hG
  refine ⟨η₀, hη₀, fun {K C H eMc n ℓ hk Q a P Q' c Vn D V' U' 𝒮} hS h𝒮 ha hη ↦
    bondsDeviation_le_iff.2 fun b hb ↦ ?_⟩
  obtain ⟨c', h₁, h₂, havg, hp, hp', ht, ht'⟩ := hS.blockBounds ha h𝒮 b hb
  have hL : (C.L : ℝ) = L := by exact_mod_cast hS.minimiserSetting.L_eq
  have hB := K.B₃_pos
  have hε'' := deviationEps_nonneg (L := L) hB.le ha.pos.le
  have hN : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  -- `lem:block-bond-comparison` with `η = 2 √N B₃ ε''` and `η' = ε_n`
  have hdev := hcomp C.toScales H.𝔱 (Or.inr hS.𝔱_eq) n hk c' Vn _ _ _
    (by rw [hL]; linarith) havg hp hp' ht ht' b.1 b.2 h₁ h₂
  have h4 := hS.four_mul_ε_le
  have : 100 * (L : ℝ) ^ 2 * K.B₃ * deviationEps L K.B₃ a ≤
      100 * Real.sqrt N * (L : ℝ) ^ 2 * K.B₃ * deviationEps L K.B₃ a := by
    have : 0 ≤ 100 * (L : ℝ) ^ 2 * K.B₃ * deviationEps L K.B₃ a := by positivity
    nlinarith
  -- `‖V_n(b) V^{(n)}(b)⁻¹ - id‖ ≤ 4 ε_n + 2800 √N L² B₃ ε'' ≤ b_⋆ / 2`
  rw [bondDeviation_le_ofReal_iff (div_nonneg ha.bStar_nonneg zero_le_two)]
  rw [deviationBStar, hL] at *
  nlinarith

/-- **The size of the coordinates** (Core, the proof of `lem:deviation-test-action`, "The
coordinates"): with the number `η₀` of `exists_bondsDeviation_le`, `‖B̃(b)‖ ≤ b_⋆` on the bonds of
`𝖻(𝒪)`, `B̃(b)` the logarithm of `V_n(b) V^{(n)}(b)⁻¹` (`lem:logarithm`). -/
theorem exists_norm_bondLog_le :
    ∃ η₀ > 0, ∀ {K : MinimiserConstants G r L} {C : CubeSystem} {H : HistoryTests C G} {eMc n : ℕ}
      {ℓ : Label C n} {hk : n < C.k} {Q : LocalisedBackgroundConstants} {a : ℝ}
      {P Q' : Finset (C.s (n + 1) hk).Idx} {c : (C.s (n + 1) hk).Idx}
      {Vn : GField G (C.cellNum n)} {D : DomainSeq C.toScales C.eM C.eM_le_mT 27}
      {V' : Data G C.toScales} {U' : SupportField G (univ : Finset (Site C.size))}
      {𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27},
      H.DeviationTestSetting ℓ K hr hG eMc Q a P Q' c Vn D V' U' → IsDeviationSeq K D 𝒮 c →
      DeviationExplicitConstants K Q a →
      2400 * Real.sqrt N * (L : ℝ) ^ 2 * K.B₃ * deviationEps L K.B₃ a ≤ η₀ →
      ∀ b ∈ C.bondsMeeting n hk.le (deviationDomain hk c),
        ‖bondLog Vn (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) b‖ ≤
          deviationBStar N L K.B₃ a := by
  obtain ⟨η₀, hη₀, hcl⟩ := exists_bondsDeviation_le hr hG
  exact ⟨η₀, hη₀, fun hS h𝒮 ha hη b hb ↦ norm_bondLog_le_of_bondDeviation_le
    ha.bStar_nonneg ha.bStar_le_one
    ((bondDeviation_le_bondsDeviation hb).trans (hcl hS h𝒮 ha hη))⟩

/-! ### `lem:deviation-test-action` -/

/-- **`lem:deviation-test-action`** (Core): there is a number `γ₀ > 0` (that of
`thm:unit-lattice`(i)) and, for the numbers `K` of the minimiser and `Q` of
`lem:localised-background` with the rate `Q.δ₂` at most the rate `Kd.δ₂` of numbers `Kd` of
`thm:background-field` with a block size `M'_c` (`IsTorusBackgroundField`), a number `C₄ ≥ 0` and,
for every block size `M = L^{eM} ≥ M_c, M'_c`, `M_c` depending on `L` and `G` only
(`def:block-size`), thresholds `T`
(`eq:deviation-a-star`), such that for every `a = a_⋆` with the conditions
`DeviationActionConstants K Q T a`, in the setting of the lemma with the block size `M`
(`DeviationTestSetting`: a term of a step, a cube `□' ∈ 𝖰` at which the deviation test fails,
and a configuration `U` with the data regular with the constant `2a`),
`A(χ_N, U) + 𝐆(𝖯_N, V_n) ≥ γ₀ ϑ_n² / (8 N_G)`, `N` the neighbourhood of `𝖻(𝒪)` of the radius `r_𝖰`
(`eq:deviation-radius`) and `𝖯_N` the points of `𝖯¹ \ Ω_{n+1}` in `N`.  That `N` lies within the
`ℓ¹`-distance `(r_𝖰 + 4) a_n` of `𝒪` is `DomainSeq.exists_d1_le_of_mem_deviationNbhd`.

The proof follows the Core's: the sequence `𝒮` of the cube (`exists_isDeviationSeq`), the
coordinates (`exists_bondsDeviation_le`, from `lem:block-bond-comparison`), the size of `B̃`
(`sq_vartheta_div_lt`), `eq:deviation-lower` (`exists_mul_deviationSq_le`), the plaquettes
outside `N` (`exists_abs_regionAction_compl_sub_le`) and `𝖯_𝒪 ⊂ 𝖯_N` (`cubeGaugePoints_subset`),
with the nonnegativity of the actions and of the summands of `𝐆`, and the choice of `r_𝖰`
(`mul_exp_neg_deviationRadius_le`).

The Core's single rate `δ₂` is the rate of `thm:background-field`, which `lem:localised-background`
uses too; here it is the field `Kd.δ₂` of the numbers `Kd` of `thm:background-field`, and the
statement takes the numbers `Q` with `Q.δ₂ ≤ Kd.δ₂` and keeps the radius `r_𝖰` at `Q.δ₂`.  At
`Q.δ₂ = Kd.δ₂` it is the Core's statement; for a larger `Q.δ₂` it does not follow, since the action
outside `N` decays only like the background field (`exists_abs_regionAction_compl_sub_le`).
Callers may lower the rate of their numbers `Q` (`IsLocalisedBackgroundConstants.withδ₂`), and
numbers `Kd` exist for every bound on their rate (`MinimiserConstants.exists_isBackgroundFieldOn`).
-/
theorem exists_mul_sq_le_regionAction_add_gaugeFixingFunction [ConnectedSpace G.carrier]
    (hL : 28 ≤ L) :
    ∃ γ₀ > 0, ∃ Mc : ℕ, ∀ (βb : ℝ) (Kd : BackgroundFieldNumbers) (Mc' : ℕ),
      Kd.IsTorusBackgroundField hG L βb Mc' → ∀ (K : MinimiserConstants G r L)
      (Q : LocalisedBackgroundConstants), Q.δ₂ ≤ Kd.δ₂ →
      ∃ C₄, 0 ≤ C₄ ∧ ∀ eM : ℕ, Mc ≤ L ^ eM → Mc' ≤ L ^ eM → ∃ T : DeviationThresholds,
      ∀ a, DeviationActionConstants K Q T a →
      ∀ {C : CubeSystem} {H : HistoryTests C G} {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k}
      {P Q' : Finset (C.s (n + 1) hk).Idx} {c : (C.s (n + 1) hk).Idx}
      {Vn : GField G (C.cellNum n)} {D : DomainSeq C.toScales C.eM C.eM_le_mT 27}
      {V' : Data G C.toScales} {U' : SupportField G (univ : Finset (Site C.size))}, C.eM = eM →
      H.DeviationTestSetting ℓ K hr hG eMc Q a P Q' c Vn D V' U' →
      γ₀ / (8 * N) * (H.ϑ n).toReal ^ 2 ≤
        regionAction 1 (plaquettesBasedIn (D.deviationNbhd n hk.le
            (C.bondsMeeting n hk.le (deviationDomain hk c))
            (deviationRadius N Q.δ₂ C₄ γ₀ (deviationBondCount L C.M (C.R (n + 1)))
              (deviationBStar N L K.B₃ a) (H.ϑ n).toReal)))
          (U'.extend V'.background).toConfig +
        H.𝔱.gaugeFixingFunction n hk (gaugePointsIn ℓ hk P Q' (D.deviationNbhd n hk.le
            (C.bondsMeeting n hk.le (deviationDomain hk c))
            (deviationRadius N Q.δ₂ C₄ γ₀ (deviationBondCount L C.M (C.R (n + 1)))
              (deviationBStar N L K.B₃ a) (H.ϑ n).toReal))) Vn := by
  obtain ⟨η₀, hη₀, hcoord⟩ := exists_bondsDeviation_le hr hG
  obtain ⟨γ₀, hγ₀, Mc₁, hlow⟩ := exists_mul_deviationSq_le hr hG hL
  obtain ⟨M₀, hout⟩ := exists_abs_regionAction_compl_sub_le (L := L) hr hG
  refine ⟨γ₀, hγ₀, max Mc₁ M₀, fun βb Kd Mc₂ hKd K Q hQ ↦ ?_⟩
  obtain ⟨C₄, hC₄, bOuter, hbO, hout⟩ := hout βb Kd Mc₂ hKd K Q hQ
  refine ⟨C₄, hC₄, fun eM hM hM' ↦ ?_⟩
  obtain ⟨bLower, hbL, hlow⟩ := hlow K Q eM ((le_max_left _ _).trans hM)
  refine ⟨⟨η₀, bLower, bOuter, hη₀, hbL, hbO⟩,
    fun a ha {C H eMc n ℓ hk P Q' c Vn D V' U'} heM hS ↦ ?_⟩
  set ρ := deviationRadius N Q.δ₂ C₄ γ₀ (deviationBondCount L C.M (C.R (n + 1)))
    (deviationBStar N L K.B₃ a) (H.ϑ n).toReal with hρ
  set X := D.deviationNbhd n hk.le (C.bondsMeeting n hk.le (deviationDomain hk c)) ρ
  obtain ⟨𝒮, h𝒮⟩ := hS.exists_isDeviationSeq
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hcl := hcoord hS h𝒮 ha.toDeviationExplicitConstants ha.blockBond
  have hlo := hlow heM hS h𝒮 ha.toDeviationExplicitConstants ha.bStar_le_lower hcl
  have hCM : C.M = L ^ eM := by rw [CubeSystem.M, hS.fits.L_eq, heM]
  have hM₀ : M₀ ≤ C.M := hCM ▸ (le_max_right _ _).trans hM
  have hM₂ : Mc₂ ≤ C.M := hCM ▸ hM'
  have hou := (le_abs_self _).trans
    (hout hM₀ hM₂ hS h𝒮 ha.toDeviationExplicitConstants ha.bStar_le_outer hcl ρ)
  have hsz := hS.sq_vartheta_div_lt ha.toDeviationExplicitConstants h𝒮 hcl
  have hsplit (V : GField G C.size) := regionAction_plaquettesBasedIn_add_compl X 1 V.toConfig
  have hÃ : 0 ≤ regionAction 1 (plaquettesBasedIn X)
      (H.deviationBackground hr hG K 𝒮 (U'.extend V'.background)).toConfig :=
    regionAction_nonneg (fun _ _ ↦ zero_le_one) (GField.isGaugeField_toConfig _)
  have hA : 0 ≤ regionAction 1 (plaquettesBasedIn X) (U'.extend V'.background).toConfig :=
    regionAction_nonneg (fun _ _ ↦ zero_le_one) (GField.isGaugeField_toConfig _)
  have hρ₀ : 0 < ρ := zero_lt_one.trans_le (one_le_deviationRadius _ _ _ _ _ _ _)
  have hGF := H.𝔱.gaugeFixingFunction_mono n hk (hS.cubeGaugePoints_subset hρ₀) Vn
  have hGF₀ := H.𝔱.gaugeFixingFunction_nonneg n hk (gaugePointsIn ℓ hk P Q' X) Vn
  rcases (ENNReal.toReal_nonneg (a := H.ϑ n)).eq_or_lt with hϑ | hϑ
  · rw [← hϑ]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    linarith
  -- the choice of `r_𝖰`
  have hrad := mul_exp_neg_deviationRadius_le (N := N) (bStar := deviationBStar N L K.B₃ a)
    Q.δ₂_pos hγ₀ hϑ (mul_nonneg hC₄ (Nat.cast_nonneg (deviationBondCount L C.M (C.R (n + 1)))))
  have hβ : γ₀ / 4 * ((H.ϑ n).toReal ^ 2 / N) ≤
      γ₀ / 4 * deviationSq c Vn (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) :=
    mul_le_mul_of_nonneg_left hsz.le (by positivity)
  have heq : γ₀ / 4 * ((H.ϑ n).toReal ^ 2 / N) = 2 * (γ₀ * (H.ϑ n).toReal ^ 2 / (8 * N)) := by
    field_simp
    ring
  have heq' : γ₀ / (8 * N) * (H.ϑ n).toReal ^ 2 = γ₀ * (H.ϑ n).toReal ^ 2 / (8 * N) := by ring
  rw [← hsplit, ← hsplit] at hlo
  linarith

end HistoryTests

end WilsonLoop

end CoreLean
