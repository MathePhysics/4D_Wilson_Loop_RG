module

public import CoreLean.WilsonLoop.Proof.SummedHistoryIntegral
public import CoreLean.WilsonLoop.Proof.SummedLoopVersion
public import CoreLean.WilsonLoop.Proof.PairPhysicalMeasure
import CoreLean.WilsonLoop.Proof.RegroupKeyMeasure
import CoreLean.WilsonLoop.Proof.HistoryTermBound

/-!
# The conditional word on the physical variables of a history

In [WL] `sec:cauchy-proof` each run is rescaled before comparison. We work with one
run and the history keys of [WL] `eq:history-quantities`, Supplement `def:matched-terms`(iii).

## Main results

* `exists_weightedPushforward_historyStoppingTerms_of_summed` presents a rescaled term
  when the normalised summed word factors almost everywhere through the given map.
* `exists_weightedPushforward_historyStoppingTerms_of_observables` constructs a bounded
  conditional version for any measurable family of observables. Its normalisation gives
  the word in the presentation for every rescaling and every key.
* `map_regroupInsertion_historyStoppingTerms` identifies the image with the scaled key measure.
* `exists_weightedPushforward_historyStoppingTerms_of_termBound` transfers the history bound
  to the normalised conditional word on the support of each key.

## Implementation notes

The assumed summed relation tests the carried loop only against constants at each key.
We condition the summed word on the observables and then forget the observables to recover
the numerator. The pullback identity holds pointwise for this new version. No identification
of the two runs' versions or bound on their difference follows from the construction.

For the ensemble along a run, `totalMass_historyDensity_ne_top` and
`ChainRunSetting.norm_ensembleLoop_le_one` supply `hf` and `hb`.
`ChainRunSetting.IsSummedEndpointFamily.isSummedLoop_history_const` supplies the summed
relation given a summed endpoint family.

## References

* Supplement `prop:ensemble-operation`(ii), `def:matched-terms`(ii), `lem:matched-terms`,
  `prop:dressed-loops-two-runs`.
* [WL] `eq:term-integral`, `eq:term-expectation`, `thm:stopping-identity`, `eq:three-piece`,
  `sec:cauchy-proof`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

variable {N L : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (W : GField G (S.cubeSystem.cellNum 0) → ℂ)
  (hW : Measurable W) (n : ℕ) (hn : n ≤ S.k) (κ : ℂ)
  (hf : (S.historyDensity 𝔇 β x n hn).totalMass ≠ ∞)
  (hb : ∃ B, ∀ i y, ‖S.carriedLoop 𝔇 β x W hW n hn i y‖ ≤ B)
  (D : S.StoppingTermsData 𝔇 β x W hW n hn κ)

local notation "ρₙ" => S.historyDensity 𝔇 β x n hn
local notation "𝔈ₙ" => DensityExpansion.toTermExpansion (Density.toDensityExpansion ρₙ)
local notation "Fₙ" => Density.historyKeyOf ρₙ hn (S.descentRegions 𝔇 β x n hn)
local notation "Tₕ" => S.historyStoppingTerms 𝔇 β x W hW n hn κ hf hb D

local instance : Countable ((ρₙ).historyKeys hn (S.descentRegions 𝔇 β x n hn)) :=
  (ρₙ).countableHistoryKeys hn (S.descentRegions 𝔇 β x n hn)

/-- A word on the physical space whose pullback agrees almost everywhere with the regrouped
`V / κ` gives the numerator of [WL] `thm:stopping-identity`, even at keys of mass zero.
The map and density factors are retained for `StoppingTerms.PairPresentation.ofWeightedPushforward`.

The summed relation is assumed here (expected from Supplement `prop:ensemble-operation`(ii)).
The measurable change of variables, density identity and factorisation of the word are
assumed here for the chosen key (Supplement `lem:matched-terms`, [WL] `eq:three-piece`
and `sec:cauchy-proof`). -/
theorem exists_weightedPushforward_historyStoppingTerms_of_summed
    {V : ∀ i, ((𝔈ₙ).term i).Field → ℂ}
    (hs : (𝔈ₙ).IsSummedLoop Fₙ (fun _ _ ↦ ()) (S.carriedLoop 𝔇 β x W hW n hn) V)
    (c : ℝ≥0) (hc : c ≠ 0) (k : (Tₕ).expansion.Index)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (φ : (((Tₕ).smulMeasure c hc).expansion.term k).Field → Ω)
    (test rest : Ω → ℝ) (word : Ω → ℂ)
    (ht : 0 ≤ᵐ[μ] test) (hr : 0 ≤ᵐ[μ] rest)
    (hm : AEMeasurable (fun z ↦ test z * rest z) μ)
    (hφ : AEMeasurable φ (((Tₕ).smulMeasure c hc).expansion.term k).weighted)
    (hmap : (((Tₕ).smulMeasure c hc).expansion.term k).weighted.map φ =
      μ.withDensity (fun z ↦ ENNReal.ofReal (test z * rest z)))
    (hw : AEStronglyMeasurable word
      ((((Tₕ).smulMeasure c hc).expansion.term k).weighted.map φ))
    (he : word ∘ φ =ᵐ[(((Tₕ).smulMeasure c hc).expansion.term k).weighted]
      (𝔈ₙ).regroupInsertion Fₙ (fun i y ↦ V i y / κ) k) :
    ∃ p : ((Tₕ).smulMeasure c hc).WeightedPushforward k μ,
      p.φ = φ ∧ p.test = test ∧ p.rest = rest ∧ p.word = word := by
  obtain ⟨hint, hnum⟩ := S.termNumerator_historyStoppingTerms_eq_integral_of_summed
    𝔇 β x W hW n hn κ hf hb D hs c hc k
  exact ⟨{
    φ := φ
    test := test
    rest := rest
    word := word
    test_nonneg := ht
    rest_nonneg := hr
    aemeasurable_density := hm
    aemeasurable_map := hφ
    map_eq := hmap
    aestronglyMeasurable_word := hw
    integrable_word_comp := hint.congr he.symm
    numerator_eq := hnum.trans (integral_congr_ae he.symm)
  }, rfl, rfl, rfl, rfl⟩

/-- Condition the summed word `V` on the history key and observables, preserving the bound
`B` everywhere. The same `g` works for every rescaling, before division by `κ` in the
presentation of [WL] `eq:term-expectation`.

The summed relation and bound on `V` are assumed here (expected from Supplement
`prop:ensemble-operation`(ii) for the dressed ensemble). For physical observables their
measurability and the factorisation of the image measure are assumed here (expected from
Supplement `def:matched-terms`(ii), `lem:matched-terms` and [WL] `eq:three-piece`).
The comparison on common support in Supplement `prop:dressed-loops-two-runs` is separate. -/
theorem exists_weightedPushforward_historyStoppingTerms_of_observables
    {V : ∀ i, ((𝔈ₙ).term i).Field → ℂ}
    (hs : (𝔈ₙ).IsSummedLoop Fₙ (fun _ _ ↦ ()) (S.carriedLoop 𝔇 β x W hW n hn) V)
    {B : ℝ} (hB : 0 ≤ B) (hbV : ∀ i y, ‖V i y‖ ≤ B)
    {Ω : Type} [MeasurableSpace Ω] (obs : ∀ i, ((𝔈ₙ).term i).Field → Ω)
    (hobs : ∀ i, Measurable (obs i)) :
    ∃ g : (Tₕ).expansion.Index → Ω → ℂ, TermExpansion.IsKeyTest g ∧
      (∀ k z, ‖g k z‖ ≤ B) ∧
      (𝔈ₙ).IsSummedLoop Fₙ obs V (fun i y ↦ g (Fₙ i) (obs i y)) ∧
      ∀ (c : ℝ≥0) (hc : c ≠ 0) (k : (Tₕ).expansion.Index)
        (μ : Measure Ω) (test rest : Ω → ℝ),
        0 ≤ᵐ[μ] test → 0 ≤ᵐ[μ] rest → AEMeasurable (fun z ↦ test z * rest z) μ →
        (((Tₕ).smulMeasure c hc).expansion.term k).weighted.map
          ((𝔈ₙ).regroupInsertion Fₙ obs k) =
            μ.withDensity (fun z ↦ ENNReal.ofReal (test z * rest z)) →
        ∃ p : ((Tₕ).smulMeasure c hc).WeightedPushforward k μ,
          p.φ = (𝔈ₙ).regroupInsertion Fₙ obs k ∧ p.test = test ∧ p.rest = rest ∧
            p.word = fun z ↦ g k z / κ := by
  obtain ⟨g, hg, hgb, -, hsum⟩ := (𝔈ₙ).exists_isSummedLoop_factorsThrough_of_norm_le
    ((𝔈ₙ).mass_ne_top hf) Fₙ hobs hs.measurable hB hbV
  refine ⟨g, hg, hgb, hsum, ?_⟩
  -- Forget the observables only after conditioning on them.
  have hconst := hs.trans (hsum.coarsen (o := fun _ ↦ ()) (fun _ _ h ↦ h) measurable_const)
  intro c hc k μ test rest ht hr hm hmap
  refine S.exists_weightedPushforward_historyStoppingTerms_of_summed
    𝔇 β x W hW n hn κ hf hb D hconst c hc k μ ((𝔈ₙ).regroupInsertion Fₙ obs k)
    test rest (fun z ↦ g k z / κ) ht hr hm
    ((𝔈ₙ).measurable_regroupInsertion Fₙ hobs k).aemeasurable hmap
    ((hg k).1.div_const κ).aestronglyMeasurable ?_
  apply ae_of_all
  rintro ⟨⟨i, hi⟩, y⟩
  exact congrArg (fun j ↦ g j (obs i y) / κ) hi.symm

/-- The image of a rescaled history term under the observables is the scaled measure of
its key ([WL] `sec:cauchy-proof`). Identifying this measure with the physical density of
`eq:three-piece` is a separate step. -/
theorem map_regroupInsertion_historyStoppingTerms
    {Ω : Type} [MeasurableSpace Ω] {obs : ∀ i, ((𝔈ₙ).term i).Field → Ω}
    (hobs : ∀ i, Measurable (obs i)) (c : ℝ≥0) (hc : c ≠ 0) (k : (Tₕ).expansion.Index) :
    (((Tₕ).smulMeasure c hc).expansion.term k).weighted.map ((𝔈ₙ).regroupInsertion Fₙ obs k) =
      (c : ℝ≥0∞) • (𝔈ₙ).keyMeasure Fₙ obs k := by
  have hμ : (((Tₕ).smulMeasure c hc).expansion.term k).weighted =
      (c : ℝ≥0∞) • (((𝔈ₙ).regroup Fₙ).term k).weighted :=
    ExpansionTerm.weighted_smulMeasure c _
  exact (congrArg (Measure.map _) hμ).trans
    (TermExpansion.map_regroupInsertion_smul_weighted_eq_smul_keyMeasure hobs _ k)

local notation "Hₙ" => S.descentHistory 𝔇 β x W hW n hn κ hf hb D

/-- The normalised conditional word satisfies the bound of [WL] `lem:term-bound` almost
everywhere for each key and, in the presentation of `sec:cauchy-proof`, almost everywhere
where this run's tested density is nonzero.

The summed relation is assumed here (expected from Supplement `prop:ensemble-operation`(ii)),
as is the bound on `V / κ` on each term's support (expected from [WL] `lem:term-bound`).
For physical variables we assume measurable observables (Supplement `def:matched-terms`(ii))
and the density identity for the scaled key measure (Supplement `lem:matched-terms`, [WL]
`eq:three-piece`). The image formula alone does not prove that identity. The conditional
version of `V / κ` is not identified here with the explicit ensemble quotient. -/
theorem exists_weightedPushforward_historyStoppingTerms_of_termBound
    {V : ∀ i, ((𝔈ₙ).term i).Field → ℂ}
    (hs : (𝔈ₙ).IsSummedLoop Fₙ (fun _ _ ↦ ()) (S.carriedLoop 𝔇 β x W hW n hn) V)
    {b Cw : ℝ} (hb₀ : 0 ≤ b)
    (hterm : ∀ i y, ((𝔈ₙ).term i).integrand y ≠ 0 →
      ‖V i y / κ‖ ≤ b * Real.exp (Cw * (S.descentRegions 𝔇 β x n hn i).historyVolume .univ))
    {Ω : Type} [MeasurableSpace Ω] (obs : ∀ i, ((𝔈ₙ).term i).Field → Ω)
    (hobs : ∀ i, Measurable (obs i)) :
    ∃ w : (Tₕ).expansion.Index → Ω → ℂ, TermExpansion.IsKeyTest w ∧
      (𝔈ₙ).IsSummedLoop Fₙ obs (fun i y ↦ V i y / κ) (fun i y ↦ w (Fₙ i) (obs i y)) ∧
      (∀ k, ∀ᵐ z ∂(𝔈ₙ).keyMeasure Fₙ obs k, ‖w k z‖ ≤ b * (Hₙ).historyWeight Cw k) ∧
      ∀ (c : ℝ≥0) (hc : c ≠ 0) (k : (Tₕ).expansion.Index)
        (μ : Measure Ω) (test rest : Ω → ℝ),
        0 ≤ᵐ[μ] test → 0 ≤ᵐ[μ] rest → AEMeasurable (fun z ↦ test z * rest z) μ →
        (c : ℝ≥0∞) • (𝔈ₙ).keyMeasure Fₙ obs k =
          μ.withDensity (fun z ↦ ENNReal.ofReal (test z * rest z)) →
        ∃ p : ((Tₕ).smulMeasure c hc).WeightedPushforward k μ,
          p.φ = (𝔈ₙ).regroupInsertion Fₙ obs k ∧ p.test = test ∧ p.rest = rest ∧
          p.word = w k ∧
          ∀ᵐ z ∂μ, p.test z * p.rest z ≠ 0 → ‖p.word z‖ ≤ b * (Hₙ).historyWeight Cw k := by
  obtain ⟨B, hB⟩ := hs.exists_norm_le
  obtain ⟨g, hg, hgb, hsum, hp⟩ :=
    S.exists_weightedPushforward_historyStoppingTerms_of_observables 𝔇 β x W hW n hn κ hf hb D
      hs (le_max_left 0 B) (fun i y ↦ (hB i y).trans (le_max_right _ _)) obs hobs
  let w := fun k z ↦ g k z / κ
  have hw : TermExpansion.IsKeyTest w := fun k ↦
    ⟨(hg k).1.div_const κ, max 0 B / ‖κ‖, fun z ↦ by
      simpa only [w, norm_div] using div_le_div_of_nonneg_right (hgb k z) (norm_nonneg κ)⟩
  have hkey (k : (Tₕ).expansion.Index) :
      ∀ᵐ z ∂(𝔈ₙ).keyMeasure Fₙ obs k, ‖w k z‖ ≤ b * (Hₙ).historyWeight Cw k := by
    refine TermExpansion.IsSummedLoop.ae_norm_le_of_factorsThrough ((𝔈ₙ).mass_ne_top hf)
      hobs (fun i ↦ (hs.measurable i).div_const κ) hw (hsum.div_const κ) k
      (mul_nonneg hb₀ ((Hₙ).historyWeight_pos Cw k).le) ?_
    intro i hi
    refine ExpansionTerm.ae_weighted_of_integrand_ne_zero fun y hy ↦ ?_
    exact (hterm i y hy).trans_eq (congrArg (b * ·)
      (S.prod_exp_volume_descentHistory 𝔇 β x W hW κ hf hb D hi Cw).symm)
  refine ⟨w, hw, hsum.div_const κ, hkey, ?_⟩
  intro c hc k μ test rest ht hr hm hd
  have hmap := S.map_regroupInsertion_historyStoppingTerms 𝔇 β x W hW n hn κ hf hb D hobs c hc k
  obtain ⟨p, hφ, htest, hrest, hword⟩ := hp c hc k μ test rest ht hr hm (hmap.trans hd)
  refine ⟨p, hφ, htest, hrest, hword, ?_⟩
  have hdens : ∀ᵐ z ∂μ.withDensity fun z ↦ ENNReal.ofReal (test z * rest z),
      ‖w k z‖ ≤ b * (Hₙ).historyWeight Cw k :=
    hd ▸ Measure.smul_absolutelyContinuous.ae_le (hkey k)
  rw [ae_withDensity_iff' hm.ennreal_ofReal] at hdens
  rw [htest, hrest, hword]
  filter_upwards [hdens, ht, hr] with z hz htz hrz hne
  exact hz (by simpa using (mul_nonneg htz hrz).lt_of_ne' hne)

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
