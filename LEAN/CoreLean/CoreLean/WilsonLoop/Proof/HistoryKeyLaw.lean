module

public import CoreLean.WilsonLoop.Proof.HistoryKeyedTerms
public import CoreLean.WilsonLoop.Proof.JointLawMasses

/-!
# The mass and the numerator of a history key from a Core run

The stopping terms `TubeSetting.historyStoppingTerms` are built from the concrete history density.
Their masses and numerators are numbers of the joint law of the label, the marks and the fields,
so they can be read off any run of the Core with the same laws.

## Main definitions

* `TubeSetting.HistoryKeyIs`: a label with a history of regions has a given history key.

## Main statements

* `TermExpansion.SameKeyLaw.tsum_integral_eq`: equal laws of two loops give equal sums of their
  integrals over the terms selected by the key.
* `MarkedDensity.SameJointLaw.tsum_integral_eq_regions`: the same for terms selected by their label
  and their history of regions.
* `TubeSetting.mass_historyStoppingTerms_eq_of_hasJointLaws`: the mass of a history key.
* `TubeSetting.termNumerator_historyStoppingTerms_eq_of_sameJointLaw`: its numerator.

## Implementation notes

`TubeSetting.HasJointLaws` compares the laws of the loop `1` and gives the masses only. The
numerator needs the law of the carried loop, which is a hypothesis here.

## References

[WL] `eq:term-integral`, `eq:term-expectation`, `eq:history-quantities`, `thm:densities`,
`thm:stopping-identity`, `sec:cauchy-proof`; Supplement `prop:ensemble-operation`(ii),
`def:matched-terms`(iii).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CoreLean.WilsonLoop

/-- For finite expansions, equal laws give equal sums of the integrals of the loops over the terms
whose key satisfies `p` ([WL] `eq:term-expectation`). `SameKeyLaw.tsum_mass_eq` is the analogue
for the loop `1` and the masses. -/
theorem TermExpansion.SameKeyLaw.tsum_integral_eq
    {V V' κ Ω : Type*} [MeasurableSpace V] [MeasurableSpace V'] [MeasurableSpace Ω]
    {𝔈 : TermExpansion V} {𝔈' : TermExpansion V'} [Finite 𝔈.Index] [Finite 𝔈'.Index]
    {k : 𝔈.Index → κ} {k' : 𝔈'.Index → κ}
    {obs : ∀ i, (𝔈.term i).Field → Ω} {obs' : ∀ i, (𝔈'.term i).Field → Ω}
    {W : ∀ i, (𝔈.term i).Field → ℂ} {W' : ∀ i, (𝔈'.term i).Field → ℂ}
    (e : 𝔈.SameKeyLaw k obs W 𝔈' k' obs' W') (p : κ → Prop) :
    ∑' i : {i // p (k i)}, ∫ y, W i.1 y ∂(𝔈.term i.1).weighted =
      ∑' i : {i // p (k' i)}, ∫ y, W' i.1 y ∂(𝔈'.term i.1).weighted := by
  have he := e p (fun _ _ ↦ 1) fun _ ↦ ⟨measurable_const, 1, by simp⟩
  rw [tsum_eq_finsum (Set.toFinite _), tsum_eq_finsum (Set.toFinite _)]
  simpa only [keyIntegral, one_mul] using he

/-- Equal joint laws of two loops give equal sums of their integrals over the terms whose label and
history of regions satisfy `p`, if both histories are read from the step answers in the marks
([WL] `eq:term-expectation`, `eq:history-quantities`). -/
theorem MarkedDensity.SameJointLaw.tsum_integral_eq_regions {N n : ℕ} {G : GaugeGroup N}
    {C : CubeSystem} {hn : n ≤ C.k} {s s' : MarkedDensity C G n hn}
    [Finite s.density.Index] [Finite s'.density.Index]
    {W : ∀ i, (s.density.term i).Field → ℂ} {W' : ∀ i, (s'.density.term i).Field → ℂ}
    (h : s.SameJointLaw W s' W')
    {R : s.density.Index → RegionHistory C n} {R' : s'.density.Index → RegionHistory C n}
    (hr : ∀ i j, j ≤ n → (R i).Z j = CubeSystem.stepSites (s.marks i) j)
    (hr' : ∀ i j, j ≤ n → (R' i).Z j = CubeSystem.stepSites (s'.marks i) j)
    (p : Label C n × RegionHistory C n → Prop) :
    ∑' i : {i // p ((s.density.term i).label, R i)},
        ∫ y, W i.1 y ∂(s.density.term i.1).weighted =
      ∑' i : {i // p ((s'.density.term i).label, R' i)},
        ∫ y, W' i.1 y ∂(s'.density.term i.1).weighted := by
  have sum_eq (d : MarkedDensity C G n hn) (F : ∀ i, (d.density.term i).Field → ℂ)
      (H : d.density.Index → RegionHistory C n)
      (hH : ∀ i j, j ≤ n → (H i).Z j = CubeSystem.stepSites (d.marks i) j) :=
    (Equiv.subtypeEquivRight (d.exists_regionHistory_key_iff hH p)).tsum_eq
      fun i ↦ ∫ y, F i.1 y ∂(d.density.term i.1).weighted
  exact (sum_eq s W R hr).symm.trans <|
    (TermExpansion.SameKeyLaw.tsum_integral_eq h fun a ↦
      ∃ r : RegionHistory C n, (∀ j ≤ n, r.Z j = CubeSystem.stepSites a.2 j) ∧ p (a.1, r)).trans
      (sum_eq s' W' R' hr')

namespace ParameterConstants.TubeSetting

variable {N L : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (W : GField G (S.cubeSystem.cellNum 0) → ℂ)
  (hW : Measurable W) (n : ℕ) (hn : n ≤ S.k) (κ : ℂ)

/-- **A label with a history of regions has the history key `k`** of the concrete history density
([WL] `eq:history-quantities`): it is a label of that density, and its components have the births
and history volumes of `k`. The label and the history may be those of a term of another density. -/
def HistoryKeyIs
    (k : (S.historyDensity 𝔇 β x n hn).historyKeys hn (S.descentRegions 𝔇 β x n hn))
    (ℓ : Label S.cubeSystem n) (r : RegionHistory S.cubeSystem n) : Prop :=
  ∃ h : ℓ ∈ (S.historyDensity 𝔇 β x n hn).labels,
    (S.historyDensity 𝔇 β x n hn).historyKey hn ⟨ℓ, h⟩ r = k.1

/-- The label and the history by descent of a term of the concrete history density have the key `k`
if and only if the term is grouped under `k` ([WL] `eq:history-quantities`). -/
theorem historyKeyIs_iff
    (k : (S.historyDensity 𝔇 β x n hn).historyKeys hn (S.descentRegions 𝔇 β x n hn))
    (i : (S.historyDensity 𝔇 β x n hn).Index) :
    S.HistoryKeyIs 𝔇 β x n hn k ((S.historyDensity 𝔇 β x n hn).term i).label
        (S.descentRegions 𝔇 β x n hn i) ↔
      (S.historyDensity 𝔇 β x n hn).historyKeyOf hn (S.descentRegions 𝔇 β x n hn) i = k :=
  ⟨fun ⟨_, h⟩ ↦ Subtype.ext h,
    fun h ↦ ⟨((S.historyDensity 𝔇 β x n hn).labelOf i).2, congrArg Subtype.val h⟩⟩

variable (hfin : (S.historyDensity 𝔇 β x n hn).totalMass ≠ ∞)
  (hB : ∃ B, ∀ i y, ‖S.carriedLoop 𝔇 β x W hW n hn i y‖ ≤ B)
  (D : S.StoppingTermsData 𝔇 β x W hW n hn κ)

/-- **The mass of a history key from a Core run with the same joint laws** ([WL]
`eq:term-integral`, `eq:history-quantities`): the sum of the masses of the terms of the Core run
whose label and history by descent have that key. The joint laws are assumed here (expected from
[WL] `thm:densities`). -/
theorem mass_historyStoppingTerms_eq_of_hasJointLaws {R : S.HistoryRun G}
    (h : S.HasJointLaws 𝔇 β x R)
    (k : (S.historyDensity 𝔇 β x n hn).historyKeys hn (S.descentRegions 𝔇 β x n hn)) :
    (S.historyStoppingTerms 𝔇 β x W hW n hn κ hfin hB D).mass k =
      (∑' j : {j // S.HistoryKeyIs 𝔇 β x n hn k ((R.density n hn).density.term j).label
          (R.descentRegions n hn j)}, ((R.density n hn).density.term j.1).mass).toReal := by
  have hm := (h.sameHistoryMasses n hn hfin).tsum_mass_mul_eq
    (fun a ↦ S.HistoryKeyIs 𝔇 β x n hn k a.1 a.2) fun _ ↦ 1
  simp only [mul_one] at hm
  refine congrArg ENNReal.toReal (Eq.trans ?_ hm)
  exact (TermExpansion.mass_regroup _ _ k).trans
    ((Equiv.subtypeEquivRight (S.historyKeyIs_iff 𝔇 β x n hn k)).tsum_eq
      fun i ↦ ((S.historyDensity 𝔇 β x n hn).term i.1).mass).symm

/-- **The numerator of a history key from a Core run with the same joint law of the carried loop**
([WL] `eq:term-expectation`, `thm:stopping-identity`). The law of the carried loop is assumed here
(expected from Supplement `prop:ensemble-operation`(ii) along the Core run); it does not follow
from `HasJointLaws`, which compares the loop `1`. -/
theorem termNumerator_historyStoppingTerms_eq_of_sameJointLaw {R : S.HistoryRun G}
    {W' : ∀ j, ((R.density n hn).density.term j).Field → ℂ}
    (e : (S.markedHistory 𝔇 β x n hn).SameJointLaw (S.carriedLoop 𝔇 β x W hW n hn)
      (R.density n hn).toMarkedDensity W')
    (k : (S.historyDensity 𝔇 β x n hn).historyKeys hn (S.descentRegions 𝔇 β x n hn)) :
    (S.historyStoppingTerms 𝔇 β x W hW n hn κ hfin hB D).termNumerator k =
      ∑' j : {j // S.HistoryKeyIs 𝔇 β x n hn k ((R.density n hn).density.term j).label
          (R.descentRegions n hn j)},
        ∫ y, W' j.1 y / κ ∂((R.density n hn).density.term j.1).weighted := by
  have hraw := (S.hasSum_numerator_group 𝔇 β x W hW n hn κ hfin hB
    ((S.historyDensity 𝔇 β x n hn).historyKeyOf hn (S.descentRegions 𝔇 β x n hn)) k).tsum_eq
  have hlaw := e.tsum_integral_eq_regions (R := S.descentRegions 𝔇 β x n hn)
    (R' := R.descentRegions n hn)
    (fun i j hj ↦ (S.descentRegions_Z 𝔇 β x n hn i hj).trans
      (𝔇.stepSites_retainedMarks _ _ n hn i hj).symm)
    (fun i j hj ↦ R.run.descentRegions_Z_eq_stepSites_index n hn i j hj)
    fun a ↦ S.HistoryKeyIs 𝔇 β x n hn k a.1 a.2
  have hkey := (Equiv.subtypeEquivRight (S.historyKeyIs_iff 𝔇 β x n hn k)).tsum_eq
    fun i ↦ ∫ y, S.carriedLoop 𝔇 β x W hW n hn i.1 y
      ∂((S.historyDensity 𝔇 β x n hn).term i.1).weighted
  simp only [integral_div, tsum_div_const] at hraw ⊢
  simp only [StoppingTerms.termNumerator, ← Complex.real_smul]
  exact hraw.symm.trans (congrArg (· / κ) (hkey.symm.trans hlaw))

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
