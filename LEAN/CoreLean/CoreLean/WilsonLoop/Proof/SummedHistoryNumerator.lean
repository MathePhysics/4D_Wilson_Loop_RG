module

public import CoreLean.WilsonLoop.Proof.HistoryKeyedTerms
public import CoreLean.WilsonLoop.Proof.StoppingTerms
public import CoreLean.WilsonLoop.Proof.SummedLoop

/-!
# The numerator of a history key from a summed loop

After an `𝐑`-operation the loop of a term is a quotient of two sums over the summed terms
(Supplement `S-prop:ensemble-operation`), and the bound of [WL] `eq:term-bound` is a bound of this
quotient, not of the loops of the separate terms. The expansions here keep the separate terms. If a
loop `W'` has the sums of `W` over the fibres of a key (`TermExpansion.IsSummedLoop`), then `W` and
`W'` have the same numerator `Z_j ⟨·⟩_j` on every fibre
(`TermExpansion.IsSummedLoop.mass_smul_expect_eq`), and a bound of `W'` on the support of the
terms bounds the numerator of `W`. Nothing is said about the size of `W` on a separate term.

## Main statements

* `ExpansionTerm.norm_mass_toReal_smul_expect_le`: the numerator of a term is at most its mass times
  a bound of the insertion on the support of the term.
* `TermExpansion.IsSummedLoop.norm_mass_smul_expect_le`: the numerator of `W` on a fibre is at most
  the mass of the fibre times a bound of `W'` which depends on the key only.
* `Density.norm_historyNumerator_le_of_summed`: this bound for the keys of label, birth and history
  volume, with the factors `e^{C_w P(X)}` of the surviving components.
* `ParameterConstants.TubeSetting.norm_termNumerator_historyStoppingTerms_le_of_summed`: the bound
  of the numerators of the stopping terms grouped by these keys.

## Implementation notes

* The numerators are not normalised by the total mass, as in [WL] `sec:cauchy-proof`. All statements
  hold also for a fibre which is empty or of mass `0`, where both sides are `0`.
* The bound of `W'` is assumed with the volumes of the histories from which the keys are formed. For
  the run these are the volumes by descent through the relics, which [WL] `eq:history-quantities`
  counts. They are at least the volumes of the labels, which can forget the past of a relic
  (`RegionHistory.historyVolume_le_of_dominates`).

## References

* [WL] `eq:term-integral`, `eq:term-expectation`, `thm:stopping-identity`, `eq:history-quantities`,
  `lem:term-bound`, `lem:old-component`, `sec:cauchy-proof`.
* Supplement `S-prop:ensemble-operation`, `S-def:matched-terms`(iii).
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace CoreLean.WilsonLoop

/-- **The numerator `Z_ℓ ⟨G⟩_ℓ` of a term** is at most `Z_ℓ c` if `‖G‖ ≤ c` where the integrand of
the term does not vanish ([WL] `eq:term-integral`, `eq:term-expectation`), for a term of finite
mass. -/
theorem ExpansionTerm.norm_mass_toReal_smul_expect_le {V E : Type*} [MeasurableSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {t : ExpansionTerm V} (h : t.mass ≠ ∞)
    {G : t.Field → E} {c : ℝ} (hG : ∀ y, t.integrand y ≠ 0 → ‖G y‖ ≤ c) :
    ‖t.mass.toReal • t.expect G‖ ≤ t.mass.toReal * c := by
  have := t.isFiniteMeasure_weighted h
  rw [t.mass_toReal_smul_expect h, mul_comm, ← t.weighted_apply_univ]
  exact norm_integral_le_of_norm_le_const (ae_weighted_of_integrand_ne_zero hG)

namespace TermExpansion

universe u v w

variable {V : Type v} [MeasurableSpace V] {𝔈 : TermExpansion.{u, v, u} V}
  {κ : Type w} [Countable κ] {Ω : Type*} [MeasurableSpace Ω]
  {k : 𝔈.Index → κ} {obs : ∀ i, (𝔈.term i).Field → Ω} {W W' : ∀ i, (𝔈.term i).Field → ℂ}

/-- **The numerator of a fibre from the summed loop** ([WL] `lem:term-bound` for the quotient of
Supplement `S-prop:ensemble-operation`): if `W'` has the sums of `W` over the fibres of `k`, and
`‖W'‖` is at most a number `F` of the key on the support of every term, then
`‖Z_j ⟨W⟩_j‖ ≤ Z_j F_j`. The loop `W` has to be measurable and bounded, but its bound does not
enter. That `W'` has these sums and this bound is assumed here. -/
theorem IsSummedLoop.norm_mass_smul_expect_le [Finite 𝔈.Index] (hfin : 𝔈.totalMass ≠ ∞)
    (hW : ∀ i, Measurable (W i)) (hb : ∃ B, ∀ i y, ‖W i y‖ ≤ B)
    (h : 𝔈.IsSummedLoop k obs W W') (F : κ → ℝ)
    (hs : ∀ i y, (𝔈.term i).integrand y ≠ 0 → ‖W' i y‖ ≤ F (k i)) (j : κ) :
    ‖((𝔈.regroup k).mass j).toReal •
      ((𝔈.regroup k).term j).expect (𝔈.regroupInsertion k W j)‖ ≤
        ((𝔈.regroup k).mass j).toReal * F j := by
  rw [← h.mass_smul_expect_eq hfin hW hb j]
  refine ExpansionTerm.norm_mass_toReal_smul_expect_le
    ((𝔈.regroup k).mass_ne_top (by rwa [totalMass_regroup]) j) ?_
  rintro ⟨⟨i, rfl⟩, y⟩ hy
  exact hs i y hy

end TermExpansion

namespace Density

variable {N n : ℕ} {G : GaugeGroup N} {C : CubeSystem} (ϱ : Density C G n)
  (hn : n ≤ C.k) (R : ϱ.Index → RegionHistory C n)

local notation "𝔈ₙ" => DensityExpansion.toTermExpansion (Density.toDensityExpansion ϱ)
local notation "Fₙ" => Density.historyKeyOf ϱ hn R

/-- **The numerator of a history key from a summed loop** ([WL] `lem:term-bound` with the volumes of
`eq:history-quantities`, for the keys of Supplement `S-def:matched-terms`(iii)): if `W'` has the
sums of `W` over the terms with the same label, births and history volumes, and satisfies on the
support of every term `i` the bound `e^B ∏_X e^{C_w P(X)}` with the volumes of its history `R i`
at the components of its label, then `‖Z_k ⟨W⟩_k‖ ≤ Z_k e^B ∏_X e^{C_w P_k(X)}` with the volumes of
the key. The histories `R` are arbitrary. The relation between `W` and `W'` (expected from
Supplement `S-prop:ensemble-operation`) and the bound of `W'` (expected from [WL] `lem:term-bound`
if `R` is the history by descent through the relics) are assumed here. -/
theorem norm_historyNumerator_le_of_summed [Finite ϱ.Index] (hfin : ϱ.totalMass ≠ ∞)
    {W W' : ∀ i, ((𝔈ₙ).term i).Field → ℂ} (hW : ∀ i, Measurable (W i))
    (hb : ∃ B, ∀ i y, ‖W i y‖ ≤ B) (hsum : (𝔈ₙ).IsSummedLoop Fₙ (fun _ _ ↦ ()) W W')
    {B Cw : ℝ}
    (hs : ∀ i y, ((𝔈ₙ).term i).integrand y ≠ 0 →
      ‖W' i y‖ ≤ Real.exp B * ∏ X : (ϱ.term i).label.largeComponents,
        Real.exp (Cw * (R i).historyVolume ((C.pi n hn).unionSites X.1)))
    (k : ϱ.historyKeys hn R) :
    ‖((ϱ.historyTerms hn R).mass k).toReal •
      ((ϱ.historyTerms hn R).term k).expect ((𝔈ₙ).regroupInsertion Fₙ W k)‖ ≤
        ((ϱ.historyTerms hn R).mass k).toReal *
          (Real.exp B * ∏ X : k.1.label.1.largeComponents, Real.exp (Cw * (k.1.counts X.1).volume)) :=
  hsum.norm_mass_smul_expect_le hfin hW hb
    (fun k ↦ Real.exp B * ∏ X : k.1.label.1.largeComponents, Real.exp (Cw * (k.1.counts X.1).volume))
    (fun i y hy ↦ (hs i y hy).trans_eq
      (congrArg (Real.exp B * ·) (ϱ.prod_exp_counts_historyKeyOf hn R i Cw).symm)) k

end Density

namespace ParameterConstants.TubeSetting

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}
  {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (W : GField G (S.cubeSystem.cellNum 0) → ℂ)
  (hW : Measurable W) (n : ℕ) (hn : n ≤ S.k) (κ : ℂ)
  (hfin : (S.historyDensity 𝔇 β x n hn).totalMass ≠ ∞)
  (hB : ∃ B, ∀ i y, ‖S.carriedLoop 𝔇 β x W hW n hn i y‖ ≤ B)
  (D : S.StoppingTermsData 𝔇 β x W hW n hn κ)

local notation "ρₙ" => historyDensity S 𝔇 β x n hn
local notation "𝔈ₙ" => DensityExpansion.toTermExpansion (Density.toDensityExpansion ρₙ)
local notation "Fₙ" => Density.historyKeyOf ρₙ hn (descentRegions S 𝔇 β x n hn)

/-- **The numerators of the stopping terms grouped by label, birth and history volume**
([WL] `lem:term-bound`, `sec:cauchy-proof`): let `W'` have the sums of the carried loop over the
fibres of the history key, and let `W' / κ` satisfy on the support of every term of the run the
bound `e^B ∏_X e^{C_w P(X)}`, with the components `X` of the label and their volumes `P(X)` by
descent through the relics (`descentRegions`). Then the numerator of every history key is at most
its mass times `e^B ∏_X e^{C_w P(X)}` with the volumes of the key.

Both properties of `W'` are assumed here: the sums are expected from Supplement
`S-prop:ensemble-operation`, the bound from [WL] `lem:term-bound`. The statement gives no bound of
the carried loop on a separate term of the run. -/
theorem norm_termNumerator_historyStoppingTerms_le_of_summed
    {W' : ∀ i, ((𝔈ₙ).term i).Field → ℂ}
    (hsum : (𝔈ₙ).IsSummedLoop Fₙ (fun _ _ ↦ ()) (S.carriedLoop 𝔇 β x W hW n hn) W')
    {B Cw : ℝ}
    (hs : ∀ i y, ((𝔈ₙ).term i).integrand y ≠ 0 →
      ‖W' i y / κ‖ ≤ Real.exp B * ∏ X : ((ρₙ).term i).label.largeComponents,
        Real.exp (Cw * (S.descentRegions 𝔇 β x n hn i).historyVolume
          ((S.cubeSystem.pi n hn).unionSites X.1)))
    (k : (ρₙ).historyKeys hn (S.descentRegions 𝔇 β x n hn)) :
    ‖(S.historyStoppingTerms 𝔇 β x W hW n hn κ hfin hB D).termNumerator k‖ ≤
      (S.historyStoppingTerms 𝔇 β x W hW n hn κ hfin hB D).mass k *
        (Real.exp B * (S.descentHistory 𝔇 β x W hW n hn κ hfin hB D).historyWeight Cw k) := by
  have hb : ∃ B, ∀ i y, ‖S.carriedLoop 𝔇 β x W hW n hn i y / κ‖ ≤ B := by
    obtain ⟨b, hb⟩ := hB
    exact ⟨b / ‖κ‖, fun i y ↦ by rw [norm_div]; gcongr; exact hb i y⟩
  simp only [StoppingTerms.termNumerator, ← Complex.real_smul]
  exact (ρₙ).norm_historyNumerator_le_of_summed hn (S.descentRegions 𝔇 β x n hn) hfin
    (fun i ↦ (S.measurable_carriedLoop 𝔇 β x W hW n hn i).div_const κ) hb (hsum.div_const κ)
    hs k

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
