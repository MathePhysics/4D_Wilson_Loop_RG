module

public import CoreLean.UnitInverseIV9
public import CoreLean.UnitFormIndex
public import CoreLean.UnitFormData
public import CoreLean.RetainedUnitLatticeFirstBound

@[expose] public section

/-! # `lem:unit-inverse-walks`: the bridges to the statement

* `restrS_eq`: the restriction `1_S` of the statement is `restrBonds` of the set `S = sBondSet S n Sb`;
* `qGam'_sub`: `𝔔'_Γ(□, r) ⊂ 𝔔_Γ(□, r)` for `R_W ∉ {0, R_X}` (`𝔔_Γ(□, R_W)` contains all the pairs);
* `sbond_index`: a cube `□ ∈ 𝒟` whose `□̃⁰` contains the first end of a bond of `S ⊂ 𝖻^*(𝒪)` has the index `n`;
* `sbond_row`: `Σ_{c' ∈ S}e^{-δ_Ud(c₋, c'₋)} ≤ 4c₁(½, 2δ_U)` (`eq:summation`, at most four bonds of `S` at a point). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet SFBounds
  RetainedUnit ConcretePairing MultiscaleAverages
open scoped Classical

variable {N : ℕ} [NeZero N]

/-- **`1_S = restrBonds S`.** -/
lemma restrS_eq (S : SeqDom) (n : ℕ) (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) :
    restrS (N := N) S n Sb = restrBonds (sBondSet S n Sb) := by
  ext1 f
  funext c
  rw [restrS_apply, restr_apply]
  simp only [sBondSet, Set.mem_setOf_eq]

omit [NeZero N] in
/-- **`𝔔'_Γ(□, r) ⊂ 𝔔_Γ(□, r)`** for `R_W ∉ {0, R_X}`. -/
lemma qGam'_sub {G : GaugeGroup N} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {RW RX n : ℕ}
    {ccube cE cGam cGam' : ℝ} (h0 : RW ≠ 0) (hX : RW ≠ RX) (q : Cube S hM hR) (r : ℕ) :
    QGam' (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' q r ⊆
      QGam (hM := hM) (hR := hR) G ccube cE RX cGam q r := by
  intro Φ h1
  unfold QGam' at h1
  by_cases hc : r = RW ∧ (q.1 : ℕ) = n
  · rw [hc.1]
    simp only [QGam, QY, h0, hX, if_false]
    exact Set.mem_univ _
  · rwa [if_neg hc] at h1

omit [NeZero N] in
/-- **A cube of `𝒟` meeting a bond of `S` in `□̃⁰` has the index `n`.** -/
lemma sbond_index (S : SeqDom) {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))}
    (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) (hR4 : 4 ≤ S.R)
    {Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))} (hSb : Sb ⊆ bStarO S n)
    (q : Cube (walkSeq S n mw hmw hC) hM hR) (hq : (toDomainsDirichlet _ hM hR hD).InD q)
    (c : LBond (walkSeq S n mw hmw hC)) (hc : c ∈ sBondSet S n Sb) (h0 : cm c ∈ enl q 0) : (q.1 : ℕ) = n := by
  obtain ⟨b, hb, hbc⟩ := hc
  exact index_eq_of_enl0 S hn mw hmw hC hD hR4 q hq c ⟨b, (hSb hb).1, hbc⟩ h0

/-- **The row sums over `S`**: `Σ_{c' ∈ S}e^{-δd(c₋, c'₋)} ≤ 4c₁(½, 2δ)` for `RM ≥ r₁(½, 2δ)`. -/
lemma sbond_row (S : SeqDom) (n : ℕ) (T : SeqDom) (hTS : LBond T = LBond (oldSeq S n))
    (hRM : T.L ≤ T.R * T.L ^ T.mM) (R : Set (LBond T)) (hRn : ∀ c ∈ R, c.1.1 = n) {δ : ℝ} (hδ : 0 < δ)
    (hr : (T.toContSeq).r1 (1 / 2) (2 * δ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)) (c : LBond T) (hc : c ∈ R) :
    ∑ c' ∈ Finset.univ.filter (· ∈ R), Real.exp (-(δ * T.dF (cm c) (cm c'))) ≤ 4 * (T.toContSeq).c1 (1 / 2) (2 * δ) := by
  have h := row_sum_le T R 4 (fiber_card_le_four T hRM R n hRn) (by norm_num : (0 : ℝ) < 1 / 2)
    (by positivity : 0 < 2 * δ) hr ⟨c, hc⟩
  have e : ∑ c' ∈ Finset.univ.filter (· ∈ R), Real.exp (-(δ * T.dF (cm c) (cm c'))) =
      ∑ c' : R, Real.exp (-(1 / 2 * (2 * δ)) * dB T (layerInitialCenter c) (layerInitialCenter c'.1)) := by
    rw [Finset.sum_subtype (Finset.univ.filter (· ∈ R)) (p := (· ∈ R)) (fun x => by simp)
      (fun c' => Real.exp (-(δ * T.dF (cm c) (cm c'))))]
    refine Finset.sum_congr rfl fun c' _ => ?_
    unfold dB
    rw [layerInitialCenter_val T hRM, layerInitialCenter_val T hRM]
    congr 1
    ring
  rw [e]
  exact_mod_cast h

end WalkFamilies
end CoreLean

end
