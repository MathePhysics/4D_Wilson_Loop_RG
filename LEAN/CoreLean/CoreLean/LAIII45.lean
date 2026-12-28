module

public import CoreLean.LAPairPotential
public import CoreLean.GridDG29
public import CoreLean.LAConsZero
public import CoreLean.LAIII27

@[expose] public section

/-! # `prop:localised-action`(iii) at a pair: the constituent part of the potential

BALABAN_CORE.tex, proof of `prop:localised-action`(iii), at the pair of (ii): the constituent part of `𝐕(Y; q, A)` sums
the constituents of the first two kinds of `K₁₂` at the quadruple `q₁` with the functions `𝖪_𝔠` of the pair, and the
good cubes of a set `K3 ⊂ consK3` at the critical quadruple `q^Y` with the functions `𝖪_□` of the critical pair: the
cubes of the step (`consK3top`) at the pairs of (ii), the cubes of all the layers (`consK3`) at the pairs of (vi).
`VconsPair_le`: the two parts are bounded separately. The constituents of `K₁₂` are constituents of the first two kinds
(`consK12`), so the condition `i ∈ K₁₂` of the function holds on the first part and fails on the second (the good
cubes are of the third kind); the first part is bounded by the sum of the norms of the terms of all the constituents
of `consK12` with `Ĉ ⊂ Y`, split by `first_part_le` into the terms treated directly and the action terms.
* `VconsPair_le`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The constituent part of the potential at a pair** (see the module documentation). -/
theorem VconsPair_le {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (q₁ qY : Quad (TT) N) (OD : RetainedSmallField.OldTermData S n)
    (T : Finset (RetainedSmallField.OldTerm S)) (K₁₂ : Finset (RetainedSmallField.ConsIdx S n))
    (hK : K₁₂ ⊆ RetainedSmallField.consK12 OD T)
    (K3 : Finset (RetainedSmallField.ConsIdx S n)) (hK3s : K3 ⊆ RetainedSmallField.consK3 S n)
    (Kf₁ Kf₃ : RetainedSmallField.ConsIdx S n → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (Y : Finset (Tor (ellT (TT).L (TT).mT))) (A AT : Form1 N (nn (hS S) S.mT S.k n))
    {B₁₂ B₃ : ℝ}
    (h12 : ∑ τ ∈ T.filter (IsDirectIn S n mw hmw' hC hmn OD Y),
          ∑ i, ‖consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn
            (consCc S n mw hmw' hC hmn (Sum.inl (τ, i))) cset bset rM g q₁ (Kf₁ (Sum.inl (τ, i)))
            (Y \ consCc S n mw hmw' hC hmn (Sum.inl (τ, i))) A‖ +
        ∑ τ ∈ T.filter (IsPairIn S n mw hmw' hC hmn OD Y),
          ∑ i, ‖consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn
            (consCc S n mw hmw' hC hmn (Sum.inl (τ, i))) cset bset rM g q₁ (Kf₁ (Sum.inl (τ, i)))
            (Y \ consCc S n mw hmw' hC hmn (Sum.inl (τ, i))) A‖ ≤ B₁₂)
    (h3 : ‖∑ Y₀ ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset.filter
          (fun Y₀ => enl2Cells S n mw hmw' hC hmn Y₀ = Y),
        ∑ i ∈ (K3).filter (fun i => consCc S n mw hmw' hC hmn i ⊆ Y₀),
          consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (consCc S n mw hmw' hC hmn i) cset bset rM g
            qY (Kf₃ i) (Y₀ \ consCc S n mw hmw' hC hmn i) AT‖ ≤ B₃) :
    ‖Vcons (lat_piSide_finite (S := TT) hmn).toFinset K₁₂ (K3)
        (consCc S n mw hmw' hC hmn) (enl2Cells S n mw hmw' hC hmn)
        (fun i σ => if i ∈ K₁₂ then
            consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (consCc S n mw hmw' hC hmn i) cset bset rM g q₁
              (Kf₁ i) σ A
          else consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (consCc S n mw hmw' hC hmn i) cset bset rM g
              qY (Kf₃ i) σ AT) Y‖ ≤ B₁₂ + B₃ := by
  -- the good cubes are not in `K₁₂`
  have hK3 : ∀ i ∈ K3, i ∉ K₁₂ := by
    intro i hi hiK
    obtain ⟨τ, -, rfl⟩ := Finset.mem_map.1 (hK hiK)
    have h3' := hK3s hi
    simp [RetainedSmallField.consK3] at h3'
  unfold Vcons
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- the first part: bounded by the sum of the norms over `consK12`
    rw [Finset.sum_ite_of_true (fun k hk => (Finset.mem_filter.1 hk).1)]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hK)
      fun _ _ _ => norm_nonneg _).trans ?_
    have h := first_part_le S n mw hmw' hC hmn OD T Y (fun i σ => (‖consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅
      hG hmn (consCc S n mw hmw' hC hmn i) cset bset rM g q₁ (Kf₁ i) σ A‖ : ℝ))
    simp only [norm_norm] at h
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h
    exact h.trans h12
  · -- the second part
    refine le_of_eq_of_le (congrArg norm (Finset.sum_congr rfl fun Y₀ _ =>
      Finset.sum_ite_of_false (fun k hk => hK3 k (Finset.mem_filter.1 hk).1) _ _)) h3

end RetainedUnit
end CoreLean

end
