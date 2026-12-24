module

public import CoreLean.LAVpairSplit
public import CoreLean.LAConsTermLocal
public import CoreLean.LACubeTQTransport
public import CoreLean.LAStepTerms
public import CoreLean.SecondEntry1
public import CoreLean.LAConsMapK12
public import CoreLean.LASrcTransport

@[expose] public section

/-! # The constituents of the first two kinds of a pair: the reduction to `F12`

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps, `eq:potentials-transported` for the third term
of `eq:potential-pair`, `Σ'_𝔠 f_{𝔠,Y}(A)`: "So the constituents of the first two kinds and their functions correspond."
The sums over the pairs of `consK12` with their centres in `Y` reduce to the constituents `F12`, the functions of the
other pairs vanishing (`consKfP_eq_zero`, `consTQ_zero`, `sum_consK12_F12`). The three-term theorem built on these is
`VpairQ_three_grid` (`LAA2Final`).
* `consKfP_eq_zero`, `sum_consK12_F12`, `natLt_of_eleven`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace RetainedSmallField

open Lattices SequenceAverages SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The functions at a pair of the pairs which are not constituents vanish** (as `consKf_eq_zero`). -/
theorem consKfP_eq_zero {S : SeqDom} {n : ℕ} (hG : G.LieInput) (Q : PairSetting hG S) (OD : OldTermData S n)
    (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ)
    (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
    (qX : ∀ X : Set (Tor (ellT S.L S.mT)), PairOn (N := N) S X) (Uc : Config N (SequenceAverages.N0 S))
    (hc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (StepCubes.stepQ S m) // IsGood S m k}),
      Form1 N (SequenceAverages.N0 S))
    (Θc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (StepCubes.stepQ S m) // IsGood S m k}),
      Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (k : ConsIdx S n) (hk : ¬ ConsLive S n k) (H : Form1 N (SequenceAverages.N0 S)) :
    consKfP hG Q OD E β cZ qX Uc hc Θc k H = 0 := by
  rcases k with ⟨⟨j, X, z⟩ | ⟨j, z⟩, i⟩ | ⟨m, k⟩
  · exact KDirect_eq_zero_of_zeta hG (E j) z i _ (fun x hx => not_not.1 fun h => hk ⟨x, hx, h⟩) _
  · exact KAction_eq_zero_of_zeta (β j) (OD.φ j) j z i Uc (fun x hx => not_not.1 fun h => hk ⟨x, hx, h⟩) H
  · exact absurd trivial hk

end RetainedSmallField

namespace GridMaps

/-- `2(cP) < N₀` for `c ⩽ 11` from `2(11P) < N₀`. -/
lemma natLt_of_eleven {P N0 c : ℕ} (hc : c ≤ 11) (h : 2 * (11 * (P : ℤ)) < (N0 : ℤ)) : 2 * (c * P) < N0 := by
  have h1 : c * P ≤ 11 * P := Nat.mul_le_mul_right P hc
  omega

namespace WGrid

open Lattices WalkFamilies WalkBridge SequenceAverages SequenceIndex RetainedUnit RemainderLocal RetainedSmallField
  PartitionUnity WalkLocal SequenceOperators LatticePaths StepCubes ParamExp

variable {G : WGrid} {N : ℕ} [NeZero N] {GG : GaugeGroup N}

/-- **The sum over the pairs of `consK12` with their centres in `Y` is the sum over `F12`** for terms which vanish at the
pairs which are not constituents. -/
lemma sum_consK12_F12 {M : Type*} [AddCommMonoid M] (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) (hmn : S.mM + n ≤ (walkSeq S n mw hmw' hC).mT + (walkSeq S n mw hmw' hC).k)
    (OD : OldTermData S n) (T : Finset (OldTerm S))
    (Y : Finset (Tor (ellT (walkSeq S n mw hmw' hC).L (walkSeq S n mw hmw' hC).mT))) (t : ConsIdx S n → M)
    (ht : ∀ k, ¬ ConsLive S n k → t k = 0) :
    ∑ k ∈ (consK12 OD T).filter (fun k => consCc S n mw hmw' hC hmn k ⊆ Y), t k =
      ∑ k ∈ F12 S n mw hmw' hC hmn OD T Y, t k := by
  refine (Finset.sum_subset (fun k hk => ?_) fun k hk hk' => ?_).symm
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h1).1, h2⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    exact ht k fun hl => hk' (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨h1, hl⟩, h2⟩)

end WGrid
end GridMaps
end CoreLean
