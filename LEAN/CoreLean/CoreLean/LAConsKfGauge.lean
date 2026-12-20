import CoreLean.LAConsKfCongr
import CoreLean.LAKBounds

/-! # The functions of the constituents at a gauge transform

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the invariance of the third term: "the third by the covariance of
`𝔟` and `𝓗°` and the invariance of `𝖪_𝔠`". The functions `𝖪_𝔠` of the constituents of the first two kinds at the
transformed pair, at the transformed field `Ad_kH`, are those at the pair at `H`, for `H` with values in `𝔤^c`: the
projection onto `𝔤^c` fixes `H` and `Ad_kH` (`formProj_of_mem`); a function of the first kind reads the restriction of
the pair to the domain `X` of its old term, which is transformed (`hX`), and is invariant there (`hXd`, an instance of
`KDirect_gauge`); one of the second kind reads the configuration on the bonds starting in `X'`, which is transformed
there (`hU`), and is invariant (`KAction_congr_U`, `KAction_gauge`).
* `consKfP_gauge`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The functions of the constituents of the first two kinds at a gauge transform** (see the module
documentation). -/
theorem consKfP_gauge {S : SeqDom} {n : ℕ} (hG : G.LieInput) (hle : G.carrier ≤ G.complexified)
    (Q : PairSetting hG S) (OD : OldTermData S n)
    (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ)
    (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
    (qX qX' : ∀ X : Set (Tor (ellT S.L S.mT)), PairOn (N := N) S X) (Uc Uc' : Config N (SequenceAverages.N0 S))
    (hc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (StepCubes.stepQ S m) // IsGood S m k}), Form1 N (SequenceAverages.N0 S))
    (Θc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (StepCubes.stepQ S m) // IsGood S m k}),
      Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (k : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hk : ∀ x, k x ∈ G.carrier) (i : ConsIdx S n)
    (hnc : ∀ m kk, i ≠ .inr ⟨m, kk⟩)
    (hX : ∀ j X z ii, i = .inl (.triple j X z, ii) → qX' X = gaugePair S k (qX X))
    (hXd : ∀ j X z ii, i = .inl (.triple j X z, ii) → ∀ H : Form1 N (SequenceAverages.N0 S),
      (∀ μ x, H μ x ∈ G.lieC) →
      KDirect (n := n) hG (E j) z ii (gaugePair S k (qX X)) (AdF1 k H) = KDirect (n := n) hG (E j) z ii (qX X) H)
    (hU : ∀ j z ii, i = .inl (.pair j z, ii) → ∀ μ y, y ∈ DirectAction.cubeX S.L j z → Uc' μ y = (Uc.gauge k) μ y) :
    ∀ H : Form1 N (SequenceAverages.N0 S), (∀ μ x, H μ x ∈ G.lieC) →
      consKfP hG Q OD E β cZ qX' Uc' hc Θc i (AdF1 k H) = consKfP hG Q OD E β cZ qX Uc hc Θc i H := by
  intro H hH
  have hkH : ∀ μ x, AdF1 k H μ x ∈ G.lieC := fun μ x => GaugeGroup.Ad_mem_lieC hG (hle (hk x)) (hH μ x)
  rcases i with ⟨⟨j, X, z⟩ | ⟨j, z⟩, ii⟩ | ⟨m, kk⟩
  · show KDirect (n := n) hG (E j) z ii (qX' X) (formProj hG (AdF1 k H)) =
      KDirect (n := n) hG (E j) z ii (qX X) (formProj hG H)
    rw [formProj_of_mem hG hkH, formProj_of_mem hG hH, hX j X z ii rfl]
    exact hXd j X z ii rfl H hH
  · show KAction (β j) (OD.φ j) j z ii Uc' (AdF1 k H) = KAction (β j) (OD.φ j) j z ii Uc H
    rw [KAction_congr_U (β j) (OD.φ j) j z ii (hU j z ii rfl) (AdF1 k H)]
    exact KAction_gauge (β j) (OD.φ j) j z ii Uc H k
  · exact absurd rfl (hnc m kk)

end RetainedSmallField
end CoreLean
