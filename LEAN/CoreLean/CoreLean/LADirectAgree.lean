module

public import CoreLean.LAKfCarried

@[expose] public section

/-! # The functions of corresponding constituents of the first kind agree: the property

BALABAN_CORE.tex, `lem:permuted-grid-maps`. The property `DirectFnsAgree` says that `𝖪_𝔠` for a constituent of the first kind with
`Ĉ_𝔠 ⊂ Y` equals the function of its image, at the `𝔤^c`-valued fields with the bounds of `cor:direct-terms`(i); it replaces the
correspondence of the old terms at complex pairs, which a grid map with a permutation of the directions does not have. With it the
functions of all constituents of the first two kinds agree (`consKfP_consMap_D`; for the second kind this is `KAction_consMap`).
* `DirectFnsAgree`, `consKfP_consMap_D`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps
namespace WGrid

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit

variable {N : ℕ} [NeZero N]

/-- **The functions of corresponding constituents of the first kind agree** at the pair `q`, for the `𝔤^c`-valued fields with the bounds
`FieldBounds` of size `η` on the domain of the term, relative to the configuration `U`. -/
def DirectFnsAgree (G : WGrid) {GG : GaugeGroup N} (hG : GG.LieInput) (hmM : G.S'.mM = G.S.mM)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
    (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
    (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k)
    (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
    (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
    (hsm : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hsm' : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (Y : Finset (Tor (ellT G.T.L G.T.mT))) (OD : OldTermData G.S G.n) (T : Finset (OldTerm G.S))
    (E : ℕ → TermFamily (N := N) G.S) (E' : ℕ → TermFamily (N := N) G.S')
    {Z : Set (Tor (ellT G.T.L G.T.mT))} {Z' : Set (Tor (ellT G.T'.L G.T'.mT))} (hZZ : fineSet G.T Z ⊆ G.X)
    (hZZ' : G.τ.map '' fineSet G.T Z = fineSet G.T' Z') (q : PairOn (N := N) G.T Z)
    (U : Config N (SequenceAverages.N0 G.S)) (βd η : ℝ) : Prop :=
  ∀ (j : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))) (z : Tor (ellT G.T.L G.T.mT)) (i : GIdx G.S G.n),
    (Sum.inl (OldTerm.triple j X z, i) : ConsIdx G.S G.n) ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y →
  ∀ (H : Form1 N (SequenceAverages.N0 G.T)) (H' : Form1 N (SequenceAverages.N0 G.T')), (∀ μ x, H μ x ∈ GG.lieC) →
    FieldBounds G.S X j U βd η H → (∀ y ∈ G.X, ∀ μ, H' (G.τ.σ μ) (G.τ.map y) = H μ y) →
    KDirect (S := G.S') (n := G.n) hG (E' j) (G.cellMap z) (gidxMap hmM hvd hdN hdN' hMs hMs' hsm hsm' i)
        (restrictPairTo G.T' Z' (G.domMap j X) (pairPush hZZ hZZ' q)) (formProj hG H') =
      KDirect (S := G.S) (n := G.n) hG (E j) z i (restrictPairTo G.T Z X q) (formProj hG H)


section KfY

variable {G : WGrid}

variable (hmM : G.S'.mM = G.S.mM)
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
  (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
  (hab : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hab' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
  (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
  (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
  (hsm : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
  (hsm' : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
  (h3s : ∀ m ≤ G.n, 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT ∧
    3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT)

include hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s in
/-- **`consKfP_consMap_Y` with the functions of the first kind agreeing** (`DirectFnsAgree`) in place of the old terms. -/
theorem consKfP_consMap_D {GG : GaugeGroup N} (hG : GG.LieInput) {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    (hR : YRegion G Y) (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt)
    (T : Finset (OldTerm G.S)) (hT : ∀ τ, τ ∈ T ↔ τ.Mem OD)
    (Q : PairSetting hG G.S) (Q' : PairSetting hG G.S')
    (E : ℕ → TermFamily (N := N) G.S) (E' : ℕ → TermFamily (N := N) G.S')
    (β β' : ℕ → ℝ) (hβ : ∀ j, β' j = β j)
    (cZ : ∀ (τ : OldTerm G.S) (hj : τ.scale ≤ G.S.k), ZoneChart G.S Q (box G.S G.n τ) τ.scale hj)
    (cZ' : ∀ (τ : OldTerm G.S') (hj : τ.scale ≤ G.S'.k), ZoneChart G.S' Q' (box G.S' G.n τ) τ.scale hj)
    (hc : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
      Form1 N (SequenceAverages.N0 G.S))
    (Θc : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
      Site (SequenceAverages.N0 G.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hc' : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
      Form1 N (SequenceAverages.N0 G.S'))
    (Θc' : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
      Site (SequenceAverages.N0 G.S') → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    {Z : Set (Tor (ellT G.T.L G.T.mT))} {Z' : Set (Tor (ellT G.T'.L G.T'.mT))} (hZZ : fineSet G.T Z ⊆ G.X)
    (hZZ' : G.τ.map '' fineSet G.T Z = fineSet G.T' Z') (q : PairOn (N := N) G.T Z)
    {k : ConsIdx G.S G.n} (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hab OD T Y)
    (H : Form1 N (SequenceAverages.N0 G.T)) (H' : Form1 N (SequenceAverages.N0 G.T'))
    (hH : ∀ y ∈ G.X, ∀ μ, H' (G.τ.σ μ) (G.τ.map y) = H μ y)
    (U : Config N (SequenceAverages.N0 G.S)) (βd η : ℝ)
    (hA : G.DirectFnsAgree hG hmM hvd hdN hdN' hab hMs hMs' hsm hsm' Y OD T E E' hZZ hZZ' q U βd η)
    (hb : ∀ j X z i, k = Sum.inl (OldTerm.triple j X z, i) → (∀ μ x, H μ x ∈ GG.lieC) ∧ FieldBounds G.S X j U βd η H) :
    consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Z' X (pairPush hZZ hZZ' q))
        (pairConfig G.T' (pairPush hZZ hZZ' q)) hc' Θc' (consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k) H' =
      consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Z X q) (pairConfig G.T q) hc Θc k H := by
  rcases k with ⟨⟨j, X, z⟩ | ⟨j, z⟩, i⟩ | c
  · exact hA j X z i hk H H' (hb j X z i rfl).1 (hb j X z i rfl).2 hH
  · exact KAction_consMap hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s hR OD OD' hNt T hT β β' hβ hZZ hZZ' q hk
      H H' hH
  · exact absurd (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).1 (not_inr_mem_consK12 OD T c)

end KfY

end WGrid
end GridMaps
end CoreLean
