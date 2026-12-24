module

public import CoreLean.LACubeTQTransport
public import CoreLean.LAStepTerms
public import CoreLean.LAConsSurj

@[expose] public section

/-! # The sums of the constituents of the first two kinds under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): "So the constituents of the first two kinds and their functions
correspond", the third term `Σ'_𝔠 f_{𝔠,Y}(A)` of `eq:potential-pair`. The sum runs over the constituents of `F12`
(the pairs of `consK12` with `ζ_□ ≢ 0` on the set of the term, the others contributing nothing by `VconsQ_filter`, and
with the centre in `Y`) of the terms `t(𝔠, Y ∖ Y_𝔠)`. The bijection `e12` carries `F12` for `Y` onto `F12'` for `τ(Y)`
and the centres `Y_𝔠` onto their images (`consMap_fwd`), so the sums agree when the terms of corresponding constituents
do (`K12_sum_transport`, `sum_filter_equiv`). The terms of a constituent and of its image agree by `consTerm_transport`
with the centre `C = Y_𝔠 ⊂ Y` and `τ(Y) ∖ τ(Y_𝔠)`, given the holomorphy of the two functions of the parameters on the
polydisc and their agreement there.
* `K12_sum_transport`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps
namespace WGrid

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit
  RemainderLocal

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
/-- **The sums of the constituents of the first two kinds agree** (see the module documentation). -/
theorem K12_sum_transport {M : Type*} [AddCommMonoid M] (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
    {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y) (OD : OldTermData G.S G.n)
    (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt) (T : Finset (OldTerm G.S)) (T' : Finset (OldTerm G.S'))
    (hT : ∀ τ, τ ∈ T ↔ τ.Mem OD) (hT' : ∀ τ, τ ∈ T' ↔ τ.Mem OD')
    (t : ConsIdx G.S G.n → Finset (Tor (ellT G.T.L G.T.mT)) → M)
    (t' : ConsIdx G.S' G.n → Finset (Tor (ellT G.T'.L G.T'.mT)) → M)
    (h₁ : ∀ k ∈ F12 G.S G.n G.mw G.hmw G.hC hab OD T Y,
      t' (consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k)
          (Y.image G.cellMap \ (consCc G.S G.n G.mw G.hmw G.hC hab k).image G.cellMap) =
        t k (Y \ consCc G.S G.n G.mw G.hmw G.hC hab k)) :
    ∑ k' ∈ F12 G.S' G.n G.mw G.hmw' G.hC' hmn' OD' T' (Y.image G.cellMap),
        t' k' (Y.image G.cellMap \ consCc G.S' G.n G.mw G.hmw' G.hC' hmn' k') =
      ∑ k ∈ F12 G.S G.n G.mw G.hmw G.hC hab OD T Y, t k (Y \ consCc G.S G.n G.mw G.hmw G.hC hab k) := by
  refine sum_filter_equiv _ _ _ _ (e12 hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s hmn' hR OD OD' hNt T T' hT hT')
    fun k => ?_
  rw [e12_val, (consMap_fwd hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s hmn' hR OD OD' hNt T T' hT hT' k.2).2]
  exact h₁ k.1 k.2

end WGrid
end GridMaps
end CoreLean
