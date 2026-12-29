module

public import CoreLean.WilsonLoop.Core.GaugedMoveCovariance

/-!
# The gauged move of two sequences of domains

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:gauged-move`: the gauged move `𝒢(A; W)` is
the transform of `e^{ia₀A}W` by the transformation `eq:site-factors`, which is formed block by block
of the sequence of domains.  Two sequences whose layers agree on a set of sites have the same blocks
there, so that their gauged moves agree on its bonds.  The proof of `prop:second-configuration` uses
this for the old sequence and the outer part of the cut sequence, which agree away from `𝒲₂`.

## Main statements

* `DomainSeq.determiningBlockOfFine_val_eq`: the block of a site is determined by its layer.
* `DomainSeq.moveGauge_congr_seq`, `DomainSeq.gaugedMove_congr_seq`: the gauge transformation of a
  gauged move and the gauged move depend on the sequence through the layers of the sites only.

## References

* Core, `def:gauged-move`, `eq:site-factors`, `eq:cells`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
  RetainedAdmissiblePair PairConcrete

variable {N : ℕ} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  [NeZero R] [NeZero R'] {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'}

/-- **The block of a site is determined by its layer** (Core, `eq:cells`). -/
theorem determiningBlockOfFine_val_eq {x : Site S.size}
    (h : D.toDomSeq.sc x = D'.toDomSeq.sc x) :
    (determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0)).val =
      (determiningBlockOfFine D'.toSeqDom (x.cast D'.size_eq_N0)).val := by
  obtain ⟨p, hp⟩ : ∃ p, determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0) = p := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p, determiningBlockOfFine D'.toSeqDom (x.cast D'.size_eq_N0) = p :=
    ⟨_, rfl⟩
  obtain ⟨h₁, h₂⟩ := D.sc_eq_and_mem_sites_of_ef_mem_Δy _ (hp ▸ mem_determiningBlockOfFine _ _)
  obtain ⟨h₁', h₂'⟩ := D'.sc_eq_and_mem_sites_of_ef_mem_Δy _
    (hp' ▸ mem_determiningBlockOfFine _ _)
  rw [hp, hp']
  have hj : p.val.1 = p'.val.1 := h₁.symm.trans (h.trans h₁')
  have e₁ := D.emb_centre_bptSite p
  have e₂ := D'.emb_centre_bptSite p'
  rw [← CubeGrid.mem_sites.1 h₂] at e₁
  rw [← CubeGrid.mem_sites.1 h₂'] at e₂
  have key {i j : ℕ} (hi : i ≤ S.k) (hj : j ≤ S.k) (hij : i = j) :
      S.emb ((S.cells i hi).centre ((S.cells i hi).cubeOf x)) =
        S.emb ((S.cells j hj).centre ((S.cells j hj).cubeOf x)) := by
    subst hij
    rfl
  exact Prod.ext hj (e₁.symm.trans ((key _ _ hj).trans e₂))

/-- The averages of a move in the axial gauge of its base, with their site factors (Core,
`eq:site-factors`), do not depend on the sequence of domains. -/
theorem admissibleFactorDataWith_congr_seq (t : RetainedGauge.TransportRule)
    (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ) (V W : Config N S.size) (j : ℕ) :
    admissibleFactorDataWith D.toSeqDom t log (V.cast D.size_eq_N0) (W.cast D.size_eq_N0) j =
      admissibleFactorDataWith D'.toSeqDom t log (V.cast D'.size_eq_N0) (W.cast D'.size_eq_N0)
        j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold admissibleFactorDataWith
    rw [ih]
    rfl

/-- **The gauge transformation of a gauged move at a site depends on the sequence through the layer
of the site only** (Core, `def:gauged-move`, `eq:site-factors`). -/
theorem moveGauge_congr_seq (A : Form1 N S.size) (W : Config N S.size) {x : Site S.size}
    (h : D.toDomSeq.sc x = D'.toDomSeq.sc x) : D.moveGauge A W x = D'.moveGauge A W x := by
  have key := D.determiningBlockOfFine_val_eq h
  unfold moveGauge principalAdmissibleTransformation admissibleTransformationWith
    admissibleBlockRepresentativeWith
  have h' := admissibleFactorDataWith_congr_seq (D := D) (D' := D') .mean
    (fun V ↦ Logarithm.principalLog (V : Matrix (Fin N) (Fin N) ℂ)) W
    (AverageHolo.moveC W (((S.spacing 0 : ℝ) : ℂ) • A))
  rw [key, moveC_cast_aC_smul, moveC_cast_aC_smul, h']
  rfl

/-- **The gauged moves of two sequences agree where the layers agree** (Core, `def:gauged-move`). -/
theorem gaugedMove_congr_seq (A : Form1 N S.size) (W : Config N S.size) {Y : Finset (Site S.size)}
    (h : ∀ x ∈ Y, D.toDomSeq.sc x = D'.toDomSeq.sc x) :
    EqOnBondsIn Y (D.gaugedMove A W) (D'.gaugedMove A W) := fun b hb ↦ by
  obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
  rw [gaugedMove_eq_gauge, gaugedMove_eq_gauge, Config.gauge, Config.gauge,
    moveGauge_congr_seq A W (h _ h₁), moveGauge_congr_seq A W (h _ h₂)]

end CoreLean.WilsonLoop.DomainSeq
