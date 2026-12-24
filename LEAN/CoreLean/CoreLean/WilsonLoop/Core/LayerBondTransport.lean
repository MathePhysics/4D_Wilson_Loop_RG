module

public import CoreLean.UnitLatticeIVLandau

@[expose] public section

/-!
# The transport of the functions on the bonds of the layers along an isometry

An isometry `r : x ↦ P x + t` of the torus which preserves a sequence of domains permutes the
bonds of its layers (upstream's `RetainedSmallField.SignedPerm.lbEquiv`, from the data
`SignedPerm.IsoData`).  The transport of `1`-forms along `r` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:grid-maps`(iii)) carries over to the functions
on the bonds of the layers, given a configuration `V_j` on each lattice `T^{(j)}`:
`(r_* ν)(r c) = ν(c)` where `r` keeps the orientation of `c`, and
`-Ad_{V_j(c)}⁻¹ ν(c)` where it reverses it.  Upstream's transport `SignedPerm.isoLB` is the case
of the holomorphic averages `V_j = M^j(W)` (`lbTransport_Mpow`); the operators of a pair are
transported with the averages of the pair, which agree with the holomorphic ones only on a
domain, so the configurations are left free.

## Main definitions

* `CoreLean.RetainedSmallField.SignedPerm.lbWeight`: the weight `id` or `-Ad_{V_j(c)}⁻¹` at a
  bond of the layers.
* `CoreLean.RetainedSmallField.SignedPerm.lbTransport`: the transport `r_*` of the functions on
  the bonds of the layers, as a linear equivalence.

## Main statements

* `CoreLean.RetainedSmallField.SignedPerm.lbTransport_apply_lbEquiv`: its value at the image of
  a bond.
* `CoreLean.RetainedSmallField.SignedPerm.lbTransport_Mpow`: upstream's `isoLB` is the transport
  at the holomorphic averages.
* `CoreLean.RetainedSmallField.SignedPerm.pairLB_lbTransport`: the transport preserves the
  pairing `Σ_c a_c⁴ tr μ(c) μ'(c)` of `def:landau-operators`(ii).

## References

* Core, `def:grid-maps`(iii), `def:landau-operators`(ii), `lem:permuted-grid-maps`,
  `thm:unit-lattice`(iv)(b).
-/

noncomputable section

namespace CoreLean.RetainedSmallField.SignedPerm

open Lattices SequenceIndex SequenceAverages MultiscaleAverages

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (P : SignedPerm) (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)}

/-- **The weight of the transport at a bond `c = (j, y, μ)` of the layers** (Core,
`def:grid-maps`(iii)): the identity if `P` keeps the direction `μ`, and `-Ad_{V_j(c)}⁻¹` if it
reverses it, `V_j` the configuration of the lattice `T^{(j)}` of the scale of `c`. -/
def lbWeight (V : ∀ j, Config N (nn (hS S) S.mT S.k j)) (c : LBond S) : Mat ≃ₗ[ℂ] Mat :=
  if P.neg c.1.2.2 then
    (AdCLE (V c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1))⁻¹).toLinearEquiv.trans (LinearEquiv.neg ℂ)
  else LinearEquiv.refl ℂ Mat

theorem lbWeight_apply (V : ∀ j, Config N (nn (hS S) S.mT S.k j)) (c : LBond S) (X : Mat) :
    P.lbWeight S V c X =
      if P.neg c.1.2.2 then -Ad (V c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1))⁻¹ X else X := by
  unfold lbWeight
  split_ifs <;> rfl

/-- **The transport `r_*` of the functions on the bonds of the layers** along the isometry
`r : x ↦ P x + t` (Core, `def:grid-maps`(iii) on the layers), at the configurations `V_j` of the
lattices `T^{(j)}`: `(r_* ν)(r c) = w_c ν(c)`, the weight `w_c` being `lbWeight`. -/
def lbTransport (hd : P.IsoData S J t) (V : ∀ j, Config N (nn (hS S) S.mT S.k j)) :
    (LBond S → Mat) ≃ₗ[ℂ] (LBond S → Mat) :=
  (LinearEquiv.piCongrRight (P.lbWeight S V)).trans
    (LinearEquiv.funCongrLeft ℂ Mat (P.lbEquiv S hd).symm)

variable {S}

theorem lbTransport_apply (hd : P.IsoData S J t) (V : ∀ j, Config N (nn (hS S) S.mT S.k j))
    (ν : LBond S → Mat) (c : LBond S) :
    P.lbTransport S hd V ν c =
      P.lbWeight S V ((P.lbEquiv S hd).symm c) (ν ((P.lbEquiv S hd).symm c)) :=
  rfl

/-- **The value of the transport at the image of a bond**: `(r_* ν)(r c) = w_c ν(c)`. -/
@[simp]
theorem lbTransport_apply_lbEquiv (hd : P.IsoData S J t)
    (V : ∀ j, Config N (nn (hS S) S.mT S.k j)) (ν : LBond S → Mat) (c : LBond S) :
    P.lbTransport S hd V ν (P.lbEquiv S hd c) = P.lbWeight S V c (ν c) := by
  rw [lbTransport_apply, Equiv.symm_apply_apply]

/-- **The inverse of the transport** reads the value at the image and undoes the weight. -/
theorem lbTransport_symm_apply (hd : P.IsoData S J t) (V : ∀ j, Config N (nn (hS S) S.mT S.k j))
    (ν : LBond S → Mat) (c : LBond S) :
    (P.lbTransport S hd V).symm ν c = (P.lbWeight S V c).symm (ν (P.lbEquiv S hd c)) :=
  rfl

/-- **Upstream's transport `isoLB` is the transport at the holomorphic averages** `M^j(W)`
(averages on all of `GL(N, ℂ)`, logarithm `LogM`). -/
theorem lbTransport_Mpow (hd : P.IsoData S J t) (W : Config N (SequenceAverages.N0 S)) :
    ⇑(P.lbTransport S hd (Mpow (hS S) S.mT S.k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) W)) =
      P.isoLB S hd W := by
  funext ν c
  rw [lbTransport_apply, lbWeight_apply]
  rfl

/-- **The transport preserves the pairing of the functions on the bonds of the layers**
(`def:landau-operators`(ii), `Σ_c a_c⁴ tr μ(c) μ'(c)`): it permutes the bonds within each scale,
and `tr((-Ad_g X)(-Ad_g Y)) = tr(XY)`.  Upstream's `pairLB_isoLB` is the case of the holomorphic
averages. -/
theorem pairLB_lbTransport (hd : P.IsoData S J t) (V : ∀ j, Config N (nn (hS S) S.mT S.k j))
    (ν η : LBond S → Mat) :
    pairLB S N (P.lbTransport S hd V ν) (P.lbTransport S hd V η) = pairLB S N ν η := by
  simp only [pairLB, CriticalConcrete.pairF, ConcretePairing.wpair_apply]
  refine (Fintype.sum_equiv (P.lbEquiv S hd) _ _ fun c ↦ ?_).symm
  rw [lbTransport_apply_lbEquiv, lbTransport_apply_lbEquiv, lbWeight_apply, lbWeight_apply]
  have hac : (P.lbEquiv S hd c).ac = c.ac := rfl
  rw [hac]
  split_ifs
  · rw [neg_mul_neg, SFCov.ntr_Ad_Ad]
  · rfl

end CoreLean.RetainedSmallField.SignedPerm
