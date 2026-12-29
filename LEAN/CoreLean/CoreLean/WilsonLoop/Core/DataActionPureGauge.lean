module

public import CoreLean.CubeCovOne2
public import CoreLean.LocalUnitsStar
public import CoreLean.RetainedUnitFormTrivialReblock
public import CoreLean.UnitLatticeIVGauge
public import CoreLean.WilsonLoop.Core.DataActionBracket
public import CoreLean.WilsonLoop.Core.LinearAverageOne
public import CoreLean.WilsonLoop.GaugeGroup.Connected

/-!
# The least action at a pure gauge

## Main statements

* `dataActionForm_gauge_oneC` transports the Dirichlet bracket at zero current.
* `DomainSeq.exists_levelAverage_eq_of_trivLandau` gives a real fine field of energy
  at most the real part of the bracket at the identity. Its average agrees with the
  variation on every retained bond of the chosen layer.

## Implementation notes

Use the actual constrained response `H₁𝔟` from `RetainedUnit.trivial_first_bound`.
The inverse is taken on the retained rows only. This matters even at the identity.

## References

Core, `lem:free-hessian` (the pure gauge), `eq:data-expansion`, `thm:landau-operators`,
`lem:unit-form-trivial`(iii).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex SequenceAverages PairConcrete RelativeAverage WalkLocal
  BlockFormDirichlet GaugeGroup RetainedUnit

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The bracket at a pure gauge** (Core `lem:free-hessian`). Rotate every row
at its first end. Both the inverse pairing and the constraint term are invariant. -/
theorem dataActionForm_gauge_oneC [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    {S : SeqDom} (hm : 2 ≤ S.mT) (ΩD : Set (Tor (ellT S.L S.mT)))
    {u : Site (SequenceAverages.N0 S) → GLN} (hu : ∀ x, u x ∈ G.carrier)
    (μ : LBond S → Mat) :
    dataActionForm (S := S) hG ΩD (oneC.gauge u) 0 (fun c ↦ Ad (SFCov.uC S u c) (μ c)) =
      dataActionForm hG ΩD oneC 0 μ := by
  have hc : GaugeCovHyp G (oneC (n := SequenceAverages.N0 S)) u := {
    mem := fun x ↦ G.carrier_le_complexified (hu x)
    norm := fun x ↦ RetainedSmallField.Ad_le_two_of_mem (hu x)
    good := fun _ ↦ RetainedSmallField.qGood_oneC .. }
  have hn := nn_ge_of S S.three_le_L hm
  have hg (c : LBond S) : SFCov.QGood1 (hS S) S.mT S.k (oneC (N := N))
      c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1) := RetainedSmallField.qGood1_oneC ..
  rw [dataActionForm_eq_sub_sum, dataActionForm_eq_sub_sum,
    layerInverse_gauge hG hc (fun x ↦ G.complexified.inv_mem (hc.mem x)) hn hg
      (dirichletG1 hG ΩD oneC 0) (dirichletG1 hG ΩD (oneC.gauge u) 0) _ μ,
    WalkLocal.pairLB_Ad]
  · simp only [ntr_Ad_mul, Ad_inv_Ad]
  · intro A
    rw [dirichletG1, dirichletG1, dirichletG1Operator_zero, dirichletG1Operator_zero]
    exact SFBounds.GsD_gauge_loc S hG oneC u hc.mem hc.norm hn hg hc.good 1 _ _ A

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
  (D : DomainSeq S e he R) {j : ℕ} {ΩD : Set (Tor (ellT S.L S.mT))}

/-- **The adjoint rotation of the data** (Core `lem:free-hessian`): the site at which
the gauge acts on a layer row is the fine site of its first end. -/
theorem layerConstraint_gauge (hj : j ≤ S.k)
    {u : Site (SequenceAverages.N0 D.toSeqDom) → GLN} (hu : ∀ x, u x ∈ G.carrier)
    (δ : Fin 4 × Site (S.cellNum j) → LieSpace hG) :
    D.layerConstraint hG j (fun b ↦ LieSpace.adIsometry hG
        (hu ((S.levelEmbedding j (hj.trans (Nat.le_add_left _ _)) b.2).cast D.size_eq_N0))
        (δ b)) =
      fun c ↦ Ad (SFCov.uC D.toSeqDom u c) (D.layerConstraint hG j δ c) := by
  funext c
  by_cases hc : c.scale = j
  · subst j
    rw [WalkFamilies.uC_initialFine, D.initialFine_eq_cast_levelEmbedding]
    simp only [layerConstraint, smul_apply, Pi.smul_apply, layerRows_apply, lieRows_apply,
      Pi.single_eq_same, LieSpace.val_adIsometry, ← Complex.coe_smul, Ad_smul]
  · rw [layerConstraint_eq_zero _ _ _ hc, layerConstraint_eq_zero _ _ _ hc]
    simp [Ad]

/-- **Gauge covariance for one layer** (Core `lem:free-hessian`). At the gauge
transform of the trivial configuration use the corresponding rotation of `δ`. -/
theorem dataActionBracket_gauge_oneC [NeZero N] [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hm : 2 ≤ S.mT) (hj : j ≤ S.k)
    {u : Site (SequenceAverages.N0 D.toSeqDom) → GLN} (hu : ∀ x, u x ∈ G.carrier)
    (δ : Fin 4 × Site (S.cellNum j) → LieSpace hG) :
    D.dataActionBracket hG ΩD (oneC.gauge u) 0 j (fun b ↦ LieSpace.adIsometry hG
        (hu ((S.levelEmbedding j (hj.trans (Nat.le_add_left _ _)) b.2).cast D.size_eq_N0))
        (δ b)) = D.dataActionBracket hG ΩD oneC 0 j δ := by
  rw [dataActionBracket, layerConstraint_gauge hG D hj hu]
  exact dataActionForm_gauge_oneC (S := D.toSeqDom) hG hm ΩD hu _

/-- The real response on the fine lattice, transported along the equality of the
lattice sizes, has the same curvature pairing (Core `eq:pairing`). -/
private theorem pair2_D1_oneC_cast {n m : ℕ} [NeZero n] [NeZero m] (e : n = m)
    (A : Form1 N m) (a : ℂ) :
    pair2 a (D1 a oneC (fun μ (x : Site n) ↦ A μ (x.cast e)))
      (D1 a oneC (fun μ (x : Site n) ↦ A μ (x.cast e))) =
      pair2 a (D1 a oneC A) (D1 a oneC A) := by
  subst m
  rfl

/-- **A real fine field with the prescribed averages and controlled energy** (Core
`lem:free-hessian`, the pure gauge at the identity). Upstream's `trivial_first_bound`
bounds the energy of the response `H₁𝔟` by the real part of the bracket. Only retained
rows are constrained. -/
theorem exists_levelAverage_eq_of_trivLandau [NeZero N] (hj : j ≤ S.k)
    (hT : TrivLandau hG D.toSeqDom ΩD)
    (δ : Fin 4 × Site (S.cellNum j) → LieSpace hG)
    (hs : ∀ c ∉ retainedLayerBonds D.toSeqDom ΩD, D.layerConstraint hG j δ c = 0) :
    ∃ A : Fin 4 × Site S.size → LieSpace hG,
      (∀ b, ∀ hb : b ∈ D.layerBonds j hj,
        D.toLBond hj b hb ∈ retainedLayerBonds D.toSeqDom ΩD →
        (S.spacing j • S.levelAverage (LieSpace hG) j (hj.trans (Nat.le_add_left _ _)) A) b =
          δ b) ∧
      (pair2 (S.spacing 0) (D1 (S.spacing 0) oneC (valForm hG A))
        (D1 (S.spacing 0) oneC (valForm hG A))).re ≤
          (D.dataActionBracket hG ΩD oneC 0 j δ).re := by
  let μ := D.layerConstraint hG j δ
  have hμ (c) : μ c ∈ G.lie := by
    simp only [μ, layerConstraint, smul_apply, Pi.smul_apply, layerRows_apply, ← Complex.coe_smul]
    exact G.smul_mem_lie (lieRows_mem_lie (hG := hG) _ c) _
  let H := dirichletH1 (S := D.toSeqDom) hG ΩD oneC 0 μ
  have hH : ∀ i x, H i x ∈ G.lie := H1_oneC_mem_lie hG D.toSeqDom ΩD hT.1 hT.2.2 hμ
  let A (b : Fin 4 × Site S.size) : LieSpace hG :=
    LieSpace.mk _ (hH b.1 (b.2.cast D.size_eq_N0))
  refine ⟨A, ?_, ?_⟩
  · intro b hb hc
    have hQ := QH1_oneC hG D.toSeqDom ΩD hT.1 hT.2.2 hμ hc
    have hA : H = fun i x ↦ (LieSpace.val ∘ A) (i, x.cast D.size_eq_N0.symm) := by
      funext i x
      simp [A]
    change Qseq D.toSeqDom (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) oneC H
      (D.toLBond hj b hb) = D.layerConstraint hG j δ (D.toLBond hj b hb) at hQ
    rw [hA, D.Qseq_oneC_eq_levelAverage, layerConstraint_toLBond,
      D.lbondSite_toLBond] at hQ
    change S.levelAverage Mat j (hj.trans (Nat.le_add_left _ _)) (LieSpace.val ∘ A) b =
      (S.spacing j)⁻¹ • LieSpace.val (δ b) at hQ
    rw [← S.comp_levelAverage (E := LieSpace hG) LieSpace.val, Function.comp_apply] at hQ
    apply LieSpace.val_injective
    rw [Pi.smul_apply, map_smul, hQ, smul_inv_smul₀ (S.spacing_pos j).ne']
  · have h := trivial_first_bound hG D.toSeqDom ΩD hT.1 hT.2.1 hT.2.2 hμ hs
    rw [PairConcrete.aC, D.a0_toSeqDom] at h
    rw [show valForm hG A = fun i x ↦ H i (x.cast D.size_eq_N0) from rfl,
      pair2_D1_oneC_cast]
    exact h

end DomainSeq

end CoreLean.WilsonLoop
