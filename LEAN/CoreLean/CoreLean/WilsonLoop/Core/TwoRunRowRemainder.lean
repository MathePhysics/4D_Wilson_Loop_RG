module

public import CoreLean.WilsonLoop.Core.TwoRunCubes
public import CoreLean.WilsonLoop.Core.TwoRunShiftedArgument

/-!
# The constraint remainder on retained rows of two runs

## Main statements

* `TwoRunStep.rowsA_rowsOf` identifies data restricted to the rows of run B and then
  read in run A with the restriction of the same data on the shared layers of run A.
* `TwoRunStep.rowsA_retainedTripleSetRemainder` gives the identity
  `𝖢ᴮ(X) = 𝖢ᴬ(Y(X)) + Qᴬr₁(X)` on those rows.
* `TwoRunStep.shiftedLinearise_eq_remainder` transports the equation for `𝖣ᴮ` to the
  equation needed by `TwoRunStep.linearise_unshift_shiftedArgument_of_remainder`.

## Implementation notes

Restriction looks at the first endpoint of the bond. This point lies on the lattice of
the layer, even when only the other endpoint lies in the domain. We compare coordinates
on that lattice and evaluate the full level identity there, including at order zero of A.

## References

* Supplement `lem:two-run-averages`(i), `lem:moved-average`(ii), `eq:moved-average-field`,
  `lem:two-run-linearising`, `eq:shifted-argument`, `eq:two-run-linearising`.
* Supplement `prop:two-run-parameter-fields`, `eq:parameter-residual`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages PairConcrete
  WalkLocal WalkFamilies

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "lg" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Mat)

namespace Lattices.SeqDom.IsLocalShift

open RetainedGauge

variable {A : SeqDom} (sh : A.IsLocalShift)

/-- On the shared lattice, coordinates at order `j + 1` of B agree with those at order
`j` of A (Supplement `lem:two-run-averages`(i)). This includes first endpoints of
layer bonds which need not themselves be determining points. -/
theorem crd_fine_succ {j : ℕ} (hj : j ≤ A.k) {y : Tor (ellT A.L A.mT)} (hy : y ∈ A.TL j) :
    (crd sh.fine (j + 1) y).cast (nn_succ_succ (hS A) A.mT A.k j) = crd A j y := by
  have hy' : y ∈ sh.fine.TL (j + 1) := (sh.fine_TL_succ j).symm ▸ hy
  have hj' : j + 1 ≤ sh.fine.k := Nat.succ_le_succ hj
  apply levelPoint_injective A
  rw [levelPoint_crd A hj hy]
  refine Eq.trans ?_ (levelPoint_crd sh.fine hj' hy')
  funext μ
  rw [levelPoint_apply A hj, levelPoint_apply sh.fine hj']
  simp only [fine_L, fine_k, fine_mT, A.sp_shift]
  exact congrArg (fun a : ℕ ↦ ((a * sp A.L A.k j : ℝ) : AddCircle (ellT A.L A.mT)))
    (Site.val_cast_apply (nn_succ_succ (hS A) A.mT A.k j) _ μ)

/-- Evaluation of a transported one-form at the same corner on a shared lattice
(Supplement `lem:two-run-averages`(i)). -/
theorem castₗ_apply_crd {j : ℕ} (hj : j ≤ A.k) {y : Tor (ellT A.L A.mT)} (hy : y ∈ A.TL j)
    (F : Form1 N (nn (hS A) A.mT (A.k + 1) (j + 1))) (μ : Fin 4) :
    Form1.castₗ (nn_succ_succ (hS A) A.mT A.k j) F μ (crd A j y) =
      F μ (crd sh.fine (j + 1) y) := by
  rw [← sh.crd_fine_succ hj hy]
  exact Form1.cast_apply_cast _ F _ _

variable (U : Config N (SequenceAverages.N0 sh.fine)) (X : Form1 N (SequenceAverages.N0 sh.fine))

/-- The shift of the level remainder with the spacings of the two sequences
(Supplement `lem:moved-average`(ii), `eq:moved-average-field`). -/
theorem levelRemainder_fine_succ (j : ℕ) :
    Form1.castₗ (nn_succ_succ (hS A) A.mT A.k j)
        (levelRemainder (fun _ ↦ True) lg U (aC sh.fine) (j + 1) X) =
      levelRemainder (fun _ ↦ True) lg (sh.averageMap U) (aC A) j
        (firstMovedField (h := hS A) (m := A.mT) (k := A.k) U (aC sh.fine) X) +
      Qcomp (hS A) A.mT A.k (fun _ ↦ True) lg (sh.averageMap U) j
        (firstRemainder (h := hS A) (m := A.mT) (k := A.k) U (aC sh.fine) X) := by
  have ha : ((2 * hS A + 1 : ℕ) : ℂ) * aC sh.fine = aC A := by
    rw [← L_eq, aC, aC, ← L_mul_a0_fine (s := sh), Complex.ofReal_mul, Complex.ofReal_natCast]
  have h := levelRemainder_succ_firstAverage (h := hS A) (m := A.mT) (k := A.k)
    (fun _ ↦ True) lg U (aC sh.fine) j X (aC_ne _)
  rw [ha] at h
  exact h

/-- The identity of Supplement `lem:moved-average`(ii) evaluated at a layer bond.
The linear term is the sequence average of the first remainder in run A. -/
theorem levelRemainder_layerBond (c : LBond A) :
    levelRemainder (fun _ ↦ True) lg U (aC sh.fine) (c.1.1 + 1) X c.1.2.2
        (crd sh.fine (c.1.1 + 1) c.1.2.1) =
      levelRemainder (fun _ ↦ True) lg (sh.averageMap U) (aC A) c.1.1
          (firstMovedField (h := hS A) (m := A.mT) (k := A.k) U (aC sh.fine) X)
          c.1.2.2 (crd A c.1.1 c.1.2.1) +
        Qseq A (fun _ ↦ True) lg (sh.averageMap U)
          (firstRemainder (h := hS A) (m := A.mT) (k := A.k) U (aC sh.fine) X) c := by
  rw [Qseq_apply]
  have h := congrFun (congrFun (sh.levelRemainder_fine_succ U X c.1.1) c.1.2.2)
    (crd A c.1.1 c.1.2.1)
  exact (sh.castₗ_apply_crd c.2.1 c.2.2.1 _ c.1.2.2).symm.trans h

end Lattices.SeqDom.IsLocalShift

/-- On a retained row the inverse bond spacing cancels the spacing in the
dimensionless remainder (Core `def:constraint-field`, Supplement `lem:moved-average`(ii)). -/
theorem WalkLocal.retainedTripleSetRemainder_apply {S : SeqDom}
    (Z : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (X : Form1 N (SequenceAverages.N0 S)) (c : retainedTripleSetRows (S := S) Z) :
    retainedTripleSetRemainder Z U X c =
      levelRemainder (fun _ ↦ True) lg U (aC S) c.val.1.1 X c.val.1.2.2
        (crd S c.val.1.1 c.val.1.2.1) := by
  rw [retainedTripleSetRemainder, Cseq_eq_levelRemainder,
    inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr c.val.ac_pos.ne')]

namespace WilsonLoop.TwoRunStep

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}
  (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
  (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ)

/-- Reading a retained datum of B at a retained row of A uses its value on the
corresponding bond (Supplement `lem:two-run-linearising`). The zero branch of the
extension is never used there. -/
theorem rowsA_apply (hs : T.IsParameter Yc σ s)
    (η : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ) → Mat)
    (c : retainedTripleSetRows (S := T.A) (T.zA Yc σ)) :
    T.rowsA Yc σ η c = η ⟨T.shift.layerBond T.E_eq c.val, zA_subset_zB hs c.property⟩ := by
  exact dite_eq_left (zA_subset_zB hs c.property)

/-- Restricting data to the rows of B and reading them in A agrees with reading
the full data on the shared layers and then restricting to the rows of A
(Supplement `eq:parameter-residual`, the term with `H₀`). -/
theorem rowsA_rowsOf (hs : T.IsParameter Yc σ s) (b : LBond T.shift.fine → Mat) :
    T.rowsA Yc σ (rowsOf (T.zB Yc σ) b) =
      rowsOf (T.zA Yc σ) (T.shift.rowMap T.E_eq b) := by
  funext c
  exact extRows_rowsOf_apply b (c := T.shift.layerBond T.E_eq c.val) (zA_subset_zB hs c.property)

variable (X : Form1 N (SequenceAverages.N0 T.shift.fine))

/-- The remainder identity of Supplement `lem:moved-average`(ii) on the retained
rows of A, for every field of B and every parameter of the step. -/
theorem rowsA_retainedTripleSetRemainder (hs : T.IsParameter Yc σ s) :
    T.rowsA Yc σ (retainedTripleSetRemainder (S := T.shift.fine) (T.zB Yc σ) T.quadB.U X) =
      retainedTripleSetRemainder (S := T.A) (T.zA Yc σ) T.quadA.U
          (firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
            (a0 T.shift.fine) X) +
        rowsOf (T.zA Yc σ) (Qseq T.A (fun _ ↦ True) lg T.quadA.U
          (firstRemainder (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
            (a0 T.shift.fine) X)) := by
  funext c
  rw [T.rowsA_apply Yc σ s hs, Pi.add_apply, retainedTripleSetRemainder_apply,
    retainedTripleSetRemainder_apply]
  exact T.shift.levelRemainder_layerBond T.quadB.U X c.val

/-- The candidate of Supplement `eq:shifted-argument`, `eq:two-run-linearising`
satisfies the remainder equation on the retained rows of A. The equation for B is
assumed here (expected from Core `prop:linearising-pair` on its ball). The transport
itself needs no size or Lie algebra hypotheses. -/
theorem shiftedLinearise_eq_remainder (hs : T.IsParameter Yc σ s)
    (hB : T.famB.linearise Yc σ s T.quadB X =
      retainedTripleSetRemainder (S := T.shift.fine) (T.zB Yc σ) T.quadB.U
        (T.famB.unshift Yc σ s T.quadB X)) :
    T.shiftedLinearise Yc σ s X =
      retainedTripleSetRemainder (S := T.A) (T.zA Yc σ) T.quadA.U
        (firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
          (a0 T.shift.fine) (T.famB.unshift Yc σ s T.quadB X)) := by
  rw [shiftedLinearise, hB, T.rowsA_retainedTripleSetRemainder Yc σ s _ hs,
    firstRemainderB, add_sub_cancel_right]

end WilsonLoop.TwoRunStep

end CoreLean

end
end
