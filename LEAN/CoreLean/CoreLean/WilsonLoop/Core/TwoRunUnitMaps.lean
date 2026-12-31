module

public import CoreLean.RemJacQuad
public import CoreLean.RemSumLocal
public import CoreLean.WilsonLoop.Core.TwoRunAverages

/-!
# The functions of the unit lattice in two runs

The lattice `T^{(j+1)}` of run B is the lattice `T^{(j)}` of run A.  The functions of the unit
lattice which enter the terms of a step are formed from a configuration `W` of this lattice, a
field `B` on its bonds and the frame `(c', b')`, by formulas which do not see the number of finer
lattices.  So they are the same in the two runs (Supplement `prop:two-run-remainder`(i)).

## Main statements

* `RetainedUnit.restrictStarW_succ`, `CmapW_succ`, `hmapW_succ`, `DsetW_succ`, `BprimeW_succ`: the
  fields `B̃` and `B`, the maps `C`, `h` and `D̃`, and the field `B'`.
* `RetainedUnit.gaugeTerm_succ`: the gauge-fixing terms `G_y`.
* `RetainedUnit.jacRW_succ`: the terms `J_c` and `J_b` of the Jacobian.
* `RetainedUnit.VJ_succ`: `𝐕^B_J(Y; A) = 𝐕^A_J(Y; A)`.

## Implementation notes

The number of the lattices enters the formulas through the difference `k - j` only, up to
definitional equality, so each statement follows from the case of two equal differences.

## References

* Supplement `prop:two-run-remainder`(i).
* Core `lem:unit-maps`, `lem:remainder-local`, `def:unit-average`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedUnit

open LatticePaths AxialReference MultiscaleAverages RelativeAverage AverageHolo

variable {N : ℕ} {G : GaugeGroup N} {h m k j : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (h m k j) in
/-- **The bonds of `T^{(j+1)}` of run B as bonds of `T^{(j)}` of run A.** -/
def fineBond : Fin 4 × FineL h m (k + 1) (j + 1) ≃ Fin 4 × FineL h m k j :=
  Site.bondCastEquiv (nn_succ_succ h m k j)

variable (h m k j) in
/-- **The bonds of `T^{(j+2)}` of run B as bonds of `T^{(j+1)}` of run A.** -/
def coarseBond : Fin 4 × CoarseL h m (k + 1) (j + 1) ≃ Fin 4 × CoarseL h m k j :=
  Site.bondCastEquiv (nn_succ_succ h m k (j + 1))

section Maps

variable (cset : Finset (Fin 4 × CoarseL h m (k + 1) (j + 1)))
  (bset : Finset (Fin 4 × FineL h m (k + 1) (j + 1))) (rM : ℝ)
  (W : Config N (nn h m (k + 1) (j + 1))) (B : Form1 N (nn h m (k + 1) (j + 1)))

/-- The field `B̃` on the bonds of `b'^*` is the same in the two runs. -/
theorem restrictStarW_succ :
    (restrictStarW cset bset B).cast (nn_succ_succ h m k j) =
      restrictStarW (cset.map (coarseBond h m k j).toEmbedding)
        (bset.map (fineBond h m k j).toEmbedding) (B.cast (nn_succ_succ h m k j)) := by
  have key {d d' : ℕ} (e : d = d') (c : Finset (Fin 4 × CoarseL h m d 0))
      (b : Finset (Fin 4 × FineL h m d 0)) (B : Form1 N (nn h m d 0)) :
      (restrictStarW c b B).cast (congrArg (nn h m · 0) e) =
        restrictStarW (c.map (Site.bondCastEquiv (congrArg (nn h m · 1) e)).toEmbedding)
          (b.map (Site.bondCastEquiv (congrArg (nn h m · 0) e)).toEmbedding)
          (B.cast (congrArg (nn h m · 0) e)) := by
    subst e
    simp
  exact key (Nat.add_sub_add_right k 1 j) cset bset B

/-- **The map `h`** of the unit lattice is the same in the two runs. -/
theorem hmapW_succ (D : Fin 4 × CoarseL h m (k + 1) (j + 1) → Mat) :
    (hmapW cset W D).cast (nn_succ_succ h m k j) =
      hmapW (cset.map (coarseBond h m k j).toEmbedding) (W.cast (nn_succ_succ h m k j))
        (D ∘ (coarseBond h m k j).symm) := by
  have key {d d' : ℕ} (e : d = d') (c : Finset (Fin 4 × CoarseL h m d 0))
      (W : Config N (nn h m d 0)) (D : Fin 4 × CoarseL h m d 0 → Mat) :
      (hmapW c W D).cast (congrArg (nn h m · 0) e) =
        hmapW (c.map (Site.bondCastEquiv (congrArg (nn h m · 1) e)).toEmbedding)
          (W.cast (congrArg (nn h m · 0) e))
          (D ∘ (Site.bondCastEquiv (congrArg (nn h m · 1) e)).symm) := by
    subst e
    simp
  exact key (Nat.add_sub_add_right k 1 j) cset W D

/-- **The map `C`** of the unit lattice is the same in the two runs. -/
theorem CmapW_succ :
    (CmapW cset bset W B).cast (nn_succ_succ h m k j) =
      CmapW (cset.map (coarseBond h m k j).toEmbedding) (bset.map (fineBond h m k j).toEmbedding)
        (W.cast (nn_succ_succ h m k j)) (B.cast (nn_succ_succ h m k j)) := by
  have key {d d' : ℕ} (e : d = d') (c : Finset (Fin 4 × CoarseL h m d 0))
      (b : Finset (Fin 4 × FineL h m d 0)) (W : Config N (nn h m d 0)) (B : Form1 N (nn h m d 0)) :
      (CmapW c b W B).cast (congrArg (nn h m · 0) e) =
        CmapW (c.map (Site.bondCastEquiv (congrArg (nn h m · 1) e)).toEmbedding)
          (b.map (Site.bondCastEquiv (congrArg (nn h m · 0) e)).toEmbedding)
          (W.cast (congrArg (nn h m · 0) e)) (B.cast (congrArg (nn h m · 0) e)) := by
    subst e
    simp
  exact key (Nat.add_sub_add_right k 1 j) cset bset W B

/-- **The function `D̃`** of the unit lattice is the same in the two runs. -/
theorem DsetW_succ (a : ℝ) (c : Fin 4 × CoarseL h m (k + 1) (j + 1)) :
    DsetW cset W a B c =
      DsetW (cset.map (coarseBond h m k j).toEmbedding) (W.cast (nn_succ_succ h m k j)) a
        (B.cast (nn_succ_succ h m k j)) (coarseBond h m k j c) := by
  have key {d d' : ℕ} (e : d = d') (c : Finset (Fin 4 × CoarseL h m d 0))
      (W : Config N (nn h m d 0)) (B : Form1 N (nn h m d 0)) (c₀ : Fin 4 × CoarseL h m d 0) :
      DsetW c W a B c₀ =
        DsetW (c.map (Site.bondCastEquiv (congrArg (nn h m · 1) e)).toEmbedding)
          (W.cast (congrArg (nn h m · 0) e)) a (B.cast (congrArg (nn h m · 0) e))
          (Site.bondCastEquiv (congrArg (nn h m · 1) e) c₀) := by
    subst e
    simp
  exact key (Nat.add_sub_add_right k 1 j) cset W B c

/-- **The field `B' = B - hD̃(B)`, `B = CB̃`**, is the same in the two runs. -/
theorem BprimeW_succ :
    (BprimeW cset bset rM W B).cast (nn_succ_succ h m k j) =
      BprimeW (cset.map (coarseBond h m k j).toEmbedding) (bset.map (fineBond h m k j).toEmbedding)
        rM (W.cast (nn_succ_succ h m k j)) (B.cast (nn_succ_succ h m k j)) := by
  have key {d d' : ℕ} (e : d = d') (c : Finset (Fin 4 × CoarseL h m d 0))
      (b : Finset (Fin 4 × FineL h m d 0)) (W : Config N (nn h m d 0)) (B : Form1 N (nn h m d 0)) :
      (BprimeW c b rM W B).cast (congrArg (nn h m · 0) e) =
        BprimeW (c.map (Site.bondCastEquiv (congrArg (nn h m · 1) e)).toEmbedding)
          (b.map (Site.bondCastEquiv (congrArg (nn h m · 0) e)).toEmbedding) rM
          (W.cast (congrArg (nn h m · 0) e)) (B.cast (congrArg (nn h m · 0) e)) := by
    subst e
    simp
  exact key (Nat.add_sub_add_right k 1 j) cset bset W B

/-- **The gauge-fixing terms `G_y`** at `B'` are the same in the two runs. -/
theorem gaugeTerm_succ (y : Site (nn h m (k + 1) (j + 2))) :
    gaugeTerm W (BprimeW cset bset rM W B) (up h m (k + 1) (j + 1) y) h =
      gaugeTerm (W.cast (nn_succ_succ h m k j))
        (BprimeW (cset.map (coarseBond h m k j).toEmbedding)
          (bset.map (fineBond h m k j).toEmbedding) rM (W.cast (nn_succ_succ h m k j))
          (B.cast (nn_succ_succ h m k j)))
        (up h m k j (y.cast (nn_succ_succ h m k (j + 1)))) h := by
  have key {d d' : ℕ} (e : d = d') (c : Finset (Fin 4 × CoarseL h m d 0))
      (b : Finset (Fin 4 × FineL h m d 0)) (W : Config N (nn h m d 0)) (B : Form1 N (nn h m d 0))
      (y : Site (nn h m d 1)) :
      gaugeTerm W (BprimeW c b rM W B) (up h m d 0 y) h =
        gaugeTerm (W.cast (congrArg (nn h m · 0) e))
          (BprimeW (c.map (Site.bondCastEquiv (congrArg (nn h m · 1) e)).toEmbedding)
            (b.map (Site.bondCastEquiv (congrArg (nn h m · 0) e)).toEmbedding) rM
            (W.cast (congrArg (nn h m · 0) e)) (B.cast (congrArg (nn h m · 0) e)))
          (up h m d' 0 (y.cast (congrArg (nn h m · 1) e))) h := by
    subst e
    simp
  exact key (Nat.add_sub_add_right k 1 j) cset bset W B y

variable (hG : G.LieInput) (g : ℝ)

/-- **The terms `J_c` and `J_b` of the Jacobian** are the same in the two runs, at a common
coupling `g`. -/
theorem jacRW_succ (r : (Fin 4 × CoarseL h m (k + 1) (j + 1)) ⊕ (Fin 4 × FineL h m (k + 1) (j + 1)))
    (A : Form1 N (nn h m (k + 1) (j + 1))) :
    jacRW hG cset bset rM W g r A =
      jacRW hG (cset.map (coarseBond h m k j).toEmbedding) (bset.map (fineBond h m k j).toEmbedding)
        rM (W.cast (nn_succ_succ h m k j)) g
        (Equiv.sumCongr (coarseBond h m k j) (fineBond h m k j) r)
        (A.cast (nn_succ_succ h m k j)) := by
  have key {d d' : ℕ} (e : d = d') (c : Finset (Fin 4 × CoarseL h m d 0))
      (b : Finset (Fin 4 × FineL h m d 0)) (W : Config N (nn h m d 0)) (A : Form1 N (nn h m d 0))
      (r : (Fin 4 × CoarseL h m d 0) ⊕ (Fin 4 × FineL h m d 0)) :
      jacRW hG c b rM W g r A =
        jacRW hG (c.map (Site.bondCastEquiv (congrArg (nn h m · 1) e)).toEmbedding)
          (b.map (Site.bondCastEquiv (congrArg (nn h m · 0) e)).toEmbedding) rM
          (W.cast (congrArg (nn h m · 0) e)) g
          (Equiv.sumCongr (Site.bondCastEquiv (congrArg (nn h m · 1) e))
            (Site.bondCastEquiv (congrArg (nn h m · 0) e)) r)
          (A.cast (congrArg (nn h m · 0) e)) := by
    subst e
    simp
  rcases r with c | b
  · exact key (Nat.add_sub_add_right k 1 j) cset bset W A (.inl c)
  · exact key (Nat.add_sub_add_right k 1 j) cset bset W A (.inr b)

/-- **`𝐕^B_J(Y; A) = 𝐕^A_J(Y; A)`** (Supplement `prop:two-run-remainder`(i)): the terms of the
Jacobian with the union `Y`, at a common coupling and corresponding unions of the terms. -/
theorem VJ_succ {α : Type*} [DecidableEq α]
    (Yr : (Fin 4 × CoarseL h m k j) ⊕ (Fin 4 × FineL h m k j) → Finset α) (Y : Finset α)
    (A : Form1 N (nn h m (k + 1) (j + 1))) :
    RemainderLocal.VJ (cset.disjSum bset)
        (Yr ∘ Equiv.sumCongr (coarseBond h m k j) (fineBond h m k j))
        (jacRW hG cset bset rM W g) Y A =
      RemainderLocal.VJ ((cset.map (coarseBond h m k j).toEmbedding).disjSum
          (bset.map (fineBond h m k j).toEmbedding)) Yr
        (jacRW hG (cset.map (coarseBond h m k j).toEmbedding)
          (bset.map (fineBond h m k j).toEmbedding) rM (W.cast (nn_succ_succ h m k j)) g) Y
        (A.cast (nn_succ_succ h m k j)) := by
  unfold RemainderLocal.VJ
  refine Finset.sum_equiv (Equiv.sumCongr (coarseBond h m k j) (fineBond h m k j)) (fun r ↦ ?_)
    fun r _ ↦ jacRW_succ cset bset rM W hG g r A
  rcases r with r | r <;> simp

end Maps

end CoreLean.RetainedUnit
