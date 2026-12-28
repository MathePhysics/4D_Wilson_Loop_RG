module

public import CoreLean.WilsonLoop.Core.SequenceTranslationTransport
public import CoreLean.WilsonLoop.Core.StepOperatorsTransport
public import CoreLean.WilsonLoop.Core.TorusUnitDataLatticeSymm

/-!
# The operators of a step of the torus commute with the translations of the fine lattice

On the torus, the data of the step `n` at a configuration `U` (`torusUnitData`) and at its
translate `θU = U(· - t)` by a translation `t` of the fine lattice which is an isometry of the old
sequence (`SignedPerm.IsoData` for `idPerm`; for instance the centre of a cell of `T^{(n+1)}`,
`isoData_torusOldSeq`) are carried into each other by the translations by `t` of the `0`-forms,
of the `1`-forms, of the functions on `𝐁` and of the functions on the bonds of the layers of the
old sequence, at every configuration (`transport_torusUnitData_translate`, from
`SignedPerm.dataTransport_translate`).  Unlike the covariance under the other symmetries of
`T^{(n+1)}` (`transport_torusUnitData_act`), no condition on the configuration is needed.

So the operators of the step with a current `c` (Supplement `S-eq:g-one-inverse`; Core
`def:landau-operators`) at `θU` and `θc` are the conjugates of those at `U` and `c`: `G₁(U, c)`
(`stepG1_torusUnitData_translate`), `H₁(U, c)` (`stepH1_torusUnitData_translate`) and
`(Q G₁ Q^*)ᴰ - 𝖺` (`blockOperatorOf_stepG1_torusUnitData_translate`).  At a configuration and a
current fixed by the translation, they commute with it: this is the commutation of Supplement
`S-sec:symbols` ("Cosets": "a `T_p`-invariant background preserves them").

## Main statements

* `CoreLean.WilsonLoop.transport_torusUnitData_translate`.
* `CoreLean.WilsonLoop.stepG1_torusUnitData_translate`, `stepH1_torusUnitData_translate`,
  `blockOperatorOf_stepG1_torusUnitData_translate`, and their forms at a fixed configuration and
  current, `stepG1_torusUnitData_translate_of_eq`, `stepH1_torusUnitData_translate_of_eq`,
  `blockOperatorOf_stepG1_torusUnitData_translate_of_eq`.

## Implementation notes

* **Equations, not `Commute`.**  The statements are equations between the operators and their
  conjugates, `T = θ.conj T`.  Proving the pointwise or `Commute` forms directly hits Lean's
  maximum recursion depth in the defeq check between the sequence `(torusUnitData …).S` of the
  data and `torusOldSeq` (through the coercions of `LinearEquiv` and `ContinuousLinearEquiv`).
  The `Commute` forms are derived from the equations by `LinearEquiv.commute_of_eq_conj`, on the
  levels of the chain (`ZeroCouplingSetting.stepG1_levelUnitData_commute`).
* **`S` explicit.**  The transport is stated with the sequence `torusOldSeq` given explicitly, as
  in `transport_torusUnitData_act`: otherwise the kernel unfolds the data (deterministic
  timeout).

## References

* Core `def:landau-operators`, `def:grid-maps`(iii), the proof of `thm:unit-lattice`(iv)(b).
* Supplement `S-sec:symbols` ("Cosets"), `S-eq:g-one-inverse`, `S-prop:current-terms`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open StraightExtension Lattices SequenceIndex SequenceAverages MultiscaleAverages PairConcrete
  RetainedSmallField SignedPerm

variable {N : ℕ}

section Torus

variable (S : Scales) (e : ℕ) (he : e ≤ S.mT) (R : ℕ) [NeZero R] (n : ℕ) (hn : n + 1 ≤ S.k)

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (r : ℝ)

omit [NeZero N] in
variable {S e he R n hn} in
/-- The pairs of the torus have the averages of the Core, on the ball of radius `r`. -/
theorem pair_inN_torusUnitData (U : Config N S.size) :
    (torusUnitData hG S e he R r n hn U).pair.inN = Average.InBall r :=
  rfl

omit [NeZero N] in
variable {S e he R n hn} in
/-- The pairs of the torus have the averages of the Core, with the logarithm `logU`. -/
theorem pair_log_torusUnitData (U : Config N S.size) :
    (torusUnitData hG S e he R r n hn U).pair.log = Average.logU :=
  rfl

variable {S e he R n hn} {t : Site (SequenceAverages.N0 (torusOldSeq S e he R n hn))}
  (hd : idPerm.IsoData (torusOldSeq S e he R n hn) n t)

/-- **The translations of the fine lattice carry the inputs of the operators of the pairs of the
torus** (Core `def:landau-operators`, `def:grid-maps`(iii), the proof of
`thm:unit-lattice`(iv)(b)): at every configuration `U`, the translations by `t` of the `0`-forms,
of the `1`-forms, of the functions on `𝐁` and of the functions on the bonds of the layers of the
old sequence, `t` an isometry of the old sequence, intertwine the inputs of the operators of the
pairs at `U` and at `θU = U(· - t)` (`SignedPerm.dataTransport_translate`): the current of `θU` is
`θJ(U)` (`WilsonLoop.current_translate`), and the domain of the compressions is the whole
torus. -/
theorem transport_torusUnitData_translate {U U' : Config N S.size}
    (hU : translate U (t.cast ((DomainSeq.torus S e he R (n + 1) hn).size_eq_N0_oldSeq n).symm) =
      U') :
    -- `S` explicit, as in `transport_torusUnitData_act` (kernel timeout otherwise).
    Data.Transport (S := torusOldSeq S e he R n hn) hG (torusUnitData hG S e he R r n hn U).pair
      (torusUnitData hG S e he R r n hn U').pair (translateForm0 t).toLinearEquiv
      (translateForm t).toLinearEquiv (bptTranslate hd).toLinearEquiv
      (rowsTranslate hd).toLinearEquiv := by
  subst hU
  have ht : (t.cast ((DomainSeq.torus S e he R (n + 1) hn).size_eq_N0_oldSeq n).symm).cast
      ((DomainSeq.torus S e he R (n + 1) hn).size_eq_N0_oldSeq n) = t := by
    rw [Site.cast_cast, Site.cast_rfl]
  refine dataTransport_translate (S := torusOldSeq S e he R n hn)
    (d := (torusUnitData hG S e he R r n hn U).pair)
    (d' := (torusUnitData hG S e he R r n hn (translate U _)).pair) hd hG
    ((pair_inN_torusUnitData hG r _).trans (pair_inN_torusUnitData hG r U).symm)
    ((pair_log_torusUnitData hG r _).trans (pair_log_torusUnitData hG r U).symm)
    ((Config.cast_translate _ U _).trans (by rw [ht]; rfl)) ?_ ?_ ?_ ?_
  · change Form1.cast _ (current _ hG (translate U _)) = translateForm _ (Form1.cast _ _)
    rw [current_translate, Form1.cast_translateForm, ht]
  · rw [UnitFormData.pair_aa, UnitFormData.pair_aa, aa_torusUnitData, aa_torusUnitData]
  · rw [UnitFormData.pair_ΩD, UnitFormData.pair_ΩD]
    rfl
  · intro x
    rw [UnitFormData.pair_ΩD]
    exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_univ _⟩

variable {hG r}

/-- The Hessians of the pairs at `U` and at `θU` are intertwined by the translation of the
`1`-forms (`WilsonLoop.hessLin_translate`). -/
theorem hessLin_torusUnitData_translate {U U' : Config N S.size}
    (hU : translate U (t.cast ((DomainSeq.torus S e he R (n + 1) hn).size_eq_N0_oldSeq n).symm) =
      U')
    (A : Form1 N (SequenceAverages.N0 (torusOldSeq S e he R n hn))) :
    hessLin (aC (torusOldSeq S e he R n hn)) hG (aC_ne _)
        (torusUnitData hG S e he R r n hn U').pair.U (translateForm t A) =
      translateForm t (hessLin (aC (torusOldSeq S e he R n hn)) hG (aC_ne _)
        (torusUnitData hG S e he R r n hn U).pair.U A) := by
  subst hU
  have ht : (t.cast ((DomainSeq.torus S e he R (n + 1) hn).size_eq_N0_oldSeq n).symm).cast
      ((DomainSeq.torus S e he R (n + 1) hn).size_eq_N0_oldSeq n) = t := by
    rw [Site.cast_cast, Site.cast_rfl]
  exact (congrArg (fun V ↦ hessLin _ hG _ V _)
    ((Config.cast_translate ((DomainSeq.torus S e he R (n + 1) hn).size_eq_N0_oldSeq n) U _).trans
      (by rw [ht]; rfl))).trans (hessLin_translate _ hG _ _ _ A)

include hd in
/-- **`G₁(U, c)` is covariant under the translations of the fine lattice** (Supplement
`S-eq:g-one-inverse`, `S-sec:symbols`): `G₁(θU, θc) = θ G₁(U, c) θ⁻¹`, at every configuration and
every current (`Data.Transport.stepG1_eq` along `transport_torusUnitData_translate`; the Hessian
is intertwined before compression, `hessLin_translate`). -/
theorem stepG1_torusUnitData_translate {U U' : Config N S.size}
    (hU : translate U (t.cast ((DomainSeq.torus S e he R (n + 1) hn).size_eq_N0_oldSeq n).symm) =
      U')
    (c : Form1 N (SequenceAverages.N0 (torusOldSeq S e he R n hn))) :
    (torusUnitData hG S e he R r n hn U').pair.stepG1 hG (translateForm t c) =
      (translateForm t).toLinearEquiv.conj
        ((torusUnitData hG S e he R r n hn U).pair.stepG1 hG c) := by
  have ht := transport_torusUnitData_translate hG r hd hU
  exact ht.stepG1_eq (ht.compress_gaugeInvariantHessian_map_of_map
    (ht.gaugeInvariantHessian_map (hessLin_torusUnitData_translate hU))) c

/-- **`H₁(U, c)` is covariant under the translations of the fine lattice** (Supplement
`S-prop:current-terms`, `S-sec:symbols`): `H₁(θU, θc) θ = θ H₁(U, c)`, the translation acting on
the functions on the bonds of the layers by `θ` (`Data.Transport.stepH1_eq`). -/
theorem stepH1_torusUnitData_translate {U U' : Config N S.size}
    (hU : translate U (t.cast ((DomainSeq.torus S e he R (n + 1) hn).size_eq_N0_oldSeq n).symm) =
      U')
    (c : Form1 N (SequenceAverages.N0 (torusOldSeq S e he R n hn))) :
    (torusUnitData hG S e he R r n hn U').pair.stepH1 hG (translateForm t c) =
      (rowsTranslate hd).toLinearEquiv.arrowCongr (translateForm t).toLinearEquiv
        ((torusUnitData hG S e he R r n hn U).pair.stepH1 hG c) := by
  have ht := transport_torusUnitData_translate hG r hd hU
  exact ht.stepH1_eq (ht.compress_gaugeInvariantHessian_map_of_map
    (ht.gaugeInvariantHessian_map (hessLin_torusUnitData_translate hU))) c

/-- **`(Q G₁(U, c) Q^*)ᴰ - 𝖺` is covariant under the translations of the fine lattice**
(Supplement `S-eq:step-form`, `S-sec:symbols`): the operator of the first term of the form of the
step at `(θU, θc)` is that at `(U, c)` conjugated by the translation of the functions on the
bonds of the layers (`Data.Transport.blockOperatorOf_eq`). -/
theorem blockOperatorOf_stepG1_torusUnitData_translate {U U' : Config N S.size}
    (hU : translate U (t.cast ((DomainSeq.torus S e he R (n + 1) hn).size_eq_N0_oldSeq n).symm) =
      U')
    (c : Form1 N (SequenceAverages.N0 (torusOldSeq S e he R n hn))) :
    blockOperatorOf hG _ (torusUnitData hG S e he R r n hn U').pair
        ((torusUnitData hG S e he R r n hn U').pair.stepG1 hG (translateForm t c)) =
      (rowsTranslate hd).toLinearEquiv.conj
        (blockOperatorOf hG _ (torusUnitData hG S e he R r n hn U).pair
          ((torusUnitData hG S e he R r n hn U).pair.stepG1 hG c)) :=
  (transport_torusUnitData_translate hG r hd hU).blockOperatorOf_eq
    (stepG1_torusUnitData_translate hd hU c)

/-! ### At a configuration and a current fixed by the translation -/

include hd in
/-- **`G₁(U, c)` commutes with the translations which fix `U` and `c`** (Supplement
`S-sec:symbols`, "Cosets"): `G₁(U, c) = θ G₁(U, c) θ⁻¹`. -/
theorem stepG1_torusUnitData_translate_of_eq {U : Config N S.size}
    (hU : translate U (t.cast ((DomainSeq.torus S e he R (n + 1) hn).size_eq_N0_oldSeq n).symm) =
      U)
    {c : Form1 N (SequenceAverages.N0 (torusOldSeq S e he R n hn))} (hc : translateForm t c = c) :
    (torusUnitData hG S e he R r n hn U).pair.stepG1 hG c =
      (translateForm t).toLinearEquiv.conj
        ((torusUnitData hG S e he R r n hn U).pair.stepG1 hG c) := by
  have h := stepG1_torusUnitData_translate (hG := hG) (r := r) hd hU c
  rwa [hc] at h

/-- **`H₁(U, c)` intertwines the translations which fix `U` and `c`** (Supplement
`S-sec:symbols`, "Cosets"): `H₁(U, c) θ = θ H₁(U, c)`, `θ` acting on the functions on the bonds of
the layers and on the `1`-forms. -/
theorem stepH1_torusUnitData_translate_of_eq {U : Config N S.size}
    (hU : translate U (t.cast ((DomainSeq.torus S e he R (n + 1) hn).size_eq_N0_oldSeq n).symm) =
      U)
    {c : Form1 N (SequenceAverages.N0 (torusOldSeq S e he R n hn))} (hc : translateForm t c = c) :
    (torusUnitData hG S e he R r n hn U).pair.stepH1 hG c =
      (rowsTranslate hd).toLinearEquiv.arrowCongr (translateForm t).toLinearEquiv
        ((torusUnitData hG S e he R r n hn U).pair.stepH1 hG c) := by
  have h := stepH1_torusUnitData_translate (hG := hG) (r := r) hd hU c
  rwa [hc] at h

/-- **`(Q G₁(U, c) Q^*)ᴰ - 𝖺` commutes with the translations which fix `U` and `c`** (Supplement
`S-sec:symbols`, "Cosets"), on the functions on the bonds of the layers. -/
theorem blockOperatorOf_stepG1_torusUnitData_translate_of_eq {U : Config N S.size}
    (hU : translate U (t.cast ((DomainSeq.torus S e he R (n + 1) hn).size_eq_N0_oldSeq n).symm) =
      U)
    {c : Form1 N (SequenceAverages.N0 (torusOldSeq S e he R n hn))} (hc : translateForm t c = c) :
    blockOperatorOf hG _ (torusUnitData hG S e he R r n hn U).pair
        ((torusUnitData hG S e he R r n hn U).pair.stepG1 hG c) =
      (rowsTranslate hd).toLinearEquiv.conj
        (blockOperatorOf hG _ (torusUnitData hG S e he R r n hn U).pair
          ((torusUnitData hG S e he R r n hn U).pair.stepG1 hG c)) := by
  have h := blockOperatorOf_stepG1_torusUnitData_translate (hG := hG) (r := r) hd hU c
  rwa [hc] at h

end Torus

end CoreLean.WilsonLoop
