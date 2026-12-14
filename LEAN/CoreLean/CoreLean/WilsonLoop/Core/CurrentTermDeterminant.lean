import CoreLean.WilsonLoop.Core.LevelCurrents

/-!
# The term of the current as a determinant, at the levels of the chain

Supplement `S-prop:current-terms`, step (b) of its proof, on the tori of the chain.  On the
torus `𝕋_m` of the chain for the step `n + 1`, at the level `j ≤ n` and on the Bloch block `O`
of a coset `𝒪 ≠ ℤp`, the restriction of `log Z^{(j)}` to the block is that of the normalisation
of the form of the step at the current `0`, `log Z_𝒪[Δ^{(j)}(U, 0)]`
(`levelStepBlochLogNormalisation`), plus `𝓕_𝒪(U, J(U))`
(`UnitFormData.blochLogNormalisation_eq_add_currentLogDet`).  This file states the two facts on
the levels at `U(B)` which the source's step (b) adds to it:

* the form `Δ^{(j)}(U(B), 0)` is positive definite near `B = 0`
  (`eventually_posDef_stepUnitForm_zero_levelUnitData_chainLandauConfig`), as it is at `B = 0`,
  where it is the form of the unit lattice at `U = 1`;
* `log Z_𝒪[Δ^{(j)}(U(B), 0)] - log Z^{(j)}[h]_𝒪(U(B))` is constant near `B = 0`
  (`eventuallyConst_levelStepBlochLogNormalisation_sub_log_levelBlochOneLoopFactor`: "at `j = 0`
  the argument of `S-lem:top-representation` gives `⟨B', Δ^{(k)}(U, 0) B'⟩ = ⟨B', Δ_k B'⟩ +
  𝐆^{(2)}(B')` … the integral … is `Z^{(k)}[h]` up to a constant");

and the facts on the data of the levels at a gauge field which the identity needs: the
configuration lies in `G^c`, the current is upstream's current of the configuration, and the
real current `J(U)` of the level reads back as the current of the data
(`levelUnitData_U_mem_complexified`, `levelUnitData_J`, `valForm1L2_levelCurrent`).

## Main definitions

* `ZeroCouplingSetting.levelStepBlochLogNormalisation`: `log Z^{(j)}_𝒪[Δ^{(j)}(U, 0)]`.

## Main statements

* `ZeroCouplingSetting.eventually_posDef_stepUnitForm_zero_levelUnitData_chainLandauConfig`:
  `Δ^{(j)}(U(B), 0)` is positive definite near `B = 0`; **sorried**.
* `eventuallyConst_levelStepBlochLogNormalisation_sub_log_levelBlochOneLoopFactor`
  (in `ZeroCouplingSetting`):
  `log Z_𝒪[Δ^{(j)}(U(B), 0)] - log Z^{(j)}[h]_𝒪(U(B))` is constant near `B = 0`; **sorried**.

## References

* Supplement `S-prop:current-terms` (step (b)), `S-eq:current-term-determinant`,
  `S-lem:top-representation`, `S-cor:one-step`.
-/

open Filter Finset
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup Lattices

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-! ### The data of the levels at a gauge field -/

variable {P} in
/-- **The configuration of the data of a level lies in `G^c`** at a gauge field with values in
`G`, which lies in `G^c` for a connected `G` (`GaugeGroup.carrier_le_complexified`). -/
theorem levelUnitData_U_mem_complexified [ConnectedSpace G.carrier] {n m j : ℕ} (hj : j ≤ n)
    {U : Config N (P.chainScales n m).size} (hU : LatticeKappa.IsGField G U) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 (P.levelSeq n m j hj))) :
    (P.levelUnitData n m j hj U).U μ x ∈ G.complexified :=
  G.carrier_le_complexified ((LatticeKappa.isGField_cast _).2 hU μ x)

/-- **The current of the data of a level is upstream's current of its configuration** (Core
`def:unit-form`(ii)), at its spacing `PairConcrete.aC` (`DomainSeq.cast_current_spacing_zero`). -/
theorem levelUnitData_J (n m j : ℕ) (hj : j ≤ n) (U : Config N (P.chainScales n m).size) :
    (P.levelUnitData n m j hj U).J = current (PairConcrete.aC (P.levelSeq n m j hj))
      G.lieInput_of_compactSpace (P.levelUnitData n m j hj U).U :=
  DomainSeq.cast_current_spacing_zero _ _ j U

variable {P} in
/-- **The real current of a level reads back as the current of its data** at a gauge field with
values in `G`, whose current has its values in `𝔤` (`current_mem_lie_of_isGField`). -/
theorem valForm1L2_levelCurrent {n m j : ℕ} (hj : j ≤ n) {U : Config N (P.chainScales n m).size}
    (hU : LatticeKappa.IsGField G U) :
    LieSpace.valForm1L2 _ _ (P.levelCurrent n m j hj U) = (P.levelUnitData n m j hj U).J := by
  refine LieSpace.valForm1L2_projForm1L2_of_mem fun μ x ↦ ?_
  rw [levelUnitData_J]
  exact current_mem_lie_of_isGField _ (by simp) ((LatticeKappa.isGField_cast _).2 hU) μ x

/-! ### The normalisation of the form of the step at the current `0` -/

/-- **`log Z^{(j)}_𝒪[Δ^{(j)}(U, 0)]`** (Supplement `S-prop:current-terms`(b)): the restriction to
the Bloch block `O` of the normalisation of the form of the step `j + 1` at the current `0`
(`UnitFormData.stepBlochLogNormalisation` at the data `levelUnitData`), the translations of
`T^{(j+1)}` being indexed by `H` through `φ`. -/
abbrev levelStepBlochLogNormalisation (n m j : ℕ) (hj : j ≤ n) {H : Type*} [AddCommGroup H]
    [Fintype H] (φ : H →+ Site ((P.chainScales n m).cellNum (j + 1))) (ψ₀ : AddChar H ℂ)
    (U : Config N (P.chainScales n m).size)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) : ℝ :=
  (P.levelUnitData n m j hj U).stepBlochLogNormalisation G.lieInput_of_compactSpace
    (isTranslationInvariant_sets_torusUnitData _ U) φ ψ₀ O 0

/-- **The form of the step at the current `0` is positive definite near `B = 0`** (Supplement
`S-prop:current-terms`(c): "`𝒫^* Δ^{(k)}(1, 0) 𝒫 = C^{(k)}(1)⁻¹` is invertible"), in the regime, at
every level `i ≤ n` of every torus of the chain which admits the step `n + 1`, at `U(B)`: the form
`B̃ ↦ Re Δ^{(i)}(U(B), 0)(C B̃, C B̃)` on the star bonds.

At `B = 0` the configuration is `1` and its current `J(1) = 0`, so that the form at the current
`0` is the form at the current `J(1)`, which is the form of the unit lattice where the inverses
exist (`stepUnitForm_current_eq_unitForm`,
`eventually_landauInvertible_levelUnitData_chainLandauConfig`), positive definite in the real
regime (`eventually_isRealRegime_levelUnitData_chainLandauConfig`).  The form is built from
`U(B)` by compositions and blockwise inverses which are invertible at `B = 0`, so it is continuous
at `B = 0`, and positive definiteness is an open condition. -/
theorem eventually_posDef_stepUnitForm_zero_levelUnitData_chainLandauConfig
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ i : Fin (n + 1),
        ∀ᶠ B in 𝓝 0, (lieQuadForm G.lieInput_of_compactSpace
          (stepUnitForm G.lieInput_of_compactSpace
            (P.levelUnitData n m i i.is_le (P.chainLandauConfig n m B)) 0)
          (P.levelUnitData n m i i.is_le (P.chainLandauConfig n m B)).proj
          (P.levelSets n m i i.is_le).starBonds).PosDef := by
  have _ := @eventually_landauInvertible_levelUnitData_chainLandauConfig
  have _ := @eventually_isRealRegime_levelUnitData_chainLandauConfig
  sorry

/-- **The normalisation of the form at the current `0` is the one-loop factor up to a constant**
(Supplement `S-prop:current-terms`(b): "At `j = 0` the argument of `S-lem:top-representation`
gives `⟨B', Δ^{(k)}(U, 0) B'⟩ = ⟨B', Δ_k B'⟩ + 𝐆^{(2)}(B')` … so the Gaussian integral over these
directions against `e^{-½ 𝐆^{(2)}}` is a constant, the axial slice has the Faddeev–Popov
determinant one, and the integral `∫ δ(Q̃B') exp[-½ ⟨B', Δ^{(k)}(U, 0) B'⟩] dB'`, which carries the
same Jacobian `𝔧(U)`, is `Z^{(k)}[h]` up to a constant"): in the regime, on every torus of the
chain which admits the step `n + 1`, at every level `j ≤ n`, every label `q` of `T^{(n+1)}` and
every coset `𝒪 ≠ ℤp` of `q`, `log Z^{(j)}_𝒪[Δ^{(j)}(U(B), 0)] - log Z^{(j)}[h]_𝒪(U(B))`
(`levelStepBlochLogNormalisation`, `levelBlochOneLoopFactor`) is constant near `B = 0`.

This is the open part of step (b).  Its truth is the source's argument, which is not checked
here against the Lean objects: the Gaussian integral of the block of `Γ(U, 0)` is formed on the
parametrisation `B' = C B̃` of the constraint, with the Jacobian `|det (L q)_𝒪|⁻¹`, and
`Z^{(j)}[h]_𝒪` with the operators of the levels (`oneLoopFactor`); that the two differ by a
quantity which does not depend on `B` on each block, the dimensions of the blocks and the volumes
of the gauge directions being the same at every `B`, is the claim. -/
theorem eventuallyConst_levelStepBlochLogNormalisation_sub_log_levelBlochOneLoopFactor
    [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          ∀ O ∈ (planeWave q).nonzeroBlochPairs,
            EventuallyConst (fun B ↦ P.levelStepBlochLogNormalisation n m j hj
                (P.levelTranslationHom n m j) (planeWave q) (P.windowConfig n m q B) O -
              Real.log (P.levelBlochOneLoopFactor n m (P.towerTranslationHom n m) (planeWave q)
                (P.windowConfig n m q B) j O)) (𝓝 0) := by
  sorry

end ZeroCouplingSetting

end CoreLean.WilsonLoop
