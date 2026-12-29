module

public import CoreLean.WilsonLoop.Core.BlochNormalisationDilation
public import CoreLean.WilsonLoop.Core.CoarsePlaneWave
public import CoreLean.WilsonLoop.Core.LevelBlochTranslations
public import CoreLean.WilsonLoop.Core.LevelFunctionalIsometry
public import CoreLean.WilsonLoop.Core.LevelOperatorsDilation

/-!
# The terms of the current of the levels under the change of chain

The torus `𝕋_m` of the chain of the step `n + 1` and the torus `𝕋_{m+n-j}` of the chain of the
step `j + 1`, `j ≤ n`, read the same lattices `T^{(i)}`, `i ≤ j + 1`
(`Scales.isDilation_torusChain`; [WL], the proof of `lem:infinite-volume`, the change of units).
Supplement `S-prop:one-loop-window`, Step 2: "`𝒥^{(j)}` … [is a functional] of the fields of the
level `j + 1`".  This file proves that the terms `𝒥^{(j)}_𝒪 = log Z^{(j)}_𝒪 - (F_{j+1,𝒪} - F_{j,𝒪})`
of the current of the level `j` on the Bloch blocks are the same on the two tori, at a
configuration of the second read on the first, with the translations of `T^{(n+1)}` read on the
top lattice `T^{(j+1)}` of the second through `levelTranslationHomCast`:

* the functionals `F_{i,𝒪}`, `i ≤ j + 1`: the operators `h(U)`, `D̄_i`, `Q_i` of the two chains
  are conjugate by the transports of the `𝔤`-valued forms (`levelGaugeAction_cast`,
  `seqComp_levelStep_comp_castForm1L2`, `gaugeInvariantHessian_cast`), which intertwine the
  translations (`towerTranslationHom_levelTranslationHomCast`), so that the functionals on the
  blocks agree (`blochLevelFunctional_eq_of_isometry`);
* the normalisation `log Z^{(j)}_𝒪`: the data of the form of the unit lattice of the two readings
  are dilations of each other, under which the restrictions to the blocks are invariant
  (`Scales.IsDilation.blochLogNormalisation_torusUnitData`, the form being of degree `0`).

So the terms of the current of the two readings agree exactly.

## Main definitions

* `ZeroCouplingSetting.levelTranslationHomCast P n m j hj`: the translations of `T^{(n+1)}` read
  on the top lattice `T^{(j+1)}` of the torus `𝕋_{m+n-j}` of the chain of the step `j + 1`.

## Main statements

* `Scales.IsDilation.cellCentreHom_cast`: the centres of the cells are read alike in the two
  readings of a torus.
* `planeWaveAverage_comp_bondCastEquiv`, `kerAverage_comp_bondCastEquiv`: the averages over `T_θ`
  and over `φ(ker ψ₀)` are transported with the sites.
* `ZeroCouplingSetting.levelSize_add_sub`, `ZeroCouplingSetting.towerConfig_cast`: the lattices
  `T^{(i)}`, `i ≤ j + 1`, of the two chains have the same size, and the fine configurations are
  transports of each other.
* `ZeroCouplingSetting.towerTranslationHom_levelTranslationHomCast`,
  `ZeroCouplingSetting.levelTranslationHom_levelTranslationHomCast`: the translations of the
  levels `i ≤ j + 1` of the two chains are transports of each other.
* `ZeroCouplingSetting.levelBlochFunctional_cast`: **`F_{i,𝒪}`, `i ≤ j + 1`, is the same on the two
  tori.**
* `ZeroCouplingSetting.levelBlochLogNormalisation_cast`: **so is `log Z^{(j)}_𝒪`.**
* `ZeroCouplingSetting.levelBlochCurrentTerm_cast`: **so is `𝒥^{(j)}_𝒪`.**

## References

* Supplement `S-prop:one-loop-window` (Steps 1 and 2), `S-sec:symbols` ("Cosets"),
  `S-def:level-functionals`, `S-eq:current-term`.
* [WL], the proof of `lem:infinite-volume` (the change of units).
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open GaugeGroup LieSpace MultiscaleAverages Representation

/-! ### The centres of the cells in two readings -/

namespace Scales.IsDilation

variable {S S' : Scales} (h : S.IsDilation S')

/-- **The centres of the cells are read alike in the two readings of a torus**: the point of
`T^{(j)}` at the centre of the cell of a point of `T^{(i)}` is the same in both. -/
theorem cellCentreHom_cast {i j : ℕ} (hji : j ≤ i) (hi : i ≤ S.k) (hi' : i ≤ S'.k)
    (a : Site (S.cellNum i)) :
    S'.cellCentreHom hji hi' (a.cast (h.cellNum_eq i)) =
      (S.cellCentreHom hji hi a).cast (h.cellNum_eq j) := by
  rw [eq_comm, S'.eq_cellCentreHom_iff, h.centre_cells_cast (hji.trans hi) (hji.trans hi'),
    h.centre_cells_cast hi hi', centre_cellCentreHom]

end Scales.IsDilation

/-! ### The averages over `T_θ` on lattices of the same size -/

/-- **The average over `φ(ker ψ₀)` is transported with the sites**: reading the field
`⟨B⟩_{φ(ker ψ₀)}` on a lattice of the same size is averaging the field read there over the
transported translations. -/
theorem kerAverage_comp_bondCastEquiv (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K K' : ℕ} [NeZero K] [NeZero K']
    {H : Type*} [AddCommGroup H] (e : K' = K) (φ : H →+ Site K) (ψ₀ : AddChar H ℂ)
    (B : Fin 4 × Site K → E) :
    kerAverage E φ ψ₀ B ∘ Site.bondCastEquiv e =
      kerAverage E ((Site.castAddEquiv e.symm).toAddMonoidHom.comp φ) ψ₀
        (B ∘ Site.bondCastEquiv e) := by
  subst e
  rfl

/-- **The average over `T_θ` is transported with the sites**: reading the field `P_θ B` on a
lattice of the same size is averaging the field read there over the translations of the
transported label. -/
theorem planeWaveAverage_comp_bondCastEquiv (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K K' : ℕ} [NeZero K] [NeZero K']
    (e : K' = K) (θ : Site K) (B : Fin 4 × Site K → E) :
    planeWaveAverage E θ B ∘ Site.bondCastEquiv e =
      planeWaveAverage E (θ.cast e.symm) (B ∘ Site.bondCastEquiv e) := by
  subst e
  simp only [Site.bondCastEquiv_rfl, Equiv.coe_refl, Function.comp_id, Site.cast_rfl]

/-! ### The levels of the two chains -/

namespace ZeroCouplingSetting

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- **The translations of `T^{(n+1)}` read on the top lattice of the chain of the step `j + 1`**:
the translations `levelTranslationHom n m j` of `T^{(n+1)}` on the lattice `T^{(j+1)}` of the torus
`𝕋_m` of the chain of the step `n + 1`, followed by the identification of that lattice with the
top lattice of the torus `𝕋_{m+n-j}` of the chain of the step `j + 1`
(`Scales.cellNum_torusChain_add_sub`). -/
abbrev levelTranslationHomCast (n m j : ℕ) (hj : j ≤ n) :
    Site ((P.chainScales n m).cellNum (n + 1)) →+
      Site ((P.chainScales j (m + (n - j))).cellNum (j + 1)) :=
  (Site.castAddEquiv (Scales.cellNum_torusChain_add_sub hj (j + 1)).symm).toAddMonoidHom.comp
    (P.levelTranslationHom n m j)

variable {P} {n m j : ℕ}

/-- **The lattices `T^{(i)}`, `i ≤ j + 1`, of upstream's towers of the two chains have the same
size** (`MultiscaleAverages.nn_eq_nn`). -/
theorem levelSize_add_sub (hj : j ≤ n) {i : ℕ} (hi : i ≤ j + 1) :
    P.levelSize j (m + (n - j)) i = P.levelSize n m i :=
  nn_eq_nn rfl (Scales.isDilation_torusChain hj).mT_add_k (P.le_chainScales_k _ hi)
    (P.le_chainScales_k _ (by omega))

/-- **The fine configuration of the tower of the step `n + 1` at a configuration of `𝕋_{m+n-j}`
is that of the tower of the step `j + 1`**, transported. -/
theorem towerConfig_cast (hj : j ≤ n) (V : Config N (P.chainScales j (m + (n - j))).size) :
    P.towerConfig n m (V.cast (Scales.isDilation_torusChain hj).symm.size_eq) =
      (P.towerConfig j (m + (n - j)) V).cast (levelSize_add_sub hj (Nat.zero_le _)) := by
  simp only [towerConfig, Config.cast_cast]

/-- **The translations of the levels `i ≤ j + 1` of the two chains are transports of each other**:
the point of `T^{(i)}` at the centre of the cell of a point `a` of `T^{(n+1)}` is the point of
`T^{(i)}` at the centre of the cell of the point of `T^{(j+1)}` at the centre of the cell of `a`
(`Scales.cellCentreHom_comp_cellCentreHom`), and the centres are read alike on the two tori
(`Scales.IsDilation.cellCentreHom_cast`). -/
theorem towerTranslationHom_levelTranslationHomCast (hj : j ≤ n) {i : ℕ} (hi : i ≤ j + 1)
    (a : Site ((P.chainScales n m).cellNum (n + 1))) :
    P.towerTranslationHom n m i a =
      (P.towerTranslationHom j (m + (n - j)) i (P.levelTranslationHomCast n m j hj a)).cast
        (levelSize_add_sub hj hi) := by
  rw [P.towerTranslationHom_apply (by omega), P.towerTranslationHom_apply hi,
    AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, Site.castAddEquiv_apply,
    P.levelTranslationHom_of_le hj,
    (Scales.isDilation_torusChain hj).cellCentreHom_cast hi (P.le_chainScales_k _ (by omega))
      (P.le_chainScales_k _ le_rfl),
    Site.cast_cast, Site.cast_cast, ← AddMonoidHom.comp_apply,
    Scales.cellCentreHom_comp_cellCentreHom]

/-- **The translations of `T^{(j+1)}` of the two chains are transports of each other**: the last
level of the chain of the step `j + 1` reads the translations of `T^{(n+1)}` through
`levelTranslationHomCast` itself (`levelTranslationHom_self`). -/
theorem levelTranslationHom_levelTranslationHomCast (hj : j ≤ n)
    (a : Site ((P.chainScales n m).cellNum (n + 1))) :
    P.levelTranslationHom n m j a =
      (P.levelTranslationHom j (m + (n - j)) j (P.levelTranslationHomCast n m j hj a)).cast
        ((Scales.isDilation_torusChain hj).symm.cellNum_eq (j + 1)) := by
  rw [levelTranslationHom_self, AddMonoidHom.id_apply, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, Site.castAddEquiv_apply, Site.cast_cast, Site.cast_rfl]

variable {H : Type*} [AddCommGroup H] [Fintype H]
  (φ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (ψ₀ : AddChar H ℂ)
  (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀))

/-- **The functionals `F_{i,𝒪}`, `i ≤ j + 1`, of the levels are the same on the two tori**
(Supplement `S-def:level-functionals` on the cosets; [WL], the proof of `lem:infinite-volume`, the
change of units): at a configuration `V` of `𝕋_{m+n-j}` read on `𝕋_m`, with the translations
`φ` of `T^{(n+1)}` read on the levels of the chain of the step `j + 1` through
`levelTranslationHomCast`, `F_{i,𝒪}` of the chain of the step `n + 1` is that of the chain of
the step `j + 1`.  The operators `h(U)`, `Q_i`, `D̄_i` of the two chains are conjugate by the
transports of the `𝔤`-valued forms, which intertwine the translations
(`blochLevelFunctional_eq_of_isometry`). -/
theorem levelBlochFunctional_cast (hj : j ≤ n) (V : Config N (P.chainScales j (m + (n - j))).size)
    {i : ℕ} (hi : i ≤ j + 1) :
    P.levelBlochFunctional n m (fun i ↦ (P.towerTranslationHom n m i).comp φ) ψ₀
        (V.cast (Scales.isDilation_torusChain hj).symm.size_eq) i O =
      P.levelBlochFunctional j (m + (n - j))
        (fun i ↦ (P.towerTranslationHom j (m + (n - j)) i).comp
          ((P.levelTranslationHomCast n m j hj).comp φ)) ψ₀ V i O := by
  have hmk := (Scales.isDilation_torusChain (L := L) (hL := P.odd_L) (h3 := P.three_le_L)
    (e := P.e) (m := m) hj).mT_add_k
  have hh : (P.chainScales j (m + (n - j))).blockRadius = (P.chainScales n m).blockRadius := rfl
  have hk : i ≤ (P.chainScales j (m + (n - j))).k := P.le_chainScales_k _ hi
  have hk' : i ≤ (P.chainScales n m).k := P.le_chainScales_k _ (by omega)
  have hrep {i' : ℕ} (hi' : i' ≤ j + 1) (a : H) :
      ((P.towerTranslationHom n m i').comp φ) a =
        (((P.towerTranslationHom j (m + (n - j)) i').comp
          ((P.levelTranslationHomCast n m j hj).comp φ)) a).cast (levelSize_add_sub hj hi') :=
    P.towerTranslationHom_levelTranslationHomCast hj hi' (φ a)
  unfold levelBlochFunctional
  refine blochLevelFunctional_eq_of_isometry
    (e₀ := castForm1L2 _ (levelSize_add_sub hj (Nat.zero_le _)))
    (eZ := castForm1L2 _ (levelSize_add_sub hj hi)) (eY := castL2 _ (levelSize_add_sub hj hi))
    isUnitary_bondTranslationRep isUnitary_bondTranslationRep isUnitary_bondTranslationRep
    isUnitary_bondTranslationRep
    ((isIntertwiningMap_castForm1L2 _ _ (hrep (Nat.zero_le _))).comp_monoidHom _)
    ((isIntertwiningMap_castForm1L2 _ _ (hrep hi)).comp_monoidHom _)
    ((isIntertwiningMap_castL2 _ _ (hrep hi)).comp_monoidHom _) (fun x ↦ ?_) (fun x ↦ ?_)
    (fun y ↦ ?_) O
  · rw [chainGaugeInvariantHessian, towerConfig_cast hj, gaugeInvariantHessian_cast]
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv]
    exact congrArg _ (congrArg _ (LinearIsometryEquiv.symm_apply_apply _ _))
  · unfold chainLevelStep
    rw [towerConfig_cast hj]
    exact LinearMap.congr_fun
      (seqComp_levelStep_comp_castForm1L2 _ hh hmk _ _ (P.towerConfig j (m + (n - j)) V) hk hk') x
  · unfold chainLevelGaugeAction
    rw [towerConfig_cast hj, levelGaugeAction_cast _ hh hmk _ _ _ hk hk']
    simp only [LinearEquiv.arrowCongr_apply, LinearIsometryEquiv.coe_toLinearEquiv]
    exact congrArg _ (congrArg _ (LinearIsometryEquiv.symm_apply_apply _ _))

/-- **The normalisation `log Z^{(j)}_𝒪` of the step `j + 1` is the same on the two tori**
([WL] `eq:gaussian-normalisation`, the proof of `lem:infinite-volume`, the change of units, on the
Bloch blocks): at a configuration `V` of `𝕋_{m+n-j}` read on `𝕋_m`, with the translations of
`T^{(j+1)}` read through `levelTranslationHomCast`
(`Scales.IsDilation.blochLogNormalisation_torusUnitData`; the block form of
`levelNormalisation_cast`). -/
theorem levelBlochLogNormalisation_cast (hj : j ≤ n)
    (V : Config N (P.chainScales j (m + (n - j))).size) :
    P.levelBlochLogNormalisation n m j hj ((P.levelTranslationHom n m j).comp φ) ψ₀
        (V.cast (Scales.isDilation_torusChain hj).symm.size_eq) O =
      P.levelBlochLogNormalisation j (m + (n - j)) j le_rfl
        ((P.levelTranslationHom j (m + (n - j)) j).comp
          ((P.levelTranslationHomCast n m j hj).comp φ)) ψ₀ V O :=
  (Scales.isDilation_torusChain hj).symm.blochLogNormalisation_torusUnitData _
    Scales.le_mT_torusChain Scales.le_mT_torusChain P.R P.r _ _ ψ₀ O V _
    fun a ↦ P.levelTranslationHom_levelTranslationHomCast hj (φ a)

/-- **The term `𝒥^{(j)}_𝒪` of the current of the level `j` is the same on the two tori**
(Supplement `S-prop:one-loop-window`, Step 2: "`𝒥^{(j)}` … [is a functional] of the fields of the
level `j + 1`"; [WL], the proof of `lem:infinite-volume`, the change of units): at a configuration
`V` of `𝕋_{m+n-j}` read on `𝕋_m`, `𝒥^{(j)}_𝒪` of the chain of the step `n + 1` is `𝒥^{(j)}_𝒪` of
the last level of the chain of the step `j + 1`, with the translations of `T^{(n+1)}` read through
`levelTranslationHomCast` (`levelBlochFunctional_cast` at `j` and `j + 1`,
`levelBlochLogNormalisation_cast`). -/
theorem levelBlochCurrentTerm_cast (hj : j ≤ n)
    (V : Config N (P.chainScales j (m + (n - j))).size) :
    P.levelBlochCurrentTerm n m (fun i ↦ (P.levelTranslationHom n m i).comp φ)
        (fun i ↦ (P.towerTranslationHom n m i).comp φ) ψ₀
        (V.cast (Scales.isDilation_torusChain hj).symm.size_eq) j O =
      P.levelBlochCurrentTerm j (m + (n - j))
        (fun i ↦ (P.levelTranslationHom j (m + (n - j)) i).comp
          ((P.levelTranslationHomCast n m j hj).comp φ))
        (fun i ↦ (P.towerTranslationHom j (m + (n - j)) i).comp
          ((P.levelTranslationHomCast n m j hj).comp φ)) ψ₀ V j O := by
  rw [P.levelBlochCurrentTerm_eq _ _ _ _ hj, P.levelBlochCurrentTerm_eq _ _ _ _ le_rfl,
    levelBlochFunctional_cast φ ψ₀ O hj V le_rfl,
    levelBlochFunctional_cast φ ψ₀ O hj V (Nat.le_succ j),
    levelBlochLogNormalisation_cast φ ψ₀ O hj V]

end ZeroCouplingSetting

end WilsonLoop

end CoreLean
