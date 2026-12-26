module

public import CoreLean.WilsonLoop.Core.AverageDomain
public import CoreLean.WilsonLoop.Core.LandauBlochNormalisation
public import CoreLean.WilsonLoop.Core.LevelBlochFunctional

/-!
# The translations of the top lattice on the levels of the chain

Supplement `S-sec:symbols` ("Cosets") and Step 1 of `S-prop:one-loop-window`: the levels of the
step `n + 1` on the torus `𝕋_m` are decomposed into the Bloch cosets of a momentum of the top
lattice `T^{(n+1)}`, so the translations of every level `T^{(j)}` are those of `T^{(n+1)}`, read
on `T^{(j)}`: the translation by `a ∈ T^{(n+1)}` is the translation of `T^{(j)}` by the point at
the centre of the cell of `a`, which is `L^{n+1-j} a`.  This file defines this family on
upstream's tower of lattices (`towerTranslationHom`, from the centres of the cells,
`Scales.cellCentreHom`), relates it to the family
`levelTranslationHom` on which the normalisations are restricted (`ψ_{j+1} = φ_j`, hence
`ψ_j = L φ_j`), and proves what the coset machinery asks of it:

* the steps intertwine it, `L ψ_{j+1} = ψ_j` (`up_towerTranslationHom`);
* at a configuration invariant under the lift of a translation of `T^{(n+1)}`, every averaged
  configuration `M^j(U)` is invariant under its translation of `T^{(j)}`
  (`IsTopTranslationInvariant`, `translate_Mpow_towerTranslationHom`, from
  `MultiscaleAverages.Mpow_translate`), so that the operators `h(U)`, `Q̃_j`, `D̄_j` of the levels
  commute with `T_p` (`isKerIntertwining_chainLevelStep` and its companions), in particular at
  `U(B)` for `B` near `0`
  (`eventually_isKerIntertwining_chainLevelOperators_chainLandauConfig`);
* the telescoping of `Σ_{j ≤ n} log Z^{(j)}` along `U_{n+1}(e^{iB})` holds with the functionals
  `F_j` and the terms of the current `𝒥^{(j)}` of the operators of the levels at `U(B)`, all
  translations being read from one homomorphism into `T^{(n+1)}`
  (`eventually_sum_log_levelNormalisation_chainMinimiser_eq_add_levelBlochFunctional`).

## Main definitions

* `CoreLean.WilsonLoop.ZeroCouplingSetting.towerTranslationHom P n m j`: **`ψ_j`**, the
  translations of `T^{(n+1)}` read on the lattice `T^{(j)}` of upstream's tower, `j ≤ n + 1`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.IsTopTranslationInvariant P n m U a`: the fine
  configuration `U` is fixed by the lift of the translation by `a ∈ T^{(n+1)}`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.windowConfig P n m q B`: `U(B)` at the average of `B`
  over the translations `T_p`, a configuration invariant under them.

## Main statements

* `ZeroCouplingSetting.towerTranslationHom_succ`: `ψ_{j+1} = φ_j` (`levelTranslationHom`).
* `ZeroCouplingSetting.towerTranslationHom_injective`: `ψ_j` is injective.
* `ZeroCouplingSetting.up_towerTranslationHom`, `up_cast_levelTranslationHom`: `L ψ_{j+1} = ψ_j`
  and `ψ_j = L φ_j`.
* `ZeroCouplingSetting.towerTranslationHom_intCast`: `ψ_j` multiplies the integer coordinates by
  `L^{n+1-j}`.
* `ZeroCouplingSetting.towerTranslationHom_zero`: on the fine lattice, `ψ_0 a` is the centre of
  the cell of `a`.
* `ZeroCouplingSetting.isUnitary_levelBondRep`, `isComplexification_levelBondRep`: the
  translations of the top lattice on the fields of the levels are unitary, and complexify to those
  of the complex fields.
* `ZeroCouplingSetting.isTopTranslationInvariant_iff_translate`,
  `ZeroCouplingSetting.translate_Mpow_towerTranslationHom`: the averaged configurations of an
  invariant configuration are invariant.
* `ZeroCouplingSetting.isKerIntertwining_chainLevelStep`,
  `isKerIntertwining_chainLevelGaugeAction`, `isKerIntertwining_chainGaugeInvariantHessian`: the
  operators of the levels commute with `T_p = ker ψ₀`.
* `eventually_isKerIntertwining_chainLevelOperators_chainLandauConfig`: **the operators of the
  levels at `U(B)` commute with the translations which fix `B`**.
* `eventually_sum_log_levelNormalisation_chainMinimiser_eq_add_levelBlochFunctional`: **the
  telescoping of Step 1 at the operators of the levels at `U(B)`**.

## Implementation notes

* `ψ_j` is defined through the centres of the cells (`Scales.cellCentreHom`), uniformly in
  `j ≤ n + 1`, rather than as the iterate of `up`: the centres are additive, and every identity
  follows from those of `Scales.cellCentreHom` (`Scales.up_cast_cellCentreHom_succ`: `L y` has the
  centre of `y`).  Above `n + 1` it is `0`.  The family `φ_j = levelTranslationHom` of the
  normalisations is the same reading, on the lattices of the scales (`towerTranslationHom_succ`);
  the terms of the current `levelBlochCurrentTerm` still take both families, and deriving `φ` from
  `ψ` there is left to a later refactor.
* `Q̃_j` here is `L²` times the real compression of the step `Q(M^j U)` of the levels
  (`chainLevelStep`; the factor is that of `Core/LevelOperators.lean`, "Units and
  normalisation"), not the Supplement's `\tilde Q`, the plain average.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-prop:one-loop-window` (Step 1,
  `S-eq:window-identity`), `S-def:level-functionals`, `S-eq:current-term`.
* Core `lem:average`(iv), `def:lattices`.
-/

@[expose] public section

open Filter Finset
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup MultiscaleAverages StraightExtension

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-! ### The translations of the top lattice on the tower -/

/-- The levels `j ≤ n + 1` are orders of averages of the torus of the step `n + 1`. -/
theorem le_chainScales_k {n j : ℕ} (m : ℕ) (hj : j ≤ n + 1) : j ≤ (P.chainScales n m).k :=
  hj.trans_eq (P.chainScales_k n m).symm

/-- **The translations of `T^{(n+1)}` read on the lattice `T^{(j)}` of upstream's tower**, `ψ_j`
(Supplement `S-sec:symbols`, "Cosets", Step 1 of `S-prop:one-loop-window`), on the torus `𝕋_m` of
the chain for the step `n + 1`: the point of `T^{(j)}`, `j ≤ n + 1`, at the centre of the cell of
`a ∈ T^{(n+1)}` (`Scales.cellCentreHom`), which is `L^{n+1-j} a`, read on the lattice of the tower
along `cellNum j = nn j`; `0` above the step.  The family satisfies `L ψ_{j+1} = ψ_j`
(`up_towerTranslationHom`) and `ψ_{j+1} = φ_j` for the translations `φ_j = levelTranslationHom` of
the normalisations (`towerTranslationHom_succ`). -/
def towerTranslationHom (n m j : ℕ) :
    Site ((P.chainScales n m).cellNum (n + 1)) →+ Site (P.levelSize n m j) :=
  if hj : j ≤ n + 1 then
    (Site.castAddEquiv (Scales.cellNum_eq_nn (P.le_chainScales_k m hj))).toAddMonoidHom.comp
      ((P.chainScales n m).cellCentreHom hj (P.succ_le_chainScales_k m (Fin.last n)))
  else 0

/-- `ψ_j a`, `j ≤ n + 1`, is the point of `T^{(j)}` at the centre of the cell of `a`, read on the
lattice of the tower. -/
theorem towerTranslationHom_apply {n m j : ℕ} (hj : j ≤ n + 1)
    (a : Site ((P.chainScales n m).cellNum (n + 1))) :
    P.towerTranslationHom n m j a =
      ((P.chainScales n m).cellCentreHom hj (P.succ_le_chainScales_k m (Fin.last n)) a).cast
        (Scales.cellNum_eq_nn (P.le_chainScales_k m hj)) := by
  simp only [towerTranslationHom, hj, ↓reduceDIte]
  rfl

/-- **The translations of the levels through `θ`**: the level `i` is translated by `ψ_i ∘ θ`,
`ψ_i` the translations `towerTranslationHom` of `T^{(n+1)}` on `T^{(i)}`. -/
abbrev towerTranslationFamily (n m : ℕ) {H : Type*} [AddCommGroup H]
    (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (i : ℕ) :
    H →+ Site (P.levelSize n m i) :=
  (P.towerTranslationHom n m i).comp θ

/-- Through the identity, the translations of the levels are the `ψ_i`. -/
@[simp]
theorem towerTranslationFamily_id (n m : ℕ) :
    P.towerTranslationFamily n m (AddMonoidHom.id _) = P.towerTranslationHom n m :=
  rfl

/-- **The translations `ψ_j`, `j ≤ n + 1`, are injective**: the reading of the centres of the cells
is injective (`Scales.cellCentreHom_injective`). -/
theorem towerTranslationHom_injective {n m j : ℕ} (hj : j ≤ n + 1) :
    Function.Injective (P.towerTranslationHom n m j) := by
  simp only [towerTranslationHom, hj, ↓reduceDIte, AddMonoidHom.coe_comp]
  exact (AddEquiv.injective _).comp (Scales.cellCentreHom_injective _ _ _)

/-- **`ψ_j a` is the point of `T^{(j)}` whose cell has the centre of the cell of `a`.** -/
theorem towerTranslationHom_eq_cast_of_centre {n m j : ℕ} (hj : j ≤ n + 1)
    {a : Site ((P.chainScales n m).cellNum (n + 1))} {x : Site ((P.chainScales n m).cellNum j)}
    (hx : ((P.chainScales n m).cells j (P.le_chainScales_k m hj)).centre x =
      ((P.chainScales n m).cells (n + 1) (P.succ_le_chainScales_k m (Fin.last n))).centre a) :
    P.towerTranslationHom n m j a = x.cast (Scales.cellNum_eq_nn (P.le_chainScales_k m hj)) := by
  rw [P.towerTranslationHom_apply hj, Site.cast_inj, eq_comm, Scales.eq_cellCentreHom_iff]
  exact hx

/-- **`ψ_{j+1} = φ_j`**: the translations of `T^{(n+1)}` on the lattice `T^{(j+1)}` of the tower are
those through which the normalisation of the step `j + 1` is restricted to the cosets
(`levelTranslationHom`), read along `cellNum (j + 1) = nn (j + 1)`. -/
theorem towerTranslationHom_succ {n m j : ℕ} (hj : j ≤ n)
    (a : Site ((P.chainScales n m).cellNum (n + 1))) :
    P.towerTranslationHom n m (j + 1) a =
      (P.levelTranslationHom n m j a).cast
        (Scales.cellNum_eq_nn (P.succ_le_chainScales_k m ⟨j, Nat.lt_succ_of_le hj⟩)) :=
  P.towerTranslationHom_eq_cast_of_centre (Nat.succ_le_succ hj)
    (P.centre_levelTranslationHom m ⟨j, Nat.lt_succ_of_le hj⟩ a)

/-- **`L ψ_{j+1} = ψ_j`**: upstream's `up` from `T^{(j+1)}` to `T^{(j)}` maps the translations of
the top lattice on `T^{(j+1)}` to those on `T^{(j)}`, at every level `j + 1 ≤ n + 1`
(`Scales.up_cast_cellCentreHom_succ`).  This is the hypothesis under which
the steps `Q̃_j` intertwine the translations of the levels (`isIntertwiningMap_levelStep`). -/
theorem up_towerTranslationHom {n m j : ℕ} (hj : j ≤ n)
    (a : Site ((P.chainScales n m).cellNum (n + 1))) :
    up (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k j
        (P.towerTranslationHom n m (j + 1) a) =
      P.towerTranslationHom n m j a := by
  rw [P.towerTranslationHom_apply (Nat.succ_le_succ hj),
    P.towerTranslationHom_apply (Nat.le_succ_of_le hj)]
  exact Scales.up_cast_cellCentreHom_succ _ (Nat.succ_le_succ hj) _ a

/-- **The translations of `T^{(n+1)}` on the level `j` of the tower in integer coordinates**:
`ψ_j` multiplies the integer coordinates by `L^{n+1-j}` (`Scales.cellCentreHom_apply`,
`blockCtr_eq_intCast`). -/
theorem towerTranslationHom_intCast {n m j : ℕ} (hj : j ≤ n + 1) (z : Fin 4 → ℤ) :
    P.towerTranslationHom n m j (fun μ ↦ (z μ : ZMod ((P.chainScales n m).cellNum (n + 1)))) =
      fun μ ↦ ((L ^ (n + 1 - j) * z μ : ℤ) : ZMod (P.levelSize n m j)) := by
  have hk := P.succ_le_chainScales_k m (Fin.last n)
  rw [P.towerTranslationHom_apply hj, ← Site.cast_intCast
    (Scales.cellNum_eq_nn (P.le_chainScales_k m hj))]
  congr 1
  funext μ
  rw [Scales.cellCentreHom_apply]
  exact_mod_cast blockCtr_eq_intCast
    ((P.chainScales n m).L_pow_sub_mul_cellNum hj (hk.trans (Nat.le_add_left _ _))) rfl

/-- **`ψ_j = L φ_j`** (Step 1 of `S-prop:one-loop-window`): the translations of `T^{(n+1)}` on the
lattice `T^{(j)}` of the tower are `L` times those on `T^{(j+1)}` through which the normalisation
of the step `j + 1` is restricted (`levelTranslationHom`). -/
theorem up_cast_levelTranslationHom {n m j : ℕ} (hj : j ≤ n)
    (a : Site ((P.chainScales n m).cellNum (n + 1))) :
    up (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k j
        ((P.levelTranslationHom n m j a).cast
          (Scales.cellNum_eq_nn (P.succ_le_chainScales_k m ⟨j, Nat.lt_succ_of_le hj⟩))) =
      P.towerTranslationHom n m j a := by
  rw [← P.towerTranslationHom_succ hj, P.up_towerTranslationHom hj]

/-- **On the fine lattice `ψ_0 a` is the centre of the cell of `a`**, read on upstream's lattice
`T^{(0)}` along `size = nn 0`. -/
theorem towerTranslationHom_zero (n m : ℕ) (a : Site ((P.chainScales n m).cellNum (n + 1))) :
    P.towerTranslationHom n m 0 a =
      (((P.chainScales n m).cells (n + 1) (P.succ_le_chainScales_k m (Fin.last n))).centre a).cast
        (P.chainScales n m).size_eq_nn := by
  refine (P.towerTranslationHom_eq_cast_of_centre (Nat.zero_le _)
    ((P.chainScales n m).centre_cells_zero_cast _)).trans ?_
  exact Site.cast_cast _ _ _

/-! ### The averaged configurations of an invariant configuration -/

/-- **A fine configuration invariant under a translation of the top lattice** (Supplement
`S-sec:symbols`, "Cosets", `S-lem:top-taylor`(i)): on the torus `𝕋_m` of the chain for the step
`n + 1`, the lift to the fine lattice of the translation by `a ∈ T^{(n+1)}` fixes `U`. -/
def IsTopTranslationInvariant (n m : ℕ) (U : Config N (P.chainScales n m).size)
    (a : Site ((P.chainScales n m).cellNum (n + 1))) : Prop :=
  AverageHolo.act (((P.chainScales n m).cells (n + 1)
    (P.succ_le_chainScales_k m (Fin.last n))).liftSymm (LatticeSymm.translation a)).bond U = U

/-- **`U` is invariant under the translation by `a` of the top lattice iff the fine configuration
read on the tower is invariant under `ψ_0 a`**: the inverse of the lift is the translate by the
centre of `a` (`CubeGrid.act_liftSymm_translation_inv`). -/
theorem isTopTranslationInvariant_iff_translate {n m : ℕ} {U : Config N (P.chainScales n m).size}
    {a : Site ((P.chainScales n m).cellNum (n + 1))} :
    P.IsTopTranslationInvariant n m U a ↔
      translate (P.towerConfig n m U) (P.towerTranslationHom n m 0 a) = P.towerConfig n m U := by
  have e := CubeGrid.act_liftSymm_translation_inv
    ((P.chainScales n m).cells (n + 1) (P.succ_le_chainScales_k m (Fin.last n))) a U
  rw [IsTopTranslationInvariant, ← LatticeSymm.act_inv_eq_self_iff, e, towerTranslationHom_zero,
    towerConfig, ← Config.cast_translate]
  refine ⟨congrArg _, fun h ↦ ?_⟩
  simpa only [Config.cast_cast, Config.cast_rfl] using
    congrArg (Config.cast (P.chainScales n m).size_eq_nn.symm) h

/-- **The fine configuration read on the tower is invariant under `ψ_0 a`** when it is invariant
under the lift of the translation by `a ∈ T^{(n+1)}`. -/
theorem translate_towerConfig_towerTranslationHom {n m : ℕ}
    {U : Config N (P.chainScales n m).size} {a : Site ((P.chainScales n m).cellNum (n + 1))}
    (hU : P.IsTopTranslationInvariant n m U a) :
    translate (P.towerConfig n m U) (P.towerTranslationHom n m 0 a) = P.towerConfig n m U :=
  P.isTopTranslationInvariant_iff_translate.1 hU

/-- **The averaged configurations of an invariant configuration are invariant** (Supplement
`S-sec:symbols`, "Cosets": "every operator above is a translation-covariant function of the
background"; Core `lem:average`(iv)): if `U` is invariant under the lift of the translation by
`a ∈ T^{(n+1)}`, then every `M^j(U)`, `j ≤ n + 1`, is invariant under the translation by `ψ_j a`
of `T^{(j)}`, for any domain `inN` and logarithm `log` of the averages
(`MultiscaleAverages.Mpow_translate`, with `L ψ_{j+1} = ψ_j`). -/
theorem translate_Mpow_towerTranslationHom (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
    (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ) {n m : ℕ}
    {U : Config N (P.chainScales n m).size} {a : Site ((P.chainScales n m).cellNum (n + 1))}
    (hU : P.IsTopTranslationInvariant n m U a) {j : ℕ} (hj : j ≤ n + 1) :
    translate (Mpow (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k
        inN log (P.towerConfig n m U) j) (P.towerTranslationHom n m j a) =
      Mpow (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k inN log
        (P.towerConfig n m U) j := by
  have e := Mpow_translate (P.chainScales n m).blockRadius (P.chainScales n m).mT
    (P.chainScales n m).k inN log (J := n + 1) le_rfl
    (fun j ↦ P.towerTranslationHom n m j a)
    (fun j hj ↦ P.up_towerTranslationHom (Nat.le_of_lt_succ hj) a) (P.towerConfig n m U) j hj
  rw [P.translate_towerConfig_towerTranslationHom hU] at e
  exact e.symm

/-! ### The translations of the top lattice on the fields of the levels -/

section Reps

variable {H : Type*} [AddCommGroup H]

/-- **The translations of the top lattice on the `𝔤`-valued `0`-forms of the level `j`**
(Supplement `S-sec:symbols`, "Cosets"): `siteTranslationRep (ψ_j ∘ θ)` for `θ : H →+ T^{(n+1)}`
and the translations `ψ_j` of `T^{(n+1)}` read on the level `j` (`towerTranslationHom`). -/
abbrev levelSiteRep (n m : ℕ) (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ) :
    Representation ℝ (Multiplicative H)
      (LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j))) :=
  siteTranslationRep ((P.towerTranslationHom n m j).comp θ) G.lieInput_of_compactSpace

/-- **The translations of the top lattice on the `𝔤`-valued `1`-forms of the level `j`**:
`bondTranslationRep (ψ_j ∘ θ)` (`towerTranslationHom`). -/
abbrev levelBondRep (n m : ℕ) (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ) :
    Representation ℝ (Multiplicative H)
      (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j))) :=
  bondTranslationRep ((P.towerTranslationHom n m j).comp θ) G.lieInput_of_compactSpace

theorem isUnitary_levelSiteRep (n m : ℕ) (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1)))
    (j : ℕ) : (P.levelSiteRep n m θ j).IsUnitary :=
  isUnitary_siteTranslationRep

theorem isUnitary_levelBondRep (n m : ℕ) (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1)))
    (j : ℕ) : (P.levelBondRep n m θ j).IsUnitary :=
  isUnitary_bondTranslationRep

/-- **The translations of the top lattice on the `ℓ²` fields of the level `j` complexify to the
translations of the complex fields** (`isComplexification_bondTranslationRep`). -/
theorem isComplexification_levelBondRep (n m : ℕ)
    (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ) :
    (RealForm.piLp (fun _ : Fin 4 × Site (P.levelSize n m j) ↦
        LieSpace.realForm G.lieInput_of_compactSpace) 2).IsComplexification
      (P.levelBondRep n m θ j)
      (complexBondTranslationRep ((P.towerTranslationHom n m j).comp θ)
        G.lieInput_of_compactSpace) :=
  isComplexification_bondTranslationRep _ _

end Reps

/-! ### The operators of the levels commute with `T_p` -/

variable {n m : ℕ} {H : Type*} [AddCommGroup H]
  {θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))} {ψ₀ : AddChar H ℂ}
  {U : Config N (P.chainScales n m).size}

/-- **`Q̃_j` at an invariant configuration commutes with the translations** (Supplement
`S-sec:symbols`, "Cosets"): if `U` is invariant under the lifts of the translations `θ y` of the
top lattice, the step `Q̃_j`, `j + 1 ≤ n + 1`, intertwines the translations `ψ_j ∘ θ` and
`ψ_{j+1} ∘ θ` of the levels (`isIntertwiningMap_levelStep`). -/
theorem isIntertwiningMap_chainLevelStep (hU : ∀ y, P.IsTopTranslationInvariant n m U (θ y))
    {j : ℕ} (hj : j ≤ n) :
    (bondTranslationRep ((P.towerTranslationHom n m j).comp θ)
        G.lieInput_of_compactSpace).IsIntertwiningMap
      (bondTranslationRep ((P.towerTranslationHom n m (j + 1)).comp θ) G.lieInput_of_compactSpace)
      (P.chainLevelStep n m U j) := by
  simpa only [MonoidHom.comp_id] using
    isIntertwiningMap_levelStep (fun j ↦ (P.towerTranslationHom n m j).comp θ) (MonoidHom.id _)
      (Nat.lt_succ_of_le hj) (fun g ↦ P.up_towerTranslationHom hj (θ g))
      fun k ↦ P.translate_Mpow_towerTranslationHom _ _ (hU k.toAdd) (Nat.le_succ_of_le hj)

/-- **`D̄_j` at an invariant configuration commutes with the translations** (Supplement
`S-sec:symbols`, "Cosets"), at every level `j ≤ n + 1` (`isIntertwiningMap_levelGaugeAction`). -/
theorem isIntertwiningMap_chainLevelGaugeAction
    (hU : ∀ y, P.IsTopTranslationInvariant n m U (θ y)) {j : ℕ} (hj : j ≤ n + 1) :
    (siteTranslationRep ((P.towerTranslationHom n m j).comp θ)
        G.lieInput_of_compactSpace).IsIntertwiningMap
      (bondTranslationRep ((P.towerTranslationHom n m j).comp θ) G.lieInput_of_compactSpace)
      (P.chainLevelGaugeAction n m U j) := by
  simpa only [MonoidHom.comp_id] using
    isIntertwiningMap_levelGaugeAction (fun j ↦ (P.towerTranslationHom n m j).comp θ)
      (MonoidHom.id _) fun k ↦ P.translate_Mpow_towerTranslationHom _ _ (hU k.toAdd) hj

/-- **`h(U) = (1 - Π_D) 𝐇 (1 - Π_D)` at an invariant configuration commutes with the
translations** (Supplement `S-sec:symbols`, "Cosets"; `isIntertwiningMap_gaugeInvariantHessian`). -/
theorem isIntertwiningMap_chainGaugeInvariantHessian
    (hU : ∀ y, P.IsTopTranslationInvariant n m U (θ y)) :
    (bondTranslationRep ((P.towerTranslationHom n m 0).comp θ)
        G.lieInput_of_compactSpace).IsIntertwiningMap
      (bondTranslationRep ((P.towerTranslationHom n m 0).comp θ) G.lieInput_of_compactSpace)
      (P.chainGaugeInvariantHessian n m U) := by
  simpa only [MonoidHom.comp_id] using
    isIntertwiningMap_gaugeInvariantHessian (U := P.towerConfig n m U)
      (φ₀ := (P.towerTranslationHom n m 0).comp θ) (MonoidHom.id _)
      fun _ ↦ P.translate_towerConfig_towerTranslationHom (hU _)

/-- **`Q̃_j` at an invariant configuration commutes with `T_p`** (Supplement `S-sec:symbols`,
"Cosets"): if `U` is invariant under the lifts of the translations `θ y`, `y ∈ T_p = ker ψ₀`, of
the top lattice, the step `Q̃_j`, `j + 1 ≤ n + 1`, intertwines the translations `ψ_j ∘ θ` and
`ψ_{j+1} ∘ θ` of the levels restricted to `T_p` (`isIntertwiningMap_chainLevelStep` along
`ker ψ₀ → H`). -/
theorem isKerIntertwining_chainLevelStep
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y))
    {j : ℕ} (hj : j ≤ n) :
    (bondTranslationRep ((P.towerTranslationHom n m j).comp θ)
        G.lieInput_of_compactSpace).IsKerIntertwining
      (bondTranslationRep ((P.towerTranslationHom n m (j + 1)).comp θ) G.lieInput_of_compactSpace)
      ψ₀ (P.chainLevelStep n m U j) := by
  have h := P.isIntertwiningMap_chainLevelStep (θ := θ.comp ψ₀.ker.subtype) (fun y ↦ hU _ y.2) hj
  rwa [← AddMonoidHom.comp_assoc, ← AddMonoidHom.comp_assoc, bondTranslationRep_comp,
    bondTranslationRep_comp] at h

/-- **`D̄_j` at an invariant configuration commutes with `T_p`** (Supplement `S-sec:symbols`,
"Cosets"), at every level `j ≤ n + 1` (`isIntertwiningMap_chainLevelGaugeAction`). -/
theorem isKerIntertwining_chainLevelGaugeAction
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y))
    {j : ℕ} (hj : j ≤ n + 1) :
    (siteTranslationRep ((P.towerTranslationHom n m j).comp θ)
        G.lieInput_of_compactSpace).IsKerIntertwining
      (bondTranslationRep ((P.towerTranslationHom n m j).comp θ) G.lieInput_of_compactSpace)
      ψ₀ (P.chainLevelGaugeAction n m U j) := by
  have h := P.isIntertwiningMap_chainLevelGaugeAction (θ := θ.comp ψ₀.ker.subtype)
    (fun y ↦ hU _ y.2) hj
  rwa [← AddMonoidHom.comp_assoc, siteTranslationRep_comp, bondTranslationRep_comp] at h

/-- **`h(U) = (1 - Π_D) 𝐇 (1 - Π_D)` at an invariant configuration commutes with `T_p`**
(Supplement `S-sec:symbols`, "Cosets"; `isIntertwiningMap_chainGaugeInvariantHessian`). -/
theorem isKerIntertwining_chainGaugeInvariantHessian
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) :
    (bondTranslationRep ((P.towerTranslationHom n m 0).comp θ)
        G.lieInput_of_compactSpace).IsKerIntertwining
      (bondTranslationRep ((P.towerTranslationHom n m 0).comp θ) G.lieInput_of_compactSpace)
      ψ₀ (P.chainGaugeInvariantHessian n m U) := by
  have h := P.isIntertwiningMap_chainGaugeInvariantHessian (θ := θ.comp ψ₀.ker.subtype)
    fun y ↦ hU _ y.2
  rwa [← AddMonoidHom.comp_assoc, bondTranslationRep_comp] at h

/-- **`U(B)` read on the fields of the cosets of `p`** (Supplement `S-prop:one-loop-window`,
Step 1; `S-sec:symbols`, "Cosets"): the configuration in the Landau gauge of the top level
(`chainLandauConfig`) at the average of `B` over the translations `T_p` of `T^{(n+1)}` which fix the
plane wave of `q` (`planeWaveAverage`).  It is invariant under `T_p`, and it is `U(B)` at the
fields invariant under `T_p`. -/
abbrev windowConfig (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    Config N (P.chainScales n m).size :=
  P.chainLandauConfig n m (planeWaveAverage _ q B)

/-- **`U(0) = 1` on the fields of the cosets** (`chainLandauConfig_zero`). -/
@[simp]
theorem windowConfig_zero (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) :
    P.windowConfig n m q 0 = 1 := by
  rw [windowConfig, map_zero, chainLandauConfig_zero]

end ZeroCouplingSetting

/-! ### The operators of the levels at `U(B)` commute with `T_p` -/

/-- **The operators of the levels at `U(B)` commute with the translations which fix `B`**
(Supplement `S-prop:one-loop-window`, Step 1: "The configuration `U(τ)` is invariant under the
translations of `T^{(k)}` which fix `B`, so that every operator in these factors commutes with
them"; `S-sec:symbols`, "Cosets"): in the regime, on every torus of the chain,
for the real fields `B` of `T^{(n+1)}` near `0`, for every group `H` acting on
`T^{(n+1)}` by the translations `θ` and every character `ψ₀` of `H` whose kernel `T_p` fixes `B`,
the operators `h(U(B))`, `Q̃_j(U(B))`, `j ≤ n`, and `D̄_j(U(B))`, `j ≤ n + 1`, intertwine the
translations `ψ_j ∘ θ` of the levels restricted to `T_p`: `U(B)` is invariant under the lifts of
these translations (`eventually_act_levelLandauConfig_eq_self`). -/
theorem eventually_isKerIntertwining_chainLevelOperators_chainLandauConfig
    [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ᶠ B in 𝓝 0, ∀ {H : Type*} [AddCommGroup H]
        (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (ψ₀ : AddChar H ℂ),
        (∀ y ∈ ψ₀.ker, (LatticeSymm.translation (θ y)).fieldEquiv _ B = B) →
          (bondTranslationRep ((P.towerTranslationHom n m 0).comp θ)
              G.lieInput_of_compactSpace).IsKerIntertwining
            (bondTranslationRep ((P.towerTranslationHom n m 0).comp θ)
              G.lieInput_of_compactSpace) ψ₀
            (P.chainGaugeInvariantHessian n m (P.chainLandauConfig n m B)) ∧
          (∀ j ≤ n, (bondTranslationRep ((P.towerTranslationHom n m j).comp θ)
              G.lieInput_of_compactSpace).IsKerIntertwining
            (bondTranslationRep ((P.towerTranslationHom n m (j + 1)).comp θ)
              G.lieInput_of_compactSpace) ψ₀
            (P.chainLevelStep n m (P.chainLandauConfig n m B) j)) ∧
          ∀ j ≤ n + 1, (siteTranslationRep ((P.towerTranslationHom n m j).comp θ)
              G.lieInput_of_compactSpace).IsKerIntertwining
            (bondTranslationRep ((P.towerTranslationHom n m j).comp θ)
              G.lieInput_of_compactSpace) ψ₀
            (P.chainLevelGaugeAction n m (P.chainLandauConfig n m B) j) := by
  filter_upwards [eventually_act_levelLandauConfig_eq_self] with P hP n m
  filter_upwards [hP n m n le_rfl] with B hB H _ θ ψ₀ hθ
  have hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m (P.chainLandauConfig n m B) (θ y) :=
    fun y hy ↦ hB (θ y) (hθ y hy)
  exact ⟨P.isKerIntertwining_chainGaugeInvariantHessian hU,
    fun j hj ↦ P.isKerIntertwining_chainLevelStep hU hj,
    fun j hj ↦ P.isKerIntertwining_chainLevelGaugeAction hU hj⟩

/-! ### The telescoping at the operators of the levels at `U(B)` -/

/-- **The sum over the levels of `log Z^{(j)}(U_{n+1}(e^{iB}))` telescopes at the operators of the
levels at `U(B)`** (Supplement `S-prop:one-loop-window`, Step 1, the left side of
`S-eq:window-identity` before the coefficients of the second order are taken): in the regime, on
every torus of the chain, for the real fields `B` of `T^{(n+1)}` near
`0`, for every finite group `H` acting on `T^{(n+1)}` by the translations `θ` and every character
`ψ₀` of `H` whose kernel `T_p` fixes `B`, `Σ_{j ≤ n} log Z^{(j)}(U_{n+1}(e^{iB}))` is
`Σ_{j ≤ n} log Z^{(j)}_{ℤp}(U(B)) + F_{n+1} - F_0 + 𝒥_{n+1}`, with
`F_j = Σ_{𝒪 ≠ ℤp} F_{j,𝒪}(U(B))` (`levelBlochFunctional`) and
`𝒥_{n+1} = Σ_{j ≤ n} Σ_{𝒪 ≠ ℤp} 𝒥^{(j)}_𝒪(U(B))` (`levelBlochCurrentTerm`) formed with the
operators `h`, `Q̃_j`, `D̄_j` of the levels at `U(B)`.  All the translations are those of the top
lattice: `φ_j ∘ θ` (`levelTranslationHom`) for the normalisations and `ψ_j ∘ θ`
(`towerTranslationHom`) for the functionals
(`eventually_sum_log_levelNormalisation_chainMinimiser_eq_add` at these data). -/
theorem eventually_sum_log_levelNormalisation_chainMinimiser_eq_add_levelBlochFunctional
    [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ᶠ B in 𝓝 0, ∀ {H : Type*} [AddCommGroup H] [Fintype H]
        (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (ψ₀ : AddChar H ℂ),
        (∀ y ∈ ψ₀.ker, (LatticeSymm.translation (θ y)).fieldEquiv _ B = B) →
          ∑ j : Fin (n + 1),
              Real.log (P.levelNormalisation n m j j.is_le (P.chainMinimiser n m B)) =
            ∑ j : Fin (n + 1), P.levelBlochLogNormalisation n m j j.is_le
                ((P.levelTranslationHom n m j).comp θ) ψ₀ (P.chainLandauConfig n m B)
                (ψ₀.blochPair 0) +
              (∑ O ∈ ψ₀.nonzeroBlochPairs, P.levelBlochFunctional n m
                  (fun j ↦ (P.towerTranslationHom n m j).comp θ) ψ₀ (P.chainLandauConfig n m B)
                  (n + 1) O -
                ∑ O ∈ ψ₀.nonzeroBlochPairs, P.levelBlochFunctional n m
                  (fun j ↦ (P.towerTranslationHom n m j).comp θ) ψ₀ (P.chainLandauConfig n m B)
                  0 O +
                ∑ j ∈ range (n + 1), ∑ O ∈ ψ₀.nonzeroBlochPairs,
                  P.levelBlochCurrentTerm n m (fun j ↦ (P.levelTranslationHom n m j).comp θ)
                    (fun j ↦ (P.towerTranslationHom n m j).comp θ) ψ₀
                    (P.chainLandauConfig n m B) j O) := by
  filter_upwards [eventually_sum_log_levelNormalisation_chainMinimiser_eq_add] with P hP n m
  filter_upwards [hP n m] with B hB H _ _ θ ψ₀ hθ
  exact hB (fun j ↦ (P.levelTranslationHom n m j).comp θ) ψ₀
    (fun j y ↦ P.centre_levelTranslationHom_eq_centre_last n m j (θ y))
    (fun y hy ↦ by
      rw [AddMonoidHom.comp_apply, ZeroCouplingSetting.levelTranslationHom_self,
        AddMonoidHom.id_apply]
      exact hθ y hy) _ _ _ _ _

end CoreLean.WilsonLoop
