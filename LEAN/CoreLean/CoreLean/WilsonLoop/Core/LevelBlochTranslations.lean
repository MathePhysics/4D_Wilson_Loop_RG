import CoreLean.WilsonLoop.Core.AverageDomain
import CoreLean.WilsonLoop.Core.LandauBlochNormalisation
import CoreLean.WilsonLoop.Core.LevelBlochFunctional
import CoreLean.WilsonLoop.Core.VariationalCovariance

/-!
# The translations of the top lattice on the levels of the chain

Supplement `S-sec:symbols` ("Cosets") and Step 1 of `S-prop:one-loop-window`: the levels of the
step `n + 1` on the torus `𝕋_m` are decomposed into the Bloch cosets of a momentum of the top
lattice `T^{(n+1)}`, so the translations of every level `T^{(j)}` are those of `T^{(n+1)}`, read
on `T^{(j)}`: the translation by `a ∈ T^{(n+1)}` is the translation of `T^{(j)}` by the point at
the centre of the cell of `a`, which is `L^{n+1-j} a`.  This file defines this family on
upstream's tower of lattices (`towerTranslationHom`), relates it to the family
`levelTranslationHom` on which the normalisations are restricted (`ψ_{j+1} = φ_j`, hence
`ψ_j = L φ_j`), and proves what the coset machinery asks of it:

* the steps intertwine it, `L ψ_{j+1} = ψ_j` (`up_towerTranslationHom`);
* at a configuration invariant under the lift of a translation of `T^{(n+1)}`, every averaged
  configuration `M^j(U)` is invariant under its translation of `T^{(j)}`
  (`translate_Mpow_towerTranslationHom`, from `MultiscaleAverages.Mpow_translate`), so that the
  operators `h(U)`, `Q̃_j`, `D̄_j` of the levels commute with `T_p`
  (`isKerIntertwining_chainLevelStep` and its companions);
* the telescoping of `Σ_{j ≤ n} log Z^{(j)}` along `U_{n+1}(e^{iB})` holds with the functionals
  `F_j` and the terms of the current `𝒥^{(j)}` of the operators of the levels at `U(B)`, all
  translations being read from one homomorphism into `T^{(n+1)}`
  (`eventually_sum_log_levelNormalisation_chainMinimiser_eq_add_levelBlochFunctional`).

## Main definitions

* `CoreLean.WilsonLoop.Scales.cellCentreHom S hji hi`: the point of `T^{(j)}` at the centre of the
  cell of a point of `T^{(i)}`, `j ≤ i`, an additive map.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.towerTranslationHom P n m j`: **`ψ_j`**, the
  translations of `T^{(n+1)}` read on the lattice `T^{(j)}` of upstream's tower, `j ≤ n + 1`.

## Main statements

* `ZeroCouplingSetting.towerTranslationHom_succ`: `ψ_{j+1} = φ_j` (`levelTranslationHom`).
* `ZeroCouplingSetting.up_towerTranslationHom`, `up_cast_levelTranslationHom`: `L ψ_{j+1} = ψ_j`
  and `ψ_j = L φ_j`.
* `ZeroCouplingSetting.towerTranslationHom_zero`: on the fine lattice, `ψ_0 a` is the centre of
  the cell of `a`.
* `ZeroCouplingSetting.translate_Mpow_towerTranslationHom`: the averaged configurations of an
  invariant configuration are invariant.
* `ZeroCouplingSetting.isKerIntertwining_chainLevelStep`,
  `isKerIntertwining_chainLevelGaugeAction`, `isKerIntertwining_chainGaugeInvariantHessian`: the
  operators of the levels commute with `T_p = ker ψ₀`.
* `eventually_sum_log_levelNormalisation_chainMinimiser_eq_add_levelBlochFunctional`: **the
  telescoping of Step 1 at the operators of the levels at `U(B)`**.

## Implementation notes

`ψ_j` is defined through the centres of the cells (`Scales.cellCentreHom`), uniformly in
`j ≤ n + 1`, rather than as the iterate of `up`: the centres are additive, and every identity
follows from the injectivity of the centres (`CubeGrid.centre_injective`) and
`centre_scaleSite` (`L y` has the centre of `y`).  Above `n + 1` it is `0`.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-prop:one-loop-window` (Step 1,
  `S-eq:window-identity`), `S-def:level-functionals`, `S-eq:current-term`.
* Core `lem:average`(iv), `def:lattices`.
-/

open Filter Finset
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup MultiscaleAverages StraightExtension

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-! ### The centres of the cells of the levels -/

namespace Scales

variable (S : Scales) {i j : ℕ}

/-- **The point of `T^{(j)}` at the centre of the cell of a point of `T^{(i)}`**, `j ≤ i ≤ k`
(Core `def:lattices`): the cell of the grid of `T^{(j)}` which contains the centre of the cell of
`a` (`CubeGrid.centreIdx`), the point `L^{i-j} a`, an additive map. -/
def cellCentreHom (hji : j ≤ i) (hi : i ≤ S.k) : Site (S.cellNum i) →+ Site (S.cellNum j) :=
  -- `show` gives the map the type of the sites rather than that of the indices of the grids
  show Site _ →+ Site _ from CubeGrid.centreIdx (g := S.cells j (hji.trans hi))
    (g' := S.cells i hi) (S.cells_side_dvd_cells _ _ hji)

/-- The cell of `cellCentreHom hji hi a` has the centre of the cell of `a`. -/
@[simp]
theorem centre_cellCentreHom (hji : j ≤ i) (hi : i ≤ S.k) (a : Site (S.cellNum i)) :
    (S.cells j (hji.trans hi)).centre (S.cellCentreHom hji hi a) = (S.cells i hi).centre a :=
  CubeGrid.centre_centreIdx (g := S.cells j (hji.trans hi)) (g' := S.cells i hi)
    (S.cells_side_dvd_cells _ _ hji) a

/-- **`cellCentreHom hji hi a` is the point of `T^{(j)}` whose cell has the centre of the cell
of `a`.** -/
theorem eq_cellCentreHom_iff {hji : j ≤ i} {hi : i ≤ S.k} {a : Site (S.cellNum i)}
    {x : Site (S.cellNum j)} :
    x = S.cellCentreHom hji hi a ↔ (S.cells j (hji.trans hi)).centre x = (S.cells i hi).centre a :=
  ⟨fun h ↦ h ▸ S.centre_cellCentreHom hji hi a,
    fun h ↦ CubeGrid.centre_injective (h.trans (S.centre_cellCentreHom hji hi a).symm)⟩

end Scales

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-! ### The translations of the top lattice on the tower -/

/-- The levels `j ≤ n + 1` are orders of averages of the torus of the step `n + 1`. -/
theorem le_chainScales_k {n j : ℕ} (m : ℕ) (hj : j ≤ n + 1) : j ≤ (P.chainScales n m).k :=
  hj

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
the top lattice on `T^{(j+1)}` to those on `T^{(j)}`, at every level `j + 1 ≤ n + 1`; the point
`L y` has the centre of the cell of `y` (`centre_scaleSite`).  This is the hypothesis under which
the steps `Q̃_j` intertwine the translations of the levels (`isIntertwiningMap_levelStep`). -/
theorem up_towerTranslationHom {n m j : ℕ} (hj : j ≤ n)
    (a : Site ((P.chainScales n m).cellNum (n + 1))) :
    up (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k j
        (P.towerTranslationHom n m (j + 1) a) =
      P.towerTranslationHom n m j a := by
  have hj1 : j + 1 ≤ n + 1 := Nat.succ_le_succ hj
  have hL : (P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1) =
      (P.chainScales n m).cellNum j :=
    (P.chainScales n m).L_mul_cellNum_succ (by simp only [Scales.torusChain]; omega)
  rw [P.towerTranslationHom_apply hj1, Scales.up_cast_eq_cast_scaleSite hj1 _
    (hL.trans (Scales.cellNum_eq_nn (P.le_chainScales_k m (by omega)))), ← Site.cast_cast hL,
    Site.cast_eq_natCast_val hL]
  refine (P.towerTranslationHom_eq_cast_of_centre (by omega) ?_).symm
  rw [centre_scaleSite j hj1]
  exact Scales.centre_cellCentreHom _ _ _ a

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

/-- **The fine configuration read on the tower is invariant under `ψ_0 a`** when it is invariant
under the lift of the translation by `a ∈ T^{(n+1)}`: the inverse of the lift is the translate by
the centre of `a` (`CubeGrid.act_liftSymm_translation_inv`). -/
theorem translate_towerConfig_towerTranslationHom {n m : ℕ}
    {U : Config N (P.chainScales n m).size} {a : Site ((P.chainScales n m).cellNum (n + 1))}
    (hU : AverageHolo.act (((P.chainScales n m).cells (n + 1)
      (P.succ_le_chainScales_k m (Fin.last n))).liftSymm (LatticeSymm.translation a)).bond U = U) :
    translate (P.towerConfig n m U) (P.towerTranslationHom n m 0 a) = P.towerConfig n m U := by
  have e := CubeGrid.act_liftSymm_translation_inv
    ((P.chainScales n m).cells (n + 1) (P.succ_le_chainScales_k m (Fin.last n))) a U
  rw [(LatticeSymm.act_inv_eq_self_iff _ _).2 hU] at e
  rw [towerTranslationHom_zero, towerConfig, ← Config.cast_translate]
  exact congrArg _ e.symm

/-- **The averaged configurations of an invariant configuration are invariant** (Supplement
`S-sec:symbols`, "Cosets": "every operator above is a translation-covariant function of the
background"; Core `lem:average`(iv)): if `U` is invariant under the lift of the translation by
`a ∈ T^{(n+1)}`, then every `M^j(U)`, `j ≤ n + 1`, is invariant under the translation by `ψ_j a`
of `T^{(j)}`, for any domain `inN` and logarithm `log` of the averages
(`MultiscaleAverages.Mpow_translate`, with `L ψ_{j+1} = ψ_j`). -/
theorem translate_Mpow_towerTranslationHom (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
    (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ) {n m : ℕ}
    {U : Config N (P.chainScales n m).size} {a : Site ((P.chainScales n m).cellNum (n + 1))}
    (hU : AverageHolo.act (((P.chainScales n m).cells (n + 1)
      (P.succ_le_chainScales_k m (Fin.last n))).liftSymm (LatticeSymm.translation a)).bond U = U)
    {j : ℕ} (hj : j ≤ n + 1) :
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

/-! ### The operators of the levels commute with `T_p` -/

variable {n m : ℕ} {H : Type*} [AddCommGroup H]
  {θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))} {ψ₀ : AddChar H ℂ}
  {U : Config N (P.chainScales n m).size}

/-- **`Q̃_j` at an invariant configuration commutes with `T_p`** (Supplement `S-sec:symbols`,
"Cosets"): if `U` is invariant under the lifts of the translations `θ y`, `y ∈ T_p = ker ψ₀`, of
the top lattice, the step `Q̃_j`, `j + 1 ≤ n + 1`, intertwines the translations `ψ_j ∘ θ` and
`ψ_{j+1} ∘ θ` of the levels restricted to `T_p` (`isIntertwiningMap_levelStep`). -/
theorem isKerIntertwining_chainLevelStep
    (hU : ∀ y ∈ ψ₀.ker, AverageHolo.act (((P.chainScales n m).cells (n + 1)
      (P.succ_le_chainScales_k m (Fin.last n))).liftSymm (LatticeSymm.translation (θ y))).bond U =
        U)
    {j : ℕ} (hj : j ≤ n) :
    (bondTranslationRep ((P.towerTranslationHom n m j).comp θ)
        G.lieInput_of_compactSpace).IsKerIntertwining
      (bondTranslationRep ((P.towerTranslationHom n m (j + 1)).comp θ) G.lieInput_of_compactSpace)
      ψ₀ (P.chainLevelStep n m U j) :=
  isIntertwiningMap_levelStep (fun j ↦ (P.towerTranslationHom n m j).comp θ) _
    (Nat.lt_succ_of_le hj) (fun g ↦ P.up_towerTranslationHom hj (θ g))
    fun k ↦ P.translate_Mpow_towerTranslationHom _ _ (hU _ (Multiplicative.toAdd k).2)
      (Nat.le_succ_of_le hj)

/-- **`D̄_j` at an invariant configuration commutes with `T_p`** (Supplement `S-sec:symbols`,
"Cosets"), at every level `j ≤ n + 1` (`isIntertwiningMap_levelGaugeAction`). -/
theorem isKerIntertwining_chainLevelGaugeAction
    (hU : ∀ y ∈ ψ₀.ker, AverageHolo.act (((P.chainScales n m).cells (n + 1)
      (P.succ_le_chainScales_k m (Fin.last n))).liftSymm (LatticeSymm.translation (θ y))).bond U =
        U)
    {j : ℕ} (hj : j ≤ n + 1) :
    (siteTranslationRep ((P.towerTranslationHom n m j).comp θ)
        G.lieInput_of_compactSpace).IsKerIntertwining
      (bondTranslationRep ((P.towerTranslationHom n m j).comp θ) G.lieInput_of_compactSpace)
      ψ₀ (P.chainLevelGaugeAction n m U j) :=
  isIntertwiningMap_levelGaugeAction (fun j ↦ (P.towerTranslationHom n m j).comp θ) _
    fun k ↦ P.translate_Mpow_towerTranslationHom _ _ (hU _ (Multiplicative.toAdd k).2) hj

/-- **`h(U) = (1 - Π_D) 𝐇 (1 - Π_D)` at an invariant configuration commutes with `T_p`**
(Supplement `S-sec:symbols`, "Cosets"; `isIntertwiningMap_gaugeInvariantHessian`). -/
theorem isKerIntertwining_chainGaugeInvariantHessian
    (hU : ∀ y ∈ ψ₀.ker, AverageHolo.act (((P.chainScales n m).cells (n + 1)
      (P.succ_le_chainScales_k m (Fin.last n))).liftSymm (LatticeSymm.translation (θ y))).bond U =
        U) :
    (bondTranslationRep ((P.towerTranslationHom n m 0).comp θ)
        G.lieInput_of_compactSpace).IsKerIntertwining
      (bondTranslationRep ((P.towerTranslationHom n m 0).comp θ) G.lieInput_of_compactSpace)
      ψ₀ (P.chainGaugeInvariantHessian n m U) :=
  isIntertwiningMap_gaugeInvariantHessian (fun j ↦ (P.towerTranslationHom n m j).comp θ) _
    fun k ↦ P.translate_towerConfig_towerTranslationHom (hU _ (Multiplicative.toAdd k).2)

end ZeroCouplingSetting

/-! ### The telescoping at the operators of the levels at `U(B)` -/

/-- **The sum over the levels of `log Z^{(j)}(U_{n+1}(e^{iB}))` telescopes at the operators of the
levels at `U(B)`** (Supplement `S-prop:one-loop-window`, Step 1, the left side of
`S-eq:window-identity` before the coefficients of the second order are taken): in the regime, on
every torus of the chain which admits the step `n + 1`, for the real fields `B` of `T^{(n+1)}` near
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
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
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
  filter_upwards [eventually_sum_log_levelNormalisation_chainMinimiser_eq_add] with P hP n m hm
  filter_upwards [hP n m hm] with B hB H _ _ θ ψ₀ hθ
  exact hB (fun j ↦ (P.levelTranslationHom n m j).comp θ) ψ₀
    (fun j y ↦ P.centre_levelTranslationHom_eq_centre_last n m j (θ y))
    (fun y hy ↦ by
      rw [AddMonoidHom.comp_apply, ZeroCouplingSetting.levelTranslationHom_self,
        AddMonoidHom.id_apply]
      exact hθ y hy) _ _ _ _ _

end CoreLean.WilsonLoop
