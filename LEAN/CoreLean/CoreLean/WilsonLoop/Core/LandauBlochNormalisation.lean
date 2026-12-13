import CoreLean.WilsonLoop.Core.BlochNormalisation
import CoreLean.WilsonLoop.Core.LevelLandauConfig
import CoreLean.WilsonLoop.Core.LevelLiftPolarisation
import CoreLean.WilsonLoop.Core.RealRegimeGauge
import CoreLean.WilsonLoop.Core.ZeroCouplingStep

/-!
# The normalisations at the configuration in the Landau gauge, on the Bloch cosets

Step 1 of the proof of Supplement `S-prop:one-loop-window`: "The configuration `U(τ)` is invariant
under the translations of `T^{(k)}` which fix `B`, so that every operator in these factors commutes
with them, and each `log Z^{(j)}` is the sum of its restrictions to the fields of the cosets of
`p₀`."  The identity is proved at an abstract invariant configuration in
`Core/BlochNormalisation.lean` (`ZeroCouplingSetting.log_levelNormalisation_eq_add_sum`,
`ZeroCouplingSetting.sum_log_levelNormalisation_eq_add`), under five hypotheses.  This file
discharges them at the source's configuration, `U(B) = e^{ia₀𝓗(B)}` in the Landau gauge
(`ZeroCouplingSetting.levelLandauConfig`, `ZeroCouplingSetting.chainLandauConfig`), for the real
fields `B` near `0`:

* `U(B)` has its values in `G` and is invariant under the translations which fix `B`
  (`levelLandauConfig_translate`, Supplement `S-lem:top-taylor`(i));
* the data of the steps at `U(B)` are in the real regime (`UnitFormData.IsRealRegime`): they are at
  the moved minimiser (Core `thm:small-field-step`, `lem:average-domain`(i), `lem:group-mean`), of
  which `U(B)` is a transform by a gauge transformation with values in `G`
  (`eventually_exists_levelMinimiser_eq_gauge_levelLandauConfig`, `S-lem:level-lift`(i)), and the
  real regime is gauge invariant (`isRealRegime_torusUnitData_gauge_iff`).  At the levels `j < n`
  of the chain the minimiser of the last level is a gauge transform of that of the level at the
  lift of the field (`comp_chainMinimiser_eventuallyEq`).

## Main definitions

* `CoreLean.WilsonLoop.CubeGrid.centreIdx h`: the cube of a grid `g` at the centre of a cube of a
  coarser grid, an additive map of the indices, with the same centre (`CubeGrid.centre_centreIdx`).
* `CoreLean.WilsonLoop.ZeroCouplingSetting.levelTranslationHom P n m j`: the translations of
  `T^{(n+1)}` read on `T^{(j+1)}`, the translations through which the levels of the step `n + 1`
  are decomposed into the Bloch cosets of the top lattice; the identity at the top
  (`levelTranslationHom_self`), and the same centres at every level
  (`centre_levelTranslationHom_eq_centre_last`).

## Main statements

* `CoreLean.WilsonLoop.eventually_isRealRegime_levelUnitData_levelLandauConfig`,
  `eventually_isRealRegime_levelUnitData_chainLandauConfig`: the data of the steps at `U(B)` are in
  the real regime.
* `CoreLean.WilsonLoop.eventually_act_levelLandauConfig_eq_self`: `U(B)` is invariant under the
  lifts of the translations which fix `B`.
* `CoreLean.WilsonLoop.eventually_log_levelNormalisation_levelLandauConfig_eq_add_sum`:
  **`log Z^{(j)}` at `U(B)` is the term of the coset `ℤp` plus the sum over the cosets `𝒪 ≠ ℤp` of
  its restrictions**.
* `CoreLean.WilsonLoop.eventually_sum_log_levelNormalisation_chainLandauConfig_eq_add`,
  `eventually_sum_log_levelNormalisation_chainMinimiser_eq_add`: **the sum over the levels
  telescopes** to the terms of `ℤp` plus `F_{n+1} - F_0 + 𝒥_{n+1}`, the left side at `U(B)` and at
  the moved minimiser `U_{n+1}(e^{iB})`.

## Implementation notes

* **The fields.**  As for `levelLandauConfig`, the fields `B` are real and near `0`; the
  invariance of `B` under the translations `T_p` is a hypothesis inside the neighbourhood, which
  does not depend on `p`, so that the statements apply along `τB` for real `τ` near `0`.
* **The translations of the levels.**  The levels of the step `n + 1` are decomposed with the
  translations of the top lattice `T^{(n+1)}`, read on `T^{(j+1)}` through maps `φ j` whose cells
  have the centres of the cells of `φ n` (the hypothesis `hφ`); `levelTranslationHom` is such a
  family (`centre_levelTranslationHom_eq_centre_last`).
* **The background field.**  `levelLandauConfig` is read from the Landau-gauge background field
  at the trivial base, which rests on the sorried theorem
  `RetainedVariational.exists_pos_retainedBackgroundFieldTheorem`
  (`Core/LandauTrivialField.lean`); the results of this file on `U(B)` inherit it.  Those on the
  real regime and on the grids do not.

## References

* Supplement `S-prop:one-loop-window` (Step 1, `S-eq:window-identity`), `S-sec:symbols`
  ("Cosets"), `S-lem:top-taylor`(i), `S-lem:level-lift`(i).
* Core `thm:background-field`, `eq:moved-minimiser`, `thm:small-field-step`, `thm:unit-lattice`(iv).
-/

open Filter Finset
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

/-! ### The translations of two grids -/

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g g' : CubeGrid n}

/-- **The cube of `g` at the centre of a cube of a coarser grid `g'`**, an additive map of the
indices: the shift of the refinement of the translation by `c` (`CubeGrid.refineSymm`).  The
centres of the cubes of both grids are additive
(`CubeGrid.centre_add`), and those of `g'` are centres of cubes of `g`
(`CubeGrid.centre_cubeOf_centre`). -/
def centreIdx (h : g.side ∣ g'.side) : g'.Idx →+ g.Idx :=
  AddMonoidHom.mk' (fun c ↦ g.cubeOf (g'.centre c)) fun c c' ↦ centre_injective <| by
    rw [g.centre_add, centre_cubeOf_centre (g := g) h, centre_cubeOf_centre (g := g) h,
      centre_cubeOf_centre (g := g) h, g'.centre_add]

theorem centreIdx_apply (h : g.side ∣ g'.side) (c : g'.Idx) :
    centreIdx h c = g.cubeOf (g'.centre c) :=
  rfl

/-- The centre of the cube `centreIdx h c` of `g` is the centre of the cube `c` of `g'`. -/
@[simp]
theorem centre_centreIdx (h : g.side ∣ g'.side) (c : g'.Idx) :
    g.centre (centreIdx h c) = g'.centre c :=
  centre_cubeOf_centre (g := g) h c

end CubeGrid

/-- **A configuration is fixed by a symmetry iff it is fixed by its inverse**: the pull-back of
the configurations is a right action (`LatticeSymm.act_mul`). -/
theorem LatticeSymm.act_inv_eq_self_iff {N n : ℕ} [NeZero n] (h : LatticeSymm n)
    (U : Config N n) :
    AverageHolo.act h⁻¹.bond U = U ↔ AverageHolo.act h.bond U = U := by
  have key : ∀ k : LatticeSymm n, AverageHolo.act k⁻¹.bond U = U → AverageHolo.act k.bond U = U :=
    fun k hk ↦ by
      have e := congrArg (AverageHolo.act k.bond) hk
      rwa [← LatticeSymm.act_mul, inv_mul_cancel, LatticeSymm.act_one, eq_comm] at e
  exact ⟨key h, fun hh ↦ key h⁻¹ (by rwa [inv_inv])⟩

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- **The translations of `T^{(n+1)}` read on `T^{(j+1)}`** on the torus `𝕋_m` of the chain for
the step `n + 1`: the cell of the level `j + 1 ≤ n + 1` at the centre of a cell of `T^{(n+1)}`
(`CubeGrid.centreIdx`), `0` above the step.  The cell has the centre of the cell of `T^{(n+1)}`
(`centre_levelTranslationHom`), so that the translations by both have the same lift to the fine
lattice and the levels of the step are decomposed into the Bloch cosets of the top lattice
(`centre_levelTranslationHom_eq_centre_last`, the hypothesis `hφ` of
`eventually_sum_log_levelNormalisation_chainLandauConfig_eq_add`). -/
def levelTranslationHom (n m j : ℕ) :
    Site ((P.chainScales n m).cellNum (n + 1)) →+ Site ((P.chainScales n m).cellNum (j + 1)) :=
  if hj : j ≤ n then
    -- `show` gives the branch the type of the sites (a type ascription would keep that of the
    -- indices of the grids), so that `dite` can be rewritten in `centre_levelTranslationHom`
    show Site _ →+ Site _ from CubeGrid.centreIdx
      (g := (P.chainScales n m).cells (j + 1) (P.succ_le_chainScales_k m ⟨j, Nat.lt_succ_of_le hj⟩))
      (g' := (P.chainScales n m).cells (n + 1) (P.succ_le_chainScales_k m (Fin.last n)))
      (Scales.cells_side_dvd_cells _ _ (Nat.succ_le_succ hj))
  else 0

/-- The cell of `levelTranslationHom` has the centre of the cell of `T^{(n+1)}`. -/
theorem centre_levelTranslationHom {n : ℕ} (m : ℕ) (j : Fin (n + 1))
    (a : Site ((P.chainScales n m).cellNum (n + 1))) :
    ((P.chainScales n m).cells (j + 1) (P.succ_le_chainScales_k m j)).centre
        (P.levelTranslationHom n m j a) =
      ((P.chainScales n m).cells (n + 1) (P.succ_le_chainScales_k m (Fin.last n))).centre a := by
  rw [levelTranslationHom, dite_eq_left_of_eq_true (eq_true j.is_le)]
  exact CubeGrid.centre_centreIdx
    (g := (P.chainScales n m).cells (j + 1) (P.succ_le_chainScales_k m j))
    (g' := (P.chainScales n m).cells (n + 1) (P.succ_le_chainScales_k m (Fin.last n)))
    (Scales.cells_side_dvd_cells _ _ (Nat.succ_le_succ j.is_le)) a

/-- At the top level `levelTranslationHom` is the identity. -/
@[simp]
theorem levelTranslationHom_self (n m : ℕ) : P.levelTranslationHom n m n = AddMonoidHom.id _ :=
  AddMonoidHom.ext fun y ↦ CubeGrid.centre_injective <| by
    simpa only [Fin.val_last] using P.centre_levelTranslationHom m (Fin.last n) y

/-- **The levels read the translations of `T^{(n+1)}` with the same centres**: the family
`levelTranslationHom` satisfies the hypothesis `hφ` of
`eventually_sum_log_levelNormalisation_chainLandauConfig_eq_add`. -/
theorem centre_levelTranslationHom_eq_centre_last (n m : ℕ) :
    ∀ j : Fin (n + 1), ∀ y,
      ((P.chainScales n m).cells (j + 1) (P.succ_le_chainScales_k m j)).centre
          (P.levelTranslationHom n m j y) =
        ((P.chainScales n m).cells (n + 1) (P.succ_le_chainScales_k m (Fin.last n))).centre
          (P.levelTranslationHom n m n y) := fun j y ↦ by
  rw [P.centre_levelTranslationHom m j y, levelTranslationHom_self, AddMonoidHom.id_apply]

end ZeroCouplingSetting

/-! ### The configuration in the Landau gauge -/

/-- **`U_{j+1}(B)` has its values in `G`**, in the regime, on every torus of the chain which admits
the step `n + 1`, at every level `j + 1 ≤ n + 1`, for the real fields `B` near `0`: it is the
transform of the moved minimiser, a gauge field with values in `G`, by a gauge transformation with
values in `G` (`eventually_exists_levelMinimiser_eq_gauge_levelLandauConfig`). -/
theorem eventually_isGField_levelLandauConfig [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j (hj : j ≤ n),
        ∀ᶠ B in 𝓝 0, LatticeKappa.IsGField G (P.levelLandauConfig n m j hj B) := by
  filter_upwards [eventually_exists_levelMinimiser_eq_gauge_levelLandauConfig] with P hP n m hm j hj
  filter_upwards [hP n m hm j hj] with B ⟨u, hu, hB⟩
  have e : P.levelLandauConfig n m j hj B =
      (P.levelMinimiser n m j hj B).gauge fun x ↦ (u x)⁻¹ := by
    rw [hB, RelativeAverage.gauge_gauge_inv]
  rw [e]
  exact (GField.isGField_toConfig _).gauge_of_mem fun x ↦ G.carrier.inv_mem (hu x)

/-- **`U_{j+1}(B)` is invariant under the lifts of the translations which fix `B`** (Supplement
`S-lem:top-taylor`(i), the paragraph before it: "`U(τ)` is invariant under the translations of
`T^{(k)}` which fix `B`"): in the regime, on every torus of the chain which admits the step `n + 1`,
at every level `j + 1 ≤ n + 1`, for the real fields `B` near `0` and every translation of
`T^{(j+1)}` which fixes `B`, the lift of the translation fixes `U_{j+1}(B)`
(`levelLandauConfig_translate`, the lattice being finite). -/
theorem eventually_act_levelLandauConfig_eq_self [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j (hj : j ≤ n),
        ∀ᶠ B in 𝓝 0, ∀ a : Site ((P.chainScales n m).cellNum (j + 1)),
          (LatticeSymm.translation a).fieldEquiv _ B = B →
            AverageHolo.act (((P.chainScales n m).cells (j + 1) (Nat.succ_le_succ hj)).liftSymm
              (LatticeSymm.translation a)).bond (P.levelLandauConfig n m j hj B) =
              P.levelLandauConfig n m j hj B := by
  filter_upwards [levelLandauConfig_translate] with P hP n m hm j hj
  filter_upwards [eventually_all.2 (hP n m hm j hj)] with B hB a ha
  have e := hB a
  rw [ha] at e
  exact (LatticeSymm.act_inv_eq_self_iff _ _).1 e.symm

/-! ### The real regime at the configuration in the Landau gauge -/

/-- **The data of the step at `U_{j+1}(e^{iB})` are in the real regime, for `B` near `0`**, in
the regime, at every level `j + 1 ≤ n + 1` of every torus of the chain which admits the step
`n + 1`: `eventually_avgLoopsLtIn_levelUnitData_levelMinimiser`,
`eventually_hasMeanTransports_levelUnitData_levelMinimiser` and
`eventually_isRealUnitAverage_posDef_levelMinimiser`. -/
theorem eventually_isRealRegime_levelUnitData_levelMinimiser [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j (hj : j ≤ n),
        ∀ᶠ B in 𝓝 0, (P.levelUnitData n m j hj (P.levelMinimiser n m j hj B)).IsRealRegime
          G.lieInput_of_compactSpace := by
  filter_upwards [eventually_isRealUnitAverage_posDef_levelMinimiser] with P hP n m hm j hj
  filter_upwards [hP n m hm j hj, eventually_avgLoopsLtIn_levelUnitData_levelMinimiser P hm hj,
    eventually_hasMeanTransports_levelUnitData_levelMinimiser P hm hj] with B hV hl hd
  exact ⟨hl, hd, hV.1, hV.2⟩

/-- **The data of every step `j ≤ n` at `U_{n+1}(e^{iB})` are in the real regime, for `B` near
`0`**, in the regime, on every torus of the chain which admits the step `n + 1`: the real regime is
gauge invariant (`isRealRegime_torusUnitData_gauge_iff`), so near `0` it holds at
`U_{n+1}(e^{iB})` iff it holds at `U_{j+1}(e^{iB'})` at the lift `B' = B'_{j+1}(B)`
(`comp_chainMinimiser_eventuallyEq`, Supplement `S-lem:level-lift`(i)), which tends to `0`. -/
theorem eventually_isRealRegime_levelUnitData_chainMinimiser [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j : Fin (n + 1),
        ∀ᶠ B in 𝓝 0, (P.levelUnitData n m j j.is_le (P.chainMinimiser n m B)).IsRealRegime
          G.lieInput_of_compactSpace := by
  filter_upwards [eventually_isRealRegime_levelUnitData_levelMinimiser,
    comp_chainMinimiser_eventuallyEq, analyticAt_levelLift] with P hR hcomp hlift n m hm j
  have hF := hcomp n m hm j
    (fun U ↦ (P.levelUnitData n m j j.is_le U).IsRealRegime G.lieInput_of_compactSpace)
    (Eventually.of_forall fun _ _ hu ↦ propext (isRealRegime_torusUnitData_gauge_iff _ hu))
  have ht : Tendsto (P.levelLift n m j) (𝓝 0) (𝓝 0) := by
    simpa only [P.levelLift_zero hm j] using (hlift n m hm j).continuousAt.tendsto
  filter_upwards [hF, ht.eventually (hR n m hm j j.is_le)] with B hB hB'
  exact hB.mpr hB'

/-- **The data of the step at `U_{j+1}(B)` are in the real regime, for `B` near `0`**, in the
regime, at every level `j + 1 ≤ n + 1` of every torus of the chain which admits the step `n + 1`:
they are at the moved minimiser (`eventually_isRealRegime_levelUnitData_levelMinimiser`), a
transform of `U_{j+1}(B)` by a gauge transformation with values in `G`
(`eventually_exists_levelMinimiser_eq_gauge_levelLandauConfig`), and the real regime is gauge
invariant (`isRealRegime_torusUnitData_gauge_iff`). -/
theorem eventually_isRealRegime_levelUnitData_levelLandauConfig [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j (hj : j ≤ n),
        ∀ᶠ B in 𝓝 0, (P.levelUnitData n m j hj (P.levelLandauConfig n m j hj B)).IsRealRegime
          G.lieInput_of_compactSpace := by
  filter_upwards [eventually_exists_levelMinimiser_eq_gauge_levelLandauConfig,
    eventually_isRealRegime_levelUnitData_levelMinimiser] with P hg hR n m hm j hj
  filter_upwards [hg n m hm j hj, hR n m hm j hj] with B ⟨u, hu, hB⟩ hR
  rw [hB] at hR
  exact (isRealRegime_torusUnitData_gauge_iff _ hu).1 hR

/-- **The data of every step `i ≤ n` at `U(B)` are in the real regime, for `B` near `0`**, in the
regime, on every torus of the chain which admits the step `n + 1`: they are at the moved minimiser
`U_{n+1}(e^{iB})` (`eventually_isRealRegime_levelUnitData_chainMinimiser`), a transform of `U(B)`
by a gauge transformation with values in `G`. -/
theorem eventually_isRealRegime_levelUnitData_chainLandauConfig [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ i : Fin (n + 1),
        ∀ᶠ B in 𝓝 0, (P.levelUnitData n m i i.is_le (P.chainLandauConfig n m B)).IsRealRegime
          G.lieInput_of_compactSpace := by
  filter_upwards [eventually_exists_levelMinimiser_eq_gauge_levelLandauConfig,
    eventually_isRealRegime_levelUnitData_chainMinimiser] with P hg hR n m hm i
  filter_upwards [hg n m hm n le_rfl, hR n m hm i] with B ⟨u, hu, hB⟩ hR
  rw [show P.chainMinimiser n m B = _ from hB] at hR
  exact (isRealRegime_torusUnitData_gauge_iff _ hu).1 hR

/-! ### The normalisations on the Bloch cosets -/

/-- **`log Z^{(j)}(U_{j+1}(B))` is the sum of its restrictions to the Bloch cosets** (Supplement
`S-prop:one-loop-window`, Step 1: "each `log Z^{(j)}` is the sum of its restrictions to the fields
of the cosets of `p₀`", at the configuration `U(τ)` in the Landau gauge): in the regime, on every
torus of the chain which admits the step `n + 1`, at every level `j + 1 ≤ n + 1`, for the real
fields `B` of `T^{(j+1)}` near `0`, for every finite group `H` acting on `T^{(j+1)}` by the
translations `φ` and every character `ψ₀` of `H` whose kernel `T_p` fixes `B`,
`log Z^{(j)}(U_{j+1}(B))` is the term of the coset `ℤp` plus the sum over the cosets `𝒪 ≠ ℤp` of
`levelBlochLogNormalisation` (`ZeroCouplingSetting.log_levelNormalisation_eq_add_sum`, whose
hypotheses hold by `eventually_isGField_levelLandauConfig`,
`eventually_act_levelLandauConfig_eq_self` and
`eventually_isRealRegime_levelUnitData_levelLandauConfig`).  The neighbourhood of `0` does not
depend on `H`, `φ`, `ψ₀`. -/
theorem eventually_log_levelNormalisation_levelLandauConfig_eq_add_sum [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j (hj : j ≤ n),
        ∀ᶠ B in 𝓝 0, ∀ {H : Type*} [AddCommGroup H] [Fintype H]
          (φ : H →+ Site ((P.chainScales n m).cellNum (j + 1))) (ψ₀ : AddChar H ℂ),
          (∀ y ∈ ψ₀.ker, (LatticeSymm.translation (φ y)).fieldEquiv _ B = B) →
            Real.log (P.levelNormalisation n m j hj (P.levelLandauConfig n m j hj B)) =
              P.levelBlochLogNormalisation n m j hj φ ψ₀ (P.levelLandauConfig n m j hj B)
                  (ψ₀.blochPair 0) +
                ∑ O ∈ ψ₀.nonzeroBlochPairs, P.levelBlochLogNormalisation n m j hj φ ψ₀
                  (P.levelLandauConfig n m j hj B) O := by
  filter_upwards [eventually_act_levelLandauConfig_eq_self, eventually_isGField_levelLandauConfig,
    eventually_isRealRegime_levelUnitData_levelLandauConfig] with P hinv hU hR n m hm j hj
  filter_upwards [hinv n m hm j hj, hU n m hm j hj, hR n m hm j hj]
    with B hinv hU hR H _ _ φ ψ₀ hB
  exact P.log_levelNormalisation_eq_add_sum hj φ ψ₀ hU (fun y hy ↦ hinv _ (hB y hy)) hR.1 hR.2
    hR.3 hR.4

/-- **The sum over the levels of `log Z^{(j)}(U(B))` on the cosets telescopes** (Supplement
`S-prop:one-loop-window`, Step 1, the identity behind `S-eq:window-identity`, before the
coefficients of the second order are taken): in the regime, on every torus of the chain which
admits the step `n + 1`, for the real fields `B` of `T^{(n+1)}` near `0`, for every finite group
`H` acting on the levels by translations `φ j` of `T^{(j+1)}` whose lifts are those of `φ n` (the
centres of the cells agree, `hφ`; `ZeroCouplingSetting.levelTranslationHom` gives such a family)
and every character `ψ₀` of `H` whose kernel `T_p` fixes `B` through `φ n`,
`Σ_{j ≤ n} log Z^{(j)}(U(B)) = Σ_{j ≤ n} log Z^{(j)}_{ℤp}(U(B)) + F_{n+1} - F_0 + 𝒥_{n+1}` for the
functionals `F_j` of any data of the levels on the cosets (`sumBlochLevelFunctional`) and the
terms `𝒥^{(j)}_𝒪` of the current built on the restrictions `levelBlochLogNormalisation`
(`ZeroCouplingSetting.sum_log_levelNormalisation_eq_add`).  `U(B)` is invariant under the lifts of
the translations of `T_p` (`eventually_act_levelLandauConfig_eq_self`), and the data of every step
are in the real regime (`eventually_isRealRegime_levelUnitData_chainLandauConfig`).  The levels of
the construction (`h`, `Q_j(U)`, `D̄_j`) are to be supplied as the data. -/
theorem eventually_sum_log_levelNormalisation_chainLandauConfig_eq_add
    [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ᶠ B in 𝓝 0, ∀ {H : Type*} [AddCommGroup H] [Fintype H]
          (φ : ∀ j : ℕ, H →+ Site ((P.chainScales n m).cellNum (j + 1))) (ψ₀ : AddChar H ℂ),
          (∀ j : Fin (n + 1), ∀ y,
            ((P.chainScales n m).cells (j + 1) (P.succ_le_chainScales_k m j)).centre (φ j y) =
              ((P.chainScales n m).cells (n + 1) (P.succ_le_chainScales_k m (Fin.last n))).centre
                (φ n y)) →
          (∀ y : H, y ∈ ψ₀.ker → (LatticeSymm.translation ((φ n) y)).fieldEquiv _ B = B) →
          ∀ {Zs Ys : ℕ → Type*} [∀ j, NormedAddCommGroup (Zs j)] [∀ j, InnerProductSpace ℝ (Zs j)]
            [∀ j, FiniteDimensional ℝ (Zs j)] [∀ j, NormedAddCommGroup (Ys j)]
            [∀ j, InnerProductSpace ℝ (Ys j)] [∀ j, FiniteDimensional ℝ (Ys j)]
            (ρZ : ∀ j, Representation ℝ (Multiplicative H) (Zs j))
            (ρY : ∀ j, Representation ℝ (Multiplicative H) (Ys j)) (h : Zs 0 →ₗ[ℝ] Zs 0)
            (Dbar : ∀ j, Ys j →ₗ[ℝ] Zs j) (Qs : ∀ j, Zs j →ₗ[ℝ] Zs (j + 1)),
            ∑ j : Fin (n + 1),
                Real.log (P.levelNormalisation n m j j.is_le (P.chainLandauConfig n m B)) =
              ∑ j : Fin (n + 1), P.levelBlochLogNormalisation n m j j.is_le (φ j) ψ₀
                  (P.chainLandauConfig n m B) (ψ₀.blochPair 0) +
                (sumBlochLevelFunctional ρZ ρY ψ₀ h Dbar Qs (n + 1) -
                  sumBlochLevelFunctional ρZ ρY ψ₀ h Dbar Qs 0 +
                  ∑ j ∈ range (n + 1), ∑ O ∈ ψ₀.nonzeroBlochPairs,
                    blochCurrentTerm ρZ ρY ψ₀ h Dbar Qs
                      (fun j O ↦ if hj : j ≤ n then P.levelBlochLogNormalisation n m j hj (φ j) ψ₀
                        (P.chainLandauConfig n m B) O else 0) j O) := by
  filter_upwards [eventually_act_levelLandauConfig_eq_self, eventually_isGField_levelLandauConfig,
    eventually_isRealRegime_levelUnitData_chainLandauConfig] with P hinv hU hR n m hm
  filter_upwards [hinv n m hm n le_rfl, hU n m hm n le_rfl, eventually_all.2 (hR n m hm)]
    with B hinv hU hR H _ _ φ ψ₀ hφ hB Zs Ys _ _ _ _ _ _ ρZ ρY h Dbar Qs
  refine P.sum_log_levelNormalisation_eq_add φ ψ₀ hU (fun j y hy ↦ ?_) (fun j ↦ (hR j).1)
    (fun j ↦ (hR j).2) (fun j ↦ (hR j).3) (fun j ↦ (hR j).4) ρZ ρY h Dbar Qs
  convert hinv _ (hB y hy) using 3
  exact congrArg LatticeSymm.translation (hφ j y)

/-- **The sum over the levels of `log Z^{(j)}(U_{n+1}(e^{iB}))` on the cosets of `U(B)`
telescopes** (Supplement `S-prop:one-loop-window`, Step 1): the terms `log Z^{(j)}` of the Gaussian
total at the moved minimiser `U_{n+1}(e^{iB})` (`S-prop:gaussian-total`) are those at the
configuration `U(B)` in the Landau gauge (`eventually_levelNormalisation_chainLandauConfig`), where
their sum telescopes over the Bloch cosets
(`eventually_sum_log_levelNormalisation_chainLandauConfig_eq_add`), under the same hypotheses. -/
theorem eventually_sum_log_levelNormalisation_chainMinimiser_eq_add [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ᶠ B in 𝓝 0, ∀ {H : Type*} [AddCommGroup H] [Fintype H]
          (φ : ∀ j : ℕ, H →+ Site ((P.chainScales n m).cellNum (j + 1))) (ψ₀ : AddChar H ℂ),
          (∀ j : Fin (n + 1), ∀ y,
            ((P.chainScales n m).cells (j + 1) (P.succ_le_chainScales_k m j)).centre (φ j y) =
              ((P.chainScales n m).cells (n + 1) (P.succ_le_chainScales_k m (Fin.last n))).centre
                (φ n y)) →
          (∀ y : H, y ∈ ψ₀.ker → (LatticeSymm.translation ((φ n) y)).fieldEquiv _ B = B) →
          ∀ {Zs Ys : ℕ → Type*} [∀ j, NormedAddCommGroup (Zs j)] [∀ j, InnerProductSpace ℝ (Zs j)]
            [∀ j, FiniteDimensional ℝ (Zs j)] [∀ j, NormedAddCommGroup (Ys j)]
            [∀ j, InnerProductSpace ℝ (Ys j)] [∀ j, FiniteDimensional ℝ (Ys j)]
            (ρZ : ∀ j, Representation ℝ (Multiplicative H) (Zs j))
            (ρY : ∀ j, Representation ℝ (Multiplicative H) (Ys j)) (h : Zs 0 →ₗ[ℝ] Zs 0)
            (Dbar : ∀ j, Ys j →ₗ[ℝ] Zs j) (Qs : ∀ j, Zs j →ₗ[ℝ] Zs (j + 1)),
            ∑ j : Fin (n + 1),
                Real.log (P.levelNormalisation n m j j.is_le (P.chainMinimiser n m B)) =
              ∑ j : Fin (n + 1), P.levelBlochLogNormalisation n m j j.is_le (φ j) ψ₀
                  (P.chainLandauConfig n m B) (ψ₀.blochPair 0) +
                (sumBlochLevelFunctional ρZ ρY ψ₀ h Dbar Qs (n + 1) -
                  sumBlochLevelFunctional ρZ ρY ψ₀ h Dbar Qs 0 +
                  ∑ j ∈ range (n + 1), ∑ O ∈ ψ₀.nonzeroBlochPairs,
                    blochCurrentTerm ρZ ρY ψ₀ h Dbar Qs
                      (fun j O ↦ if hj : j ≤ n then P.levelBlochLogNormalisation n m j hj (φ j) ψ₀
                        (P.chainLandauConfig n m B) O else 0) j O) := by
  filter_upwards [eventually_sum_log_levelNormalisation_chainLandauConfig_eq_add,
    eventually_levelNormalisation_chainLandauConfig] with P hsum hZ n m hm
  filter_upwards [hsum n m hm, eventually_all.2 fun i : Fin (n + 1) ↦ hZ n m hm i i.is_le]
    with B hsum hZ H _ _ φ ψ₀ hφ hB Zs Ys _ _ _ _ _ _ ρZ ρY h Dbar Qs
  rw [← hsum φ ψ₀ hφ hB ρZ ρY h Dbar Qs]
  exact sum_congr rfl fun i _ ↦ by rw [hZ i]

end CoreLean.WilsonLoop
