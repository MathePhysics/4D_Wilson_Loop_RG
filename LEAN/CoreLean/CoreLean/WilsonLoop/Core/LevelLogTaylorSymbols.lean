module

public import CoreLean.WilsonLoop.Core.BondLocalMapFibre
public import CoreLean.WilsonLoop.Core.IteratedAverageStencil
public import CoreLean.WilsonLoop.Core.LandauLogCoordinates
public import CoreLean.WilsonLoop.Core.TaylorSymbolComp
public import CoreLean.WilsonLoop.Core.TowerChartAffine

/-!
# The Taylor symbols of the logarithmic coordinates of the levels

Supplement `S-lem:top-taylor` (i) (the coefficients `B_{k,1} = Q_kH_kB - dΛ_kB` and `B_{k,2}` of
`B_k(τB)`), `S-prop:top-level` (d), `S-sec:symbols` ("Symbols"): the Taylor coefficients of the
logarithmic coordinates `Φ_j(B) = (1/i) log M^j(U(B))` of the averaged configurations of the
levels (`chainLevelLogField`) have symbols at every level `j ≤ n + 1` of the chain
(`eventually_exists_hasTaylorSymbolsAlong_chainLevelLogField`).

The coordinates of the levels are those of the fine lattice transported by the averages: near
`0`, `Φ_j = F_j ∘ Φ` with `F_j(z) = (1/i) log M^j(e^{iz})`, where `U(B) = e^{iΦ(B)}`
(`eventually_towerConfig_chainLandauConfig_eq_expField`).  So the symbols of the Taylor
coefficients of `Φ_j` come from those of `Φ = Φ_0`
(`eventually_exists_hasTaylorSymbolsAlong_chainLogField`, the statement at the fine lattice)
through the derivatives of `F_j` at `0`
(`exists_hasTaylorCellSymbolsAlong_chainLevelLogField`): `F_j` (`chainAverageLog`) reads its field
on a box and has one stencil on all the tori (`exists_isStencilOf_chainAverageLog`), so `DF_j(0)`
and `D²F_j(0)` have symbols at the Bloch waves, and the chain rule applies.

## Main definitions

* `ZeroCouplingSetting.chainAverageLog n m j`: the map `F_j`, from the fields on the bonds of the
  fine lattice to the `ℓ²` fields on the bonds of the level `j`.

## Main statements

* `ZeroCouplingSetting.exists_isStencilOf_chainAverageLog`: `F_j` has one stencil on all the tori,
  analytic at `0`.
* `ZeroCouplingSetting.exists_hasTaylorCellSymbolsAlong_comp_of_isStencilOf`: the Taylor
  coefficients of a composite with maps with one regular stencil have symbols.
* `ZeroCouplingSetting.exists_hasTaylorCellSymbolsAlong_chainLevelLogField`: the symbols of the
  Taylor coefficients of `Φ` give those of the values on a cell of the coefficients of `Φ_j`.
* `ZeroCouplingSetting.eventually_exists_hasTaylorCellSymbolsAlong_chainLevelLogField`,
  `ZeroCouplingSetting.eventually_exists_hasTaylorSymbolsAlong_chainLevelLogField`: the Taylor
  coefficients of `Φ_j` have symbols, at every level.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-lem:top-taylor` (i), `S-prop:top-level` (d),
  `S-sec:symbols`; Core `lem:average`, `prop:relative-average`(iii).
-/

@[expose] public section

open Filter Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup MultiscaleAverages
open scoped TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-! ### The logarithmic coordinates of the averages as a map of the fine fields -/

/-- **The map `F_j(z) = (1/i) log M^j(e^{iz})`** from the fields `z` on the bonds of the fine
lattice of the chain to the `ℓ²` fields on the bonds of the level `j` (Core `def:average`,
`lem:logarithm`), with the averages of the setting: `Φ_j = F_j ∘ Φ` where `U(B) = e^{iΦ(B)}`
(`ofLp_chainAverageLog`, `chainLevelLogField`).  The averages are read through the exponential
chart and the logarithm (`iteratedAverageField`). -/
def chainAverageLog (n m j : ℕ) :
    (Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) →
      PiLp 2 fun _ : Fin 4 × Site (P.levelSize n m j) ↦ LieSpace G.lieInput_of_compactSpace :=
  iteratedAverageField (P.chainScales n m).blockRadius (P.chainScales n m).mT
    (P.chainScales n m).k (Average.InBall P.r) Average.logU
    (fun X ↦ ((LieSpace.expChart X : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (fun W ↦ LieSpace.proj G.lieInput_of_compactSpace
      ((1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ))) j

/-- **`F_j(z)` is the logarithm of the average of `e^{iz}`**. -/
theorem ofLp_chainAverageLog (n m j : ℕ)
    (z : Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) :
    (P.chainAverageLog n m j z).ofLp = configLog G.lieInput_of_compactSpace
      (Mpow (P.chainScales n m).blockRadius (P.chainScales n m).mT
        (P.chainScales n m).k (Average.InBall P.r) Average.logU
          (expField G.lieInput_of_compactSpace 1 z).toConfig j) := by
  have h : (expField G.lieInput_of_compactSpace 1 z).toConfig =
      fun μ x ↦ ((LieSpace.expChart (z (μ, x)) : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
    funext μ x
    simp [GField.toConfig_apply]
  rw [h]
  rfl

/-- **`F_j(0) = 0`** (`Mpow_inBall_one`, `configLog_one`). -/
theorem chainAverageLog_zero {n m j : ℕ} (hj : j ≤ n + 1) : P.chainAverageLog n m j 0 = 0 := by
  refine WithLp.ofLp_injective 2 ?_
  rw [ofLp_chainAverageLog, expField_zero, GField.toConfig_one,
    Mpow_inBall_one (P.le_chainScales_k m hj), configLog_one]
  rfl

/-- **`F_j` is real analytic at `0`** (Core `lem:average-domain`(ii), `lem:logarithm`;
`analyticAt_real_Mpow_inBall_apply_of_eq_one`, `analyticAt_configLog`). -/
theorem analyticAt_chainAverageLog {n m j : ℕ} (hj : j ≤ n + 1) :
    AnalyticAt ℝ (P.chainAverageLog n m j) 0 := by
  have h₁ : (expField G.lieInput_of_compactSpace (1 : GField G (P.levelSize n m 0)) 0).toConfig =
      1 := by rw [expField_zero, GField.toConfig_one]
  have h := analyticAt_configLog G.lieInput_of_compactSpace (p₀ := 0)
    (U := fun z ↦ Mpow (P.chainScales n m).blockRadius (P.chainScales n m).mT
      (P.chainScales n m).k (Average.InBall P.r) Average.logU
        (expField G.lieInput_of_compactSpace 1 z).toConfig j)
    (analyticAt_real_Mpow_inBall_apply_of_eq_one P.isLogRadius.pos P.isLogRadius.lt_one.le
      (fun σ w ↦ analyticAt_expField_apply _ 1 σ w 0) h₁ (P.le_chainScales_k m hj))
    (by rw [h₁, Mpow_inBall_one (P.le_chainScales_k m hj)])
  refine (((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 × Site (P.levelSize n m j) ↦
    LieSpace G.lieInput_of_compactSpace).symm.toContinuousLinearMap.analyticAt _).comp h).congr
      (.of_forall fun z ↦ WithLp.ofLp_injective 2 ?_)
  rw [ofLp_chainAverageLog]
  rfl

/-- **One stencil for the logarithmic coordinates of the averages on all the tori** (Supplement
`S-sec:symbols`, "Symbols"; Core `lem:average`): for every step `n + 1` and level `j ≤ n + 1` the
maps `F_j(z) = (1/i) log M^j(e^{iz})` of the tori of the chain have one stencil, decimated by `L^j`,
real analytic at `0`: that of one large torus of the chain
(`isStencilOf_iteratedAverageField`). -/
theorem exists_isStencilOf_chainAverageLog {n j : ℕ} (hj : j ≤ n + 1) :
    ∃ σ : BondLocalMapStencil (Fin 4 × Unit) (LieSpace G.lieInput_of_compactSpace)
        (LieSpace G.lieInput_of_compactSpace),
      (∀ k, σ.IsRegular k) ∧ ∀ m, σ.IsStencilOf ((L ^ j : ℕ) : ℤ) (P.chainAverageLog n m j) := by
  obtain ⟨m', hm'⟩ := ((P.tendsto_chainScales_cellNum n (n + 1)).eventually_gt_atTop
    (2 * GridMaps.radL ((L - 1) / 2) j 0)).exists
  have hR : 2 * GridMaps.radL ((L - 1) / 2) j 0 < P.levelSize n m' 0 := by
    rw [← P.pow_mul_cellNum_eq_levelSize n m' 0 (Nat.zero_le _)]
    exact hm'.trans_le (Nat.le_mul_of_pos_left _ (pow_pos P.odd_L.pos _))
  refine ⟨BondLocalMapStencil.ofTorus (P.chainAverageLog n m' j), fun k ↦
    BondLocalMapStencil.isRegular_ofTorus (P.analyticAt_chainAverageLog hj).contDiffAt
      (P.chainAverageLog_zero hj), fun m ↦ ?_⟩
  have h := isStencilOf_iteratedAverageField (m := (P.chainScales n m).mT)
    (P.le_chainScales_k m hj) (P.le_chainScales_k m' hj) hR (Average.InBall P.r) Average.logU
    (fun X : LieSpace G.lieInput_of_compactSpace ↦
      ((LieSpace.expChart X : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (fun W ↦ LieSpace.proj G.lieInput_of_compactSpace
      ((1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ)))
  have hL : 2 * ((L - 1) / 2) + 1 = L := by have := P.odd_L; grind
  rw [hL] at h
  exact h

/-! ### The Taylor symbols -/

/-- **The Taylor symbols of a composite with maps with one stencil** (Supplement `S-lem:top-taylor`
(i), `S-sec:symbols`, "Symbols"): let the Taylor coefficients of maps `Φ_m` from the fields of the
top lattices of the chain to the fields on the bonds of the fine lattices have symbols
(`HasTaylorSymbolsAlong`), `Φ_m(0) = 0`, and let `F_m`, from these to the `ℓ²` fields on the bonds
of the level `j ≤ n + 1`, have one stencil of class `C²` at `0`, decimated by `L^j`.  If
`Ψ_m = F_m ∘ Φ_m` near `0` on the large tori, the values on a cell of the Taylor coefficients of
`Ψ_m` have symbols (`HasTaylorSymbolsAlong.hasTaylorCellSymbolsAlong_comp`,
`BondLocalMapStencil.hasFibreSymbol_of_isStencilOf`,
`BondLocalMapStencil.hasBlochFibreSymbol₂Along_of_isStencilOf`). -/
theorem exists_hasTaylorCellSymbolsAlong_comp_of_isStencilOf {E E₁ V₁ W₀ W' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁] [NormedAddCommGroup W₀]
    [NormedSpace ℝ W₀] [AddCommGroup W'] [Module ℂ W'] [FiniteDimensional ℂ W'] {n j : ℕ}
    (hj : j ≤ n + 1) {e₁ : RealForm E₁ V₁} {e₀' : RealForm W₀ W'}
    {Φ : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → E) →
      Fin 4 × Site (P.levelSize n m 0) → E₁}
    {φ₁ φ₁' : EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
      Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → V₁}
    {φ₂ : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → V₁}
    (hΦ : HasTaylorSymbolsAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ e₁) Φ φ₁ φ₁' φ₂)
    (hΦ₂ : ∀ᶠ m in atTop, ContDiffAt ℝ 2 (Φ m) 0) (hΦ₀ : ∀ᶠ m in atTop, Φ m 0 = 0)
    {σ : BondLocalMapStencil (Fin 4 × Unit) E₁ W₀} (hσ : σ.IsRegular 2)
    {F : ∀ m, (Fin 4 × Site (P.levelSize n m 0) → E₁) →
      PiLp 2 fun _ : Fin 4 × Site (P.levelSize n m j) ↦ W₀}
    (hF : ∀ᶠ m in atTop, σ.IsStencilOf ((L ^ j : ℕ) : ℤ) (F m))
    {Ψ : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → E) →
      Fin 4 × Site (P.levelSize n m j) → W₀}
    (hΨ : ∀ᶠ m in atTop, ∀ᶠ B in 𝓝 0, Ψ m B = (F m (Φ m B)).ofLp) :
    ∃ (ψ₁ ψ₁' : EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
          Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → W')
      (ψ₂ : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
          Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → W'),
      HasTaylorCellSymbolsAlong atTop (fun m ↦ P.towerBondChart n m j hj)
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m j) ↦ e₀') Ψ ψ₁ ψ₁' ψ₂ := by
  have hK := P.tendsto_chainScales_cellNum n (n + 1)
  have hN (m : ℕ) := P.pow_mul_cellNum_eq_levelSize n m 0 (Nat.zero_le _)
  have hc' (m : ℕ) := P.towerBondChart_isAffineIntOver n m j hj
  have hcz (m : ℕ) := P.towerBondChart_isAffineIntOver n m 0 (Nat.zero_le _)
  have hF₂ : ∀ᶠ m in atTop, ContDiffAt ℝ 2 (F m) 0 := hF.mono fun m h ↦ by
    obtain ⟨ι, -, -, h⟩ := h
    exact h.contDiffAt hσ.contDiffAt
  -- the composite as a map to the `ℓ²` fields
  have hΨ' : ∀ᶠ m in atTop, (fun B ↦ WithLp.toLp 2 (Ψ m B)) =ᶠ[𝓝 0] fun B ↦ F m (Φ m B) :=
    hΨ.mono fun m h ↦ h.mono fun B hB ↦ WithLp.ofLp_injective 2 hB
  have h := hΦ.hasTaylorCellSymbolsAlong_comp (Ψ := fun m B ↦ WithLp.toLp 2 (Ψ m B)) hΨ' hF₂ hΦ₂
    hΦ₀ (BondLocalMapStencil.hasFibreSymbol_of_isStencilOf (hσ.of_le one_le_two) hK hN hc' hcz hF
      e₁ e₀')
    (continuous_bondMapSymbol₁ _ _ _ _ _ (continuous_stencilSlots _ _ _ _ _ _))
    (momentumPeriodic_bondMapSymbol₁ _ _ _ _ _ fun ℓ hℓ p ↦
      stencilSlots_add_of_mem_cubicLattice _ _ _ _ _ _ p hℓ)
    (BondLocalMapStencil.hasBlochFibreSymbol₂Along_of_isStencilOf hσ hK hN hc' hcz hF e₁
      e₀').hasBlochSymbol₂Along
  refine ⟨_, _, _, h.clm_comp (g := fun m ↦ (PiLp.continuousLinearEquiv 2 ℝ
    fun _ : Fin 4 × Site (P.levelSize n m j) ↦ W₀).toContinuousLinearMap) (fun _ _ ↦ rfl) ?_⟩
  filter_upwards [hΨ', hF₂, hΦ₂, hΦ₀] with m hm hFm hΦm hΦ₀m
  exact (ContDiffAt.comp 0 (by rwa [hΦ₀m]) hΦm).congr_of_eventuallyEq hm

/-- **The Taylor symbols of `Φ` give those of the coordinates `Φ_j` of the levels** (Supplement
`S-lem:top-taylor` (i): `B_k(τB)` is holomorphic and commutes with the translations of `T^{(k)}`,
its coefficient of first order is `B_{k,1} = Q_kH_kB - dΛ_kB`; `S-prop:top-level` (d);
`S-sec:symbols`, "Symbols"): for a step `n + 1` and a level `j ≤ n + 1`, if the Taylor
coefficients of the logarithm `Φ` of `U(B)` on the fine lattice have the symbols `φ₁`, `φ₁'`,
`φ₂` (`HasTaylorSymbolsAlong`), `Φ` is real analytic at `0` with `Φ(0) = 0`, and
`U(B) = e^{iΦ(B)}` near `0` on the large tori, then the values on a cell of the Taylor coefficients
of `Φ_j` have symbols (`HasTaylorCellSymbolsAlong`).

At `j = 0`, `Φ_0 = Φ` (`chainLevelLogField_zero_eq`) and the symbols are `φ₁`, `φ₁'`, `φ₂`.

At `j ≥ 1`, near `0`, `Φ_j = F_j ∘ Φ` with `F_j(z) = (1/i) log M^j(e^{iz})` (`chainAverageLog`), a
map with one analytic stencil on all the tori (`exists_isStencilOf_chainAverageLog`) and
`F_j(0) = 0`.  By the chain rule the coefficients of `Φ_j` are `DF_j(0)` at those of `Φ`, plus
`D²F_j(0)` at the pairs of the coefficients of first order, and the derivatives of a map with a
stencil have trigonometric polynomials as symbols
(`exists_hasTaylorCellSymbolsAlong_comp_of_isStencilOf`).  `DF_j(0)` is the derivative of the
averages as they are, so the terms `Q_kH_kB` and `-dΛ_kB` of `B_{k,1}` are not separated. -/
theorem exists_hasTaylorCellSymbolsAlong_chainLevelLogField {n j : ℕ} (hj : j ≤ n + 1)
    {φ₁ φ₁' : EuclideanSpace ℝ (Fin 4) → Fin 4 → LieSpace G.lieInput_of_compactSpace →
      Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ}
    {φ₂ : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → LieSpace G.lieInput_of_compactSpace →
      Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ}
    (hT : HasTaylorSymbolsAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦
            LieSpace.realForm G.lieInput_of_compactSpace) (P.chainLogField n) φ₁ φ₁' φ₂)
    (han : ∀ m, AnalyticAt ℝ (P.chainLogField n m) 0) (h0 : ∀ m, P.chainLogField n m 0 = 0)
    (hid : ∀ᶠ m in atTop, ∀ᶠ B in 𝓝 0, P.towerConfig n m (P.chainLandauConfig n m B) =
      (expField G.lieInput_of_compactSpace 1 (P.chainLogField n m B)).toConfig) :
    ∃ (ψ₁ ψ₁' : EuclideanSpace ℝ (Fin 4) → Fin 4 → LieSpace G.lieInput_of_compactSpace →
          Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ)
      (ψ₂ : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → LieSpace G.lieInput_of_compactSpace →
          Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ),
      HasTaylorCellSymbolsAlong atTop (fun m ↦ P.towerBondChart n m j hj)
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m j) ↦
          LieSpace.realForm G.lieInput_of_compactSpace)
        (fun m ↦ P.chainLevelLogField n m j) ψ₁ ψ₁' ψ₂ := by
  rcases j with _ | j
  · exact ⟨φ₁, φ₁', φ₂, hT.toHasTaylorCellSymbolsAlong⟩
  · obtain ⟨σ, hσ, hF⟩ := P.exists_isStencilOf_chainAverageLog hj
    refine P.exists_hasTaylorCellSymbolsAlong_comp_of_isStencilOf hj hT
      (.of_forall fun m ↦ (han m).contDiffAt) (.of_forall h0) (hσ 2) (.of_forall hF)
      (hid.mono fun m hm ↦ hm.mono fun B hB ↦ ?_)
    rw [chainLevelLogField, chainLevelConfig, hB, ofLp_chainAverageLog]

/-- **The values on a cell of the Taylor coefficients of `Φ_j` have symbols** (Supplement
`S-lem:top-taylor` (i), `S-prop:top-level` (d); `S-sec:symbols`, "Symbols"): in the regime, for
every step `n + 1` and level `j ≤ n + 1`, from the symbols of the Taylor coefficients of `Φ`
(`eventually_exists_hasTaylorSymbolsAlong_chainLogField`), its analyticity, `Φ(0) = 0` and
`U(B) = e^{iΦ(B)}` near `0` (`exists_hasTaylorCellSymbolsAlong_chainLevelLogField`). -/
theorem eventually_exists_hasTaylorCellSymbolsAlong_chainLevelLogField
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      ∃ (φ₁ φ₁' : EuclideanSpace ℝ (Fin 4) → Fin 4 → LieSpace G.lieInput_of_compactSpace →
          Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ)
        (φ₂ : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → LieSpace G.lieInput_of_compactSpace →
          Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ),
        HasTaylorCellSymbolsAlong atTop (fun m ↦ P.towerBondChart n m j hj)
          (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m j) ↦
            LieSpace.realForm G.lieInput_of_compactSpace)
          (fun m ↦ P.chainLevelLogField n m j) φ₁ φ₁' φ₂ := by
  filter_upwards [eventually_exists_hasTaylorSymbolsAlong_chainLogField,
    eventually_analyticAt_chainLogField, eventually_chainLogField_zero,
    eventually_towerConfig_chainLandauConfig_eq_expField] with P hT han h0 hid n j hj
  obtain ⟨φ₁, φ₁', φ₂, hT⟩ := hT n
  exact P.exists_hasTaylorCellSymbolsAlong_chainLevelLogField hj hT (han n) (h0 n) (hid n)

/-- **The Taylor coefficients of `Φ_j` have symbols** (Supplement `S-lem:top-taylor` (i)): the
coefficients at the plane waves are Bloch waves, `Φ_j` being equivariant
(`eventually_isEquivariantNear_chainLevelLogField`, `HasTaylorSymbolsAlong.of_isEquivariantNear`),
and their values on a cell have symbols
(`eventually_exists_hasTaylorCellSymbolsAlong_chainLevelLogField`). -/
theorem eventually_exists_hasTaylorSymbolsAlong_chainLevelLogField [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      ∃ (φ₁ φ₁' : EuclideanSpace ℝ (Fin 4) → Fin 4 → LieSpace G.lieInput_of_compactSpace →
          Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ)
        (φ₂ : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → LieSpace G.lieInput_of_compactSpace →
          Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ),
        HasTaylorSymbolsAlong atTop (fun m ↦ P.towerBondChart n m j hj)
          (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m j) ↦
            LieSpace.realForm G.lieInput_of_compactSpace)
          (fun m ↦ P.chainLevelLogField n m j) φ₁ φ₁' φ₂ := by
  filter_upwards [eventually_exists_hasTaylorCellSymbolsAlong_chainLevelLogField,
    eventually_isEquivariantNear_chainLevelLogField] with P hT he n j hj
  obtain ⟨φ₁, φ₁', φ₂, h⟩ := hT n j hj
  exact ⟨φ₁, φ₁', φ₂, HasTaylorSymbolsAlong.of_isEquivariantNear (fun _ _ _ ↦ rfl)
    (fun m ↦ he n m j hj) h⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
