module

public import CoreLean.WilsonLoop.Core.BoundaryActionBound
public import CoreLean.WilsonLoop.Core.CellSmoothGauge
public import CoreLean.WilsonLoop.Core.RegularValues
public import CoreLean.WilsonLoop.Core.SmoothPair
public import CoreLean.WilsonLoop.Core.TermLayerPlaquettes
public import CoreLean.WilsonLoop.Proof.CellSmooth
public import CoreLean.WilsonLoop.Proof.ConstructionEstimates
public import CoreLean.WilsonLoop.Proof.ReferenceCoefficientBound
public import CoreLean.WilsonLoop.Proof.RegularCellDomains
public import CoreLean.WilsonLoop.Proof.RunBackgroundCritical
public import CoreLean.WilsonLoop.Proof.RunDensities
public import CoreLean.WilsonLoop.Proof.RunLabels
public import CoreLean.WilsonLoop.Proof.StepFunctionalSymm

/-!
# The values of the regular sums of the densities of a construction — Core `eq:theorem-two`

Core `thm:inductive`(iii) (`Continuum Limit Drafts/BALABAN_CORE.tex`, proved in
`sec:regular-values`; [WL] `thm:densities`(iii), `eq:balaban-theorem-two`) bounds the sums of the
first family of regular terms of the densities, less the counterterm, by the numbers of the points
of the layers (`Core/RegularValues.lean`).  This file states it for the densities of the histories
of a construction of [WL], from the property that they are densities
(`ParameterConstants.TubeSetting.IsHistoryDensities`).

## Main definitions

* `ZeroCouplingSetting.WLConstruction.HasRegularValues`: the bound for all densities of the
  histories of a construction, with given numbers of the spaces of pairs.

## Main statements

* `exists_eventually_hasRegularValues`: **Core `eq:theorem-two`** for the constructions with given
  constants, with a number `E₁(β')` uniform in the torus.
* `exists_eventually_hasLocalRegularValues`: the bounds of the boundary action and of the local sums
  of the cells, from which it follows.
* `exists_hasLocalCellBound`: the bound of the local sum of a cell at any field with values in `G`
  which is regular near the cell, for the backgrounds and for the configurations of a component.

## Implementation notes

* **The numbers of the spaces of pairs.**  The regular terms are holomorphic on the spaces
  `𝔘^c_j`, which read the constants of the derived configurations, `β_d`, `B_r` and `M_c`.  They
  are constants of the construction in the Core, so `E₁` may depend on them, and they are fixed
  before it (`PairSpaceParams.HasNumbers`).  The property `WLConstruction.HasDensities` has these
  numbers, for a Core run of the history; the bounds here are for the densities of the
  construction's own run (`TubeSetting.IsHistoryDensities`), which that property does not give.
  For a Core run use `exists_eventually_hasRegularValues_and_firstRegularCost_of_isHistoryCoreRun`
  (`Proof/CoreRunRegularValues.lean`).

## References

* Core `thm:inductive`(iii), `eq:theorem-two`, `sec:regular-values`; [WL] `thm:densities`(iii),
  `eq:balaban-theorem-two`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField

variable {N : ℕ}

/-- **`κ ≥ κ_pol`**, the threshold `polarisationKappa = 2⁹ (6 log 2 + 1) + 2 + 2⁷` of Core
`lem:polarisation-covering` and `cor:infinite-volume-coefficient`: the Core has `κ ≥ 2¹⁵`. -/
theorem WLConstantConditions.polarisationKappa_le_κ {L : ℕ} {T : TermConstants}
    {C : PreCouplingConstants L} {eMc : ℕ} {O : OldTestsConstants}
    {K : DensityConstructionConstants} (h : WLConstantConditions T C eMc O K) :
    polarisationKappa ≤ K.κ := by
  have h₁ := h.two_pow_fifteen_le_κ
  have h₂ := Real.log_two_lt_d9
  rw [polarisationKappa]
  linarith only [h₁, h₂]

/-- **The densities of the histories of a construction have the bound `eq:theorem-two`** (Core
`thm:inductive`(iii); [WL] `eq:balaban-theorem-two`), with the constants `K`, the numbers `P₀`,
`β_d`, `B_r`, `M_c = L^{mc}` of the spaces of pairs and the function `E₁`: on every tube setting on
a torus which admits the steps, for all spaces of the Core with these numbers, every history of the
tube and all shared data with which its densities `ϱ_n`, `n ≤ k`, are densities, with the reference
length of half the side (`TubeSetting.IsHistoryDensities`), every term of every `ϱ_n` has the bound
(`CoreTerm.HasRegularValues`) with the number `E₁(β')` for every exponent `β' ∈ (0, β_d]`. -/
def ZeroCouplingSetting.WLConstruction.HasRegularValues {G : GaugeGroup N} [NeZero N]
    [CompactSpace G.carrier] {L : ℕ} [NeZero L] {P : ZeroCouplingSetting G L} {T : TermConstants}
    (w : P.WLConstruction T) (K : DensityConstructionConstants) {hG : G.LieInput}
    (P₀ : DerivedConstants hG L) (βd Br : ℝ) (mc : ℕ) (E₁ : ℝ → ℝ) : Prop :=
  ∀ S : w.PC.TubeSetting, S.Admits → ∀ (Pp : PairSpaceParams N S.cubeSystem G)
    (derivedOver : (j : ℕ) → (hj : j ≤ S.cubeSystem.k) →
      PairSetsOver N (S.cubeSystem.pi j hj))
    (relicFamilies : (m : ℕ) → (Y : Finset (Site S.cubeSystem.size)) →
      Set (PolydiscFamily (PairOn N Y × (Site S.cubeSystem.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) ×
        (Fin m → Form1 N S.cubeSystem.size)))),
    Pp.HasNumbers P₀ βd Br mc →
    ∀ (β₁ βc : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ), S.tube.IsHistory S.K S.k x →
    ∀ D : DensityCouplings N S.cubeSystem,
      S.IsHistoryDensities (w.runFamily.runData S)
        (DensitySpaces.core Pp S.ref derivedOver relicFamilies) K.refCoeff
        (S.cubeSystem.size / 2) β₁ βc x D →
      ∀ n (hn : n ≤ S.k) i, ∀ β' ∈ Set.Ioc 0 βd,
        ((S.historyDensity (w.runFamily.runData S) (β₁ + βc) x n hn).term i).HasRegularValues
          (w.runFamily.runData S).c D (E₁ β') β'

/-- The two local estimates for a cell (Core `sec:regular-values`): at the first two layers
bound its base point actions. At subsequent layers use the gauge and the reading of
`lem:cell-smooth` with the same bound `R`. -/
def RegularFamily.HasLocalCellBound {C : CubeSystem} {n j : ℕ} {hj : j ≤ C.k} {G : GaugeGroup N}
    (E : RegularFamily N (C.pi j hj) (C.cells j hj)) (a : ℝ) (hG : G.LieInput) (β : ℝ)
    (ℓ : Label C n) (b : (C.pi j hj).Idx) (U : Config N C.size) (R : ℝ) : Prop :=
  (ℓ.cellLayer hj b < j + 2 →
    ‖(β : ℂ) * ∑ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites b),
      weightedAction ((C.cells j hj).hat z) U‖ ≤ R) ∧
  (j + 2 ≤ ℓ.cellLayer hj b → ∃ u : Site C.size → G.carrier,
    (∀ X ∈ Cubes.domains (C.pi j hj).num, ∀ hX : (C.pi j hj).unionSites X ⊆ ℓ.lowerCellCube hj b,
      ∀ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites X),
        E X (((PairOn.ofCurrent a hG (ℓ.lowerCellCube hj b) U).gauge fun x ↦
            u x).interiorPart.restrict
          hX) z = E X (PairOn.ofCurrent a hG _ U) z) ∧
    ‖E.nearCellSum β b (ℓ.cellReach hj b) (PairOn.ofCurrent a hG (ℓ.lowerCellCube hj b) U) u‖ ≤ R)

/-- Both readings bound the local part of the cell sum (Core `eq:cell-smooth`). -/
theorem RegularFamily.HasLocalCellBound.norm_localCellSum_le {C : CubeSystem} {n j : ℕ}
    {hj : j ≤ C.k} {G : GaugeGroup N} {E : RegularFamily N (C.pi j hj) (C.cells j hj)}
    {a β R : ℝ} {hG : G.LieInput} {ℓ : Label C n} {b : (C.pi j hj).Idx} {U : Config N C.size}
    (h : E.HasLocalCellBound a hG β ℓ b U R) : ‖E.localCellSum a hG β ℓ b U‖ ≤ R := by
  rcases lt_or_ge (ℓ.cellLayer hj b) (j + 2) with hb | hb
  · rw [localCellSum_of_lt hb, norm_neg]
    exact h.1 hb
  · obtain ⟨u, he, hu⟩ := h.2 hb
    rwa [localCellSum_eq_nearCellSum hb u he]

/-- The local estimates at the backgrounds of a term (Core `eq:theorem-two`):
the boundary action and each local sum, before adding the far domains. -/
def CoreTerm.HasLocalRegularValues {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [NeZero N]
    [CompactSpace G.carrier] (t : CoreTerm C G n) (c : DensityConstants C G)
    (D : DensityCouplings N C) (B β' : ℝ) : Prop :=
  ∀ x ∈ t.history, t.testFunction c x ≠ 0 →
    D.HasBoundaryActionBound t.label (t.backgroundConfig x) B ∧
      ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → ∀ b ∈ (C.pi j hj).inner (t.label.innerΛ j hj),
        (D.E j hj).HasLocalCellBound (C.spacing 0) c.hG (D.β j) t.label b (t.backgroundConfig x)
          (B * (C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ (t.label.cellLayer hj b - j))⁻¹ ^ (4 + β'))

/-- **The bound of a cell at a field which is regular near the cell** (Core `sec:regular-values`, "The cells" to "The near part"): beyond a block size there are a number `ᾱ > 0` and
a function `B` of the exponent such that for the terms of a regular and covariant family with a coefficient of the family, and for every field, the local part
of the sum over a cell has the bound `B(β') M⁴ h^{4+β'}`, `h = a_j / a_i`, if near the cell the field has plaquettes of at most `1/2` in the unit `a_j` (the first two layers) and is
regular with the constant `ᾱ` (the later layers).  The field is the background of a term, or the first configuration in the body of a component. -/
theorem exists_hasLocalCellBound {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple) {L : ℕ} (hL : 49 ≤ L) :
    ∃ Mc m₀ : ℕ, ∀ {P₀ : DerivedConstants G.lieInput_of_compactSpace L}, P₀.Good → ∀ {βd : ℝ}, βd ≤ P₀.βb → ∀ (Br : ℝ) (mc eM : ℕ), Mc ≤ L ^ mc → m₀ ≤ eM →
    ∀ {α₀ α₁ κ E₀ : ℝ}, 0 < α₀ → 0 < α₁ → polarisationKappa ≤ κ → 0 < E₀ → ∀ K₉ : ℝ, ∃ (Cβ ᾱ : ℝ) (B : ℝ → ℝ), 0 < Cβ ∧ 0 < ᾱ ∧ (∀ β', 24 * (Cβ * E₀) ≤ B β') ∧
      ∀ C : CubeSystem, C.L = L → C.eM = eM → ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.HasNumbers P₀ βd Br mc → ∀ {n : ℕ} (ℓ : Label C n) {j : ℕ} (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)),
        E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀) E₀ κ →
      ∀ {ℓr β : ℝ}, 32 * (C.M : ℝ) * C.L ^ C.k ≤ ℓr → ℓr ≤ C.size → c.IsRefCoeff K₉ ℓr hj E E₀ β →
        |β| ≤ Cβ * E₀ ∧ (c.IsCovariantFamily hj E → ∀ (b : (C.pi (j + 1) hj).Idx) (U : GField G C.size),
          (ℓ.cellLayer hj b < j + 1 + 2 → C.HasSmallHatPlaquettes hj b (1 / 2) U.toConfig) →
          (j + 1 + 2 ≤ ℓ.cellLayer hj b → ℓ.IsRegularNearCell hj c.hG b ᾱ U) →
          ∀ β' ∈ Set.Ioc 0 βd, E.HasLocalCellBound (C.spacing 0) c.hG β ℓ b U.toConfig (B β' * (C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ (ℓ.cellLayer hj b - (j + 1)))⁻¹ ^ (4 + β'))) := by
  have hG : G.LieInput := G.lieInput_of_compactSpace
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  obtain ⟨Mc, hnear⟩ := exists_norm_nearCellSum_le hsimple hL
  obtain ⟨m₀, cg, Bt, hcg, hBt, hgauge⟩ := exists_isSmoothPair_lowerCellCube (N := N) hG hL
  refine ⟨Mc, m₀, ?_⟩
  intro P₀ hP₀ βd hd Br mc eM hMc hm₀ α₀ α₁ κ E₀ hα₀ hα₁ hκ hE₀ K₉
  obtain ⟨cD, hcD, HD⟩ := hnear hP₀ hd Br mc eM hMc hα₀ hα₁ hκ K₉
  choose! CD hCD using HD
  obtain ⟨Cβ, hCβ, hβ⟩ := exists_abs_le_of_isRefCoeff hsimple hL hP₀ hd Br mc eM hα₀ hα₁ hκ K₉
  -- the small numbers
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (L : ℝ) ^ eM := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := hM ▸ one_le_pow₀ hL1
  have hM0 : 0 < M := by linarith only [hM1]
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = min 1 (cD / M) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := hτ ▸ lt_min one_pos (by positivity)
  have hτ1 : τ ≤ 1 := hτ ▸ min_le_left _ _
  have hτD : M * τ ≤ cD := by
    have h1 : τ ≤ cD / M := hτ ▸ min_le_right _ _
    rw [le_div_iff₀ hM0] at h1
    linarith only [h1]
  have hBt0 := hBt βd
  obtain ⟨ᾱ, hᾱ⟩ : ∃ ᾱ, ᾱ = min (cg / M) (τ / ((Bt βd + 1) * M)) := ⟨_, rfl⟩
  have hᾱ0 : 0 < ᾱ := hᾱ ▸ lt_min (by positivity) (by positivity)
  have hᾱ1 : M * ᾱ ≤ cg := by
    have h1 : ᾱ ≤ cg / M := hᾱ ▸ min_le_left _ _
    rw [le_div_iff₀ hM0] at h1
    linarith only [h1]
  have hᾱ2 : Bt βd * (M * ᾱ) ≤ τ := by
    have h1 : ᾱ ≤ τ / ((Bt βd + 1) * M) := hᾱ ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 0 ≤ M * ᾱ := by positivity
    linarith only [h1, h2]
  have hb0 : 0 ≤ Cβ * E₀ := by positivity
  have hL5 : (1 : ℝ) ≤ (L : ℝ) ^ 5 := one_le_pow₀ hL1
  refine ⟨Cβ, ᾱ, fun β' => |CD β'| * E₀ * M ^ 4 + 24 * (Cβ * E₀) * (L : ℝ) ^ 5, hCβ, hᾱ0, fun β' => ?_, ?_⟩
  · have h1 : 0 ≤ |CD β'| * E₀ * M ^ 4 := by positivity
    have h2 := mul_le_mul_of_nonneg_left hL5 (by positivity : 0 ≤ 24 * (Cβ * E₀))
    linarith only [h1, h2]
  intro C hCL hCe c hK Pp hp n ℓ j hj E hE ℓr β hℓr hℓs href
  subst hCL
  have hℓ0 : 0 ≤ ℓr := le_trans (by positivity) hℓr
  have hβb := hβ C rfl hCe c hK Pp hp hj E hE hℓ0 href
  refine ⟨hβb, fun hcov b U hfirst hlater β' hβ' => ?_⟩
  have hβd1 : βd < 1 := hp.βd_eq ▸ Pp.βd_lt_one
  have hMS : (C.M : ℝ) = M := by rw [hM, CubeSystem.M, Nat.cast_pow, hCe]
  have hCD0 : 0 ≤ |CD β'| * E₀ * M ^ 4 := by positivity
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · -- the first two layers
    have h1 := (hfirst hlt).norm_cellAction_le le_rfl
    rw [hMS] at h1 ⊢
    obtain ⟨e, he⟩ : ∃ e, e = ℓ.cellLayer hj b - (j + 1) := ⟨_, rfl⟩
    rw [← he, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have he1 : e ≤ 1 := by omega
    have hh1 : 1 ≤ (C.L : ℝ) ^ 5 * ((C.L : ℝ) ^ e)⁻¹ ^ (4 + β') := by
      have h2 : ((C.L : ℝ) ^ e) ^ (4 + β') ≤ (C.L : ℝ) ^ 5 := by
        calc ((C.L : ℝ) ^ e) ^ (4 + β') ≤ (C.L : ℝ) ^ (4 + β') :=
              Real.rpow_le_rpow (by positivity) ((pow_le_pow_right₀ hL1 he1).trans_eq (pow_one _)) (by linarith only [hβ'.1])
          _ ≤ (C.L : ℝ) ^ (5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hβ'.2, hβd1])
          _ = _ := by exact_mod_cast Real.rpow_natCast (C.L : ℝ) 5
      rw [Real.inv_rpow (by positivity), ← div_eq_mul_inv, one_le_div (by positivity)]
      exact h2
    calc |β| * _ ≤ Cβ * E₀ * (M ^ 4 * (96 * (1 / 2) ^ 2)) := mul_le_mul hβb h1 (norm_nonneg _) hb0
      _ = 24 * (Cβ * E₀) * M ^ 4 * 1 := by ring
      _ ≤ 24 * (Cβ * E₀) * M ^ 4 * ((C.L : ℝ) ^ 5 * ((C.L : ℝ) ^ e)⁻¹ ^ (4 + β')) := by gcongr
      _ = (0 + 24 * (Cβ * E₀) * (C.L : ℝ) ^ 5) * M ^ 4 * ((C.L : ℝ) ^ e)⁻¹ ^ (4 + β') := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add_left hCD0 _) (by positivity)) (by positivity)
  · -- the later layers
    have hU := hlater hge
    have hcl : ℓ.cellLayer hj b ≤ C.k := (ℓ.topLayer_le _).trans ℓ.ord_le
    obtain ⟨u, A, F, hrep⟩ := hgauge C rfl (Nat.pow_le_pow_right (by omega) (hm₀.trans_eq hCe.symm)) ℓ hj b hge hᾱ0.le (by rw [hMS]; exact hᾱ1) hU βd β' hβ'.1 hβ'.2 hβd1 βd
      (t := τ) (by rw [hMS]; exact hᾱ2)
    obtain ⟨m, hm⟩ : ∃ m, m = ℓ.cellLayer hj b - (j + 1) := ⟨_, rfl⟩
    have hjm : j + 1 + m = ℓ.cellLayer hj b := by omega
    have hsum := hCD β' hβ' C rfl hCe c hK Pp hp hj E hE hcov hℓr hℓs href m (by omega)
      (le_trans (by rw [hjm]; gcongr) hℓr) τ ⟨hτ0, hτ1⟩ (by rw [hMS]; exact hτD) b
    have hreach : (C.L ^ (m - 1) / 8) = ℓ.cellReach hj b := by
      rw [Label.cellReach, ite_eq_left hge, hm]
    rw [hreach] at hsum
    rw [← hm] at hrep
    obtain ⟨h1, h2⟩ := hsum _ u A F hrep
    have hUc : ∀ μ x, U.toConfig μ x ∈ G.complexified := fun μ x => G.carrier_le_complexified (U μ x).2
    have hq : (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG (ℓ.lowerCellCube hj b) U.toConfig).MemComplexified G := fun e => ⟨hUc _ _, current_mem_lieC _ c.hG hUc _ _⟩
    refine ⟨u, fun X hX hXs z hz => (h1 X hX hXs).2 hq z hz, h2.trans ?_⟩
    rw [← hm, hMS]
    have h3 : 0 ≤ 24 * (Cβ * E₀) * (C.L : ℝ) ^ 5 := by positivity
    calc CD β' * E₀ * M ^ 8 * ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β') ≤ |CD β'| * E₀ * M ^ 8 * ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β') := by
          gcongr
          exact le_abs_self _
      _ = (|CD β'| * E₀ * M ^ 4 + 0) * M ^ 4 * ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β') := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add_right h3 _) (by positivity)) (by positivity)

/-- **The local bounds in Core `sec:regular-values`**, uniform over the same histories and
spaces as `eq:theorem-two`. This requires the plaquette and coefficient estimates for the
boundary and the first two layers, and the smooth gauge and covariance for the near sum
(`prop:history-regular`(ii), `thm:minimiser`(iv), `def:regular-terms`(iv), `lem:cell-smooth`).
The extra factor `M⁴` of `lem:cell-smooth` is absorbed in `B`, chosen after the block size.  The
smooth gauge is taken with the Hölder exponent `β_d`, which gives every `β' ≤ β_d`, so that the
bound of `γ` does not depend on `β'`. -/
theorem exists_eventually_hasLocalRegularValues (G : GaugeGroup N) [NeZero N]
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (L : ℕ) [NeZero L] :
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      ∀ P₀ : DerivedConstants G.lieInput_of_compactSpace L, P₀.Good →
        ∀ βd Br : ℝ, βd ≤ P₀.βb → ∃ B : ℝ → ℝ, (∀ β', 0 ≤ B β') ∧
          P.ForallWLConstructionsBelow T C eMc O Hc
            (fun w ↦ ∀ S, (w.runFamily.runData S).c.IsConstructionConstants K S.ref)
            (fun w ↦ ∀ S : w.PC.TubeSetting, S.Admits →
              ∀ (Pp : PairSpaceParams N S.cubeSystem G) derivedOver relicFamilies,
              Pp.HasNumbers P₀ βd Br eMc →
              ∀ β₁ βc x, S.tube.IsHistory S.K S.k x → ∀ D : DensityCouplings N S.cubeSystem,
                S.IsHistoryDensities (w.runFamily.runData S)
                  (DensitySpaces.core Pp S.ref derivedOver relicFamilies) K.refCoeff
                  (S.cubeSystem.size / 2) β₁ βc x D →
                ∀ n (hn : n ≤ S.k) i, ∀ β' ∈ Set.Ioc 0 βd,
                  CoreTerm.HasLocalRegularValues
                    ((S.historyDensity (w.runFamily.runData S) (β₁ + βc) x n hn).term i)
                    (w.runFamily.runData S).c D (B β') β') := by
  have hG : G.LieInput := G.lieInput_of_compactSpace
  by_cases hL : 49 ≤ L
  swap
  · exact ⟨default, Filter.Eventually.of_forall fun P => absurd P.fortyNine_le_L hL⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  obtain ⟨Mc, m₀, hcell⟩ := exists_hasLocalCellBound hsimple hL
  refine ⟨default, ?_⟩
  filter_upwards [(ZeroCouplingSetting.exists_stepFunctional_fieldEquiv_history (G := G) (L := L)).filter_mono (ZeroCouplingSetting.wlRegime_le_regime G L),
    ZeroCouplingSetting.eventually_le_blockExp fun _ => m₀, ZeroCouplingSetting.eventually_le_eM₁ fun _ => Mc] with P hcov hm₀ hMcP T C hstage eMc O Hc K hc _ P₀ hP₀ βd Br hd
  have hE₀ := K.terms.E₀_pos
  have hκ := hc.polarisationKappa_le_κ
  -- the block sizes of a construction
  by_cases hP : Mc ≤ L ^ eMc ∧ P.e = C.m
  swap
  · refine ⟨fun _ => 0, fun _ => le_rfl, .const 1 one_pos, .of_forall fun γ w hw _ _ S => ?_⟩
    have hnum := w.hasPreCouplingNumbers S
    refine absurd ⟨?_, ?_⟩ hP
    · have h1 := (w.runFamily.runData S).c.L_mul_R₂_add_one_mul_M₁_le
      rw [hnum.eMc_eq, hw.eMc_eq, hnum.M₁_eq] at h1
      have h2 : Mc ≤ L ^ P.K.eM₁ := hMcP.trans (Nat.lt_pow_self (by omega)).le
      refine h2.trans (le_trans ?_ h1)
      exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by change 0 < L; omega) (Nat.succ_pos _))
    · rw [w.isWLConstruction.e_eq, ← hw.toPreCouplingConstants_eq]
  obtain ⟨hMc, hPe⟩ := hP
  obtain ⟨Cβ, ᾱ, B, hCβ, hᾱ, hB, hcell⟩ := hcell hP₀ hd Br eMc C.m hMc (hm₀.trans_eq hPe) K.terms.ᾱ₀_pos K.terms.ᾱ₁_pos hκ hE₀ K.refCoeff
  have hp₀ : 1 / 2 < C.p₀ := by
    have h1 := hstage.four_mul_r_add_one_lt
    have h2 := C.p₁_lt_p₀
    have h3 : (0 : ℝ) ≤ C.r := Nat.cast_nonneg _
    linarith only [h1, h2, h3]
  obtain ⟨γ₁, hγ₁, hcov⟩ := hcov C hPe hp₀
  have hN : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 1 / (2 * (Real.sqrt N + 1) * (L : ℝ) ^ 2) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    positivity
  have hsmall : Real.sqrt N * ((L : ℝ) ^ 2 * ε) ≤ 1 / 2 := by
    have h1 : (L : ℝ) ^ 2 * ε = 1 / (2 * (Real.sqrt N + 1)) := by
      rw [hε]
      field_simp
    rw [h1, mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith only [hN]
  have hB₃ := P.K.B₃_pos
  have ha₁ := P.K.a₁v_pos
  have hb0 : 0 ≤ Cβ * K.terms.E₀ := by positivity
  refine ⟨B, fun β' => le_trans (by positivity) (hB β'), .const 1 one_pos, ?_⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hγ₁),
    C.eventually_cascadeThreshold_ref ((eventually_le_nhds ha₁).and (eventually_const_mul_le_nhds_zero P.K.B₃ hᾱ)),
    C.eventually_cascadeBackgroundThreshold_ref (eventually_const_mul_le_nhds_zero (Hc.Kb P.K.B₃) hε0)]
    with γ hγ₁' hδs hεs w hw _ hwK S hS Pp dO rF hp β₁ βc x hx D hD
  -- the numbers of the run
  obtain ⟨hγ, hPC⟩ := hw.exists_PC_eq
  have hδS : ∀ j, w.PC.admissibleConstants.cascadeThreshold L S.ref j ≤ P.K.a₁v ∧ P.K.B₃ * w.PC.admissibleConstants.cascadeThreshold L S.ref j ≤ ᾱ :=
    (by rintro _ rfl S j; exact hδs hγ S j : ∀ PC : ParameterConstants L, PC = C.toParameterConstants γ hγ → ∀ (S : PC.TubeSetting) (j : ℕ),
      PC.admissibleConstants.cascadeThreshold L S.ref j ≤ P.K.a₁v ∧ P.K.B₃ * PC.admissibleConstants.cascadeThreshold L S.ref j ≤ ᾱ) _ hPC S
  have hεS : ∀ j, Hc.Kb P.K.B₃ * w.PC.admissibleConstants.cascadeBackgroundThreshold L S.ref j ≤ ε :=
    (by rintro _ rfl S j; exact hεs hγ S j : ∀ PC : ParameterConstants L, PC = C.toParameterConstants γ hγ → ∀ (S : PC.TubeSetting) (j : ℕ),
      Hc.Kb P.K.B₃ * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref j ≤ ε) _ hPC S
  have hCw : w.PC.toPreCouplingConstants = C := hw.toPreCouplingConstants_eq
  have hγw : w.PC.γ ≤ γ₁ := by
    rw [hPC]
    exact hγ₁'
  have hcovS := hcov hCw hγw S
  have hcellS := @hcell S.cubeSystem rfl (by rw [ParameterConstants.TubeSetting.cubeSystem_eM, hCw])
  have hMS : (S.cubeSystem.M : ℝ) = (L : ℝ) ^ C.m := by
    rw [CubeSystem.M, Nat.cast_pow, ParameterConstants.TubeSetting.cubeSystem_eM, hCw]
    rfl
  have hRun := w.runFamily.isRunData S
  have hnum := w.hasPreCouplingNumbers S
  have hplaq := w.hasPlaquetteHistories S
  rw [hw.Hc_eq] at hplaq
  have hreg := w.isWLConstruction.isWLRun.hasRegularHistories S
  have hK : (w.runFamily.runData S).c.minimiser.IsMinimalOrbit (w.runFamily.runData S).c.hr (w.runFamily.runData S).c.hG :=
    hnum.transport (p := fun _ hr K _ _ => K.IsMinimalOrbit hr (w.runFamily.runData S).c.hG) P.isMinimalOrbit
  have hKS := hwK S
  have hcovD := hcovS (w.runFamily.runData S) hRun { hnum.toHasPreCouplingNumbers with eMc_eq := rfl } hS x hx
  have hmT : C.m + 4 ≤ S.mT := by
    have h1 := S.admits_iff.1 hS
    rw [← hCw]
    omega
  generalize w.runFamily.runData S = 𝔇 at *
  -- the reference length
  have hℓ : (S.cubeSystem.size : ℝ) / 2 = (L : ℝ) ^ (S.mT + S.k) := by
    rw [Scales.size]
    push_cast
    rw [mul_div_cancel_left₀ _ two_ne_zero]
    rfl
  have hℓr : ∀ i ≤ S.k, 32 * (S.cubeSystem.M : ℝ) * (S.cubeSystem.L : ℝ) ^ i ≤ (S.cubeSystem.size : ℝ) / 2 := fun i hi => by
    have h32 : (32 : ℝ) ≤ (L : ℝ) ^ 4 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 49) (by exact_mod_cast hL) 4)
    rw [hℓ, hMS]
    calc 32 * (L : ℝ) ^ C.m * (L : ℝ) ^ i ≤ (L : ℝ) ^ 4 * (L : ℝ) ^ C.m * (L : ℝ) ^ i := by gcongr
      _ = (L : ℝ) ^ (C.m + 4 + i) := by ring
      _ ≤ _ := pow_le_pow_right₀ hL1 (Nat.add_le_add hmT hi)
  intro n hn i β' hβ' y hy hχ
  have hF := S.stateLocal_historyForm 𝔇 (β₁ + βc) x n hn i
  have hh := S.hasHistories_historyDensity 𝔇 (β₁ + βc) x hn i
  have hax : ((S.historyDensity 𝔇 (β₁ + βc) x n hn).term i).HasAxialBackground 𝔇.c 𝔇.c.𝔱 := 𝔇.hasAxialBackground_term_run _ _ n hn i
  have hsep := (S.isSpaced_label_historyDensity 𝔇 (β₁ + βc) x n hn i).separated
  rcases Nat.eq_zero_or_pos n with rfl | hn₀
  · exact ⟨fun j _ hj₁ hj₀ => absurd (hj₁.trans hj₀) (by omega), fun j _ hj₁ hj₀ => absurd (hj₁.trans hj₀) (by omega)⟩
  have hβd1 : βd < 1 := hp.βd_eq ▸ Pp.βd_lt_one
  -- the regular terms and their coefficients
  have hregE : ∀ j (hj : j ≤ S.cubeSystem.k), 1 ≤ j → j ≤ n → (D.E j hj).IsRegular G
      (fun X ↦ pairSpace Pp j ((S.cubeSystem.pi j hj).unionSites X) K.terms.ᾱ₀ K.terms.ᾱ₁ K.terms.ᾱ₀) K.terms.E₀ K.κ := fun j hj hj₁ hjn => by
    rw [← hKS.ᾱ₀_eq, ← hKS.ᾱ₁_eq, ← hKS.E₀_eq, ← hKS.κ_eq]
    exact (hD.isDensity n hn).regular j hj hj₁ hjn
  have href : ∀ j (hj : j < S.k), 𝔇.c.IsRefCoeff K.refCoeff ((S.cubeSystem.size : ℝ) / 2) hj (D.E (j + 1) hj) K.terms.E₀ (D.β (j + 1)) := fun j hj => by
    rw [hD.β_eq j hj, ← hKS.E₀_eq]
    exact hD.isRefCoeff_β hj
  have hcellj := fun j (hj : j < S.k) (hjn : j + 1 ≤ n) => hcellS 𝔇.c hK Pp hp ((S.historyDensity 𝔇 (β₁ + βc) x n hn).term i).label hj (D.E (j + 1) hj)
    (hregE _ hj (Nat.succ_pos _) hjn) (hℓr _ le_rfl) (div_le_self (Nat.cast_nonneg _) one_le_two) (href j hj)
  have hβD : ∀ j, 1 ≤ j → j ≤ n → |D.β j| ≤ Cβ * K.terms.E₀ := fun j hj₁ hjn => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj₁)
    exact (hcellj j (hjn.trans hn) hjn).1
  -- the regularity of the background
  have hδn := hRun.δ_eq n
  have hδ0 := hRun.δ_pos n
  have hδa : 𝔇.δ n ≤ 𝔇.c.historyTests.cubeTest.a₁v := by
    have h1 := (hδS n).1
    rw [← hδn, ← hnum.a₁v_eq] at h1
    exact h1
  have hd := CoreTerm.dataRegular_of_hasHistory hF hh (hreg.historyRegular hRun) hn₀ (fun _ hi ↦ hreg.δ_le hRun hi)
  have hset := 𝔇.c.minimiserSetting hK (hplaq.2.oldTestsNumbers 0 (hn₀.trans_le hn)).eMc_le_eM₂
  have hU := (hset.background_mem_regularFields hn₀.ne' _ hδa (hd y hy hχ)).1
  rw [max_eq_left hδ0.le, hnum.B₃_eq] at hU
  have hUe : SupportField.restrict ((S.historyDensity 𝔇 (β₁ + βc) x n hn).term i).label.supportPlus (((S.historyDensity 𝔇 (β₁ + βc) x n hn).term i).backgroundField y) =
      ((S.historyDensity 𝔇 (β₁ + βc) x n hn).term i).label.background 𝔇.c.historyTests.cubeTest 𝔇.c.historyTests.𝔱 (((S.historyDensity 𝔇 (β₁ + βc) x n hn).term i).data y) := by
    rw [CoreTerm.backgroundField_eq, SupportField.restrict_extend]
    exact hax hn₀ y
  rw [← hUe] at hU
  -- the plaquettes of the background
  have hpl := (CoreTerm.layerPlaquettesLE_backgroundField hF hh hax (hplaq.historyLayerPlaquettes hRun) hn₀ hy hχ).mono (β' := fun _ => ε) fun j _ => by
    rw [hnum.B₃_eq]
    exact hεS j
  have hbg := ((hD.isDensity n hn).term i).backgroundIn y hy hχ
  obtain ⟨a, ha⟩ : ∃ a, a = Real.sqrt N * ((L : ℝ) ^ 2 * ε) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by
    rw [ha]
    positivity
  have ha2 : a ^ 2 ≤ 1 / 4 := by
    refine (pow_le_pow_left₀ ha0 (ha ▸ hsmall) 2).trans (by norm_num)
  refine ⟨fun j hj hj₁ hjn Ω hΩ ψ hψ => ?_, fun j hj hj₁ hjn b hb => ?_⟩
  · -- the remainder of the counterterm
    refine (hpl.hasBoundaryActionBound hsep hε0.le hsmall hb0 hβD j hj hj₁ hjn Ω hΩ ψ hψ).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    change Cβ * K.terms.E₀ * (48 * (Real.sqrt N * ((L : ℝ) ^ 2 * ε)) ^ 2) ≤ _
    rw [← ha]
    calc Cβ * K.terms.E₀ * (48 * a ^ 2) ≤ Cβ * K.terms.E₀ * (48 * (1 / 4)) := by gcongr
      _ ≤ 24 * (Cβ * K.terms.E₀) := by linarith only [hb0]
      _ ≤ _ := hB β'
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj₁)
    have hjk : j < S.k := hjn.trans hn
    refine (hcellj j hjk hjn).2 (hD.isCovariantFamily hjk (hcovD D.β j hjk)) b _ (fun _ z hz x' hx' μ ν hμν => ?_) (fun hge => ?_) β' hβ'
    · refine (hpl.hasSmallHatPlaquettes hε0.le hj hj₁ hb z hz x' hx' μ ν hμν).trans ?_
      gcongr
      exact hsmall
    · refine Label.isRegularNearCell_of_mem_regularFields (regularFields_mono (by rw [hδn]; exact (hδS n).2) hU) (Finset.subset_inter ?_ ?_)
      · refine (Label.siteBox_centre_subset_Ω (by omega)).trans ((DomainSeq.Ω_anti (Label.toDomainSeq _) (by omega)).trans ((Label.Ω_one_subset_support _ hn₀).trans (Label.support_subset_supportPlus _)))
      · exact Label.siteBox_centre_subset_Ω (by omega)

/-- **Core `eq:theorem-two`: the values of the regular sums** (Core `thm:inductive`(iii) for the
first family, `sec:regular-values`; [WL] `thm:densities`(iii), `eq:balaban-theorem-two`).  For a
simple group there is a threshold of the constants such that for all constants with the conditions
of [WL] beyond it and all numbers of the spaces of pairs, with the block size `M_c = L^{eMc}` of the
construction, with good constants of the derived configurations (upstream's `DerivedConstants.Good`)
and `β_d ≤ β_b` for the exponent `β_b` of `thm:background-field` (the Core has `β_b = ½(1 + β_d)`),
there is a function `E₁ ≥ 0` of the exponent `β'` such that for all small `γ` the densities of the
histories of every construction with these constants have the bound
`ZeroCouplingSetting.WLConstruction.HasRegularValues`.  The numbers `E₁(β')` depend on the constants
and on `β'` only, not on `γ`, the torus, the tube, the history, the order or the term.

*The proof of the Core.*  The background of a term is regular in the layers with small constants
(`prop:history-regular`(ii)), so in a cube of the scale of a layer `i > j` it is, in a gauge, the
exponential of a small field with a Hölder bound of its gradient (`thm:minimiser`(iv)).  In the
unit `a_j` this field is small like `L^{−(i−j)}`, and the terms of the small domains, which are
holomorphic on the spaces `𝔘^c_j`, have at it the second-order expansion of `lem:cell-smooth`,
whose quadratic part is cancelled by the counterterm `β_j A` (`lem:cell-energy`; `β_j` is a
coefficient of the family with the reference length `ℓ_r`).  The remainder is
`O(L^{−(4+β')(i−j)})` for each of the `L^{4(i−j)}` points of `T^{(j)}` in a cell of the layer `i`.
The large domains are exponentially small in `L^{i−j}`.

*What it uses of the hypotheses.*  Of the property that the densities are densities: that the first
family is one of regular terms, its coefficients, and that the backgrounds are minimal; the
regularity of the data comes from the run (`WLConstruction.hasPlaquetteHistories`).  The step
`lem:cell-energy` needs also the covariance of the sum of the family under the isometries of
`T^{(j)}` (`def:regular-terms`(iv)), which `IsRegular` does not contain.  At the minimal
configurations of the torus it is `ParameterConstants.TubeSetting.IsHistoryDensities.isCovariantFamily`,
from the invariance of the step functional (`exists_stepFunctional_fieldEquiv_history`). -/
theorem exists_eventually_hasRegularValues (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (L : ℕ) [NeZero L] :
    haveI := hsimple.neZero
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      ∀ P₀ : DerivedConstants G.lieInput_of_compactSpace L, P₀.Good →
        ∀ βd Br : ℝ, βd ≤ P₀.βb → ∃ E₁ : ℝ → ℝ, (∀ β', 0 ≤ E₁ β') ∧
          P.ForallWLConstructionsBelow T C eMc O Hc
            (fun w ↦ ∀ S, (w.runFamily.runData S).c.IsConstructionConstants K S.ref)
            (·.HasRegularValues K P₀ βd Br eMc E₁) := by
  have := hsimple.neZero
  refine (exists_eventually_hasLocalRegularValues G hsimple L).mono ?_
  intro P T C eMc O Hc K hc h P₀ hP₀ βd Br hd
  obtain ⟨B, hB, hlocal⟩ := h P₀ hP₀ βd Br hd
  have hκ : kappaC < K.κ := lt_of_lt_of_le (lt_add_of_pos_right _ (by norm_num : (0 : ℝ) < 2))
    hc.two_pow_nine_mul_add_two_le_κ
  have ht := regularTailBound_nonneg L K.terms.E₀_pos.le hκ
  refine ⟨fun β' ↦ regularTailBound L K.terms.E₀ K.κ + B β' + B β',
    fun β' ↦ add_nonneg (add_nonneg ht (hB β')) (hB β'), hlocal.mono ?_⟩
  intro w hw hw' S hS Pp derivedOver relicFamilies hp β₁ βc x hx D hD n hn i β' hβ y hy hχ
  obtain ⟨hr, hl⟩ := hw' S hS Pp derivedOver relicFamilies hp β₁ βc x hx D hD n hn i β' hβ
    y hy hχ
  have hs := (S.isSpaced_label_historyDensity (w.runFamily.runData S) (β₁ + βc) x n hn i).separated
  have hβ' := hβ.2.trans (hp.βd_eq ▸ Pp.βd_lt_one.le)
  refine DensityCouplings.hasRegularValues_of_cellSum hs hβ' (add_nonneg ht (hB β')) (hB β') hr ?_
  intro j hj hj₁ l hjl hln b hb
  have hjn := hjl.trans hln
  have hreg := (hD.isDensity n hn).regular j hj hj₁ hjn
  rw [(hw S).E₀_eq, (hw S).κ_eq] at hreg
  have he := Label.cellLayer_eq_of_mem_inner hln hb
  have hcell := (hl j hj hj₁ hjn b
    (CubeGrid.inner_mono (layerOf_subset _ _ _ _) hb)).norm_localCellSum_le
  rw [he] at hcell
  refine hreg.norm_cellSum_sub_le hκ K.terms.E₀_pos.le ?_ hβ' he hcell
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj₁)
  intro X hX hΛ V hV
  exact (((hD.isDensity n hn).term i).backgroundIn y hy hχ |>.regular
    ⟨j, hjn⟩ X hX hΛ V hV).1

end WilsonLoop

end CoreLean
