module

public import CoreLean.WilsonLoop.Core.AdmissibleStepNumbers
public import CoreLean.WilsonLoop.Core.ComponentFactorStages
public import CoreLean.WilsonLoop.Core.DeviationTestSetting
public import CoreLean.WilsonLoop.Core.OperationTestsSmall
public import CoreLean.WilsonLoop.Core.PreparatoryTests
public import CoreLean.WilsonLoop.Core.TreatedLabelLocality

/-!
# The action of the old region is bounded below by the factor of its component

The first display of `lem:old-region-factor` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`): for a small and old component `X` of the order `h`,
`Z = Z_h ∩ X`, and every field `F` of the label with `χ_{h,1/2}(F) ≠ 0`,

`A(g''(·)⁻² χ_{W_h}, U_{h,1/2}(F)) ≥ a_Z(F) - ω'`,

with the number `a_Z` of `def:component-factor` at the order `h` and the number
`ω' = C_o N g_n⁻² (L M R_{h+1})⁴ a_⋆ ω_o` of `lem:old-region-configuration`.

At such an `F` the configuration `c^{(0)}_X` of `def:label-data`, formed with `F`, with the trivial
field `V = 1` of the order `n` and with the other fields zero, is defined.  It belongs to the set
`𝒦_Z` at `F` (`lem:component-factor-monotone`(iii)), so that its action in `Z` is at least `a_Z(F)`,
and its action in `W_h ⊇ Z` differs from that of `U_{h,1/2}(F)` by at most `ω'`
(`lem:old-region-configuration`).

## Main definitions

* `Label.oldRegionFieldBound`, `Label.oldRegionActionBound`: the numbers `ω_o` and `ω'`.
* `Label.HasOldRegionFactorBound`: the first display of `lem:old-region-factor` with an error `η`.

## Main statements

* `Label.IsSmallOld.isRealFields_one`: a field `F` with `χ_{h,1/2}(F) ≠ 0`, the trivial field and
  zero satisfy the hypotheses of `lem:label-data-real`.
* `Label.IsSmallOld.componentFactorExponent_le_ofReal`: the comparison for one configuration.
* `HasSupportMovedMinimiser.exists_componentFactorExponent_le_boxHalfMinimiser`: the first display
  of `lem:old-region-factor`, with an explicit condition on the numbers of the operation.
* `HasSupportMovedMinimiser.exists_componentFactorExponent_le_of_isAdmissible`: **the first display
  of `lem:old-region-factor`**, for admissible systems with small couplings.

## Implementation notes

* **The number `ε`.**  The Core takes `ε = 0` in `lem:label-data-real`; the Lean form asks `ε > 0`.
  The plaquettes of `V = 1` vanish, so every `ε > 0` serves.  We take one so small, depending on
  `M`, `R_n` and `a_⋆`, that its terms are at most `a_⋆`.  The threshold `δ'_n`, which the bound of
  the averages contains as well, is at most `a_⋆` by the condition on the numbers.  So `ω_o` is a
  multiple of `a_⋆ e^{-½ δ₂ L M R_{h+1}}`, as in the Core, and `C_o` and the factor of `ω_o` are
  chosen with the block size `M_c`, `M`, `a_⋆`, the label and `F` still free.
* **The condition on the numbers** is `labelDataSize C P n δ 0 ≤ cX`: `δ'_n + ∑_{h ≤ j < n} δ'_j`
  and `a_⋆ e^{-δ L M R_{h+1}}` are small.  It holds for small couplings
  (`AdmissibleConstants.exists_labelDataSize_le`): the Core's "for `γ` small".
* **The label of the order `h`** is any label `ℓ₀` of this order from which `ℓ` arises in `X`, and
  `Z` any union of cubes in `Z_h ∩ X`, as in `Core/ComponentFactorStages.lean`.  Its cut-off
  functions `φ⁰` agree with those of `ℓ` at the orders up to `h` on `Z`.
* The inequality is stated in `[0, ∞]`, where `a_Z` lives.

## References

* Core, `lem:old-region-factor`, `def:component-factor`, `lem:component-factor-monotone`(iii),
  `lem:old-region-configuration`, `lem:label-data-real`, `eq:coupling-function`, `eq:new-omega`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ}

namespace Label

/-! ### The numbers `ω_o` and `ω'` -/

/-- **The number `ω_o`** (Core, `eq:old-region-field`): `Cω a_⋆ e^{-δ L M R_{h+1}}`, for the old
order `h`, a number `Cω` and the rate `δ` (the Core's `½ δ₂`, its `e^{δ₂}` being a part of `Cω`). -/
def oldRegionFieldBound (C : CubeSystem) (P : ROperationParams) (n : ℕ) (Cω δ : ℝ) : ℝ :=
  Cω * P.aStar * Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1))))

/-- **The number `ω' = C_o N g_n⁻² (L M R_{h+1})⁴ a_⋆ ω_o`** (Core,
`lem:old-region-configuration`), for the old order `h`, the depth `N` and the coupling `g = g_n`. -/
def oldRegionActionBound (C : CubeSystem) (P : ROperationParams) (n : ℕ) (Co Cω δ g : ℝ) : ℝ :=
  Co * P.depth * (g ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4 * P.aStar *
    oldRegionFieldBound C P n Cω δ

variable {C : CubeSystem} {G : GaugeGroup N} {n : ℕ} {ℓ : Label C n}

section Statement

variable [NeZero N] [CompactSpace G.carrier] (ℓ) (P : ROperationParams)
  (X : Finset (C.pi n ℓ.ord_le).Idx)

/-- **The first display of `lem:old-region-factor` with the error `η`** (Core), at a component `X`,
for the couplings `g`: at every field `F` with `χ_{h,1/2}(F) ≠ 0`

`a_Z(F) ≤ A(g''(·)⁻² χ_{W_h}, U_{h,1/2}(F)) + η`,

where `U_{h,1/2}(F)` is continued off its support `W_h^{∼3} ∩ W⁺` by the datum `F₀` of the layer
zero, and `a_Z` is formed at the order `h` with the constant `2 a_⋆`, for every label `ℓ₀` of the
order `h` from which `ℓ` arises in `X`, every union `Z ⊆ Z_h ∩ X` of cubes and cut-off functions
`φ`, `φ₀` of the two labels which agree on `Z` at the orders up to `h`. -/
def HasOldRegionFactorBound (c : DensityConstants C G) (heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k)
    (g : ℕ → ℝ) (η : ℝ) : Prop :=
  ∀ F : Data G C.toScales, ℓ.boxHalfFactorAt P X (c.stageNumbers g) F ≠ 0 →
  ∀ ℓ₀ : Label C (P.oldOrder n), ℓ.ExtendsIn ℓ₀ ((C.pi n ℓ.ord_le).unionSites X) →
  ∀ Z : Finset (C.pi (P.oldOrder n) ℓ₀.ord_le).Idx,
    (C.pi _ ℓ₀.ord_le).unionSites Z ⊆ ℓ₀.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X →
  ∀ φ φ₀ : ℕ → Site C.size → ℝ, ℓ.AreCutoffs φ →
    (∀ i, 1 ≤ i → i ≤ P.oldOrder n → ∀ x ∈ (C.pi _ ℓ₀.ord_le).unionSites Z, φ₀ i x = φ i x) →
  ℓ₀.componentFactorExponent Z c heM₁ (2 * P.aStar) (invCouplingSq g φ₀ (P.oldOrder n)) F ≤
    ENNReal.ofReal ((weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator
      (invCouplingSq g φ n))
        ((ℓ.boxHalfMinimiser P X (c.stageNumbers g) F).extend F.background).toConfig).re + η)

end Statement

namespace IsSmallOld

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X)

/-! ### The fields `V = 1`, `F`, `B' = 0`, `B = 0` -/

section RealFields

variable [CompactSpace G.carrier] {𝔫 : StageNumbers C G} (hL : 28 ≤ C.L)

/-- **The hypotheses of `lem:label-data-real` hold where `χ_{h,1/2}(F) ≠ 0`** (Core, the proof of
`lem:old-region-factor`): the trivial field `V = 1` of the order `n`, the field `F` of the label and
the fields `B' = 0`, `B = 0` satisfy them, for every bound `ε ≥ 0` of the plaquettes.  Where the
test does not vanish the data `D_h` formed with `F` are regular with the constant `a_⋆`. -/
theorem isRealFields_one {ε : ℝ} (hε : 0 ≤ ε) (hεh : 𝔫.ε (P.oldOrder n) ≠ ⊤) {F : Data G C.toScales}
    (hF : ℓ.boxHalfFactorAt P X 𝔫 F ≠ 0) :
    hX.IsRealFields hL 𝔫 ε 1 F 0 fun _ _ _ ↦ 0 :=
  hX.isRealFields_one_of_isRegularData hL 𝔫 hε <| by
    refine hX.isRegularData_boxHalfData_of_boxHalfFactor_ne_zero hL hεh (R := 1) (W₀ := F)
      (fun _ _ _ _ ↦ rfl) ?_
    rwa [boxHalfFactor_eq_boxHalfFactorAt, hX.boxGaugedData_eq_self hL fun _ _ _ _ ↦ rfl]

end RealFields

/-! ### The comparison for one configuration -/

variable [NeZero N] [CompactSpace G.carrier] {ℓ₀ : Label C (P.oldOrder n)}
  (hA : ℓ.ExtendsIn ℓ₀ ((C.pi n ℓ.ord_le).unionSites X))
  {Z : Finset (C.pi (P.oldOrder n) ℓ₀.ord_le).Idx}
  (hZ : (C.pi _ ℓ₀.ord_le).unionSites Z ⊆ ℓ₀.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X)
  {c : DensityConstants C G} {heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k} {a : ℝ}
  {φ φ₀ : ℕ → Site C.size → ℝ}
include hX hA hZ

/-- **A field of `𝒦_Z` near a field `V` bounds the action of `V` below** (Core, the last display of
the proof of `lem:old-region-factor`): if `U₁ ∈ 𝒦_Z`, `U = U₁` on the bonds of `Z`, and the actions
`A(g''(·)⁻² χ_{W_h}, ·)` of `U` and `V` differ by at most `η`, then
`a_Z ≤ A(g''(·)⁻² χ_{W_h}, V) + η`: the coupling function of the label on `Z ⊆ Z_h` is that of the
order `h`, `Z ⊆ W_h`, and the actions of the plaquettes are nonnegative.  The cut-off functions `φ₀`
of the label `ℓ₀` agree on `Z` with those of `ℓ` at the orders up to `h`. -/
theorem componentFactorExponent_le_ofReal {F : Data G C.toScales} {U U₁ V : GField G C.size}
    (hU₁ : U₁ ∈ ℓ₀.componentConfigs Z c heM₁ a F)
    (hUU₁ : EqOnBondsIn ((C.pi _ ℓ₀.ord_le).unionSites Z) U.toConfig U₁.toConfig)
    (hℓ : ℓ.Separated) (hφ : ℓ.AreCutoffs φ)
    (hφ₀ : ∀ i, 1 ≤ i → i ≤ P.oldOrder n → ∀ x ∈ (C.pi _ ℓ₀.ord_le).unionSites Z, φ₀ i x = φ i x)
    {g : ℕ → ℝ} {η : ℝ}
    (hη : ‖weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator
          (invCouplingSq g φ n)) U.toConfig -
        weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator
          (invCouplingSq g φ n)) V.toConfig‖ ≤ η) :
    ℓ₀.componentFactorExponent Z c heM₁ a (invCouplingSq g φ₀ (P.oldOrder n)) F ≤
      ENNReal.ofReal ((weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator
        (invCouplingSq g φ n)) V.toConfig).re + η) := by
  have hw (x) (hx : x ∈ (C.pi _ ℓ₀.ord_le).unionSites Z) :
      invCouplingSq g φ₀ (P.oldOrder n) x = invCouplingSq g φ n x := by
    obtain ⟨hxZ, hxX⟩ := mem_inter.1 (hZ hx)
    have hxΩ : x ∉ ℓ.Ω (P.oldOrder n + 1) := fun h ↦ mem_compl.1 hxZ <| by
      have := Finset.ext_iff.1 (hA.sets _ le_rfl).2.1 x
      simp only [mem_inter, hxX, and_true] at this
      exact this.1 (ℓ.Ω_succ_subset_Λ _ h)
    rw [hφ.invCouplingSq_eq_of_notMem_Ω g (P.oldOrder_le n) hxΩ, invCouplingSq_eq, invCouplingSq_eq]
    congr 1
    refine sum_congr rfl fun i hi ↦ ?_
    rw [hφ₀ (i + 1) (Nat.succ_pos i) (mem_range.1 hi) x hx]
  refine (componentFactorExponent_le_of_eqOn hw hU₁).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← regionAction_plaquettesIn_congr hUU₁]
  refine (regionAction_plaquettesIn_le_weightedAction (hX.unionSites_subset_oldNbhd hA hZ)
    (hℓ.invCouplingSq_nonneg hφ g) U.isGaugeField_toConfig).trans ?_
  have := (Complex.re_le_norm _).trans hη
  rw [Complex.sub_re] at this
  linarith

end IsSmallOld

end Label

/-! ### The first display of `lem:old-region-factor` -/

section Main

/-- Finitely many bounds `K ε ≤ κ` hold for one `ε > 0`. -/
private theorem exists_pos_mul_le {K κ : ℝ} (hK : 0 ≤ K) (hκ : 0 < κ) : ∃ ε > 0, K * ε ≤ κ := by
  refine ⟨κ / (K + 1), by positivity, ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}
  {Kd : BackgroundFieldNumbers} {Q' : ComparisonConstants}

/-- **The action of the old region is bounded below by the factor of its component** (Core,
`lem:old-region-factor`, the first display), under an explicit condition on the numbers: where
`χ_{h,1/2}(F) ≠ 0`, `A(g''(·)⁻² χ_{W_h}, U_{h,1/2}(F)) ≥ a_Z(F) - ω'` with
`ω' = C_o N g_n⁻² (L M R_{h+1})⁴ a_⋆ ω_o` and `ω_o = Cω a_⋆ e^{-½ δ₂ L M R_{h+1}}`.

`C_o` and `Cω` are chosen first; then `a_⋆` is small, and `cX` depends on `a_⋆`.  The numbers of the
operation are asked to satisfy `labelDataSize ≤ cX`: the thresholds `δ'_j` and
`a_⋆ e^{-δ L M R_{h+1}}` are small, which holds for small couplings
(`exists_componentFactorExponent_le_of_isAdmissible`).  The densities have the numbers `K` of
`thm:minimiser` (with the log radius), the block size `M_c = L^{eMc} ≤ M₂`, the mean transports and
a finite threshold `ε_h`. -/
theorem HasSupportMovedMinimiser.exists_componentFactorExponent_le_boxHalfMinimiser
    (hL28 : 28 ≤ L) (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hQ' : Q'.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ (Co Cω : ℝ) (eMc₀ : ℕ), 0 ≤ Co ∧ 0 ≤ Cω ∧
      ∀ ⦃eMc : ℕ⦄ ⦃c₉ B₈ c₁₀ C₁₄ : ℝ⦄ ⦃Kd' : BackgroundFieldNumbers⦄
      ⦃Q : LocalisedBackgroundConstants⦄, eMc₀ ≤ eMc → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ →
      K.TwoMinimisersComparison hr hG eMc Kd' Q →
    ∃ a₀ δ : ℝ, 0 < a₀ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → ∃ cX : ℝ, 0 < cX ∧
      ∀ (C : CubeSystem) (hCL : C.L = L) (c : DensityConstants C G),
        (⟨c.r, c.minimiser⟩ : Σ r, MinimiserConstants G r C.L) = ⟨r, hCL ▸ K⟩ → c.eMc = eMc →
        c.eMc ≤ C.eM₂ → c.historyTests.UsesMeanTransports →
      ∀ (s : StepNumbers) (D : ThresholdData), s.IsAdmissible D C →
      ∀ (heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k) (n : ℕ) (ℓ : Label C n) (P : ROperationParams)
        (X : Finset (C.pi n ℓ.ord_le).Idx), ℓ.Separated → ℓ.IsSmallOld P.toOperationParams X →
        P.aStar = a → (c.stageNumbers s.g).ε (P.oldOrder n) ≠ ⊤ →
        Label.labelDataSize C P n δ 0 ≤ cX →
      ℓ.HasOldRegionFactorBound P X c heM₁ s.g
        (Label.oldRegionActionBound C P n Co Cω (Q'.δ₂ / 2) (s.g n)) := by
  obtain ⟨Cs, C₁, eMc₀, hCs, hC₁, H₁⟩ := hS.exists_oldRegionAction_realLabelConfig hL28 hK hQ'
  have hB₃ := K.B₃_pos
  have hCs₀ : 0 < Cs := zero_lt_one.trans_le hCs
  set Cω : ℝ := 2 * C₁ * (2 * Cs * K.B₃ + 2) with hCω
  have hCω₀ : 0 ≤ Cω := by positivity
  refine ⟨360 * Label.treatedCouplingConst L * (Real.sqrt N * ((L : ℝ) ^ 2 * K.B₃) + 20 * Cω), Cω,
    eMc₀, by unfold Label.treatedCouplingConst; positivity, hCω₀,
    fun eMc c₉ B₈ c₁₀ C₁₄ Kd' Q heMc₀ hMc hc hb hQ ↦ ?_⟩
  obtain ⟨a₁, δ₁, C₀, ha₁, hδ₁, hC₀, H₁⟩ := H₁ heMc₀ hMc hc hb hQ
  obtain ⟨a₂, δ₂, ha₂, hδ₂, H₂⟩ := hS.exists_realLabelConfig_mem_componentConfigs hK hMc hc hb hQ
  refine ⟨min a₁ a₂, min δ₁ δ₂, by positivity, by positivity, fun a ha haa ↦ ?_⟩
  obtain ⟨c₁, cX₁, hc₁, -, hcX₁, H₁⟩ := H₁ a ha (haa.trans (min_le_left _ _))
  obtain ⟨c₂, cX₂, hc₂, -, hcX₂, H₂⟩ := H₂ a ha (haa.trans (min_le_right _ _))
  refine ⟨min (min cX₁ cX₂) a / 2, by positivity, ?_⟩
  intro C hCL c hcK heMc hM₂ h𝔱 s D hs heM₁ n ℓ P X hℓ hX hPa hεh hsize
  subst hCL heMc hPa
  intro F hF ℓ₀ hA Z hZ φ φ₀ hφ hφ₀
  obtain ⟨-, hSK⟩ := c.minimiserSetting_of_sigma_eq hK hcK hM₂ s.g
  -- the choice of the bound `ε` of the plaquettes of `V = 1`
  obtain ⟨ε, hε, hεle⟩ := exists_pos_mul_le
    (K := (C.M : ℝ) ^ 16 + (C.M : ℝ) ^ 5 * C.R n + (C.M : ℝ) ^ 7 + C₀ * (C.M : ℝ) ^ 7)
    (κ := min (min (5 * c₁) (5 * c₂)) (min (min (min cX₁ cX₂) P.aStar / 2) P.aStar))
    (by positivity) (by have := P.aStar_pos; positivity)
  have h16 : 0 ≤ (C.M : ℝ) ^ 16 * ε := by positivity
  have h5 : 0 ≤ (C.M : ℝ) ^ 5 * C.R n * ε := by positivity
  have h7 : 0 ≤ (C.M : ℝ) ^ 7 * ε := by positivity
  have h7' : 0 ≤ C₀ * ((C.M : ℝ) ^ 7 * ε) := by positivity
  rw [show ((C.M : ℝ) ^ 16 + (C.M : ℝ) ^ 5 * C.R n + (C.M : ℝ) ^ 7 + C₀ * (C.M : ℝ) ^ 7) * ε =
    (C.M : ℝ) ^ 16 * ε + (C.M : ℝ) ^ 5 * C.R n * ε + (C.M : ℝ) ^ 7 * ε +
      C₀ * ((C.M : ℝ) ^ 7 * ε) by ring] at hεle
  simp only [le_min_iff] at hεle
  obtain ⟨⟨hε₁, hε₂⟩, hεX, hεa⟩ := hεle
  have hsize' : Label.labelDataSize C P n (min δ₁ δ₂) ε ≤ min (min cX₁ cX₂) P.aStar := by
    have : Label.labelDataSize C P n (min δ₁ δ₂) ε =
        (C.M : ℝ) ^ 7 * ε + Label.labelDataSize C P n (min δ₁ δ₂) 0 := by
      unfold Label.labelDataSize
      ring
    linarith
  simp only [le_min_iff] at hsize'
  obtain ⟨⟨hsX₁, hsX₂⟩, hsa⟩ := hsize'
  -- the configuration `c^{(0)}_X` formed with `V = 1`, `F`, `B' = 0` and `B = 0`
  have hreal := hX.isRealFields_one hL28 hε.le hεh hF
  obtain ⟨W, hW, Hact⟩ := H₁ C hL28 _ hSK h𝔱 n ℓ P X hX rfl ε hε (by linarith) (by linarith)
    ((Label.labelDataSize_antitone (min_le_left _ _)).trans hsX₁) 1 1 F 0 _ hreal
  obtain ⟨W', hW', Hmem⟩ := H₂ C hL28 rfl c hcK rfl hM₂ h𝔱 s.g heM₁ n ℓ P X hX rfl ε hε
    (by linarith) (by linarith) ((Label.labelDataSize_antitone (min_le_right _ _)).trans hsX₂)
    1 1 F 0 _ hreal
  obtain rfl : W' = W := Data.toComplex_injective (hW'.trans hW.symm)
  have h0 : P.oldOrder n + 0 ≤ n := P.oldOrder_le n
  refine hX.componentFactorExponent_le_ofReal hA hZ (Hmem ℓ₀ hA Z hZ 0 h0) ?_
    hℓ hφ hφ₀ (((Hact 0 h0).2.coupling hℓ hφ hs).trans ?_)
  · -- on the bonds of `Z` the two continuations of `c^{(0)}_X` agree: on `X ∩ W⁺` both are the
    -- configuration, and off it both are the datum `F₀`, which the stages do not change there
    rintro ⟨μ, x⟩ hb
    by_cases hbX : (μ, x) ∈ bondsIn (ℓ.componentSupport X)
    · exact congrArg _ (SupportField.extend_congr _ _ _ hbX)
    obtain ⟨hx, hx'⟩ := mem_bondsIn.1 hb
    have hW₀ := hX.unionSites_subset_oldNbhd hA hZ
    have hcol {y z : Site C.size}
        (hy : y ∈ (hX.stageLocalSeq hL28 (c.stageNumbers s.g) 0).Ω 1)
        (hz : Blocks.dinf z y ≤ 1) : z ∈ ℓ.supportPlus :=
      hX.hasCollar_stageSeq_supportPlus hL28 0 z y (DomainSeq.localisedSeq_Ω_subset 1 hy)
        (hz.trans (by have := C.L_pos; omega))
    have hXW (hy : x ∈ (hX.stageLocalSeq hL28 (c.stageNumbers s.g) 0).Ω 1 ∨
        x + unit _ μ ∈ (hX.stageLocalSeq hL28 (c.stageNumbers s.g) 0).Ω 1) : False := by
      refine hbX (mem_bondsIn.2 ⟨Label.mem_componentSupport.2 ⟨(mem_inter.1 (hZ hx)).2, ?_⟩,
        Label.mem_componentSupport.2 ⟨(mem_inter.1 (hZ hx')).2, ?_⟩⟩)
      · rcases hy with hy | hy
        · exact hcol hy (by rw [Blocks.dinf_self]; exact zero_le_one)
        · exact hcol hy (dinf_self_add_unit x μ)
      · rcases hy with hy | hy
        · exact hcol hy (dinf_add_unit x μ)
        · exact hcol hy (by rw [Blocks.dinf_self]; exact zero_le_one)
    have h3 : ℓ.oldNbhd X (P.oldOrder n) 0 ⊆ ℓ.oldNbhd X (P.oldOrder n) 3 :=
      Label.oldNbhd_mono (by norm_num)
    have h1 : ℓ.oldNbhd X (P.oldOrder n) 0 ⊆ ℓ.oldNbhd X (P.oldOrder n) 1 :=
      Label.oldNbhd_mono (by norm_num)
    have hbY : (μ, x.cast C.cellNum_zero.symm) ∈
        C.bondsWithin 0 (Nat.zero_le _) (ℓ.oldNbhd X (P.oldOrder n) 3) := by
      exact Scales.mem_bondsWithin.2
        ⟨(congrArg (· ∈ _) (C.centre_cells_zero_cast x)).mpr (h3 (hW₀ hx)),
          (congrArg (· ∈ _) (C.centre_cells_zero_cast_add_unit x μ)).mpr (h3 (hW₀ hx'))⟩
    rw [GField.toConfig_apply, GField.toConfig_apply, SupportField.extend_of_notMem _ _ hbX,
      SupportField.extend_of_notMem _ _ hbX, Data.background_apply, Data.background_apply]
    exact congrArg _ (Label.IsSmallOld.realLabelData_apply_of_mem_bondsMeeting hW _ (m := 0)
      (DomainSeq.mem_layerBonds_zero_cast_iff.2 ⟨fun h ↦ hXW (.inl h), fun h ↦ hXW (.inr h)⟩) hbY
      (Scales.mem_bondsMeeting_zero_cast_iff.2 (.inl (h1 (hW₀ hx))))).symm
  -- the bound of the change of the action
  have ha := P.aStar_pos
  have hsn := (Label.le_of_labelDataSize_le hε.le hsa).2.1
  set E := Real.exp (-(Q'.δ₂ / 2 * (C.L * C.M * C.R (P.oldOrder n + 1)))) with hE
  have hE₀ : 0 < E := Real.exp_pos _
  have hE₁ : E ≤ 1 := by
    have := Q'.δ₂_pos
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hdev : Label.oldRegionDeviation C P n K.B₃ Cs C₀ ε ≤ 2 * (2 * Cs * K.B₃ + 2) * P.aStar := by
    rw [Label.oldRegionDeviation]
    linarith
  have hω : C₁ * Label.oldRegionDeviation C P n K.B₃ Cs C₀ ε * E ≤ Cω * P.aStar * E := by
    refine mul_le_mul_of_nonneg_right ?_ hE₀.le
    calc _ ≤ C₁ * (2 * (2 * Cs * K.B₃ + 2) * P.aStar) := by gcongr
      _ = _ := by rw [hCω]; ring
  have hωa : Cω * P.aStar * E ≤ Cω * P.aStar := mul_le_of_le_one_right (by positivity) hE₁
  have hdev₀ : 0 ≤ Label.oldRegionDeviation C P n K.B₃ Cs C₀ ε := by
    have := (P.δ'_pos n).le
    rw [Label.oldRegionDeviation]
    positivity
  have hω₀ : 0 ≤ C₁ * Label.oldRegionDeviation C P n K.B₃ Cs C₀ ε * E := by positivity
  have hT : 0 ≤ Label.treatedCouplingConst C.L := by unfold Label.treatedCouplingConst; positivity
  generalize C₁ * Label.oldRegionDeviation C P n K.B₃ Cs C₀ ε * E = ω at hω hω₀ ⊢
  have hω' := hω.trans hωa
  calc _ ≤ 360 * (Label.treatedCouplingConst C.L * P.depth * (s.g n ^ 2)⁻¹ *
          (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4) * (Cω * P.aStar * E) *
        (Real.sqrt N * ((C.L : ℝ) ^ 2 * (K.B₃ * P.aStar)) + 20 * (Cω * P.aStar)) := by
        gcongr
    _ = _ := by
        rw [Label.oldRegionActionBound, Label.oldRegionFieldBound, ← hE]
        ring

/-- **The action of the old region is bounded below by the factor of its component** (Core,
`lem:old-region-factor`, the first display), for the systems of parameters of `def:admissible` with
small couplings: `C_o` and `Cω` depend on `L` and `G` (through the numbers `K` and `Q'`) only,
`a_⋆` is small, and `γ₀` depends on the constants `a` of `def:admissible`, on `M` and on `a_⋆`.  The
operation has the depth and the thresholds of the system. -/
theorem HasSupportMovedMinimiser.exists_componentFactorExponent_le_of_isAdmissible
    (hL28 : 28 ≤ L) (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hQ' : Q'.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ (Co Cω : ℝ) (eMc₀ : ℕ), 0 ≤ Co ∧ 0 ≤ Cω ∧
      ∀ ⦃eMc : ℕ⦄ ⦃c₉ B₈ c₁₀ C₁₄ : ℝ⦄ ⦃Kd' : BackgroundFieldNumbers⦄
      ⦃Q : LocalisedBackgroundConstants⦄, eMc₀ ≤ eMc → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ →
      K.TwoMinimisersComparison hr hG eMc Kd' Q →
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ →
      ∀ (a : AdmissibleConstants) (M : ℕ), ∃ γ₀ > (0 : ℝ),
      ∀ (S : ParameterSystem) (ĝ : ℕ → ℝ), S.IsAdmissible a ĝ → S.M = M → ĝ S.k ≤ γ₀ →
      ∀ (hSL : S.L = L) (c : DensityConstants S.toCubeSystem G),
        (⟨c.r, c.minimiser⟩ : Σ r, MinimiserConstants G r S.L) = ⟨r, hSL ▸ K⟩ → c.eMc = eMc →
        c.eMc ≤ S.eM₂ → c.historyTests.UsesMeanTransports →
      ∀ (heM₁ : c.minimiser.eM₁ ≤ S.mT + S.k) (n : ℕ) (ℓ : Label S.toCubeSystem n)
        (P : ROperationParams) (X : Finset (S.pi n ℓ.ord_le).Idx),
        (c.stageNumbers S.coupling).HasSystemNumbers n → ℓ.Separated →
        ℓ.IsSmallOld P.toOperationParams X → P.aStar = aStar → P.depth = S.depth a ĝ n →
        (∀ i ≤ n, P.δ' i = a.opThreshold ĝ i) →
      ℓ.HasOldRegionFactorBound P X c heM₁ S.coupling
        (Label.oldRegionActionBound S.toCubeSystem P n Co Cω (Q'.δ₂ / 2) (S.coupling n)) := by
  obtain ⟨Co, Cω, eMc₀, hCo, hCω, H⟩ :=
    hS.exists_componentFactorExponent_le_boxHalfMinimiser hL28 hK hQ'
  refine ⟨Co, Cω, eMc₀, hCo, hCω, fun eMc c₉ B₈ c₁₀ C₁₄ Kd' Q heMc₀ hMc hc hb hQ ↦ ?_⟩
  obtain ⟨a₀, δ, ha₀, hδ, H⟩ := H heMc₀ hMc hc hb hQ
  refine ⟨a₀, ha₀, fun aStar ha haa a M ↦ ?_⟩
  obtain ⟨cX, hcX, H⟩ := H aStar ha haa
  obtain ⟨γ₀, hγ₀, hγ⟩ := a.exists_labelDataSize_le (by omega : 1 < L) M hδ hcX aStar 0
  refine ⟨γ₀, hγ₀, fun S ĝ hSa hSM hg hSL c hcK heMc hM₂ h𝔱 heM₁ n ℓ P X h𝔫 hℓ hX hPa hd hδ' ↦ ?_⟩
  refine H S.toCubeSystem hSL c hcK heMc hM₂ h𝔱 (S.stepNumbers ĝ) a.thresholdData hSa.stepNumbers
    heM₁ n ℓ P X hℓ hX hPa ?_ ?_
  · exact (h𝔫.ε_eq _ (P.oldOrder_le n)).trans_ne ENNReal.ofReal_ne_top
  · simpa using (hγ hSa hSL hSM hg P hPa n ℓ.ord_le hX.oldOrder_lt hd hδ').2

end Main

end CoreLean.WilsonLoop
