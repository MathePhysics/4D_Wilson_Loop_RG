module

public import CoreLean.WilsonLoop.Core.ChainSecondExists
public import CoreLean.WilsonLoop.Core.SecondPairEntry
public import CoreLean.WilsonLoop.Core.SecondPairSurface

/-!
# The pair of the second configuration in its frame

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:second-pair-frame`, (i)–(iii) with one
constant `C₄₀`, at the pairs of `prop:second-configuration`
(`MinimiserConstants.exists_isSecondConfig`).

## Main definitions

* `Label.AreSmallOld.IsSecondPairFrame`: the conclusions of the lemma.

## Main statements

* `Label.AreSmallOld.exists_isSecondPairFrame`: the lemma.

## The numbers

* `C₄₀` depends on `L`, `G`, the numbers `C_fl`, `C_fl(β)` of `lem:collar-flow` and the number `C₂₈`
  of `prop:second-configuration`, which in the Core depend on `L`, `G` and `β_d` only.  It is chosen
  before the cube system, the label, the components and the domains.
* The Core supposes `t + τ₀ + sup S₂ ≤ ϑ₂`, with the number `ϑ₂` of `lem:link-excess`, and
  `t + τ₀ + C₄₀s₂ ≤ c₂₆`, with `c₂₆ = (512 L²√N)⁻¹` of `lem:two-moves`.  The second condition is
  sufficient, since `C₄₀` is large, so the first one is not a hypothesis here.
* The condition `Mς ≤ ϑ₄` is that of `prop:second-configuration`, whose number `ϑ₄` is so small that
  multiples of `C₂₈ς` are small.
* The Core has `M₁ ≥ 4`, so that `𝔞''` vanishes on the bonds within `3a₀` of `𝒲₂`.  The lemma does
  not need this.

## References

* Core, `lem:second-pair-frame`, `lem:cut-source-size`, `lem:link-excess`, `lem:two-moves`,
  `prop:second-configuration`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-! ### The conclusions -/

section Defs

variable (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (Y₂ : Finset (C.pi n ℓ.ord_le).Idx)

/-- The setting of the second link. -/
local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)

/-- **The conclusions of `lem:second-pair-frame`** (Core), for the reference field `U`, the gauges
`v` and the forms `A` of the boxes, the function `θ = θ_♭`, the base `W₀ = e^{ia₀𝐒₀}U`, the field
`y = 𝔶₂` of the second configuration `W₂ = e^{ia₀𝔶₂}W₀`, the exponent `β`, and a constant `K`
(`C₄₀`).  Here `U'` is `Label.secondFrameField`, `𝔞''` is `Label.secondFrameForm`, the domain is
`Y₂ ∖ 𝒲₂`, and `a(x)` is the unit of the old sequence.

The number `s₂` is a bound of the sum `S₂` of the sources of the second link on the domain, and
`s_h` one at the sites within `10M_c a_h` of `𝒲₂`. -/
structure IsSecondPairFrame (U : GField G C.size) (v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (A : Form1 N C.size) (θ : Site C.size → ℝ) (y : Form1 N C.size) (B : FlowBase N C.toScales)
    (β K t τ₀ ς s₂ sh : ℝ) : Prop where
  /-- `W₂^ṽ = e^{ia₀𝔞''}U'`. -/
  gauge_eq : EqOnBondsIn (𝔖₂).Y
    ((expMul (C.spacing 0 : ℂ) y B.config).gauge (ℓ.secondFrameGauge P 𝒳 Y₂ v))
    (expMul (C.spacing 0 : ℂ) (ℓ.secondFrameForm P 𝒳 Y₂ θ v y B.form A)
      (ℓ.secondFrameField P 𝒳 Y₂ θ v A U.toConfig))
  form_mem : ∀ b ∈ bondsIn (𝔖₂).Y, ℓ.secondFrameForm P 𝒳 Y₂ θ v y B.form A b.1 b.2 ∈ G.lieC
  /-- (i): `U'` is trivial within `9M_c a_h` of `𝒲₂`. -/
  field_eq_one : ∀ b ∈ bondsIn (𝔖₂).Y, b.2 ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
    (9 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n) →
      ℓ.secondFrameField P 𝒳 Y₂ θ v A U.toConfig b.1 b.2 = 1
  /-- (i): `𝔞''` vanishes on the bonds between the sites within `M₁a₀` of `𝒲₂`. -/
  form_eq_zero : ∀ b ∈ bondsIn (𝔖₂).Y,
    b.2 ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) 𝔫.toBoundaryParams.M₁ →
    b.2 + unit _ b.1 ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) 𝔫.toBoundaryParams.M₁ →
      ℓ.secondFrameForm P 𝒳 Y₂ θ v y B.form A b.1 b.2 = 0
  /-- (i), the supposition (b) of `lem:cut-source-size`, with `r = K(s_h + ς a_h/a_n)`: the bounds
  of `𝔞''` at a site within `9M_c a_h` of `𝒲₂`, for the norm also at the sites within `a_h` of
  it. -/
  isUnitBoundAt : ∀ x ∈ (𝔖₂).Y, x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
    (9 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n) →
      IsUnitBoundAt C.toScales (ℓ.secondFrameField P 𝒳 Y₂ θ v A U.toConfig)
        (ℓ.secondFrameForm P 𝒳 Y₂ θ v y B.form A) (P.oldOrder n) (C.L ^ P.oldOrder n) β x
          (K * (sh + ς * (C.spacing (P.oldOrder n) / C.spacing n)))
          (K * (sh + ς * (C.spacing (P.oldOrder n) / C.spacing n)))
  /-- (i), the same bound for the numbers `N(𝔞''; x) + [𝔞'']_β(x)`. -/
  unitNorm_add_unitHolder_le : ∀ x ∈ (𝔖₂).Y, x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
    (9 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n) →
      unitNorm (ℓ.secondFrameField P 𝒳 Y₂ θ v A U.toConfig)
          (ℓ.secondFrameForm P 𝒳 Y₂ θ v y B.form A) ((𝔖₂).D.spacingAt x) x +
        (𝔖₂).unitHolder β (ℓ.secondFrameField P 𝒳 Y₂ θ v A U.toConfig)
          (ℓ.secondFrameForm P 𝒳 Y₂ θ v y B.form A) x ≤
        K * (sh + ς * (C.spacing (P.oldOrder n) / C.spacing n))
  /-- (ii), the plaquettes of `U'` with a corner `z`. -/
  hs_plaq_sub_one_le : ∀ x μ ν, plaqCorners x μ ν ⊆ (𝔖₂).Y → ∀ z ∈ plaqCorners x μ ν,
    hs (((plaq (ℓ.secondFrameField P 𝒳 Y₂ θ v A U.toConfig) μ ν x :
      (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
        K * (t + ς) * (C.spacing 0 / (𝔖₂).D.spacingAt z) ^ 2
  /-- (ii), the current of `U'` at the interior bonds with an end `z`. -/
  norm_current_le : ∀ b ∈ innerBondsIn (𝔖₂).Y, ∀ z, z = b.2 ∨ z = b.2 + unit _ b.1 →
    ‖current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG (ℓ.secondFrameField P 𝒳 Y₂ θ v A U.toConfig)
      b.1 b.2‖ ≤ K * (t + ς) / (𝔖₂).D.spacingAt z ^ 3
  /-- (ii), the bound of `𝔞''` with its first differences. -/
  unitNorm_le : ∀ x ∈ (𝔖₂).Y, unitNorm (ℓ.secondFrameField P 𝒳 Y₂ θ v A U.toConfig)
    (ℓ.secondFrameForm P 𝒳 Y₂ θ v y B.form A) ((𝔖₂).D.spacingAt x) x ≤ K * (τ₀ + ς + s₂)
  /-- (iii): forms `F₀` of the current `𝐉₀` of the base over `U`, with five numbers of at most `γ₀`
  in the units of the new sequence, give the forms `Label.secondFrameEntry` of
  `𝕁'₂ = Ad_ṽ J(W₂)` over `U'`, with five numbers of at most `K(γ₀ + s₂)` in the units of the old
  sequence and in those of the outer part of the cut sequence. -/
  entry : ∀ (F₀ : SecondEntryForms N C.size) (γ₀ : ℝ),
    F₀.IsFormOf G (C.spacing 0 : ℂ) U.toConfig (𝔖₂).Y
      (fun b ↦ current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG B.config b.1.1 b.1.2) →
    F₀.IsOfUnitSizeOn (h𝒳.chainNewSeq hL) U.toConfig (𝔖₂).Y β γ₀ →
    (ℓ.secondFrameEntry P 𝒳 𝔫.cubeTest.hG (𝔖₂).Y Y₂ θ v A U.toConfig B.config y F₀).IsFormOf G
        (C.spacing 0 : ℂ) (ℓ.secondFrameField P 𝒳 Y₂ θ v A U.toConfig) (𝔖₂).Y
          (fun b ↦ Ad (ℓ.secondFrameGauge P 𝒳 Y₂ v b.1.2) (current (C.spacing 0 : ℂ)
            𝔫.cubeTest.hG (expMul (C.spacing 0 : ℂ) y B.config) b.1.1 b.1.2)) ∧
      (ℓ.secondFrameEntry P 𝒳 𝔫.cubeTest.hG (𝔖₂).Y Y₂ θ v A U.toConfig B.config y F₀).IsOfUnitSizeOn
        (h𝒳.chainOldSeq hL) (ℓ.secondFrameField P 𝒳 Y₂ θ v A U.toConfig) (𝔖₂).Y β
          (K * (γ₀ + s₂)) ∧
      (ℓ.secondFrameEntry P 𝒳 𝔫.cubeTest.hG (𝔖₂).Y Y₂ θ v A U.toConfig B.config y F₀).IsOfUnitSizeOn
        outerSeq[h𝒳, hL, 𝔫.toBoundaryParams] (ℓ.secondFrameField P 𝒳 Y₂ θ v A U.toConfig) (𝔖₂).Y β
          (K * (γ₀ + s₂))

end Defs

/-! ### The lemma -/

variable [CompactSpace G.carrier] {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
  {s t τ₀ tΛ ϑ e₃ ς : ℝ} {ν : FlowNumbers} {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Zr₂ : MinimiserCentre G C.toScales}
  {Z : ℓ.ChainCentre G} {B : FlowBase N C.toScales} {𝔄 : Form1 N C.size} {A : ℓ.ChainArguments N}
  {g₀ k₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **The number `ς` of `eq:second-smallness`** (Core) is at least `t + τ₀ + t_Λ`. -/
theorem IsSecondArgument.add_le
    (h : h𝒳.IsSecondArgument hL 𝔫 R s ν Y Y₂ z Zr₂ Z t τ₀ tΛ ϑ e₃ ς B g₀ 𝔄 A k₃)
    (hY : Y.Nonempty) : t + τ₀ + tΛ + (ϑ + e₃) ≤ ς := by
  obtain ⟨m₃, m₂, hm₃, hm₂, -, hle⟩ := h.exists_le
  obtain ⟨x, hx⟩ := CubeGrid.unionSites_nonempty.2 hY
  have := (add_nonneg LocalisedSetting.weightedUnitNorm_nonneg
    LocalisedSetting.unitNormOn_nonneg).trans (hm₃ x hx)
  linarith

/-- The setting of the first link. -/
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y)

/-- The setting of the second link. -/
local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)

/-- The restriction of the reference field to `Y₃^∼`. -/
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)

/-- The restriction of the reference field to `Y₂^∼`. -/
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)

/-- **The pair of the second configuration in its frame, with explicit numbers** (Core,
`lem:second-pair-frame`): the statement of `exists_isSecondPairFrame` for every constant
`K ≥ 22000000 N(L + 1)³(1 + C_fl + |C_fl(β)| + 2C₂₈)`. -/
theorem isSecondPairFrame [ConnectedSpace G.carrier] {Wp : Finset (Site C.size)} {r : ℝ}
    {hr : G.IsLogRadius r} {c₉ B₈ ρ B₆ C₃ ε ϑ₁ ϑcol ϑf ϑ' Cfl Cl cg β K C₂₈ s₂ sh : ℝ}
    {Cβ : ℝ → ℝ} {Zr : MinimiserCentre G C.toScales} {A' A₀ y₃ 𝒜 y₂ : Form1 N C.size}
    {v υ g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {χ₂ θ θ' : Site C.size → ℝ}
    {h₀ h₀' : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    {J : LinkArgument N C.toScales} {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
    (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n) (hdom : ℓ.AreConfigDomains 𝒳 Wp Y₂ Y)
    (hδ : 0 ≤ ν.rate) (hβ₁ : ν.βd ≤ 1) (hβ₀ : 0 < β) (hβ : β ≤ ν.βd) (hCfl : 0 ≤ Cfl)
    (hC₂₈ : 1 ≤ C₂₈) (hK : 22000000 * (N * (C.L + 1 : ℝ) ^ 3 * (1 + Cfl + |Cβ β| + 2 * C₂₈)) ≤ K)
    (htΛ : 0 ≤ tΛ) (hϑ : 0 ≤ ϑ + e₃) (hZ₂ : h𝒳.IsSecondCentre hL 𝔫 R s ν Y₂ z Zr₂ Z t tΛ)
    (hχ : (𝔖₂).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n ((C.pi n ℓ.ord_le).unionSites Y₂) χ₂)
    (hv : ℓ.IsSecondBoxes P 𝒳 Y₂ ((1 + ν.βd) / 2) tΛ Z.base.toConfig h₀ v A₀)
    (hθ : IsHoleCutoff C.toScales 𝔫.toBoundaryParams.eMc (P.oldOrder n)
      (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ)
    (hA : h𝒳.IsFirstArgument hL 𝔫 R s ν Y z Zr Z hr c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₁ B 𝔄 A' A)
    (hA₂ : h𝒳.IsSecondArgument hL 𝔫 R s ν Y Y₂ z Zr₂ Z t τ₀ tΛ ϑ e₃ ς B g₀ 𝔄 A k₃)
    (hς : 200000 * (N * (C₂₈ * ς)) ≤ 1)
    (hJ : J = ℓ.secondPairArgument P 𝒳 𝔫 R s z Y₂ v A₀ θ B g₀ A y₃ k₃)
    (harg : (𝔖₂).IsLinkArgument n ((C.pi n ℓ.ord_le).unionSites Y₂) 𝔫.cubeTest.hG ν U₂ Zr₂ τ₀ ϑ' J)
    (hlink : (𝔖₂).IsChainLink n ((C.pi n ℓ.ord_le).unionSites Y₂) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν
      ϑcol ϑf ϑ' Cl U₂ Zr₂ χ₂ τ₀ ϑ' J 𝒜 E υ)
    (hfl : (𝔖₂).IsCollarFlow 𝔫.cubeTest.hG ν Cfl cg Cβ U₂ Zr₂ t τ₀ ⟨J.toFlowBase, 𝒜, E⟩ y₂ g₂)
    (hF : h𝒳.IsFirstFrame hL 𝔫 ν Y Y₂ Z C₂₈ τ₀ ς B h₀' y₃ k₃)
    (hθ' : IsSiteCutoff C.toScales (P.oldOrder n)
      (9 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n)
      (10 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n)
      (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ')
    (h26 : 512 * (C.L : ℝ) ^ 2 * √N * (t + τ₀ + K * s₂) ≤ 1)
    (hs₂ : ∀ x ∈ (𝔖₂).Y, (𝔖₂).linkSource ν.rate β ((U₂).extend 1).toConfig 𝒜 E x ≤ s₂)
    (hsh : ∀ x ∈ (𝔖₂).Y, x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (10 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n) →
        (𝔖₂).linkSource ν.rate β ((U₂).extend 1).toConfig 𝒜 E x ≤ sh) :
    h𝒳.IsSecondPairFrame hL 𝔫 Y₂ Z.base v A₀ θ' y₂ B β K t τ₀ ς s₂ sh := by
  subst hJ
  have hYc := hdom.second.isConn
  have hY := hdom.second.subset_of_nonempty_inter
  have hYY := hdom.enlargeSites_subset
  have hYne := hdom.first.isConn.nonempty
  have heMc := 𝔫.one_le_eMc
  have hB := hA₂.isFlowBase.isBaseRep
  have hB₃ := hA.isFlowBase.isBaseRep
  have hreg := hZ₂.isReferenceField.mem_regularFields
  have hr₁ := le_refl (10 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n)
  -- the constants; `W` is the constant `C₄₀` without its numerical factor
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hN₀ : (0 : ℝ) < N := by linarith
  have hNs : √(N : ℝ) ≤ N := Real.sqrt_le_self_iff.2 (.inr hN)
  have hL₀ : (0 : ℝ) ≤ C.L := Nat.cast_nonneg _
  have hCβ := le_abs_self (Cβ β)
  have hCβ₀ := abs_nonneg (Cβ β)
  set D := 1 + Cfl + |Cβ β| with hD
  have hD₁ : 1 ≤ D := by linarith
  have hD₀ : 0 < D := by linarith
  set P₃ : ℝ := (C.L + 1 : ℝ) ^ 3 with hP₃
  have hP₁ : 1 ≤ P₃ := one_le_pow₀ (by linarith)
  have hP₀ : 0 < P₃ := by linarith
  have hL₃ : (C.L : ℝ) ^ 3 ≤ P₃ := by rw [hP₃]; gcongr; linarith
  have hL₂ : (C.L : ℝ) ^ 2 ≤ P₃ :=
    (by gcongr; linarith : (C.L : ℝ) ^ 2 ≤ (C.L + 1 : ℝ) ^ 2).trans
      (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hNP : 1 ≤ N * P₃ := one_le_mul_of_one_le_of_one_le hN hP₁
  set W := N * P₃ * (D + 2 * C₂₈) with hW
  have hWD : D + 2 * C₂₈ ≤ W := le_mul_of_one_le_left (by linarith) hNP
  have hWP : N * P₃ ≤ W := le_mul_of_one_le_right (by positivity) (by linarith)
  have hWN : N * D ≤ W := by
    rw [hW, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hN₀.le
    exact (by linarith : D ≤ D + 2 * C₂₈).trans (le_mul_of_one_le_left (by linarith) hP₁)
  have hW₀ : 0 < W := by linarith
  have hc₂₆ : 400000 ≤ 512 * (C.L : ℝ) ^ 2 * √N := by
    have h₁ : (28 : ℝ) ≤ C.L := by exact_mod_cast hL
    have h₂ : (28 : ℝ) ^ 2 ≤ (C.L : ℝ) ^ 2 := by gcongr
    have h₃ := le_mul_of_one_le_right (by positivity : 0 ≤ 512 * (C.L : ℝ) ^ 2)
      (Real.one_le_sqrt.2 hN)
    linarith
  have hKP : 22000000 * (N * P₃) ≤ K := by linarith
  have hKD : 22000000 * (N * D) ≤ K := by linarith
  -- the numbers of the pair, if the domain is not empty
  obtain ⟨x₀, hx₀⟩ := CubeGrid.unionSites_nonempty.2 hYne
  have hτ₀ : 0 ≤ τ₀ := (unitNorm_nonneg (DomainSeq.spacingAt_pos _ _).le).trans
    (hB₃.unitNorm_le x₀ hx₀)
  have hle := hA₂.add_le hYne
  have num {x} (hx : x ∈ (𝔖₂).Y) : 0 ≤ t ∧
      0 ≤ (𝔖₂).linkSource ν.rate β ((U₂).extend 1).toConfig 𝒜 E x ∧
      (0 ≤ ς ∧ tΛ ≤ ς ∧ τ₀ ≤ C₂₈ * ς ∧ ς ≤ C₂₈ * ς ∧ N * ς ≤ 1 / 200000 ∧
        C₂₈ * ς ≤ 1 / 200000) ∧
      0 ≤ s₂ ∧ D * s₂ ≤ 1 / 100000 ∧ τ₀ ≤ 1 / 100000 := by
    have ht : 0 ≤ t := (hZ₂.isReferenceField.unitGauge x hx).nonneg
    have hS := LocalisedSetting.linkSource_nonneg (𝔖 := 𝔖₂) (δ := ν.rate) (β := β)
      (U := ((U₂).extend 1).toConfig) (A := 𝒜) (E := E) (x := x)
    have hς₀ : 0 ≤ ς := by linarith
    have h₂ : ς ≤ C₂₈ * ς := le_mul_of_one_le_left hς₀ hC₂₈
    have h₃ : N * ς ≤ N * (C₂₈ * ς) := by gcongr
    have h₄ : C₂₈ * ς ≤ N * (C₂₈ * ς) := le_mul_of_one_le_left (hς₀.trans h₂) hN
    have hs₀ : 0 ≤ s₂ := hS.trans (hs₂ x hx)
    have h₅ : D * s₂ ≤ K * s₂ := by gcongr; linarith
    have h₆ : 0 ≤ D * s₂ := by positivity
    have h₇ : t + τ₀ + K * s₂ ≤ 1 / 400000 := by
      have := (mul_le_mul_of_nonneg_right hc₂₆ (by linarith : 0 ≤ t + τ₀ + K * s₂)).trans h26
      linarith
    exact ⟨ht, hS, ⟨hς₀, by linarith, by linarith, h₂, by linarith, by linarith⟩, hs₀,
      by linarith, by linarith⟩
  -- the field `𝔶₂`
  have hy_mem : ∀ b ∈ bondsIn (𝔖₂).Y, y₂ b.1 b.2 ∈ G.lieC := fun b hb ↦
    hfl.form_mem b (bondsIn_mono (𝔖₂).Y_subset_X hb)
  have hy {x} (hx : x ∈ (𝔖₂).Y) :
      unitNorm ((U₂).extend 1).toConfig y₂ ((𝔖₂).D.spacingAt x) x ≤
        Cfl * (𝔖₂).linkSource ν.rate β ((U₂).extend 1).toConfig 𝒜 E x :=
    hfl.unitNorm_le_linkSource hδ hCfl hx
  have hy' {x} (hx : x ∈ (𝔖₂).Y) :
      unitNorm ((U₂).extend 1).toConfig y₂ ((𝔖₂).D.spacingAt x) x ≤ 1 / 100000 := by
    obtain ⟨-, hS, -, -, hDs, -⟩ := num hx
    exact ((hy hx).trans (mul_le_mul (by linarith) (hs₂ x hx) hS hD₀.le)).trans hDs
  have hpair (b) (hb : b ∈ bondsIn (𝔖₂).Y) := by
    have hx := (mem_bondsIn.1 hb).1
    obtain ⟨-, -, ⟨-, htς, -, hςC, -, hς'⟩, -, -, hτ⟩ := num hx
    exact gauge_eq_expMul_secondFrameForm (θ := θ') hB hv hθ'.mem_Icc
      (by linarith : τ₀ ≤ 1 / 256) htΛ (by linarith) hb (hy_mem b hb)
      (((mul_le_mul_of_nonneg_right (C.spacing_monotone (Nat.zero_le _)) (norm_nonneg _)).trans
        (mul_norm_le_unitNorm ((𝔖₂).D.spacingAt_pos b.2).le b.1)).trans
          ((hy' hx).trans (by norm_num)))
  -- the two forms of the first configuration, and the sources next to the surface
  have h𝔄 : ∀ z ∈ (𝔖₃).Y, (𝔖₃).IsFormBoundAt ν.βd ((U₃).extend 1).toConfig y₃ z z (C₂₈ * ς) :=
    hF.isFormBoundAt
  have hS₀ (hτ : τ₀ ≤ C₂₈ * ς) : ∀ z ∈ (𝔖₃).Y,
      (𝔖₃).IsFormBoundAt ν.βd ((U₃).extend 1).toConfig B.form z z (C₂₈ * ς) := fun z hz ↦
    LocalisedSetting.IsFormBoundAt.mono ⟨hB₃.unitNorm_le z hz, hB₃.gradIncrement_le z hz⟩ hτ
  have hsh' : ∀ x ∈ (𝔖₂).Y, x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (10 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n) →
        (𝔖₂).linkSource ν.rate β ((U₂).extend 1).toConfig 𝒜 E x ≤ min sh s₂ := fun x hx hxW ↦
    le_min (hsh x hx hxW) (hs₂ x hx)
  have surf {x} (hx : x ∈ (𝔖₂).Y) (hxW : x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (10 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n)) :
      (1 + Cfl + Cβ β) * min sh s₂ + (C₂₈ * ς + tΛ) ≤ 1 / 50000 ∧
      22000000 * ((1 + Cfl + Cβ β) * min sh s₂ +
          (C₂₈ * ς + tΛ) * (C.spacing (P.oldOrder n) / C.spacing n)) ≤
        K * (sh + ς * (C.spacing (P.oldOrder n) / C.spacing n)) := by
    obtain ⟨ht, hS, ⟨hς₀, htς, -, hςC, -, hς'⟩, -, hDs, -⟩ := num hx
    have hm : 0 ≤ min sh s₂ := hS.trans (hsh' x hx hxW)
    have hs₀ := hm.trans (min_le_left _ _)
    have hρ : 0 ≤ C.spacing (P.oldOrder n) / C.spacing n :=
      (div_pos (C.spacing_pos _) (C.spacing_pos _)).le
    set ρ' := C.spacing (P.oldOrder n) / C.spacing n
    have h₁ : (1 + Cfl + Cβ β) * min sh s₂ ≤ D * min sh s₂ := by gcongr; linarith
    have h₂ : D * min sh s₂ ≤ D * s₂ := by gcongr; exact min_le_right _ _
    have h₃ : D * min sh s₂ ≤ D * sh := by gcongr; exact min_le_left _ _
    have h₄ : (C₂₈ * ς + tΛ) * ρ' ≤ (2 * (C₂₈ * ς)) * ρ' := by gcongr; linarith
    have h₅ : (D + 2 * C₂₈) * (sh + ς * ρ') ≤ W * (sh + ς * ρ') := by gcongr
    have h₈ : 22000000 * W * (sh + ς * ρ') ≤ K * (sh + ς * ρ') := by gcongr
    have h₆ : 0 ≤ C₂₈ * sh := by positivity
    have h₇ : 0 ≤ D * (ς * ρ') := by positivity
    exact ⟨by linarith, by linarith⟩
  have h9 {x} (hxW : x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (9 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n)) :
      x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
        (10 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n) :=
    siteNbhd_mono subset_rfl
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))) hxW
  have hM₁ : 𝔫.toBoundaryParams.M₁ ≤
      9 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n :=
    𝔫.toBoundaryParams.M₁_le.trans ((Nat.le_mul_of_pos_left _ (by norm_num)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)))
  have hnear {x} (hx : x ∈ (𝔖₂).Y) (hxW : x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (9 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n)) :=
    isUnitBoundAt_secondFrameForm hY hYY hχ hlink hfl rfl hv hθ hθ' h𝔄 (hS₀ (num hx).2.2.1.2.2.1)
      hδ hβ₀ hβ hβ₁ hCfl htΛ hx hxW hsh' (surf hx (h9 hxW)).1
  exact
  { gauge_eq := fun b hb ↦ (hpair b hb).1
    form_mem := fun b hb ↦ (hpair b hb).2
    field_eq_one := fun b hb hW ↦ secondFrameField_eq_one h𝒳 hL 𝔫.toBoundaryParams.eMc_add_two_le
      hY hv hθ' (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))
      (bondsIn_mono sdiff_subset hb) hW
    form_eq_zero := fun b hb hb₁ hb₂ ↦ by
      have hx := (mem_bondsIn.1 hb).1
      exact secondFrameForm_eq_zero h1 hn hYc hY hYY hχ harg hlink hfl rfl hv hθ hθ' hM₁ h𝔄
        (hS₀ (num hx).2.2.1.2.2.1) hδ hβ₀ hβ hCfl htΛ hsh'
        (surf hx (h9 (siteNbhd_mono subset_rfl hM₁ hb₁))).1 hb hb₁ hb₂
    isUnitBoundAt := fun x hx hxW ↦ by
      have h₁ := (surf hx (h9 hxW)).2
      have h₂ := (hnear hx hxW).1.nonneg
      exact (hnear hx hxW).1.mono (by linarith) (by linarith)
    unitNorm_add_unitHolder_le := fun x hx hxW ↦ (hnear hx hxW).2.trans (surf hx (h9 hxW)).2
    hs_plaq_sub_one_le := fun x μ ν' hx z hz ↦ by
      obtain ⟨ht, -, ⟨hς₀, htς, -, hςC, -, hς'⟩, -⟩ := num (hx hz)
      refine (hs_plaq_secondFrameField_sub_one_le_spacingAt hreg hv hθ' hr₁ heMc ht htΛ
        (by linarith) hx hz).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      calc _ ≤ N * P₃ * (30 * (t + ς)) :=
            mul_le_mul (hL₂.trans (le_mul_of_one_le_left hP₀.le hN)) (by linarith) (by positivity)
              (by positivity)
        _ = 30 * (N * P₃) * (t + ς) := by ring
        _ ≤ _ := by gcongr; linarith
    norm_current_le := fun b hb z hz ↦ by
      obtain ⟨ht, -, ⟨hς₀, htς, -, -, hς', -⟩, -⟩ :=
        num (mem_bondsIn.1 (innerBondsIn_subset_bondsIn _ hb)).1
      have h₁ : √(N : ℝ) * tΛ ≤ N * ς := by gcongr
      refine (norm_current_secondFrameField_le_spacingAt hreg hv hθ' hr₁ heMc ht htΛ
        (by linarith) hb hz).trans (div_le_div_of_nonneg_right ?_
          (pow_pos ((𝔖₂).D.spacingAt_pos z) 3).le)
      have h₂ : t ≤ N * t := le_mul_of_one_le_left ht hN
      calc _ ≤ P₃ * (100 * (N * (t + ς))) := by gcongr; linarith
        _ = 100 * (N * P₃) * (t + ς) := by ring
        _ ≤ _ := by gcongr; linarith
    unitNorm_le := fun x hx ↦ by
      obtain ⟨ht, hS, ⟨hς₀, htς, -, hςC, -, hς'⟩, hs, -, hτ⟩ := num hx
      have h₁ := hy hx
      have h₂ := hB.unitNorm_le x hx
      refine (unitNorm_secondFrameForm_le hv hθ' hr₁ heMc htΛ hx
        (by linarith [hy' hx])).trans ?_
      have h₃ : Cfl * (𝔖₂).linkSource ν.rate β ((U₂).extend 1).toConfig 𝒜 E x ≤ D * s₂ :=
        mul_le_mul (by linarith) (hs₂ x hx) hS hD₀.le
      have h₄ : τ₀ ≤ D * τ₀ := le_mul_of_one_le_left hτ₀ hD₁
      have h₅ : ς ≤ D * ς := le_mul_of_one_le_left hς₀ hD₁
      have h₆ : D ≤ N * D := le_mul_of_one_le_left hD₀.le hN
      calc _ ≤ 54 * D * (τ₀ + ς + s₂) := by
            have h₇ : 0 ≤ D * s₂ := by positivity
            linarith
        _ ≤ _ := by gcongr; linarith
    entry := fun F₀ γ₀ hF₀ hs₀ ↦ by
      have key {x} (hx : x ∈ (𝔖₂).Y) := isOfUnitSizeOn_secondFrameEntry_of_isCollarFlow
        (θ := θ') G.carrier_le_complexified (num hx).1 hreg hfl hB
        (fun _ hx _ _ hd ↦ hA₂.unitNorm_form_le_of_d1_le hYY hx hd) hδ hCfl hv hθ'.mem_Icc htΛ
        (by linarith [(num hx).2.2.1.2.1, (num hx).2.2.1.2.2.2.1, (num hx).2.2.1.2.2.2.2.2])
        hβ₀ (hβ.trans hβ₁) hβ hs₂ (by
          have := (num hx).2.2.2.1
          refine le_trans ?_ h26
          gcongr
          linarith) hF₀ hs₀
      have hc {x} (hx : x ∈ (𝔖₂).Y) :
          169125 * N * max 1 (Cfl + Cβ β) * (γ₀ + s₂) ≤ K * (γ₀ + s₂) := by
        have hγ₀ : 0 ≤ γ₀ := (by positivity : (0 : ℝ) ≤ _).trans
          ((hs₀ x hx).ψ_le x (mem_singleton_self x) hx)
        have h₁ : 169125 * N * max 1 (Cfl + Cβ β) ≤ 169125 * N * D := by
          gcongr
          exact max_le hD₁ (by linarith)
        exact mul_le_mul_of_nonneg_right (by linarith [mul_pos hN₀ hD₀])
          (add_nonneg hγ₀ (num hx).2.2.2.1)
      exact ⟨isFormOf_secondFrameEntry G.carrier_le_complexified hB hv hy_mem hF₀,
        fun x hx ↦ (key hx).1.mono_const (hc hx) x hx,
        fun x hx ↦ (key hx).2.mono_const (hc hx) x hx⟩ }

/-- **The pair of the second configuration in its frame** (Core, `lem:second-pair-frame`): for
numbers `C_fl`, `C_fl(β)` of `lem:collar-flow` and `ϑ₄`, `C₂₈` of `prop:second-configuration` there
is `C₄₀ ≥ 1` with the following property.  Take a pair of this proposition, with `Mς ≤ ϑ₄`, and the
second link at the pair (the hypotheses from `IsSecondCentre` to `IsFirstFrame` are hypotheses and
conclusions of `MinimiserConstants.exists_isSecondConfig`). For `J = Label.secondPairArgument`,
`IsSecondOutput.linkArgument`, `.chainLink`, `.collarFlow` and `.firstFrame` supply the four
conclusions used here. Take a function `θ_♭` which is one within `9M_c a_h` of `𝒲₂` and
zero from `10M_c a_h` on.  Let `s₂` be a bound of the sum `S₂` of the sources of the second link,
and `s_h` one at the sites within `10M_c a_h` of `𝒲₂`.  If `t + τ₀ + C₄₀s₂ ≤ c₂₆ = (512 L²√N)⁻¹`,
then (i)–(iii) hold with the constant `C₄₀`.

The number `s₂` of the Core also contains the field of the move of the argument, so it is such a
bound.  The Core has `β = β_d`; here `β` is any exponent in `(0, β_d]`, chosen before `C₄₀`. -/
theorem exists_isSecondPairFrame [ConnectedSpace G.carrier] (L : ℕ)
    {ν : FlowNumbers} (hδ : 0 ≤ ν.rate) (hβ₁ : ν.βd ≤ 1) {β : ℝ} (hβ₀ : 0 < β) (hβ : β ≤ ν.βd)
    {Cfl : ℝ} (hCfl : 0 ≤ Cfl) (Cβ : ℝ → ℝ) {ϑ₄ C₂₈ : ℝ} (hC₂₈ : 1 ≤ C₂₈)
    (hϑ₄ : 200000 * (N * (C₂₈ * ϑ₄)) ≤ 1) :
    ∃ C₄₀ ≥ (1 : ℝ), ∀ {C : CubeSystem}, C.L = L →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx}
        {Wp : Finset (Site C.size)}, 1 ≤ P.oldOrder n → P.oldOrder n < n →
      ℓ.AreConfigDomains 𝒳 Wp Y₂ Y →
      ∀ {r : ℝ} {hr : G.IsLogRadius r} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
        {s c₉ B₈ ρ B₆ C₃ t τ₀ tΛ ε ϑ₁ ϑcol ϑf ϑ ϑ' e₃ Cl cg ς s₂ sh : ℝ}
        {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
        {Zr Zr₂ : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G}
        {B : FlowBase N C.toScales} {𝔄 A' A₀ y₃ 𝒜 y₂ : Form1 N C.size} {A : ℓ.ChainArguments N}
        {g₀ k₃ v υ g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {χ₂ θ θ' : Site C.size → ℝ}
        {h₀ h₀' : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
        {J : LinkArgument N C.toScales}
        {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales},
      0 ≤ tΛ → 0 ≤ ϑ + e₃ →
      h𝒳.IsSecondCentre hL 𝔫 R s ν Y₂ z Zr₂ Z t tΛ →
      (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).IsBoundaryCutoff
        𝔫.toBoundaryParams.M₁ n ((C.pi n ℓ.ord_le).unionSites Y₂) χ₂ →
      ℓ.IsSecondBoxes P 𝒳 Y₂ ((1 + ν.βd) / 2) tΛ Z.base.toConfig h₀ v A₀ →
      IsHoleCutoff C.toScales 𝔫.toBoundaryParams.eMc (P.oldOrder n)
        (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ →
      h𝒳.IsFirstArgument hL 𝔫 R s ν Y z Zr Z hr c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₁ B 𝔄 A' A →
      h𝒳.IsSecondArgument hL 𝔫 R s ν Y Y₂ z Zr₂ Z t τ₀ tΛ ϑ e₃ ς B g₀ 𝔄 A k₃ →
      C.M * ς ≤ ϑ₄ →
      J = ℓ.secondPairArgument P 𝒳 𝔫 R s z Y₂ v A₀ θ B g₀ A y₃ k₃ →
      (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).IsLinkArgument n
        ((C.pi n ℓ.ord_le).unionSites Y₂) 𝔫.cubeTest.hG ν (SupportField.restrict _ Z.base) Zr₂ τ₀
          ϑ' J →
      (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).IsChainLink n
        ((C.pi n ℓ.ord_le).unionSites Y₂) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ' Cl
          (SupportField.restrict _ Z.base) Zr₂ χ₂ τ₀ ϑ' J 𝒜 E υ →
      (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).IsCollarFlow
        𝔫.cubeTest.hG ν Cfl cg Cβ (SupportField.restrict _ Z.base) Zr₂ t τ₀ ⟨J.toFlowBase, 𝒜, E⟩
          y₂ g₂ →
      h𝒳.IsFirstFrame hL 𝔫 ν Y Y₂ Z C₂₈ τ₀ ς B h₀' y₃ k₃ →
      IsSiteCutoff C.toScales (P.oldOrder n)
        (9 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n)
        (10 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n)
        (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ' →
      512 * (C.L : ℝ) ^ 2 * √N * (t + τ₀ + C₄₀ * s₂) ≤ 1 →
      (∀ x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y,
        (h𝒳.secondSetting 𝔫.toBoundaryParams hL
          ((C.pi n ℓ.ord_le).unionSites Y₂)).linkSource ν.rate β
            ((SupportField.restrict (h𝒳.secondSetting 𝔫.toBoundaryParams hL
              ((C.pi n ℓ.ord_le).unionSites Y₂)).X Z.base).extend 1).toConfig 𝒜 E x ≤ s₂) →
      (∀ x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y,
        x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
          (10 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n) →
        (h𝒳.secondSetting 𝔫.toBoundaryParams hL
          ((C.pi n ℓ.ord_le).unionSites Y₂)).linkSource ν.rate β
            ((SupportField.restrict (h𝒳.secondSetting 𝔫.toBoundaryParams hL
              ((C.pi n ℓ.ord_le).unionSites Y₂)).X Z.base).extend 1).toConfig 𝒜 E x ≤ sh) →
      h𝒳.IsSecondPairFrame hL 𝔫 Y₂ Z.base v A₀ θ' y₂ B β C₄₀ t τ₀ ς s₂ sh := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hC₂₈₀ : 0 < C₂₈ := by linarith
  refine ⟨max 1 (22000000 * (N * (L + 1 : ℝ) ^ 3 * (1 + Cfl + |Cβ β| + 2 * C₂₈))),
    le_max_left _ _, ?_⟩
  intro C hCL n ℓ P 𝒳 h𝒳 hL 𝔫 Y Y₂ Wp h1 hn hdom r hr R s c₉ B₈ ρ B₆ C₃ t τ₀ tΛ ε ϑ₁ ϑcol ϑf ϑ ϑ'
    e₃ Cl cg ς s₂ sh z Zr Zr₂ Z B 𝔄 A' A₀ y₃ 𝒜 y₂ A g₀ k₃ v υ g₂ χ₂ θ θ' h₀ h₀' J E htΛ hϑ hZ₂ hχ hv
    hθ hA hA₂ hς hJ harg hlink hfl hF hθ' h26 hs₂ hsh
  subst hCL
  refine isSecondPairFrame h1 hn hdom hδ hβ₁ hβ₀ hβ hCfl hC₂₈ (le_max_right _ _) htΛ hϑ hZ₂ hχ hv hθ
    hA hA₂ ?_ hJ harg hlink hfl hF hθ' h26 hs₂ hsh
  -- `Mς ≤ ϑ₄`
  rcases le_total ς 0 with h | h
  · have := mul_nonneg hN.le (mul_nonneg hC₂₈₀.le (neg_nonneg.2 h))
    linarith
  · have hM : (1 : ℝ) ≤ C.M := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
    have h₁ : ς ≤ ϑ₄ := (le_mul_of_one_le_left h hM).trans hς
    have h₂ : N * (C₂₈ * ς) ≤ N * (C₂₈ * ϑ₄) := by gcongr
    linarith

end Label.AreSmallOld

end CoreLean.WilsonLoop

end
