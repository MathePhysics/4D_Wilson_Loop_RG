module

public import CoreLean.WilsonLoop.Core.ChainFirstConfig
public import CoreLean.WilsonLoop.Core.ChainSecondBonds

/-!
# The first configuration of the chain in the smaller domain

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `prop:second-configuration`, "The
first configuration on `Y₂`".  The first configuration is `c₃ = (e^{ia₀𝔶₃}W₀)^{k₃}` on `Y₃`.  Where
the second link reads it, on a domain `Y₂` with `Y₂^∼ ⊂ Y₃`, the sequence localised to `Y₃` is the
new sequence, no boundary bond is near, and the transformation is `k₃ = e h₀₃` with a factor `e`
near `1`: `h₀₃` is the transformation of the boxes at the reference field, with values in `G` and
continued by `1`, read at the points of the determining set.

## Main definitions

* `Label.AreSmallOld.IsFirstFrame`: the bounds of the field `𝔶₃` and of the form of `e^{ia₀𝔶₃}W₀`
  over the reference field, and the factorisation of `k₃` in `Y₂`.

## Main statements

* `Label.AreSmallOld.centre_notMem_of_mem_boundaryBonds_firstSetting`: no end of a boundary bond of
  the first link is in `Y₂`.
* `Label.AreSmallOld.IsFirstArgument.isFirstFrame`: the first two facts of the proof of
  `prop:second-configuration`.

## Implementation notes

The Core states the factorisation at the points of the determining set, where the transformation
`g₀` of the base is `1`.  The transformation of the link is read here also at the other points of
the blocks, since the gauged move of the library is normalised to the axial gauge of its base (see
`CoreLean.WilsonLoop.Core.GaugedMoveCovariance`); there the distance of `g₀` from `1` enters.

## References

* Core, `prop:second-configuration` (the proof), `eq:second-frame-factor`,
  `prop:first-configuration`, `lem:collar-flow`, `lem:chain-link`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SequenceIndex SmallFieldBlocks

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-! ### The localised sequence in `Y₂` -/

section Setting

variable {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L} {Y₂ Y₃ : Finset (Site C.size)}

omit [CompactSpace G.carrier] in
/-- In `Y₂` the sites have the same scale for the new sequence and for its localisation to `Y₃`. -/
theorem sc_firstSetting_eq (hY : (C.pi n ℓ.ord_le).enlargeSites 1 Y₂ ⊆ Y₃) {x : Site C.size}
    (hx : x ∈ Y₂) : (h𝒳.firstSetting 𝔟 hL Y₃).D'.toDomSeq.sc x =
      (h𝒳.firstSetting 𝔟 hL Y₃).D.toDomSeq.sc x :=
  RetainedSmallField.sc_eq_of_iff (h𝒳.firstSetting 𝔟 hL Y₃).D'.toDomSeq
    (h𝒳.firstSetting 𝔟 hL Y₃).D.toDomSeq rfl x fun _ ↦ mem_newSeqOn_Ω_iff hY hx (by simp)

omit [CompactSpace G.carrier] in
/-- **No boundary bond of the first link is near `Y₂`** (Core, the proof of
`prop:second-configuration`: "whereas the boundary layer of `Y₃` and the ends of its outer bonds lie
within `(4M_c + 1)a_n` of that complement"): an end of a boundary bond is not in `Y₂`. -/
theorem centre_notMem_of_mem_boundaryBonds_firstSetting
    (hY : (C.pi n ℓ.ord_le).enlargeSites 1 Y₂ ⊆ Y₃) {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (h𝒳.firstSetting 𝔟 hL Y₃).boundaryBonds n Y₃ i hi) {y : Site (C.cellNum i)}
    (hy : y = b.2 ∨ y = b.2 + unit _ b.1) : (C.cells i hi).centre y ∉ Y₂ := fun hyY ↦ by
  obtain ⟨hb₁, hb₂⟩ := mem_sdiff.1 (mem_inter.1 hb).1
  have hin : i ≤ n := le_of_mem_layerBonds_newSeqOn hb₁
  refine hb₂ ((DomainSeq.mem_layerBonds_congr fun j x _ hx ↦ ?_).1 hb₁)
  refine mem_newSeqOn_Ω_iff hY hyY ?_
  refine (C.dinf_centre_le_of_mem_bondCells (hi := hi) (b := b) ?_ hy).trans
    ((by omega : _ ≤ 2 * C.L ^ i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos hin)))
  rcases hx with rfl | rfl
  exacts [C.centre_mem_bondCells_left hi b, C.centre_mem_bondCells_right hi b]

end Setting

/-! ### The frame of the first configuration -/

variable [NeZero N] {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (ν : FlowNumbers) (Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx) (Z : ℓ.ChainCentre G)

/-- The setting of the new sequence and the domain `Y₃`, the union of the cubes of `Y`. -/
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y)

/-- The restriction of the reference field to `Y₃^∼`. -/
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)

/-- **The first configuration, as the second link uses it** (Core, the proof of
`prop:second-configuration`, "The first configuration on `Y₂`"), for the field `𝔶₃` and the
transformation `k₃` over the base `B`, the constant `τ₀` of the base and the number `s` of the first
link: `𝔶₃` satisfies the first and the third condition of `eq:base` with the constant `K s`, the
configuration `e^{ia₀𝔶₃}W₀` is `e^{ia₀A}U` with a form `A` which satisfies them with the constant
`K (τ₀ + s)`, and `k₃(x) = w h₀₃(y)` at the sites `x` of `Y₂ ∩ (W' ∪ 𝒵)`, `y` the point of the determining set
with `x` in its block, where `‖w - 1‖ ≤ K (s + γ)` if `‖g₀(x) - 1‖ ≤ γ` for the transformation `g₀`
of the base. -/
structure IsFirstFrame (K τ₀ s : ℝ) (B : FlowBase N C.toScales)
    (h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n))
    (y : Form1 N C.size) (k : Site C.size → GLN) : Prop where
  isFormBoundAt : ∀ x ∈ (𝔖₃).Y,
    (𝔖₃).IsFormBoundAt ν.βd ((U₃).extend 1).toConfig y x x (K * s)
  /-- The norm also at the sites of `Y₃` next to the support of the link, where the second link
  reads the field. -/
  unitNorm_le : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y ∩ (𝔖₃).plusSites,
    unitNorm ((U₃).extend 1).toConfig y ((𝔖₃).D.spacingAt x) x ≤ K * s
  exists_form : ∃ A : Form1 N C.size, (∀ b ∈ bondsIn (𝔖₃).X, A b.1 b.2 ∈ G.lieC) ∧
    EqOnBondsIn (𝔖₃).X (expMul (C.spacing 0 : ℂ) y B.config)
      (expMul (C.spacing 0 : ℂ) A ((U₃).extend 1).toConfig) ∧
    ∀ x ∈ (𝔖₃).Y, (𝔖₃).IsFormBoundAt ν.βd ((U₃).extend 1).toConfig A x x (K * (τ₀ + s))
  /-- `eq:second-frame-factor`, without the factor `u₀[𝐔]`. -/
  gauge_eq : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳), ∀ γ, ‖(B.gauge x : Mat) - 1‖ ≤ γ →
    K * (s + γ) ≤ 1 → ∃ w ∈ G.complexified, ‖(w : Mat) - 1‖ ≤ K * (s + γ) ∧
      k x = w * ℓ.glueTransform 𝒳 (fun X y ↦ (h₀ X y : GLN)) (bc (𝔖₃).D'.toDomSeq x)

variable {h𝒳 hL 𝔫 ν Y Y₂ Z}

omit [CompactSpace G.carrier] [NeZero N] in
/-- The frame of the first configuration in a smaller set of cubes. -/
theorem IsFirstFrame.mono_domain {Y₂' : Finset (C.pi n ℓ.ord_le).Idx} {K τ₀ s : ℝ}
    {B : FlowBase N C.toScales}
    {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    {y : Form1 N C.size} {k : Site C.size → GLN}
    (h : h𝒳.IsFirstFrame hL 𝔫 ν Y Y₂ Z K τ₀ s B h₀ y k) (hY : Y₂' ⊆ Y₂) :
    h𝒳.IsFirstFrame hL 𝔫 ν Y Y₂' Z K τ₀ s B h₀ y k :=
  { h with gauge_eq := fun x hx ↦ h.gauge_eq x (inter_subset_inter_right
    (CubeGrid.unionSites_mono hY) hx) }

variable {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Zr : MinimiserCentre G C.toScales}

/-- **The frame of the first configuration** (Core, the proof of `prop:second-configuration`, the
first two facts of "The first configuration on `Y₂`"), for the field and the transformation of
`IsFirstArgument.isFirstConfig`: the numbers `n_𝒜 + e_E` of the first link are at most
`2(1 + C_l)s'`, `s'` a bound of `n_𝔄 + n^∂_{𝐇₃} + e + 2s₃`, so that the bounds are those of
`lem:collar-flow`, with a factor `F ≥ e^{8Lδ_⋆}` for the sites next to the support; and in `Y₂` the function `υ₃` is `1` and the spacing is the unit. -/
theorem IsFirstArgument.isFirstFrame (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    (hY₂ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
      (C.pi n ℓ.ord_le).unionSites Y) {r : ℝ} {hr : G.IsLogRadius r}
    {c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₁ m e s₃ : ℝ} {B : FlowBase N C.toScales} {𝔄 A' : Form1 N C.size}
    {A : ℓ.ChainArguments N}
    (hA : h𝒳.IsFirstArgument hL 𝔫 R s ν Y z Zr Z hr c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₁ B 𝔄 A' A)
    {ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ} {χ : Site C.size → ℝ}
    {y : FlowArgument N C.toScales → Form1 N C.size}
    {g : FlowArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {𝒜 : LinkArgument N C.toScales → Form1 N C.size}
    {E : LinkArgument N C.toScales → LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
    {υ : LinkArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hCfl : 0 ≤ Cfl)
    (hCl : 0 ≤ Cl) (hδ : 0 ≤ ν.rate)
    (hfl : (𝔖₃).IsCollarFlowMap 𝔫.cubeTest.hG ν ϑcol Cfl cg Cβ U₃ Zr t y g)
    (hl : (𝔖₃).IsChainLinkMap n ((C.pi n ℓ.ord_le).unionSites Y) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl U₃ Zr χ 𝒜 E υ)
    {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    (hB : ℓ.IsFirstBoxes P 𝒳 𝔫 R s Y z Z A.config e s₃ h₀) (he : 0 ≤ e) (hs₃ : 0 ≤ s₃)
    (hm : ∀ x ∈ (𝔖₃).Y, (𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig 𝔄 x +
      (𝔖₃).unitNormOn ((𝔖₃).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y)) ν.rate ((U₃).extend 1).toConfig
        A.form₃ x ≤ m) {m' : ℝ}
    (hb : ∀ b ∈ bondsIn (𝔖₃).X, C.spacing 0 * (‖B.form b.1 b.2‖ + ‖𝔄 b.1 b.2‖ +
      ‖A.form₃ b.1 b.2‖) ≤ m') (hmm : m ≤ m') (hmϑ : m' + e ≤ ϑ) (hm₀ : 0 ≤ m) (hτ₀ : τ₀ ≤ ϑ) (hτ₀' : 0 ≤ τ₀) (hτ₁ : τ₀ ≤ 1) {s' : ℝ}
    (hle : m + e + 2 * s₃ ≤ s') (hs' : s' ≤ ϑ) (hs₁ : s' ≤ 1) {F : ℝ}
    (hF₀ : Real.exp (8 * C.L * ν.rate) ≤ F) :
    h𝒳.IsFirstFrame hL 𝔫 ν Y Y₂ Z (32 * (1 + Cl) * (1 + Cfl + |cg|) * F) τ₀ s' B h₀
      (y (ℓ.firstFlowArgument P 𝒳 𝔫 R s z 𝒜 E B 𝔄 A.form₃))
      (h𝒳.firstTransform hL 𝔫 R s Y z 𝒜 E υ g B 𝔄 A.form₃) := by
  have hJ := isLinkArgument_firstLinkArgument hY hA he hB.exponent (m := m')
    (fun x hx ↦ (hm x hx).trans hmm) hb
  have hL' := hl.isChainLink τ₀ hτ₀ (m' + e) hmϑ _ hJ
  have hF := hfl.isCollarFlow τ₀ _ hL'.isFlowArgument
  have hs₀ : 0 ≤ s' := by linarith
  have hc₀ : 0 ≤ |cg| := abs_nonneg cg
  set q := 2 * (1 + Cl) * s' with hq
  have hq₀ : 0 ≤ q := by positivity
  -- the number `n_𝒜 + e_E` of `lem:collar-flow`
  have hn : ∀ x ∈ (𝔖₃).Y, (𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig
      (ℓ.firstFlowArgument P 𝒳 𝔫 R s z 𝒜 E B 𝔄 A.form₃).move x + (𝔖₃).dataNorm ν.rate
        (ℓ.firstFlowArgument P 𝒳 𝔫 R s z 𝒜 E B 𝔄 A.form₃).exponent x ≤ q := fun x hx ↦ by
    have h₁ := hL'.weightedUnitNorm_le x hx
    have h₂ := hL'.dataNorm_le x hx
    have h₃ : (𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig
        (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 A.form₃).inner x = 0 :=
      LocalisedSetting.unitNormOn_zero
    have h₄ : (𝔖₃).dataNorm ν.rate (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 A.form₃).exponent x ≤
        e := by
      refine (LocalisedSetting.dataNorm_le_iff he).2 fun i hi b hb hbY ↦ ?_
      have h₁ : ‖ℓ.firstExponent P 𝒳 𝔫 R s z (expMul (C.spacing 0 : ℂ) 𝔄 B.config) i b.1 b.2‖ ≤
          e := by
        rcases firstExponent_eq_zero_or hY (hA.config_eq ▸ hB.exponent) hb hbY with h | h
        exacts [(norm_eq_zero.2 h).trans_le he, h.2.1]
      refine (mul_le_mul (Real.exp_le_one_iff.2 ?_) h₁ (norm_nonneg _) zero_le_one).trans_eq
        (one_mul e)
      have := mul_nonneg hδ ((𝔖₃).D'.siteDist_nonneg x ((C.cells i hi).centre b.2))
      linarith
    have h₅ : (𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig
        (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 A.form₃).fluctuation x +
        (𝔖₃).unitNormOn ((𝔖₃).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y)) ν.rate ((U₃).extend 1).toConfig
          (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 A.form₃).outer x ≤ m := hm x hx
    have h₆ : 0 ≤ (𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig
        (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 A.form₃).fluctuation x :=
      LocalisedSetting.weightedUnitNorm_nonneg
    change (𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig
      (𝒜 (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 A.form₃)) x + (𝔖₃).dataNorm ν.rate
        (E (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 A.form₃)) x ≤ q
    rw [h₃] at h₁
    set a := (𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig
        (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 A.form₃).fluctuation x
    set d := (𝔖₃).unitNormOn ((𝔖₃).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y)) ν.rate ((U₃).extend 1).toConfig
          (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 A.form₃).outer x
    have h₇ : (1 + Cl) * (a + d) ≤ (1 + Cl) * m := by gcongr
    have h₈ : (1 + Cl) * (m + e) ≤ (1 + Cl) * s' := by gcongr; linarith
    have h₉ : 0 ≤ Cl * a := by positivity
    have h₁₀ : 0 ≤ Cl * e := by positivity
    have h₁₁ : 0 ≤ d := LocalisedSetting.unitNormOn_nonneg
    linarith
  have hK₁ : Cfl * q ≤ 32 * (1 + Cl) * (1 + Cfl + |cg|) * s' := by
    have : 0 ≤ (1 + Cl) * s' * (1 + |cg|) := by positivity
    have : 0 ≤ (1 + Cl) * s' * Cfl := by positivity
    rw [hq]
    linarith
  have hF₁ : 1 ≤ F := (Real.one_le_exp (by positivity)).trans hF₀
  have hlift {w : ℝ} (hw : 0 ≤ w) : 32 * (1 + Cl) * (1 + Cfl + |cg|) * w ≤
      32 * (1 + Cl) * (1 + Cfl + |cg|) * F * w :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hF₁) hw
  refine ⟨fun x hx ↦ (hF.isFormBoundAt x hx).mono
    ((mul_le_mul_of_nonneg_left (hn x hx) hCfl).trans (hK₁.trans (hlift hs₀))), fun x hx ↦ ?_, ?_,
      fun x hx γ hγ hγ' ↦ ?_⟩
  · obtain ⟨hxu, hxp⟩ := mem_inter.1 hx
    by_cases hxY : x ∈ (𝔖₃).Y
    · exact (hF.isFormBoundAt x hxY).1.trans
        ((mul_le_mul_of_nonneg_left (hn x hxY) hCfl).trans (hK₁.trans (hlift hs₀)))
    · obtain ⟨x₀, hx₀, hd⟩ := mem_siteNbhd.1 (mem_inter.1 hxp).2
      have hsc : (𝔖₃).D.toDomSeq.sc x = 0 := by
        by_contra h
        exact hxY (h𝒳.mem_firstSetting_Y_of_mem_Ω 𝔫.toBoundaryParams hL _ le_rfl
          (((h𝒳.chainNewSeq hL).toDomSeq.mem_iff x 1).2 (Nat.one_le_iff_ne_zero.2 h)) hxu)
      have hL₁ : C.L ≤ C.L ^ 𝔫.toBoundaryParams.eMc :=
        Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _
      have h := hF.unitNorm_le_boundFactor_mul (q := fun _ ↦ (1 + Cl) * s') hδ hCfl (by omega)
        (fun _ ↦ by positivity)
        (fun w w' ↦ mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.2 (by
          have := mul_nonneg hδ ((𝔖₃).D'.siteDist_nonneg w w')
          linarith)))
        (fun w hw ↦ (le_add_of_nonneg_right LocalisedSetting.dataNorm_nonneg).trans
          ((hn w hw).trans_eq (by rw [hq]; ring)))
        (fun w hw ↦ (hF.isFormBoundAt w hw).1.trans
          ((mul_le_mul_of_nonneg_left (hn w hw) hCfl).trans_eq (by rw [hq]; ring)))
        hx₀ hd hxY hsc fun w hw ↦ h𝒳.mem_firstSetting_X 𝔫.toBoundaryParams hL _ (i := 0) hx₀
          ((h𝒳.chainNewSeq hL).Ω_zero ▸ mem_univ x₀) (by rw [pow_zero, mul_one]; omega)
      refine h.trans ?_
      rw [FlowNumbers.boundFactor]
      have h₁ : 0 ≤ (1 + Cfl) * ((1 + Cl) * s') := by positivity
      have h₂ := mul_le_mul_of_nonneg_left hF₀ h₁
      have h₃ : 0 ≤ (1 + Cfl) * ((1 + Cl) * s') * F := by positivity
      have h₄ : 0 ≤ |cg| * ((1 + Cl) * s') * F := by positivity
      linarith
  · obtain ⟨A₃, hA₃, hAe, hAb, -⟩ := hF.exists_form
    refine ⟨A₃, hA₃, hAe, fun x hx ↦ (hAb q hn x hx).mono
      (le_trans ?_ (hlift (add_nonneg hτ₀' hs₀)))⟩
    have : Cfl * q * τ₀ ≤ Cfl * q := mul_le_of_le_one_right (by positivity) hτ₁
    have : 0 ≤ τ₀ * (Cl + (1 + Cl) * (Cfl + |cg|)) := by positivity
    have : 0 ≤ (1 + Cl) * s' * (1 + |cg|) := by positivity
    have : 0 ≤ (1 + Cl) * s' * Cfl := by positivity
    rw [hq] at *
    linarith
  · have hsγ : 0 ≤ s' + γ := add_nonneg hs₀ ((norm_nonneg _).trans hγ)
    replace hγ' := (hlift hsγ).trans hγ'
    refine Exists.imp (fun _ ↦ .imp_right (.imp_left (·.trans (hlift hsγ))))
      (?_ : ∃ w ∈ G.complexified,
        ‖(w : Mat) - 1‖ ≤ 32 * (1 + Cl) * (1 + Cfl + |cg|) * (s' + γ) ∧
          h𝒳.firstTransform hL 𝔫 R s Y z 𝒜 E υ g B 𝔄 A.form₃ x =
            w * ℓ.glueTransform 𝒳 (fun X y ↦ (h₀ X y : GLN)) (bc (𝔖₃).D'.toDomSeq x))
    obtain ⟨hx, hxW⟩ := mem_inter.1 hx
    have hxY : x ∈ (𝔖₃).Y :=
      mem_inter.2 ⟨hY₂ ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _ hx), hxW⟩
    have hbx : bc (𝔖₃).D'.toDomSeq x ∈ (C.pi n ℓ.ord_le).unionSites Y₂ :=
      (bc_firstSetting_mem_iff (isUnion_cells_unionSites ℓ Y₂)).2 hx
    -- the factor of the boxes, and the function `υ₃`
    obtain ⟨hT₁, hT₂⟩ := h𝒳.boxTransform_mul_inv_mem hY hs₃ (by linarith) hB.transform
      ((bc_firstSetting_mem_iff (h𝒳 := h𝒳) (hL := hL) (𝔟 := 𝔫.toBoundaryParams)
        (Y₃ := (C.pi n ℓ.ord_le).unionSites Y) (isUnion_cells_unionSites ℓ Y)).2
          (mem_inter.1 hxY).1)
    have hυ := hL'.factor_eq_one x hxY fun i hi b hb ↦
      ⟨fun h ↦ centre_notMem_of_mem_boundaryBonds_firstSetting hY₂ hb (.inl rfl) (h ▸ hbx),
        fun h ↦ centre_notMem_of_mem_boundaryBonds_firstSetting hY₂ hb (.inr rfl) (h ▸ hbx)⟩
    -- the transformation of `lem:collar-flow`
    have hg := hF.norm_gauge_sub_one_le x hxY q fun z hz _ ↦ hn z hz
    rw [DomainSeq.spacingAt, DomainSeq.spacingAt, sc_firstSetting_eq hY₂ hbx,
      div_self (C.spacing_pos _).ne', mul_one] at hg
    set y₀ := bc (𝔖₃).D'.toDomSeq x with hy₀
    set J := ℓ.firstFlowArgument P 𝒳 𝔫 R s z 𝒜 E B 𝔄 A.form₃ with hJ
    set k₀ : GLN := ℓ.glueTransform 𝒳 (fun X y ↦ (h₀ X y : GLN)) y₀ with hk₀
    have hk₀G : k₀ ∈ G.carrier := by
      rw [hk₀]
      exact h𝒳.glueTransform_induction (p := (· ∈ G.carrier)) (one_mem _) fun _ _ _ ↦ Subtype.prop _
    have hγ₀ : 0 ≤ γ := (norm_nonneg _).trans hγ
    have hc₁ : 0 ≤ (1 + Cl) * |cg| * s' := by positivity
    have hc₂ : 0 ≤ (1 + Cl) * |cg| * γ := by positivity
    have hc₃ : 0 ≤ Cl * (s' + γ) + (1 + Cl) * Cfl * (s' + γ) := by positivity
    have hK : 32 * (1 + Cl) * (1 + Cfl + |cg|) * (s' + γ) = 32 * (s' + γ) +
        32 * ((1 + Cl) * |cg| * s') + 32 * ((1 + Cl) * |cg| * γ) +
          32 * (Cl * (s' + γ) + (1 + Cl) * Cfl * (s' + γ)) := by ring
    rw [hK] at hγ' ⊢
    have hg₀ : ‖(B.gauge x : Mat)‖ ≤ 1 + γ :=
      norm_le_one_add_of_norm_sub_one_le (by simp) hγ
    have hg₁ : ‖(g J x : Mat) - 1‖ ≤ 4 * ((1 + Cl) * |cg| * s') + γ := by
      have e : (g J x : Mat) - 1 = ((g J x * (J.gauge x)⁻¹ : GLN) - 1 : Mat) * B.gauge x +
          (B.gauge x - 1) := by
        have : (g J x : Mat) = (g J x * (J.gauge x)⁻¹ : GLN) * (B.gauge x : Mat) := by
          rw [← Units.val_mul]
          exact congrArg _ (inv_mul_cancel_right _ _).symm
        rw [sub_mul, ← this, one_mul, sub_add_sub_cancel]
      have h₁ : cg * q ≤ 2 * ((1 + Cl) * |cg| * s') := by
        have := mul_le_mul_of_nonneg_right (le_abs_self cg) hq₀
        linarith
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
        ((mul_le_mul (hg.trans h₁) (hg₀.trans (by linarith : 1 + γ ≤ 2)) (norm_nonneg _)
          (by positivity)).trans_eq (by ring))) hγ)
    -- the conjugate by `h₀₃`
    have hg₂ : ‖((k₀ * g J x * k₀⁻¹ : GLN) : Mat) - 1‖ ≤ 4 * ((1 + Cl) * |cg| * s') + γ := by
      rwa [LatticePaths.norm_conj_sub_one' (G.unitary _ hk₀G)]
    refine ⟨_, mul_mem hT₁ (inv_mem (GaugeGroup.conj_mem_complexified hk₀G (hF.gauge_mem x hxY))),
      ?_, ?_⟩
    · refine (Units.norm_mul_inv_sub_one_le _ _ hT₂ hg₂ (by linarith)).trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    · rw [firstTransform_of_mem hxY, ← hy₀, ← hA.config_eq, hυ]
      exact (fun a b c ↦ by group :
        ∀ a b c : GLN, a * 1 * c⁻¹ = a * b⁻¹ * (b * c * b⁻¹)⁻¹ * b) _ _ _

/-- **The transformation `k₃` away from the components** (Core, `lem:kept-anchors`(ii), `eq:flow`): at a point `x` of the determining set in `Y₂`, outside the components, `k₃(x) = g₃(x)⁻¹`, and `‖k₃(x) - 1‖ ≤ K m` if `m` bounds the source of the first link on the block of `x`. In contrast to `IsFirstFrame.gauge_eq` the
bound is local, so that it decreases with the layers. -/
theorem IsFirstArgument.norm_firstTransform_sub_one_le (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    (hY₂ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
      (C.pi n ℓ.ord_le).unionSites Y) {r : ℝ} {hr : G.IsLogRadius r}
    {c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₁ e s₃ : ℝ} {B : FlowBase N C.toScales} {𝔄 A' : Form1 N C.size}
    {A : ℓ.ChainArguments N}
    (hA : h𝒳.IsFirstArgument hL 𝔫 R s ν Y z Zr Z hr c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₁ B 𝔄 A' A)
    {ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ} {χ : Site C.size → ℝ}
    {y : FlowArgument N C.toScales → Form1 N C.size}
    {g : FlowArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {𝒜 : LinkArgument N C.toScales → Form1 N C.size}
    {E : LinkArgument N C.toScales → LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
    {υ : LinkArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hCfl : 0 ≤ Cfl)
    (hCl : 0 ≤ Cl) (hδ : 0 ≤ ν.rate)
    (hfl : (𝔖₃).IsCollarFlowMap 𝔫.cubeTest.hG ν ϑcol Cfl cg Cβ U₃ Zr t y g)
    (hl : (𝔖₃).IsChainLinkMap n ((C.pi n ℓ.ord_le).unionSites Y) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl U₃ Zr χ 𝒜 E υ)
    {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    (hB : ℓ.IsFirstBoxes P 𝒳 𝔫 R s Y z Z A.config e s₃ h₀) (he : 0 ≤ e) {m' : ℝ}
    (hm : ∀ x ∈ (𝔖₃).Y, (𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig 𝔄 x +
      (𝔖₃).unitNormOn ((𝔖₃).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y)) ν.rate ((U₃).extend 1).toConfig
        A.form₃ x ≤ m')
    (hb : ∀ b ∈ bondsIn (𝔖₃).X, C.spacing 0 * (‖B.form b.1 b.2‖ + ‖𝔄 b.1 b.2‖ +
      ‖A.form₃ b.1 b.2‖) ≤ m') (hmϑ : m' + e ≤ ϑ) (hτ₀ : τ₀ ≤ ϑ) {K : ℝ} (hK : 2 * |cg| ≤ K) {x : Site C.size}
    (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) (hbx : bc (𝔖₃).D'.toDomSeq x = x)
    (hxZ : ∀ X ∈ 𝒳, x ∉ (C.pi n ℓ.ord_le).unionSites X) {m : ℝ}
    (hxm : ∀ w ∈ (𝔖₃).Y, bc (𝔖₃).D'.toDomSeq w = x → h𝒳.firstBound hL 𝔫 ν Y Z Cfl Cl e 𝔄 A.form₃ w ≤ m) (hKm : K * m ≤ 1) :
    h𝒳.firstTransform hL 𝔫 R s Y z 𝒜 E υ g B 𝔄 A.form₃ x ∈ G.complexified ∧
      ‖(h𝒳.firstTransform hL 𝔫 R s Y z 𝒜 E υ g B 𝔄 A.form₃ x : Mat) - 1‖ ≤ K * m := by
  have hJ := isLinkArgument_firstLinkArgument hY hA he hB.exponent (m := m') hm hb
  have hL' := hl.isChainLink τ₀ hτ₀ (m' + e) hmϑ _ hJ
  have hF := hfl.isCollarFlow τ₀ _ hL'.isFlowArgument
  obtain ⟨hx₂, hxW⟩ := mem_inter.1 hx
  have hxY : x ∈ (𝔖₃).Y := mem_inter.2 ⟨hY₂ ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _ hx₂), hxW⟩
  have hυ : υ (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 A.form₃) x = 1 := by
    have h := hL'.factor_eq_one x hxY fun i hi b hb' ↦
      ⟨fun h ↦ centre_notMem_of_mem_boundaryBonds_firstSetting hY₂ hb' (.inl rfl) (h ▸ hbx.symm ▸ hx₂),
        fun h ↦ centre_notMem_of_mem_boundaryBonds_firstSetting hY₂ hb' (.inr rfl) (h ▸ hbx.symm ▸ hx₂)⟩
    rwa [hbx] at h
  have hT : ℓ.boxTransform P 𝒳 𝔫 R s z (expMul (C.spacing 0 : ℂ) 𝔄 B.config) x = 1 := glueTransform_of_notMem hxZ
  have hk : h𝒳.firstTransform hL 𝔫 R s Y z 𝒜 E υ g B 𝔄 A.form₃ x = (g (ℓ.firstFlowArgument P 𝒳 𝔫 R s z 𝒜 E B 𝔄 A.form₃) x)⁻¹ := by
    rw [firstTransform_of_mem hxY, hbx, hT, hυ, one_mul, one_mul]
  -- the source of the link at the sites of the block
  have hsrc : ∀ w ∈ (𝔖₃).Y, bc (𝔖₃).D'.toDomSeq w = bc (𝔖₃).D'.toDomSeq x → (𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig
      (ℓ.firstFlowArgument P 𝒳 𝔫 R s z 𝒜 E B 𝔄 A.form₃).move w + (𝔖₃).dataNorm ν.rate
        (ℓ.firstFlowArgument P 𝒳 𝔫 R s z 𝒜 E B 𝔄 A.form₃).exponent w ≤ m := fun w hw hwx ↦ by
    have h₁ := hL'.weightedUnitNorm_le w hw
    have h₂ := hL'.dataNorm_le w hw
    have h₃ : (𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 A.form₃).inner w = 0 := LocalisedSetting.unitNormOn_zero
    have h₄ : (𝔖₃).dataNorm ν.rate (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 A.form₃).exponent w ≤
        e * (𝔖₃).bondDecay ν.rate ℓ.ord_le (C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P.toOperationParams 𝒳 ∩ (𝔖₃).Y)) w := by
      refine LocalisedSetting.dataNorm_le_mul_bondDecay he fun i hi b hb' hbY ↦ ?_
      rcases firstExponent_eq_zero_or hY (hA.config_eq ▸ hB.exponent) hb' hbY with h | h
      exacts [.inl h, .inr ⟨h.2.1, h.2.2.2⟩]
    have h₅ := hxm w hw (hwx.trans hbx)
    have h₆ : (2 : ℝ) ≤ ν.boundFactor C.L Cfl := by
      have h₇ : 1 ≤ Real.exp (8 * C.L * ν.rate) := Real.one_le_exp (by positivity)
      have h₈ : 0 ≤ Cfl * Real.exp (8 * C.L * ν.rate) := by positivity
      rw [FlowNumbers.boundFactor]
      linarith only [h₇, h₈]
    rw [h₃] at h₁
    change (𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig (𝒜 (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 A.form₃)) w +
      (𝔖₃).dataNorm ν.rate (E (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 A.form₃)) w ≤ m
    obtain ⟨p, hp⟩ : ∃ p, p = (𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig 𝔄 w := ⟨_, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d, d = Cl * (𝔖₃).unitNormOn ((𝔖₃).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y)) ν.rate ((U₃).extend 1).toConfig A.form₃ w := ⟨_, rfl⟩
    obtain ⟨k, hk'⟩ : ∃ k, k = e * (𝔖₃).bondDecay ν.rate ℓ.ord_le (C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P.toOperationParams 𝒳 ∩ (𝔖₃).Y)) w := ⟨_, rfl⟩
    have hp₀ : 0 ≤ p := hp ▸ LocalisedSetting.weightedUnitNorm_nonneg
    have hd₀ : 0 ≤ d := hd ▸ mul_nonneg hCl LocalisedSetting.unitNormOn_nonneg
    have hk₀ : 0 ≤ k := hk' ▸ mul_nonneg he LocalisedSetting.bondDecay_nonneg
    rw [firstBound, ← hp, ← hd, ← hk'] at h₅
    rw [← hk'] at h₄
    change _ ≤ 2 * ((𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig 𝔄 w + 0) + Cl * (𝔖₃).unitNormOn ((𝔖₃).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y)) ν.rate ((U₃).extend 1).toConfig A.form₃ w at h₁
    change _ ≤ 2 * (𝔖₃).dataNorm ν.rate (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 A.form₃).exponent w + Cl * (𝔖₃).unitNormOn ((𝔖₃).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y)) ν.rate ((U₃).extend 1).toConfig A.form₃ w at h₂
    rw [← hp, ← hd] at h₁
    rw [← hd] at h₂
    have h₉ : 2 * (p + d + k) ≤ ν.boundFactor C.L Cfl * (p + d + k) := mul_le_mul_of_nonneg_right h₆ (by linarith only [hp₀, hd₀, hk₀])
    linarith only [h₁, h₂, h₄, h₅, h₉]
  have hm₀ : 0 ≤ m := (add_nonneg LocalisedSetting.weightedUnitNorm_nonneg LocalisedSetting.dataNorm_nonneg).trans (hsrc x hxY rfl)
  have hg : ‖((g (ℓ.firstFlowArgument P 𝒳 𝔫 R s z 𝒜 E B 𝔄 A.form₃) x * ((ℓ.firstFlowArgument P 𝒳 𝔫 R s z 𝒜 E B 𝔄 A.form₃).gauge x)⁻¹ : GLN) : Mat) - 1‖ ≤
      cg * ((𝔖₃).D'.spacingAt (bc (𝔖₃).D'.toDomSeq x) / (𝔖₃).D.spacingAt (bc (𝔖₃).D'.toDomSeq x)) * m := hF.norm_gauge_sub_one_le x hxY m hsrc
  have hg₁ : (ℓ.firstFlowArgument P 𝒳 𝔫 R s z 𝒜 E B 𝔄 A.form₃).gauge x = 1 := by
    have h := hA.isFlowBase.gauge_bc x hxY
    rwa [hbx] at h
  have hsc : (𝔖₃).D'.spacingAt x = (𝔖₃).D.spacingAt x := by rw [DomainSeq.spacingAt, DomainSeq.spacingAt, sc_firstSetting_eq hY₂ hx₂]
  rw [hbx, hg₁, inv_one, mul_one, hsc, div_self ((𝔖₃).D.spacingAt_pos x).ne', mul_one] at hg
  have hg₂ : ‖(g (ℓ.firstFlowArgument P 𝒳 𝔫 R s z 𝒜 E B 𝔄 A.form₃) x : Mat) - 1‖ ≤ K * m / 2 := by
    have h₁ : cg * m ≤ |cg| * m := mul_le_mul_of_nonneg_right (le_abs_self cg) hm₀
    have h₂ : 2 * |cg| * m ≤ K * m := mul_le_mul_of_nonneg_right hK hm₀
    linarith only [hg, h₁, h₂]
  rw [hk]
  refine ⟨inv_mem (hF.gauge_mem x hxY), ?_⟩
  have h : ‖(1 : Mat) * ((g (ℓ.firstFlowArgument P 𝒳 𝔫 R s z 𝒜 E B 𝔄 A.form₃) x)⁻¹ : GLN) - 1‖ ≤ (0 + K * m / 2) / (1 - K * m / 2) :=
    Units.norm_mul_inv_sub_one_le (1 : Mat) (g (ℓ.firstFlowArgument P 𝒳 𝔫 R s z 𝒜 E B 𝔄 A.form₃) x) (δ₁ := 0) (δ₂ := K * m / 2) (by rw [sub_self, norm_zero]) hg₂ (by linarith only [hKm])
  have hq₀ : 0 ≤ K * m / 2 := (norm_nonneg _).trans hg₂
  rw [one_mul, zero_add] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith only [hKm])]
  have h₁ : K * m * (K * m / 2) ≤ 1 * (K * m / 2) := mul_le_mul_of_nonneg_right hKm hq₀
  linarith only [h₁]

/-- **The transformation `h` of the second link away from the components** (Core, `lem:kept-anchors`(ii)): at a point of the determining set of the first link, outside the components, `h = k₃ = g₃⁻¹` is as close to `1` as the source of the first link, with the fields `𝔄` and `H = 𝐇₃`, is small on the block of the point. -/
def IsNearOneOutside (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (ν : FlowNumbers) (Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx) (Z : ℓ.ChainCentre G) (Cfl Cl e K : ℝ) (𝔄 H : Form1 N C.size) (h : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) : Prop :=
  ∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y₂ ∩ ℓ.linkSupport, x ∉ ℓ.treatedRegion 𝒳 → SmallFieldBlocks.bc (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).D'.toDomSeq x = x → ∀ m : ℝ,
    (∀ w ∈ (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).Y, SmallFieldBlocks.bc (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).D'.toDomSeq w = x → h𝒳.firstBound hL 𝔫 ν Y Z Cfl Cl e 𝔄 H w ≤ m) →
    K * m ≤ 1 → h x ∈ G.complexified ∧ ‖(h x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ K * m

end Label.AreSmallOld

end CoreLean.WilsonLoop
