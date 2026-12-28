module

public import CoreLean.WilsonLoop.Core.ChainSecondConfig
public import CoreLean.WilsonLoop.Core.MoveOfBase
public import CoreLean.WilsonLoop.Core.PairSpaceGauge
public import CoreLean.WilsonLoop.Core.SecondPairField
public import CoreLean.WilsonLoop.Core.UnitSizeLayers

/-!
# The second entry of the pair of the second configuration in its frame

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:second-pair-frame`(iii): let the current of
the base `W₀` be `𝐉₀ = D^*_U K + D_U ψ + p` with five numbers `eq:local-divergence-size` of at most
`γ₀` in the units of the new sequence.  Then the second entry `𝕁'₂ = Ad_ṽ J(W₂)` of the pair of the
second configuration in its frame is `D^*_{U'}K' + D_{U'}ψ' + p'` at the interior bonds of
`Y₂ ∖ 𝒲₂`, with five numbers of at most `C(γ₀ + s₂)` in the units of the old sequence, and in those
of the outer part of the cut sequence.

The forms (`Label.secondFrameEntry`) are made in three steps, as in the Core.

1. `W₂ = e^{ia₀𝔶₂}W₀` is a move of the base, so that `J(W₂)` has the forms `K + D_{W₀}𝔶₂`, `ψ`,
   `p + p₂` over the reference field `U` by `lem:two-moves` (`SecondEntryForms.ofMove`).  The
   numbers of `K`, `ψ`, `p` do not grow in the smaller units of the old sequence.
2. The transform by `ṽ`, which has its values in `G`, has the transforms of these forms with respect
   to `U^ṽ`, with the same numbers.
3. `U^ṽ = e^{ia₀θ_♭A}U'` on all the bonds, so that the forms with respect to `U'` have the same `K'`
   and `ψ'` and a further remainder in `p'` (`SecondEntryForms.withConfig`).

## Main definitions

* `Label.secondFrameEntry`: the forms `K'`, `ψ'`, `p'`.

## Main statements

* `SecondEntryForms.IsOfUnitSizeOn.gauge`: the numbers in the units of the sites are gauge
  invariant.
* `Label.AreSmallOld.chainOuterSeq_Ω_subset_chainOldΩ`: the domains of the outer part of the cut
  sequence lie in those of the old sequence.
* `Label.AreSmallOld.isFormOf_secondFrameEntry`: they are forms of `𝕁'₂` with respect to `U'`.
* `Label.AreSmallOld.isOfUnitSizeOn_secondFrameEntry`: their numbers, from bounds of `𝔶₂`.
* `Label.AreSmallOld.isOfUnitSizeOn_secondFrameEntry_of_isCollarFlow`: the bound of the Core.
* `Label.AreSmallOld.IsSecondArgument.unitNorm_form_le_of_d1_le`: the bound of `𝐒₀` which
  `lem:two-moves` needs at the sites next to the domain and in the hole.

## Implementation notes

* The set of the interior bonds "of `𝒴` in `Y₂` all of whose plaquettes consist of bonds of `𝒴`" is
  `innerBondsIn (Y₂ ∖ 𝒲₂)`.
* In step 3 both configurations are gauge fields, and the Core uses `a_h‖θ_♭A‖ ≤ 1` only.  Here
  `a(x)‖θ_♭A‖ ≤ a_n‖A‖ ≤ t_Λ` on all the bonds, since `a(x) ≤ a_n`, and no distinction of the bonds
  near `𝒲₂` is necessary.

## References

* Core, `lem:second-pair-frame`(iii) and its proof, `lem:two-moves`, `eq:link-field-holder`,
  `eq:first-entry`, `def:local-divergence-form`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa SmallFieldBlocks

variable {N : ℕ}

/-- **The numbers in the units of the sites are gauge invariant** (Core, the remark after
`def:pair-space`), for a gauge transformation which is unitary at the sites of `X`. -/
theorem SecondEntryForms.IsOfUnitSizeOn.gauge {S : Scales} {e R : ℕ} {he : e ≤ S.mT}
    {F : SecondEntryForms N S.size} {D : DomainSeq S e he R} {U : Config N S.size}
    {X : Finset (Site S.size)} {β γ : ℝ} {u : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : F.IsOfUnitSizeOn D U X β γ)
    (hu : ∀ x ∈ X, (u x : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    (F.gauge u).IsOfUnitSizeOn D (U.gauge u) X β γ := fun x hx ↦
  (h x hx).gauge fun _ hy ↦ mem_singleton.1 hy ▸ hu x hx

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx}
  {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N C.size} {θ : Site C.size → ℝ}

/-- **The domains of the outer part of the cut sequence lie in those of the old sequence** (Core,
the proof of `lem:second-pair-frame`(iii)), so that its units are not larger. -/
theorem AreSmallOld.chainOuterSeq_Ω_subset_chainOldΩ {P : OperationParams}
    (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) {eMc M₁ : ℕ} (hM₁ : M₁ ≤ C.L ^ eMc)
    (heMc : eMc + 2 ≤ C.eM) (i : ℕ) :
    (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).Ω i ⊆ ℓ.chainOldΩ P 𝒳 i :=
  cutΩ_subset i

variable (ℓ P 𝒳) in
/-- **The forms `K'`, `ψ'`, `p'` of the second entry `𝕁'₂ = Ad_ṽ J(W₂)` in the frame** (Core,
`lem:second-pair-frame`(iii)), at the interior bonds of a set `T`, for forms `F₀` of the current of
the base `W₀` over `U` and the field `y = 𝔶₂` of the second link: `K' = Ad_ṽ(K + D_{W₀}𝔶₂)`,
`ψ' = Ad_ṽ ψ`, and `p'` is the remainder with respect to `U'`. -/
def secondFrameEntry {G : GaugeGroup N} (hG : G.LieInput) (T : Finset (Site C.size))
    (Y : Finset (C.pi n ℓ.ord_le).Idx) (θ : Site C.size → ℝ)
    (v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A : Form1 N C.size) (U W₀ : Config N C.size)
    (y : Form1 N C.size) (F₀ : SecondEntryForms N C.size) : SecondEntryForms N C.size :=
  ((F₀ + .ofMove (C.spacing 0 : ℂ) hG U W₀ y).gauge (ℓ.secondFrameGauge P 𝒳 Y v)).withConfig
    (C.spacing 0 : ℂ) (ℓ.secondFrameField P 𝒳 Y θ v A U) T
      fun b ↦ Ad (ℓ.secondFrameGauge P 𝒳 Y v b.1.2)
        (current (C.spacing 0 : ℂ) hG (expMul (C.spacing 0 : ℂ) y W₀) b.1.1 b.1.2)

/-- The forms do not depend on the configuration over which the forms of the move are written, since
`p'` is a remainder. -/
private theorem secondFrameEntry_eq {G : GaugeGroup N} (hG : G.LieInput) (T : Finset (Site C.size))
    (U U' W₀ : Config N C.size) (y : Form1 N C.size) (F₀ : SecondEntryForms N C.size) :
    ℓ.secondFrameEntry P 𝒳 hG T Y θ v A U W₀ y F₀ =
      ((F₀ + .ofMove (C.spacing 0 : ℂ) hG U' W₀ y).gauge
        (ℓ.secondFrameGauge P 𝒳 Y v)).withConfig (C.spacing 0 : ℂ)
          (ℓ.secondFrameField P 𝒳 Y θ v A U) T fun b ↦ Ad (ℓ.secondFrameGauge P 𝒳 Y v b.1.2)
            (current (C.spacing 0 : ℂ) hG (expMul (C.spacing 0 : ℂ) y W₀) b.1.1 b.1.2) := by
  simp only [secondFrameEntry, SecondEntryForms.withConfig, SecondEntryForms.gauge_K,
    SecondEntryForms.gauge_ψ, SecondEntryForms.add_K, SecondEntryForms.add_ψ]
  rfl

namespace AreSmallOld

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L}
  {𝔟 : BoundaryParams C G} {β β' βd t τ₀ tΛ γ₀ : ℝ} {V : GField G C.size}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {W₀ : Config N C.size} {y S₀ : Form1 N C.size} {F₀ : SecondEntryForms N C.size}

/-- The setting of the second link. -/
local notation "𝔖₂" => secondSetting h𝒳 𝔟 hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y)

/-- The restriction of the reference field to `Y₂^∼`. -/
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) V

/-! ### The forms -/

omit [NeZero N] in
/-- `a(x)‖θ_♭A‖ ≤ t_Λ` on all the bonds, in the unit of the old sequence at any site `x`. -/
theorem spacingAt_mul_norm_scaleForm_secondBoxForm_le
    (hv : ℓ.IsSecondBoxes P 𝒳 Y β' tΛ V.toConfig h₀ v A) (hθ : ∀ z, θ z ∈ Set.Icc 0 1)
    (htΛ₀ : 0 ≤ tΛ) (x : Site C.size) (b : Fin 4 × Site C.size) :
    (h𝒳.chainOldSeq hL).spacingAt x *
      ‖scaleForm (fun z ↦ (θ z : ℂ)) (ℓ.secondBoxForm P 𝒳 Y A) b.1 b.2‖ ≤ tΛ := by
  have hsc : (h𝒳.chainOldSeq hL).toDomSeq.sc x ≤ n := by
    by_contra hx
    have h := (mem_sdiff.1 ((h𝒳.chainOldSeq hL).mem_sdiff_sc x)).1
    rw [chainOldSeq_Ω, chainOldΩ_of_gt (not_le.1 hx)] at h
    exact notMem_empty x h
  rw [scaleForm_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hθ _).1]
  exact (mul_le_mul (C.spacing_monotone hsc) (mul_le_of_le_one_left (norm_nonneg _) (hθ _).2)
    (mul_nonneg (hθ _).1 (norm_nonneg _)) (C.spacing_pos n).le).trans
      (hv.spacing_mul_norm_secondBoxForm_le htΛ₀ _ _)

/-- The forms of the current of `W₂^ṽ`, before the change of the background, with respect to `U^ṽ`
(Core, the proof of `lem:second-pair-frame`(iii)). -/
private theorem isFormOf_gauge_add_ofMove (hGc : G.carrier ≤ G.complexified)
    (hB : IsBaseRep 𝔖₂ hG βd τ₀ ((U₂).extend 1).toConfig S₀ W₀)
    (hv : ∀ x, v x ∈ G.carrier) (hy : ∀ b ∈ bondsIn (𝔖₂).Y, y b.1 b.2 ∈ G.lieC)
    (hF₀ : F₀.IsFormOf G (C.spacing 0 : ℂ) V.toConfig (𝔖₂).Y
      fun b ↦ current (C.spacing 0 : ℂ) hG W₀ b.1.1 b.1.2) :
    ((F₀ + .ofMove (C.spacing 0 : ℂ) hG ((U₂).extend 1).toConfig W₀ y).gauge
      (ℓ.secondFrameGauge P 𝒳 Y v)).IsFormOf G (C.spacing 0 : ℂ)
        (V.toConfig.gauge (ℓ.secondFrameGauge P 𝒳 Y v)) (𝔖₂).Y
          fun b ↦ Ad (ℓ.secondFrameGauge P 𝒳 Y v b.1.2)
            (current (C.spacing 0 : ℂ) hG (expMul (C.spacing 0 : ℂ) y W₀) b.1.1 b.1.2) :=
  have hU := (SupportField.eqOnBondsIn_toConfig_extend_restrict (𝔖₂).X V 1).mono (𝔖₂).Y_subset_X
  ((hB.isFormOf_add_ofMove hGc (𝔖₂).Y_subset_X hy (hF₀.congr hU.symm)).congr hU).gauge
    fun x _ ↦ secondFrameGauge_mem hv x

/-- **`𝕁'₂ = D^*_{U'}K' + D_{U'}ψ' + p'`** (Core, `lem:second-pair-frame`(iii)) at the interior
bonds of `Y₂ ∖ 𝒲₂`, for the second entry `𝕁'₂ = Ad_ṽ J(W₂)` of the pair in the frame, which is the
current of `W₂^ṽ` (`current_gauge_of_mem_carrier`): if `F₀` are forms of the current of the base
over the reference field there. -/
theorem isFormOf_secondFrameEntry (hGc : G.carrier ≤ G.complexified)
    (hB : IsBaseRep 𝔖₂ hG βd τ₀ ((U₂).extend 1).toConfig S₀ W₀)
    (hv : ℓ.IsSecondBoxes P 𝒳 Y β' tΛ V.toConfig h₀ v A)
    (hy : ∀ b ∈ bondsIn (𝔖₂).Y, y b.1 b.2 ∈ G.lieC)
    (hF₀ : F₀.IsFormOf G (C.spacing 0 : ℂ) V.toConfig (𝔖₂).Y
      fun b ↦ current (C.spacing 0 : ℂ) hG W₀ b.1.1 b.1.2) :
    (ℓ.secondFrameEntry P 𝒳 hG (𝔖₂).Y Y θ v A V.toConfig W₀ y F₀).IsFormOf G (C.spacing 0 : ℂ)
      (ℓ.secondFrameField P 𝒳 Y θ v A V.toConfig) (𝔖₂).Y
        fun b ↦ Ad (ℓ.secondFrameGauge P 𝒳 Y v b.1.2)
          (current (C.spacing 0 : ℂ) hG (expMul (C.spacing 0 : ℂ) y W₀) b.1.1 b.1.2) := by
  rw [secondFrameEntry_eq (U' := ((U₂).extend 1).toConfig)]
  exact (isFormOf_gauge_add_ofMove hGc hB hv.gauge_mem hy hF₀).withConfig hG
    (fun _ _ ↦ hGc (Config.gauge_mem V.isGField_toConfig (secondFrameGauge_mem hv.gauge_mem) _ _))
    fun _ _ ↦ hGc (hv.isGField_secondFrameField V.isGField_toConfig θ _ _)

/-! ### The numbers -/

/-- **The five numbers of `K'`, `ψ'`, `p'`** (Core, `lem:second-pair-frame`(iii)), in the units of
the old sequence, with the constant `C₂₆ = 5125N` of `lem:two-moves`: they are at most
`(1 + 32 t_Λ)(γ₀ + C₂₆ν)`, if those of `𝐉₀` are at most `γ₀` in the units of the old sequence,
`N(𝔶₂; x) ≤ ν` and `[𝔶₂]_β(x) ≤ ν` at the sites `x` of `Y₂ ∖ 𝒲₂`, `N(𝐒₀; x') ≤ τ₀` at the sites
`x'` within `a(x)` of such a site, and `t + τ₀ + ν ≤ c₂₆ = (512 L²√N)⁻¹`. -/
theorem isOfUnitSizeOn_secondFrameEntry (hGc : G.carrier ≤ G.complexified) (ht : 0 ≤ t)
    (hU : U₂ ∈ regularFields (𝔖₂).D (𝔖₂).X hG t)
    (hB : IsBaseRep 𝔖₂ hG βd τ₀ ((U₂).extend 1).toConfig S₀ W₀)
    (hS₀ : ∀ x ∈ (𝔖₂).Y, ∀ x' ∈ (𝔖₂).X, d1 x x' ≤ C.L ^ (𝔖₂).D.toDomSeq.sc x →
      unitNorm ((U₂).extend 1).toConfig S₀ ((𝔖₂).D.spacingAt x') x' ≤ τ₀)
    (hv : ℓ.IsSecondBoxes P 𝒳 Y β' tΛ V.toConfig h₀ v A) (hθ : ∀ z, θ z ∈ Set.Icc 0 1)
    (htΛ₀ : 0 ≤ tΛ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) {ν : ℝ}
    (h26 : 512 * (C.L : ℝ) ^ 2 * √N * (t + τ₀ + ν) ≤ 1)
    (hyc : ∀ b ∈ bondsIn (𝔖₂).Y, y b.1 b.2 ∈ G.lieC)
    (hy : ∀ x ∈ (𝔖₂).Y, unitNorm ((U₂).extend 1).toConfig y ((𝔖₂).D.spacingAt x) x ≤ ν)
    (hh : ∀ x ∈ (𝔖₂).Y, (𝔖₂).unitHolder β ((U₂).extend 1).toConfig y x ≤ ν)
    (hF₀ : F₀.IsFormOf G (C.spacing 0 : ℂ) V.toConfig (𝔖₂).Y
      fun b ↦ current (C.spacing 0 : ℂ) hG W₀ b.1.1 b.1.2)
    (hs₀ : F₀.IsOfUnitSizeOn (h𝒳.chainOldSeq hL) V.toConfig (𝔖₂).Y β γ₀) :
    (ℓ.secondFrameEntry P 𝒳 hG (𝔖₂).Y Y θ v A V.toConfig W₀ y F₀).IsOfUnitSizeOn
      (h𝒳.chainOldSeq hL) (ℓ.secondFrameField P 𝒳 Y θ v A V.toConfig) (𝔖₂).Y β
        ((1 + 32 * tΛ) * (γ₀ + 5125 * N * ν)) := by
  have hUV := (SupportField.eqOnBondsIn_toConfig_extend_restrict (𝔖₂).X V 1).mono
    (𝔖₂).Y_subset_X
  have hRM : C.L ≤ 27 * C.L ^ C.eM := by
    have h := Nat.le_self_pow (n := C.eM) (by have := 𝔟.eMc_add_two_le; omega) C.L
    omega
  -- the forms of the current of `W₂` over `U`, and their transforms over `U^ṽ`
  have h₁ := (hs₀.add (((𝔖₂).isOfUnitSizeOn_ofMove hGc hRM ht hU hB.eq hB.form_mem hβ₀ hβ₁ h26
    subset_rfl hS₀ hy hh hyc).congr hUV)).gauge (u := ℓ.secondFrameGauge P 𝒳 Y v)
      fun x _ ↦ G.unitary _ (secondFrameGauge_mem hv.gauge_mem x)
  -- the change of the background to `U'`
  rw [secondFrameEntry_eq (U' := ((U₂).extend 1).toConfig)]
  exact h₁.withConfig_symm_of_mem_lie (isFormOf_gauge_add_ofMove hGc hB hv.gauge_mem hyc hF₀) htΛ₀
    (fun _ _ ↦ hv.isGField_secondFrameField V.isGField_toConfig θ _ _)
    (fun b _ ↦ congrFun₂ (gauge_eq_expMul_secondFrameField (θ := θ) (A := A) V.toConfig) b.1 b.2)
    (fun b _ ↦ G.smul_mem_lie (hv.secondBoxForm_mem b.1 b.2) (θ b.2))
    (fun x _ b _ _ ↦ spacingAt_mul_norm_scaleForm_secondBoxForm_le hv hθ htΛ₀ x b) hβ₀ hβ₁

/-- **The five numbers of `K'`, `ψ'`, `p'`** (Core, `lem:second-pair-frame`(iii)): for the field
`𝔶 = 𝔶₂` of `lem:collar-flow` in the setting of the second link and a bound `s` of the sum `S₂` of
the sources of this link on `Y₂ ∖ 𝒲₂`, as the number `s₂` of the Core, they are at most
`γ_c = C₄₀(γ₀ + s)`, with `C₄₀ = 169125 N max(1, C_fl + C_fl(β))`, if those of the current `𝐉₀` of
the base are at most `γ₀` in the units of the new sequence.  This holds in the units of the old
sequence and in those of the outer part of the cut sequence.

The Core has `β = β_d`.  The condition `t + τ₀ + C₄₀s₂ ≤ c₂₆` of the Core is `h26`, with the smaller
constant `C_fl + C_fl(β)`, and `t_Λ ≤ 1` follows from the smallness of `ς`.  Of `𝐒₀` the bound
`N ≤ τ₀` is used at the sites within the unit of a site of the domain, also at those outside the
domain; `IsSecondArgument.unitNorm_form_le_of_d1_le` supplies it. -/
theorem isOfUnitSizeOn_secondFrameEntry_of_isCollarFlow [CompactSpace G.carrier]
    (hGc : G.carrier ≤ G.complexified) (ht : 0 ≤ t)
    (hU : U₂ ∈ regularFields (𝔖₂).D (𝔖₂).X hG t) {ν : FlowNumbers} {Cfl cg s : ℝ} {Cβ : ℝ → ℝ}
    {Z : MinimiserCentre G C.toScales} {I : FlowArgument N C.toScales}
    {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hfl : (𝔖₂).IsCollarFlow hG ν Cfl cg Cβ U₂ Z t τ₀ I y g)
    (hB : IsBaseRep 𝔖₂ hG ν.βd τ₀ ((U₂).extend 1).toConfig I.form I.config)
    (hS₀ : ∀ x ∈ (𝔖₂).Y, ∀ x' ∈ (𝔖₂).X, d1 x x' ≤ C.L ^ (𝔖₂).D.toDomSeq.sc x →
      unitNorm ((U₂).extend 1).toConfig I.form ((𝔖₂).D.spacingAt x') x' ≤ τ₀)
    (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) (hv : ℓ.IsSecondBoxes P 𝒳 Y β' tΛ V.toConfig h₀ v A)
    (hθ : ∀ z, θ z ∈ Set.Icc 0 1) (htΛ₀ : 0 ≤ tΛ) (htΛ : tΛ ≤ 1) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (hβd : β ≤ ν.βd)
    (hs : ∀ x ∈ (𝔖₂).Y,
      (𝔖₂).linkSource ν.rate β ((U₂).extend 1).toConfig I.move I.exponent x ≤ s)
    (h26 : 512 * (C.L : ℝ) ^ 2 * √N * (t + τ₀ + (Cfl + Cβ β) * s) ≤ 1)
    (hF₀ : F₀.IsFormOf G (C.spacing 0 : ℂ) V.toConfig (𝔖₂).Y
      fun b ↦ current (C.spacing 0 : ℂ) hG I.config b.1.1 b.1.2)
    (hs₀ : F₀.IsOfUnitSizeOn (h𝒳.chainNewSeq hL) V.toConfig (𝔖₂).Y β γ₀) :
    (ℓ.secondFrameEntry P 𝒳 hG (𝔖₂).Y Y θ v A V.toConfig I.config y F₀).IsOfUnitSizeOn
        (h𝒳.chainOldSeq hL) (ℓ.secondFrameField P 𝒳 Y θ v A V.toConfig) (𝔖₂).Y β
          (169125 * N * max 1 (Cfl + Cβ β) * (γ₀ + s)) ∧
      (ℓ.secondFrameEntry P 𝒳 hG (𝔖₂).Y Y θ v A V.toConfig I.config y F₀).IsOfUnitSizeOn
        outerSeq[h𝒳, hL, 𝔟] (ℓ.secondFrameField P 𝒳 Y θ v A V.toConfig) (𝔖₂).Y β
          (169125 * N * max 1 (Cfl + Cβ β) * (γ₀ + s)) := by
  have hsum {x} (hx : x ∈ (𝔖₂).Y) := hfl.unitNorm_add_unitHolder_le hδ hCfl hβ₀ hβd hx
    fun x' hx' _ ↦ hs x' hx'
  have hold := isOfUnitSizeOn_secondFrameEntry hGc ht hU hB hS₀ hv hθ htΛ₀ hβ₀.le hβ₁ h26
    (fun b hb ↦ hfl.form_mem b (bondsIn_mono (𝔖₂).Y_subset_X hb))
    (fun x hx ↦ (le_add_of_nonneg_right LocalisedSetting.unitHolder_nonneg).trans (hsum hx))
    (fun x hx ↦ (le_add_of_nonneg_left
      (unitNorm_nonneg ((𝔖₂).D.spacingAt_pos x).le)).trans (hsum hx)) hF₀
    (hs₀.of_Ω_subset hβ₀.le fun i ↦ chainOldΩ_subset_chainNewΩ i)
  have key : (ℓ.secondFrameEntry P 𝒳 hG (𝔖₂).Y Y θ v A V.toConfig I.config y F₀).IsOfUnitSizeOn
      (h𝒳.chainOldSeq hL) (ℓ.secondFrameField P 𝒳 Y θ v A V.toConfig) (𝔖₂).Y β
        (169125 * N * max 1 (Cfl + Cβ β) * (γ₀ + s)) := fun x hx ↦ by
    refine (hold x hx).mono_const ?_
    have hγ₀ : 0 ≤ γ₀ := (by positivity : (0 : ℝ) ≤ _).trans
      ((hs₀ x hx).ψ_le x (mem_singleton_self x) hx)
    have hs' : 0 ≤ s := LocalisedSetting.linkSource_nonneg.trans (hs x hx)
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
    have hm := le_max_left 1 (Cfl + Cβ β)
    have h₁ := mul_le_mul_of_nonneg_right (le_max_right 1 (Cfl + Cβ β)) hs'
    have h₂ : γ₀ ≤ N * max 1 (Cfl + Cβ β) * γ₀ := le_mul_of_one_le_left hγ₀ (by nlinarith)
    calc _ ≤ (1 + 32 * tΛ) * (5125 * (N * max 1 (Cfl + Cβ β) * (γ₀ + s))) := by
          gcongr
          have h₃ := mul_le_mul_of_nonneg_left h₁ (by positivity : (0 : ℝ) ≤ N)
          linarith
      _ ≤ 33 * (5125 * (N * max 1 (Cfl + Cβ β) * (γ₀ + s))) := by
          gcongr
          linarith
      _ = _ := by ring
  exact ⟨key, key.of_Ω_subset hβ₀.le
    (h𝒳.chainOuterSeq_Ω_subset_chainOldΩ hL 𝔟.M₁_le 𝔟.eMc_add_two_le)⟩

/-- **The form `𝐒₀` of the base next to the domain of the second link** (Core,
`def:chain-base`(iii)): under the hypotheses of `prop:second-configuration` on the pair,
`N(𝐒₀; x') ≤ τ₀` in the units of the old sequence at the sites `x'` within `a(x)` of a site `x` of
`Y₂ ∖ 𝒲₂`, also at those in `𝒲₂` and outside `Y₂`, if `Y₂^∼ ⊆ Y₃`. -/
theorem IsSecondArgument.unitNorm_form_le_of_d1_le [CompactSpace G.carrier] {𝔫 : StageNumbers C G}
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s ϑ e₃ ς : ℝ} {ν : FlowNumbers}
    {Y₃ : Finset (C.pi n ℓ.ord_le).Idx}
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Zr : MinimiserCentre G C.toScales}
    {Z : ℓ.ChainCentre G} {B : FlowBase N C.toScales} {𝔄 : Form1 N C.size} {a : ℓ.ChainArguments N}
    {g₂ k₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : h𝒳.IsSecondArgument hL 𝔫 R s ν Y₃ Y z Zr Z t τ₀ tΛ ϑ e₃ ς B g₂ 𝔄 a k₃)
    (hY : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y) ⊆
      (C.pi n ℓ.ord_le).unionSites Y₃) {x x' : Site C.size}
    (hx : x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).Y)
    (hd : d1 x x' ≤ C.L ^ (h𝒳.chainOldSeq hL).toDomSeq.sc x) :
    unitNorm ((SupportField.restrict (h𝒳.secondSetting 𝔫.toBoundaryParams hL
        ((C.pi n ℓ.ord_le).unionSites Y)).X Z.base).extend 1).toConfig B.form
      ((h𝒳.chainOldSeq hL).spacingAt x') x' ≤ τ₀ :=
  unitNorm_secondSetting_le_of_d1_le hY h.unitNorm_form_le hx hd

end AreSmallOld

end Label

end CoreLean.WilsonLoop
