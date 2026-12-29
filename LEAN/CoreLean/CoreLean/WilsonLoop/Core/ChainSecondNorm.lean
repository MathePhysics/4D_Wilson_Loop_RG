module

public import CoreLean.WilsonLoop.Core.ChainFirstConfig
public import CoreLean.WilsonLoop.Core.ChainSecondSetting
public import CoreLean.WilsonLoop.Core.SequenceSpacingDistance

/-!
# The field of the first link in the norms of the second

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `prop:second-configuration`, the
fourth fact: with `𝔪₃(x)` the right side of `eq:first-configuration`,
`sup_y e^{-δ_⋆ d(x, y)} N(𝔶₃; y) ≤ 𝔪₃(x)` with the distance and the units of the first link, by the
triangle inequality.  The units of the sequence of the second link are not larger and its weighted
distance is not smaller, so `n_{𝔶₃}(x) ≤ 𝔪₃(x)` in its norms.

## Main definitions

* `Label.AreSmallOld.firstBound`: `𝔪₃(x)`.

## Main statements

* `LocalisedSetting.exp_mul_unitNormOn_le`, `LocalisedSetting.exp_mul_bondDecay_le`: the weighted
  suprema grow at most by the factor `e^{δ d(x, y)}` from one site to another.
* `Label.AreSmallOld.unitNorm_secondSetting_le_of_d1_le`: a bound of a form for the first link holds
  in the units of the second, within the unit of every site of its domain.
* `Label.AreSmallOld.IsFirstConfig.weightedUnitNorm_le`: the fourth fact.

## References

* Core, `prop:second-configuration` (the proof, "The first configuration on `Y₂`"),
  `eq:first-configuration`, `eq:unit-norms`, `eq:weighted-length`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace LocalisedSetting

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R']
  {𝔖 : LocalisedSetting he R he' R'} {δ : ℝ}

omit [NeZero R'] in
variable (𝔖) in
/-- The neighbours of the sites `z` with `|z - x|₁ ≤ a(x)` lie in the set which carries the fields,
for `x` in the support. -/
theorem add_unit_mem_X_of_d1_le {x z : Site S.size} (hx : x ∈ 𝔖.Y)
    (hz : d1 x z ≤ S.L ^ 𝔖.D.toDomSeq.sc x) (μ : Fin 4) : z + unit _ μ ∈ 𝔖.X := by
  refine 𝔖.unitCube_subset x hx (DomainSeq.mem_unitCube_of_dinf_le_succ ?_)
  have h₁ := dinf_triangle (z + unit _ μ) z x
  have h₂ := dinf_add_unit z μ
  have h₃ := ((dinf_comm z x).trans_le (dinf_le_d1 x z)).trans hz
  omega

/-- The triangle inequality for the weights `e^{-δ d'(x, y)}` of `eq:unit-norms`. -/
theorem exp_mul_exp_siteDist_le (hδ : 0 ≤ δ) (x y z : Site S.size) :
    Real.exp (-δ * 𝔖.D'.siteDist x y) * Real.exp (-δ * 𝔖.D'.siteDist y z) ≤
      Real.exp (-δ * 𝔖.D'.siteDist x z) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left (𝔖.D'.siteDist_triangle x y z) hδ
  linarith

/-- A weighted supremum `sup_{z ∈ T} e^{-δ d'(·, z)} N(c; z)` grows at most by the factor
`e^{δ d'(x, y)}` from one site to another. -/
theorem exp_mul_unitNormOn_le (hδ : 0 ≤ δ) {T : Finset (Site S.size)} {U : Config N S.size}
    {c : Form1 N S.size} (x y : Site S.size) :
    Real.exp (-δ * 𝔖.D'.siteDist x y) * 𝔖.unitNormOn T δ U c y ≤ 𝔖.unitNormOn T δ U c x := by
  have h := (unitNormOn_le_iff (𝔖 := 𝔖) (T := T) (δ := δ) (U := U) (c := c) (x := x)
    unitNormOn_nonneg).1 le_rfl
  rw [← le_div_iff₀' (Real.exp_pos _)]
  refine (unitNormOn_le_iff (div_nonneg unitNormOn_nonneg (Real.exp_nonneg _))).2 fun z hz ↦ ?_
  rw [le_div_iff₀' (Real.exp_pos _), ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (exp_mul_exp_siteDist_le hδ x y z)
    (unitNorm_nonneg (𝔖.D.spacingAt_pos z).le)).trans (h z hz)

/-- `sup_{c ∈ T} e^{-δ d'(·, c_-)}` grows at most by the factor `e^{δ d'(x, y)}`. -/
theorem exp_mul_bondDecay_le (hδ : 0 ≤ δ) {n : ℕ} {hn : n ≤ S.k}
    {T : Finset (Fin 4 × Site (S.cellNum n))} (x y : Site S.size) :
    Real.exp (-δ * 𝔖.D'.siteDist x y) * 𝔖.bondDecay δ hn T y ≤ 𝔖.bondDecay δ hn T x := by
  rw [← le_div_iff₀' (Real.exp_pos _)]
  refine Real.sSup_le ?_ (div_nonneg bondDecay_nonneg (Real.exp_nonneg _))
  rintro _ ⟨b, hb, rfl⟩
  rw [le_div_iff₀' (Real.exp_pos _)]
  exact (exp_mul_exp_siteDist_le hδ x y _).trans (exp_le_bondDecay hb)

end LocalisedSetting

namespace Label.AreSmallOld

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

variable [NeZero N] {P : ROperationParams} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
  (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (ν : FlowNumbers) (Y : Finset (C.pi n ℓ.ord_le).Idx)
  (Z : ℓ.ChainCentre G)

/-- The setting of the first link. -/
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y)

/-- The restriction of the reference field to `Y₃^∼`. -/
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)

/-- **`𝔪₃(x)`, the right side of `eq:first-configuration`** (Core, `prop:second-configuration`),
formed for the first link, with the fields `𝔄` and `H = 𝐇₃` and the bound `e` of the function
`E°`. -/
def firstBound (Cfl Cl e : ℝ) (𝔄 H : Form1 N C.size) (x : Site C.size) : ℝ :=
  2 * Cfl * ((𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig 𝔄 x +
    Cl * (𝔖₃).unitNormOn ((𝔖₃).boundarySites n (𝔖₃).Y) ν.rate ((U₃).extend 1).toConfig H x +
      e * (𝔖₃).bondDecay ν.rate ℓ.ord_le
        (C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P.toOperationParams 𝒳 ∩ (𝔖₃).Y)) x)

variable {h𝒳 hL 𝔫 ν Y Z} {Cfl Cl e : ℝ} {𝔄 H : Form1 N C.size}

omit [CompactSpace G.carrier] [NeZero N] in
theorem firstBound_nonneg (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e) (x : Site C.size) :
    0 ≤ h𝒳.firstBound hL 𝔫 ν Y Z Cfl Cl e 𝔄 H x := by
  have h₁ : 0 ≤ (𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig 𝔄 x :=
    LocalisedSetting.weightedUnitNorm_nonneg
  have h₂ : 0 ≤ (𝔖₃).unitNormOn ((𝔖₃).boundarySites n (𝔖₃).Y) ν.rate ((U₃).extend 1).toConfig H x :=
    LocalisedSetting.unitNormOn_nonneg
  have h₃ : 0 ≤ (𝔖₃).bondDecay ν.rate ℓ.ord_le (C.bondsMeeting n ℓ.ord_le
    (ℓ.treatedBoxRegion P.toOperationParams 𝒳 ∩ (𝔖₃).Y)) x := LocalisedSetting.bondDecay_nonneg
  unfold firstBound
  positivity

omit [CompactSpace G.carrier] [NeZero N] in
/-- `𝔪₃` grows at most by the factor `e^{δ d(x, y)}` from one site to another. -/
theorem exp_mul_firstBound_le (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e)
    (x y : Site C.size) : Real.exp (-ν.rate * (𝔖₃).D'.siteDist x y) *
      h𝒳.firstBound hL 𝔫 ν Y Z Cfl Cl e 𝔄 H y ≤ h𝒳.firstBound hL 𝔫 ν Y Z Cfl Cl e 𝔄 H x := by
  have h₁ := (𝔖₃).exp_mul_unitNormOn_le hδ (T := (𝔖₃).plusSites) (U := ((U₃).extend 1).toConfig)
    (c := 𝔄) x y
  rw [LocalisedSetting.unitNormOn_plusSites, LocalisedSetting.unitNormOn_plusSites] at h₁
  have h₂ := mul_le_mul_of_nonneg_left ((𝔖₃).exp_mul_unitNormOn_le hδ
    (T := (𝔖₃).boundarySites n (𝔖₃).Y) (U := ((U₃).extend 1).toConfig) (c := H) x y) hCl
  have h₃ := mul_le_mul_of_nonneg_left ((𝔖₃).exp_mul_bondDecay_le hδ (hn := ℓ.ord_le)
    (T := C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P.toOperationParams 𝒳 ∩ (𝔖₃).Y)) x y) he
  unfold firstBound
  calc _ = 2 * Cfl * _ := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

variable {Y₂ : Finset (C.pi n ℓ.ord_le).Idx}

/-- The setting of the second link. -/
local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)

/-- The restriction of the reference field to `Y₂^∼`. -/
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)

omit [CompactSpace G.carrier] [NeZero N] in
/-- The sites `Y_2^+` of the second link lie in `Y_2^∼` with their neighbours. -/
theorem add_unit_mem_secondSetting_X {x : Site C.size} (hx : x ∈ (𝔖₂).plusSites) (μ : Fin 4) :
    x + unit _ μ ∈ (𝔖₂).X := by
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 (mem_inter.1 hx).2
  refine (C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _
    (mem_siteNbhd.2 ⟨y, (mem_sdiff.1 hy).1, ?_⟩)
  have h₁ := 𝔫.toBoundaryParams.two_mul_le_pi_side hL ℓ.ord_le
  have h₂ : 0 < C.L ^ n := pow_pos C.L_pos _
  have h₃ := (Blocks.dinf_triangle (x + unit _ μ) x y).trans
    (Nat.add_le_add (dinf_add_unit x μ) hxy)
  omega

omit [CompactSpace G.carrier] [NeZero N] in
/-- A form in the unit of the second link at a site which lies in `Y_2^∼` with its neighbours,
against the unit of the first. -/
theorem unitNorm_secondSetting_le_of_mem_X
    (hY₂ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
      (C.pi n ℓ.ord_le).unionSites Y) (c : Form1 N C.size) {x : Site C.size}
    (hx : x ∈ (𝔖₂).X) (hx' : ∀ μ, x + unit _ μ ∈ (𝔖₂).X) :
    unitNorm ((U₂).extend 1).toConfig c ((𝔖₂).D.spacingAt x) x ≤
      unitNorm ((U₃).extend 1).toConfig c ((𝔖₃).D.spacingAt x) x := by
  have hX : (𝔖₂).X ⊆ (𝔖₃).X := hY₂.trans ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _)
  have hU : EqOnBondsIn (𝔖₂).X ((U₂).extend 1).toConfig ((U₃).extend 1).toConfig :=
    (SupportField.eqOnBondsIn_toConfig_extend_restrict (𝔖₂).X Z.base 1).trans
      ((SupportField.eqOnBondsIn_toConfig_extend_restrict (𝔖₃).X Z.base 1).mono hX).symm
  rw [unitNorm_congr hU hx hx']
  exact unitNorm_mono_unit (DomainSeq.spacingAt_pos _ _).le
    (DomainSeq.spacingAt_le_of_Ω_subset (fun i ↦ chainOldΩ_subset_chainNewΩ i) x)

omit [CompactSpace G.carrier] [NeZero N] in
/-- A form in the unit of the second link at a site of `Y_2^+`, against the unit of the first. -/
theorem unitNorm_secondSetting_le
    (hY₂ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
      (C.pi n ℓ.ord_le).unionSites Y) (c : Form1 N C.size) {x : Site C.size}
    (hx : x ∈ (𝔖₂).plusSites) :
    unitNorm ((U₂).extend 1).toConfig c ((𝔖₂).D.spacingAt x) x ≤
      unitNorm ((U₃).extend 1).toConfig c ((𝔖₃).D.spacingAt x) x :=
  unitNorm_secondSetting_le_of_mem_X hY₂ c (mem_inter.1 hx).1 (add_unit_mem_secondSetting_X hx)

omit [CompactSpace G.carrier] [NeZero N] in
/-- **A bound of a form for the first link holds in the units of the second** at the sites within
the unit `a(x)` of a site `x` of the domain of the second link: also at those which lie outside the
domain, next to its boundary or in the hole. -/
theorem unitNorm_secondSetting_le_of_d1_le
    (hY₂ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
      (C.pi n ℓ.ord_le).unionSites Y) {c : Form1 N C.size} {τ : ℝ}
    (hc : ∀ x ∈ (𝔖₃).plusSites,
      unitNorm ((U₃).extend 1).toConfig c ((𝔖₃).D.spacingAt x) x ≤ τ) {x x' : Site C.size}
    (hx : x ∈ (𝔖₂).Y) (hd : d1 x x' ≤ C.L ^ (𝔖₂).D.toDomSeq.sc x) :
    unitNorm ((U₂).extend 1).toConfig c ((𝔖₂).D.spacingAt x') x' ≤ τ :=
  (unitNorm_secondSetting_le_of_mem_X hY₂ c ((𝔖₂).mem_X_of_d1_le hx hd)
    ((𝔖₂).add_unit_mem_X_of_d1_le hx hd)).trans
      (hc x' ((𝔖₃).Y_subset_plusSites (hY₂ ((𝔖₂).mem_X_of_d1_le hx hd))))

/-- **The fourth fact about the first configuration** (Core, the proof of
`prop:second-configuration`): `n_{𝔶₃}(x) ≤ 𝔪₃(x)` in the norms of the second link. -/
theorem IsFirstConfig.weightedUnitNorm_le {Wp : Finset (Site C.size)} {B : FlowBase N C.toScales}
    {A : ℓ.ChainArguments N} {y₃ : Form1 N C.size} {k₃ : Site C.size → GLN}
    (hF : h𝒳.IsFirstConfig hL 𝔫 ν Y Z Wp Cfl Cl e B 𝔄 A y₃ k₃)
    (hY₂ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
      (C.pi n ℓ.ord_le).unionSites Y) (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e)
    (x : Site C.size) : (𝔖₂).weightedUnitNorm ν.rate ((U₂).extend 1).toConfig y₃ x ≤
      h𝒳.firstBound hL 𝔫 ν Y Z Cfl Cl e 𝔄 A.form₃ x := by
  refine (LocalisedSetting.weightedUnitNorm_le_iff (firstBound_nonneg hCfl hCl he x)).2
    fun y hy ↦ le_trans ?_ (exp_mul_firstBound_le hδ hCfl hCl he x y)
  refine mul_le_mul (Real.exp_le_exp.2 ?_) ((unitNorm_secondSetting_le hY₂ y₃ hy).trans
    (hF.unitNorm_le y (hY₂ (mem_inter.1 hy).1))) (unitNorm_nonneg (DomainSeq.spacingAt_pos _ _).le)
      (Real.exp_nonneg _)
  have h := mul_le_mul_of_nonneg_left (DomainSeq.siteDist_le_of_Ω_subset
    (D := (𝔖₃).D') (D' := (𝔖₂).D') (outerSeqOn_Ω_subset_newSeqOn_Ω
      (((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans hY₂)) x y) hδ
  linarith

end Label.AreSmallOld

end CoreLean.WilsonLoop
