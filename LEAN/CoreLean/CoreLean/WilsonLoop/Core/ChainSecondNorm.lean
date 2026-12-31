module

public import CoreLean.WilsonLoop.Core.ChainFirstConfig
public import CoreLean.WilsonLoop.Core.ChainSecondSetting
public import CoreLean.WilsonLoop.Core.SequenceSpacingDistance

/-!
# The field of the first link in the norms of the second

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `prop:second-configuration`, the
fourth fact: with `𝔪₃(x)` the right side of `eq:first-configuration` (`firstBound`),
`sup_y e^{-δ_⋆ d(x, y)} N(𝔶₃; y) ≤ 𝔪₃(x)` with the distance and the units of the first link, by the
triangle inequality.  The units of the sequence of the second link are not larger and its weighted
distance is not smaller, so `n_{𝔶₃}(x) ≤ 𝔪₃(x)` in its norms.

## Main statements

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

variable {h𝒳 hL 𝔫 ν Y Z} {Cfl Cl e : ℝ} {𝔄 H : Form1 N C.size}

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
  have h₁ : C.L ≤ C.L ^ 𝔫.toBoundaryParams.eMc :=
    Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _
  have h₂ := (Blocks.dinf_triangle (x + unit _ μ) x y).trans
    (Nat.add_le_add (dinf_add_unit x μ) hxy)
  exact mem_outerSetting_X (h𝒳 := h𝒳) (𝔟 := 𝔫.toBoundaryParams) (hL := hL) (D := h𝒳.chainOldSeq hL)
    (Y₀ := (C.pi n ℓ.ord_le).unionSites Y₂) (i := 0) hy
      ((h𝒳.chainOldSeq hL).Ω_zero ▸ mem_univ y) (by rw [pow_zero, mul_one]; omega)

omit [CompactSpace G.carrier] [NeZero N] in
/-- The domain of the second link lies in that of the first. -/
theorem secondSetting_Y_subset_firstSetting_Y
    (hY₂ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
      (C.pi n ℓ.ord_le).unionSites Y) : (𝔖₂).Y ⊆ (𝔖₃).Y := fun _ hx ↦
  have hx' := mem_inter.1 hx
  mem_inter.2 ⟨hY₂ ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _ (mem_sdiff.1 hx'.1).1),
    mem_union_left _ hx'.2⟩

omit [CompactSpace G.carrier] [NeZero N] in
/-- The region of the second link lies in that of the first and in `Y₃`. -/
theorem secondSetting_X_subset_firstSetting_X
    (hY₂ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
      (C.pi n ℓ.ord_le).unionSites Y) : (𝔖₂).X ⊆ (𝔖₃).X :=
  inter_subset_inter_right (hY₂.trans ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _))

omit [CompactSpace G.carrier] [NeZero N] in
/-- The sites within the unit `a(x)` of a site `x` of the domain of the second link lie in `Y₃` and
next to the domain of the first link: in the layer `0` the unit is the spacing, and in the others
the site lies in this domain itself. -/
theorem mem_firstSetting_plusSites_of_d1_le
    (hY₂ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
      (C.pi n ℓ.ord_le).unionSites Y) {x x' : Site C.size} (hx : x ∈ (𝔖₂).Y)
    (hd : d1 x x' ≤ C.L ^ (𝔖₂).D.toDomSeq.sc x) :
    x' ∈ (C.pi n ℓ.ord_le).unionSites Y ∩ (𝔖₃).plusSites := by
  have hX : x' ∈ (𝔖₂).X := (𝔖₂).mem_X_of_d1_le hx hd
  have hY : x' ∈ (C.pi n ℓ.ord_le).unionSites Y := hY₂ (mem_inter.1 hX).1
  have hd' : dinf x' x ≤ C.L ^ (𝔖₂).D.toDomSeq.sc x :=
    ((dinf_comm x' x).trans_le (dinf_le_d1 x x')).trans hd
  refine mem_inter.2 ⟨hY, mem_inter.2 ⟨secondSetting_X_subset_firstSetting_X hY₂ hX, ?_⟩⟩
  rcases Nat.eq_zero_or_pos ((𝔖₂).D.toDomSeq.sc x) with h₀ | h₀
  · rw [h₀, pow_zero] at hd'
    exact mem_siteNbhd.2 ⟨x, secondSetting_Y_subset_firstSetting_Y hY₂ hx, hd'⟩
  · have hxΩ : x ∈ (h𝒳.chainNewSeq hL).Ω ((𝔖₂).D.toDomSeq.sc x) :=
      chainOldΩ_subset_chainNewΩ _ ((h𝒳.chainOldSeq hL).toDomSeq.mem_sc x)
    have hxk : (𝔖₂).D.toDomSeq.sc x ≤ C.k := by_contra fun h ↦
      notMem_empty x ((h𝒳.chainNewSeq hL).Ω_eq_empty _ (not_le.1 h) ▸ hxΩ)
    exact mem_siteNbhd.2 ⟨x', h𝒳.mem_firstSetting_Y 𝔫.toBoundaryParams hL _ h₀ hxk hxΩ hY
      (hd'.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos C.L_pos))),
        (dinf_self x').trans_le (Nat.zero_le 1)⟩

omit [CompactSpace G.carrier] [NeZero N] in
/-- A form in the unit of the second link at a site which lies in `Y_2^∼` with its neighbours,
against the unit of the first. -/
theorem unitNorm_secondSetting_le_of_mem_X
    (hY₂ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
      (C.pi n ℓ.ord_le).unionSites Y) (c : Form1 N C.size) {x : Site C.size}
    (hx : x ∈ (𝔖₂).X) (hx' : ∀ μ, x + unit _ μ ∈ (𝔖₂).X) :
    unitNorm ((U₂).extend 1).toConfig c ((𝔖₂).D.spacingAt x) x ≤
      unitNorm ((U₃).extend 1).toConfig c ((𝔖₃).D.spacingAt x) x := by
  have hX : (𝔖₂).X ⊆ (𝔖₃).X := secondSetting_X_subset_firstSetting_X hY₂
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
      (hc x' (mem_inter.1 (mem_firstSetting_plusSites_of_d1_le hY₂ hx hd)).2)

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
  -- the neighbours of the domain of the second link lie in `Y₃`, next to the domain of the first
  have hy₃ : y ∈ (C.pi n ℓ.ord_le).unionSites Y ∩ (𝔖₃).plusSites := by
    obtain ⟨hyX, hyn⟩ := mem_inter.1 hy
    obtain ⟨q, hq, hyq⟩ := mem_siteNbhd.1 hyn
    exact mem_inter.2 ⟨hY₂ (mem_inter.1 hyX).1,
      mem_inter.2 ⟨secondSetting_X_subset_firstSetting_X hY₂ hyX,
        mem_siteNbhd.2 ⟨q, secondSetting_Y_subset_firstSetting_Y hY₂ hq, hyq⟩⟩⟩
  refine mul_le_mul (Real.exp_le_exp.2 ?_) ((unitNorm_secondSetting_le hY₂ y₃ hy).trans
    (hF.unitNorm_le_firstBound y hy₃)) (unitNorm_nonneg (DomainSeq.spacingAt_pos _ _).le)
      (Real.exp_nonneg _)
  have h := mul_le_mul_of_nonneg_left (DomainSeq.siteDist_le_of_Ω_subset
    (D := (𝔖₃).D') (D' := (𝔖₂).D') (outerSeqOn_Ω_subset_newSeqOn_Ω
      (((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans hY₂)) x y) hδ
  linarith

end Label.AreSmallOld

end CoreLean.WilsonLoop
