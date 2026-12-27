module

public import CoreLean.WilsonLoop.Core.BasePlaquettes
public import CoreLean.WilsonLoop.Core.ChainSecondConfig

/-!
# The second configuration at real data

At real data the field `𝔶₂` and the transformation `k₂` of `prop:second-configuration` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) have values in `𝔤` and in `G`, so that the second
configuration `c₂ = (e^{ia₀𝔶₂}W₀)^{k₂}` is a gauge field on `Y₂ ∖ 𝒲₂`.  Its plaquettes are small:
those of the reference field are, and the two moves are small in the units of the old sequence.

## Main statements

* `CoreLean.WilsonLoop.Label.AreSmallOld.IsSecondConfig.unitNorm_le_mul`: `N(𝔶₂; x) ≤ K M ς`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.IsSecondConfig.exists_gField`: the second configuration as
  a gauge field with small plaquettes.

## References

* Core, `prop:second-configuration`, `eq:second-configuration`, `eq:second-smallness`,
  `cor:moved-plaquette`, the proof of `lem:component-hypotheses`(ii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] [CompactSpace G.carrier] in
/-- `sup_c e^{-δ d'(x, c_-)} ≤ 1`. -/
theorem LocalisedSetting.bondDecay_le_one {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
    {R R' : ℕ} [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ}
    {hn : n ≤ S.k} {T : Finset (Fin 4 × Site (S.cellNum n))} {x : Site S.size} :
    𝔖.bondDecay δ hn T x ≤ 1 := by
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨b, -, rfl⟩
  refine Real.exp_le_one_iff.2 ?_
  have := mul_nonneg hδ (𝔖.D'.siteDist_nonneg x ((S.cells n hn).centre b.2))
  linarith

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {ν : FlowNumbers} {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx}
  {Z : ℓ.ChainCentre G} {Wp : Finset (Site C.size)} {Cfl Cl e : ℝ} {𝔄 y : Form1 N C.size}
  {A : ℓ.ChainArguments N} {J : LinkArgument N C.toScales}

/-- The setting of the second link. -/
local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)

/-- The restriction of the reference field to `Y₂^∼`. -/
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)

/-- The setting of the first link. -/
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y)

/-- The restriction of the reference field to `Y^∼`. -/
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)

/-- **The field `𝔶₂` is small** (Core, `eq:second-configuration` with `eq:second-smallness`):
`N(𝔶₂; x) ≤ 2C_fl (2C_fl (2 + C_l) + 2K + C_l) M ς`, for the constant `K` (`C₂₈`) of the bounds
(i), (ii) of `prop:second-configuration`, if the suprema of `𝔄`, `𝐇₃` and `𝐇'₂` and the bound `e` of
the function `E°` of the first link are at most `ς`. -/
theorem IsSecondConfig.unitNorm_le_mul {k : Site C.size → GLN}
    (h : h𝒳.IsSecondConfig hL 𝔫 ν Y Y₂ Z Wp Cfl Cl e 𝔄 A J y k) {K ς : ℝ} {g g₀ : Site C.size → GLN}
    (hs : h𝒳.IsSecondSource hL 𝔫 ν Y₂ Z K ς J g g₀) (hY : (C.pi n ℓ.ord_le).unionSites Y₂ ⊆
      (C.pi n ℓ.ord_le).unionSites Y) (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl)
    (hK : 0 ≤ K) (he : 0 ≤ e) (heς : e ≤ ς) (h₃ : h𝒳.IsSourceBound hL 𝔫 ν Y Z 𝔄 A.form₃ ς)
    (h₂ : ∀ x ∈ (𝔖₂).Y, (𝔖₂).unitNormOn ((𝔖₂).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y₂))
      ν.rate ((U₂).extend 1).toConfig J.outer x ≤ ς) {x : Site C.size} (hx : x ∈ (𝔖₂).Y) :
    unitNorm ((U₂).extend 1).toConfig y ((𝔖₂).D.spacingAt x) x ≤
      2 * Cfl * (2 * Cfl * (2 + Cl) + 2 * K + Cl) * (C.M * ς) := by
  have hς : 0 ≤ ς := he.trans heς
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  have hςM : ς ≤ C.M * ς := le_mul_of_one_le_left hς hM
  have ha {i : ℕ} (hi : i ≤ n) : C.spacing i / C.spacing n ≤ 1 :=
    (div_le_one (C.spacing_pos n)).2 (C.spacing_monotone hi)
  have hKa {i : ℕ} (hi : i ≤ n) : K * (C.spacing i / C.spacing n) * ς ≤ K * (C.M * ς) :=
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK (ha hi)) hς).trans
      (mul_le_mul_of_nonneg_left hςM hK)
  have hKς : 0 ≤ K * (C.M * ς) := by positivity
  -- the bound of the first configuration
  have hx₃ : x ∈ (𝔖₃).Y := hY (mem_sdiff.1 hx).1
  have k₁ : h𝒳.firstBound hL 𝔫 ν Y Z Cfl Cl e 𝔄 A.form₃ x ≤ 2 * Cfl * (2 + Cl) * ς := by
    have h₁ := h₃ x hx₃
    have h₀ := LocalisedSetting.weightedUnitNorm_nonneg (𝔖 := 𝔖₃) (δ := ν.rate)
      (U := ((U₃).extend 1).toConfig) (c := 𝔄) (x := x)
    have h₀' := LocalisedSetting.unitNormOn_nonneg (𝔖 := 𝔖₃)
      (T := (𝔖₃).boundarySites n (𝔖₃).Y) (δ := ν.rate) (U := ((U₃).extend 1).toConfig)
      (c := A.form₃) (x := x)
    have hdec : e * (𝔖₃).bondDecay ν.rate ℓ.ord_le (C.bondsMeeting n ℓ.ord_le
        (ℓ.treatedBoxRegion P.toOperationParams 𝒳 ∩ (𝔖₃).Y)) x ≤ ς :=
      (mul_le_of_le_one_right he (LocalisedSetting.bondDecay_le_one hδ)).trans heς
    have hH := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left h₀).trans h₁) hCl
    unfold firstBound
    rw [mul_assoc (2 * Cfl)]
    exact mul_le_mul_of_nonneg_left (by linarith [(le_add_of_nonneg_right h₀').trans h₁])
      (by positivity)
  -- the sources of the second link
  have k₂ : (𝔖₂).weightedUnitNorm ν.rate ((U₂).extend 1).toConfig J.inner x ≤ K * (C.M * ς) :=
    LocalisedSetting.weightedUnitNorm_le_of_unitNorm_le hδ hKς (fun z hz ↦
      ((le_add_of_nonneg_right LocalisedSetting.unitHolder_nonneg).trans (hs.inner_le z hz)).trans
        (hKa (P.oldOrder_le n))) x
  have k₃ : (𝔖₂).dataNorm ν.rate J.exponent x ≤ K * (C.M * ς) := by
    refine (LocalisedSetting.dataNorm_le_iff hKς).2 fun i hi b hb hbY ↦
      (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)).trans ?_
    · have := mul_nonneg hδ ((𝔖₂).D'.siteDist_nonneg x ((C.cells i hi).centre b.2))
      linarith
    · have hempty : (𝔖₂).D'.Ω (n + 1) = ∅ :=
        DomainSeq.localisedSeq_Ω_of_lt (hR := le_rfl) (heMc_le := le_rfl) n.lt_succ_self
      have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds hempty hb
      rcases hin.lt_or_eq with hlt | rfl
      · exact (hs.exponent_le_of_lt i hi hlt b hb hbY).trans (hKa hin)
      · exact (hs.exponent_le b hb hbY).trans_eq (mul_assoc _ _ _)
  have k₄ := mul_le_mul_of_nonneg_left ((h₂ x hx).trans hςM) hCl
  have k₁' := k₁.trans (mul_le_mul_of_nonneg_left hςM (by positivity))
  refine (h.unitNorm_le x hx).trans ?_
  rw [mul_assoc (2 * Cfl)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **The second configuration at real data is a gauge field with small plaquettes** (Core, the
proof of `lem:component-hypotheses`(ii); `prop:second-configuration`, `cor:moved-plaquette`): let
the reference field be regular with the constant `t`, let the base `W₀ = e^{ia₀𝐒₀}U` with
`N(𝐒₀) ≤ τ₀` and the transformation `k₂` have values in `G` and `𝔶₂` in `𝔤`, and let
`N(𝔶₂; x) ≤ m`.  Then on `Y₂ ∖ 𝒲₂` the second configuration is a gauge field `F` with
`|F(∂p) - 1| ≤ (t + 20(τ₀ + m))(a₀/a_i)²` in the domains `i` of the outer part of the cut
sequence. -/
theorem IsSecondConfig.exists_gField {k : Site C.size → GLN}
    (h : h𝒳.IsSecondConfig hL 𝔫 ν Y Y₂ Z Wp Cfl Cl e 𝔄 A J y k) {βd t τ₀ m : ℝ}
    (hU : IsReferenceField 𝔖₂ 𝔫.cubeTest.hG t U₂)
    (hB : IsBaseRep 𝔖₂ 𝔫.cubeTest.hG βd τ₀ ((U₂).extend 1).toConfig J.form J.config)
    (hm : ∀ x ∈ (𝔖₂).Y, unitNorm ((U₂).extend 1).toConfig y ((𝔖₂).D.spacingAt x) x ≤ m)
    (ht : 0 ≤ t) (htN : √N * t ≤ 1 / 512) (hτm : τ₀ + m ≤ 1 / 1024)
    (hW : ∀ b ∈ bondsIn (𝔖₂).X, J.config b.1 b.2 ∈ G.carrier)
    (hy : ∀ b ∈ bondsIn (𝔖₂).X, y b.1 b.2 ∈ G.lie) (hk : ∀ x ∈ (𝔖₂).Y, k x ∈ G.carrier) :
    ∃ F : GField G C.size, EqOnBondsIn (𝔖₂).Y (h𝒳.secondConfig 𝔫.toBoundaryParams hL Wp
        ((C.pi n ℓ.ord_le).unionSites Y₂) ((C.pi n ℓ.ord_le).unionSites Y) Z A) F.toConfig ∧
      ∀ i ≤ C.k, ∀ p ∈ plaquettesIn ((𝔖₂).Y ∩ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω i),
        (plaqDev F p : ℝ) ≤ (t + 20 * (τ₀ + m)) * (C.spacing 0 / C.spacing i) ^ 2 := by
  classical
  have hYX := (𝔖₂).Y_subset_X
  have hval (b) (hb : b ∈ bondsIn (𝔖₂).Y) :
      ((expMul (C.spacing 0 : ℂ) y J.config).gauge k) b.1 b.2 ∈ G.carrier := by
    obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
    have hb' := bondsIn_mono hYX hb
    refine G.carrier.mul_mem (G.carrier.mul_mem (hk _ h₁) (G.carrier.mul_mem ?_ (hW b hb')))
      (G.carrier.inv_mem (hk _ h₂))
    rw [mul_smul]
    exact GaugeGroup.expU_I_smul_mem (G.smul_mem_lie (hy b hb') _)
  refine ⟨fun μ x ↦ if hb : (μ, x) ∈ bondsIn (𝔖₂).Y then ⟨_, hval _ hb⟩ else 1, ?_, ?_⟩
  · refine h.eq_gauge.trans fun b hb ↦ ?_
    simp [GField.toConfig, hb]
  rintro i hi ⟨x, μ, ν⟩ hp
  have hc := (mem_plaquettesIn.1 hp).2
  have hxY : x ∈ (𝔖₂).Y := (mem_inter.1 (hc (mem_plaqCorners_self x μ ν))).1
  have hΩ : outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω i ⊆ (𝔖₂).D.Ω i :=
    (h𝒳.chainOuterSeq_Ω_subset_chainCutSeq_Ω _ _ _ i).trans (chainCutΩ_subset_chainOldΩ i)
  have hEq : EqOnBondsIn (𝔖₂).Y ((expMul (C.spacing 0 : ℂ) y J.config).gauge k)
      (GField.toConfig fun μ x ↦
        if hb : (μ, x) ∈ bondsIn (𝔖₂).Y then ⟨_, hval _ hb⟩ else 1) := fun b hb ↦ by
    simp [GField.toConfig, hb]
  rw [coe_plaqDev, ← plaq_congr_of_bondsIn hEq (hc.trans inter_subset_left),
    hs_plaq_gauge_sub_one (hk x hxY)]
  exact hB.hs_plaq_expMul_sub_one_le (GField.isGField_toConfig _) ht htN hτm
    (hc.trans (inter_subset_inter subset_rfl hΩ)) (hU.mem_regularFields.1 i hi _
      (plaquettesIn_mono (inter_subset_inter hYX hΩ) hp)) (hm x hxY)

end Label.AreSmallOld

end CoreLean.WilsonLoop
