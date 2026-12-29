module

public import CoreLean.WilsonLoop.Core.ChainMinimiserSetting
public import CoreLean.WilsonLoop.Core.TwoAverages
public import CoreLean.WilsonLoop.Core.WilsonBodyOuter
public import CoreLean.WilsonLoop.Core.WilsonTailAtMinimisers

/-!
# The data of the third link on the outer bonds of the body — `prop:lumped-real`

The bound of `ω'_T` in `Core/WilsonBodyOuter.lean` has a number `b_out`: the difference of the data
of `c₁` and of the averages of `c₃^full` on the outer bonds, those of the layers `i < n` of the
sequence localised to `𝖻_X` which lie off `X^{∼-2}`.  This file bounds it, for the chain of the body
at a real pair (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:chain-pair`,
`def:wilson-part`).

On its outer bonds a link has the averages of a gauged move `𝒢(𝐇; ·)` of the configuration from
which it starts, and these are near its averages where the field `𝐇` is small.  So the data of `c₃`,
`c₂`, `c₁` on their outer bonds are near the averages of the pair, of `c₃` and of `c₂`.  Off
`X^{∼-2}` the data of the layer `n` are the averages of the pair for all of them.  Two applications
of `lem:two-averages`, on `𝖻_X^{∼2}` and on `𝖻_X^{∼1}`, compare `c₃` and `c₂` with `c₃^full`, and
then the data of `c₁` on the outer bonds of `𝖻_X` are near the averages of `c₃^full`.

## Main definitions

* `CoreLean.WilsonLoop.MinimiserConstants.IsRegularMinimiser`: a minimal configuration in the axial
  gauge of the mean transports for regular data.
* `CoreLean.WilsonLoop.Label.AreSmallOld.IsRealBodyChain`: the links of the body at a real pair;
  `MinimiserConstants.exists_isRealBodyChain` (`Core/BodyChainReal.lean`) derives them.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.exists_bondDeviation_bodyOuter_le`: `lem:two-averages` for
  two configurations of the body off `X^{∼-2}`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.isRealBodyChain_one`: the links at the trivial field.
* `CoreLean.WilsonLoop.MinimiserConstants.exists_bondDeviation_outerData_le`: the bound of `b_out`.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.isRegularMinimiser_newBackground`: the new background
  is a regular minimiser for its averages.
* `CoreLean.WilsonLoop.MinimiserConstants.exists_norm_wilsonBodyOuter_le_of_isRealBodyChain`: the
  bound of `ω'_T` over the chain of the body, with this `b_out`.

## Implementation notes

* The configurations are cut at `X^{∼-2}`, because the data of the links in the boxes and in the old
  regions of `X` are not near each other.  At the new bonds the averages differ by a multiple of the
  regularity constant `a`, and they are at the weighted distance `¼ M R_n` from the outer bonds.
* The regularity constant `a` is any number below the thresholds, not only the `a_⋆` of the pair: it
  enters with the factor `e^{-δ₂MR_n/8}`, which absorbs powers of `M`.

## References

* Core, `prop:lumped-real`, `def:chain-pair`(ii)–(v), `def:wilson-part`, `lem:two-averages`,
  `cor:axial-straight`, `lem:kept-anchors`(i).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SupportField Label _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

/-! ### The supports of the links -/

namespace BoundaryParams.IsOfMinimiser

variable [CompactSpace G.carrier] [NeZero N] {C : CubeSystem} {𝔟 : BoundaryParams C G}
  {K : MinimiserConstants G 𝔟.r C.L} (h : 𝔟.IsOfMinimiser K) {n : ℕ} {ℓ : Label C n}
  {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳)
  (hL : 28 ≤ C.L) {Y : Finset (Site C.size)} (hY : (C.pi n ℓ.ord_le).IsUnion Y)
include h hY

/-- The support `Y ∩ (W⁺ ∪ 𝒵)` of the new sequence localised to `Y` (Core, `def:chain-pair`(iii),
`def:support`). -/
theorem exists_support_newSeqOn :
    ∃ W : (h𝒳.newSeqOn 𝔟 hL Y).Support K.eM₁ h.eM₁_le K.R₂, W.sites = Y ∩ ℓ.chainNewSupport 𝒳 := by
  obtain ⟨W, hW⟩ := h.exists_support_chainNewSeq_eq_chainNewSupport h𝒳 hL
  exact ⟨W.localisedInter (𝔟.isUnion_grid_of_isUnion_pi hY) (h.eM₁_le_eMc.trans (Nat.le_succ _))
    (h.M₁_eq.symm ▸ K.M₁_pos) h.R₂_mul_M₁_le, congrArg (Y ∩ ·) hW⟩

/-- The support `Y ∩ (𝒴 ∩ W⁺)` of the outer part of the cut sequence localised to `Y` (Core,
`def:chain-pair`(iv), `def:support`). -/
theorem exists_support_outerSeqOn :
    ∃ W : (h𝒳.outerSeqOn 𝔟 hL Y).Support K.eM₁ h.eM₁_le K.R₂,
      W.sites = Y ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus) := by
  obtain ⟨W, hW⟩ := h.exists_support_toDomainSeq_eq_supportPlus ℓ
  exact ⟨(h𝒳.chainOuterInterSupport hL 𝔟.M₁_le 𝔟.eMc_add_two_le (h.M₁_eq.symm ▸ K.M₁_pos)
    h.eM₁_le_eM h.R₂_mul_M₁_le W).localisedInter (𝔟.isUnion_grid_of_isUnion_pi hY)
    (h.eM₁_le_eMc.trans (Nat.le_succ _)) (h.M₁_eq.symm ▸ K.M₁_pos) h.R₂_mul_M₁_le,
    congrArg (fun W ↦ Y ∩ (ℓ.chainOuterRegion P 𝒳 ∩ W)) hW⟩

end BoundaryParams.IsOfMinimiser

/-! ### The outer bonds -/

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The outer bonds of a domain of the body** (Core, `def:chain-pair`, `def:wilson-part`): the
ends of a bond of a layer `i < n` of a sequence localised to `𝖻_X^{∼k}`, off `X^{∼-2}`, lie in the
last domain of the localisation to `𝖻_X^{∼(k+1)}`, and at the distance `½ M R_n a_n` from
`X^{∼-2}`. -/
theorem IsBodySeq.mem_minimalDomain_and_le_dinf {𝔟 : BoundaryParams C G} {k : ℕ}
    {S : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27} (hS : ℓ.IsBodySeq X 𝔟 k S) (hL : 28 ≤ C.L) {i : ℕ}
    {hi : i ≤ C.k} (hin : i < n) {c : Fin 4 × Site (C.cellNum i)} (hc : c ∈ S.layerBonds i hi)
    (hZ : c ∈ C.bondsWithin i hi (ℓ.bodyDomain X k \ ℓ.componentInterior X 2))
    {y : Site (C.cellNum i)} (hy : y ∈ bondEnds c) :
    (C.cells i hi).centre y ∈
        minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ (ℓ.bodyDomain X (k + 1)) n ∧
      ∀ v ∈ ℓ.componentInterior X 2,
        C.M * C.R n * C.L ^ n ≤ 2 * dinf ((C.cells i hi).centre y) v := by
  obtain ⟨-, h₁, h₂⟩ := (DomainSeq.mem_layerBonds _).1 hc
  obtain ⟨hz₁, hz₂⟩ := Scales.mem_bondsWithin.1 hZ
  obtain ⟨hyZ, hyΩ⟩ : (C.cells i hi).centre y ∈ ℓ.bodyDomain X k \ ℓ.componentInterior X 2 ∧
      (C.cells i hi).centre y ∉ S.Ω n := by
    rcases mem_bondEnds.1 hy with rfl | rfl
    exacts [⟨hz₁, fun h ↦ h₁ (S.Ω_anti hin h)⟩, ⟨hz₂, fun h ↦ h₂ (S.Ω_anti hin h)⟩]
  obtain ⟨hyY, hyI⟩ := mem_sdiff.1 hyZ
  refine ⟨CubeSystem.mem_minimalDomain_of_enlargeSites_subset (by omega) 𝔟.M₁_le 𝔟.eMc_add_two_le
    enlargeSites_bodyDomain.subset hyY (by rw [dinf_self]; exact Nat.zero_le _) le_rfl,
    fun v hv ↦ ?_⟩
  -- a point near the end which has left the domain, so that it is outside `X`
  obtain ⟨w, hw, hwy⟩ := exists_dinf_le_of_not_distGE fun h ↦ hyΩ (hS.subset_Ω (mem_sdiff.2
    ⟨mem_minimalDomain_of_distGE (Nat.add_le_add 𝔟.heMc ℓ.ord_le) h, hyI⟩))
  have h := distGE_componentInterior X 2 v hv w (mem_compl.2 fun h ↦
    mem_compl.1 hw (unionSites_subset_bodyDomain h))
  have hd := minimalDepth_le_four_mul (S := C.toScales) (by omega) 𝔟.M₁_le n
  rw [mul_assoc 4] at hd
  have hwidth := 𝔟.thirtyTwo_mul_le_width hL n
  have ht := dinf_triangle w ((C.cells i hi).centre y) v
  rw [dinf_comm w v] at ht
  omega

end Label

/-! ### The comparison on one domain -/

namespace MinimiserConstants

open Label

variable [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}

/-- **A regular minimiser** (Core, `thm:minimiser`, `def:chain-pair`(ii)): the data `V` are regular
on `W` with the constant `2a`, and on `W` the gauge field `U` is a minimal configuration for them,
in the axial gauge of the mean transports. -/
structure IsRegularMinimiser (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)
    (W : Finset (Site S.size)) (a : ℝ) (V : Data G S) (U : GField G S.size) : Prop where
  isRegularData : IsRegularData hr D W V (2 * a)
  isMinimal : IsMinimal hr D W hG K.a₀v V (restrict W U)
  isAxialGaugeOn : D.IsAxialGaugeOn W (TransportRule.mean S hr hG) hr V (restrict W U)

/-- **The minimiser in the axial gauge of the mean transports is a regular minimiser** (Core,
`thm:minimiser`(i), `lem:axial-representative`), for data regular with `2a ≤ a^v_1`. -/
theorem IsRegularMinimiser.of_restrict_eq {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {S : Scales} {e R : ℕ} [NeZero R] {he : e ≤ S.mT} {D : DomainSeq S e he R}
    {W : Finset (Site S.size)} {a a₁v B₃ : ℝ} (H : D.MinimiserUniquenessHyp hr W hG K.a₀v a₁v B₃)
    (ha : 2 * a ≤ a₁v) {V : Data G S} (hV : IsRegularData hr D W V (2 * a)) {U : GField G S.size}
    (hU : restrict W U =
      axialMinimiser hr D W hG (TransportRule.mean S hr hG) K.a₀v a₁v V) :
    K.IsRegularMinimiser hr hG D W a V U where
  isRegularData := hV
  isMinimal := hU ▸ H.isMinimal_axialMinimiser _ (hV.mono ha)
  isAxialGaugeOn := hU ▸ H.isAxialGaugeOn_axialMinimiser _ (hV.mono ha)

/-- **`lem:two-averages` for two configurations of the body off `X^{∼-2}`** (Core,
`prop:lumped-real`, `lem:two-averages`).  Let the sequence `S₂` be one of the body localised to
`𝖻_X^{∼k}` which refines a sequence `S₁` of the order `n`, and let `U₁`, `U₂` be regular minimisers
with the constant `a` for data `V₁`, `V₂` on supports which contain `𝖻_X^{∼k} ∖ X^{∼-2}`.  Let the
data agree on the bonds of `T^{(n)}` in this set, and on the outer bonds, those of the layers
`i < n` of `S₂` in it, let `V₂` be within `β` of the averages of `U₁`.  Let the ends of a bond of
`T^{(i)}`, `i ≤ n`, lie in the last domain of the localisation, at the distance `½ M R_n a_n` from
`X^{∼-2}`.  Then the averages of `U₁` and `U₂` at this bond are within `A (β + a e^{-δ₂MR_n/8})`.

The constant `A` and the threshold `c₀` of `a` and `β` depend on `K` and on the numbers `Q` of
`lem:two-averages` only. -/
theorem exists_bondDeviation_bodyOuter_le (hr : G.IsLogRadius r) (hG : G.LieInput)
    (K : MinimiserConstants G r L) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ (Q : LocalisedBackgroundConstants) {cA : ℝ}, 0 < cA →
    ∃ A : ℝ, 0 ≤ A ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ {C : CubeSystem} {𝔟 : BoundaryParams C G} {Kd : BackgroundFieldNumbers},
      K.IsMinimalOrbit hr hG → K.TwoAveragesComparison hr hG 𝔟.eMc Kd Q cA →
    ∀ {a β : ℝ}, K.IsWilsonTailNumbers Q Kd C 𝔟.eMc 𝔟.M₁ Cs cs a 0 → a ≤ c₀ → 0 ≤ β → β ≤ c₀ →
    ∀ {n : ℕ} {ℓ : Label C n} {X : Finset (C.pi n ℓ.ord_le).Idx} {k : ℕ}
      {S₁ S₂ : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27}, 1 ≤ n → ℓ.IsBodySeq X 𝔟 k S₂ →
      S₁.Ω (n + 1) = ∅ → (∀ i, S₂.Ω i ⊆ S₁.Ω i) → ∀ {heM₁ : K.eM₁ ≤ C.mT + C.k}
      (W₁ : S₁.Support K.eM₁ heM₁ K.R₂) (W₂ : S₂.Support K.eM₁ heM₁ K.R₂),
      ℓ.bodyDomain X k \ ℓ.componentInterior X 2 ⊆ W₁.sites →
      ℓ.bodyDomain X k \ ℓ.componentInterior X 2 ⊆ W₂.sites →
    ∀ {V₁ V₂ : Data G C.toScales} {U₁ U₂ : GField G C.size},
      K.IsRegularMinimiser hr hG S₁ W₁.sites a V₁ U₁ →
      K.IsRegularMinimiser hr hG S₂ W₂.sites a V₂ U₂ →
      (∀ c ∈ C.bondsWithin n ℓ.ord_le (ℓ.bodyDomain X k \ ℓ.componentInterior X 2),
        V₂ n c.1 c.2 = V₁ n c.1 c.2) →
      (∀ i (hi : i ≤ C.k), i < n → ∀ c ∈ S₂.layerBonds i hi,
        c ∈ C.bondsWithin i hi (ℓ.bodyDomain X k \ ℓ.componentInterior X 2) →
        bondDeviation (V₂ i) (Data.averages hr U₁ i) c ≤ ENNReal.ofReal β) →
    ∀ {i : ℕ} (hi : i ≤ C.k), i ≤ n → ∀ {b : Fin 4 × Site (C.cellNum i)},
      (∀ y ∈ bondEnds b, (C.cells i hi).centre y ∈
          minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ (ℓ.bodyDomain X k) n ∧
        ∀ v ∈ ℓ.componentInterior X 2,
          C.M * C.R n * C.L ^ n ≤ 2 * dinf ((C.cells i hi).centre y) v) →
      bondDeviation (Data.averages hr U₂ i) (Data.averages hr U₁ i) b ≤
        ENNReal.ofReal (A * (β + a * Real.exp (-(Q.δ₂ * C.M * C.R n / 8)))) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_isTwoMinimisersSetting_of_restrict hr hG
  refine ⟨Cs, hCs, cs, hcs, fun Q cA hcA ↦ ?_⟩
  have hB₃ := K.B₃_nonneg
  have hQs := Q.Cs_nonneg
  have hCc := Q.Cc_nonneg
  have hK₃ := Q.K₃_nonneg
  obtain ⟨m, hm, hsmall⟩ := K.exists_forall_isTwoAveragesSmall Q hcA
  set q := 2 * K.B₃ + 8 * Q.Cs * K.B₃ + 1 with hq
  have hq₀ : 0 < q := by positivity
  refine ⟨2 * Q.K₃ * Q.Cc * (2 + 8 * Q.Cs * K.B₃), by positivity,
    min (min (m / 2) r) (m / q), lt_min (lt_min (by positivity) hr.pos) (by positivity), ?_⟩
  intro C 𝔟 Kd hK hcomp a β hnum hac hβ hβc n ℓ X k S₁ S₂ hn hS hS₁ hsub heM₁ W₁ W₂ hW₁ hW₂ V₁ V₂
    U₁ U₂ h₁ h₂ htop hout i hi hin b hb
  obtain rfl := hnum.L_eq
  have hL := hnum.le_L
  have ha := hnum.aStar_nonneg
  simp only [le_min_iff, le_div_iff₀ hq₀] at hac hβc
  have haq : a * (2 * K.B₃) + a * (8 * Q.Cs * K.B₃) + a ≤ m := by
    have := hac.2
    rw [hq] at this
    linarith
  have hp₁ : 0 ≤ a * (2 * K.B₃) := by positivity
  have hp₂ : 0 ≤ a * (8 * Q.Cs * K.B₃) := by positivity
  have hrad := hnum.le_radius
  have fits (E : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27) : K.Fits E :=
    K.fits_of_le rfl 𝔟.heMc hnum.R₂_mul_M₁_le (by norm_num) le_rfl E
  obtain ⟨Z, hZ, href⟩ := K.exists_support_bodyOuterSeq rfl hL hnum.R₂_mul_M₁_le hnum.M₁_pos hn hS
    hS₁ hsub W₁ W₂ hW₁ hW₂ h₁.isMinimal.1.2 h₂.isMinimal.1.2 htop hout
  have hΩ₁ (i) : (ℓ.bodyOuterSeq X 𝔟 S₂).Ω i ⊆ S₁.Ω i :=
    (bodyOuterSeq_Ω_subset i).trans (hsub i)
  have hax₁ := h₁.isAxialGaugeOn
  have hax₂ := h₂.isAxialGaugeOn
  rw [← TransportRule.ofRetained_mean] at hax₁ hax₂
  obtain ⟨B, S', hset, hS', hu₁, -⟩ := H hK hnum.Cs_le (b := 0) ha hnum.two_mul_le_a₁v
    hnum.two_mul_B₃_mul_le hnum.operationClass le_rfl hβ hβc.1.2 hrad Z W₁ W₂ (fits _)
    le_rfl le_rfl (fits S₁) (fits S₂) hΩ₁ bodyOuterSeq_Ω_subset (hZ.trans_subset hW₁)
    (hZ.trans_subset hW₂) h₁.isRegularData h₂.isRegularData h₁.isMinimal h₂.isMinimal hax₁ hax₂
    fun i hi c hc hZc ↦ (href i hi c hc hZc).imp_right And.left
  -- the ends of the bond, and its blocks
  have hends (y) (hy : y ∈ bondEnds b) :=
    hS.sc_bodyOuterSeq_eq_and_le_siteDist hn hL (hb y hy).1 (hb y hy).2
  set T := (ℓ.bodyOuterSeq X 𝔟 S₂).Ω n with hT
  have hTU : (C.cells n ℓ.ord_le).IsUnion T :=
    (ℓ.bodyOuterSeq X 𝔟 S₂).isUnion_cells ℓ.ord_le
  have hmem (y) (hy : y ∈ bondEnds b) : (C.cells i hi).centre y ∈ T :=
    DomainSeq.mem_toDomSeq_Ω _ |>.1 (((ℓ.bodyOuterSeq X 𝔟 S₂).toDomSeq.mem_iff _ _).2
      (hends y hy).2.1.ge)
  have hbT : C.bondCells hi b ⊆ T := C.bondCells_subset hi
    (hTU.of_dvd (C.cells_side_dvd_cells hi ℓ.ord_le hin)) (hmem _ (mem_bondEnds.2 (.inl rfl)))
      (hmem _ (mem_bondEnds.2 (.inr rfl)))
  have hbZ : C.bondCells hi b ⊆ Z.sites :=
    hbT.trans (((ℓ.bodyOuterSeq X 𝔟 S₂).Ω_anti hn).trans Z.Ω_one_subset)
  have key := hcomp Z hset (hax₁.restrict_of_Ω_subset hΩ₁ W₁.Ω_one_subset Z.Ω_one_subset)
    (hax₂.restrict_of_Ω_subset bodyOuterSeq_Ω_subset W₂.Ω_one_subset Z.Ω_one_subset) i hi b
    (2 * K.B₃ * a) (C.M * C.R n / 4) (hsmall (by linarith) (by linarith) (by linarith)) hbZ
    (fun p hp ↦ ?_) (fun y hy ↦ hin.trans (hends y hy).2.1.ge) fun y hy j hj c hc hcS z hz ↦ ?_
  · rw [Data.background_averages, Data.background_averages, extend_restrict, extend_restrict] at key
    rw [bondDeviation_congr (congrFun₂ (Data.averages_apply_of_le hr U₂ hi) _ _)
      (congrFun₂ (Data.averages_apply_of_le hr U₁ hi) _ _)]
    refine key.trans (ENNReal.ofReal_le_ofReal ?_)
    have hexp : Real.exp (-(Q.δ₂ / 2 * ((C.M : ℝ) * C.R n / 4))) =
        Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) := by ring_nf
    rw [hexp]
    set e := Real.exp (-(Q.δ₂ * C.M * C.R n / 8))
    have he : 0 ≤ a * e := mul_nonneg ha (Real.exp_pos _).le
    calc _ = 2 * Q.K₃ * Q.Cc * (2 * β + 8 * Q.Cs * K.B₃ * (a * e)) := by ring
      _ ≤ 2 * Q.K₃ * Q.Cc * ((2 + 8 * Q.Cs * K.B₃) * (β + a * e)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h : 0 ≤ 8 * Q.Cs * K.B₃ * β := by positivity
          linear_combination 2 * he + h
      _ = _ := by ring
  · obtain ⟨x, ν, κ⟩ := p
    have hpb := (mem_plaquettesIn.1 hp).2
    exact (plaqDev_extend_le_of_mem_regularFields _ hG hnum.operationClass.nonneg hu₁ _ ℓ.ord_le
      (subset_inter (hpb.trans hbZ) (hpb.trans hbT))).trans (mul_le_mul_of_nonneg_left
        (C.toScales.antitone_spacing_div_sq hin) hnum.operationClass.nonneg)
  · obtain ⟨hcZ, hne⟩ := hS' j hj c hcS
    obtain ⟨v, hv, hvz⟩ := ((href j hj c hc hcZ).resolve_left hne).2 z hz
    exact (hends y hy).2.2 v hv _ hvz

end MinimiserConstants

/-! ### The chain of the body at a real pair -/

variable [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ} {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-- **The links of the body of `X` at a real pair, off `X^{∼-2}`** (Core, `def:chain-pair`(ii)–(v),
`def:wilson-part`).  Let `F` be the gauge field of the pair.

* The full configuration `c₃^full` (here `c`), for the averages of `F`, and the configurations `c₃`
  and `c₂` of the first two links, for their data `V₃` and `V₂`, are regular minimisers with the
  constant `a`, on the sequences and the supports of these links on `𝖻_X^{∼2}` and `𝖻_X^{∼1}`.  As
  in `MinimiserConstants.IsRegularMinimiser`, their data are regular with the constant `2a`.
* On the bonds of `T^{(n)}` off `X^{∼-2}` the data `V₃` and `V₂` are the averages of `F`.
* On the outer bonds off `X^{∼-2}`, those of the layers `i < n`, the data of each link are within
  `η` of the averages of the configuration from which it starts: `V₃` of those of `F`, `V₂` of those
  of `c₃`, and the data `V₁` of the third link of those of `c₂`.

For the chain with the fields `𝐇₃`, `𝐇₂`, `𝐇₁` the data on the outer bonds are the averages of
`𝒢(𝐇₃; F)`, `𝒢(𝐇₂; c₃)`, `𝒢(𝐇₁; c₂)`, and `η` is a constant times the maximum of the `a_n ‖𝐇_i‖`
on the blocks of these bonds, by `lem:gauged-bound` and `prop:relative-average-order`(vi)
(`DomainSeq.exists_bondDeviation_averages_gaugedMove_le`).  For `𝐇_i = 0` it is `0`.  The bound with
a number `h ≥ a_n ‖𝐇_i‖` is so a corollary, once the averages of a gauged move at a real pair are
those of a gauge field near the pair.  That `c₃` and `c₂` are gauge fields with small plaquettes at
a real pair with small fields, and so regular minimisers with a constant `a ≥ a_⋆` of their own, is
from `prop:first-configuration` and `prop:second-configuration`. -/
structure Label.AreSmallOld.IsRealBodyChain (h𝒳 : ℓ.AreSmallOld P 𝒳) (K : MinimiserConstants G r L)
    (hr : G.IsLogRadius r) (hG : G.LieInput) (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (a η : ℝ) (F c c₃ c₂ : GField G C.size)
    (V₃ V₂ V₁ : Data G C.toScales) : Prop where
  /-- The component is one of the treated ones. -/
  mem : X ∈ 𝒳
  /-- The full configuration, for the averages of the pair. -/
  full : K.IsRegularMinimiser hr hG (h𝒳.newSeqOn 𝔟 hL (ℓ.bodyDomain X 2))
    (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) a (Data.averages hr F) c
  /-- The configuration of the first link. -/
  first : K.IsRegularMinimiser hr hG (h𝒳.newSeqOn 𝔟 hL (ℓ.bodyDomain X 2))
    (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) a V₃ c₃
  /-- The configuration of the second link. -/
  second : K.IsRegularMinimiser hr hG (h𝒳.outerSeqOn 𝔟 hL (ℓ.bodyDomain X 1))
    (ℓ.bodyDomain X 1 ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) a V₂ c₂
  /-- The new data of the first link are those of the pair. -/
  first_top : ∀ b ∈ C.bondsWithin n ℓ.ord_le (ℓ.bodyDomain X 2 \ ℓ.componentInterior X 2),
    V₃ n b.1 b.2 = Data.averages hr F n b.1 b.2
  /-- The new data of the second link are those of the pair. -/
  second_top : ∀ b ∈ C.bondsWithin n ℓ.ord_le (ℓ.bodyDomain X 1 \ ℓ.componentInterior X 2),
    V₂ n b.1 b.2 = Data.averages hr F n b.1 b.2
  /-- The first link starts from the pair. -/
  first_outer : ∀ i (hi : i ≤ C.k), i < n →
    ∀ b ∈ (h𝒳.newSeqOn 𝔟 hL (ℓ.bodyDomain X 2)).layerBonds i hi,
    b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 2 \ ℓ.componentInterior X 2) →
    bondDeviation (V₃ i) (Data.averages hr F i) b ≤ ENNReal.ofReal η
  /-- The second link starts from the first configuration. -/
  second_outer : ∀ i (hi : i ≤ C.k), i < n →
    ∀ b ∈ (h𝒳.outerSeqOn 𝔟 hL (ℓ.bodyDomain X 1)).layerBonds i hi,
    b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 1 \ ℓ.componentInterior X 2) →
    bondDeviation (V₂ i) (Data.averages hr c₃ i) b ≤ ENNReal.ofReal η
  /-- The third link starts from the second configuration. -/
  third_outer : ∀ i (hi : i ≤ C.k), i < n →
    ∀ b ∈ (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).layerBonds i hi,
    b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0 \ ℓ.componentInterior X 2) →
    bondDeviation (V₁ i) (Data.averages hr c₂ i) b ≤ ENNReal.ofReal η

/-- **The full configuration of the Wilson tail is a regular minimiser** (Core, `def:wilson-part`,
`lem:wilson-tail`), the condition `Label.AreSmallOld.IsRealBodyChain.full` on it.  The hypotheses of
the Wilson tail have the minimality and the regularity with `2a_⋆`, but the axial gauge of some
transport rule only.  So that of the mean transports is asked here; the minimisers of a term have it
if its tests use the mean transports (`Label.RChoice.ChainHyp.isRegularMinimiser_newBackground`). -/
theorem Label.AreSmallOld.IsWilsonTailAt.isRegularMinimiser_full {h𝒳 : ℓ.AreSmallOld P 𝒳}
    {hL : 28 ≤ C.L} {𝔟 : BoundaryParams C G} {K : MinimiserConstants G 𝔟.r L}
    {X : Finset (C.pi n ℓ.ord_le).Idx} {aStar b t : ℝ} {F c₁ c₃ c₀ U₀ Uₙ : GField G C.size}
    {V₁ V₀ : Data G C.toScales} {V : GField G (C.cellNum n)} {body full box free : Config N C.size}
    (h : h𝒳.IsWilsonTailAt hL 𝔟 X aStar b t F c₁ c₃ c₀ U₀ Uₙ V₁ V₀ V body full box free)
    (ha₀v : 𝔟.a₀v = K.a₀v)
    (hax : (h𝒳.newSeqOn 𝔟 hL (ℓ.bodyDomain X 2)).IsAxialGaugeOn
      (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) 𝔟.hr
      (Data.averages 𝔟.hr F) (restrict (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) c₃))
    {a : ℝ} (ha : aStar ≤ a) :
    K.IsRegularMinimiser 𝔟.hr 𝔟.hG (h𝒳.newSeqOn 𝔟 hL (ℓ.bodyDomain X 2))
      (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) a (Data.averages 𝔟.hr F) c₃ :=
  ⟨h.freeData.regular_left.mono (by linarith), ha₀v ▸ h.full_min, hax⟩

/-- **The new background is on a domain a regular minimiser for its own averages** (Core, the proof
of `lem:wilson-part`: "`U_n` is minimal for them and in the axial gauge"), if the tests use the mean
transports and the averages are regular on the domain with `2a ≤ a^v_1`.  For `Y = 𝖻_X^{∼2}` this is
the condition on the full configuration in `Label.AreSmallOld.IsRealBodyChain`, at the pair of the
new background, where `F = c₃^full = U_n`. -/
theorem Label.RChoice.ChainHyp.isRegularMinimiser_newBackground {𝔟 : BoundaryParams C G}
    {hL : 28 ≤ C.L} {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P} {K : MinimiserConstants G 𝔟.r C.L}
    {Kd : BackgroundFieldNumbers} {K' : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ}
    {V W₀ : Data G C.toScales} {VΛ Vn : GField G (C.cellNum n)}
    (H : ρ.ChainHyp 𝔟 hL hρ K Kd K' ε₁ α₀ α₁ V W₀ VΛ Vn) (hK : K.IsMinimalOrbit 𝔟.hr 𝔟.hG)
    (h𝔱 : 𝔟.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) {U : GField G C.size}
    (hU : restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn)
    {Y : Finset (Site C.size)} (hY : (C.pi n ℓ.ord_le).IsUnion Y) {a : ℝ} (ha : 2 * a ≤ 𝔟.a₁v)
    (hreg : IsRegularData 𝔟.hr (hρ.newSeqOn 𝔟 hL Y) (Y ∩ ℓ.chainNewSupport ρ.treated)
      (Data.averages 𝔟.hr U) (2 * a)) :
    K.IsRegularMinimiser 𝔟.hr 𝔟.hG (hρ.newSeqOn 𝔟 hL Y) (Y ∩ ℓ.chainNewSupport ρ.treated) a
      (Data.averages 𝔟.hr U) U := by
  have HY := (H.isOfMinimiser.minimiserHyp_newSeqOn hK hρ hL hY).toMinimiserUniquenessHyp
  have hmin := H.restrict_eq_axialMinimiser_averages hK hU hY (hreg.mono ha)
  rw [H.isOfMinimiser.a₀v_eq] at HY hmin
  exact .of_restrict_eq HY ha hreg (h𝔱 ▸ hmin)

/-- At the trivial field the links of the body are trivial, with every `a, η ≥ 0` (Core,
`def:chain-pair`, `prop:third-configuration`): the hypotheses of `Label.AreSmallOld.IsRealBodyChain`
can be met. -/
theorem Label.AreSmallOld.isRealBodyChain_one (h𝒳 : ℓ.AreSmallOld P 𝒳)
    (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)
    (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
    {a η : ℝ} (ha : 0 ≤ a) :
    h𝒳.IsRealBodyChain K hr hG 𝔟 hL X a η 1 1 1 1 1 1 1 := by
  have hav : Data.averages hr (1 : GField G C.size) = (1 : Data G C.toScales) := by
    funext j μ y
    simp [Data.averages]
  have hreg {e : ℕ} {he : e ≤ C.mT} {R : ℕ} (D : DomainSeq C.toScales e he R)
      (W : Finset (Site C.size)) : K.IsRegularMinimiser hr hG D W a (1 : Data G C.toScales) 1 :=
    ⟨(isRegularData_one hr D W).mono (by positivity), isMinimal_one hr D W hG K.a₀v_pos.le, by
      change D.IsAxialGauge _ hr ((1 : SupportField G W).extend _)
      rw [Data.background_one, extend_one_one]
      exact D.isAxialGauge_one _ hr (TransportRule.mean_transportsOne hr hG)⟩
  have hdev {i : ℕ} (b : Fin 4 × Site (C.cellNum i)) :
      bondDeviation ((1 : Data G C.toScales) i) ((1 : Data G C.toScales) i) b ≤
        ENNReal.ofReal η := by
    rw [bondDeviation_self]
    exact zero_le
  refine
    { mem := hX
      full := ?_
      first := hreg _ _
      second := hreg _ _
      first_top := fun _ _ ↦ ?_
      second_top := fun _ _ ↦ ?_
      first_outer := fun _ _ _ b _ _ ↦ ?_
      second_outer := fun _ _ _ b _ _ ↦ ?_
      third_outer := fun _ _ _ b _ _ ↦ ?_ }
  all_goals rw [hav]
  exacts [hreg _ _, hdev b, hdev b, hdev b]

/-- **The data of `c₁` on the outer bonds of the body are near the averages of `c₃^full`** (Core,
the bound of `ω'_T` in the proof of `prop:lumped-real`; `lem:two-averages`), at a real pair for
which the links of the body are as in `Label.AreSmallOld.IsRealBodyChain` with the numbers `a` and
`η`: on the bonds of the layers `i < n` of the sequence of the label localised to `𝖻_X`, off
`X^{∼-2}`,

`‖V₁(b) M^i(c₃^full)(b)⁻¹ - 1‖ ≤ K_o (η + a e^{-δ₂MR_n/8})`.

This is the hypothesis on `b_out` of `exists_norm_wilsonBodyOuter_le`.  The Core has no such term.
The constant `K_o` and the threshold `c₀` of `a` and `η` depend on `K` and on the numbers `Q` of
`lem:two-averages` only: they come before the cube system, the label and the fields.  No other
treated component plays a role, since `𝖻_X^{∼3}` meets none (`def:wilson-part`,
`Label.IsSmallOld.disjoint_bodyDomain`).

The proof: on `𝖻_X^{∼2} ∖ X^{∼-2}` the data of `c₃` and `c₃^full` agree up to `η`, so that their
averages at the outer bonds of `𝖻_X^{∼1}` differ by `A (η + a e^{-δ₂MR_n/8})`
(`exists_bondDeviation_bodyOuter_le`); the same comparison of `c₂` and `c₃^full` on
`𝖻_X^{∼1} ∖ X^{∼-2}` gives it at the outer bonds of `𝖻_X`. -/
theorem MinimiserConstants.exists_bondDeviation_outerData_le (hr : G.IsLogRadius r)
    (hG : G.LieInput) (K : MinimiserConstants G r L) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ (Q : LocalisedBackgroundConstants) {cA : ℝ}, 0 < cA →
    ∃ Ko : ℝ, 1 ≤ Ko ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ {C : CubeSystem} (𝔫 : StageNumbers C G) {eMc : ℕ} {Kd : BackgroundFieldNumbers},
      𝔫.MinimiserSetting K hr hG eMc → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.TwoAveragesComparison hr hG eMc Kd Q cA →
    ∀ {a η : ℝ} (hnum : K.IsWilsonTailNumbers Q Kd C eMc 𝔫.cubeTest.M₁ Cs cs a 0),
      a ≤ c₀ → 0 ≤ η → η ≤ c₀ →
    ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      (h𝒳 : ℓ.AreSmallOld P 𝒳) {X : Finset (C.pi n ℓ.ord_le).Idx} {F c c₃ c₂ : GField G C.size}
      {V₃ V₂ V₁ : Data G C.toScales},
      h𝒳.IsRealBodyChain K hr hG 𝔫.toBoundaryParams hnum.le_L X a η F c c₃ c₂ V₃ V₂ V₁ →
    ∀ i (hi : i ≤ C.k), i < n →
      ∀ b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).layerBonds i hi,
      b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0 \ ℓ.componentInterior X 2) →
      bondDeviation (V₁ i) (Data.averages hr c i) b ≤
        ENNReal.ofReal (Ko * (η + a * Real.exp (-(Q.δ₂ * C.M * C.R n / 8)))) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := K.exists_bondDeviation_bodyOuter_le hr hG
  refine ⟨Cs, hCs, cs, hcs, fun Q cA hcA ↦ ?_⟩
  obtain ⟨A, hA, c₀, hc₀, H⟩ := H Q hcA
  refine ⟨(1 + A) ^ 2, one_le_pow₀ (by linarith), c₀ / (2 * (1 + A)), by positivity, ?_⟩
  intro C 𝔫 eMc Kd hS hMc hcomp a η hnum hac hη hηc n ℓ P 𝒳 h𝒳 X F c c₃ c₂ V₃ V₂ V₁ h i hi hin b hb
    hbZ
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  obtain rfl := hS.eMc_eq
  have hL := hnum.le_L
  have ha := hnum.aStar_nonneg
  have hX := h𝒳 X h.mem
  have hn : 1 ≤ n := Nat.one_le_of_lt hX.oldOrder_lt
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨hS.cubeTest_eq, hMc⟩
  rw [le_div_iff₀ (by positivity)] at hac hηc
  have hac' : a ≤ c₀ := by nlinarith [mul_nonneg ha hA]
  have hηc' : η ≤ c₀ := by nlinarith [mul_nonneg hη hA]
  set e := Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) with he
  have he₀ : 0 ≤ e := (Real.exp_pos _).le
  have he₁ : e ≤ 1 := Real.exp_le_one_iff.2 (by
    have := Q.δ₂_pos
    have : 0 ≤ Q.δ₂ * C.M * C.R n / 8 := by positivity
    linarith)
  have hae : a * e ≤ a := mul_le_of_le_one_right ha he₁
  have hae₀ : 0 ≤ a * e := mul_nonneg ha he₀
  -- the supports and the sequences
  obtain ⟨W₃, hW₃⟩ := h𝔟.exists_support_newSeqOn h𝒳 hL
    (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 2))
  obtain ⟨W₂, hW₂⟩ := h𝔟.exists_support_outerSeqOn h𝒳 hL
    (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 1))
  have s₃ := h𝒳.isBodySeq_newSeqOn h.mem 𝔫.toBoundaryParams hL (k := 2) (by norm_num)
  have s₂ := h𝒳.isBodySeq_outerSeqOn h.mem 𝔫.toBoundaryParams hL (k := 1) (by norm_num)
  have s₁ := hX.isBodySeq_labelSeqOn 𝔫.toBoundaryParams (Nat.zero_le 3)
  have hsub {k : ℕ} (hk : k ≤ 2) : ℓ.bodyDomain X k \ ℓ.componentInterior X 2 ⊆ W₃.sites := by
    rw [hW₃]
    exact subset_inter (sdiff_subset.trans (bodyDomain_mono hk))
      (sdiff_subset.trans (h𝒳.bodyDomain_subset_chainNewSupport h.mem (hk.trans (by norm_num))))
  have hsub₂ : ℓ.bodyDomain X 1 \ ℓ.componentInterior X 2 ⊆ W₂.sites := by
    rw [hW₂]
    exact subset_inter sdiff_subset (subset_inter
      (h𝒳.bodyDomain_sdiff_subset_chainOuterRegion h.mem hL (by norm_num))
      ((hX.bodyDomain_sdiff_subset_Ω (by norm_num)).trans (ℓ.Ω_self_subset_supportPlus hn)))
  have m := h.full
  have m₃ := h.first
  have m₂ := h.second
  rw [← hW₃] at m m₃
  rw [← hW₂] at m₂
  -- the first configuration against the full one
  have step₃ {j : ℕ} (hj : j ≤ C.k) (hjn : j < n) {b : Fin 4 × Site (C.cellNum j)}
      (hb : b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).layerBonds j hj)
      (hbZ : b ∈ C.bondsWithin j hj (ℓ.bodyDomain X 1 \ ℓ.componentInterior X 2)) :
      bondDeviation (Data.averages 𝔫.cubeTest.hr c₃ j) (Data.averages 𝔫.cubeTest.hr c j) b ≤
        ENNReal.ofReal (A * (η + a * e)) := by
    refine H hS.isMinimalOrbit hcomp hnum hac' hη hηc' hn s₃ s₃.Ω_succ (fun _ ↦ subset_rfl) W₃ W₃
      (hsub le_rfl) (hsub le_rfl) m m₃ h.first_top (fun i hi hin b hb hbZ ↦ ?_) hj hjn.le fun y hy ↦
        s₂.mem_minimalDomain_and_le_dinf hL hjn hb hbZ hy
    obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 (Scales.bondsWithin_mono (hsub le_rfl) hbZ)
    have fits := K.fits_of_le rfl 𝔫.toBoundaryParams.heMc h𝔟.R₂_mul_M₁_le (by norm_num) le_rfl
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2))
    have hc := (W₃.containsLayerBlocks fits.two_mul_L_le
      fits.two_le_R₂_mul).averages_eqOnLayers_of_restrict_mem m.isMinimal.1.2
    rw [bondDeviation_congr rfl (hc.layer i hi b hb hx hy)]
    exact h.first_outer i hi hin b hb hbZ
  have hA₂ : 0 ≤ A * (η + a * e) := by positivity
  -- the second configuration against the full one
  have step₂ := H hS.isMinimalOrbit hcomp hnum hac' (β := η + A * (η + a * e)) (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_left hae hA]) hn s₂ s₃.Ω_succ
    (AreSmallOld.outerSeqOn_Ω_subset_newSeqOn_Ω (bodyDomain_mono one_le_two)) W₃ W₂
    (hsub one_le_two) hsub₂ m m₂ h.second_top (fun j hj hjn b hb hbZ ↦ by
      rw [ENNReal.ofReal_add hη hA₂]
      exact (bondDeviation_le_add _ _ _ _).trans
        (add_le_add (h.second_outer j hj hjn b hb hbZ) (step₃ hj hjn hb hbZ))) hi hin.le
    fun y hy ↦ s₁.mem_minimalDomain_and_le_dinf hL hin hb hbZ hy
  refine (bondDeviation_le_add _ _ _ _).trans
    ((add_le_add (h.third_outer i hi hin b hb hbZ) step₂).trans ?_)
  rw [← ENNReal.ofReal_add hη (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  linear_combination hae₀ + mul_nonneg hA hη + mul_nonneg hA hae₀

/-- **The terms of the cubes outside the inner part of a component, over the chain of the body**
(Core, `prop:lumped-real`, the bound of `ω'_T` in its proof): `exists_norm_wilsonBodyOuter_le` for
the third link `c₁` of a chain of the body (`Label.AreSmallOld.IsRealBodyChain`), with

`b_out = K_o (η + a e^{-δ₂MR_n/8})`

from `exists_bondDeviation_outerData_le`.  The configurations `c₁` and `c₃^full` are those of the
Wilson part, regular with `2a_⋆`; the data of the links `c₃`, `c₂` of the chain are regular with
`2a`, for a number `a` of their own, and the data of a link are within `η` of the averages of the
configuration from which it starts, on the outer bonds.  The condition of the chain on `c₃^full`
follows from those of the Wilson part in the axial gauge of the mean transports
(`Label.AreSmallOld.IsWilsonTailAt.isRegularMinimiser_full`).

The thresholds of `lem:two-minimisers`(ii) are asked at `b_out`, as in the general statement, and
those of `lem:two-averages` at `a`.  All constants come before the cube system, the label and the
fields.  The hypotheses on the fields hold together at the trivial field
(`Label.AreSmallOld.isWilsonTailAt_one`, `Label.AreSmallOld.isRealBodyChain_one`). -/
theorem MinimiserConstants.exists_norm_wilsonBodyOuter_le_of_isRealBodyChain
    (hr : G.IsLogRadius r) (hG : G.LieInput) (K : MinimiserConstants G r L) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ (Q : LocalisedBackgroundConstants) {cA : ℝ}, 0 < cA →
    ∃ A : ℝ, 0 ≤ A ∧ ∃ Ko : ℝ, 1 ≤ Ko ∧ ∃ c₀' : ℝ, 0 < c₀' ∧
    ∀ {C : CubeSystem} (𝔫 : StageNumbers C G) {eMc : ℕ} {Kd : BackgroundFieldNumbers},
      𝔫.MinimiserSetting K hr hG eMc → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.TwoMinimisersComparison hr hG eMc Kd Q → K.TwoAveragesComparison hr hG eMc Kd Q cA →
    ∀ {n : ℕ} {aStar a η : ℝ}
      (hnum : K.IsWilsonTailNumbers Q Kd C eMc 𝔫.cubeTest.M₁ Cs cs aStar
        (Ko * (η + a * Real.exp (-(Q.δ₂ * C.M * C.R n / 8))))),
      K.IsWilsonTailNumbers Q Kd C eMc 𝔫.cubeTest.M₁ Cs cs a 0 → a ≤ c₀' → 0 ≤ η → η ≤ c₀' →
    ∀ {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      (h𝒳 : ℓ.AreSmallOld P 𝒳) {g : ℕ → ℝ} {β : ℝ} {φ : ℕ → Site C.size → ℝ},
      ℓ.Separated → ℓ.AreCutoffs φ → |(g (n - 1) ^ 2)⁻¹ - (g n ^ 2)⁻¹| ≤ β →
    ∀ {X : Finset (C.pi n ℓ.ord_le).Idx} {b t t₁ : ℝ} {F c₁ cFull c₀ U₀ Uₙ : GField G C.size}
      {V₁ V₀ : Data G C.toScales} {V : GField G (C.cellNum n)}
      {body full box free : Config N C.size},
      h𝒳.IsWilsonTailAt hnum.le_L 𝔫.toBoundaryParams X aStar b t F c₁ cFull c₀ U₀ Uₙ V₁ V₀ V
        body full box free →
    ∀ {c₃ c₂ : GField G C.size} {V₃ V₂ : Data G C.toScales},
      h𝒳.IsRealBodyChain K hr hG 𝔫.toBoundaryParams hnum.le_L X a η F cFull c₃ c₂ V₃ V₂ V₁ →
    ∀ {Y : Finset (Site C.size)}, (C.pi n ℓ.ord_le).enlargeSites 1 Y ⊆ ℓ.bodyDomain X 0 →
      Disjoint Y ((C.pi n ℓ.ord_le).unionSites X) →
    ∀ {w : Site C.size × Fin 4 × Fin 4 → ℝ},
      (∀ p, p.2.1 < p.2.2 → w p ≠ 0 → p.1 ∈ Y ∧ w p ∈ Set.Icc (0 : ℝ) 1 ∧
        (plaqDev c₁ p : ℝ) ≤ t₁ * (C.spacing 0 / C.spacing n) ^ 2) →
      ‖-plaquetteAction (fun p ↦ invCouplingSq g φ n p.1 * w p) body +
          ((g n ^ 2)⁻¹ : ℝ) * plaquetteAction w full‖ ≤
        A * ((g n ^ 2)⁻¹ * (∑ _x ∈ Y, (C.spacing 0 / C.spacing n) ^ 4) *
          (aStar ^ 2 * Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) +
            aStar * (Ko * (η + a * Real.exp (-(Q.δ₂ * C.M * C.R n / 8)))))) +
        3 * β * (∑ _x ∈ Y, (C.spacing 0 / C.spacing n) ^ 4) * t₁ ^ 2 := by
  obtain ⟨Cs₁, hCs₁, cs₁, hcs₁, H₁⟩ := K.exists_norm_wilsonBodyOuter_le hr hG
  obtain ⟨Cs₂, -, cs₂, hcs₂, H₂⟩ := K.exists_bondDeviation_outerData_le hr hG
  refine ⟨max Cs₁ Cs₂, hCs₁.trans (le_max_left _ _), min cs₁ cs₂, lt_min hcs₁ hcs₂,
    fun Q cA hcA ↦ ?_⟩
  obtain ⟨A, hA, H₁⟩ := H₁ Q
  obtain ⟨Ko, hKo, c, hc, H₂⟩ := H₂ Q hcA
  refine ⟨A, hA, Ko, hKo, c, hc, ?_⟩
  intro C 𝔫 eMc Kd hS hMc hmin hav n aStar a η hnum hnum₂ hac hη hηc ℓ P 𝒳 h𝒳 g β φ hsep hφ hβ X b
    t t₁ F c₁ cFull c₀ U₀ Uₙ V₁ V₀ V body full box free h c₃ c₂ V₃ V₂ hchain Y hY hYX w hw
  have hout := H₂ 𝔫 hS hMc hav (hnum₂.mono (le_max_right _ _) (min_le_right _ _)) hac hη hηc h𝒳
    hchain
  have ha := hnum₂.aStar_nonneg
  obtain rfl := hS.r_eq
  exact H₁ 𝔫 hS hmin (hnum.mono (le_max_left _ _) (min_le_left _ _)) (by positivity) h𝒳 hsep hφ hβ
    h hout hY hYX hw

end CoreLean.WilsonLoop
